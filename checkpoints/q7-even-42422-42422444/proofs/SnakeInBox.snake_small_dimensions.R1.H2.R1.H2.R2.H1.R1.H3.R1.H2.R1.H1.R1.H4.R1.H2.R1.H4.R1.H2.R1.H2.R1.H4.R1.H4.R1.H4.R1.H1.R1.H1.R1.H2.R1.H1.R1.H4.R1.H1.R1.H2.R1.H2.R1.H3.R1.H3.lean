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
private def s37436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 1044953871543894048) (lf 90117)) (node (lf 4362346525) (lf 7822284264148849655836) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906121) (lf 7896161332227578953792) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693613) (lf 630578719991365640) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 126450682626059) (lf 909834889216999492) (lf 352267)) (node (lf 95668988559498) (lf 105560230330408) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 8855464093750886432854) (lf 14430150867) (lf 14430150867)) (node (lf 991349) (lf 1044916486805815308) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 126453166161978) (lf 1071984269159415896) (lf 12013723795)) (node (lf 1466531) (lf 900814490588217388) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1130525561656688652) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 675621313334919188) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 8486484158687564480566) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382426180) (lf 1130525563401519142) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 8781623039076013375510) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3539321) (lf 999900283486847014) (lf 1597573)) (node (lf 1368227) (lf 954848890023739420) (lf 1368227) (lf 1368227)) (node (lf 119860593516682) (lf 8855419045659984740416) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449927759) (lf 828750301493461000) (lf 7449927759) (lf 7449927759))) (node (node (lf 253969) (lf 94567328989228) (lf 122058139484240) (lf 253969)) (node (lf 15906250925) (lf 1080981565829988392) (lf 15906250925) (lf 15906250925)) (node (lf 119311307530437) (lf 1080989262411546724) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 8781343810401557757964) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286293) (lf 963875882433953856) (lf 1286293) (lf 1286293)) (node (lf 100617327796375) (lf 8486484153190006341676) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 972878684514615316) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 981890277923356730) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012120989734) (lf 1130514568956166192) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195211) (lf 882806692369694746) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 127555698245674) (lf 4630683653)) (node (lf 1368103) (lf 900814488306286632) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8043744296414825070664) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 101164197216264) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1071964470836330564) (lf 1695919)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 1130480481410842632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531562716496056) (lf 8191120057635816423436) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429642899) (lf 1116998270033264704) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 981884780365168694) (lf 2039993) (lf 2039993)) (node (lf 778319) (lf 137999044624410) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 720658408449245206) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 6715389547731715719196) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571875973) (lf 1026937269984591930) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803303) (lf 138001863196740) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490135) (lf 127553684242458) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 1035913683047514123) (lf 999900284157935664) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1116992771199516712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 8412697198885266473044) (lf 7583965263) (lf 7583965263)) (node (lf 974931) (lf 1071931485487497224) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 109960223064122) (lf 1071978764487606342) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 94565114003500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120901719) (lf 1130484879725854732) (lf 8120901719) (lf 8120901719)) (node (lf 210014640652382) (lf 909804095509413900) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10805747849) (lf 1117009264881107028) (lf 10805747849) (lf 10805747849)) (node (lf 4362559535) (lf 7896107283534492270646) (lf 4362559535) (lf 4362559535)) (node (lf 193520355377184) (lf 1130514567882424352) (lf 193520355377184) (lf 193520355377184)) (node (lf 3244331) (lf 127555698081814) (lf 3244331) (lf 3244331))) (node (node (lf 253979) (lf 8043600157037493141532) (lf 253979) (lf 253979)) (node (lf 98531217821735768159698950) (lf 1080989262411497530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 138004280197194) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 127555698163744) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 6494019617145101828134) (lf 155655)) (node (lf 12953329823) (lf 864776897476165660) (lf 12953329823) (lf 12953329823)) (node (lf 1044953874296242312) (lf 954868681233039424) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906676909) (lf 666607516339306504) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 131950724382760) (lf 127556503666756) (lf 1400971)) (node (lf 59926672416811) (lf 981894675969933352) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698602707) (lf 1080981565830152278) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 828744804203675660) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 131948912001035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 8043735273822407524396) (lf 1515699) (lf 1515699)) (node (lf 50033349713947) (lf 1130491477332590612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 125353654567012) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750441873584) (lf 1026920777712959542) (lf 140750441873584) (lf 140750441873584)) (node (lf 1603345246266892356) (lf 138001058709546) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3408193) (lf 828750302701420570) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3391869) (lf 91264834388006) (lf 1204363)) (node (lf 11476983971) (lf 981870487788011548) (lf 11476983971) (lf 11476983971)) (node (lf 7315529803) (lf 9150611986836148224064) (lf 7315529803) (lf 7315529803)) (node (lf 131957436235982) (lf 828753600028393480) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 127557845844056) (lf 1187975)) (node (lf 3288719403) (lf 119853881704488) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 9150666050922397696102) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 7453205258689818394636) (lf 2039929) (lf 2039929))) (node (node (lf 1745045) (lf 1026926277217255488) (lf 1745045) (lf 1745045)) (node (lf 1107986675685277846) (lf 1026915280154820652) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 82471224475670) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 972858889278636052) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 136348770959466) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512387) (lf 1080969471201902650) (lf 4899512387) (lf 4899512387)) (node (lf 131407277777063) (lf 1130525564072607792) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 999900282681540634) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 972870983906541610) (lf 13221568645)) (node (lf 56628003266595) (lf 1026915279751708712) (lf 56628003266595) (lf 56628003266595)) (node (lf 7449747535) (lf 1026930673317609544) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 882780298453483528) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 111056043720774) (lf 2214731789)) (node (lf 1071953480082866342) (lf 8043600165833586163756) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881943) (lf 1130491476527284232) (lf 122610110881943) (lf 122610110881943)) (node (lf 892989) (lf 8781442889593360089100) (lf 892989) (lf 892989))) (node (node (lf 118209782145171) (lf 1035937874518523976) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124059) (lf 1080963973643714614) (lf 4094124059) (lf 4094124059)) (node (lf 122610177982670) (lf 1130522264061280282) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244321) (lf 1044923084546768918) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 7822194192156302082076) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 1117009263874179130) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 1130534361507938372) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473755) (lf 1071984264998666266) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134925950981) (lf 1116978478823964700) (lf 96762392526896) (lf 40134925950981)) (node (lf 1333091880732508168) (lf 117653516009512) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 925777) (lf 1026937270387376212) (lf 925777) (lf 925777)) (node (lf 13651122103079349665842) (lf 5682263784414951669772) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 116553870163979) (lf 1071967769371213898) (lf 1204243)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 1130491476795719692) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889133760) (lf 1071933684510670860) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 14563844233) (lf 1026938371845161046) (lf 14563844233) (lf 14563844233)) (node (lf 3959873583) (lf 9150485880549023481910) (lf 3959873583) (lf 3959873583)) (node (lf 7181475939) (lf 1130525562998865952) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 82468741365782) (lf 3391789) (lf 3391789))) (node (node (lf 778271) (lf 9150404801462079504412) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 1117019159478976570) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 138003608223824) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408231) (lf 882793493264105504) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 7453277330577507614758) (lf 286739)) (node (lf 12953329809) (lf 7896107269240841109532) (lf 12953329809) (lf 12953329809)) (node (lf 6107521091) (lf 8412679173491640680512) (lf 6107521091) (lf 6107521091)) (node (lf 62129856929871) (lf 828744803935240200) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3020136461) (lf 94561892663307) (lf 122058139484230) (lf 3020136461)) (node (lf 11068532859376786292748) (lf 1117002666804314152) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1026940568922259546) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 5903651734897633214476) (lf 974951) (lf 974951))) (node (node (lf 10182981046450943836164) (lf 136348770959418) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 137998641971220) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8855473083357955145782) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 138000118448170) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 8781370839695903424538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 8191327237512327004198) (lf 1597587)) (node (lf 15235113123) (lf 1026906484061798428) (lf 15235113123) (lf 15235113123)) (node (lf 7315529797) (lf 1080969471202246720) (lf 7315529797) (lf 7315529797)) (node (lf 1080995317645164718) (lf 7231889363602151653384) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 864791193073483830) (lf 130857454469230) (lf 1302667)) (node (lf 3154468903) (lf 1080989262411497512) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 137999045009434) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 206716307144792) (lf 828753600296828940) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1237015) (lf 105560230330375) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 9150620983040286703660) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 138004279771158) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 1044953870738587668) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477269) (lf 85765799608348) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042054213) (lf 981894675969933370) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 16845832272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539277) (lf 909811792090808346) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1220741) (lf 85765799510027) (lf 972870983906623530) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1116987273641295912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 1080973869248757832) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587504) (lf 8781532959386884407304) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473609) (lf 1080963975187660854) (lf 1071967769371164742) (lf 3288473609)) (node (lf 62126769446959) (lf 9150404810258172526636) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108004270019068054) (lf 138001058430984) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056413) (lf 101164465651724) (lf 2056413) (lf 2056413))) (node (node (lf 12416376981) (lf 963886877550231636) (lf 12416376981) (lf 12416376981)) (node (lf 11584825526706189451290) (lf 7896071254737473241142) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122609909481630) (lf 1130534358689366042) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 774704904928591900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47833655337027) (lf 1080981565829988410) (lf 47833655337027) (lf 47833655337027)) (node (lf 1080992019110461640) (lf 138003205521478) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375457) (lf 7231916398394055458848) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 9060171816) (lf 1071953475719970864) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 7114014760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965201) (lf 8855473099850629562452) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 117657073008698) (lf 1044957172897398858) (lf 3422740499)) (node (lf 1080969475564880044) (lf 8486367059599694495788) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043081) (lf 1130500272888872972) (lf 136903762043081) (lf 136903762043081)) (node (lf 3252619) (lf 972854491232206860) (lf 3252619) (lf 3252619))) (node (node (lf 14564139169) (lf 1117010364392734806) (lf 14564139169) (lf 14564139169)) (node (lf 450607) (lf 8855392018564662329398) (lf 450607) (lf 450607)) (node (lf 6913024035) (lf 1130500274633703462) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 7969903249436533407766) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 963856087936090140) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 7822320312737077985344) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194667) (lf 1130525566756962392) (lf 7584194667) (lf 7584194667)) (node (lf 3391851) (lf 1071944679626948640) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 101166210400294) (lf 1106053)) (node (lf 3422871587) (lf 9150485866255372320796) (lf 3422871587) (lf 3422871587)) (node (lf 58829979607107) (lf 9150548936441364922432) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210991) (lf 1044917586049024008) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 864785690750451723) (lf 972888582535184458) (lf 774698310208405636)) (node (lf 97318390292621) (lf 116555346772008) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623812) (lf 8855473103149164445786) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 7453178237092054122508) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 900825487919087680) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 8486466138791496826924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 1130534358286712852) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 792714903646765076) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 1080990363466727526) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 9150666024534118629430) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1130534359763107882) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 765696604417376282) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3408255) (lf 101166478835754) (lf 872488965)) (node (lf 1417349) (lf 1116978477548781596) (lf 1417349) (lf 1417349)) (node (lf 1495239061718728716) (lf 8412670170690432434248) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 62129856716849) (lf 7969786148149640167432) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 954863185621057590) (lf 1071964470836248644) (lf 1433735)) (node (lf 7449468967) (lf 131948912394280) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 16845283398) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 828755799320117260) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777031044682629126) (lf 1080969472745799744) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 864791188308705334) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 1130496975293464602) (lf 778331) (lf 778331)) (node (lf 3277083) (lf 693636811356061718) (lf 3277083) (lf 3277083))) (node (node (lf 10478020867438799912972) (lf 981870486713860124) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125907571876035) (lf 1080973869248479290) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 15570763893) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 909811792493494298) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 954848891969896476) (lf 1044957170749915178) (lf 73735)) (node (lf 819750800901554310) (lf 963870381587218472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 8486466160781729382484) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 909801896888844296) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 1116992772475125814) (lf 130849266335814) (lf 5436219409)) (node (lf 62126769446953) (lf 963864884029112364) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401685) (lf 137997836746760) (lf 5973401685) (lf 5973401685)) (node (lf 140754267504860) (lf 1071957875780075532) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14563942551) (lf 1035944471588290644) (lf 14563942551) (lf 14563942551)) (node (lf 4362575917) (lf 864791191127326774) (lf 4362575917) (lf 4362575917)) (node (lf 6376005665) (lf 1130500274231050272) (lf 6376005665) (lf 6376005665)) (node (lf 3408169) (lf 101165136658454) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 7084369465202851627036) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 119853881704506) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084363) (lf 111058526797898) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 101165807747104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 109960223064104) (lf 1044953872617635888) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 954868679756480552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 9150666041026793046100) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 125351036928011) (lf 127558247759952) (lf 10403094675)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1130514566540247052) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 8191327223218675843084) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320429716) (lf 1035947770123173978) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362575905) (lf 963870382929657910) (lf 4362575905) (lf 4362575905)) (node (lf 15504007363) (lf 137999849930790) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 127553415806998) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 85769020981276) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095364) (lf 8486403099391829803072) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7584194661) (lf 138004683096174) (lf 7584194661) (lf 7584194661)) (node (lf 3211631) (lf 999887084515360800) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 8781623044573571514400) (lf 155653)) (node (lf 10625612834976808796176) (lf 7896071240443822080028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127557845983428) (lf 8043735284817523802176) (lf 127557845983428) (lf 127557845983428)) (node (lf 892973) (lf 7969624018563054534664) (lf 892973) (lf 892973))) (node (node (lf 614411) (lf 126453166161960) (lf 107764488208452) (lf 614411)) (node (lf 1417261) (lf 1080969471201902632) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 9150611998930776129622) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 7114014727) (lf 1071984269562069086) (lf 14161207443)) (node (lf 1466515) (lf 8855337969871575646252) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 1130534357749841932) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 7969669061156398088212) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 1035953267681312868) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695649) (lf 981884781439172662) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603345246266892386) (lf 138004279902246) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3277119) (lf 8781650060673777647638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3187075) (lf 127555698212902) (lf 1204359)) (node (lf 1400995) (lf 9150539909450900865052) (lf 1400995) (lf 1400995)) (node (lf 119860392116362) (lf 9150566950839874437184) (lf 119860392116362) (lf 119860392116362)) (node (lf 110620845065368920025317422) (lf 7231844327605877866504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647185) (lf 1080958476085461003) (lf 15570763856) (lf 647185)) (node (lf 15906218125) (lf 1117010363385823272) (lf 15906218125) (lf 15906218125)) (node (lf 121510599237829) (lf 1117018059967381604) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 828750301761896460) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 963875879145439243) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 981879283881033772) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 882786895523250196) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 1026926274868150330) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 96764875636784) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 909828290133966874) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 1071957877793341482) (lf 9463472261)) (node (lf 30239321546787) (lf 954857684640038952) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 963880278534307912) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363561) (lf 972878683709308936) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842271574581133446) (lf 1026920777309929483) (lf 8191327254005001420868) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 7379517379178834346028) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1130484879457419272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058409375531192) (lf 828759097855049740) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12282224791) (lf 954873081225707592) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 1130514567479771162) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 720658409120333846) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 774704901707366428) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 1035944469373550650) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404873) (lf 1130514570298343492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359067) (lf 8191327230915257237530) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 85771235967004) (lf 127555698294832) (lf 1237127)) (node (lf 26940786663433) (lf 105557411708968) (lf 26940786663433) (lf 26940786663433)) (node (lf 663625) (lf 8486484175180238897236) (lf 663625) (lf 663625)) (node (lf 811091) (lf 1044953869933281288) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 109955995090955) (lf 130857453862982) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 1080958476085575724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882121) (lf 1130485979237498892) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018097) (lf 76971183226892) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416458901) (lf 1117009263874179083) (lf 12416458901) (lf 12416458901)) (node (lf 532539) (lf 8412616117599299239990) (lf 532539) (lf 532539)) (node (lf 193519952724000) (lf 87968782614560) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260715) (lf 1071957876451164182) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 8412535038512355262492) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1117018059967332410) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 1130534361910591562) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506533) (lf 1071957877122252832) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 828755801064947750) (lf 155659)) (node (lf 10805813393) (lf 8855301932278463594524) (lf 10805813393) (lf 10805813393)) (node (lf 127557845983368) (lf 8855392024062220468288) (lf 127557845983368) (lf 127557845983368)) (node (lf 1957999) (lf 666607517010395144) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 136348502523944) (lf 1071964475802632260) (lf 1663115)) (node (lf 33538124898317) (lf 1026930672914726952) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134467) (lf 1117010363385987158) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 675616914617319436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 131950724382778) (lf 1220629) (lf 1220629)) (node (lf 1466517) (lf 8412670155297269645356) (lf 1466517) (lf 1466517)) (node (lf 1558297154224275530) (lf 1130494775867523092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 8781343814799604269076) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 1080989262411497483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441873568) (lf 8855464076158700388406) (lf 140750441873568) (lf 140750441873568)) (node (lf 15638241507) (lf 1130511270018580522) (lf 15638241507) (lf 15638241507)) (node (lf 3440961) (lf 720660607472500762) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3416479) (lf 972868784883367974) (lf 1335435)) (node (lf 12013854883) (lf 8855419025868775440412) (lf 12013854883) (lf 12013854883)) (node (lf 5436432397) (lf 1035933474525855808) (lf 5436432397) (lf 5436432397)) (node (lf 131957436235950) (lf 7231871349203642138632) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 100064618299446) (lf 1071975470918910040) (lf 1302673)) (node (lf 3288719399) (lf 1080983764853276712) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 1117024657037197418) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1693419988264583256) (lf 720652911562194956) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 1026926274868150283) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 8855464070661142249516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 137998776270870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 127553281507348) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025429) (lf 1117024658043895920) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042021443) (lf 1116998268757737530) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 138004279984176) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440973) (lf 127555698114586) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 127554757902378) (lf 10000375941)) (node (lf 56628540137507) (lf 1035922479140667432) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 1035937872572366920) (lf 5302214727) (lf 5302214727)) (node (lf 141303419314353) (lf 882780299124572168) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473613) (lf 100062672109575) (lf 972888576092618822) (lf 3288473613)) (node (lf 1450033) (lf 8412535047308448284716) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101266) (lf 1130494775062216712) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 208914994790460) (lf 882806691430170636) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026205551422750854) (lf 1035937872303685643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840811) (lf 1116992771199549494) (lf 3959840811) (lf 3959840811)) (node (lf 1004422578034032798) (lf 999883787524096026) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 8043555121041219354652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 981902372551442490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 138002265882694) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490139) (lf 828753601639006240) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926016521) (lf 94567328481320) (lf 972874282441424944) (lf 40134926016521)) (node (lf 162730942472200) (lf 119852807700520) (lf 162730942472200) (lf 162730942472200)) (node (lf 663569) (lf 8855464092651374805076) (lf 663569) (lf 663569)) (node (lf 2056439) (lf 5903624713299868942348) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 116557561364538) (lf 8191327257303536304202) (lf 1543675923)) (node (lf 132503030833297) (lf 7896071249239915102252) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901705) (lf 1130494775330652172) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 909804095912099852) (lf 3162371) (lf 3162371))) (node (node (lf 14564139157) (lf 1035945571099918422) (lf 14564139157) (lf 14564139157)) (node (lf 483383) (lf 8043735279319965663286) (lf 483383) (lf 483383)) (node (lf 6778806339) (lf 138004279853088) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 972859988790263830) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 864776894657544220) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 131948912394298) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355929156955920744490) (lf 16846225488) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 8781532972581023940640) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 792724799251415078) (lf 548883)) (node (lf 864779649745649808) (lf 8043681221830785957916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7181262915) (lf 8486466149786613104704) (lf 7181262915) (lf 7181262915)) (node (lf 62129856929839) (lf 7231799291609604079624) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 80999653353768227677749252) (lf 94567328596012) (lf 15570763846) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 963886874261880872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8043744303020015894674) (lf 8855464095949909688410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 6272586616372495335436) (lf 974935) (lf 974935))) (node (node (lf 1243039678052057092) (lf 900825483422728199) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3691405351) (lf 9150539918246993887276) (lf 3691405351) (lf 3691405351)) (node (lf 12765570287405265141786) (lf 1130514567077117972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040516) (lf 1130522265135022122) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 828753601236353050) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1044953871946547238) (lf 1597603)) (node (lf 1417379) (lf 8855464061865049227292) (lf 1417379) (lf 1417379)) (node (lf 5436383245) (lf 1116998268758081600) (lf 5436383245) (lf 5436383245)) (node (lf 131407076245678) (lf 828759097586614280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 864791188308672523) (lf 107757508804676) (lf 1433739)) (node (lf 385067) (lf 1117018059967332392) (lf 385067) (lf 385067)) (node (lf 1761367) (lf 137999850315814) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 747674508655378444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836371475) (lf 105562176831552) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515703) (lf 1080958476085968940) (lf 1515703) (lf 1515703)) (node (lf 121510666338460) (lf 1130534358420930582) (lf 121510666338460) (lf 121510666338460)) (node (lf 3162395) (lf 1071984264596013076) (lf 3162395) (lf 3162395))) (node (node (lf 33537050976269) (lf 900805692213231644) (lf 33537050976269) (lf 33537050976269)) (node (lf 6778691653) (lf 1026930672914726970) (lf 6778691653) (lf 6778691653)) (node (lf 1071984270166999206) (lf 118759604789336) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375445) (lf 84667764621338) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 85771235573788) (lf 127554757984298) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 100059450884136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1117002666804592712) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 74772159971336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957257) (lf 1080963975456096310) (lf 118753162035270) (lf 5435957257)) (node (lf 35737416605737) (lf 864785690750566444) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101206) (lf 1130511267736879112) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2105581) (lf 972878683977744396) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 963886877818667092) (lf 14563860629) (lf 14563860629)) (node (lf 4362575931) (lf 8043645207327418089526) (lf 4362575931) (lf 4362575931)) (node (lf 1004422578034032798) (lf 1130494776672829472) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260711) (lf 8191147084731138834454) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 8855211860285916020764) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834058006599) (lf 1117010363385823290) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 138003608223814) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408225) (lf 792721500045443104) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152083120300038) (lf 9328607272) (lf 972874282441506864) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 131948912001064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 119855827861562) (lf 999917870841004112) (lf 3422773267)) (node (lf 1080961229026328720) (lf 864785693569187884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384969) (lf 101164465954828) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 999876089399083020) (lf 3285391) (lf 3285391))) (node (node (lf 14564139145) (lf 1117010363385823243) (lf 14564139145) (lf 14564139145)) (node (lf 450591) (lf 9150539923744552026166) (lf 450591) (lf 450591)) (node (lf 15504023779) (lf 101166210785318) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 1044946174291296278) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 981870486714007580) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 1130534362850115672) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 909815091028377632) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 909828290939273254) (lf 1138821)) (node (lf 6644097059) (lf 7896161312436369653788) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960551) (lf 828747002958528520) (lf 7449960551) (lf 7449960551))) (node (node (lf 774704907479523466) (lf 900814492534374444) (lf 999910180299456586) (lf 774704907479523466)) (node (lf 11611234445) (lf 1080980466318344232) (lf 11611234445) (lf 11611234445)) (node (lf 12544308436063486623764) (lf 1080983764853407834) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 693631313797922828) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 954868679756480519) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 8855401020266358947884) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1130488178931875862) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 1044931880505704468) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 1080990361923141643) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624713411) (lf 900825483422728250) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 101166881873968) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 8191120065332397817882) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 101166478917674) (lf 1409359877)) (node (lf 1876141) (lf 9150666010240467468316) (lf 1876141) (lf 1876141)) (node (lf 1495254455284219916) (lf 954873079279550536) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1657386792662171728) (lf 882806691161735176) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1695879) (lf 954863185889493046) (lf 909834882237677636) (lf 1695879)) (node (lf 909359) (lf 136347495776296) (lf 909359) (lf 909359)) (node (lf 47834326425623) (lf 138002266234954) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315186392) (lf 765688907164893196) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256777044239291965446) (lf 1080969471201902603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 900819985864540214) (lf 16711622839) (lf 16711622839)) (node (lf 6376054863) (lf 1130500273828397082) (lf 6376054863) (lf 6376054863)) (node (lf 3293467) (lf 7969687076654419230742) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 1026906483658653724) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 1117002666804314170) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789404901) (lf 16846225592) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490133) (lf 7969903251635556663322) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 954848892238331932) (lf 101166881488944) (lf 188423)) (node (lf 1035923583015338118) (lf 981884780365135912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 963886875604074580) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 972852292208951304) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 105562176487482) (lf 127557845057606) (lf 9731940489)) (node (lf 62125695639569) (lf 981879282807029804) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603593) (lf 1130525561388253192) (lf 48934106603593) (lf 48934106603593)) (node (lf 974959) (lf 882782497476739084) (lf 974959) (lf 974959))) (node (node (lf 12416376969) (lf 1035944469373550603) (lf 12416376969) (lf 12416376969)) (node (lf 4362575901) (lf 8855301946572114755638) (lf 4362575901) (lf 4362575901)) (node (lf 5973352481) (lf 138001058627616) (lf 5973352481) (lf 5973352481)) (node (lf 3457321) (lf 101165136740374) (lf 3457321) (lf 3457321))) (node (node (lf 270367) (lf 7379517370382741323804) (lf 270367) (lf 270367)) (node (lf 98530627489893313900199942) (lf 1080983764853276730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 138002265931850) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 101165807829024) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138699) (lf 116557292929064) (lf 8781623053369664536624) (lf 1138699)) (node (lf 783720904639398026) (lf 963875879145439272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 9150566962934502342742) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 666609716033650700) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 125353654517818) (lf 1071978764487606352) (lf 12013707411)) (node (lf 3959873587) (lf 7896107278036934131756) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 76973666336780) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1044953870201716748) (lf 3514795) (lf 3514795))) (node (node (lf 972878684649324680) (lf 1035947767908483083) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362477601) (lf 8855401025763917086774) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 1071939182068891670) (lf 3522875) (lf 3522875))) (node (node (lf 35736342749213) (lf 1080949679992553500) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107668906181) (lf 900825485704495168) (lf 128107668906181) (lf 128107668906181)) (node (lf 925805) (lf 5460866824533992112136) (lf 925805) (lf 925805)) (node (lf 3244399) (lf 127554086895648) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 8781650066171335786528) (lf 286725)) (node (lf 10805829789) (lf 8043645193033766928412) (lf 10805829789) (lf 10805829789)) (node (lf 118760746287240) (lf 8412670166292385923136) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175177957) (lf 828743704423596040) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 9329000488) (lf 972885284000301124) (lf 1155211)) (node (lf 33538393350187) (lf 1116998268757737512) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916739) (lf 1035945569153761366) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 7114014731) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 1130485979774369812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 828747003763834900) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 1035953265466703883) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 8855419040162426601526) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603340847750594628) (lf 1130534359494672422) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3309887) (lf 1071984264730230806) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1071957877524906022) (lf 1335431)) (node (lf 1466531) (lf 8412697168098940895260) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1026926275271098432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 720650711867850760) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723245044590002182) (lf 1080958477897957420) (lf 130854232637520) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1026940568519524392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 9150666049822886068324) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 7231844329804901122060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220741) (lf 981890277923356683) (lf 1220741) (lf 1220741)) (node (lf 828762948696850582) (lf 8855419034664868462636) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 137998776188950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 882786896194338836) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 131950724382826) (lf 18143888236557) (lf 18143888236557)) (node (lf 1017928978064244931) (lf 1035933474257109050) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108608643239) (lf 138000521101360) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 101165405175834) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 9328607239) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 30239724216359) (lf 963864884028997672) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 8855401035659521736776) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 999900281473581064) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 1026920779927552054) (lf 1044953873959813188) (lf 1187857)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038389123694614) (lf 1130485978969063432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056411) (lf 792710504929165324) (lf 2056411) (lf 2056411))) (node (node (lf 14429708439) (lf 963880280480464968) (lf 14429708439) (lf 14429708439)) (node (lf 4094124083) (lf 1035927976698921014) (lf 4094124083) (lf 4094124083)) (node (lf 6376054815) (lf 84670247731226) (lf 6376054815) (lf 6376054815)) (node (lf 3178785) (lf 7969714098252183502870) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682645) (lf 7084324429206577840156) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276696404162) (lf 116555346772026) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915977) (lf 1130522266879852612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 1044953871141240858) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1071957878195994672) (lf 1368199)) (node (lf 162730942472230) (lf 109955995090984) (lf 162730942472230) (lf 162730942472230)) (node (lf 7583965257) (lf 8855419056655101018196) (lf 7583965257) (lf 7583965257)) (node (lf 811059) (lf 1044957168468213768) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 109960491499578) (lf 972888576092667978) (lf 11879587985)) (node (lf 132503030849709) (lf 1116987273641410604) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385289) (lf 1130488178260787212) (lf 5973385289) (lf 5973385289)) (node (lf 17249018049) (lf 972854491232124940) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942549) (lf 1117009265149542484) (lf 14563942549) (lf 14563942549)) (node (lf 532535) (lf 900819988146356278) (lf 532535) (lf 532535)) (node (lf 1859683) (lf 137999447359520) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 882787995705966614) (lf 3309867) (lf 3309867))) (node (node (lf 253975) (lf 8486322014807327686684) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 126450951569466) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475786) (lf 138003205521488) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539301) (lf 882793492593016864) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 1044928583178731558) (lf 286731)) (node (lf 12953329821) (lf 9150449837458353291292) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7969660047360073564168) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 819749693805658123) (lf 12348686406) (lf 1155085)) (node (lf 59926403964941) (lf 1035937872303685672) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7453160222693544607756) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 136348502523962) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515669) (lf 8486457131592242069548) (lf 1515669) (lf 1515669)) (node (lf 1558297154224275482) (lf 1130496974890811412) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1080989264223535204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441808032) (lf 9150611981338590085174) (lf 140750441808032) (lf 140750441808032)) (node (lf 15906709733) (lf 138000118366250) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 7969714100451206758426) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3441021) (lf 999890383050244134) (lf 1597579)) (node (lf 15235080355) (lf 9150566931048665137180) (lf 15235080355) (lf 15235080355)) (node (lf 5033730061) (lf 8855473088855513284672) (lf 5033730061) (lf 5033730061)) (node (lf 1080995317645164718) (lf 747672310303211528) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 100059450884107) (lf 127558248497246) (lf 1433745)) (node (lf 401455) (lf 1117012562409111592) (lf 401455) (lf 401455)) (node (lf 972894631594852500) (lf 137997837049864) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 206716307161204) (lf 7969714092754625363980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295474325) (lf 1035933476472012864) (lf 14295474325) (lf 14295474325)) (node (lf 1107986675685179542) (lf 9150611975841031946284) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853205) (lf 1130522263792844822) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 972858889278717972) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 1117024657037197323) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704851525) (lf 954873077803057210) (lf 5704851525) (lf 5704851525)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 1071957876719599642) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 819740903416971292) (lf 7969903260431649685546) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 94565113888808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 8855473093253559795784) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837160) (lf 7969876220142187741192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5435957261) (lf 100062672109579) (lf 999910174259494982) (lf 5435957261)) (node (lf 35737416622121) (lf 819749697295401004) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917878962176150) (lf 1130496974085505032) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105595) (lf 101164465569804) (lf 2105595) (lf 2105595))) (node (node (lf 10805764245) (lf 1080973870792310856) (lf 10805764245) (lf 10805764245)) (node (lf 3959840795) (lf 7379562420672666271798) (lf 3959840795) (lf 3959840795)) (node (lf 122610177982622) (lf 1130525562596212762) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162407) (lf 1044928582104989718) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 8412490002516081475612) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026937276495052932) (lf 1026938369496236090) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803273) (lf 7852392518) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539291) (lf 747685503771656224) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061023700435124228) (lf 100064618266664) (lf 999895880608301104) (lf 9740061023700435124228)) (node (lf 1400875) (lf 125351036928040) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 9150611997831264501844) (lf 7583965257) (lf 7583965257)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 117656804573242) (lf 1044953874362466378) (lf 1812111379)) (node (lf 132504104607889) (lf 8043645201829859950636) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441764553) (lf 1130496974353940492) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 1035945568885194763) (lf 12416458889) (lf 12416458889)) (node (lf 483375) (lf 8486457137089800208438) (lf 483375) (lf 483375)) (node (lf 6778806307) (lf 1130534359092019232) (lf 6778806307) (lf 6778806307)) (node (lf 3522861) (lf 127553415725078) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 900805692213379100) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 136347495776314) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164155175485482) (lf 130849736343632) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457383) (lf 972865486348402720) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 8781442903887011250214) (lf 548899)) (node (lf 1335331) (lf 900805694495195164) (lf 1335331) (lf 1335331)) (node (lf 7181393995) (lf 963875880487796800) (lf 7181393995) (lf 7181393995)) (node (lf 7584211047) (lf 675614716265152520) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 864785690750451719) (lf 130854232637510) (lf 6346382602072256233604)) (node (lf 11068532865974057410572) (lf 981901273039798312) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1744981) (lf 9150612001129799385178) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 828747003226963980) (lf 974903) (lf 974903))) (node (node (lf 1243039678521843716) (lf 900825487650652224) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 3691307031) (lf 8043744281021662281772) (lf 3691307031) (lf 3691307031)) (node (lf 122610379350219) (lf 137998642053140) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 7969759133148945661972) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 126450951569419) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 1080963973644107830) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 828755800259641370) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1044957170481479718) (lf 7158066364012550996100)) (node (lf 15369347235) (lf 9150611967044938924060) (lf 15369347235) (lf 15369347235)) (node (lf 7315431437) (lf 9150666030031676768320) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 7231916385199915925512) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 864791193341919286) (lf 972885277557702724) (lf 1695883)) (node (lf 7449468971) (lf 1080990361923141672) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 138000118751274) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185305) (lf 7453232280287582666764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47832447049751) (lf 105560230330379) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130491477735243802) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 5903651740395191353366) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799962124) (lf 954848888546983964) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5704818693) (lf 1035937872303685690) (lf 5704818693) (lf 5704818693)) (node (lf 1108013067185963174) (lf 138003206307928) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391829) (lf 127553684160538) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 864776894657298443) (lf 1044953872214982698) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 9150666034429723279432) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731804336) (lf 972852292208869384) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 122052099571782) (lf 3288604689)) (node (lf 62125695672361) (lf 900814488306401324) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 137997836664840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105565) (lf 999900281742016524) (lf 2105565) (lf 2105565))) (node (node (lf 10805764233) (lf 981901273039798283) (lf 10805764233) (lf 10805764233)) (node (lf 4094124077) (lf 8412580088802280210486) (lf 4094124077) (lf 4094124077)) (node (lf 6376071249) (lf 1130496975696117792) (lf 6376071249) (lf 6376071249)) (node (lf 3309863) (lf 1044931880639922198) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1026940568519524410) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465800) (lf 16846225478) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440993) (lf 7969786161343779700768) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9731907717) (lf 105562176487464) (lf 127555160637488) (lf 9731907717)) (node (lf 90068884532267570048622602) (lf 136347495383080) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1080980466318524500) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7231790286609372577804) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 119852807700491) (lf 127557845057616) (lf 5570256915)) (node (lf 1080969475564880016) (lf 8855301941074556616748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885015) (lf 1130511268005314572) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 127552744718348) (lf 3318163) (lf 3318163))) (node (node (lf 828750302433935496) (lf 1117010364661170262) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417493144888000542) (lf 8043744286519220420662) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15369789635) (lf 138001058676774) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 972859988790345750) (lf 3359035) (lf 3359035))) (node (node (lf 14966579351) (lf 1026906483658801180) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 8043681241621995257920) (lf 48933166948361) (lf 48933166948361)) (node (lf 893035) (lf 138004280361054) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 7969903254934091546656) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 101166210482214) (lf 1204357)) (node (lf 3422904355) (lf 8043735265026314502172) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 8486484164185122619456) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 693629114774667272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 774704907278172292) (lf 954857688062918700) (lf 127556906319946) (lf 774704907278172292)) (node (lf 130303739125901) (lf 1117009263874179112) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 9150666044325327929434) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 7969687071156861091852) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 954868679756480523) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1130491477466808342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 101165002440724) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1080990363735162982) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 138001058758704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 1044928582373425178) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 972878685991010346) (lf 4630585349)) (node (lf 1876101) (lf 94561892663336) (lf 1876101) (lf 1876101)) (node (lf 1495254454881517580) (lf 8855392028460266979400) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1657386792662171696) (lf 101164197134344) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433759) (lf 963870384875814966) (lf 972885277557784644) (lf 1433759)) (node (lf 11879702699) (lf 1117024657037197352) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 16845283408) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315186360) (lf 7453250294686092181516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581241) (lf 954863182198292534) (lf 1581241) (lf 1581241)) (node (lf 778327) (lf 138001058578458) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 1044919786011836438) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 1080949679992406044) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 963886874261880890) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 130854232694894) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 972862187813601306) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 963856091224653852) (lf 101166881570864) (lf 319495)) (node (lf 1035927981061849222) (lf 1026920777309929512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130856783569098) (lf 8855401042256591503444) (lf 130856783569098) (lf 130856783569098)) (node (lf 958515) (lf 999873890375827464) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 105557411708939) (lf 1071975465952673862) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1026915279751823404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 138004279656456) (lf 66526426882133) (lf 66526426882133)) (node (lf 974943) (lf 882782498147827724) (lf 974943) (lf 974943))) (node (node (lf 14563860617) (lf 116557561544788) (lf 14563860617) (lf 14563860617)) (node (lf 4094009373) (lf 9150449851752004452406) (lf 4094009373) (lf 4094009373)) (node (lf 193520355442768) (lf 1130511269347491872) (lf 193520355442768) (lf 193520355442768)) (node (lf 3162411) (lf 972878684648833046) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1117012562409111610) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 1130522267282505802) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 972878685319921696) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 117656804573224) (lf 1071984266475061296) (lf 106507)) (node (lf 95669055742090) (lf 981890277923356712) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 126452897726522) (lf 130857453862992) (lf 14161191059)) (node (lf 3691405347) (lf 8043681230626878980140) (lf 3691405347) (lf 3691405347)) (node (lf 16711885001) (lf 137998105182220) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 8781623033578455236620) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429704) (lf 119856096428122) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187618913386528) (lf 9150548930943806783542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1035953273856082082) (lf 137999850012710) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162431) (lf 8191327228716233981974) (lf 3162431) (lf 3162431))) (node (node (lf 2214846493) (lf 1116978477548388380) (lf 2214846493) (lf 2214846493)) (node (lf 119310502109321) (lf 8855337980866691924032) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584194605) (lf 5682227753418909384712) (lf 7584194605) (lf 7584194605)) (node (lf 3285391) (lf 1071944679627030560) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 1071984265401319456) (lf 548869)) (node (lf 106113677910173) (lf 8412580074508629049372) (lf 106113677910173) (lf 106113677910173)) (node (lf 127556839309448) (lf 8486457142587358347328) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175177901) (lf 7231790284410349322248) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 131950455947304) (lf 999906881764573252) (lf 1269899)) (node (lf 26941055131661) (lf 954873077803057192) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 8855473100950141190230) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 6272568601973985820684) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 9329000506) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 7896161321232462676012) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 693635711844433940) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 125351439925259) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115221553312) (lf 9150566945342316298294) (lf 106115221553312) (lf 106115221553312)) (node (lf 1603345245797105732) (lf 1130500274902138922) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3350935) (lf 6272613645666841002010) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3375485) (lf 882796791798988838) (lf 1597575)) (node (lf 1859747) (lf 8486484144393913319452) (lf 1859747) (lf 1859747)) (node (lf 5436432453) (lf 8855464081656258527296) (lf 5436432453) (lf 5436432453)) (node (lf 132507192058031) (lf 720650712538939400) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 999917876880851032) (lf 1187979)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1117019159479009382) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 720652910891106316) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 981890281211904064) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685277862) (lf 9150566939844758159404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 1130514567211335702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 81369229738004) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477275) (lf 136347495776267) (lf 33537319477275) (lf 33537319477275)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1130522265537675312) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 972878684917268506) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122437) (lf 109960223064075) (lf 93463857643562) (lf 1122437)) (node (lf 56628540153895) (lf 981879282806915112) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 9150548940839411433544) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363505) (lf 127555697967112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 8781623064364780814404) (lf 1140957193)) (node (lf 16040452263) (lf 7896026213243641315372) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1130488177992351752) (lf 119311441748119) (lf 119311441748119)) (node (lf 958525) (lf 792710505600253964) (lf 958525) (lf 958525))) (node (node (lf 14429905047) (lf 1026930675263766600) (lf 14429905047) (lf 14429905047)) (node (lf 4094124075) (lf 100062672142390) (lf 4094124075) (lf 4094124075)) (node (lf 122610245099727) (lf 137999044706330) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 8191075027137100775446) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682637) (lf 7379472334386467536924) (lf 121506840682637) (lf 121506840682637)) (node (lf 954873085387358340) (lf 1080980466318344250) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803301) (lf 1130525565414785092) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440987) (lf 8781623041275036631066) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 882802289357127728) (lf 1122313)) (node (lf 162730472685576) (lf 116553870164008) (lf 162730472685576) (lf 162730472685576)) (node (lf 5436416017) (lf 9150566961834990714964) (lf 5436416017) (lf 5436416017)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 792721505079361672) (lf 116557292929082) (lf 999910174259544138) (lf 792721505079361672)) (node (lf 132504104607919) (lf 7379562415175108132908) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901717) (lf 720652914045222924) (lf 8120901717) (lf 8120901717)) (node (lf 17248952513) (lf 127552744636428) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416360585) (lf 981902375571374166) (lf 12416360585) (lf 12416360585)) (node (lf 532527) (lf 8855337975369133785142) (lf 532527) (lf 532527)) (node (lf 6913040483) (lf 1130522264463933472) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 1044942875756363798) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 819740901202378780) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1080990361923141690) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475754) (lf 122053643190352) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359079) (lf 7453367399271520305184) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 828759099599880230) (lf 548875)) (node (lf 106113677893777) (lf 7822320292945868685340) (lf 106113677893777) (lf 106113677893777)) (node (lf 6107553867) (lf 8043744292016778559552) (lf 6107553867) (lf 6107553867)) (node (lf 7584211051) (lf 1044916486537379848) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946296333) (lf 819749699509993516) (lf 118759604551750) (lf 1946296333)) (node (lf 11068532865974057410602) (lf 1080973869248479272) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 675616915288408076) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 136347495383051) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12349489300) (lf 954857686116761644) (lf 12349489300) (lf 12349489300)) (node (lf 1558297154224209946) (lf 1130500273425743892) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 720657309608706068) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 1117018060974129252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027619828400288) (lf 1035927976967716918) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638241477) (lf 1130514568553513002) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 8191075029336124031002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3473789) (lf 127554489548838) (lf 1335443)) (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 7315480589) (lf 9150620994035402981440) (lf 7315480589) (lf 7315480589)) (node (lf 131957436039342) (lf 7969741112153366380552) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695889) (lf 100064886734902) (lf 1071978769453793374) (lf 1695889)) (node (lf 7449485359) (lf 1035953265466703912) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 137998105485324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583256) (lf 8781370831999322030092) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 1035933474257109003) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 1035922479409578028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853149) (lf 1130525562327777302) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 127553281589268) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 774704900767809564) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778593349) (lf 963880277192015930) (lf 6778593349) (lf 6778593349)) (node (lf 1108016365787996386) (lf 138002266783818) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490125) (lf 882790194729222170) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 85770967138332) (lf 1044946175633473578) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1080958476085461032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 9150620998433449492552) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107210014896) (lf 1044942874816839688) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731785) (lf 100064887128118) (lf 127556905418822) (lf 2214731785)) (node (lf 62125695688745) (lf 8855256905078282829868) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571222) (lf 1130500272620437512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 909828289194442764) (lf 2056429) (lf 2056429))) (node (node (lf 10134659209) (lf 1117002667811340360) (lf 10134659209) (lf 10134659209)) (node (lf 3959775259) (lf 7822284278442500816950) (lf 3959775259) (lf 3959775259)) (node (lf 122610177917086) (lf 138004279803930) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 828759098526138390) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 8486276978811053899804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026937276696404100) (lf 1035945568885194810) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117024664621465828) (lf 16844980294) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 828759099197227040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 100064886702120) (lf 127555160555568) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 126450682773544) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416017) (lf 1035944469642133588) (lf 5436416017) (lf 5436416017)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 117653516009483) (lf 8781623067663315697738) (lf 1812127763)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384981) (lf 792710508083281932) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 14563942537) (lf 1080981567373705302) (lf 14563942537) (lf 14563942537)) (node (lf 483359) (lf 954863183674900534) (lf 483359) (lf 483359)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 909809593470238742) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 954848888547131420) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 1117024657037197370) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 138004682096720) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 127554086813728) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8855337961075482624028) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 8855401031261475225664) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 7969669054559328321544) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 864785695515344940) (lf 111063023091786) (lf 702640716170477700)) (node (lf 11879686315) (lf 1026937269984591912) (lf 11879686315) (lf 11879686315)) (node (lf 48933972254741) (lf 1035947768177016922) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 693631313126834188) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220755) (lf 900825483422728203) (lf 1220755) (lf 1220755)) (node (lf 7986405415) (lf 8412679162496524402732) (lf 7986405415) (lf 7986405415)) (node (lf 122610379350171) (lf 1130525562193559572) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 1044928581970771988) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 126453166194790) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 1116992771199942710) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 138004279935018) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 7453250302382673575962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3383707) (lf 828759099868315690) (lf 1089541)) (node (lf 1876131) (lf 9150620974244193681436) (lf 1876131) (lf 1876131)) (node (lf 1495254455284219972) (lf 7896161336625625464904) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 62129856946225) (lf 792708306576998408) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302663) (lf 900819990092513334) (lf 127556502732868) (lf 1302663)) (node (lf 385063) (lf 1117019159478976552) (lf 385063) (lf 385063)) (node (lf 52232775720983) (lf 138001863581764) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185273) (lf 747674509326467084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256632915856606773254) (lf 105562445267008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 9150666019036560490540) (lf 12953526455) (lf 12953526455)) (node (lf 6376087639) (lf 1130494776270176282) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 828747003898052630) (lf 3244315) (lf 3244315))) (node (node (lf 10478020865789331144716) (lf 963856087935942684) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853827) (lf 109958276907066) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365787996326) (lf 138003608961118) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3424597) (lf 1071941381092065306) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 8781623050071129653290) (lf 1105927)) (node (lf 127005875298467) (lf 900819985864507432) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 8412679184486756958292) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011597586608) (lf 127552476200968) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5436088337) (lf 1116992771199516683) (lf 15569911878) (lf 5436088337)) (node (lf 62126769446957) (lf 954857684640153644) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 127555697999884) (lf 1941725) (lf 1941725))) (node (node (lf 12416458903) (lf 1026937272333533268) (lf 12416458903) (lf 12416458903)) (node (lf 4094124061) (lf 8486367065097252634678) (lf 4094124061) (lf 4094124061)) (node (lf 6376071201) (lf 792721503199559712) (lf 6376071201) (lf 6376071201)) (node (lf 3326247) (lf 882806692101259286) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 819740897981153308) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1035947767908483130) (lf 56630687883331) (lf 56630687883331)) (node (lf 1117024664621449416) (lf 138004682096710) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490145) (lf 8781442900588476366880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490069641) (lf 105557411561483) (lf 8191327243009885143088) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 900825483422728232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1117009263874359380) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 666609715362562060) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 119856096297018) (lf 1071975465952673872) (lf 10134659219)) (node (lf 1080969475564863632) (lf 9150449846254446313516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762026697) (lf 137998105100300) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 1071933684510752780) (lf 3350935) (lf 3350935))) (node (node (lf 972865490509791368) (lf 1026940568519524363) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581121) (lf 8412679167994082541622) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 999881586957221910) (lf 3391803) (lf 3391803))) (node (node (lf 999887088878043286) (lf 1035913683047759900) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 48933703852041) (lf 8412616123096857378880) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 972865486348484640) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 972878685722574886) (lf 1335429)) (node (lf 6644129827) (lf 8486457122796149047324) (lf 6644129827) (lf 6644129827)) (node (lf 113263322349706) (lf 981890278997311552) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449960527) (lf 7969687068957837836296) (lf 7449960527) (lf 7449960527))) (node (node (lf 139275) (lf 1035922479140667403) (lf 118759604551760) (lf 139275)) (node (lf 11879686285) (lf 1026938369496236072) (lf 11879686285) (lf 11879686285)) (node (lf 12544308436063486509076) (lf 9150621013826612281444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130775) (lf 8191048000041778364428) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 954868683447631936) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 101165002522644) (lf 3178773) (lf 3178773))) (node (node (lf 981871590588432522) (lf 1117019160485757030) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 963875879145439290) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 138000521019440) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 8781415875692177211418) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 999900283755282474) (lf 1409392645)) (node (lf 125355869618308) (lf 864785690750451752) (lf 125355869618308) (lf 125355869618308)) (node (lf 1495254455284170764) (lf 9150539933640156676168) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 13577312605488510795824) (lf 909828288926007304) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1695903) (lf 963870385144250422) (lf 127556502814788) (lf 1695903)) (node (lf 11879702695) (lf 819749694074175532) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 138003608412254) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 7969759128750899150860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282159251) (lf 1116998268757737483) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 963870381587251254) (lf 16711688377) (lf 16711688377)) (node (lf 6376054815) (lf 1130511268944838682) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 828750302432985110) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 1116978477548240924) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 981901273039798330) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 138004682702958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424599) (lf 999883785980477466) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 981870489734168604) (lf 972878686393663536) (lf 581639)) (node (lf 1035927981531652230) (lf 1080963973643681832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843434569) (lf 9150548947436481200212) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 127552476282888) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 105562444922938) (lf 127558247759942) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1035922479140782124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401673) (lf 1130534357481406472) (lf 5973401673) (lf 5973401673)) (node (lf 909407) (lf 7969876222341210996748) (lf 909407) (lf 909407))) (node (node (lf 14564139159) (lf 1080980467862077524) (lf 14564139159) (lf 14564139159)) (node (lf 4362559543) (lf 7822320307239519846454) (lf 4362559543) (lf 4362559543)) (node (lf 193520355442720) (lf 137999447277600) (lf 193520355442720) (lf 193520355442720)) (node (lf 3195179) (lf 999900282413105174) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 7896026204447548293148) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 125351439925306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 1130525565817438282) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 999900283084193824) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 126452897726504) (lf 107764488126532) (lf 221195)) (node (lf 94569476931722) (lf 1026926274868150312) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 1026938369899003990) (lf 5839151123) (lf 5839151123)) (node (lf 1126035161941164210) (lf 8191020978444014092300) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403111059) (lf 126450682773515) (lf 8781650096957661364312) (lf 10403111059)) (node (lf 1499315) (lf 8412616112101741101100) (lf 1499315) (lf 1499315)) (node (lf 1117012018962530504) (lf 1130522263121756172) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211529) (lf 1071984264059142156) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320413320) (lf 1117012562409111563) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288670369) (lf 8412697182392592056374) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1130522264866586662) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 1044953870872805398) (lf 3211583) (lf 3211583))) (node (node (lf 2214830097) (lf 7379562406379015110684) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 893029) (lf 7231754255613330292744) (lf 893029) (lf 893029)) (node (lf 3309935) (lf 8191327234213792120864) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p37436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e40ce9195037607cc933926d0d9a0e2c335867502460d0c0b584cf06d61b145c18b6f172e2de42a184dd1be1058e1c4816307194a26933926d067a34f2943c6cd02c2059c1c5528582a24a0e0a6838aa4f3241c933926d067a1b143668d3d24f20e2a37dc6fb0f754a0615f8808a2bb45742af527d8da202f405581eb24fa0bba93fc6890d5949f614f81d2a4f720e43e2c82b0f8949e60f5820d0335206640d8818a4ef1c6c052527582160c3a3dac82b0f6949ce090830ea4d30cf41c5526786ee49a493352718c722faa937cae106c62bca936d269174d49ae02e91a7049a482469c526986d60d8c5ac526786ca2d1a932c08704fe09f401780bd2329492e9258d1aa4c707ac8ea51a583e24692930c0870d8a03e40df819ca3bf03748ef47218e42209437f525f9a7217846a1454d8a9a331a92ec6cd0d9e116c32b862ea4b70aa41558d6ea4b3116c2a7525788a235e292ac0db2439494e05580b123314946928925319c2068c6725253835e069468352519a1234d40d48ce8a49f18ac319863508820b82926cd6103b2349a379c6f30c41492e09b80ef01d6341a310c05d0e321d4c052862104a949261399247814a472c3af475d90461d72922c2170b320952921c8130ea1490609b8d20a47f03440658cc0a47b1d24380c8130e0148ae02e8263245547de2f08d7a8de31bc48fb523b88a635e291cc05b014a47b409e523782da332a91ac6c5096612f42a98d80a46703640524775906e1dd2918c6c5245f022c210522d81aa0344664522b807601b2914cd7b0b32372a913c8250e15468e8d182dea24f34dc2cc8d40901b19a43659127101946de2c18669236e1f6a912c04d0129486690c921ca4471d3c910c8250ebd47ae8f58750a43f013c04c521d810a010c04a521b8c1e2f9290cc6d102aa053c0e651e58da2010c02281d08def113c2298dca8deb1e7405286f70e391bb63a687550dda1bd437e879b23c9485e38b80a4a3c3478415786c523c634e46c68d91199a114c31c8c9917ce061c90ac0a50e261c5c37686f10dfa1e5c8f2d1e500e1484e1c99211814a0f7438b920f90261e5a906c29b04f9482e02e805f1af1482610a8280a40f085c12752059b3e1664901c39507c148066cf91ff872a12f41f051fd805e0a028fdd1d51ab147e62298d9ea34b021c8d251f78e5604da8fac0ef23d147ce0368003026d0b8617080a4a3cf479c2248cd8a3e347b405251e9a3d202928f7c8130e5530b6618861b185947b639591eb90261c5a8f4c6f30e31479e15791e119b2029431c82e18e360b843b8c6f50ee1479600383dca3c701fc0408d38a3c303640688cd8a3bf02140e19198a3bb208c39351db814a467e8cf86fc8e731ff439c51d986ee080a379c6f30e5a04da8ced19d1bdd475e0ef8136a3ab06f48e251d382c20c3a8e8c8230e99473e4128734a39b088c140479390461e4a8e5c8250e29472606a91c7840602948cf8744a38b1b148e1c0870335466e8cd81a5010a340a8e0c0ab05dd46fe39687fd0ea546f609b806d0e4e208c37e51bb8406043c3a391b9904a1c828dbc837101946d606b8deea3671bd43aa51b182da337a8d7c82b0fe146b63aa80a50dea1c6a8d2c6c5234946ae38686f10e46043a8d4c0872349469e10b824ca34b03fc0cf42dd85ba468e05291a18ede467e4118712a33b036416e876f0dda1c4c05284451bad466e0d081a3034a34646819199809602528cbc4511bad202611082588df31be440451958d8a464e043819e845b13ac2369160845708ac116867e8df71bec40f5191828e0caa8c7c68b0d55082e10581d2a31b07e41c746978d2e0f54260518b85fe0c3a8bac6cb0ac245d441451898d420cd435f43398d421b9419c86bea2ef45dc2af5187828e13428c2c2270069460e2af868508ea1f543db849aa303088c026823ea2ff12048b84773906e1dca8bec0c10aa145ee1a0830ea2f315748bbc7b522eb20ac3e95173890213bc8b8c531024612aa8b7c33d22db04a4187516b8d3e13d48b4c6e522cf0cfc35f47b790361eda3e1c8370f8545963e188371029458e07282ee906b173435d47bd8f660bb641b87bc85cf0bb417380c290071b8431d8835106e200a8b0c6ab22bf15748aec81910361f528adc5930dae12a28acc68509b611d424c5157803a00c41e351558e9a208c3b75153815602bc2a7477d90461df28a8c3eb1cad453e3cc914d8ffa1cb28a5c1ef0a9d452605a80bb0069451e3418589228b1b2c3ef881b1059089e11282270cfd450e34f8548a28307bc2a5513f8dca1b0a89ec69d0d8144ee1ce839f061619fa89cc0a9016e084a89bc0bd042544d603080e300f144ce03083ff00f144c608b82330069134e1608630899b134c33784cc8a9b335c2838cda8a93153405f8548a25f122c246912d847a08dc01a512b882a17d4894c50b0d961f0c893c837104d4496162827c84f308a413c51238d021ab42c19121902e1f7641587dca23f1b2c3b5880b105d447633e866f03e20ca288dc0fd020e073288cc815222f20dc41a5115820e0662889c6790cde16d42d782c704b1444627084e718b91abe340868f0d5d282e505835306b627ea505ca0b06ae2ea2887c485090e00d2886c6110c260292885c53708fa142a884c4e109d62fca883c4e109d62d82882c2d70bfa0a3a355c6810d55) (ReplayFast.packedGroup 6 0x4c8697581d500b24c8c990930723b2075402c871710261cac29e813aa64707ac97c532185660292975d2c1260e47640f581f303aa02ac05e80b100b21b146b48d95019e02041599321014a1c4c38b882310261c243a2872b25d604dc1bb837b01d2000c0758da9033a345c17781a124c20a0c0498d00a64307cc6e984451bd14c1e98381f30622104c6c092c11b2a060495180bf017a02dc05886c504b237d4019861d084a37dc98fc5e11bbd4c1e20980bd01624c1c98c931da39a35ba98cc41324ae476496381812546075405f80bd00b2020415980a50e2e204c3cb93191af617846c286330b2a47fc6bc531b807200ec67592611a154c66209925723b202fc05880590d8a10946bc8391073612f41ed83e91aed4c1e05f80b10d8a4c1c98ac44d08a24c462108dcaa60f4c1c3cb88130e2e4b040f581d500b24c546aa80cf2622365c041861d014a4c5e15d8d98a62b4c1c3cb88130e2e07ac0ea805901020acc97c80a4a6270dec1715307a60e4c46960831103d6075405f80bd016e02c402c86c504b200bc019819d084a06846b08d8f019e020415980a50e26208c3a2836504054c1e960831123b2060495180bd016e016498385e104be16548ff8d8ca60f0c4498391d8a61f0c44404c0bd016e2022983c0bd016e016412f859523fe375c980c61d1ba94bbe1f483dca517165412d51d9a34a07cc69784131a3e34c4945861d817e02f42d48632882707ac0f991a503aa02fc05e80590826187468e8d2f019e0adc97691d925de029438b88130ea24afc690821704aa1654319928aa5eb02f405891a7049a482469051d9a34a187415b81eb1a3a033c20986770cd6090419780590d9a0e34691826306f622cc8ec461d83d6019c97a861d019e48b46ac461da5ea104c8d286770cd609041978181254607ac0f981d5017e02f402c930104c636a46ac92df0c3a1ff4396874b26064c2c97553018826075415b91bca3e702f405891a7049a48246aa51bd80b247cc3e78755049a004400291bca3e70164382872f23e54bfe22a9196a3d747ac12952f5a5ea02f405592ff05ea07ac97c8413234a19dc3358241065e060495181f303aa02fc02c93010c3a1ff4985930703e64c0c6fb86451be94c366b586451ad94c2e362930986c62d02983c181254602f405f81f301564bfc17a930101621b142f086df260b10846ef53038e5a075402c853702754c0695f8d952602365a97ac1eb25f24bd297fc1eb25f20ddc97ad2f503e64afc6ca8d9725fe4c0632292fca5ff4afc05f80bd0c5e4bf636f8d98a5f74afc6aa52f9819e4bde0698d64a5eb104c0c092a303d607cc0ea80bf017a016430e87fd0e5a1d2c9758d691ad61b7c9698d6ca5d7075405880590d8a04dc10180e925d5104e18a81eb234a01643668d1d019e0adc209838d24fa098c1bd91d9251f0dac46e51d9a34a07ac68e837b03e634bc97681d5017a029438988230ede0b8c31a928e882746948ec8ce3007207cc69792ed056e07ac68e80cf03aa016405e92ef014a1c5441286ef0e26208c3a286fd0e12060495180ab01621b140368243082606740d0820301264bce1bb92f185060bba209d1a5017e02c4362803101d2109400b84131a4d47668d281f31a5e4bb415b81eb1a3a033c0ea8059017a4bbc052871310461d1493091d925254bbe040807d1a424b6467152ed88a23492975c1a103394b9e22680a4a4fb0c5469151d9834207ac8d281d51a3a476493e461d8562085c04087190ea6029412a85950c3a18cc97352e981a6351a973d1971bed4b9607781df01020d3c18a818b256a47bc39b52e3a4ce2e9a8e5c017014a472c37747658f9e1d92970c6450c554b7e6c392dd8112473296ac21725ba0dd41a786df1a9e4b546a852dd8f021e1440987cf0ea21c6c12a80a50b2a11548cb82c10c654b6e96d8d50a57f088c95f52db869e36623cec7870f394b66042829904f94b5e220923b1b0a4b5616092d38c8a18ba968c825259f1c5405252cd85821932965c03b00b2033c0d1806f25931c8408752c7819e031c6a9926319d54b1607680eb1a6e469468f52c3869e361a960c08925214afe044829704fd4af691e8202a5770d3c0c552b780b2031c95b52b9807200ec67092931a1d4ade049806f0e021c3295ac0ef026d4ace1a78270a56311f429b850ca55f019494052ad810209c2955d27f04ca4aa63ad881ca4ff1a0493f52a78c4a19cc33585ae8337021c36886c5057e0bbc05580df0336465407c81d2a54b0d64169837ca547133c94a8333234a19dc33583288eef20ac3bb52a180b2033c0ec8203026e47bc3a4529f8d8a152294ec79707b94a6e3b292998f9e1c4294bc0df053e0bba94ac4cf066634f2949c08501be0a7c912529184520b0c140528fa34a02fc0f9862f251b34bc945c6df1a654a2615f8258a4f31ab4683c6cb102e20ac414475b90161d6a267c4cf06d649e2466c66b0cea232e26a81590995133e267927924ce49b436288cb119a2e0c467836d06de4a24945820d0412066c6838539007635342a784411a8e350406983ed233f02948cf806ea5174a2c93c836f06da1b145c188cd24ce49b466391a503d646548ea8cc501d2330429c8cd119b60dfc2a78549199e110425980cb24714a2e267867702da0c3a944d26724da1b3493444cfa4f21b149448087234a)) (q (ReplayFast.packedGroup 6 0x46762298d5ea2ab104c0fb8db71b520dfc92d92991671294e166820725ae0c5409886770cd60cbc310926b056e016416580d122aa46743a98a531bed1d4e18a862124d61b340f7838d0ea5294e03f82b725d236541a78a52a5d3075405f80bd01621b14140827d00660a0c21282dd089e377a8cec059056e0c5431080d122aa49ac03f841303aa02f405893270dbe467496d92d5850609f28aac0bf017a18cc31785950c6a4554129526b856e104c05f80bd01624bac935874d10461dbc36f8d510c5e18d496a8d3b01a20b8a96ac0bf017a18bc20987638c8a353a310c315056e104c0ea80bf00b2098c3108d3525d634f469d837f257e4ba445992d51a7118861318315056e075405f80bd00b201fc3b18d5925f24bec10b834f06ea1e043c188130ffa1d443108255263235b23b1c263062a07bc99487631b6e0dfc6d45329817a4c9c1a792df26520dfc29c925aa6534afc6c453278d8a4c8629c8b40a63b0aac05f80bd0c6618bc2ca8635049e45568aa82e2a62b0a046aa52d786ee081c1668131082619dc3358315065e4b5c97587530ec6491a94cc07f056e02f40588059069e06146ca828104fa4b6410a82831a020934063803901264a643aa524786c6294a3b1c07f056e075405580bd00b2098c6d48df505de0bd495f92970c8a0a0c6ca8d011bee37a410b834f018e112492382708ea701fc18a82b703aa02ac05e805903de4ad439687fd0ea61d8c8f982631ab24bec17792c5842e4b12985c8130e564ad2975cd4d03de34d296bc3150a724c2a103c2cd0262104c05f80bd01621b1433b866b0cea34dc6a981ef065e360410391d90a0e35ec2128d7909aa00cc25e82811ade0d3c92bc365167d47661b2930a840f0b346a981ef1b02495c05e81310cee19ac19784131a6e01fc0ea80bf0162016436291d91b0a18bc31a82071ade0a0413e8033050610946bd850724b60ba46b880d1055a0b8292dc6c5244b2d4c1b58ba0840f0b346a981ef1b0204c42098d370d8a19ac33a834f040e2e842a184d5173d081e05e82cd1aa60acc05f91d91b0a18bc31a81ef1b02495c10392251ae2494e1bf8d74a44b104c69b807f03aa02ac058805901a20b841418287244a33aa8ecc2cd1aa607bc36f8d80859b075496b925325d60b3406781f9017a02c402c86cd056e496c13e931501de4ad4950872b0342069440991d90f020e341ba834f252633b298ac413017a02c413e91e303aa02ac02c8d3b1a9e34e417982170c8a351c6a88449014a449c38b924304a9496e92981d525ae4bac09886770cd60cbc1668413017e02f4339925b254634ec8ec82e90c5e354489385b90c1e2e4292dc1d5019e0adc0fc80bf017a016436286cd00fe03bc95a92a10e5a1cac3fe881323b21c643c0838d05d202941ba862f069e06149818b830c222e12929d2d703f204c420981f7059a075402c8d3701de4ad492d92a10e5633ac0d081a31026342c3c09253053635bc1599307869e0dd296bc1f90262104c0fb83151a6e4b5c0d18d0b061a35d296bc4131a6e075405e80b100b248ec1a7931ca4b7104c69b807f059a033c0ea80bd016201640d2820324761d2c1a787fd1ade1c3c13e82830072024a91dc0ef00fe1c9c0c54737a3b601ca393c6c50e6e204c395813906c312cc2a442cd86ca0ddc067841303aa01641b091d91a6e01fc95a87270e5a208c3fe87090dfa1c6491d80a5019e02ac0588059059a01b401b803919d64a4c04a8d710536496a166c4131a6e01fc1bb80cf015602f41668d7125260bbc6758283258f00e498a523b817e02f4339866b24763614319837b1ae24b5c2da51d98826075405f80ab017a02c436292eb23b234ec95192bf05ea353c3228d510842497a8ecc1d525d6033c02c807f256a1cb43fe87190ea6476496352eb819e098c15591bca3b301640ea92b50e5a1ff439388230e1247649759306a63316543195307819e02ac05e805905de0bd41419319260e0ae49818645257e365a98cc07f017a02c410a8005050233b498ac1a501254c1e03f81d50ea602fc05e82550b2a18cc3109303a57e3662975c05903aa4ad439687fd0ec601fc05580bd042e0ac417792c585064aca8ecc0cf03aa02f402c91d900fe4ad4393872d10461ff437e87190ea64b141319297258f075405f80bd25be085c15880a504aa47e42ca86331b590d861bb81f908261b440e7836123b201fc36881f90826073c02c81d523b24ad439388230dfa1cb43fe8753258a098c39588130e6e03bc0d080bd03164b1c96f826d25854b1e05e9296a58b033c0ea80bf017a01648de806d05560ac415c800525be094496c85950c6636628ecc0cf0826075405e91d9237a0aac1588d3b25b234e28ecc413017a098c94b8d3a86c3104c0d080cf0262075405f80b100b21b1469b807f01de4ad4396872b0ffa204c38c8737031606341b084211af50d8603f81d50cee19ac197926706c2105c052441383aa02fc05e80b10d8a19dc33591a503e607ac20991d9260e4bac19792c71b02354c98d93191ade49941408283005e00cc0ce8425034235ec04192c506f64c2c6b8930325b21ff4675870f01254b1698d92c704064a843a592c50ffa342c3879261012633aa975c1eb017e02c436292c125d64c9498a9320a64b02049925321a5d607ac99092c1264b3554991c5591b21) (q (ReplayFast.packedGroup 6 0x75405f80bd0162016436287810c6618742ca82ad031207b40f78d6b014a1c5c4098797232e37d469891ff097a37841f083910849465e20982072582478c15681d500b2029438a88250e6a02fc6a08dd31b1a34941a780ef0322141c886d2311b9535ae05f80b10d8a35ac6e9844d262135ae05f80b10d8a1144225930483131e04103861d031235aa6aec05924291e063c0820725820ab40c4841323c6075402c86cd232e4674052910d0e2e34d46aa838d10260d3c5d387970bc23572886c1ef0312081c96082ad0f02465c20991e303aa016405287190ffa1e0c36f92eb1b2a0d3c88651978826081c96091e303aa01646b692db03de37dc8cb80a50e321ff43c1910da61e0dd23c0c20725820ab40c4841323c6075405f80b100b21b143c08d511ada4b6c0f681ef1a6637dc0779197014a1c5438b882510261cd43cb81910a0e378c2128dd707220e6c25e83db07d237223c0c0590826081c0c492c1055a478c0ea8781253217848ce80a50e2e204c3cb8d5da33a02fc05880590d8a1b7c30d910d03de35842128d5f07220e6c1ee83e91ab9443605f80b100b21b146ef84251ba60e441cd910ca33b467422a91a08f03478c94a8781253335548f9c1ef235b1b7c6ca478183aa0d3c36f87810ebe209438a80a5233a468622981ef1ba51e0613a82d314e11d4e25e923883130dec3a98207017e02f431786cd03f20e340c482ad2342088410392c108264b6c6a881d5017a02dc02c82591b7e0c4418e83751a664c2c3c051a1840e202420982072582478c0ea80590c2e029438c87fd0f061c4c41187450d8a0c441ba860f252a307c0c2820283131b340fc8207017e02f43a9862f071a4b0420986c523420dec6108ba9186209bc6cc8d390dbe06240c2836b1b2a07d49508d20a343081c96080bf017a1d4c31782ad0d9a07e41c6841303aa01641bd91e305c22ea4618861f25b51d4e36686cf0ea6194a37bc6f71bae112c6f14d838e2602923a9c2070c3a36ec19988088c430dec1a78ad2862f4b046cb42078c42081c0f683171aa636042ac8d7c862f02f418b820703da188405880591b0635a40678753235a36a41bd931d042a085c8d047539b060c5c31082631b521d4c6fa51a1850236526c1cd83017e02f418b86330b2a081c0f6841303aa02c402c86c52532468469a80cf23e64b1c1408033042a109438d80831a854b1e8f18d39042e1c6a8f9c4511a81468694c8d83017e02f418b86330b2a081c0f681d500b201fc8d091f325ee1c6c2288d5ea3e702f40588215042e4c528d0c0cf00fe4a646c180bf017a0c5c317863503aa01648d692c723e602941bd91a105c54b1e05e80b108a2367c1bd931d042a085c1408d8ca533098c8f9c317040e07b430580bf017a18bc8f99298a53b1d4c6a75299a61a35628f9c317235a15646d251ad817e02f431986730cd61d4c2da4d83856e0c5c1568d710ea6360a18bc3170e230aec15b8d84862f1c4410381ed0c4202f405883171b0a35b46fb91ad239a36628d6c4131aa201fc0ea8059232e029438a88250ebe1cd405f80ab01621b141a7821704e20a0c8cd818f0a0e10846f143178e22188420986df1b02353418b8d95069e46b42298dd2a35b0c5c6ca82170826353403f81d5017e02c402c86c5014a1c5438b882510261d7c3cb82770bc2377c2128dd307220e6c2cc910da5de371a18bc0bd01624732189c31706262032388c20703da4be2103c207017a02c438891cd1a411c6e8d6824e8e23081c3108d2f25da347c38884131a3601fc0ea80bf017a0164158910d1a6618cc2ca91f3049e1d543e7871b014a49ae0698d2aa3e7098c69187531a61443610386210dbe34ba310c207082619dc33581f5065e346c68f862104c6348c69892bf1a420d3c3a98d33221a091c30d8b46a21b081c0fa8d1f0c42098c6918d310ea6104c68d92bf1a420d3c88691558ce619ac2dc8be4a21b07d41038d1f0c42098c6918d310ea634cc2098d1b257e348403f82b703de347406781d5017e02c402c86c50bc2187c69380a5084a1c5c6958d250722204c1f6929c8ea702fc05e92d28c43081c0fa8d1f03de347433b866b065e188493391d90e22104c68d807f056e033c0ea80bf00b21d4c3aa87cf0e36029420b92311a4d1d4e15b874d86ca0932310c20703ea347c38882b7017e02f402c8621049e16543198d330b323492388c0bd0162085410b82811a41188602c820703ea104c68d8d1f03de3474067862100fe0adc33b866b065e075405f80bd0d9a1d543a687cf10461c6c3b7871124fa0e34171926d0c6a44343178d328e2307d410381ef1a3a033c2098d1b00fe347c15b81d500b21d543e7871b014a1d4440987610e2202fc05e86730cd61d4c6908217069e09dc30f8d3314a718cc31786450b691d4e20981f51a3601fc0f78d1d019e02f4058827d25b20a0c9638ce28c4301fc15b81d5017e02f405886c525ea1d543a887cf10261c6c3c080a506ea0d3c69082810066109469382cd888634aa103c1d5017a016433b866b02620b3410392d7056e0c54197862124d6294c94c80c722aa07bc3a991f319d21d4496c88131aaa1e049835155862a04c48aa80ef062a0adc05f80bd01620164993834f25d2094c1268595042a18cc14092fca5d307543aa87cf0e5e14f409e529983aa0c5415b86212379) (ReplayFast.packedGroup 6 0x4b6467e5343840e4c7c36f808b0d8a3664140803308454d060ab8326a63f081c283921f8dbe378a189c1571b5d081e36282070625141622c9230862714146ef8509197e4c7c03f80591bd2034c221921f01820a9c16082c7058a36a46c08d9504c6085c0f0871b014a165438a87170c52209440986350ebe1d448d18277234e0a2414285e30625487e2828de9243e4b746ca81e10a0a4cfc6ef5333888601641ca9332a67f18cc2ca844301a601fc02c82b3014a1c5438b882510261cd43af87971b56374c99ec05926670fb41ee521f8a0a377c6f48505015e02d422180d3263e01fc02c81e1239a365415980a50e2a20943af8415084e10ac13a8dc71a020a0c90f532f81a2031c6785311850a2032282d32f058e0b0415380c10166141428381e3263e01fc362931108424cca99dc217266f098c38d533380b232ec6ed8da11af6034c223821704c6029438d87130e2a1c5c2ca8823104a204c314876f0ebe1d4431a82df04ee09342fb82850ade0c4a997c6c5040e4c4415993330a0e078c98f807f00b248ec6ed80ef01a6111c05287150e2e209440987350ebe1e5c0c593371bb6111c05a80bb015e372c1f6928b265e09c299cccf9054a18861438620a6674c7c36293110566081c28381e300fe01646ed80d3088e029438b88130f2e4ccc99bc6330b2a372c99ac44700b20fb429b83dea66701fc2838ddb01a6078c02c8447014a1c5c40987970e2a20943af87350e26208c37e8063016a02bc6e583ed251609c4997818b2663000c037528b80b2085400a821707ba4a2c6bd532f83420a0c04d809119f146660d080af016a068c0d28d13233233e298fd31f26554cb601380c2a6570d3c2098d94a6530224162828100661b1422c8424a63f0d3c988c5070d8a081c97ccd8f0827022416291cc840f022c22c84208313104c0c480d3040e351a946c4b30271081e0c480d3040e373a935cdf7097a34ca393cdef0dbe37a230ed2c71bc5081e33a861d03de19ac0f684d50312034c10392c124d6364439386c51bd20d3c8cec4bd17951c9e30e8189017e07bc06980b10d8a37a4283919c8c3b4be40c4c4130c3a350430e8413040e4b048f181d500b21c9c0c481ed03de4a348f980a50e2a209439a8d252622363298ac34f031d4c460779301869e064297dc00700dd4bde36f931ea5eb35b48cd834f05064bce0c8801104e11c7638e80a4a58f1b7c6ef52bb869e1784283850904ea09dc65f86db06ba4bda91dcd2f0a0e349a67ac6df1ba51c9e05f861d031207bc05886c51ba6141c988418999ea06240fa861d0826081c96091e303aa0164692923b01de1c9a946c2b32582363291dcd251b1a03bc95d41898c3a06240d08d5f034a4a4c67b51f39ba6111c6e74cf58c3a33d48d0cdd30dbe375a67ac61d2602081a30ed1a10c3a062420982072582478c0ea80b700b24b4c0528715104a1cd4963923b03da07bc8d68cf523e6062c07680ef25ea34128f9c2072582104c96d834f23e546b68f191ad032203bc94651ada5b60d3c8d64cf58342104c10392c123c646840ea80590c3a4b4c05292c7247607bc0f68715104a1cd40c4818519ea4bcc94992fb0dbe340a979c08d03524bec36f8d1899eb075410384132582478c8d0861d25a6016405292c7247607bc98a8cf525e54c56103861d08264b048f191a103aa016496980a5258e48ec01c931507de0fb40b28de4a62b104c10392c123c646840ea80590c3a4b4c8cf530fa35a366297ac6770cd64a041868328a58f468430e8207082602fc05e80b701621b1497a8425258e0e6c69f523b8826081c96091e32342075402c861d25a6029438b88130e561c4c4118745262a4c3c6cc923b1aa94c3e98a8413040e4b048f191a103aa016430e92d3014a1c54412875f0e6a0d3c0c58013002203bc1388283261e0fbc1f68de51a56054c0768d14a64f35540d18d0ca62b4c540c4531d87da01ba98bc05902714bce05f80ab01621b14210809719f2141c6804cf5840e4b0430e92d32342062420991e303aa02ac05e80b700a6012c67692f319e94c560d08207082602f405b86770cd60884949825924a20c340a18328a47748ec8d6530f8826081c96091e32342075402c861d25a6029438c87fd0f061c5c4098797031202ac05e80b707ba4c2e2ca930584be0bbc188837706e94bce02c80a50e321ff43c1871710261e5c38a88250ebe0fa41c983dd0b2a096c12f8215062209c49798374a5fb007c12d52fb9a5e345c68080ef0352062a97bc21f043a180c40652f5840e4b0420992efa546497c6a852ed8bc2106a975c34d25d30d24406523b8826081c9608d3903aa01640fa8d21256a48ec96bc35f04054b4e1599316a58f1c5c4098797072200cc02c83e925160f7294ccd3f007a0fa40375215862209628d0c61d08a611146f7461d817e02c4362861d089611148cec4211bb5187605f80bd0c661654103861d08264b048f181d5016201643628d971bd60acc1f680a50e2e204c3cb842107ba0e546f04d6b8ab2351a0c4c189017e02c43628d6b1b3e112c2108da0a32f0d744064dab85660d3c00980150322106413b4d6b8826081c96091e30312361c15981d500b202946d5871710261cac20981891a76081c0ea80590c3a36b436f8da903ea348c077930f026d1e0636f8da88313104c10392c123c6)))) (q (q (ReplayFast.packedGroup 6 0x29438a88250ebe0d3c6bc8217082a09da657c0590b2a1c6c1318d9e840f078403f820694a718bc2cdc6451bd5165e22d8dd6872f0b7c159807f03c20164052871710261e5c38a88250ebe1cd41a781830a6a0624362859b043a32ec2cb8553096623f41cb83da91fb0fb46ed43978ebe1cd403f8013002a0e5c0c5827704e20d742ed91288b2f0b7c159807f03c201640528715104a1cd43af859b043a32ec2cb80650c161c5c4098797069e060c29a80c11bb60fb4945827704e20a0c47e8da1268a0a141ee8397225523f61f680af0182019403f81e100b2029438c87fd0f061c5c40987970e26208c37e821f26164cf210fc05925f508761a782b303c201fc28485e104ee241c13a86030022087c10e82830db6062c0d0835d01222034657804d0139165e2cd860b05be0acc03f81e100b2029438b88130ea21e5c38a88250ebe1cd41a781890ce619ac2dc85971af648a410b871b04aa486c47e890104e2098c1b28be7050636846d78ba506fe0b9c6ed8d61267a4664009818a8b2f182c33586730b720d3c15981e100fe14242f0827717ca09d43018011042e087c10e8597031632cc8cb459b83061b343678a530b364d546f1845b26cf0b1c31786330b52195a9aac2df056601fc0f08059014a1c5c40987970e2a20943af8735030606243628dab26d20304163855309664d541ed459b94a60b7c159807f03c20164052871710261d4438a88250ebe0d3c0c1853526ce35ec6d0821704c609dc13892070bee15bc2f2859b0fe31fc4415936b90721b829b3c2df056601fc0f08059014a1c5c40987970e2a20943af8735069e060c0c486c51b564d9c9b1854e94a7060c0c486c514a60afc9b492591bc54da603282df056601fc0f08059014a1c5c40987970e2a20943af8735069e060c0c486c51b564d941f6933307b6165420a842b09664bf448382750aa60a0c057845b0132340a529c1830ce619ac9b48de308b6294a9b4c2df056601fc0f08059014a1c5c40987970e2a20943af8735069e060c6d5936726ca0b046f753678312016436283ed07b6105425982770aa6085c22d8d84a6cb062402c86c526c6154c25983e10b2a18cc6f7536388b637ba16fc1830d8a0b7c9b0c08b2523115c21042df83064b6437b9291057607840c1807f00b2029438b88130f2e0b7c9608d8f1b1a4d7e1ca92c100b21b146c883ed26bb0d841ed42dfa522060c9ab92bf26ba078403f8d790576016405280890e26208c3b78d9f04c6104415d82df0c72373a9aec2bb00fe078402c80a50e2e204c3a8871310461bf49ad8d7b24523684131824f000a01b29adc07f00b2029438b88130f2e0624362839526b24b74060855309660f6c1f68d7ca6b30e540448059014a1c5c409879703121b142cc933307c212cc2a980c10502369410a9336a6af0aec03f81e100b2029438b88130f2e363c6b78d8d0b324ccc6c8529183064b646f186f71b3202249488d850e22078403f8059014a1c4c38b882310261bf43cb93031b5a098c6eb920d872a48349aac3ed1bdd4836044818900b21b141ed8071096600e42a98d030182483296cc45b25b24b0416386330b52365a96cd2bb26864d3c96c535384c646f618a91bca69f4d246e5934b8886373a9a4c44b088a376a9a1c2ad056e35c296cd2bb08b6078403f8059014a1c5c40987970ea24b6498fcd8d25d20b1498c52e980b235e46c68d9f01120b141408263042a093a96cc6c50312116c2a984b300b24be41ca83e107b616541f68633058a364295dc45b1abb19cc3358a538582294a103c0ef062a48e20c1c207263e060c6ae8dc7a57601fc0f0834f1bee0ad49748dd308a6016405287130e2e208c40986fd0f2e4b649a18da91b8e37a49a2c6cd0d9e18e4329861b17d5371e02c80a50e2e204c3cb8715104a1d7c1ee8015072637d41388dc70442163c02a8283047d4d0e9748df71ba6114c15a8059014a1c4c41186fd0e2e204c3cb92d900ca1c54412875f057e37a49a1933d0b2a096c10a861b04ed4d0e04586c526914b666fb8dd308a601646c0859925f60f726aec207263e37dc0c18dd308a6022c03f8d952522360415c859925b207846ae52d9a63e36540689345057a36a26aec08b252236049748dd325b235741318da8a5d3374c1f68de8a5b3022c15e91cc83074c7c0c192bb81a637a234dcd811bee19cc3358dd30c6f16e4129c59917c9086615e92d883074c7c6ef8207263e37dc227807f00b2078415d80a50e2a209439a875f03064b046ca85e1069e4aec13b80110315060e103931f1bee113c03f81e100b20aec0528715104a1d7c6c081831b2a17841a7821704ed060e98f8d81040e37dc227807f03c2016415d80a50a1232fc0c18da904c64d0c31b82191ba5086e2ef880c8433113c03f81e10576029438b88130ea21e5c339866b072a16642dc871b07c2094c90d821904361a6c974534381120aec8d184118506088c13f418381121c5441286ef0e26208c384931f00fe016415e92d904fa0a046808283042a00e404984110306005a98fc207263e4d0c0f1807f269e1b7c97f82b300b2029438b88130f2e375c9a58deea6a302bc17a534f81a64d3636f8deea65b4cb4212534b80b20fb404586c50a860f6c9a4c39108454d0e98f808b0d8a4d0c0608420a68f15fc11f534581a2031c0698d911b4a) (ReplayFast.packedGroup 6 0x208c37e83ed00d64dc436f9302a343166c960806b00fe0164362845b08b207848d08cb91b1a374c6e59197869e0acc5ec80a50bba178c36e8715104a1cd43af818f0322004407a80f3232e09c28d0c07f00b2482405282b30b364b048d08d88a413468422d8db708b247fe1f691ad8a7a4de28d0c45908b602bc2cd82bf258201fc02c91a1235a02948f5837f05ea19141598d96a3d70acc6aa51ada342166c1f682bf25820194035807f0312016438a87171bca209440985950e6a1cac12f8311063a46b41bf821303424ad498a8d20a35b35a468e84bd26f146862cd92c100fe01648d080a50ab20acc6ca51a18b360afc03280590e2e204c3958de50b2a097c188831d0ab24ad46974de58e2e204c3cb8715104a1cd49b7933c9a1747ac052459b8b3611046ae86c5088248bc37b459b8b36342c6f281e100fe01646ae8711014a1c5c40987971bde4d146e74de580d61b14339866b016a030422d845726c6373c6be8ddb0b72166464b8bd70bc20d8c3079357183a32644bcc2e904f9166e685859b1bca4c9c685859b1bca342c03581890d8a19cc33585b9234237bc2cc8979192e2f5c1a786df0c1e36549a08c989bcb0b04529459b9a16166c38891a10ce619ac2dc932703c201fc02c80a50e2e204c3a880c1016a01ac3628def0b322f5c1a7836b0dbe365490482549b9317742f186dd01ea03cc8cb459b81820784685806b00fe062402c84591bb637a46be8dcf072a0adc05287150e2e209440987350f2e166c8ff83dd07c234ac1f784b3265637922cdc5950b3618aa6e0c8250f41342e6858441088a11246ae8dd69a17342c6e08d5d0e2237226fcc089057a030a6e4c6c50312154c2598d5d00fe078402c80a50e2e204c3cb8d7f0e2a20943d0875f0e6a375c6e4922f1b953726035807f1b9210ac9768cf7043236326bfc05907da35fa6e0c1e11a1601ac03f805908b6115c38880a50e2a20943d08dc11af235ec6c283951bf1370603f81e100b2029438a88250ebe115c8d683ed1b8146b622d8457235937066e08dcaa35b01fc0f08059014a1c5441287350e26208c37e806b26e24c0c95f93569a1746b46858d5d23414dc61a79331a66206429a0c2bd26814d6e02c80a50e26208c37e8071000a1c6a9a0c08904fa0bac06151ad9a1601648d691a0a65705649b853279b024b1636f8d84a35b0784220807f08b2372c6bc82b7014a1c54412875f1b830adc05780b500fe109c2158dc119ee08640278d8d258a02626e4c1e100fe36ac95f8d8c9a17342c6ae871107da1114035807f0302062402c86c50cee19ac0f080a50e2a1c5c41288130e6a1e5c6bf84b3264e03946e4808b084a009c01880c3057a46b49a0814a9b931c5c40987970e2a20943d0844500d601fc995933d1b9248a42cc8df9a5da4dda6f9cd6f043233aa6e4c06b07da1b146fb8de3260612d41a78df3084e37e45d883fb1b914cae1ca861ca64f357438b88130f2e1c4c41186fd25720fb4222821f267a16646c085591aa54ae66fb85591ad935fe1ed83df07220e549aa92291bc5342e1f68445059601fc02c81e11afe1c4405287130e2a1c5c411882510261bf439a8797265612cc9ad92b9029a01bc003803b267a34642cc8d0aa57302ec03581810312016436886770cd64c9c0a5832702a201bc0e692b8a6b701fc0f08059014a1c544128735018202d40358181239a46b2995c71710261e5c38988230dfa0fb422292f980b24d6a6bfc1e1088a01fc02c937325f24cac05282b71b0212f425a8d1f02b235fa995d2f926e6116406083ed088a01ac03386c50e2a1c5c41288130e6a1e5c9b7933d0b2a18ac3228d3102b2102c5d8853d26554be622c81e107da111403f805925f24de602c87150e2e209440987350f2e4dbc1ed537388b20784222807f00b24dcc97cc0a505660adc97c93779ade08649bac42b19d54dce22c80c101760fb4222806b0312016403386c50cee19ac38a8717104a204c39a879726de0f6c99e84b30b2a18ac3228d31264e4dc40a5840b064e0cdc5d8836317e934c66fa84bd1a614dc605d86770cd64c9c0a5815f064d4c9e0f080c1016a01fc01780e901ee0a040c8818d069e4c9a9b7c1e100d601fc009839503220d3c97c536d814a47b409c5369814a1c4c38b882310261bf43cb935b80de001c1ed534588a61b140c48553096601649a28391072a4d5491488fd07bd4d563629349811610929a2c4530d8a06242a984b300b20f842cc8d7ca61718d430a928aa5f71c5c409879707da0164362839526b94a2e90d8be6a3c3478403f805926b636846bd82630c72468a8f0c2af057235c216fc05900ce361c6b782630b324782035c2df01a601ac6e751998bc22d1a035c2df018e034c67e808501a23694659834f018a0624362806b030610848cc418380ca0afc061406b8306115c03551999aba103e6ed8def0bc2103a659ccfd0432364231bcd990432340a035c2df01a6031c06880a30306016436293631bb6369467e8395043236441a785e1043a20943ca935d00d629c210ec7350ebe0872207c6730cd618dc6be42df83061b149b082df2692372c20782de872f0dec5d342df85be0acc0f0807f00b2029438a88250e6a1d7c1cb8cb3043a372a659c3970306165c6eb91291966372a894c2c70c6616a46ea4cb385be0acc03f81e100b2)) (q (ReplayFast.packedGroup 6 0x23dc0c8818f002203b40d0827105060a1c68a8cfd239a014405780948f034b046c840f581ea03cc6e74585a3ee361207ac0f301ea166c035866b0ce616e436286cd0d9e35f43298def0b321e0464c40f58b0a0b7c079806b0d8a03d46be458585be03cc6be8d91056e0224162828104fa078410a82830b090b7e2cd8da501e71e840794289869e0c545a040f584c64682079c0f505124b042cd86cd0d9e03cc32982df00d61b146eb8d8d0c720d3c5ed428981ea01ac16f80f30b361b3436786530511161603f8059014a1c5c409875100d6098c16e824d06224762144c6730cd6375c2dc912881eb166c16f8d9e81e70b7c2cd806b00fe01643628c9705124b048e682ad08b611640f08cb91b96374c6c680a5069e1c545ec88250bba178c36e87350ebe064400880f501e64c44138428983c20b7c64b860b0b3601ac03f80590d8a1b3436782ad014a1c4c38a8823104a1bf439a875f1b8e195c6bf834f17b237940c883f3002203d40798271051232bc5eb856f0d2216743f387e9106e20ac3ed880f0b0a19a45ea858f196d35fe2cd807f00b20b7c64b82ad014a1c5c40987511afe4c7a6e3c07f00b20b7c64b82ad014a1c5441287351afe166c03586291b8e0d3c0c88011195f32bc6bc4dc785be325c6bf86290b2a01fc02c80a50e2e204c3a8859b25d135fe2cd806b00fe016405a80c103c235e415b8263014a1c4c38b882310261dbc3a88d7f0b2a18ac31a91a305c60a0c8ec827d0622469c6c64d7f9af2016490392e8992f166c6cf47818c1e325a16fc1e11b8e1e0496092d300fe01640528715104a1d7c39a871310461bf4035859b0d9a1b3c32991ff05be0fb40c4920d0d8a366436f854f1b291e062cd8dc705be01ac03f80590e221e040f080a48f0319ac33985b90d9a1b3c32983ed03121b1438987171046204c37e87971afe12cc2a98781221a44a631c9128a21b01648868d848f031e046d64dc78b360b7c8e681e11b8d473636686cf26cd371e1f6807f00b2371c15980a50e261c5441188250dfa1cd41a78de4a21b098c0394de580d601fc02c93309b8f166c9a18dc705be0fb403f8059014a443499482c526323792886c07f00b2029438b88130ea21c5441287350e26208c3b786fd00d635bc131935b00e2165400180050c520644126863506be0b8a6e3c59b1b0e4ca496c910d1b510b7e0f0806b0b360b7c9608dc70d9a1b3c32991ff25a60fb403f8059014a1c4c38a87171046209440986fd0e6a1d7c3cb91cd241b0d3c035807f00b21b140c88bdb0006004403882d504e147fe36292c31b5a2f648f0c60f17b5473636686cf0ca61b146c38d990c72326c36f861b1b2a4ccc22b8d8e9b8f07846e351ad9b5212f46914dc788b2116c16f80af018202ec05a806b00fe01646e382b3014a1c546f288250b2a1cd497e91ff1bbe10ac1a78d01031e068404b4dc788b2116c16f92c107da166c03f80591b2a361c1568dc685bf078416f51298d8a326c30d8c9885bf166c894871105be09b403f8059014a19ac33985b90d9a1b3c32983ed00d646b48f091cd1b02361422b834f25f648a494551e18cd619cc2dc86c51ae24b0c6d6859917ad46b6136859b0e2246b496291cd80fe01640528715104a1cd438988230dfa01ac0c0826326b601c42cc800325b606428d6c6df1b590b7e2cd80c1016a06041f6912905be09f41408283006601fc02c80a50e261c5c41188130dfa1e5c96f91ad08ba47846c28de304c648328d6c6c508450b7e33586730b721b34367865305be3662894c1e108b6030405a859b00d61b148948d811b52098c8e68d9523430d3c535512988b244361f6859b00fe01649a18dc7a35a02922cdc59b0f42373c3d08cbd8882112c529d2311bb51e862208445088644322cdc1e10b3644a46e7459ba252166c15f92c100d601fc02c8cbd14a64b4c05287150e2e209440987a10f2e46849808dc724624c0c47e839525da4d928d0c59b057e44a465e8a53269932f6894859b258201fc02c8cbd232e4b4c0528715104a1e8489491970b364b04035807f262a371c22b936325da376a8cbc45b1bd132f6894859b258201ac02c8cbd22524d3265ec07f0d8a11646ed8cbd232e3642894c1e12342166c99f9129258201ac3628dd7246236341a78bd9268b17846e5533fa342166c960807f00b20fb49a2933f25a60294980c71710261e5c38a88250f421cd42cd92c100d601fc0c480590d8a371c2a984b324620f6c98180132601371e035807f1bee36546e392ed1bbd4cfe2cd82bf25824cfc9a0c1890d8a153a99fc06b0d8a365499f834f2682377a9a2d3452342166c15f92c100ca01ac0c081890d8a4ae407280c311ee1b7c96d52b98a6a1b7c95c53458b360afc8d086330b2a4b04032806b00fe062402c86c5268a0394061808b11ee37941b680a4a68b01ac03f80590d8a15648f58d55014a0d3c6f2934191ee1082976c39525d94cae362853d17954c9e25e8138a41315646aa51a18b364b048d0920900d61b146eb86df1b1a0d3c5ec85e11ba6115c6e5520983c2166c96091a125a601fc02c80a50e321ff43c1871710261e5c38a88250ebe1cd490480af057e01940359315069e06440098011267a09c42ca828326094c569608d9508ae4c0e38b88130f2e4b049af8d8ea413468403f8059014a1c5441287350e26) (q (ReplayFast.packedGroup 6 0x32dc22080591a76350c6a38d4d1a820ab404183ed072a029438b88130f2e0f6c2aa84bd1a92346c0af8d3c8337066c0c486c50b2e0db496082bf0f4248bc479436d8b2e01ac0c486c506da468404584251a8200c40cf51a186da066c388859700d64a8c0c48dc70f420af46eb9345234a363c69081e51bcb1b140438189033e03a48d2806b25460164041844f0bc235bc6908315026e1cb43fe8719014a033c0638d5523aa33b265cc06b101e1b140438189033e03a48d280591b3237dc6f2808125fe1cb43fe8719197202921b6c5970d8a06242a7819b0b2e01ac0c486c52342022c2128031232a0db28d0c19b0e22165c03592a303121bdc21087a1057a4c3c04092f7233f1b140438189033e03a48d2806b101e34cc9358d85062a48e465cc0cf018e325a3d0c6d10d8a1e82479c06b25dd233604092388b2f165c65c86f1818202d403592a303121b149b184571a8e376c0cf85e1005e0a046c84597888202ec05a819b00d6062402c86c501a623342cb880f11e64b049698dc7234a067c01780e91b1a349404080a525121c5c18886f091e701ac4668597101e066c388919e8b2f030405a806b2546165c22b934511e5467e0698441018202d40c480590d8a371c8d2819f005e03a41408d8d1af234940409129862a47a2886c44100d64a8c02c8a530102029438b88130e5637942f08d7b197a349a6f2c0591a6632f46c24a538882030405a805914a635bc6908083062a02948f692409b8f01ac6a048cd818202ec05a819b00d64a8c0c486c5119a46940cf802f01f20a04969858504b6165465c84571a6235ae1f680d30882030405a805901e6294c68980810076467a65cc19b197223322c2c0c1016a1b140c4819f005e0a0407491a500d64a8c65c84570b0a34c60f28d331a4e1bce2f08d208b0b4b4c069844100d64a8c02c86f317960204052871710261cac2c280590b3234cc65ec315026d1bce0698441018202d402c80f31bc635ec52986f31a4d32e605a86c50312067c018842308b9325e6b691d51a051bce0408217062a1bca5e5cd990b3235ba466c06b1aa24a8c95f925f08ae0baa210c06b06db3544175c6df1a99066e160806b03121b44362836d119a0db403582eb058218bc6ae934103350bae0438085011633942158d42833701ac032818903060b9c07282eb033610666a68d6b1a690db620c8cb700d60624362866b0cea02d4220845908b6203c65c84211a8e465c6ed91a5033e020c69584d501d212f45e5836d192d32e6035845b101e110405d80b5196e0b040c480590d8a23cc6a08081056646940cf80a51a4a03a438b88130e5604dc65e83151af11086035845b101e116422080b5083232dc16081890d8a19ac33a842114a6350c6ef8081056646940cf8d2709aa03a425e8bcb192f0dac91c4421992e4b04035845b101e110405d80b5196e0b040c480590d8a10848d2819f005e03a412d8595266603cc3cc82b30ffa3654690872d264d108664b92c100d6116c4078441196e0b0469c82b30841325e035845b101e116422080b5196e0b040c486c5197235ec5298d431bbe0adc0408c96997301ac22d880f088202d416081890d8a32e48d2819f005e0a046988d7f85660adc6b74d31872a020c1f68cb70582016407980a50b2a1c5c31588130c8a1e5c69883da997301ac22d880f088232dc1608d37056e108607985950ec618aa20cccb7058201ac0c486d10d8a106421088cd9a8e1e8604391c5033e008c07c8cb90185108665b841900d6062436886c508421e846a08087238a067c0c180f919711e8665b84191ab910861608cb7083218cc2ca87a10566020403580590d8a11149a0880f014a233438b88130f2e4cd46a68ddf010e108265bc06b0312033c06380d31aca33f48ea8d46883301ac22d880f08b2110405d80b50f420acc0408059014a1c5c409872b083232dc65ec06b031201643628d41234a067c692802f01d204dc1889288996f01ac0c480590d8a23346a18ddf234a067c69380e9264d10663d08081056601ac22d880f088201640528715104a1bbc22c80b5195e020403592a3031201643628d411af2372c0cf8217083203a407c801700763442657c06b08b6203c22c8441016a062436288cd1a86377c6bd8c97a34a067c69380e90ea70c543a947a1858201ac0c486d10d8a325c65792c11b2234e43d08087238a067c07c8cb7030632e606f80e503a532de0358d39234a348436280870312067c07c8d0d00764a8c02c845908b6294c6ca88f308320fb425e806f07b632ce3c986fc995f357416080b508b223345294c97818e034c65948f380d606243628d4111e63632529c06b03121b146a18d8f11e747f40cf48cd80d61054951480f83ca07a469791a51a9903ce02c80830dea4cca035c06b01e6034406380d3101e1b146d28def19660d3c36f8bd91bd217846ed845714a5203e07980d3018e0344062806b03121b146d28cfd19660b041a7808511e6030c22d919701e6034c0678d6500d6233499540f586f62e82079c0f31b9e03d40798cbc8f03476492d459b86f6496a16fd1f91b5903d607a82df01e6166c035834f0f011fa625985528f031b145ec86cd0d9e194c8f08dee81eb03d496080f31b210b7e07981e100fe016416f80f5055a029438a88250ebe1cd43c080f30b3601ac03f86c5069e) (ReplayFast.packedGroup 6 0x1c6e6ed80d71ac11bc61a784250cd619d4283932b0b0b0574265446f88de0f6a212c06b1992035c66c436d80d633340aa836d23c635546c78d99089e35bc02e8d7f084a0294282c0d71b2110966cc844f1ade01740358ccd0e2e204c3cb8d8d072a2f2c6c883dd07d605746c9436d80d633340aa8d911aaa4aec2ac8d9485bb116c8f1819b05ba0db2210cdaf0a0e36da1b6c0af05820db43b182f486db110490580a50e2a20943af873508b602bc16082ef05060d3c175c2710022085c0c88d7b0a0e360216ec6cd08b601ac1c582dd00d60bac0ad8cda85d701ac3358675069e057c0ad84cb0a9a4caa16ec15b198d066e6c892091b2906263fe872480d7066c03586c505ba022c17592c11a2a14140c49291101d0626362808b00d606241b68dd71a82067c018842508ae33d21b6c6c501160624210836d033e00c4211436d80d6062402c86c51a76346c8f18d5101a2114c052871710261e5c1b6935507220e6c69f83e907b612cc25e85531a9910860358059234a34ec8f18d5101a2114c052871310461bf41b6935507364a62175c2dd00d60bac4078457195d0bae0cd934300d60bac6cf8d411af203448d2871a85d7066c16e934305d61b1404581890842067c01884250b0a115c3934421a6860bac03580591aa234ec69b912708a60344131836d26aa0e6c69f83e926b61bb4006824e86db115c21042eb80d6062402c845926524d54018839b232a34fc69d8d411a6e478c01e83e901a2098c03886fd10461c4c05284451a8d0b761758dcb06da0b74175806b25464b046eb85e11b190b761758dc7234a0b740f28d2485bb066c1b682eb0e22371c52c91a505ba32dc6cf42dd86da1c440cd82eb1b8e469433b866b065e1bc416e874d889e110c6f742dda4ca0a0c04186c5010e06240cf80e9238a068452c91a500b2029438987171046204c384872b0e9a0b7498d8093053633aa16ec08300b20a0c03592a304c60b7420a91d88e9b01646918cbd1ae11bc66f28dd685d70db40cd806b25460bac96088f3234a29642cb8d3111e61b140438189033e03e496986f700b21d343788d8f1a26020401d80a50e26208c37e88fd00dd1bc636280870312067c07491a525a601ac951805901061bcc052871710261cac378928d0aa51bc696980590106029438988230e8a1bf403592a30d8a021c0c4819f01f247140d086f114a610ac2f08c9715130dec101474d91e61b140438189033e03a48d286f700d64a8c02c874d0106029438b88130e561bcc54485e124d604e2544c059264e3652379c6f31a651d3602c8d8f1a4e377c04084bd26d9165e6d08d870bc236b2175c36d033601ac38882eb0b2e203c65785850de1165e0cd836d0e220bac36280870312067c074802f234a29642cb854f06da1c440cd82eb010e469452c86c50312067c01780e90b2e1bdc02c8d0b014a1c5c409872b15120db40cd871105d6469468586c5010e06240cf80e914b21bdc3a68cb924ca0a0c6824d0b8cea19ac26a86730b72020c6f18d271bbe48a425e896c9a0b098c33586730b7201648cf82dd2346166490d835f1a1532e66d0927d1a4646b404192388e9b0bac04391a514b21b140c4819f005e03a42cb86f700b21d349878cb91b42020410b9229266d165e060828122190bae33586730b721bdc03586cd0d9e35444798d431a6e1664175865306de4a2a175c08300d634ec068935905d50db60cd836d239a066c1b685971b8e469452c93431b3e35e4657871ba6a63492281c5031019165e1b6819b239a0db42cb91a5195e066c52c86770cd64d0c197871b058a1d346d08cb79af64d4c6934caf80d60624362854f101d29660c480cf01a247ec997474d872a112c04193430d8a021c0c4819f01d2469402c80a50e261c5438b8823104a204c37e86ef0e561d443a68a591513347c91a813894b31b140438189033e03e407491a500b2085c00b803b1a1e34141318315234d1d3636280870312067c07c8d871a1a48ac6b7471b8d8a021c0c4819f004600bc8d2863301860a042ca80c50a9e4d0c035866b0cea203c26a871b1b4235ec6938ddf04c612f418a8a588e370164041844b01e636446be933b1b49165e1b6806b1a86165c16386330b52353a2cbc19b00d634ec0c486c50a9e01ac69b82630b2e0b1469c82170896020c15680d100b2203c052871b0e261c5c2ca8823102618a43b787510c6a1d34171459780d64a8c36286730cd618cc31785b50b86351c1f6841515110db60cd806b0312016436280b501760304220845b196e203c1b691a5033e00bc07480f9050234542cb8d9f1b9634946888083014a1c4c38b882310261bf4395922b026e48546bc45978336030405a86c503120db40cf802f0502345407c806b08b6203c05d859704b616542d48cae9a2b0acc1568d86995f35ac6f54a53996e01646868d9100764c722cbc0c1016a1b140c4819b06da067c017828101f203a48d2806b08b6203c65b844100b24d0c5298081014a1c4c41186fd195e165c6d08d7b2456344a657ccb71afa34549158da48b2f0e54220819b268601ac22d880f196e016406080b50d8a06241b6819f005e0a048d280e901f2294c04080a50e2e204c3cb86770cd60cbc33a84d525461b341f68d6b195e0f6c2ca91d90f0210ac8d6924f071a09bc8ea932b1a010db6035845b101e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c2838ada8ec73404397c50702da1c9633b866b0d9a0c9c1c48780831f07dc13693430d8a1c9492c80db00ba078403f819b069e085c3aa8715104a1cd43af82710506487439781a1031e062c077923a8eab1d4c6d28d651bd2035497347538886029406c80d71ab11cbe06d92188e4f4c8c6ca47258d9a07dc1c686d10d8a073c92c872484a70cbc12947258d9e0a94362846f069e23cc28389f317422b6c048820119d109b69a181e100fe01ac6658cd9199a333c02e80d908860d3c10b80a50e2a209439a875f04e20a0c1438cc1010a013413691df01ba330c04a80ed0342062a136c6c524b20b720fbc26d03ee350c94e92ef04321c92378c5e125c51b7602e92e48c6f1b7c3b14585a48e2952175c31501de0adc02e86c5069e085c5a082550a860bac3aa436183de1b146c88d551ade348422180d706c2081a129c46f069e094c3a983150c6d11be6c8842b19d90b760358cdb19b2156466442538d8a1c9a0fbc66b04da02fc6ae86730b7202f4058867703ee35ec6f1922904a60cbc6938315168a2e3c1a783630c1e363c5ab89791721094e0fa92c683ef09b405f8d5d0e2219ac33985b90dee482c03f81d50d8a19dc16e832f03ee07bc237808d0432161436e82531be635f46a9834f0bc2035c3788bd884a70c54129834f1a411b7636e869b869e46622c2c6c51b0a34cc96d83150e4d11be33586730b7211bc2c28637a6ea35f22c2ccb7192e2f2a237cdef0856340a0fbc6770cd60b74197826d017e357433985b908de07dc98782190c6e23cc6588507196e494c3c042dd84da02fc6ae86770cd61b340f681f514a61a6c987815b064e0e2c3c085071bd20864407426d84da16146a88d371a8619dc339866b0b7235042cc8a59065e346c18a8bca84db161438882dd04321b1433b86730cd61bdc2dc8a59065e1cbc29a826d197635ec6938de32452376c67c831517022e3c5a280cd0692081c23e912a84db086433586730b7209b431b8cb1195e32de18a8752996308641368bcb192e32be6f9842b1af92f2e3628bcb1701325e2cc8dcf085633da5e5c415171d18de6f7842b0c6d1cbe16e8089057a0a0401282190b0a1cbc071845d0185296616e82190e5e056c0ae81551ab636c42ad8db494a701ac66f88fd8dbe336a2c2c2dd043216146a187259a8e10ac672458580fe1c9416e8089057a0a0410c92bb269e1cbc2c288fd1af6349c6e58ddb19f2377c15b831501de12f4066923891fb19d495d866b09aa19dc1978d5d015e086404482bd0502009400f827d04da19cc3a988f30a0e1e04174862b00f216d447e83ff062a35dc6f984331af923f6362853d16e923ce6f4880f885634023a9cd2b0856338a397c06b0e5e335a2c2c02f004a19dc335867502b60c9c2c2814a8e5f01ac66c842b19810b7616e872503c24bba392c1e12576203a175c7cf0e5e04f216ec66b05d619cc2dc875325de19dc16e832f069e1c946bd8d271bc648a418a8b448e4b1d4c17592ef0cee19ac16e832f1afe478c392480d93ae0d944f54725869e1b14392880d0e4f1c9c5a0480d8cd619cc2dc82531b0a17849338d7506fe2e9a129c3151a4a34cc37982528e4b0d3c362872517b22d042f0880d1b091c961a786f724161c9c4068d851afa1c946a9480d862a349469986f30b324552393c415168d11be1a786770cd60cbc33a84d50e4e141c2378df68ea70bac97786770cd60b741978d8f1ade348418a86dd9b3232d436286730cd636342dc8bcb168a2e045c78503869a0d2428486db06db177c2ec880c85d719dc33582dd065e0bac6a18d391a6e346c18a92950bc6177465886c50cd619d495d8d4109aa353425e8b3f16ea0d2e36e83470696140a175c2dd05d619dc335832f1afe478c95d82890cea19ac95d84d51aba0d3c1b6872724761d4c6bd8dcb1bbe0c5425e8b3e8ea719d433584d52476141c6c08dd3062a2cfc25c816f1be10db633a866b09aa1104905872724760db40778d7b1b96377c38d87528e4f1b145a0932b1b020c54697436d8882141c91d8d811ad2465c077831501ae47a2144c6770cd60cbc03586c5199633142a6828885d719dc335832f1b1e35bc69083151a421b1433586752576363426a8d95097a141c5ba42dd86da0b74977872705d6055433586730b72018c362834f11e635ec6e58de30b321b7c94589011bbe0b9c2a98ba506ca051c5a248f38d8a153c34dc34f0ec6178436f869a8ec737dc95c8dee8e4f0b741b682eb02aa0db416e82eb0e4e056c6d7472785ba478c1b682eb1afe482c22080af0d8a0d3c207872717b217846b680d7014a1c5441287350ebe4bd40c7440f881e373a393c34f0cd619cc2dc920b08821c9c2f0821d17ca209438a80a501ae354c2cc8d5e8e4f11040578d851ada085c06b80a50e2a209439a875f04e20a0c8cd818b01da053c68c472581ae1bc6968821c88df178434d4313808e01e2175c06b0ce619ac6658cd719be0d3c2f085b904a6335216ecd5d05ba01ac1758155198d0bae22d82dd00d60c4c175815519b50bae905844105ba0db46bf91e305d6209438a8795014a0554905844100d6336466a83950a7a11ba175c45b02aa1d7c39a850700d6332c6568217069e09dc17581911b92063a16ecd7f0de2351c69a80d705ba3572378cd5d06da35fc22d82dd0e361bc46b480d7232d) (ReplayFast.packedGroup 6 0x1cd46db85070692365a138c2bf01c60bbc14192c105d6094c0f08271014a1c5441287350ebe0c4c6f48d910a0e0d261a792f2862737d4960866b0cea141c3c0831d09aa4cac1a7920885d70acc39391ea85bf112c8f94271a58219ac33a82df1bd209c46c842dfa58219ac33a80d71aaa35a4138c34f0a0e4cac0b984ca84a7017c6e98dcf0ab2357a0c7c6cd0716019419b928081eb063c07a81f79a7a01ac0b68cc6831f03d46a181f7268634ec366838d1a6a0dec129818f1aa234ec339866b0d9a1b3c32982eb1a8d063e69b818f089635020c7c0d503b6017404180a50e2e204c3cb818f01aa076c02e80a50e321ff43c1871310461dbc1bd931305c20a0c1388d3901124492138cd4f00d6331c030929504de0a1c1ba8ba919ca091c06d8cb11749063e22d86c50c6a18bc31480bd0b2a154c0c78d4084a703d420c421b80c20c4a0c7c4b3240503d6035821b031e03d40fb86cd0d9e086c32986770cd60d2413882df04a60c9c392836d082a499a1b6c36d081f2ea41b58b5a86db18e46d84253843601ac91b807f03c207dc07a821b0d9a1b3c329827104a60b7c1b6816d00d619dc3358cd90c72055c1978cc5062a0d861b18b4885bf0b7c6ce425383ee03d410d834904e219dc335825306c20c9c6c48397869e1bc21b0c6cd0d9e194c1b0827184e236fa1a4c6cd03c201fc1bb838904e20d2416f836d82da02240358ccb00ba10448f343498d9a0e2413886cf0ca60d241b0c16d069b01ac6668cd9069e178493843498d9a1b3c32986730cd6165c9618beb0b724c2a16fc06b02da333a138c06b2361086e07a81f72686078403f86770cd61b341c6821b016202f41388d7b1b42378c6b0805d06f6035490f8ddf03ea0cbc693926d062a2ce41a7861f0c1e363c96a82e084e3086c05e81f701ea09c40fa92dd0cee19ac19786cd071a4d0c16f83491aa635546b68d1d062a1a6a1a4c7810a12078403f837b01aa49b420b86f300b6029438c87fd0f060d242f085df0bb232d46b78315040e2ce434992ea869307846c28d99062a4c1a16fc59725864b8a138c6cd03ee0e34035827111e6333a144c6c517422e9c28385e11bed086e0fb80f504360a2490f82df1bbd0a266d08d6106f6378c366838d0d9e363c1a78ba70c1e194c5d4421b83ee03d410d828905be09c2175c5b905d50b7e36292dd0182153a138c6cd03ee0e3407a8a5306920b7c1388d8086931b341c686770cd61cbc6b442df8d9a0e3433b866b05be166c0f0807f01aa01749a1844f014a1c5c40987970d9a0e34138837b0a1232fc227805d0ce619ac2dc8dd3072a16641f08ba518561a4c1a6834906d90b7e33b866b1bee141c2cd42898d9a0e349a181e100fe01ac6678d711ab20b7c6d682711b520a2402180db00ba01ac66780611b4a367c3a983950b321c5c409879700f20f8c1ee428980ba078403f86c519e20324052871710261e5c96e80c10aa612cc90242718cee19ac397421b8d9a07dc1c680f52686078403f86730cd61b3c12982890436194c90585b906c20d3c20787630e2a209439a875f04e2004410b8191043a3612138c0db00860214138828301310d866cc8d551b220dec175c6391859086e0fb80f50d9a0e3412986d10d9e0a940e7821b0c4207dc07a86cd071a094c36881cf04360d3c36782a5101e085c02e834f2686078403f82eb104a1c543a9840e85d70d3c03f875f043a09c41438d0284371b3c15286c51b3232d46aa8ced06f6069450289c513d6282428485f706aa0d3436d821a851301ac66f8ccd199217841a7839684a74d0c36285971ae2361c9618dad12062f645d38365043a20943a792451b3d063e6578cd681eb104c0f081f70cee19ac0c780bd017e18cc2ca80f51af6363c12981ed03de0cbc69382eb1bbd094e0358cd7017e02f43178633015602dc366838d1ac22e446588de081eb063c05f80bd0c5e18cc05580b70ce619ac07a81ed03de094c1b08cb905110d8605580b700d633346588d9684a707dc52c846f051103d60c780bf017a18bc31980ab016e07dc33b86730cd61b341c680f503ea0cbc1298361069e32dc65cccb10b6932de0358ccb199e3324662837b062a2ce2658c043192d0d860fa934306c1094e33b866b031e02dc05580bf017a18cc31780f503ea094a310cd530c4233aa07ac6cd03ee0e3436780f504da010c32b8c978b8601e20c7c1f700d6063c66b8c97195f05b46d74c979b1e0d3c6d086c50d9a0e346b0837b24b22f2e3628ba10a72377a5c8cd8f1b421b3c99c4b8f8d9a05b41c44a599b2a141c392806b02da333252ac37b174e10545d049798e320292479c6770cd636a4397c5070e4a1cbc3c0459b8b361c94397c15b065d09b636886cf054a073c136834f0e5e203c2838d690c423402407c6c517422b6c1bd828719d11cbe3628d5919e236a40d2850713e509b63628d8719da35546ca81a506f6141c50240f580d61b146668ccf199215341a780f4831f07dc136818f0e5e05b46ba472f831e35bc1a781f71ae21b14366838d1aa60dec5d0850724b236020c7c1f704da1b140c792590e5d1d8e22192328e5f01749a181e108de1d8c1a782170e5e37a422180e100fe36a406c80a50e2a209439a875f04e20a0c90e91df0342345c076818a8ec71cbc6ca446f8d8a1b3c152846f069e1d8c2158da51bd2)) (q (ReplayFast.packedGroup 6 0x1104226855319b509c60358ccd199e32b436286cf24c203e466082a5232a0a1c9378aed03e62b4c2ee85e30696336a136c06b04da335c6b081731bba156c6ed426d803e03d48d286770cd60cbc366838d0f02060420a84ce843b020c3a980a51b4a03546b24219a34a347469181db01aa0dec052871310461d141018d2d0aae068469781f32389063e075813681eb03d4032801f234a19dc335818f06524a020c7c0f500ca0ccc94040f5803e03d48d286770cd60cbc0f591c5037606042678677031e0c3a0cdc06b19a1063e1bf816d0f0201ac20a8cd681eb007c8d286770cd60cbc07a8181099e021c36886c5031e086415e826c831f007c8d286770cd60cbc0cd87110d9a063c1c58181043a133a0c7c0f502e61b440b380e3234a021c362866b0cea011c19e828909a2152422e818f05de026405e8270831f0b9414f818f0f410a2636882f505ee02f414f827183a647120c7c1f303aa060426791a5010e1b44362831303a60674074861d031e020c379874d014a1c5c409872b026e0c546b785e11b0909b6140802f033a074c94381670439066e00f91a50cee19ac1978181099e1b340cd838b043b36bc0fbc4150f01066e07a80470582038c0c084cf010e1b44362867502ce05cc19e84ab05de1e0494b81d3033a08ec01883cd082a376c67c84331b85063e02d805d1a3d03d60c084cf234a021c0358ccb19ae332466282b703b60c5407a8cdf0bc2333415e8281005e46540f988fc81eb020c02e806b058233642128443014a1c5c409875101ea095410a82170502333207ac2c100d61654315864519b9007e07a92c1003e350c9778d4108960e540c781f72582478c69a81db1a82017c69c82b31a760354052871710261cac3cb82c700d6331c03286770cd608840cd825904b60ca42ca815d07ba0f8426f8d488337350402f82c700d6331c032822104b2059c0ad83112495063e00f80f525824bbc1368d4e803f066c00f818f01ea19dc3358271051205b40aa832905ba08746df42dd858e019433b866b06521e0412f85a924ba1082144c18f04e2007c5c7427183360d3c00f80f5258201ac144827119a10a260358ccf19ae1b343678cdf0ca60d32138c22100d6335416380650d8a19ac33a825b04b216a418e925d198a153466d84d5233908761cb8dae803f03d40c7828925824b4c0cd82dd069e078496091e300d61b1466b8cdf0bc22f6410e88250e2a1fe420b806b19b203346608cdf0bc2241c22780e5057e019436886cd0d9e19d413882f50c6a1934311859504b6007c0198467084e025c5db8cd3038617241fd84ab07990a2607a818f05120b760b682dc85d707b406142dd80ca19dc335928102aa0ca2144c06b04da3372138c06b06fe3342136c2bf0b524b820cdc0f5031e01ac9608ccd02da36220c7c6cd031e0e3407a92c100ca01ac367819b19ae36846b08d8f17220dec1a7804301b62e9c5e5826d1bc6183c30d8ba9174a325c327426d88b64732129c221047d066e07a818f0d9a0e3413892c104a60a241a7826d03360b74362915285bb4b04366838d0512066c03286c50cd619d403c82dd0a9213440ad8147072e36fa16ec6c509e61522144c6cd0d9e194c3628d871b3232d46aa8d9106f618e46188c210a062ea20cdc19b0c6e0d3c6d48d6906f60a22136c6c5008a010c8f2925113e610544fc425381ea0b1c0c786cd071a09c40f092c11a2a478c03291cd015e116c136819b04a6010c3aa87150e2e209440987350ebe1e5c6d582dd0442096a16ec25300ca16542d482dd07c601e216ec2eb07ba3752138d2c100d61b146668ccf19920d3c52a418f84e20b74208806b19ae038c07a818f1bc64b046c781e125a60afc8f186cd0d9e0d246ed871b0c9a1124052831706d9104602f8dca86db038c15f87150e3220943fe875f0f064acc1b692f0862f01ac66b806508210b760c7827101ea4b048f182dd062e104c1a780a301c64b0496982bf00ca1b1433586cd0d9e19d41a486350c9a10642f08bd9043a20943bf87f906da188c1cb859504b6007c03c8401230e152220cd1b51ad9104e96085051aa90c5e07a92c123c609c40c782dd03c24b4c36686cf062e0d3c1a4864d0826105e37b80a500be240c2f08dd68827038c15f80650e2a1c6441287fd0ebe1e0c1b682ef05064acc208c21504b6011c64b436d869e038c0f082bf00ca0ddc1749307260a0c4464b801f25110d2607182bf0d8a19ac366867505ea0e2c0ad817309a2152218bd2c125a636646c8844f1b1a038c362805f072a029438b88130f2e4d74960806507c60f9403c80491b150b760f092c125a601ac3628cdf199a113c2f0834f17b2240c10e88250e2a1094052418f81ea0afc138845b0c5e19146f080f5057e09c422d862f0c8a182c96091e305ba038c0c782ef062e0d3c1a48411261a035c064836c88230d3c159828305d607840528715104a1cd43af82752566004420a819086db0a7c67e434988b6016c02f88451a4a07d40c1418f831e03d2189c3131aca0334674431381ae032467e42eb88964d2a16ec06b19b909c61388ddf1ac215646ed427181ea0afc1388a5301c6063c17a80650d9a1b3c32680470442325c12d427183c203d415f92c123c60b74071825305be0bac0c782ef05ea0a0c32282711b620c4c06b8d5a8627029438a88250ebe) (q (ReplayFast.packedGroup 6 0x25ec422895a979705ac0e64b919a0e1aaa5c7c4f70a112c56041807d162923ce041808111e52c56234843a94b301fc03e835b040206d252ad2b112061f1a529c1f90715240e40c86aa91fb020c0408605130a2654479c5690bd5211623b8510906f485c006824e906b021406e80c28a9b167c375854c8f43080c3d080929067013c04b483187ba32cc038482f835e024a1bac2ad06f649dc10e8374905b00f41f483dd105732cc03748299d5210cc7f348279dde1664770482583e203fc0cb48238a3a108240dc105032d204e89f82129023038c28244c7829620040bf84c708490d2e1bd81db0695203e0f28315026d202e2c783c9079a0fec29684aa9003052c264817e8fff03e40f581bb032d1ff611f8301061d1fe6023840100f11fd63fa844708a243223fad0e7088a43323f7c08503a11fb629886d88387012c0e147eb870a1b621c0c3810db11ea606f87a88fcf0bcc3f0c6e707151f7e32586d88fb3192c35a85d68faf012c04c47cf85820bba3e5c2c10c8a0bca175c06305d51f0602180968f7f0ad490b47a9809a1ea23ddc019012d1ebe02580968f5b0d3c0f0818a8f530a7c04c47a587260f6a07bc0f702951e8691387468f2f0e7c1e547858f0a043a3c8c0ed021d1e3e09c91bf04a91e1e15186d88f0b477438f413d897a04f23c1c4970221070e0e180dd012d1e061c983dc8eff45142c0477b81ba02623b7c58f07951db638f810e8ed746ac049439f873e0e7433f4769809a0a8c04c432d8bc61c4c2ae4325864a19c419640f3889603ca376c05f0dd91d8e09291308ec30204959475f81064bb2103c2b7040d1d5602f92448ea703b4965475180fa4ada0c7c1d9031d1d360308c968e97076498b4743888a4cf23a0c3f722a101c602c807080db0164036406f80b201ba039c05900e5161e3418586831701fc0c5424d80ba0932139c08104e5063603f818c832301fc0c843dd80be0f72049c07d01250f6e02f83da87c3017c1f043df80be0f7a128c05d04a1095602e8254849f0174127413d80b604f209cc05b027104ee02d813a826f016c09b449f8d0a127a24ec6850939126e342849a84ef020413b441b8106106a356c6810d591ac634086b089331a1424c4275810209d239ec3592209162634185888b031a0c2c045838d06160a39ac81b0fd51cce40d87be8e5f206c3ef45df9056177a396c82b0f511cae41587688e4f20ac39e472390261c8a392c8231b0514ae411852a8e371e443c747198f221dea38bc7910ed91c563c887428e271f643eb47118fb21f2a385c7d90f811bde3ec87ba8de71f643d746f18fb21d02377c80b0fe91bae40587ec8db7202c3d646cb90161f8234dc8370fdd19a641b87e68c6f1e1c40046218f9e1ffa30fc7fd0e95005e41280168c3b20cc36545e390621b2a2efc8290d95177641386ca8b3720bc3654597905a1b2a2a6c8110cd1005e37780168a571bac00b434b819e01641a54529869e078415983748a4f03bc292c05b23ad0d260eb83488a47019494445098dc620d2282c05522650276042809c8133021404c425980ca096220fc08b083d108e045842284c30194130425d80ca097212dc06504b5097e032825e85030224140427b811209ea13ec08904f909e6044827884ff022413f45038d8a1492267c6c50a4d11be3628528884b1b14291414b80c6052a04bc085012d025604280948137021404d407980c201e2210c087222906660438198832f021c0cb419d810e067220cc6c50a55105e206801e8827011c89a441180d6335a1cbc06b19a90db60358cc0869b1d24101434ba57a01b21a4c07f01da068c0c5431780760c4e06892c924550b96405876a85bf034491542dd89e21a7c35d42cd8ec2204c395828983c2017418a92b484e3163c1e4426d8a9e15442448528843b1f3c3c242198daa0e220fbc53d1629067e0a7830e81eb1e1c3d240a590461cca00fc0a51b5e007c07a80a5030219dc33591a50652133c366838903ed029607a801f00d602940b68cd7010607ac8e281bb034247548d2806b199e331491f8cc119860ab402d81e5007e067c049870b104a1c543b18cd8833f01ac141828724ca3332052c0f5003e01ac0528cd71b4235840b380d506f605cc6ee819f03e6155c6ef419f9bba46946938d1301d6016c6b0924d238a0684101874910261cac09c84b3096e4a7c6ef40a581ea09b49608d150d9a0e3400f827102ce05cc10c805b03ca067c05e81f305be02946848d671ad203ac25b821c814b079414480d506f6016c04180870d8a02940ce81a1238d0a266d385571b51029602d808300ca00bc074825904b60c442ca81370e5a1ff438c8799014a03549008da8833f007c07a86cd071a4b0468a82710432079402d80870da21b148e2819f03a603a406d82cd05120b7410ec1390e5a1ff438c821c85bb359c25984b7253e35a2166c0650882030c16386f68513007c8e281a101ea4b0468a821903ca016c041828901aa0dec8e34289803e03d48d2866b0cea369c2ab8da909a24a7a10cc08301ea4b0468a801f234a0a2416682188513017c6924271810646940358ccf245a3314664805b03ca0dec1388cc301d60a240f98cdb089a029438b88130e5604dc09c83110a6e1e02144c06b234a331402d80830d8a47140d082030e921d2c40987fd0e561c6409c80a50966) (ReplayFast.packedGroup 6 0x126c3da87d30eee0d945d287ab8dca129c3bcc1f90abd1dde34f853d179d1a6e1a09272898319c42608be909ce13845e18bcf22e627dc1ad916f1749130626b869f179e13645e181290ce219bc18784ab067e14c45d2835b13ed0f3e35085c70dc61af21e4c4890a050b9607c819685bb0b941e782dd0e261c2c37b87771342135c27d84fd09ea13044ad42dd8de20b744308777134201fc03e81b702160f2433ac67122f5197637284a68983252c4b6853d08ea4564260855c879f341c17285e30ef20b9403f80810cba32e2172ccc305bb19d41e7897b0eee268403f80830102331c3e387c90f6e1b6c377869b12b611dc3d58881130a0b743718d1b13350b763bb89a105ca172c16e86bb12da19b426c8593074e1262440c3cf12f6020c03f8cc70f921b6c34d895b0f9b01f42ff8d008f5717bc47e8b1513351a6e041807f079e25ec66387c90db619d4298812d0d351cf625486790b251a6e172808300fa12c467183a7130a17fc21e44c189ae1ddc4d0869309820f9427e894a8ceb0f3c4bd84d70eee268403f80830a72331c3e387c50f6e1ccc3e9855d09f613f427a895b129625b423b91590d260f94260443b890612a21e7c52f0d8a1ddc4d083cf13361b8c36c85ef0c0e181447e889f130a1bbc64b86830b350f3e29786c508760f3c36c443b8bde2c5404180810f4e1a6c68d43cf8eee2684372892f06c623fa1e4c777134229648b4892e85cb1ddc4d0808301020b94371899b07921f4c8d78d1a87931ddc4d082e50792256c1e7810b12961394371899b08da32fc2ae85350a7a25b434f84ca8793252c3bb89a105ca1b8c4cd846d0daa0f242548483090233144bd896d0f8a14e426f8ccc85cb0f3c085894b00fe020c03e82e5185a256c298852d10c225ec2318cc70f921f3436d871508761b240db42e587921ddc4d082e5113e1cf44ad84a90cde19d435d86d90c12181c2e8473d85ca227c1e4894b11e613944bd86c50db21824303898513360ebc39e42e599ae0f243d5895b09520b9433a898519d61b623d5ccd7079e042c4a5868511e622044bd87ab0b361b141d886ef0db232f44c24cd799ae0f3a253c33f07150b962548cc50f920b942534cc98d0a166a4cac72f0fe523ce03f80831a2a2112440c5f713291ec637186d88f571a142728d17093d129e300807d01020a4a21cc6050cad0f263d58d07074e020c03e843d0f4e1a6c1e483bb130a23cc4ca43c9874e01f404183cf0f56341c21e87b10e2a1e9c34d84a700a60f2421c87771342020c04088810db219ac4ca86bb19a2343a440c77713421b944978a5919911eae1e783a70216252c041807d12b633dc3d587b709ca127a21cc08300fa17bc65e8ccf08790f3e4a58d130872220467583c5878a00841e748818872252c689895b09ca30b43bb89a100fa220468f8cff0db21b8c4cd846d1de122064a58d1312b61394041846321c910e64a58d1312b60eb44a58d1312b610e42728c2d0eee268403e80811b8a3b7c822829d0db21b8c4cd873d88da42f221cc94b1a26256c44f873d130a0ec430084388fef166c37c86408873020c03e899508c610e466788f28e7b252c689895b113e30b4675873d0fee34842c947f78eee268403e80810b8e266c440846d0bfa0b5432082910e56201239ec7771342020c04085650ce61b644ca86e50dc617dc2f5892f13361fdc38b873c9a4301544a58d1312b6139404183c708c60e6c8724d1f809e34761cd83c69a2f1bdc2f14d158f921bbc3bb89a11a2e0e9c1d88985197a34543e486ef0106020468dccd11329345e3e387b70eee26848ac896d0d3e0d0435f4c2d8daa1ddc4d0808300fa345c616886108c60eb421c87ab0f621edc38a915914b225b44978d198d3e459a68bc08300fa1f2436d8463075a10e268ac99b0b8e164c33686ba9a2701fc041807d1a1a25ec2318cc70f921b6c683843a9a23118c2ae4d0f8b8e266a686c52d090612aa3bbc7771a17205c93f47778eee26148d789951a1317cc4794d038f6a1f742c08663093134061d9843c8a27150c2894cd18be23342669c483095d32f604180810bde1814669899a8eef49fc40b91af0f8a1cb43bb8d0112b6340c65e8d078bea2652682c5c90b2532f61d6894b074e33ac041807d08762c544cd85c90b26159465e4d03a4fe205c396808300fa10f4301823b113d340603f808300fa3314663897b0a5a12bc1d383bd129633de231843899eb051c35384d499e31a9c1944ceb810602042f786051336265458a8ccf19a133a61de8ce5890212b2671c3bd0961337e2cd86ef0bd5337633c859300aa0e741e34cdb890212aa66cc6a7028e0ca2661ccc310c1335e1ae812110c1335640c86ac99a72654668c60f0bd1333e34d87a6997f32fc4bd84730912126c4b687b50a7a33363e9855c99970ef48ad47778eee04a44ad4cc982462182663c5390a1d331603f808308e6120c288897a9207240c3ea4cc386ae23fa660c6f7103e1aaa65fc07f0106211423b87c719771edc24d477789ce042c344807f0106020447f86ab102e1ddc3da91af0936198c33383510d9232ea65ec083010210c465dc5eb132932e61a888fe996f205c3554cb58dce1b62658c7d30faa1ed440c849b0cc21aaa657c4690bf610ea656c5770aea00d264bc35511fd23f62f788fc985b01fc04185310a5e)))) (q (q (ReplayFast.packedGroup 6 0x1c6610681ca8bb308340e745a3890611ba287c30d03a10be62d1867e84db09b445a82f904da00a4058814b0e32176427a850e8e331b9428745d984da02c4014814b05f21762333c59b0df218ea2edc6070549176668c850f86d6236217cc50f04da237c49b8d6d06ae17646bb82f90cce0dac2ed4667816200a40a5808b010e061469d45db8d02223c6ad861d0e320d441378d808bb322d4136450f926e09b42878d791169143e49b808904da237c6b683570d0202d4059808b010e18bc6be8d7f1ac236046c185d91f2e176c2f187110dbe143a2ecc5d90bc2178c30e87110e320d4433386df0a19360e0438d831e1605447d64d83810e021475081af1f22055c7d64d8186d6233a6bfc08b016200a40a58085010e122420c8d7f09923eec74e842b1f7935f60588029029609b446f89371ada022c04381851afa35dc69dcd611afe34ec24484c9083135fe296836b1acd35ee15280b31af535f649b80b30dae022404282a51af7029c17a4d798dae021404482e9054925f60c2897c85f30cf417c48a5914a26942fe88a0914b17c42fb88a49aef1b549424989931217e42f989a4931326242f8898c926f237c13689371adb0dac426493784da24dc0a9815f1ada05646bb4d6d805202c40a5891f1ac209b249bc26d126e02c4014814b123e35861b588c09a770214044834f1d7e06a478a48b586d622d249bc0b10052052c49b8cdb11be09b404280871ada055c6b0836b1ace34ea6b0c85b09ce35826b6c0b10052052c49b8cdb11be09b41b5884d1ace061404280871ada3c226bbc1851ae302140438f891d2a06bc7824d6f88260e3a6b6cf8d035e3a726aec2170a55356e2fb88ce916b0d8c45a4937805202c4085814b123e237c136812906d6213445d88c1030a11dc273849b0f661f0c493c5390a19247e0458087091211ba46fc26d005202c40a58085010e237c6ae8d5b126e247c36a89269a7b083469e495d89ce257248fc91f1ad708341c54937810a021c36b8927839e05340e8491f8116007c8b98089010e1b642978d6d06be247c4938d6b126d35b60458089010e22ec46088cf09ce35ae20a904d069e3eea6b3c4e71175247e273891e9ac302240438fa7069e40f26aec085010e055c0a881ca9ab700a405888df029609b404280871ab608340a6815703a21b5469f88d906be25026adc085010e34f609081ca8df71bec24d426d84da214c0908029016209b442988df029645cc4758085010e072c0ab8085010e074436a852f11ee34f41874d3f8d3e1afa69ec08b0ce21afc488890709ce105484c48df810a021c0a98159039509b646f8d3d04da34fc0ac838a85f30be41874d3f91be34f469f826d816a02cc058808b010e1b3436a86e7121609b431784cf11ee241c29c860f215d356605980a705e5355637c859a997732ec2cb4d179a2e12626a9c681172134fe45780b10052052c46f8d3d1a9e24443478085010e0e2c0a68d3b1a7e06ae0d68e7303563a520d6c1b3035a3c126a7c69f09ea1b9435f48df915e0cf41b288de9a8f06a47564d3f8d0213ac27388e511d633941de88fb0bfe49e269ec8df06ca22ba69dcf211f4e06a47694d35858608a412d4d339a62088429186a505fe0c3c0a683289a630afc6934d2f809e0262118ca97075e2a1a117c22f046219fa695c081055249da693c22104b534962cc83de9a4703bc4f24d21856e07a490b4d1b81be0a6404c4d1581ca344e0f780c29a1f42141f9909e9a0f17e44974d018ad2448a67fc58919ef44843564ceb80c61332671c5690b01335e31e8ccd8df22072415c82b07b5331693d850c8e43043c390806e99870a1c66147678c6e1d9a661c09325364ab265fc1df01de062a65ec7130bc51e0e0208782997314bc0e84c2d87ea125c616806e992f03ac0778e68985b1c840884bc1820a464a4f2c05b26d9277e02a8034934315e44cdc6a50cfd261605780ad0c5d25ee0f880ff029525b60ec91f102751f26388883f0f921bbc30785e50cbe1b8217bc0df01310bc617b80ad05e10bee33882fb22f523fe22d84d28d8f23cc29e87b30983445c370434588d2200a17dc4c102161a8434f869d0d0e19c434d8129068a23fc1a9835706aa28044ec8a03138a0bec23a823b0d8e281a47fc89f101a0d6c5cf847509b223cc3d982ed0a7a1a5c261834106b60d7459c8b9b15a60c5427e823304ba407a44fc9ef06b62e721a2c34102521304085869f0d0e1b941a2835d06ae227c47f8ad912b7136429e877991e61ed41c587d30ef123fe343869f09820d0409486e5068a0d741ab889f0d421a74119823b04ba0e2416582e911fd252e365892e91ff1b9408586c90716059447f892f16862f3426c901f048e29b2497c5670b0523fe36487e30fba1bdc40288f317a223f630a863c91e711d426c849a913f1b245de8ad7047614f45e085670b061f6c88b86e10c2a0e241748bc69103185481243458dca0d041a2838a90c3167c33487da868b04a4338869b0982042c34f81f9068a27c44f7847509b214f48bb849a868b19c4094869b0d420d141b589dc868b19c434d86a10d3e1a1c1a2836b13bd0d1623a835506d6270411d89e3068a1b1e36486c70ace46da260c6a10d3a19c426083570d360dac4f247778e2620fa260c69d098204a45e144c18ce245ec260869f179e11d43508b450216) (q (ReplayFast.packedGroup 6 0x365c2a74da7890213426d2c959048e22e26d0c0bb016e1a7c2a84d4b8682352c6cc90a09b3f25ac45e824710f9366605d80b700c615442a7869f1b2f12242684d918aa239126c5c0611c81360e86f85992205352e6a586b9017602dc27a85512141352e1a084f509f613f426b8d7d1b16360c6a588c69b07362c05b80bb09ea154427e84d7212236246c88d930d320f546c14d9386ca24526c8c3651259362e05d80b900ca1a7435e85b70dc618ba6c4c1ab0ce21b941c5816522f5360e05b80bb0aa201944b5855d0fa2445c3708599206935f60328063064935e629883c69ae30a5c1774d6d8a5e1b626b5c8b7048e25226b3c06500c60bfc1954d4b916e22f46a588b89ab715cc2da4d4f80c238f4131905a9a9711d434b855d05da1f42376c7030f320fb497c424f8dda093a69ec52f03a534761c983e707b533fe05780ad0c65330e1cd9348933b03b40d4818c8a3b14748c9422b8456096239dc34f050e1cec0c580030022267239dc73b0e721d943878761000a024a4d2c507032126761548cc2932f0e8c33f465585620952328c6510da619524c6c0db00f12626032825b0056030a485c6a70cfd1fc62ff87f092030ccc8c547f1875e16023e4c5f10a721f2433186610fe217923e4c5390be21f2444748c986ba23223ebc6d7039e1f5c0e648df8ae6237a478c6f30fc523ae2c980551a39232630180910b361b6c21f48c58d4e132a447c5390a15220e306856f0bc90f061dc83c100691f6e14587db11d6232447888c51a0e0a2c44187db11d623c446285f91192223c37287dd100a0cf447dc389059618f2478c23b051523ae1b5801a91a713f42e847db8bb6234c11d85db131a26744c488eb0fb624ba475c99d134a15bc34c8889048e19a4442c61b0b3d220e14585db110608ec2e74883816600ac12c828b0bb60cf444188d31112214c4ce48838516176c19e88eb110602d405988850c5a183485848eb8516176c19e80b50166022c04488eb2082427431689970bc242c2475c0b30516176c19e80b50c5a02cc015825910a6223c85848cf8c7a341c449c72f100d223e30688ce90a7091c81147198d3a06ae37286bc80370a2c2ed890b115e0cf400d810b025223ac11d88fb0bf206ac48886e51a9e23c447987b90d96162468383b11202239434e85c50d790a362348640835708ec47d871911d5006e14585db121622bc19e8085010e0c3c14686710476214c47d85f9003606cc488868f035635da0d9c6e509f61afa00dc28b0bb6242c47d85f9051a214c457833d010a00b400d88eb0e32244437286bf09fa23941e5846d07623c9476581b3228d1c662fc868f0e230ecc67f428d810a021c38c428b851a1c44488888f067a22bc34786ad0d02224c6be88170bbe242c44980b3014e0214044887305e60b54761828b206d223e19e828d0e22244434088af112635f44478d81102e177c042808920820a2c76b497d8d0213ac5c8488f867a0a3445780b3003600ac12c8873111e091c48085bb047d223e045801b0056406c11f858f203a109c80b4711851a22bc19e801b00561b9444787110d7a34f44be8901112602d405980a701160224485887305e60b5412390112012241c31685e1202934f62e3823e92fb006c01585bd047d1c4605a80b30d3e1a74388914311e2240429e89070c66186c85748df8b7e164a46cc6e70711230604580870a5e133a45fc33d0dca35aa45dc69d0d790a361b5828c911f02cc0158258909b11a41964711816a02c404580870cde154420c428d851a0cf4045808711b2223c1aa8d5b0e2223042d188bb0d0a178c37b916b117e213447985350216106433e830e909b356c1aa86850bc61bdc042808709b211d44ae81f90936042c0e5884d034635c2388c085010e1c444268d8311bd257665e855e91bf223c1aa8d4f117e14dc45d84770d0a44ac4674711830a353c280888f1ab60d5405a80b1010e152c45f92b10a6e1c446a585e2914b1a3426e8b9090df205c356485b8dee12622ecc6050db10a366c48085010e0a3442d886f0a621762437c28d1ad9218e20a910a90b721bc431885b09ce1a3c1aa86811af121be04280871a79218e1aa8681010a021c6ad884d1b0a359c45d85e30dee08340e781cb0a5e042c46f428d9b120d54340833d04da0a341b58d5b117618742ee85a30e2a1f0c4608185256222fc4318085010e13bc0488e9c90c7135c04881b7036a042c0fc8178851b36241aa8681067a25f4273828d10c61a3c35588170bbe18044ae486389ce1a046c8428d8112139c0d083550d020214043886f1b16364c35788170bbe17bc2fb88a50dce1b644318f95051a3a526c9c089119e09bc8204d8b86aa1a046c58d919ab636362ef88170d61362e059802b04b20d5434080870d5e205c2ef85ef0bee229437385bb0db2265c43182471f2521be27383550d02362c2ef88170d5e21ba6c5c5f7110936261b5888e9b0f3c3478281a51ce522862fa88a08bb7021404482e90bb5361604280871b0714c409681d09b031a3c3564d7f8d4613426bec5f7120d25761b588c490c70d5434088cf10c61a3c296895d1af3180c5c8491f816a02c40458087123e15442674d778d0249e26b0c5690b0525f6045801e90c725f44314d3b882a142a49bc4770935237e24d8477118117a613785e88b47022c043852d0b45) (ReplayFast.packedGroup 6 0x12f409c47df862e0fb44b64317862e118c8464397821605ea18bc317072e1f7c70a495f8dfe46e436ec0a9004e006404b83c703421b723efce071b691eee3b7849502250c5e0b88316872f0c5c70a8171072d14ee85b83f321ad0e5e6e283f707ea42ca18bce150f7a0e5c7ec83171fa614ec14f80a90032026229dc03b1d4e031c29d87bb0e1a024c14180b9015238aa3ddc0631e8203ac0328e0b1f9914ee05b802303421eea18bc7bd072e385405b8023062e068429d87bb832e257a29dc7bd1c2a0e5c70c831780c63d040758065062e3f321cbc7bb072e38543de83e300ca018c23190291ed241a407582df04c60aac37e91dd0e96137c86988410a751b7624a8110872f118c71a87bb1c2a1ef40328063211a40a47b480eb072e0ddc18a92a0872f1b747d980b901520bbc17a860721ae01841cb80b700461f7c29791929c6b1eec71a84631f661b760318f6900ca40a495f86dd208d395635c8d4e9c6b008c05b81969c570cf4177453b83b203ac067803b00ae1bf437f91dd0e4a46e43a581110966125429d810d09fd1eee3de80b7004606840d187bb032e3eca3ddc7bd035e0684054806300321eec04b8e8a8f7706843de81af0152019400c87bb012e3aca3ddc1d90f7a068470a83f307ee06bc0678061072e0f8c3dd8ecd1db63b9c77286b91be6353c76282b726a53896031806102e9388e05c80a907020bba70cc1a10f7702a43dd4e1580c2118c729432f8d4e0cba709c03f03520442705d1ef101d38060308e231c4e0f947124dd580c2395c72783e51cbd374e70083e51bfd368671a83e51c6d1ef66e987bd00c236846ea8e3c9b7f018c0308e1307ca38526d0c7bd1ba636840b580611b7e382a707ce2b07ca38b26fbc6a309a9374e70c83f31ba6383c6fb8f269c1f38641f98e0e9c33374c3de8da120fe05ac7914e0f8f7a260a6e9c3ed07d21ef46d08dd31e491ef66d083e3004e00643de83c7094a381c70783ed1e5d383e03083e3004e00641e384a51c1d353e6a787df87021f7c20b4e0982e2074a3dec7bd1e56381e1f18e05804e006413847bd8f7a37de0b58da09beb018c33c866d09a91ef66d080610f7a12947028f1d07da3c7a6f9c027003237c625183c69bd719f433884d49bd337a471e83f520fd37a61f783e71c75379634686aa9b4337741868da09bc7333493f4da19b42378c79483f71e4d378e1f783ed1e5936860308da11c1137766ee8de307de0fb484f4de3a11e0fdc8464de180c2377c6f083eb1cbd377e1f78dde9bc301847314ddf87da43d26eec0611c7a390c1f58e409bb7181c36c4417817202a417a4411817601840139355082e10426ebcfe507da3fa26eace3b07ca39026e9c16b1305130635584c110291ef61f187bc9b970fb485e4dc99caa371685a83f321a5370e71e8db7211936d686b83f721b5368670683eb1c1536663cc920f229a485c00581389b2715a42f985829b2319e433684d09a9f02e405486490bae182417945b7856e46f22d9c5b70cda16ca6a5c88b1a47457c358499987de42324c1d08d12db0fa4841476f804e00643b7495f92be3e2c0d48ea692bf06bc0d18e96929b1a24370494b862a0adc4b649478a3e153a468c4ef078d226e05d8027083d221e0ef8d228f7b009c00c83c68d2f14b436c410d9a96366408687bd0d721a5c27d83e3017202a40328061004e006444d8e3d203236dc1e585c7110e0bd46a7489b87c60184013801907da0f943b78e3a906301847234015802a0014418485780c6018470c47bd9a961a5c6da8d99017602dc27a85508d2f04346cc83411afa1ef46c986968f7b13f46cc410d867e366427d86e5021a1af46d090ac8d2f13f445b424b8c0a164a086cd7d021a352c6cc84f5017602dc03288d11b8504366a58d9909fa092c08685c108c625321d5c6010b1104366cc84f5021a042c27e84d70d2e251c4c189690756255a34bc10d1b32059427a810b0dca13f412584d70d2e250c4a6894512920f5c23a849b11361ee4300894a8d2f118c6a543d785d20e3a125cd4b1b32043437284fd021611b44a184f512b62512086cd9909fa04346cc84d71a96009c00c824b1b7e0f2c2de85c709ea11b44af899912de0eae23a86970f7a23ca125c10d1b32135c0318061128613d40ba894503f2460a086cd91007601840318175041a07e46cc84fd1a96034c26b8057004e00646e2824b0b8216f41e58db7108e250c037885710f225344a386ff021a17e42af8dad0fa622dc68182430756005a125cd991b2200ec6e2806309ea13f46a580d300ae371c8488f5f07da03ac423806f128a252437e83d70a56092c6d688b69b8f02ec05b85509b8b366427a80bb016e01946e1c551204136466cc80bb016e018427a8d909b7f36fc1f683f31e4536fe0308e0907ca381a6d2cda510f536de1f683f320fd234646888869b6b018486f8dab87da39926cccd991b55221e2e585c710f211b44434daf88ea12626d5cdab0682429a6d5cd4b00c601846d58d99099a21f426f88790816173423488869b5736bc19f86e50d7e1a743388d3f1b5a45bc6d58d9f09b236926d7c06300c20d040be817b024244e26d6c6a1066a359a6d5c0651b3240826b5c2d906f923462de85c71ad611b44688247133120b61c9882c9b53136427289449ad716f42e58d6a9b2f02ec05b80630aa2))) (q (ReplayFast.packedGroup 6 0x1cee156873a90170154405480183ea200269cc0411b7d34de22c841e8ed311443b446ed81a61bb2690c05d1a411b1e34986c681e7034c0794cbd81ca36d24d2c5f319791f2630787c883c7078c4d24d2588a6349268cc1ef0aa120be01f882e8a2711f42894b158bf62c523b0c2b30ec11d7e225875e8eab0ad43aa475180721d424a5c05512951ef60f987bc87af1b9c1eb41b3868606ca441c5f1110519ce27a8d18831f016c0c7466b80fe020c6a18d41010234e49608d3726523544339866b1bc137fe362819d0062470c05f9349003d14760f9851c9be70484480498d80862632411c1f3104509e61618278802b166400a4df18066107a6f0c5990b720b726efc4690ab9377611082589baf13b42544dd589e613326e9c601125d371e15f825e9b7f125c0894001a6d20004007882a9b6b0dfc1094da1844209726bcc5f90b01353e3208ccd0d6118b633e832a81ef03dc0bf424f88b20b143164015802a093a32ac2170ca9227e44f835306ae28026a5c35306ae280a6a3d09d216217848204cbd8766338a650c5fb0bea17fc650446788ce351c7c6453b87da14ea625c6150c1e312a639c6a50ae616ba3a0cc731cbe1d047314c739bbe36d24c7c3b318e5257e449863c8a3b041c28e47c181b61f024a5c2970b1e251e111823e90ff120c281486183e60b9242bc67f073e20de2bd803489831a2426048318dce194a3ecc1070a42464a3dec457128d1eee37183410d7918ae01d80d100d918a631480c10c551e862b38d070c2a21823b7c2bf04b51da603f805f096a078c37a8d1c8dbb139c2708950862f17fc891406b80d60c5c3b483e307da018c01380190dba09c47bc476980d60c5c36e8e0710ad1b760318dbf07d20fb47b243d1837a025a189c4770931090e2fc863a80d71ef418b86dd062601ac121889b08c60f421e9ccbd0ac50f4600f83e302e201847138df307a238dc72a8e5e87a3018472c844b0106019471680eb05560f4425984bd1b8e39721e8c1d901aa2792122c6e70719090e18b806b00c2090c6d083130dba1ef41e88463048a05c470080d503b203ac05b80610046203c8f78749040606840d181971c390f46030806b04860c5c6d083130dba05c41bd8e0084934ab43b28d2a848701ac18986dd02e20c5c3de80611c0207641248243082e0a0c1bb829f1ba600fc0d782df81921e82124c31700c201ac3de86dd0626375432283d108a609140b88e0103b203ac00c82491c96035c16f808100fa38c468d8dfe85bf0ae402b912884930c5c030806b0f7a1b741898dd50c8a0f4422982450b321ae416580eb07260b7c2dd8249097a37148a783e084930c5c1f2831309ae352c0358249075e263a1e8ce6107ca394216fc31700d61b7418982451baa1ae4165859910fe267c124d27f103a1d6c135424580ca01847074243817202a4179406b862e0fb41f487bd007601ac18986dd02e203ac1f180bb016e019412487d9019e090c122902f204e1ae416f806d1a9e404c3b787bb09de1c7c8ee8dc50aa240b216fc3ed07d2019481383e3007603ac4af424580ae0b7c1f6806b015209143b49075053e388a16fc1d9019e03ac16f826305561bf438091dd23a21d2c1ea83d3106d09160ec80cf07c60fa41f6806b01d6015c35c8e071a9e419c16f826305561bf43808841242e47741e9874a84870f8c1f483ed007601ac075806504863b7475b8ef50f761ae40c487031a9e0b7c763424387da0fa41f18065048640bc7029026848706bc03e80cf007603ac02b883100da1e140ec80cf007603ac0c7874b048a090c1e883d3239520c60d7803b01d64b223ecc3e307d20fb46eb8e051ff5092618b86dd06260fa40b883e3004e00641248df11bad092618983e31be60c4c36e831707d20fb485f86b900ca409c0ec80cf0f7a00ec07583e30176015c01387d90a5e14c49a484ff217612cc041844b072a1d2c4f287290e62005c3ce824907c11f6618986dd062e0fa41f690bf0d72019481380cf09ae1ef405480570032025c76e807d035e2194358881f0e26157422884bd12951dbe0328263205e1dbc8134467835e068c74e4313862e1b7441883130a6a12f467587d886270c5c41883e308ce0fbc1f487bd07da00ec03580eb0dba042c05b80a900ca018c030810d02ee378481590bd1bba084c6bc81a11a9e0c4c8394ddd80ca40ac1bf907304c6222a6bcc0b70152009c00c8d790425210e03184cd017602dc42148318f7a119c18b83ed07de042c03180610d6205dc40f81f90e26158a233c3170f7a042c030846707d60f9c25c8e4b1bba13ac4184ddd87c602ec05b8063004e006426683c7108734342a748318fb21b723efc81924fd1f661a0897088cf1ef4085806300c205dc03087bd0dba03ac18b8e5b088a018405b80a90fb2084c3ef80651c5e015c15b831503ca119c8f447df80fa01fc70181bd1c3d1f6603280611c5e015c1bf8e390556036418a81e523d20cdc421478d86fa158c389878c8dbb018436e83e31c820c5c1f28e3b1c0a20c236ec31707da1ef4030819b07c6019400c80250dba37744c1901d21460b7c82e876f0b1e128c11f82a10fb21b6236ec6ff0fbe1ef418b83ed00c63d6c07583e3237200ec05b8027004600641e386dd092a3b440888e130342065c7d24e15a15e426c2f0903e9c17018c0bd4dc583ce) (q (ReplayFast.packedGroup 6 0x47b679191eca3c70d8c8f14379a4fe207c389855d06f2157a904c4c1240f48241b59206a4132d6430d8b56a40f2e9c30d8ba49e4749fc40a836306ca445c5a38f2316890de6344836306f2354c23185f5176d481636f90a4886f17d421b52039c8e418c1319022a403404c37051fda3fa1b8208ec531221e00d408e84aaa3ff13945dd420583a607441029192a3fb0d941b19320a3231a9c8c84cf599ea13fa8fdc36324ad317e62f8b72a3e3139c59e4c3f987e2ffc2728c0c987f139c61f51d9a3e24762189d1f50d62205c3da8313244947e62748bae8dd3417c1bd8fdc8003017c00041c78dd2071c36c51f786ca0d8c5a551f5969e0dac5ce51f397922f748948bbaa3e314e461151e3a3c62f728f6c36523d72e1c5b9912916d1479e3588365102e0d8c3da8b3d06262d0207ec06b122a0d8c47040fb81f603f433f51b58d1246d28f2d1930395478e6628bd2a3c314bc21251df86760c9a8eccc23181a44a45ff51cb88c6472a6d1cda30fed475e2488502a3ab17ec6a951d185820bd28e6c5fb1aed472e1d684e521791f7e3ef894c868b26ac46a86950bf60d128e2c019004e01841e68404a37f2fc42718c008fe315a43f851bd8ad217928dbc60f19ae1ac2730c7dd1cc1468630791a0a36b1a4c34a8b7c998b1a4c2a1847d198a1b8235ccf570d723d9a8d8c531095546b62b785e698af138462b4d418d0235028d5c08d03a5469e351867f106f15e441b4f979f2e00d28d2c033047d215e3518856a24313842738b069ac317cc6b04a5589c22952763c4ed19b51db6295876c9c0f183c70346fb8df61ac2703c6010d063b1c70391a31009092615482488697098c1a549a58d0626926b0c6ab224235828d1c7dd1ac144f619a85c5227946862f982d912be3582284c4fd0a11467e045932ca33b1cbc683519b8d3e13c4284519980a2094a8cbc4f10d81381e2b4863d050a381c8cb41f78a7207da809c5392025465e2b485e6a05f091c817518f8ade1a643069183848e167a8bcc4570a95124e0198492934b26942cb4b298bea2ca28bbc10b09ae126a8b2c2c70455457e057855094ab1a3452a515b891644b28aac2d705aa29e28a8c2d915cd3c2e41c8f0aa28b0b5c16a8a7ca2730cf493951358b960d0a899c2d50c7944c6245867e9a9f11a416a8d4ea2570cd48c55129875a118c272917906253c2e349853d1e150d0e27e8343227d311629e8e588ce71b9426c84e50ce63112893c46908c62ff2892c2d9148d44563bd804f03a1443616c8a4aa20b0f042c950e786761b025e5c171179543962ef936aa1a7115c20f50cd875a4562666d009199a463a85dc81d0dd6167a766c5731d9934163028d04a16f3b343dcc2c704b110de23b841509ca0eb42318499086e1b6c3dc50b58c0617d4566509b8c0617d4587450d88ee14323bdc1cd0ef60742197c147065d42661d68bf4933715cc4cd5091882a223a80ac5f52029249e23b89269b6b0b543fb4c5f89ca2da261fc4eb17e130de6da8c3718be137c61f507f8ade18342f34df5816e153c6fa50698c1e1302823c0af0a95411605480348fdf021c3f7503f8d1e1a345a8503d818202bc1795037857a09ea81ac39b083d2cce2fa8b32a05b016c8fa502b88d2118c62850298a62048c27c84b0a04f426c843842d1da940563018b22a02714f4607501199ae49fa804c6150c753fee29e84e109813f9e27e913c9fcb177c1bec78906f92cce2fd860316653f361cd84229f772e1c1b28c229f2f1a942bd867e9f1b44843554f65821606da66accd51dc93d0630285730b76164a795c4f9095520c6303883099ef17cc67b8ce29e5318042ef485b90b61f8a793c20d03a53c2e78586e08f171cbc3c54f238c361a443704d038766340a790c4590c99127e24f87e29e3b14f43704f158ace1a2c8914f0da59a195a68bc6851a2d3c2e305864c9e0b1a2c3564ef58c16194a777c04d0139265e1d089969dcf16ec2d9865118e64aba772c56f0c3617924d2c72f13492ca62ff860316513b7e88f82928def013404b449f8dee127a76ec5c30b6515f61d1857c9db711643294ecd8d4616ba4aec53d12b93b1e2b485f31d8b45142c14ebf8d3a16e275bc6a30b711dde3bb855c9207240c2af494f80d6253a48ac06b122925be29e896e9a831a346a04eb3805e00c414080c1269120ee05e80bf10753ab635184ca9d4f1bdc3f14e9d88b20b1441d4e8b87460e6c2c9483b850200cc9a447df8fbe20ea732c48d0069398e22c862e99ab1a2466a87f29ca316f42b98e5087a711b41e94e61900a18ea72cc6910c2a1b8272ac69f09e2132a728c69d0b5d38e66188615185538de82e8fcf0ab24182626c60f0c363132253c209094d38be27e8402986f13842758c36911f11dc44786891c5d38d6246867e9c63050426a4a2f937628bc42989e29a1f343c72147d18f861f42717d1650d593306660849e9c5b139c24f40f781ee05f2680c5f31a0117b62b7861b0bd938ae1b18bd09c4f0d8c5f14e239896314270fc4e509b2310a418c2e9106138762ef8d0a9c3308041e94e13866e0c92707c5f90c39381e4ca85829c0b1a246bb4e0389ca139c6294e0185b21fda4a1c06b1285337e3418cde9bc3137c62d4dbf858a193a6dac4e509ce13646234cdf8be615a466f4d51995617e46514d43858a18ba6a0c4e11721) (ReplayFast.packedGroup 6 0x73c7188d18894b140c0c99015094a02b486f44a58a06064c28743c9894a48bc05f845707913316211841f19ea4522485c08b23c5143e061820b8242082a1e4c8572326143a189c1211c1249ca164c8c109120f2418981931b420b24061464786ca0d8c55f450d838a2bf40bb8605073a242c00f86d90c9614343238ee68a1b1f3c68f8cc50bd2337400f8cff073a1ac43448817102a1f1488b850d006215d48c991e10a6a15442f291e6998b04840e8450d847a08dc89683c70c4e164c2a7850c8bd3029c05982ee8a1b08dc6988413047a44b42f4811b09fe07443a081811be6360c1b1850d23f9242e302890b198933fe05480b905dd33d608d819503a1331620f857511d5242e302864b24621b6232bc19523ad194e244890a873b030488d431399ea23120e2c531038a2bf488c41c5838a2bf471641c58daa18141ce8cff15fa1b542978531073a181418981c50cae163c6f991e70ca614d427f817102b237ac187439d86262bf4298852f0daa181416591631e1a16ec6f991e7198a0e72189cafd0a62446457e83131c5b14c42978f2299ff16ec32b43138c0a1b5467f86570b162bf43588815222e14c429786d102ee1a248e591c109821ac440b87c50f6a2454716810b0396021c0c0831305fe38c48094313a3ea0c4c4939098a3971b5477a51c19be647f288ccc3f23fe0d946f990449e4737cc7914e2d8a722efc84c8e2c9db724540358365116d33fe2978afd02ee347c67f927302420c0c8f24cff95fa347c297853102ee0c340e5919322ae3d046f982cb19fd347e05e91c099ff47b41ce8edb0a7244621ced1d91a3e0e74955824706d62e923e7ccff0f9d446e05782eea02b088c13f4afd841a456a329d11b0d62207437586530c16130434486810a72405457e8e1d06aa2d045eb8a6b17b215bc8c1515b8dce49a26c6c6810a7240548ad8afd06aa363257ecb0923962bf28f1c39b006943e627390f8a2b72f645d88bd708c6186c87b511ba23214e48f9836b23d544665ee836b170d0e36075813882ef05dc106823b009a1b9c04c80df07191fd622687f4a16b00cc01786c5232602fc823d355003d07de1d0934882ef02140fb8177179714c409684af096219f42418485090e0c3c8968bcb016e464a252c643094a48ca822c4eb094138c671885e49e4747647dd83650a7247aa718d24b22b537d6721905f04c6407a1bcc0ab208d05de1bc823b02ee013411b80850c4e411404c4b91897a221a0bbc04d06f208ec0fb8f41131a02143028423013202a405580af01ba037c67f854f0ca6007c32886d50b1644b408d911b039a03fc5c8817723b233542f284cd246e446429c8ba099ab135c2668c36972337cc76d91f68bd319b433c8e31172114361b286df1682143459e4379847607dc7a085751bea123c3628379186e30fc2f291ff19aa3c8a2f2c2ff12150de624783791be648548f3853523c21034903927f102e46bc2f48ad3174a2e9c2b785f70bc917a693f8817235e0dac85a8b590bd22b021bcc48f1be647dc1bc8cd58a6a4784206836506c642d45a38cd5168937d611d860503ee3d046fa511999ea479c1b58d1ea1bf030c1648df31b413b6e7918cc58dbe33126fac0210062026405580dd01be33fc8c986530daa04840e6417789fe05da68fc53916a53316344927f223247f25c8d1491bea00d2313c52f0c4d215e85386df2155189e24881950c4e1a1e869846e8c4f14bc8f08503083e06548a444a59db648ba250cb5f09ce2da21cec53914f907de027808503ee0a0c2509247009e0f1c68f84a103ee0a0c86f85bb0c0a013c4c68085004e00c41ce8ee71a5e189405580dd01be195c00f86d5094a30dc2a891e123261dec18686e92026429a252c6a309a2215c265830906160bfc40044a183ee0a0c86f85730b761814027808509ae189c29883bb094a128469780a9015602bc06f86510cae182c36690350ef6060490c8035247e065433f899b0d0e1a8c5c891e3183233146114b918d56205488b91fd240107de027808503ee08ec5c89247877634bc0548237023948ee896923f249d2e460fb823b21be16ec4c6874115ce2be45808b0515aa1a1427385f50d120d4c5c841f7a1be15cc2dd8605009e021426b86270a620eec25284a1047634bc05480ab015e037c32886570c161b3481a877b243200d491f81950cfe266c351923b03ee130290cc02f044a464c42b9219248d494e35292270cfd49468fb92148c4f437c2b985bb09fe1a8c928829f01be0bbc31382bf0b61494686f84ff0d4615cc2dd82371be6194431382590b69493e08d830ea49b0d8c59d503186d62e5a6c1d01317f2360c818520983b227922c2d21f0b09479e79192088627479c1895247890647828ffcc3f06c647fc60150f989d62eb2601cc0d06c62f225dfcbbf06c6300a86fc04f04760bdc9234daba1be36ac87c524b8d4e38d2923c58f047619440278cff0131491608d8034a483139c57c523f86020c0c01a523ba3ee2bda91bc379241148d63408d8ca44f0c1491352338c86007c36c522d960a1394589522b83ea05f2914c48923c148662a484832431489e1838034a43f0d941b58a62a43b01ac43c521b858e096a7e2d055069e3f1290cc5490a5e11bc0c9855108b6194290acbab06d62d72906c4630ac5482e29e8c7aa3db47b461f920923b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c6024d879d46361a5abcb5716aa0dac5d14b5786ca0d8c5a1470996ae0d9438452c78c8e2b041b58ad2a58b3d0c2aa8f46a3e34944962836306ca47c2962c4e723e94b0e0678202a57b076425c813aa57703ac862478d86b61e3270cc35b1c314ae64f28d99256f004c1ed5131a03a3f2c8108f4b203238a422391308a2f07cc28b91c2a56b153c48f80c2a49b0d9492652b38c060a4a958c35b06a627b25a2c36314c91c3e1ac835b138d1c261b18b44831703bc38687090e1e47bc052861f0a4e4b5c0c54e4f87da0f9472752ad809201e2951c51524c123961b188e4997302140438cb892a7139c2708952a54311a42b14f0988ea137424d4e9381160214044808701223af47498415030a241a233c4671e1122d61a09196915f22d4457529f8ce219ec2d7529d84de24427f2c2011fc949be3ce926ea233183c88c529b8c0e1ec294cc5f50bbd4a5e7c68ce2a52b0d742ef52918bf218f2946c5db0515450628f914091e317fc21f88f10b1132ce65991eca51707941c652898ace1dfa8c1c0d310551b7636e89708d331a648c1464f84be371c32752879d16107a1e7c335079d4a1607d8034851f0d54147404b80960272940c23b05e133c667880349db7116c76d527d94860b64588527b80b203441548978a4e312048c3c6a7230d1a5e3628696a4db14e44a64d838d1a14dc8b040438086360a69dc47d1a753a8e938926d1d45093e322824ea4f314c42574dd78902375a938c1af1d453e76040807f1f392d5e5d2836b16ad00562298014a4df076c06b871c9e230b141404e2b8d0a177a60bce2b182d3c2673e8f09034a3c42751cea303463a52936c1a91f1149ae19e817ca4cf03bc09c52658e460452930c4571985497e0ec91d8a4bb1aa42eb525b8b4a19fa92cc39508960f7292bc03900dd493e040807f1d25492e22484531dc508a611482c304b1491e129923d85fe0cc4028830ea4770b049a884d2a46f1154224855c8a83185c2a086e084bf0b1c12f51978d3e465a919d23f006a045c18746fb88ea137437d4cd985fe3362918c12909f212b290cc68b0c361b821d1c6790a0611bc1d190d2a42b1b1429787b09cc3183c7308d92a417185449787dd11f7201447d520788ca0ebc449c63b1126161a70ec2ff064d1f7e12083268bcf0cc48c5459d86ae177a1a3c68106ae3872124c60f0d121a042b7927f0fbe446440b881d03d246bc37586f90bce167402f8249068e3872122c2e90489480602a890a99b30ccc66c501189ba404435851ff8b32424a8fec1eb032d47de06c85e1056a110c03f92cf24420d3c13a4d1d88a234728f9c445097234728f6c44b072a0f6a616c03b185904f60f3813c90ff14b443f479f8f6a1e7a8f5c315203d47a68d98254924324f4086869f0a7a24828f3c363115511fe075847f0985251603589449c2701940318e129e5714c40918f2aa3cb159c18b51e389f234328ecc0cf040648f403751d787d242fa4b3c53d0a72259a8e5c06b238314f44a251bf877a34128dec53d117946162738902a2af0194031867b0cda0caa8a4c4b709724382898c4bd0e95446e30386e705d2193a808c8170f6a36ba6b3c6a51acd220e41c844d8fba341a124c6150d1617c4441856f0bce4024808844d0b3e085c124511985aa17f4808424981b20922876c4b30dba13644b044a78dca129a3d0c6910f411bb622286ec8feb14d43fa50df8be646f2671c5f319c520be064882e8caf14bc32b443b8a5a10ea862c05b23d10dd60ed83749b33016c6cc509983b20e32415c3f3007a01ba3a5c6ed07da45343a58013000620aa443c07f110d411602391849e531a0c79450138d06177a791c14b06060c3a76dc2c11a2938d627384eb187538b62fa85fb1955382605e80bf0c5d33c6913924a918b051c462867d19e1363633786710211360e06d809899eb15d41dd85928e77032c39d4cdd97f2186c5fd4cc58d4e134262fc67b0cda0ca261fc6a50b6926868228c5e81fb08ec07e47ef8bea3502321c1eb2325143e29c920a8a1b122c1d244e98d4e44c2252c53d06590f2611e923a8593163c1d241c5875a2fca08ec2ff134103f607e84d7038a0b240968cdb023a253c03584e112890f0e2738942859303f457e82c9187e37cc1b28c5e859303f457e8c3f06c643e2147c26f051d05de8df84dd09d22fca07ec0fd15fa0b2408ec1c5025a1fbc1e4831302ee074c1e18237247605c408e43c9862612bc243912c86270eec24284ae8593245403583651be622da0e7c6a31c6903f657e80fd1be6494207ec177038a14340e78237047a2bf407e83c906260c0c18587ef03a20b240e943138242073c0bb81c50626143411e823715fa03f41e487ef03a2074c16491571df643b421690c4859307ac16485350982182c32843c98c0a23ac2ba8cc4839f073c57e85bb038a05dc1e4830306160bfc3f781d103a6479c76d81eb0a6a0b221e4c12102ee07141898605039e163c57e85bb24661fbc0e881d303d637cc11b823d23ce14d476d82c90062189c6c642c9a32644b424791e0839f16ec28681c502ee181411e8237202a33140138031039e19dc18583090db207440e986430f7a07ac42b919309fe107410582c8839f05dc0e28afd047a08dc66283a10062009c2c5808b0b761434302831307921b1420e86d90c86129429a87bd23ce) (ReplayFast.packedGroup 6 0x399c25982611cda0c540c880ff1cce4b4c07490c5001a39fc0388e69004600a410380831cf2115c28f8379018506460068e7f00e239a410380c10322020c73c851f0aa5064607f81911ccd0986130800d1cfe0b0c73782c71d06020496982bf1ce24c6c07f8e6700b6079438e80f504ee030407482070fd2279213bc0711cd239dc280851f0ebe39e2130c0711cd2041c018801d004600a40178ce104b2096c92985a51d01097622d8d18849b115c8a0418188ae04f628f9348801b4cc473b80e901fe399c0c0813d23de003473681e7097a016c969923925fa39bc16181e283030034736831101fe399c0f3853500e239a4083802f04ba09646fb8636801b03fc73383151cee0604741859901fe399c0f384bd25a603a4998800d247106060c08e7101fe399c0f38e77097a4b4c07482c1266227940f1c02f01024cba0c0c0ff1cce079c73b84bd25a603a498d92e31d06279401780811e2239ba0abc451172101c60388e6d01fe399c0ef807f1cee4b4c07493311cf6111418a90c482134ccc73c4071805e01c4084931b0ede39c2084c18100e20424017815703c5042673b80ff004600a401782070882114c2288e831cfe0b1c13080c3060e0424248848d06f101c699885951d0216a40388e771d06114c0f1c0ff1cce01fc0ef819181d24b4c86240719cee3a0c22980ff1cce077c03f805b25a603a4018802f040e0c4413b8e712636096411492cf0e3a030473791cf0f3a0d3c0c88501269239e41ca81e307c21fa473f400580e200141264277857e00bc98541578622097207fce7705f2169c74182c11ce20b1c736922100ba03fc73482c51cde0d3c10b931b25aa01fc96980e91ce6056c6fd92cd02ae01cc73586fd0e0a0dec3ae80a50e4a1dc417182770322112c3e4522184c64c722d3d22105f2496c73882bf1cda017407f8e6925aa01fc9699315259e169c73992cb1bf5488607f8e6905f2496c73882bd1cde0d3c15f8e6d042e4b5406092d301d200c491091cf04ee06442f08501269239e292dd2e31cda00bc080810319c23a04739831d04ba16ac92d52e3a5c639da96ac0ff25a91ce622b8e7885f303fc73480e9005e4cb497c873905f2116c22c93351cfd0be699681030202338499b82f91d014cde319932ca66b39e40f1834f265d4be699880ff1cd2078497c8e6d00ba01fc96992f712f14cb69969331a62639ea997c2811cdd4cb674193151cee39cc97c8e6d0b32017407f8e6900fe4b4c0f092170e02483c0ad92cd25b237ea97cd2e7005e0962969d2d305763a0a977c3ed25de37ea969d311054e00bc97c400783ca016c9898007265a1bf4380879323ba04dc0098e77088a1d0c97e859525a54cb6989932b80de0fb473b400783ca001c00181370e6234c43ce85950e8639da994c4490576485a993c05d1cde020437e8725264739cc990c1e51cb6399a98fc4530b320f72909c0cf00dd087e0f48453056a0204909821f0b324c7a10fc081056a114c02f93130e3a1e7439286fd07da087a909c05f26261c743ce87250dfa0fb42ca821f843e1d0a47fc3e5242509d615f82f30506115c47f8e7926661e5491082971cde0ad42f080f306de09d247fc59511fe4c7e6988e6c91ff16542cc88ff1d0536666cc83daa63312e495c4207840e39da989c0d301ae4c62988c2b71cd94b66037800707b9325e1f287a4840f39ec1038e6703da39ac0fa85591cfd081e73d8445262239b40ea82071cd6035c96c84bd1cfe07cc7348c97056e0c5498952d99cf6081c735844501ae1d2c6fd931f25b1081e73d8445262239b497281eb03de37ec7348e7f01a612f4103531f9cf611149888e6d09724c7c73592e503d637ec73480d3040d4c7e2ad8e7aa63b169c6fd531b81aa034498cce6b25ca37ea98bc7310f3a0f7a97cd2f904b54c562298e76a62701fc8625311817a4c3e4808ddca61b0a5c179530b86220962983c4b9026e39f40ec81711cd54c1622b8e7ea607079497e478f872a0f7231bc5951cf60b0c7378081057e39c41638e8300b60a9c06080bd01b2112431c871d259e18dc8e786230bc21b7c73c8e7f0aa6140428f8e69192e0d3c0c8474583ca016c18a800d242e48e4921801104a90036005800d0f1d08761bd87250e8a49dc10e8311063a14a47338e69218a4b0c07492fea60312cc25e92eaa5f316a474046318b2a18c43228e80a5a339fc96884b525f239f297fc1a1032d4b4673f92d10f264bdc06283db001e001c739806f063a1c046908e6ca5fb02041599216a5f7055c73952f982be39ca97bce7b088a39da97ace73063a39b24efc39f13bd4bce0f286f48c5f116c31752f1815a02bc31852ef87d64b62976c1591cf94bae0a58e66a5d30dfc739480b87da0fac6fd816f1cf91fee9708e6d044203643fd920f0c42114c02f880b0b2a34d47378d2b03ca399c12e92e7863a39ca405c80b0e851d9e15a82730ece188a6b8c2bd1ae14b960b68e72a5c739ec970c0151bf64b7e739817302da39f496dc55b1cd54b6673e81731ce5005606c82b904c60fb400a52d78f7a4b560f08e6890170e5473c83931cea0e4474086df1cfe498428d880aa5a734d473752d19ce64b360ad815f1bf60fbc73e4e5b83b6396a965c0cf1cb7055c7354e4d8dbe39fa2d3c15b1ce50be62d382f89b97396c6e58e4c9cb70f941f48e5a9d47)) (q (ReplayFast.packedGroup 6 0x277a005c311000e399c0f28005018a03fc6fd80590b6e098c7408e711cf6000e0058725218a1bf4001932a8017001473d80071cce031407f8dfb0102002c73781371296453473a87031055001e0398147000e03cc73640079cee04243c98005000e03947358e7b00e612cc06280ff1bf600341f684451a4a47b41ef8e831cf21654740824f1cde0ac400081dd1cb609da084c073000a03fc6fd8007021239b413086a30dfa39ec06280a9014e0034670882b1cea4abc110832113bd042637e8005000e39ec03984b3018a03fc6fd8e811ce6057c73e83f7105639d44a58e6f056239dc22293210001001e07f8007000903ce039814701cf00140568ddc80e70034103814b25ea039c7388e77001a081c0a58005018a02bc07f8dfb04c639ec1f680730dfa154496840e7800a39dc006820702964bdc18880af015a039c73680f30b3218c474140f3800a031407f8dfb01ca39ac0ed8059105a39d4740894b04ea39ba073c00d040e4b9c0a5401589c2139c6004007a5f6039a002ce771cf604240038e6d055603fc6fd82632636081c00a800507da111474180f31cde022416280c300c6399c0f2884100b21cda079c0071cda020422280ff1bf60fb408482ab04c64c6c02c93230e6d001e084931b01fe37ec02c800d19c2019407980b3054e0b1c1618e831cde020473d84490c7239dc74082210ff6001c2ca85ab0c461b7c2f08e731cfe39e409a92d711fe39d2003c0ff1bf6042498d80f3054e0b1c74182c31cde39ec73b8449010236840038e6b1ce605c40f141358612277a079ce7b1d02042407f8dfb040e338473b8d270b2a16a42d585a51d060abc7398ddd063a0c6c73386df0cfe079473f80f31cf2115c28d919e821339c40848e7705c6081c73d81351cf2061c73780891bf2060c73680631cce03fc6fd81e5056e03ca0c3ce7705c603fc6fd8e7b026a39e40c3821f1cd9061e73b82e301fe37ec73d81351cf24ccc3ca8dc102123a04103819103063a0c04382b50bc21d7c73480f3030e241a10fc2b1264603ca09ace771cf6111407f8dfb07da4c4c08482e31d02016400682070116060c7368135043e0af473782f91ce63a0c99092fd241e490c1ef875509660c4418a92ea857b081c20b8df8843f0424103808b030639b473b82e3043e3a0c16080c300c6399c15e8d431cdd0af622280ff1bf64c4c02c8e7326420c5413ad2fd2486195210fc44501fe37ec1f6931305c6016415c8e7306fe39ac0ed821f1cde4c9c97e920f25b1087e15e930c826b0424103808b030639b473b82e31d021914739813505d20b9c012801900c608fc73383151dce0cc446341359d0219147418e7b0c92192c67086d901fe37ec6b88e6f043e39fc222931305c64a8c4168e74821339dc1718e8101fe37ec06083790a52042417c82f51d0639ec31a81351cda34c42e185bb04ea39e422b8e7f043e35c47374275840e109c73a83c5094614c473e821325b504d6141844101fe37ec14b8e6f043e085c1f041098a52110417180ff1bf609d473692e91cd6033c73d81351d06116c22c81091cfe39e490780831a4104d607f8dfb057239cc14b8e6f2642087c0798134821303fc6fd8459021239ea13ac52905d23a0469885a91d0609d473d45a78b1e0f1213ac0ff1bf609d473f821f1cde0974114452985c6030474087cb05e63a0c73d839d0a520e04736452981fe37ec15c8e7306fe39ac0ed80f31cf2115c72643819a624abc2dd924686f303047408ce107020bcc1ce864906f10e0615080c11d0233841c043e18ece39fc2f0873887031b6432582f506f30e0473942f98c8a4742171c2e31cda3a041bc864505f10de673b82e31cda16542cc86291d050be674185991ced0b8e2ca8d30843b0abc90b4135a60a39e2038c44503b20fac25c8071001e4ae2038c3eb00e103fe96f8e7a80e3076425c8d98806f11141f28780800b39dc73682ab00be4c4c22080af001a081c9708e8308b2116c73c8e7f01060e54977803724ee1c9490b91b30dfa483c74083db260212d41888e7d000a1fe46fd403783ba079c7358e6725ca03fc6fd813523d9001e73980371ce2001c73d4037856602040ed80cf0622019402c800d040e39cc10e822105c600dc03782f91cea0154038403780ca003401b803d1cea01c6485807085c70dec17142f987d239da171c00d040e1bf4381877d0c3e14a496192ff1cd109861308dc684ef200473f42619cf60976739800786220c740038e6683c739f41f78da1063a399c25c81e52571064616385a9131104f616385a91a4d03fe25a92ec80e339e42258e76801b00c473b80711cd200342208451089604f473f400d9cf6003407f8e6a801b078c9988e7725ca202c6fd800d026b1e743838072801b39dc40581911d06003473f813508b601c4734803123da04f609e8e7883c7064474182611cda003473f8023005203fc73592e51db637ec1318e7081ff09740f19331026a03fc73392d301d248220c8c13501fe399c1308e6d26624b4c0c88e7684bb04d41308e6d1cee03fc73392d3266209740c88e8284bb04d41308e6d01fe399c96980e9058a39bc0f28315119906462cc8744826b4cc473b80ff1cce12cc1308e6d001a39fc0388e6901d206440ec81351cd64b9412e8dfb049a3a0c73c8599072a39ec3a18799229a4c1c739419181fe) (q (ReplayFast.packedGroup 6 0x45643cf83f8972314e48944b1f8d0617e42ce4937926e205a58ec0e10435284e9068a12962f11b470c4b0f8be638124ecc6a713b108d611a9104961707dc2684b098b9e3f124ecc19109a12036406836313b12c1e583815102ce385a583cf0302b638324ecc36b13b1113e2279238926f1ed449b4afb89ce2e72183c67b060e441257ccb8b0be62e522d8cc270be630c2159c2b70566402a117c67b0ce219dc33e822f25823c442d84425884a11ba565c53d1a212b1e1b18bae824f04640938034938b17fc681456f8d2215ba4e1c6a3093101c606b807093131a4c78e428f8bee0a3a4afc08124f5189e01786268e77078439d478b89f21e2a3b3c6e50ecd15e6373857885870cec161494b888a325a13bc6a304ed241e14d918091ff031c92b48cf89de49c2466c4b51a3907ae2768ce8837706ec0f548c780fa493a462c1f123510d160868344914b1a2c8ea489380c24112442c6851149220e2ff89a49103180c6a7437581aa0dd2313c01d0c4d194e3628652908314f4620483981ba20ca1e8c0dd07a1078e28f81e29057077c933462d80b6079493b43f78cde18b21f8c6251dcd0f9e1f88dcb07de0fac1f38e4a87e337241fb83f507e2394a1fbd0b307ee3922405c5ff0bbd201e2d083508f1b08043c647ed8c0e1fb23fdc1f90fad1fa629a89028faf45746f2455d8d3a39446ad847f858e37721a6c4750d1a139c3559185102e205440f87b505da1c4c7848daf098611fc2ae804103b2043c06b872306991f4631c8fe28f93171438c479589063caa3c5c127077e12b23c0cdd30f164a92171c5fb05c51df64418e588ee71a1465d477199ae1ab23b3c69d22cd1d8630a85670d31188e1ad85968c431884311475f8b8a3f9a0c3c6e7030d1d762f891b68eab410c76c828720c91d2e3a58ca90c3632aa3a5c60f0c2a329a3a2c33324661d0e092918a8adf15bc442473986ba0a56048911f05290be616a82f88e6b1a0c3428c388ccb15ec14046478c064a520c1c6150305168604092488b3f18541714399808605d218cc2ff1c610b6e39c82db0732167c26c85a106322bec2e58b16863316848b5831919b219942e58365159516861a085a109ae34fc3728647063119961b28ac28c8f336432345a18bf2136457d85c516321854467431995ce171418c8af08b3f0e6439c84d715f2172c2e28b0b161a1a4430a88831e3a396458385350a721a7c584848909950e661cc84e70b3e2b141b58ad68b3f0e6466c91208a8304840bf43999626136458e8cd90a822b4216dc73905b6139c26c8399163a167c66c8ad08b3f0b6c39c839909ce15061b58ae48733135c1cc869d0b8a45a457382d914810e6626c84d707322bec58c85cb162e291416c8aeb06722b1c226c2470f410e668b58399221a2bc21ccc31905b229042e58a490bf218542268805107218ec2aa8e58863345ac26b8ae70b962bbc51f85f90ace0d0430a88831cb214d42aa88c50c762b0440387350d310b6e39c863515f2290c93e82db059e2ba418c85cb0b8a2c2c586916b160e220c62243198e721d0c5898b0d0d161ab440a8773222e2074375912109c2290c66c8ac5048e1d1430585a10b3e19941cc831903ca15046cc4745961a290c18882471b420cf444047438e722be458991210b7e2c2c2fc874304ea2b143478d81102e207440a87dd0df2445c3a28eb70aca160a3a2c60b0c76155437047438e722be42df8b0b0bf22c4c5859247158a1a3c8918569161d1ce627284eb07c648b426f8b0722d62ba41b18ad68e6f186c8d6470789c23792382c4450e950cb626f85370659097e2d4825e8d2f1a5c4e2835313851a5e1ac835513d5192e1ae835715c910960cb819d03e61092118c2310c960eb4545405380a61e5a325c3b3046118de06e809a81471e5437f83db014601ba318c49702290b3610b82cd0ec1042613781088b6f0bfc08e8f968af3181c34b419981f20662294cff3085a3aaa0f5c0f903d60662290c491091e44b2285d23f208e19fa24cc4f309a1105e2dc860b09810f868fd8b5086ff180c2ff8b1e86f3180c593432f8abe1f4428543219f1a162218fc4e71aa50c7630387d6863700bc00e823e85f317f430a895f1ba50b8e234863a858713f435086c0857b1ab4954826685570ecc2c342778af216ba13ac2ff065d0986820834f1f55097617f833107120e2c6998326849f0d6c1a989f2843f022c22b8d12843b1b4c1c442078d4a0ca20f1c1f322f10646337867d0651061e1748388830717e42b3889282bf120c3448d0d095e135c1d39296826b0d7430180911dbd04262f8907e81ff0ef425686791a0903ce2ff858881cf11d41d98498801b007408d877a8017035410e40078daa074a002c2bf255e179c177400380064c4400180ff1bf60ab47388e7b04ba4aba001d2f7000e399c00280c501fe37ec02c81e5001639c473d80e71cda0c540018e808017002c07f8dfb01e6098c00682211cd903ce00280c501fe37ec0038e6703ca039c2db8e6c81cf002c0734073815a0962006c005015a03fc6fd826304b239b2005c00b1cda003403f8e69010639e40408e6f000a02bc6708e811a6a39cc2d286a5063619fc29081f6801b001c73381e5000a031405680ff1bf6016490b920f1cf6003473a8d271cee165401b400d800a02a4053800d19c239cc18d831f0442) (ReplayFast.packedGroup 6 0x896871904b219e47dc7da4207840e41ba10bc14f061a3d82072c1d102c20ff4110824100ce018495782591b42053c88982a702ce0e1c3af89c301ca424c10381f1097242a2103d07500e241e20f8c37b14f6306481f82bc83a305840b38fe0832734c40a782068313444464684d918f1057629e8c80822b085c1588272821f07940f081db1e6904162e5919681cb3dfc2ad8f7880e701cc03c40d180c20114942406d80920f3202ed0b123fe408a021c0470ff901061ae8ad680033c7c0008041104a3e94031918b061e09b411283030086417494992bf255e3b4481d901d007e06a410b805d00da0e4401a805521060e4c84640cb817a02ac0f687e71a3d01b6076807f0ed9010e78f8001008220947d280ed00fe0ab40f0806d00863b4401f81a901961cec81d827904fa4074162805d214a043c38f872508a64232036c00100823c7c03688251f4a078416580ed01a239040aa8fdb070e068c06a837b13d646ec1a7803f20760a6c76840d181da00ec068875300de3f6c37f91b9021e06a40828ed08083000402080e5020b037437b40e59e3e3b4401f80411eb603ac00080e505060c3c18191fd1f4a06a4082905d01961daa082c04100020394187830323fa3e948c582831eb60a5c957903b059a4072072cf1f1da200fc0208f5b01d6000408a905d01ca001480e880f0e5246e4082810e822b3c7c768803f1eb6045413c827d203a02f418a815d1f4a06a407587850a4d0576000881b061d04567688f1f0082000481d8115020b06a47d291fd020a0c3a08ac28701963c7c01f8f5b01d61daa021c001009a0a2404a40419e3e3d6c7ed8001231601047688115213e06240ba4041807e06bc0ae40019e3e06848c580411fb6010c7ad80011da200fc0aec0c903a100060218001008206240bc40438082010c089c2a90395010e0208fdb03b60c3c000867d0ce2462c144898d02ba3cac84f81131f4a073436a838b0d7e010c14d829f207641741a7837b15f62eaa089c3e300c223140f8897b038212cc84684cb00be147c2a392b5212e0a9c04191ed0896483c0219217053e035482e4001861e0c0c11280411fb6462c0d08f1f1c8200ec06781db022607447ad862b04da231429781d3009a0a2491f80850382231440090a112f6423422884b31fb639040678193098e480420e908301860fa4153800083a3076c075810f23761c7c1bd91dd20ba203c957901c82273c7c720803b00c601ac0e840418082044a144cf1f1b6202b406f80dd01b641747ed8e4100760a240d0918b061e19f4338822b06964072144c0dd1fb63c7c06d8e410076037c82e80c5072e3d6c4128fa501da068c0eb8288872f03747ed8f1f01b6390401d80df20ba031405581d91e3e03ac187881b1f4a068c144c37b2375074672081a10226125c0678fda8313036c3fc90a2822b1f0426b8131072d010678f81a123160c3c0aa8f5b02de03ac84f80411da2045401f8283021e1c7c39191dd0e1a024c050838d09724232020c16f213e05547ad80eb00b6038410d83e30606089402381a100c202140de80351f4a0e44021829b207601048419201212e423425c91ed229e20aa020c07f008234e438f80a50a56062410b901c822739040898f1f00760c3c181822523160684031862b12f606f40ac84b31da2427c4cc88ff0dfa1bfc3c991b90c62420c90081d1212d044e78f8e410076462c0d08f5b01d6044c0878fa50e3e47740528189051240720c4c2290f5a40ea089cf1f00760684075810f03121c0c391870d0e3e0164187918b037a3b4403e80c711fe024c14181130b42417484192bf255e0ea481d8d5d203918ae8c5826d00c63c7c7d280ed00fe00ec02c830f060608940d0810f0e3e18ac06280c701a23b4482e804d053e001495f8035203a40ec1c88d5c8c573c7c01d81a11f4a03b408781890e060c3c037806d130616861128055047e163c85144979c823c7c7ad80eb0e4107468f6908c822b0c3c181811503a2125c78f8ed1007e089433d81a101d616847ed81d301920764297811323762f0482e83771a3d1686043804700c2068411f83c1041a341408982f120b9074608a8ed1061e089478f81cb03a2055436b86d51eb6011c0d0823f041a044c82e916305e2172478641159da2068478f85a1022a072c0aa8f5a8b433b4478f81a1022a125e7ad8155055334f4462411588264174089c0eb019600fc087871f0e4647743868093050e40ec13c880f203901b68c5830f06060f8c119823900d2125411d8f1f022639040ae909f092e01b2089c30f0472462c18183e3046601a424a823b211a0fa4036c3c5210501a678f828307c60aa4720803b00d2045408981a101d603b47ad88251f4901a614183e30552390401d872303121c34381806d1fb601a476880c7012606840d491fd1f4901a614183e30552390414d829f20764174034862a80db062438187230e1a0a0c1f182a91c8200ec067882f00da3b4414d829f207601a482e42a9931a2c747688fdb105e06bc01f92650e1901a6035806904c6428c80e825f214a42341f783e908a6427c841890b212e178415481e103d207947d290a11eb613244bd42a981a20164154895f0b420624008811290c3020403e8eba893f0ecc24f82aa8a2f1474430851709551e7e0f98457232a00c49aa44db8bfe180c59643f989b6)))) (q (q (ReplayFast.packedGroup 6 0x452406c81d103e23fc20e8c071088a221c7c8409381263f5a0e3c1890c72085c25c84b720d9062e0c584b9096e43520c5c18b0e5246e40e380eb1a72419c0f88fe8838f3c640f88f0e83174a2c4158f0682b70aa48c940058b5216ac03b8809044209640608061008e040409880b3072e0c242d283a90aa605b415380ad255e089411485c30b8a10042ca8241000a056c8018fc720f6437487f80d502af01fc0ab415b880204c41f1922f031618e48359077097a085a03bc04702b616fc187867d0442094c2d481010262039412080770ebe1fe43a68179120208a49578259017a030415389c32462074415281c7041a154440d80010406215c0c486390dbe41820e3c13102f219dc0e387c08407425483290ab1f5a111406c84b9110d074609885ef043a0a8c0e88b570002085c101863924a21a24891856918622fac1af8b948407080c82f4217982e0f8431c92512556487a0e8c001211610cc76c415b84421072080c221008e01840e88217029e056c1a5830f02020bfc12c826d246602f416382770295085e0e88221042e0a6c3b78da11a6a096c90d80bd088605840b38df305ca3d8c1c38f4d1e7a0dec1a78ba50c2a2ea2221c29b07d324046d0437b9e920dec7aa429b83a20fa4221816d02c20a6a221c22101ca074414b92af04b20a9c11483e90b2a0f8c7a481db1eaa3e1406a8f671eda3d341c980810843017c229921087d30b1c2d6830d1bb9085e0e88221042e05a40b983e9083b0c3c48087b9253d0fa6110876f2436194214bc6a50619085e0e880e50805074603b82210ff207446d0825b017a03041f4841d0ce21a9c2a88217052e3d1c7bb855b1ef910761f481d1061a36821f4c1d106973684166c14f12010a5e29a82970aae4b1214bc34b1ee9074614b82cd066616ac0e8430d8666074214bc2cd008e08842d485a50b8a01dc3a685ab0ff2039403092af04b202cc05e80c1072e0f7c1868161061608941f4829707531b141d443e987d247c41a5c5591e890c3603080470442039412c80b307be0b341cb82a7018202f42d48229255e16942e280770b5616543fc8067069610742218217061e0c3440691f11a5a2c1c7a2867f03460b5c2108f3a861b01dc3fc83e3008e0184186922f091e3d0c2ab8f74891f47c47c08f510c72062a221c0770ff20c248f88f5c883b14d41108259018202f405992af067a089418792330432083433e881b074a140c91743e98dbe3dea1a5c061008e0884072825901660f7c1668397018202f495785a90b8a01dc3a687f906960cf4112830f043208342a8867d1036140c14b43dfa21e48c21a5c061008e0884166825901660e5c06080bd255e16a42d285c500ee1d342d587f9052e1b141a5821302f20c241d4c67f05af124416b43979386122c73242978a963df47bb8f53052e3e0a1a5c22104b202cc02392af059a16a42d285c500ee1d342d587f900c20c340b682170cfa270c7ad8f4f1ec60a5c7ae430d8a5e1b140bc81cd0612065433f82d7891e00d2166c221008e16942e280770b561fe4072806102aa053c0ad8901061e4abc12c826d0cfa040491f8225017a0304918814b0a1a132c16687c1245e145428f81cc84cf099c16b855b0fa23f3a16bd0ab0c72417a133ca0b24a21a0416b8817103a177c3ad85b104ce1ba4170c4e715350b5e35886ad09ce1a3c5b842cd817a044c40d880d23e2119a08ec3a102390af636792c105490aa601881070a1503961ff80e4800b3fdc0028f2c85131cc43ce83dd1abe156c6e842798a4e04ec6a484b71a99089619e8386842f05b48e94203a0b612e47a7418f888a112422190d08317062c8018ff51faa3fb47a2844901061e3c06c805f25e5062e0c58449031e3dc47b580830f1e017c937418f8892035c02d81d9031e41ac86590491a561784310418f80b6063c13c904c831f076402d80d725fa1564907878f0aa243aa0c5c0d71f02415c86e90ef03b6016c04084450dea1e3a049c07120e100160fc810f1eea3ef407581a3000a3bc410b907306f6035410187490e8e47bc8e7818f0f5a0c441149050800b068c064803f0326062c049837b050600148394207957a294416b8a8481cb081c0728f7902b6428a10bc29f0009064e0d180ed019200fc8dd40e581ca0894072890103260f8c0728207042e3684144829ba53e0c3a14bc63903110a266d0859504420964153844500be05b40ad8f491ee609e6041926f0f1d064e110839b03260964060841e844b0b1c98742179eda056c849420781ca0ff41f18221040e064c11492af04b2368416382171fde05b484942178b2a016c13c8445044a0a2425c83df241e4a2c78b82171e350a26800816d21510896222873123de1e7411284b907bd09e679790f521fa12e49458453262d089602d907920aa085e06c9302840f0ff410b819301ae076402d822104524abc12c80ad054e0b1c103855b21b64154880844501020dec31c82e105060a1c6978efa842f076407283fd04423cbc87a90d701d612e40c98229255e09648299075054e0b1c04080d513ca114c87e41939202039608b80e50326059c10b813103a30bfc194419381ca011c161816700c2088490081d1042e076402d831107fa19c435281931a6a096c90d80b3017a0a9c32883c104a60a0c09087c105ca428c4638207044a11140388b0906e9) (q (ReplayFast.packedGroup 6 0x1f742c4859d145d099e09485311e4d074619e916f0cfa19c40d9806909f2069c094823b040609dc88d918b04b236841818101047213bc26b801b044a07e41068b1d240608640b683a724021094650854903a21d2c133427782520cf48c5916f0ce206cc03484f90476080c13b41d183a22a2c5528a9f08c6360a0e8c589228e07443f183571b561c4c5098537136d09de12c81870c51099e55e8ab715662a442fd8567240d096633d86710cee19f42da9165253d080e0c385d6834f01a427c916f0ce206cc33d86770cfa04a419e918b01660a2c11587db0476176c0cec5d70b6901a68b7867b0ce219dc33e8129067a462c8b884ad09561b5c36a810f00d20224059826d0516069c11587db02f620442da410f80c2382a034c12922de19f4256805509560cf48b883031a1a067400d8671036604040878035077601a4101421d80aa1ff2101c6d50bae0e2495f826083a316248a386cb06ae20746c089da834f0e3c41c82a480d301540c3823e803745bc33e812900d212bc29684ad09de135c93c9231067a462c00d867103660c0c33b8101034e08f411d809d03a2080c10e89f315b60d74114c60324690876340821d167e27c456c86af0c8e205a10ec68d0d56205c3e2867b0cfa442c20683a484072eec4fe8bd317ba2b9432584630122180c67d832c83cf0ebc19041a7867a45bc33e812900d249e418184af0a5a067425684ef09ae48c433881b32316079c1018b3b176627b45d78bb10d1e17fc29b8a551aa6069c3eb42038252059a0f3cbe3177627f423183af11e23ebc0d48f2482e714ec7278e5680d30cf4094918b003645bc33881b3060619dc33e810100aa07441db80691776059e231800080d30cf40948101231645bc33e86770ce20c0c00d805502ce07441db823b074e01a459d8bb30d1e33dc5db4069867a04a4080918b22de0c0c02a8167092a118c03441678252015419e918b003645bc33883030cee19f4080817302ce074601a806b03a1059e02a83a722de19c40d983b70776059c56e8bb317c6118c4fa86811191074601a889300c6238427c817a82e7040402a934682cf04a419e918b0a6245cc3bd820d03a625ec1cc413b957e0d744eb410f8f1648cc1db83de82030c048b740ff8b960ef427b86bb0da61b5439e40e58c22117c31d40d18a6212c2064c66d0cde13dc665409f89f203fa03ccce3132a437a022c04500f101ce0d2873a80e330dc85440678e2e0a3a002c221008e00140398079015a349c14b8047000a08841668072800b00141538d2702e63772005cee3219210b48594005842e00140b08071020204c40b381d10482019c005875f0b7e170c2d4812902420a5c9579205070e099a005c10100e2079c002816703a2058407283e304421dbc6d0825b24360c4405e821d0016111c04f84bd001e04ec06c80d70e623f541018fd0813f027c06c8276813f111c0f381390ab23e2a005d0a520ba423422a81e7097a003c09d809f01aa1cc48f78ff70f3a002a038c00502ce07440b0810107c6088403880c90ede368412d80d1021e417406a8fda843b0484172410f83ca423484f84530972003e95c800f1b3103460f2816702c2034406c80d71f9d03460b381610262276406080bd02421124188813905ca15447c7855b1f85032610b8005008e088403085ab0b4a045c090830b045201c4305804707c60394080800502c2074410b85950b561694110812106161f0406484490262043c0ec80d101ae059c030821d0622096405980bd01820e5c1d48553204d087602d813903ee1c74862879d00260f747d8842b1d2d07de03e80831d3104e603f902c81a300141108047042e16fc09087c10616094c2d285ab03a2058408083e300c2022c0688763075237fc15e9361245e09e4957410f80c2043c414808b072e03441d485491ad10346045867f07420342087c42b084e3a92064c0c91aca3fa47fc867f012614a2064c1d901923b8c9258ef31de233f425c81390cfe03bc4118e9a8193076403e80c9021e42f485984532631043e03e842d00ee43546e790c90cfe024e28d845703ed01c610b81d1000a058408080e507c6024c2d585a50b52048418587c100e237bc87d90f721b23ff48608ef70cfe12e40ec8393019210b46cc90e90882146c0fb4071821e087403890c708663bf210ed0b908663ba2087cfeb08663aba049c00502ce07440b081010262039402382210ede368469a825b243602cc05e80c1032227648528093215603641888167043a043c07c91930a3e401403890e0821f0364098810f05120a6c22290948537016c862921701de47bc7db92bd1f210a26040807f1f3d08760b3813118be0c4403083a5031e00d407480f9021e43142a8821c8127024c83d427987220c442ca845d023a0a2413c4199810e44741d4819884ef035c7e94229810e0ea40ce4139a62e04e210ec08100fe3e6a005c05b08a612e43d2800b1fd1085e07281d10805080e3ce88cc83e33f7c76a81a51f5107460b48005800a0fa20e3c2d305b22cda0c5c6830d0a31b20b9c10102620a5a0b6d10f095d01de1c98420800b0394002807702e6100a002c9010009056e2748cf0800b01dc1108047061216a42d285c30b8a16ac0b6810102620394120806700c24abc12c8809044a02cc06082a7072e0f7c1d4855302b600140c581c70126) (ReplayFast.packedGroup 6 0x222a011d1570749006e90e80198032253c00d8019034e018c0308023096643b427f87071286205c23a87b50936042c19e817a804700644a2801b0032069c03580230786069c19e86af103a1bac40b87b50d1e250c035884700c6015c054849b08e6198c23d847900ca14d48b091850982112406b837106e64ca44f2920f07b63d62032c06b00ca018c26a86a31292091c34c86df204102a64a1810b1c4a07e48c2853508020c3a012c4ef03a1006e00c81a700d6006c011ce13116d006e0d3836b003500660d38e130742006427984d7034e0cf4151802311ce22ac47686af102e1ed4479810b0a7a02a2011c0b70046069c19e8289032e006427980bb0aa202e429e802481730dac45e4025803202a40b280250daa069c19e838f003213cc26b82a305120f8c0308e45252607c413c40a980320e8426b81a7067a018c03087fb02e900660d3833d054602e421682a90742069c19e82a3017210b415480631baa009427381a7067a0a2442c80bb016e02a403280191b2e153c35185151b4a025c758901b012210bc13040b9834e384c0d3833d021e042c030806302fa07e415180b912c205c44b888f30f6a1f4c16392a1135505c60d3833d054602e44b088d5021e042c030806302fa07e46ea85350abe1f4c3da849b08e6270c4cf824707d102e60d3833d021e042c030806302fa07e415180b91baa14d42af87d510321abc65888b88173064c0fc806500c6423c80f8f5d12060c5425e88bc804b0e5c1518024804f1b9c2ec402587be0eec05b839903f210b40d380bb00ca018c03080230032009401386e7070a0e0c2a88325240602e411f85bf0b1e10140b2830f032e19f428189670abe1f5440c86b10e960d1205cc06100ca069c1dd802707060e149018063064a0f7c1cc86e70da610b411d85cf016e02ec2a880a903f202e403280230032025c15291c502ca0c3c0cb86650cfa19c42dc85030c16259c20e8344804f069c19e83df07760e640b8842d0822019403080270046006401286d90bde110c901858d047e1e1c6ed889b079a47140b2830f0cfa109405b80bb0a96008c0cb80650002409c14d81ad1d86098c75841ad835a48d423489aa888702e4054844d0542059416382f2883b064c48143bb834e0cf41dd4279834e0ddc432885910ba1a34358847504f2205c40a87b505da23cc261803b24bd0eee0b883df073202dc05d8551083a098c71b80b701761544032806325260c941dd84431e7e15647ad43bb816e008c0cb81f10775110e0318065064a0c548de441d80ca3f2c067806300c244c20b8c17107be069c05d80b700c2154419e8e211c8a156420e417187be110c1cc80bb016e0184011816502e20c3c0cb867d0aa2140c4b38e44889b069c20880b9015200643f5838505420bcc2ec87fc88870f7c2168061034e0cf4721442da1da1b7220ec1f9034e018c030841d067a05d220ec1f9083a05ac6c5441d834e018c030926a87bf018c1ef8dd48803018c6f542a9834e0194031833707ee0aa21f4c065203d0f7e05d80b70a9e12241cc8023113610921d0c3a111a90eee425836b109d0e960d3841100ca018c19883f70bc90e861b5890c8733069c19e8288872f0cf40d34289834e018c030820d05110dee8768dae869f0b64948434b8a5a334a197c44507b50a6e42e853710bd069e14d8333034d0cb627087d686431a3c6bb43138bfe1c42163c061081617248e242bd8bfe4a22154c06309e63312151c4f90252043a14dcd7d034f069c1b291e6851f018c03084f302f90a26090817484f3064c8c24277a3d63d72130c959113a3c5411d8956840721f4784887a83671a7435f41a7922a069c4968277127a1a2c10182610b9e24e443a80b901520bd40d980650476225c2fe82d520b6403c2cc877084ef09841018875034e24b449c8dad0b9622c4226892884c3080c0d980b901520194030887505ea480a0d3c1b31ace069a101c87504c224b403289150b8624cc1018689036601849018cff0476102c49484d71ac1098648a82610b9224a410182678d164792130c1b304c2019402e42618406018c0d98065064a22c4305868b122a09842e488751252091c78285672175098603181b300ca0c94458885310e9080e48a893d0dc606cc2e689210d7907562f991a283a304a442141b38666069e458836b11b5064e346868f117905b61aa835713a904060b681a722de0c0c33e810102520cf40c984af00aa00d418987fc8327064c0b6806909de135c094916f003619c40d9867b067a462c36b85310a5a128c2c98549165246d40e88d530a1e42b20e8c35506ae0dac4e0417382e6397c8eb90d6832701a427784d7025245bc33e801b0ce206cc181833d231604040c9840d240212bc36a852d071607e48da836b03a214e4197890308fa2df20e8d1b5170e2dd429e890283270404094833d231645bc33e8671036601a427c81930a46069c181867b03a2175c2e986450b7107462c783a52259064e10c8389095e1b9c2c785d682db45bc181833d047601a427c801b0ce206cc10181d1257e0a7c133816d23fa09820b6c12903a20a7c133823b067a45bc33881b300d213e40d3820304ee446c181810104723284209918b04b2368427784d700360ddc0ba814b104a0e2c0ea86d502da0e9c13c874b1e663bfc7e48193200d09e634086b1102e))) (q (ReplayFast.packedGroup 6 0x14c4091920d224e07e40e9808d087e0e9c37a41dd9226245c5fe912725420b8c6ef864103ba48dc39ec61323911cee3478d608e73158c8b081dd238d1cc62df82370b6d1c8e53c8a3f14c60d5418f47179816146c38b456f848e15ba390c5c901f91c5e57a85f7063d04265748c0b180e04245ce47118c5242aa23ec47d1aed1c3e1ad835913911c361ad835313ad1c1e2fb92948e0b180c570470389ce02ea1c0c2e907011bde0678704849317c412446f59b0a2f2a374c5bf1d99161e2df85868193172c06446278062189a0fbc07f03ed062e340818a8abb16f42ae46dd8bf2398235dc6bb24591b3e57c85f90be22e2235dc4eb24811abe27384e114350106357835700811abe4f78355139119be337835d06aa27e234cc357138119be570835713a1114e6a584530cdd1a5e34b8ae906aa2e7234bc35906a62b5a337cd4b173d19b63368af306aa2e9a336c35906a62b82330cae906ba280231cc365167911e6351867b0b711096212841f017e0b9423c46319aa60c84883462b8c1e23ea27bc4f713620d7451e46218c4227d41ae8adc8c430d541ab89cc8bb7176c4fa835b174518466088f09180918262f289fb06aa274a2f2c35706ba2b8a2edc35306ae281a2d9d22f042e11642d945ab8a6216aa17bc29f05ed16de2b990b70b0d16d62768ce489d3139c2708c5a88f711ec1ac835315bd11f6274847c8b63139c62b43018cf60c0418185ad83e234122d5c12d1d8d16a62d489cf06ae2b7a2d4c35d06aa27da2d0c4e716d90986172830e828b05144e1401b8036098418745938b260d641a98abe8b272ce41aa8ac08b1b04a48f145878d46356a2bbc25902820b9a2a9c2012549152e5b285f7158514ee30185f5165d14ae018829a854b0374152452996060d7450b4523884a3432290c6030bea2c02021c6a9008502a60548aff0bee312228dc51b06a60d64571451b95ea0d545d44515959e0d545a4450f937a0d74527450d8a1a31442fb8b028a1b17c42fe8b008a170cf414d44f786ae0d544d744e986a60d6456e41a78dce0e241c58209034d05ae0b2816b0715131e026805103a512a609584a88983180c57a44b780620dea258c237047a04ac91842358c1208d2226c4e7089912be3018ae8895b3be47e181a51ffd128e1de9028866f0cdc0a18324894313845de449f89ce426a24bc6f70549124e08084fe891f064c2ba8278890b08dc1bd41278aee049a23ecaef06aa2e8a23dcaf106aa2e92217c697085e0d5c1ae8ad2806700cc010823e88f321fc22b842488e70e2c923845f829a0c9222ec2ff0662491c1934425890614b421280f908dd1156055915e88a70d6c4f84217842e101a226c4e11525110e8cc830e885f0d6c34b442d8d1214e48b0442186c629ca20ec53d0699104630187388803042c48043e9872a108212bc257187d0f7e16b82c6879b0d6c71543c989160b9a1e0c60f05c50eee23488c880c30eec021c3a90202010c1b580611759010e0218b630782039e2ff8e0480870ea408080e707520f2426b820d02420cf41eb804302fd0f261e4836b176602ec5d643c98752039c5b18b3b09421ac440b83c91586083412243c986aa3ca21e1c5391081039e073810107510f0659d835713b5039e07383bb96d20dac5dd40e7a4fe205c1dd80e713420dac87c40e781ce0dac4e28bac87772ecc1b58b6281cf2d7c0738b66875349345a6924d06d62e6a1d2c6830efd0e8619983998252462a1cbc4af090e121411c8385846600d2086d2b1021a2e6a184c0ad226d087610e842b084e3b2a10ed08108663b3a02bc05717360d6456a41998612087206fc6790b71026e06f809a803300640cc438380320ea216bc01905ad056e00c815a8203006408041278032049a11ac01904690c1e00c830686f700643a243458032148210fc019043d0c6600c883685cf00648d342c7803216da154c01913bd0a8e00c8cac85370064919428f8032242a144c019079109e600c831884c3006491f42038032489a0f8c0190781074600c8d14835b006441a41a780320b9a0c9c019225905c600c912e818700640614035803200d2095c019221d043e38789ff06ba2b9a086c35306ae27fa073c3b3016e197c330885b1af102ee1d983130cbe198442d8586816f271465b40a98c0217cc580406780ce364a03cd18922ee44aa035c68f063d019e03387e480d3105403c4063805e124a030cbb317762cec347831280af0d541a98ae6804b0aac75380e6804703d420d401b803204ac9224019834e006419f8019003613f40d3916b0032472c086401b803204340d3916b227e008c29e801a8047006408680610b96163c1f391c08037069c00c876722d625ac0348951021e042c00d89690ace127a00dc1a700321b9426b8339021a14d467583970d7e44fc34e80690a7a25444b58da90b9a172c6cf896f0f4225a200cc0570036006443e84e10d1a1aac40b87b50046042c09482028047015c00d801910fa138405b81a7067a018c030817b00d613e443c401b834e0cf4012801910f6015c00c806309ce008c00d828f1baa07e43f44023804602a205cc4750ee502de0d3833d05121a0400c806300c221ec43e88490d1a1aac40b881f0f6a1c4c479837b021605d40fc88710ac610c42ce40a98d1e21b2011c1a70662008a032d08f203e166485540578032) (q (ReplayFast.packedGroup 6 0x163c16480011b860c0e6db83e51c750b265b3836b1771074e372833d094e05ac32e8551061e02d406086710d7a174419e816504220c3c10f867d0cf60c0c1648192821b04340e9839706e60d0c1d7439782020dcc1a18c7709b2322a1a1c10122d60d0c64484d918e90d0e1a185cb22d604041da85f9072d0ed619e84d7020245a41a185cb22d61b941cb868307120b2c17d84690fed0e5e63484d918fd0dce1cb8373075f33641d6439786e6322c080837318ee1a1451c8cab072e08ec55d82df16690e5e1b9833d1aa20ebc1cb8a38875f042c8c583ada0622fb21cbc10118ee11d45f683570ee50dce19e834309fa1d7c2e5833d0dca46246d0901f067a1b9435f8671061e36cc8c4916b071607e40a68f5d062a0bec5bc86cf12b9074e086810103a60dc47018c7686e304048b5835f86be310c26c8c3a86bf387c6f0432d88da427a0e9c1d3065a28e463b868518a632ac2368e2d15762fb411d83571b6a2cd2196c1d318a631dc65183b1067a175c1e2908883a71b9419e81d3227e06ac190c67102d60c3a0e9c6e5067a074c3b391690c5219c4855830f0ba2163c18f8d0f1c450c7e0b08d6e85bf0b54208426182d6179a0e9c33d03a640ac00041d38dca05aa0e2c6850b361b2c1d885810cc6345a086cc33186204340e283410ebe30ac3148e3903a6305426c853d181242bc2c6854883a70414612877d0aaa42920e2c10d18622fec1a0846d09ca30240948000821b04341a084fd0ebe38e4388410d97f630c4236810d0682000484f90a3025213d42de8c09182a30ac1d683d507f104365fd846d184a0ebc1a08001210604a41e240f389ce13ac61e40b789061a1c1cd846e80af03cc02b80b7021903ce02b80b717122d6407989e706b6039a079c057016e03cc8b98b6f0e062e24086c23b021a2b343018e0481e702dc02b8b7901e62d9434684e10d56074c40f40f38d1a015c05b84e10d56205c3ee81c516de128c8148b89074e03ca0e2c057016e1c0c5c4823b021a22143018acc816f048c05b8057021b08ec2c940b78bea381405b8057021a07141ad89e30e0627720e2cb550e062d3a086c0b700ae04a408684ef19ca1c341d38b550d1233da086c0570e1a40fc0e2810c816f02dc091c5f51c0902de02b859300ae02dc1a98123167a1c0c5a14123824236142988397074e45cc02b86890d5a048c67b881f220e2ddc5b181d38e262b2a05bcb550e062d3c8b98b51207e13840e99297075e2d3202bc0b700ae19b4130832106be1c12130c0b700ae19b43478af3045b180c6bb41d5811202146bd40b786ca08ec05b8057184a17fc504868f0d02075435641dd8fba1ed42c086630939075640b859d174d02de1b2868f00ae07548b98c0909ce02dc11d8c2483ab015c60a8057126a24c40d0868f09c21aac40f8713102a445c29e89891a46157c1b98371246e11ac8e3415f90360982072c5bf0b6d015e072805702be075421781dd093e0c820eec4eb02520c8459481eb0a4107560af805701ca45cc0ea84e70d2d057e0ea815f00ae039434781dd09ce227a0eec4d7025233941d3823b19ee176a0afc36500ae03948b9823b02be3a8a0eac5f50641015e1b2868f03ba17d402b842f1aa5015e2fa868f1aa61a3c0ee80e522e617d40ea87230d56207437586a9045a146c8c7847b0e62015a116c0fd09e61cc42e4847b048e368481941dd847607563478d6116ad03961b280e4824736148148f2b074e0edc02a848719ee00d4119812283632eb42718bbc82472ca423e40e58246039434781b10bea18c411d842e83631a3c09180e5021b06c48848bf3182217cc086897c836344240d885f50c6106c6355881f0e2604345658bf6821b1aac40b87dd0fe20432091c12301ca1a3c11d85f5085e35da091c0e50d1e1a04356881725321a3c0e280150d5a205c091868f038a075435688170f6a057c30881b10a7a0cb20eac6ad102e075450341c58d5a205c3e287dd0b1a364c37a415f8d1e3402091c15f1821039609181c5076a1a3c18f40578d921aac40f8713103a1be40d0871700ae0394236863b0c821c8c2b1861301aa0b5444a88990e7107163478123002a1aac40e86f9103e1c4c39d82df045a1b2440b87b50e5a071408581dd17e6118c9068437075a07e4607843f0a5e46aa0eec6ab103e1c4c40e86f9102e1ed40d086a901fa43340ee41c591e60714660422d8d9206843548c01123a246c5f880fd045a302a16fc68f02460b7c18f83b58fde300216fc73b0d1e048c00a81210e8a08ec39e823b0d921c8c35588170f6a06846d7834d074e0ed429a853f0a6e189c65c82de8c4f2e841aa8aec85bf08f4355881f0e26205c39681a10c4e0d1415191e11a0a103438b92a1195e220416f474584761a5a39ecb9f06aa2baa18fc5f5063d1cee091801503421cec602841d1821057e4e28c0082471a3c091910902be21ba091c1230d1e17d46a9468789061a1c43f41d3996e057e81483a70f2a1f743e28ce30e79048e34786ab102e1f1409181d31a1a03441d3929702be1cf625186f59822218c60d41d389f2057e354815f01fa074a0afc68f0d56207c38988170f8a14c4091815f0e762b2c608415f97e62fdc29e815f1a762fd20e9c68f0d56207c389881d0df2205c39686c90342074c0ee422d81ca11b4116863b0c82158c29f873c83a7) (ReplayFast.packedGroup 6 0x84440d817f09ae0b2410480011b0e0cb44e38881142d018603580cb007201842b98051061608dc11d8d59039d018608080cb0bae01841e2832a80d70404065833d02e201ac2ea8da1240605cc11d8167150e2a44273837081e717540e9406b867a05c41878101019600e40ce823b047a3bbc12c80a900d6097c1c381f9072e14d40be82c905e603cc16d868f062903ce07986ba82fb05f41b98a5682fb13dc59983e709ae48d40be406b80720cf40b8830f0cf6032c080867d0ce2067411e823b04b202a423c860b00d60b2411884d7070e0e5c29a8001082e0cb2118c4cb02fe37d429a81f90d76268434a86e1107e1c4c2b0832d01e703cc88c8e3480d713dc1648a8f14ae2a1c54885fb00d506762eb83c5056505c6065810102e20cf42ea8da12406074c5478a8715222a342fd84e708d233320b9c3c500c208c423190be82e3032c19e8039022e049418581710112029c145849704761b4c2eb8061071e05943a041718d460c6417381cf02e208840ce40cb807245ac373803901961a9c12e40cb8702032c373833d0716040401c83970a8e05ca1cbc397061e19f433888ca872f05340b284cc87130c642dc438181960cf4174828b034d05ce29985d9196a01841e2864902e50dce1b58a6486e32a445468a8f09ee22920e7c1cf079200d21a1c5d302e6010c1a18b69065a40bc627434380862a4201cc33d068600e42098345841a0e1a1a1c039117e124c01c833d041a1502196c46918a90c8610692688073040401c43158d56205488b836b129a2edc3078bb885e72a446298b051432315416a80910c1e3b2216dca5716d22d9c561911916c9008e011871c843b087471442b7856e42c215fcd3107110ade6268e2285670b6c03041b38dca06ca0b5c54902d509de6f48d0e84c3427c84783e52109087680c83ed203908264d98a8714820796342841082d70f0c85340f782e60182033c33f1b1244fa01cc0f700ce0cf4373803880cf03dc033816b067a1b9c18786710f7607920b5c33d00ce05ac10881650412204c0384067867a03dc373803901ee019c065c33d11b1019e033833d01ee1b9c06581e5a3160e2c27f82090689032e07b833d0dce4a0c07b82e901960e04033833d02d6059461b832504ee2da456189db16c2152c1ae8d4082d7456c07b410da5060c92065c0f705d20144054833d059102a62c7832c80cf03dc19e88d900ce0dc407b85c7067a0ba4065917b0cde066432e81f90592310c39a80a912b9032e07b82e900ce171c19e86e70216014419680cb1886256c61d40cb8dce05ac1f3406781ee0cf4373810d0712135c8b4867122f6014419e86e723120a5c2e382cb05d219140659293065a251c0a6928d034e1ffc1f3806703ca0adc10e8457062a3d5c7448f5f1e6e3d643b480c71c21087610e826083cb135c1f384411d623d2c71490190566031c25c81e5001d043607b85c7067a1b9c086918922d20a5c338917b00a2055c190832d029a0e2416583e704ee019a0abc33d030d043607b833d0dce0e2407b85c7021a0cf40ab87fd009a45ec0cc86b305e61b9c14b82cb0cba0564164806700020afc18a86b908663a2215fd01702c710cc758406795862d8c0338b3a82af03dc373816a821b0cf40c380f78432058c07b815706be0dca07bc157021a0d0c19e85d70baa03dc1908209057e0d16791817a857f055c08685d70b1e058c08583e7188630ec37d8c5281ef0cf407b82bf070d04360b183770d5204321a1c157068608ec2eb839686870cf489f8767047617420abc15709fd0cb68d283ca86570cf416d42f3867a179c17f924702a60caa14bd2af0711058e0b1821988262c74112416382c60a5c10c833d0659086614b834304760cf40b186a90b1e0bcc1048c37075e086459986891aa608f411b823b067a0f9c29490690a6a0f0c48f829b068a00c40cb8502875f0a5c0b186a9186e0d0c2c7823b05961a241f3850d1aa61d7429442f3852e0d0c11d833d05e60c86065838685e70d0c0b186a9052e089415fc5d50d4a08f419e82370b1605fc1858c370b1e08ec949832107ce0afc17980a708aa0e0c1e190f31df210cc861439789fe30dc1b9c33d21510d0e19e829702c64974196c6a900e10a5e0b186a909fd05f655e8a9d137e2a44528868506ba0f4a07bc5e7029a0a5a065c17d019603da190c2ff063f1a941934039963a35ba001c03b0072000a181d10320b2178487842dba146391c1f990888593370c181896d1c81098685290970bc240ea0e9ce4721460fb48494163867a058c61b84ff03a60984623860f0a7a42ac85382a19c12116c2a8426183a613fc61b832c83a713fc61b8c5508c6427a0b1c33d0dca055c8b48671061e042c3b38629227e074c2f88261189642ac6de85d104760b6c0b182cb0c7a20143838a110d8e283a130c46d213e139426f8c590c1a42920e9c33d0dca45a4338830f063e1d9c89f81d3187a313433990aa83a70cf40e98d0f0b1e17420e9c4e509be31720abc6e504c21b9419e81570e32129c0b5865d07120c3c108815f0cfa19dc33d92af1d7e0b04731862f0f96106415085330fd5055e31486e5067a074c16484a702d619741c4815f061e056410886710d7a174411d82f300020a9c236847118963d8c7d6909502ae42ba164c6e5067a0c84372833d0d7a174432e816502de))))) (q (q (q (ReplayFast.packedGroup 6 0x407405780ad014e036c758800f1f9603840e88e29201e0ab406281e11f26406447f86fd0f260cbc8f683910302406a062ce2900b201f413880c50e4a1762007c4b304e203140ed86371c52038c80782ad0c4a407c2649019001e3d2a31bc6372039036e80e80db01ba38a47e586378c1a18c62ad901e8c1b183480c462f888a4062313d01f0c4b156c80e46118c223ac2309d0170c2310cc80e460d8966132437b8f4a8bc302ac05680af203a40842ac8fcb035a3ac430685e12035183680e85591f9602ac05680af035a10ac75845d78bae406a2f0c433206a405a2ecc6fd11fd175e215901c8b730fac80c427187c6407410e901907ca405c811901d01b63ac4024842b20360e6c13845b7928e402a2d9c51f118916b634185f90bb9168637188ba8b1b0cfc3e480008b031a848ef45758d420cd435e88d32311134e0ed81e11f110f8641d9194841f17ec107404b97d2012c1b18c2e837317f41f0404b97d2012c1b58b92809737cc5f48a3706ae012c11d8c9f0bfe0404269404b8bce042c55b833117d228dc1ab8b310096024467982df19521b9c04886030c3a104438a82cb231a06e2079d2c10bce0cc495f80f2875300041d4456388563b5a2afc53d0eee26222a5c0810f7d108e00f80c1245d05ce094842302e514c62fe913287330d041cc451980022ff41b18bb889a300045fc8363176912465638490899b1a742e087ba892300045f944238cfa45ea1f6c3ed00050e7659282d315550dce2fa8ee485df2ffc1b18bba816f181474584230c0a3a2c05b8d370ca1000e001806e816f181474586c5016e146420f86d90dce08ec1ce40b7816e1814745867921a60dcc0b640b7816e181411ace8b1a6d02de3028e8b0496022c326841f0daa1b9c06080af08ae02dc28188eb092208d41774245854a0912243c05f0106112c90b41ab89a21334244915281a314c468691b101a2121c0d54547844a015a2a0ce3f1c8a141c70d42db8bf20b6a29fcd570c6e33ba29bc6f9199114a60008b4514ed12d625a8fde88a347743c984bd08a24adc6e2452389e625ea031c063044d14864cb93488a37016402f8e3c8a1b116c2dc44fb92820d8c488417d82fa26a20a4d18b00a208dc0a4827889832a141b18a7489430b4c20844978942462a101c4570a9d05262ba86a70406052401a42a5854a125a0bfc5fb0981049e92a863702fd027e30285c9237e027c67a812689bb17f430a84dc89d7172c16144e38bfa13766aa913289a7451c0898567131d131e314874b20f912a60c3924682ff012c0bf44a78d06202a250c6a10dc61afc0a9830c893f0ce4249c4fd0001120e529895c88fb17e458b42bd8d060af223dc6150ccd0f7e36283de860715241814479a5820c9a112c479062e04841068321000e0a7c11244798afe0c5c238c121067a083419087fd0daa131a237cbe506aa2cba235c6010225117e0c28926889b0dac5394317862e015a220c5ff085e0aca18bc1010bfe49fc40b87dd0b120ecc34483170ad228841a38bc48877189476e4437926e1ac2212c3b3093908460808a9a81ff14bc10840b78a5a02da064c0c901fd006633e8018883316fc2d944178bf62132183c5f9241504e60ef8138860b0c1418344139dea49b21fcc36b17150ace1598d7687c30b5414643d5876616220d8c1b109ba47e206fc98501bd05260a4832887a7180c2fa8af28797148c686843b073610921e4c2490b510ed66f183c0875f073c1d483d50e110e8e3018a4282f705fc0bd81ed02950e5e1458056840f17fc103438f8bea1c12103c6031491071e0e38206870328fc2fb8a8086e71b541d1434582c2102a08ad2230229071e0e38c35038e0d12092c117024a00d2006c52f032a0032142c28524690dc62ff85fb15610a161428d76827704ec1aa8698868b0b5457b4313973a0c4c5d14343848e2f5a196c5bf04b10cae5b984d916f90af61d982bc862b08dc151430b8bf6180c52742f7889a2a8c26c8a9c85470a8c2d642f380ae4942102c6030bf62cda0d5c2050356445210cc219141a0d5c5d542dba33a165a16bcb130122288a15bc35719bd08661ad835313f904be234878c823f047c0978035073e0862159c65f02250a2627384a0850b1a2c34785a0841f11a470c41ab809e083a0b3c16703562bda12fc683251106ae0b381aa84bb14bc5e04231837e1eba10cc12f0951084646082d70a05083e10280990156464a104c6c51ad9073e1f0836b23f62e7a0d5c35b13a906768fa83630c71066630188a082fb4a74454417389f612ac36a86be82e31c3c330416d8a06106436b8f21083d059e1ae83591419044e3418ec481e7117c1c34061850a403201cc5fb0bfe180c5954001843200e46f9800080730cf40798187047600e48b581010bae018207bc2330472006a079c001041a0cf41c3828b00020cf40798289004204840ba82f7022503ce0798001067a0d12079c0f315fa0002079c00122720c2c0cc92af0ce219ec000833d01e6175c2e88ebf0f96083c32e40f3835603da000c33d03360002065c16d0c9627f2035c58f0ba500060008cd90071000601c916b000101861e280f6800301ac00080cb02020cf46e385d500c208ec81e84d301e60ada030c3c506850006080806b01960cf4030830f04b20cf4187803925264abc16585d70b1e08ec23c87cb0156) (ReplayFast.packedGroup 6 0x46e40de803e8037006c026d01d00263f2c001901b084e405c21588391d61006e0098fcb001e056402684b3008a006c00e804f02f5006e25980131f96003c0f6804f029600bc01480310035013e022918a809b004c7e58155001f3d2c80e80032036004c7e5800f0856109c7589017009e20e469783d103423e4c02680d9053e403a026c1df008a3c4c075901900263f2c001901b009a1ca48f791cf090e06341538507204207bc0d6845b204a0abc15a900f0532402a026c1df008a3c4c001901b2032112c02f80131f96020c1c684b9203e05bc714821d007601bc05786fc802707440098626809301641fa80cf23b6038a009c049002601b410e898d1d61004e0228f1320420134714803b019e01bc37e80a523ba1c04009800320364064225805f010601b4758804f01263d2c07581d9026e1c9404681f31f260da41a44093a042004c0368eb1009e40640228f13009a38a401d80cf00de1bf438081f503b6023604280032036112c02f8083001e1c9415382ad0186403c22d90250a96346c805404d8462004a024c1650027405c001901b084e4072004c5c10b41000e0018eb1001201b47e5400380123f2c80e800308ae036a001d01d00123f2c001901700920114789804d002612cc26490191e9611141f287a5229e4262009c0131c521f040268009008a078c0e6852f245d004e80e8013009a00247e580451e26078c3a98f92809b00241388fca8027000c80b83e52031002680e901900920cbc2228049001201340019017002638a48c186fd23ba1c040698059001e371481081e3043e3e4c153807f03be485a026c0451e2603ac197401382de0122004c003202e012400486fd2306058a004c4b30006031480b40038092011478980f71d62004c80c901d001203340d781a91f963e4c0b78e29043a000c37e81591e9611441269020809317840248eb1009a024c80b8457008a3c4c0468f9301da0124758901f001e025c0d087830e3e02943138fcb245e14040c680a103be30b47a581551c51024e02480f71d6102362ec90210a3e07cc04681a12385023680e901f0bb2408422b851f1986405c0228f13011a3d2c07587830e3e1e4c0eb408d8bb216cc8104049808a3c4c04680491f95023680f80451e26407400481a91f260bd428f8457229501b60228f13009306bc004403f8f223e4a004d0230012403c0248e290c2601542c7821d0ea20a0c14385b68013012410e80491c52184c02a80451e2600fc0768f93010e03ac7a5800901d24074066800f11fe10ac380901b07360a3c0c082232042402c22385591f960b0481281e90a950126309800f0a0a408a01fd01d008a3c4c01f806d203e16e40248e29259223fa024d01d0c2601b480f85d7008a3c4c01f804902221c7c05282f507360114789818124c23e4c28081e11339012630980490bae0e6c24a81c9078d01b60368e29203a03340228f13007e023480c92c907d901b630983fd00da407423184690a3101b680e82d103f240740668045011a4064215901b073617849518181012649847c984ab0a0201b471481c307d901b61cd804900da0f1c2e480b685eb155481041f9a03a07e4168c433202d07e60fc8231801e0ff495641f9a03a38a42199017043a23fc37e842b2036004c80c81f92042078c9308f930a02070a0fcc55908a20cbc7e540f7801e20cc045839b01ee34ba009c165203a004c71484ef03f1004e0668231203211140228f13007e0e6c259806f0dfa1e4c1ed801305a23d2c26490210ab23f2c259839b203208c406680451e2600fc03784450dfa1e4c1ed8013065e0b46376914d105637147c98181204107e61cd81f884630e6c80c83e307d6087480f804911a107e602483c68387011478981a901da1bf405281e1031906ee06a8a8882c705bc71440e3807a484a057c1df23ba0294392852706d232fa022d01d02c6407c2ad8fcb029a3d2c80e8163203e156c7e581bb204202bc80b804507c6406425c81f907fe38a407186ed229a20ac7c9851f20360bac0e141f982c6407c022901d0ab60d147e541c987fe408a0ddc1bb203902be80e80af204206ee0b18555203d02be0e48fcb02c2058c0e48fcb029a3d2c80e8e2923061bf48ee80af1f2620ac25981ba83af47cc80c41c9a03a18c40b1d019008a058c0b2c3fb2045058e0a98f4b02ca3f2c80e81691c52111406b800f1ae6405c01e9183072620b437e86ff0e0247742198eb102c608c47c941638dee12ec25f81d900b2035c03f80ef0a4e005c17e857126521532022c04507e6058c2d39017001e1ebc3084163808a18342d39017203a058c1c881a103f2003c6ba81bf03923e4c18e807f03ae14640b480d7001e38a402c803d2306476437e837708c21c9415382d105ea403a18ec31d0f611836022812909fe05940b48fcb1c52407430680db8ab24082022c5a7202e003c2f080db203a01140ddc4272036115c68c922b0aa1036e2d39017096640740dd80da8bc340842ecd01f0aaa40722d3c1290b4e408a1f9c1651f9506ee007804481c71bb4071914d1f9620ac0dd8f9287230fcc0b48e288387070c75842eb996623fa160c2c108b20baa197c1591e95003e00785e084e340840e8c5592039038e25c86f6801f003c22a40db9c52460c37e80c58f26252c80c40af8376147c213901a801f407431784b304e2)) (q (ReplayFast.packedGroup 6 0x3de1d0917301ed046630382e9054a0f5a07bc13924a101a62409231074203dc03483b709021e2c08c8227006a050424c4119a2e613b40ac81410232363428b8dd482b30e8403483b709021e2c1c240a58c0e0ba41224069877a0e9c27684810b4609b46bf8da700d21f6c02b40698d3e02944c9898100d226a207bc6c50da2375c7e6801e80df0aac331842480db0cfc37286c300da1734000406d82b203dc372806f060e1b0c00085cb03660ce46d08d3f02ba01b454f415d82b203dc372806f060e1b0c00085cb03660ce46d08165020205cc0368a9682b303dc372806f060e185436180010b9634fc19c8b77188a20f437c82e280df0604080806f0dca1b0c69f80010b9631ac0ae8158830303dc2b386e50d7e0bec2ff811280df03dc37281b31a7e0ce45bd8da100da01ba0bdc5df11f503de0bd86e50d8600042e680f70d7e19c40d9818118e21a6c50f800b1785060637286bf0ce245b20bdc0f70dca06cc69f810118b103de0bd86e51a7e06cc36180010b9a321c2e58c7d0bf205941d981dd01ee32120bdc16502e723cc3da87d309b214f43d541658dca1afc338927482c71364853415989b21b9419f86bf0ce20c3c085877882a32f341b18c1082730c5c5ab40f581ea04e435484e912a630dc17b815100ae151c2d8823b047a4484009911901da06220a8cdf324fe1abc40b835d0fba44846c9823b0b6104e609c823b01ea13a458785b0827303d427480a3224103d609481011202015a078cdf300ad023e05a83190a1901de294851905aa4542029c2b900a5016e2c6928080470d043af40119efe42a40a88f3080170d5c29e8693096617ec234815902c6185430b86190046105c2ee85e306d645d426f836f0eea1bc437981ff162a002c1ab81a100b602440d28fbf104a3ddc31690c50eca0044078827306a1016e21f8ef300921f0472e400b834212cc22a805b0aa2115c04781a5087e0e9c024807700161f04729408f811e03d44128fb907d23eca07acf6f07d23da2047c4b9218a3ecc074819680b70d5c0f981f5011e3ce402d92bb218a06dc00880f10122201a047c1a10346069409c8f010f5e3a3a011c3570bf611a40b186190c2e12cc349853d02b205942a48501011e07fc0fe80230aa207cc0fa836b1a8a04e4694402388ae37646e6808300be0e54011408f896605942a485010cb60d5c2fd846902c6186430b86150d2614f40ac85611ac61f4c3ea8d190e4e1cb43998457162a0dac6ec8dcd06de017c1ca841b0f4603d490791ef0e3a0f7404784df0a4e130a0b2c4690a7a379a0b1c53d0d26200a0acc6350c1e43946f382a11bd905562ff87dd07a903be16c80ee811f023c0ff81b4808f0cd402340eb833a49fc40b84a71be6227a071c0eb01c501be0378abd0b1a45ac55a8aa102aa2ac42b381011536009626c802482ab01bc55e9135000103ae0378abd093e03aa037c0eb00de49fc40b87b502aa2a842f3810b11e60842037c1551542297c0ac806f0002089455884a309c2058a0acc365150501be03781a115360554550853d06ee0d32037c15515422a6c2708317156208ec287806f1a8105560aa8a8302b2040466c82e1044a2ac40b1c23b0a1e0c2c91a415981c6055454180010b562a6c17086a911120bfc19886a70bce48f4085811b086e2aac36284890ca6123c17382270b9e18a42be8ab908f2351a0aac36519b2297a09bc1db0375045e36283e0822315ec12b410d84760e5a07bc5f10c5503be2fd828c81db08f418a40a980aa02a2075c4211505038e2268a5e81bf0cd424b40db8772237a06cc6e701af12a408640cf86ba0282066cda100d9031e1a08172818b15a41d240c38b9622d205bc5c70e4102be0c787f521a902964d1861b1351028e2fb8e048143180c2cb409795ce0d8c56a40739f563f84820906300e63b5a049c22304f640dc6df408d846e003c0f8840881171a4c29e847509b21a144ae80b9094a178c87281db01ae1c2c22482bb2576130a037c689202214f4218916080db091c00140598d42439a029d31f0b3247a43cd404f923e0f7a026c5c30815011e119918b05fe1a8424b8117009e011c27e86bf061a1b4c0a781d505521012023d18b009e125c350823b008e1afc36086d30ba20754026404f8d9a066c0b49188809b08e48c58117092e0bfc350823b00a60b1c023804d04ee086c00280de809b30e428c8bf1234230ea023d18b05fe1a840a98328808b0b642fc90130eb21f7c132403f9b42000a014c56708d5006e007819b0292006c0018311001e12cc043808900f602140458ed71c8e410484e8fab018e0ac40a380291ec242c40ef80ef089d00a605a80b30036161c319401b801e0f8c00d85950a3600a40438089010a022c76b8e47208242748498fab018e4964225920f0077078497e4029803615cc11080e5001e066c13c401b801e368469380b303360522007c0050b0e22d4014801b0772003c0c94029847609d43ed839709f5006e279840280270cf4009400f806200a401780470a16003c1fe848d116a461c179400f801e011c009c031005200bc14d400f89e612340028587116a05048c38d91049608ec19e82f100ae071c263400380263f2c007815500263f2c00790191c52000c1f78159203d000e0228f13007601340d0801b0006406c80c839500263f2c17580a31d62) (q (ReplayFast.packedGroup 6 0x2ac939825d0415037611c82330535035e2458e54818f101c0b78402817f031c0948674803b007400940bb81da08f400940b7873a308204ccfe51845020e8a2912515d9020627e806c80ff1a74284407d848e0d0401f407b867e163401f4079893e2efa01cc23b094600e42d188a910d226040be8e9280730ef4258402986ba00a2010c5f70e6d006600c88170071006603c807b047601f409480810f8a1f7400c837700421aa403f808301ee17fc47785890a260e9c1a588f4810306d400c407d86c6006203cc07900fa01ee395807b01ba006203ec019047606d203dc01900fa02041ac92b280f31cb405b801906c623a200cc019007349fc010401980f2008440b87dd0e56026403d80190dce02ec1128331007102ee00091af0106020447c836b11860cc44c380f30bda41042e182dc816f020c3e6403981ae179a00cc90900fa020400c82330072228c1aa8292803300844c58225247a08fc2ff801880f7205c40c80bb016e2424000923d0476179c11b807a816f205c40c80bb0e5601f40408001247a08ec2f3823700f602dc451407b80f60a8c2e480f9202a3e7205dc23b0f8a1cac010868100fe020c05d890911221b9c3028cc711ea08240678850817702ec1b5888c817701f404080b786aa4aca00cc11700f601fc041807d247a0cc417f85e7046624bc2c182dd0aca1a9433f80351f463b3c0df8018806b1a9407d811d0069026640b872d162901e6010807d010201e449d8099113217f443b82d524fe205c3958290813300840c68079127601ec03f808305fe08ec495868924fe17e440b87c5046608e478a912305ba159433186a50a220e0c492407980f2215401086a900f6020c040893502e624ac04c8817235e08ec07e8237047a02dc80a82a31f3a413c2f681951f9a106416e409980421ac427380f522e6247203cc0210132226403c891d09ce008411d80bb125501e60d08078813300843408081026901e6010823b07420c5c49540278d06383a010c0270346046c0108079004e06b40ac80bf11ba0dac1e78098817f17d405f415982b202fc1b185f311f10566041808111ba0adc495411b82ca046a010c021004e21441b188548237009c0d140bf810602041ad8a590e7e1c5437780be80f3243c0138363127d008601080791be6235a03cc1590043009c08d83350236008403f808300fa3b3c03c8fa28237046c0c6402180420634010811b86c6062206ec3631121008606e80210f7a1a84335807b00fe01f4895811b066a0bfc74a89970326241a06ec0210f7a01fc040818101ba06360dd88dc830300843de8363030201fc04080dd86763e5205fc5eb0cb2187203cc1bf225500860108079037e02fc895809880f301e405f81af013102fe1b2928e813322cc1b188ac80f301e480a402180f2008413e827f018237c2010c07f01023e6c010808100fe1b7c7cf402180fe02047cd807908b2231c03f80811f3215647c380dd0132008420f4079834a01e40c681f7118a02fc041807d1dda063c34f84d5091a190c75485591dd5063e03c807d010606340fb81a5118a3a3405f8eed031e12f4770418d817e069403c818d010201f446388c51d0e3b0467681b310c212f40c7418d834a3a740c680bf00f201fc03e8e9f0dbe3a8205fc1a500f201fc03e9143035202fc0f981ef03ea07dc0e58e911d0a3a5c2a484b3161605a46fe86f71d3506a60d280790406450c041807d19f207dc8c98bc10a3a00bc33f854f00fa020c0408ebd0182116c33281a905b906be03e808106763ae20d4c82704b63ad20d2c6c50a5e4a6c0de81a50351063e491836311dd01e60db8607242a063c33586e30fda06bc3d98079124a23d44aa83530d0a17742ff823b12ed01e637181c111ba24741b5847700f222ca0e0c36306ca23a44568b910d42142447141b7836e063c0d6846900fe02047cc829d04123e9435b8fc0837b23746f981bb86d622ca0dbc08300fa06bc3d38caf035906be0d7892506c623d20d7c7c300fe020c663418f831e1b8c0d741b586c623e20d9c8c50d3e37ac26a8521017e1f620d7c1a5035b24ec0d4c363121106960b281a3920a0d8c49a418f8382045c3c3418d90763acc8c94117810601f404086c50cd60634676811719f1063633590b50d8a498c0c684230501063633580830102363c992879f1b29062646e818186ca22b208bceb3022d05ce68487f30e5e364a0acc36b121d009e09c890f010601fc013813912fe04044b188450f8e1edc1b588d70bce336408588f312e5009e0138139892601b2013c13910ce14bc36280830102269c0b289ad004e32d44c8860719be05644534165810601f40408caf199e33420acc355121d04e609c88a702ca06044d68159010601f465786db0d0605ca0c0c139114e0594041807d0af208ec4b1899103160ecc21e86db02e7166c1ab890e82cb17fc0acc23b132104e6301835d00fa020408089630d0a3b7a096c30d01d7054c8c540d1844a1c0c07540438086040409c404380860e8409c404382b204e43448601050615fc096816501a2010c26b81e682cb04b427c80d082b30a0c2204139827208942f3810b02ca0564300868924fe3814891881706aa198c3da8289093637cc4f74165850615fc2a3813902bb0bfc1989247232104e609c83590afe0d54344831282b30d7409cc6010565) (ReplayFast.packedGroup 6 0x201402380991372038c10784d700b202b204cc68300f617fc2ef88050026011c0778013001217141b282c31709011e2c68c210782307a009c00f002601ec64a8047184617fc0808c670766451a023c01306c62f72004c0130132021405b84e5068202fc0008011010a003c03d8a9518c2011c34180d3001231942fc846d1c0102de1a080bf00020044042800f016e31840238a1d01a61a0c004847d18c9034e54a8b6b00fa318a05bc085016e01ec2ff81c4816f0004008800f016b2dfc054c3651835020e04180b68047038c64c807d1709003e11d8013001e02d40118b27145a2ab464e803905aa07946334023816a003c040802309d602a2011c0b5019201ec0698aed14fa00f434284dd00463072069c0b506c60d942758b40816b0004008800f0152003c00082f1010a01ec04180b502fe11946d140b58022028e1b29308801f004c02e800f013300440008fba801f004c02e8aad145a2c9c03d803918ce1a141bc800f0dce308c1698098801f004c02e8a2d0072319c3428b270c8e024429985c90c0a3c2c5ee8c7b06c6003c6118eef06da32d2009c0d3016a01ec05180130c062b6a051c689239a180c5924013816a0dfc05180b506fe08f40cc82370546004c05a836307a502d605a85ff01a701ec70240b580f6381411d8bd5016a08ec18b8b7f06d62f5205ac363012a306a058cb8322322b22051c0010022028c53e80ad86ca296a051c23b24fe208438d80a313c22d4c2a98ac881470d9493f88190476028c50240a998420d945c240a381460d9457640a38d02033a03dc24f015a0d5c5358ba101462f7424f807b0b1a0d0c5a040a3815a0d5c05480a317b102b612780ad140a28940588a2d24fe205c3ee8d93145102c64dc849f00f616344f08247144d02b611d80a913960d5c56d40a986aa0d744f940a3a4fe205c3ee8d9317aa08ec56d40a186aa028a04bcb2316420924523409584760cc407981191941022e341868515662a7401c8010811344f4008408782d205bc4c68d86810b00441d440678002004402b405d80ba171c033405d81be021411d86e30b8e18142ae864f0f9e0d0402e8708810b171c371843880ef02c405a855080e7045432a407180e2304c1b18bce80e304e4080807118fa012c3408c5909ce08ec58c86b110322f3c1aa80a080e3012c029870318b1014e1d08546802f005c11d8047980a011c0398c0b007a303493f881714022c7c5ce40479be6067201ec017033a011c53c4017802e2ba403b8c07033a01cc60582f122aa00ee19a80110b8a418a00bc071180a01cc6058ae90bfa01dc603819d0622246c606927f102e207440a87dd0eb61be4176801114f245541f185310756190434486190c2e182c89192ab04d61594331856b0ada0904069803d00a6095475b874f2486300400b803b0a8a04cc2624071833a01dc0388c0680ef01cc605861500ee301411d80730b2a302c5748c09021246bc402853114f101de0398c0b00ee30343d0819d0d42090419a8e1c80ef17e478a407380e6303403b8697095e381203bc08504763012039c073180e29e406f8076810b067404280df181902160398267180d01de03e8b4e80e713340398c0500e2015c6064073981a49fc40b87dd1b26302202ac1db055a04dc30f805480e30044199803480930cc40c3401980320122035c0190115017e00c8374802f006400b4055803225e201dc019242d00d601a85730b7e044461f9093042e16fc0028e470b22428c01d8235213900ee06984450b7e017c1f1859524b21e64907914d00aa0c141178087208200ec7d540558b7e36ec4cd805503e202142b14055862203a408181071ec214947d540358b7e31ca008c3330e8601cc1108071027a004401a8529000201dc2ea85d31a62096c69a80fd047602b4177809524fe208438d809700aa01ac3aa40778d4a0bfc039800503360044038822100ee169433f812b07060bfc66c803500220004187810b01520d8c04440a997fe2fd40bb843717e102265dd8bb1175a06c421b4077800201da039c275231637cc008800100e6043c0858491006a01c409484ff015230dc8428693024e3b4c21a8d5301720b5a039c03500e20bfc11d831f0ba500d617f86a1064e01cc002819b00e204f411982ff061e014411d86a10022000404486d30daa1b8c35a81d5023e17442d2815b070600d423c816b0a920f0c70a835e81131a8417f83290d4203ac35f407380e61a8417f8443064d01ce008800100e601de472891880e7004400083cf00ee0bc46ce814900020f3c178801100ee01c4350801105fe08f411b858b070615241e1906080e33364039805906660e84038407380e60ccc096407380e60ccc17f830f0666054c19240738d4e1a943508df30666000400283231a4e02b405e84ff0252084c0ba406b99ba186c952820114290156268801186660044164800500aa0bfc2c040558436001413a845505fe0044187814f02d204a466a8260802301ac19980f902620bfc02a82cd03362404085812902a61e5c35086a50ba60042035c0f906660bfc0cf80f9066604c417f800103360224039839f0d420c3c085815300d600468498e4707de0042039c00100e603e2044c2ff0d4a0e7c039c33304760bfc1878485029a163c0438089010a17a403940f986660c9418686a50d4201ac00281d281ef)))) (q (q (ReplayFast.packedGroup 6 0x2faa023c56f0a29010e23783c117ce00ee1b58514806f08ec599402d9be600ac033801f066200d411d802d24fe205c0068681006e2ccc2ef40378cde0f24304402d8056007c30286e700ce0bfc19885e70b9200d400d8dbb057e03d436c8337215244e400e82e502a603b41fb8533005a01dc0b6402b81e2007c11d802b085e019c11b823b00ae38140cc84b701d900ae599842f1c09007e01d8037003e00ac3108e0480772ca401bc01f24fe205c01b803b005628c43408ca10b3a2f7a01dc0370056007c5ef804306c601246124037806e007c01d804380ae029496e82c5106100ee2fa802b003e00dc70280490bb500de00f83b5005649fc51988170d0232842ce8be0803f007c015803717c237cc01583f8806f00ac01b83b517bd00de1da8df300560dac5c4401f9be62bf402b400d803e003411d804709ee019c11d8e050332027c185401f801a00ac5368101009d00360158037001a26ec5368a9709ce1a243558815222e00ac01d8043246a081c00f804f86c629fa021c6890d56205488b802b06a60d5453f801f149100ee01586890d56207c389881d0df2019c071837123aa11a46ef8355201210b429a853d14922abc0048a9f04661a8c2978657091208e407f84d50996013c291400d847600ec5338a3d09ce08a401d8a67047628f401b80430d920d6420e8a6909ce1ac440f8713103a1be411b823d00ce003407184691bbe4024216853500a629ba006c8730476019c076800d00de29c201dc037008608ec033803b0d920d4c1aa886b1486139c20e8a4500b2038c076800d149a01be848800880b31ac440f8713103a1be411b823d00ce11a46ef9009085a14d403c80538012195c072852f009d00ee11d8067007638140cc83a301da139c0068009111e10a42164043847626d427b89af09ce08a201bc02b034200dc27b8357047629b201bc02b006e29b4533823b09ce48d43018a3c806f0684015804309ce00dc91a836314fe081c04a836b14b900de01b80e300860d8c273923500ce08ec11e823703320a8c00e8380808700ac54b823b1486028454c4037805618d401b8a97007708ec344830b1aed00de27385fb246900ae01b8101005500de02b83a10057034493f88170fba1ed4015840100dd00ae6f9802b24fe205c3ee8d93006d00ae93f88190d0200ac6f987030bfe227c2cb402b809200aa01bcbc514422c7c63a402b80a600ac37382250afe179c1988472805749fc40b87dd1b2601f42fc804300a6089493f88170fba0c442bf86a9247a0cc4923823f128e341c2c480030056085403990410b9e1a9402c87570f3a00dc305803a806f49fc40e86f9048600dc81c4059a4fe205c3ee8d07103a1be43ad831104a209541678059252101f60218053044a179c08581011622336437d8b1a80a7039c029807d24fe205c6f9815502e101f62c983110a8d01ee2ff83d480f308ec525406380f6018c03c8b8c80c7018c51a8e2718520cc42f38c8317c6002c06c8ca480f701e466c8b8c80f30dac5f1406d86220334025406397c637cc1b58b8c80b30abc15c826480a3421c84085071f4100f61f384050109005660c927f1032019c0288aeb007a304434080cf0c06280c2518015246a0d545cf403d807a342a028d27f102e08ec01e8c10808f128c033403d8fba364c60a403b8636094c1c44023939e15bc4e0401f8dce0ba4303841300270824004c0090046004c91240098002008c004801f09e201b4023803b0112307201dc009003e466c01184f100da308401d8c1b008e233c01e83b308d2060a023c009003e13c40368023244900ee00480c3003f008c0048549003e303c29e80bf068213f40b1803c803f0204004c01f0012004c02b40238026028a004c009003e004c112400980760024023801f24fe205c8d7823b00462c9464d826f06d600040108b85008a3262023c01f24fe207437c823b008e2aa40dc8b22808f007c11d860f06d6011c0508a46808f007c93f881d0df208ec29880b1012e0044022c3310069002601d823b003e00245ec8a6b22322b6a004c03b00122f6c47b80fd060244e201dc00900762bf4649403b803e1a24356881d0df20f04648402395fa002200fc00917ba0dac6f98b86802737cc004400f87620212004c0090026020403d801f004600ec0098009008e003c02280510d060d94576807f01061042028ca5b15922d4c1698f2904020df2022c04516fd011e01d800f016a008c00f8047183a00a457640478076008c00f8365159200a45c0403b803e004c00780df066a0bc40418d9d017e1a84895805119b2018c11f4023803e004c00789b9144a28144e582d306ca278406f82f114560be401d8a26803f004c007807b003e2a94512802316fe011403e8c8e808b16340544023954a127c06f8c1b19260b64011808909ae04ba011c0df192617ec552849f18360b6464783990c2a01e429b863c803f004c03d8047003e008c24f83350d420e6402c82ff0d0602b402282db1839008e00f804700f6008c05680a3013102b62fc8683154e11a423d4099808e007c011807b0b5a19a4009800901022d4c3b08c1c8047008c009405999320af4632401f8026002400f80bf0a65007e30385cd0f62007c7e68e2e808f004c004869d0b8a011c5c786070a661ec400f92a7245d011e00980090b8a1a0c03d85ff0bbe) (q (ReplayFast.packedGroup 6 0x5c04a801f100a177c04c80130016006c00b80571c0e0034031401f802e015c009803b05aa0254234863e801b00ec00a8001067a37cc02987310019006e009800b0c1e013c040846900f1005e00580130476018c23486dc8027005c01080150002055c009828b003e006c11b823d0535006e00b8021004e006c00a86e702ae02540c58023006600dc24183550075008e00b80210026006c01180290105008e00a86e700260a5c0ab828b00460002014c017002a0084013818b0dce055c04a848306420262013c0150002055c009828b0dce0a5c00d80ad05ee008e006843b034d004e00a81570026005400081570036179c0858023002a1b9c044895b0121006e00a8001003a13cc01385c9011a006c9464027802a055c0ae84710132018c00080950052009c0258567022500a600a800102ae11c4187809909e61f840b08063002a000404a804d007a01b402540278b86096200bc017004e01f41ab8054804f37cc0654021867a005200bc00b004e005c03180951349005e04a80270d0a166c3778015000208ec00b805506d60114023401780ce002c025802104de015200ac01500fe024c06680170052010a00bc017019a028404a801500821a1404a85970e5e08ec03d80628083018404b86850529005e067835b0d0a02541e686230eb21e2440287b705e60bfc00880a505b235ac0fd833319b20d8c040836708ea02e424e88fd00961a9401a832700c609041a782690c2e006200ac0930016005411d8063110603340504015812a0294066809f002a018c0c58017076601a2014c3630081005e0378017094200a200ac0cd013e029404a801500de005c01480a905a602dc100853f0136347c6798cbd19cd005606680a5012a028c04f809d00ee00442e48077002201ac199801b0029028e04f8685014602de2ef878906c64a941008040813b0c4417940958182027404a81990c06015c05b80bb000103062ff823b00c502de1b1806081470d8c02b408f8a8601c2034c0c5001500e601c80bf074200041794039807204a424084ed00d235fc1d0826d011e170c05b4069817e13b48bf80690146040404f40a3817e018c025856700d202541d28481074e48c2047c129011e13b405f8481236233941d381eb00d20274080809f0182028c05b40c180c6097c02540b789da336c3688ce5077e0e8424085771afd023e2768cdb016e1b4405f848119ca0efc0f583a10b9e3ab46bf86a3028a050406480c10456023a03fc07f06c60152067c10b12020bca066cdf305e5032e023836b00a902162728084819314042a740098a060022061c4cf001102de296800880b7017402d4039819200e205ac68305b502c606f857480f313642af406d874e097a02cc4630109002e02c800b06c601e2006c00d00d9018e00680628117003404540ad801a0caa01cc00d007102a600682d68097003402540a5801a1302051c00d09f502860068218813f00340b3409d801a081204cc00d0195025e00681c6812b003426d4093801a300a048c00d12e902260068964810700345be4081801a2f4a03fc00d186901f60068a3a80f300346194077801a2d72039c00d16e501be0068b1280cf003459b4061801a2bda02cc00d17d9015e0068ae480ab00345f74053801a2d2a027c00d179101260068ad0808f00345cc4043801a2832020c00d13f900ee0068a74806f00345514033801a2942018c00d14c100b600689e8805300345114027801a31e2005c00d0052009c0058bec805300346f983ac804f00345f6802706d601245cb400b801a32ac00080270476002a013c00d075a009c01686a508b9009e006802d00c6009c51c8b350052012a016c00d020231dc342801d1576000459a8bed06aa26a4016804b09ba03b4655402d801a0cf40138a3900022cd42df823d013a024476b4027801a2aec0008df3067a44e42388b97065a01b2005c00d14720d5c03180270e2a1a0c0058c8b005a31dc03484ed166a0f2c04883bb00120e9c0c28f650b6900b60068a3906ae018c2d687c30016322c22f8009091213cc0069187206100ae06a8054804708dc1bd801f806203b401940138bce1b9c239400d8056040400f823b0046007c016810d005600340098067046e19bc01b88df0da60c8201bc01d03e1008e00f802d001a004c34480670e6203d435688170f6a48d42f7838f2136237c1d3836b1b5e2de2009c3b502460034016802b06ee007c00980230bca2f1c0338237083a03945e84023803e49fc40b800d005a00ac340860500ce1b9c2dd8f4107e2024c1d39287004608240209011046e03944f8870715b1008e93f8815222e002429c926d0c161ba41814013803e00b4015835506ae004c30286e706d627040218ac4802700b401d400d805a00ac00f800d1b4200dc302806704761b9c2e4901524fe205c40e8815235e1bac88b80130046011c2fb828506aa186c77292190ade49b47fd840d0a6a2cfc09d92290011011e34480470c062d1c142824700c24aaa023c3550459008e0118acd06d62b82011d27f103a1bac02385f50045011e2b78abe804749fc40e86eb102e46bc340859d00460824004841506e5004e0238adf161a2cbc29d83472122004c4e740478a760a141aa846f0b522f0c021c20900dd00de340927f102e00dc2ef823b24fe207437c86eb0086167c28a804706d6) (ReplayFast.packedGroup 4 0x368427885cd003648ec032401b800e17142c28da1007206742788df507fe0ecc8424017800e2d5c00a85c50e12159c05f8025033900560039197039e02fc27e819d00271364854400b85f22d6a004c2d505a6103a000c009131a00040908b1d043603dc0e540018436001c05f800b09ea001c055815f0d3e03844c68001002206ac0a7819d101a0214233400b88aa001c00580e1015602fc4c6801305ca0044000819d101a02142568fdd0ab2427a009c0e1001601d405580a7002205e40a5802f0a55002e0558169061e206c0008011010e2032004c341000f002400383a105e500260808007802a000400b80130c6a002c198801b006a012c30a80070d0a022c6de8db900de4bc43e582d51b35001e009800b002a0004198801b006a012c30a86910bce005c0038099012a177c872817b100a14d436a863d05960e1c0a687ff0322002200dc015002e002c00382ff0662004c04c8063016a012c923831e8017005c00380130036062c0058049005a0b7c018400b86d6002a00dc01b0096005400b8001051616fc19e801d046e064c0f880db0da6031c1c5401b802618540058013002e006c1b5804900e60d5434284e28037002c1b58030801314e4004400d817a45f2003c015067a08340908321000e1ea41c3400b8026002c307804f0d0a))) (q (ReplayFast.packedGroup 3 0x3e1ec80ae8017305c0a8845301690026038808f1c2a429c26c8c6e8007001c27580108003001c2c2800b0002000c34e805b0b7a15cc901847f0b5d000e003800b00ba4a0400380bf033a16140058001001e02140048da1000e000c6fa826309ea0ebc82d400f800e017411d85cb0ebe0bc46d092028003001c05f819d0016000408285cb09fa004c0e74009801608ec003800b00ba161417892c7001238ca005c007017e2d5c005819d001e00540058059210500561e2800b800e2d5c2c280150b8a17343848017039e00fc12388af0036007429a855701ae03749638781001500763be836116b5006e00385c50e12) (q (ReplayFast.packedGroup 2 0x1c09c8007000200443af800700020bfc35083290006037c1938011062234d40a38df3017e0b0c0a184fd027e065c05886cd0daa001469882211a4e04f489580b3054e0c2400681252276134c4cb851b0186150402880090016003c009801520be3f747d3802b030a017a00ac0190969004e84780191fb1) (ReplayFast.packedGroup 0 0x70682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37436 : (runProg 6 (evenMask 217) (s37436,get4 s37436 0) p37436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h48 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7484 u52 52),(R u1 Z4 1)⟩,⟨(R u48 Z774 48),Z4981,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1864,Z5608,Z1864,Z1864⟩,⟨(R u62 Z2790 62),(R Z6726 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4171 u84 84),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5123 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z5804,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4404 u93 93),(R Z7851 u52 52),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5254 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3353,(R Z7048 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨Z1650,Z5483,Z1650,Z1650⟩,⟨(R Z2581 u52 52),Z6440,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3609,Z7289,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5017 u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5629,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u63 Z2842 63),(R Z6783 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),(R (R Z7760 u28 28) u104 104),(R u7 Z304 7)⟩,⟨(R u82 Z1115 82),(R Z5162 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2164,(R Z5857 u117 117),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z6931,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4434,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1381,Z5287,Z1381,Z1381⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3413,(R Z7133 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5513 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2638 u52 52),Z6512,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3663,(R Z7354 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R (R Z7650 u28 28) u52 52),(R u1 Z44 1)⟩,⟨Z917,(R Z5061 u84 84),Z917,Z917⟩,⟨Z1977,Z5672,Z1977,Z1977⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6843 u28 28) u104 104),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R Z7811 u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z5956,Z2210,Z2210⟩,⟨(R Z3121 u122 122),Z6979,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z523 76),Z4464,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5423 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6268 u99 99),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3456,(R Z7195 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z687,Z4922,Z687,Z687⟩,⟨Z1754,(R Z5545 u93 93),Z1754,Z1754⟩,⟨Z2697,(R Z6604 u99 99),Z2697,Z2697⟩,⟨Z3722,(R (R Z7390 u52 52) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R Z7694 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5100 u84 84),Z969,Z969⟩,⟨(R u48 Z2038 48),Z5762,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2940 57),(R Z6877 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4374 u93 93),(R Z7831 u99 99),(R u71 Z365 71)⟩,⟨Z1206,(R (R Z5231 u93 93) u117 117),Z1206,Z1206⟩,⟨(R u48 Z2248 48),Z6032,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7016 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4582,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1555 31),Z5445,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6328,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3521,(R (R Z7255 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4958,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1791,(R Z5574 u93 93),Z1791,Z1791⟩,⟨Z2735,(R Z6668 u52 52),Z2735,Z2735⟩,⟨Z3780,(R (R Z7451 u28 28) u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7567,(R u1 Z9 1)⟩,⟨(R u76 Z790 76),(R Z4987 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1868 u99 99),(R Z5613 u117 117),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u126 Z2816 126),(R Z6741 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4180 u84 84),(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1080,(R Z5130 u84 84),Z1080,Z1080⟩,⟨(R u121 Z2121 121),(R Z5811 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6907 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,(R Z4411 u93 93),Z436,Z436⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5269,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4680 u117 117),Z618,Z618⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5495 u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6456 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3615,(R Z7297 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R (R Z7613 u99 99) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z5032 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1927 38),Z5641,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6808 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R (R Z7764 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),Z5866,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3071,Z6940,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4446,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1390 u95 95),(R Z5299 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,(R Z6213 u104 104),Z2346,Z2346⟩,⟨Z3424,(R Z7154 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4716 u117 117),Z657,Z657⟩,⟨(R u38 Z1713 38),(R Z5518 u93 93),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2646,Z6524,Z2646,Z2646⟩,⟨Z3672,(R Z7359 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),(R Z7669 u99 99),(R u65 Z65 65)⟩,⟨Z930,(R Z5067 u84 84),Z930,Z930⟩,⟨(R u7 Z1987 7),(R Z5694 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2917,(R Z6856 u99 99),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z336 7),Z4352,(R (R Z7818 u99 99) u104 104),(R u7 Z336 7)⟩,⟨(R Z1177 u95 95),Z5214,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2222,Z5972,Z2222,Z2222⟩,⟨(R u62 Z3192 62),Z6991,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z535,Z4494,Z535,Z535⟩,⟨(R u31 Z1450 31),(R Z5428 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6280,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3471,(R Z7200 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨(R Z1761 u102 102),(R Z5549 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2704,Z6628,Z2704,Z2704⟩,⟨Z3738,(R Z7397 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z157,Z4116,(R (R Z7713 u99 99) u104 104),Z157⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5106 u84 84) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z5775 u117 117),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6885,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4383 u93 93),(R Z7836 u104 104),Z387⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨Z2256,Z6044,Z2256,Z2256⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7021 u99 99),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4598,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u31 Z1564 31),Z5452,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u57 Z2512 57),Z6340,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R (R Z7273 u99 99) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4964,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1822,(R Z5579 u93 93),Z1822,Z1822⟩,⟨(R Z2743 u61 61),(R Z6680 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3786,(R Z7463 u104 104),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7582,(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z4993,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1876 38),Z5619,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2828,(R Z6754 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u38 Z267 38),(R Z4199 u93 93),(R (R Z7751 u28 28) u99 99),(R u38 Z267 38)⟩,⟨(R Z1099 u18 18),(R Z5136 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2128 121),(R Z5824 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6917,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4416 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6144 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨Z625,Z4687,Z625,Z625⟩,⟨Z1659,Z5500,Z1659,Z1659⟩,⟨(R u82 Z2605 82),(R Z6476 u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3620,Z7306,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z7627,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5043 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1936 38),(R Z5647 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2876 u127 127),Z6821,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4318,(R (R Z7768 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5180 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z5890,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6961 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4453 u117 117),Z493,Z493⟩,⟨(R u90 Z1421 90),Z5305,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2393 126),(R Z6228 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,(R Z7168 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z664,(R (R Z4907 u84 84) u93 93),Z664,Z664⟩,⟨Z1726,(R Z5524 u93 93),Z1726,Z1726⟩,⟨Z2661,(R (R Z6552 u28 28) u104 104),Z2661,Z2661⟩,⟨Z3679,(R Z7377 u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4067 u93 93),(R Z7678 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨(R u7 Z1995 7),(R Z5702 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u104 104),Z6862,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4358,(R Z7822 u99 99),(R u7 Z340 7)⟩,⟨Z1191,Z5220,Z1191,Z1191⟩,⟨(R Z2239 u99 99),(R Z5992 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3198 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4554,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1472 u61 61),Z5434,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6292,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3501,Z7244,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R Z4933 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1767,(R Z5556 u93 93),Z1767,Z1767⟩,⟨(R Z2715 u84 84),(R Z6640 u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3758,Z7436,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4134 u84 84) u93 93),(R Z7717 u99 99),Z164⟩,⟨Z1044,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1044,Z1044⟩,⟨(R u48 Z2050 48),Z5780,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4388 u93 93),(R Z7840 u52 52),(R u1 Z401 1)⟩,⟨(R Z1230 u84 84),Z5242,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2276,Z6060,Z2276,Z2276⟩,⟨Z3322,(R Z7027 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z591 76),Z4614,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5470,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u57 Z2522 57),Z6408,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,Z7279,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),(R Z4970 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z5588,Z1829,Z1829⟩,⟨(R u62 Z2774 62),Z6692,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3803,(R Z7473 u99 99),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7590 u28 28) u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z5000,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1888,Z5623,Z1888,Z1888⟩,⟨(R u63 Z2834 63),(R Z6762 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4203,(R Z7755 u28 28),(R Z296 u102 102)⟩,⟨Z1105,(R (R Z5153 u84 84) u117 117),Z1105,Z1105⟩,⟨(R Z2157 u46 46),Z5829,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3033 57),Z6926,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4424,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),Z5280,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z6168,Z2330,Z2330⟩,⟨Z3386,(R Z7123 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z647,Z4698,Z647,Z647⟩,⟨(R u1 Z1675 1),Z5506,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6492,Z2632,Z2632⟩,⟨Z3647,(R Z7338 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z7645 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5052 u117 117),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5666,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2888,Z6835,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4330,(R Z7802 u99 99),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5187 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z5926 u99 99),Z2198,Z2198⟩,⟨Z3117,(R Z6972 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z515 u12 12),Z4458,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,(R Z5418 u93 93),Z1427,Z1427⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6248,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3446,(R Z7183 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z678 u46 46),(R Z4913 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1741,(R Z5529 u93 93),Z1741,Z1741⟩,⟨(R Z2665 u99 99),(R (R Z6561 u28 28) u52 52),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3712,(R Z7383 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R Z7685 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z5093 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z5756,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),(R Z6869 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4364,(R (R Z7826 u99 99) u104 104),(R u7 Z344 7)⟩,⟨Z1200,(R Z5226 u93 93),Z1200,Z1200⟩,⟨(R u48 Z2243 48),(R Z6012 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7000 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4570,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1515 62),(R Z5439 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u48 Z2463 48),Z6308,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3509,(R (R Z7250 u28 28) u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),Z4953,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,(R (R Z5562 u93 93) u117 117),Z1782,Z1782⟩,⟨Z2722,(R Z6653 u104 104),Z2722,Z2722⟩,⟨Z3763,(R (R Z7446 u28 28) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4142 u84 84),(R Z7728 u52 52),(R Z190 u84 84)⟩,⟨(R Z1070 u93 93),(R Z5117 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z5786,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4399 u93 93),(R (R Z7846 u52 52) u104 104),(R u65 Z418 65)⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨(R u76 Z2283 76),Z6080,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3335,Z7031,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z595 76),Z4630,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1609 31),(R Z5477 u117 117),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u121 Z2547 121),(R Z6424 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R (R Z7285 u52 52) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z758,(R (R Z4975 u93 93) u117 117),Z758,Z758⟩,⟨(R Z1839 u52 52),Z5593,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2783 62),(R Z6712 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3820,(R Z7480 u104 104),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7485,(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z4982,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5609,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6727,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4172 u84 84),(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5124 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4405 u93 93) u117 117),(R Z7852 u52 52),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5255,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2306,Z6100,Z2306,Z2306⟩,⟨Z3355,Z7049,Z3355,Z3355⟩⟩,⟨⟨Z606,Z4674,Z606,Z606⟩,⟨Z1651,(R Z5484 u117 117),Z1651,Z1651⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6444 u52 52),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3610,Z7291,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7595 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5019,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5630,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2848,Z6785,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z306 7),Z4243,(R (R (R Z7761 u28 28) u52 52) u104 104),(R u7 Z306 7)⟩,⟨(R u82 Z1121 82),(R Z5163 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2173,(R Z5858 u117 117),Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z6936 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4435,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,(R Z5288 u117 117),Z1387,Z1387⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨Z3415,(R Z7145 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5515 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z6513 u104 104),Z2640,Z2640⟩,⟨Z3665,(R Z7356 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R Z7651 u28 28),(R u65 Z62 65)⟩,⟨Z919,(R Z5063 u84 84),Z919,Z919⟩,⟨(R u7 Z1981 7),(R Z5676 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2909,(R Z6844 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u71 Z333 71),Z4347,Z7812,(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5210,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨(R Z3123 u122 122),(R Z6982 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4474,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),(R Z5425 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2413 63),Z6272,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3458,(R Z7197 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4923 u93 93),Z689,Z689⟩,⟨Z1758,(R Z5546 u93 93),Z1758,Z1758⟩,⟨Z2698,Z6608,Z2698,Z2698⟩,⟨Z3733,Z7392,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u117 117),(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5102 u84 84) u93 93),Z976,Z976⟩,⟨(R u48 (R u38 Z2041 38) 48),Z5763,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R u57 Z2945 57),(R Z6879 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4375 u93 93),(R (R Z7832 u52 52) u99 99),(R u71 Z366 71)⟩,⟨Z1207,(R Z5232 u93 93),Z1207,Z1207⟩,⟨Z2250,Z6036,Z2250,Z2250⟩,⟨(R u126 Z3301 126),(R (R Z7017 u99 99) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4583,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5448,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6329 u104 104),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3522,(R Z7256 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),Z4960,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5575 u93 93),Z1818,Z1818⟩,⟨Z2738,Z6672,Z2738,Z2738⟩,⟨Z3782,(R Z7452 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),Z4988,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5614,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2825,(R Z6743 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4182 u84 84),(R Z7747 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,(R Z5132 u84 84),Z1084,Z1084⟩,⟨(R u121 Z2123 121),(R Z5812 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),(R Z6910 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4412 u93 93),Z440,Z440⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5271,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6120,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩,⟨⟨Z620,Z4683,Z620,Z620⟩,⟨(R (R Z1655 u94 94) u95 95),Z5496,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u82 Z2590 82),Z6464,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3616,(R Z7300 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7623 u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5033,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1928 38),(R Z5643 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6810,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4314 u93 93),(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5169 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),(R Z5869 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6941 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4447,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1391,Z5300,Z1391,Z1391⟩,⟨Z2347,(R Z6216 u104 104),Z2347,Z2347⟩,⟨Z3425,(R (R Z7156 u52 52) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z658,Z4722,Z658,Z658⟩,⟨Z1720,(R Z5519 u93 93),Z1720,Z1720⟩,⟨Z2648,(R Z6528 u52 52),Z2648,Z2648⟩,⟨Z3674,(R (R Z7360 u28 28) u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R (R Z7671 u52 52) u99 99),(R u65 Z66 65)⟩,⟨Z932,(R Z5068 u84 84),Z932,Z932⟩,⟨(R u7 Z1990 7),(R Z5698 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2922,(R Z6858 u104 104),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z337 7),(R Z4353 u117 117),(R Z7819 u99 99),(R u7 Z337 7)⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨(R Z2236 u99 99),Z5980,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨(R u31 Z1458 31),(R Z5429 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2449 u112 112),Z6281,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z699 u94 94),Z4929,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,(R Z5551 u93 93),Z1762,Z1762⟩,⟨Z2706,(R Z6632 u99 99),Z2706,Z2706⟩,⟨Z3739,(R Z7413 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),(R Z7714 u99 99),Z160⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5107 u84 84) u93 93),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z5776,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u121 Z2954 121),Z6886,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4384 u93 93),Z7837,(R u1 Z389 1)⟩,⟨Z1224,Z5238,Z1224,Z1224⟩,⟨(R u48 Z2259 48),Z6052,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,(R Z7022 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z588 76),Z4602,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5465,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u57 Z2515 57),(R Z6344 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R Z7274 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R Z4966 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R (R Z5581 u93 93) u117 117),Z1823,Z1823⟩,⟨(R Z2744 u61 61),(R (R Z6684 u52 52) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,Z7467,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7583 u104 104),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),Z4994,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u38 Z1877 38),Z5620,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2829,Z6756,Z2829,Z2829⟩⟩,⟨⟨Z268,(R Z4200 u93 93),(R (R (R Z7752 u28 28) u52 52) u99 99),Z268⟩,⟨(R Z1101 u18 18),(R Z5148 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2131,Z5825,Z2131,Z2131⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6920,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4421,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u31 Z1352 31),Z5275,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2321 u61 61),Z6148,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u122 122),Z6480,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,(R Z7322 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R Z7628 u52 52),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5044,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u38 Z1937 38),(R Z5648 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6829 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4319,(R (R Z7798 u99 99) u104 104),(R u71 Z325 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5181 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2189,Z5902,Z2189,Z2189⟩,⟨Z3105,(R Z6964 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z506,(R Z4454 u117 117),Z506,Z506⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5307 u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6232,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3441,(R Z7172 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z669,(R Z4909 u84 84),Z669,Z669⟩,⟨(R u38 Z1729 38),(R Z5526 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2662 u99 99),(R Z6553 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3707,(R (R Z7378 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u93 93),(R (R Z7680 u52 52) u104 104),(R u65 Z70 65)⟩,⟨Z942,(R (R Z5088 u84 84) u93 93),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5703 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2928 u104 104),(R (R Z6864 u99 99) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z341 7),Z4360,(R (R Z7823 u99 99) u104 104),(R u7 Z341 7)⟩,⟨Z1193,(R Z5222 u93 93),Z1193,Z1193⟩,⟨(R Z2240 u99 99),Z6000,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3201 126),(R Z6997 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4556,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1504 62),Z5435,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2453 u127 127),Z6300,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3503,Z7245,Z3503,Z3503⟩⟩,⟨⟨(R Z704 u94 94),Z4934,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1770,(R Z5557 u93 93),Z1770,Z1770⟩,⟨(R Z2716 u84 84),(R Z6644 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3759,(R Z7437 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4136 u84 84) u93 93),(R Z7723 u104 104),(R Z166 u12 12)⟩,⟨Z1046,(R (R Z5112 u84 84) u93 93),Z1046,Z1046⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4390 u93 93),(R Z7843 u104 104),(R u1 Z404 1)⟩,⟨(R Z1231 u84 84),(R Z5243 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2277 76),(R Z6061 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3324,(R Z7028 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z592 76),Z4615,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5471,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u121 Z2535 121),(R Z6409 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7281 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R Z4971 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨(R u62 Z2777 62),Z6700,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R Z7474 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5012,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u63 Z2836 63),(R Z6769 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4206,(R Z7756 u28 28),(R Z297 u102 102)⟩,⟨(R u82 Z1108 82),(R Z5154 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2159 u46 46),(R Z5832 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3034 57),(R Z6927 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4429,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1369,Z5282,Z1369,Z1369⟩,⟨Z2332,Z6172,Z2332,Z2332⟩,⟨Z3388,(R Z7126 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),Z4699,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5509 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,(R Z6493 u28 28),Z2633,Z2633⟩,⟨Z3649,Z7340,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7647 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5054,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5668 u117 117),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6840 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R Z7803 u104 104),(R u71 Z329 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5188 u84 84) u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2204,Z5930,Z2204,Z2204⟩,⟨(R Z3118 u122 122),(R Z6975 u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4459,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5419 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2406 48),Z6252,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3447,Z7184,Z3447,Z3447⟩⟩,⟨⟨Z679,(R Z4915 u84 84),Z679,Z679⟩,⟨Z1746,(R Z5530 u93 93),Z1746,Z1746⟩,⟨Z2693,(R (R Z6564 u28 28) u52 52),Z2693,Z2693⟩,⟨Z3713,Z7384,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R (R Z7690 u28 28) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z5094 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5757 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R Z6874 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4370 u93 93),(R (R Z7828 u52 52) u99 99),(R u71 Z361 71)⟩,⟨Z1201,(R Z5227 u93 93),Z1201,Z1201⟩,⟨Z2244,Z6020,Z2244,Z2244⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7009 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u76 Z580 76),Z4571,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 Z1516 62),Z5440,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u48 Z2472 48),(R Z6312 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3512,(R (R Z7252 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4954,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1787,(R Z5563 u93 93),Z1787,Z1787⟩,⟨Z2723,(R Z6656 u104 104),Z2723,Z2723⟩,⟨Z3775,(R (R Z7448 u28 28) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z194,(R Z4150 u84 84),Z7729,Z194⟩,⟨(R Z1072 u117 117),(R Z5118 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2093 57),Z5794,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),(R Z6896 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4400 u93 93),(R Z7847 u104 104),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5249,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R Z6081 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3337,(R Z7032 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z596 76),Z4631,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1614 31),Z5478,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7286 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z761,(R Z4976 u93 93),Z761,Z761⟩,⟨Z1858,(R Z5594 u117 117),Z1858,Z1858⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6713,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3821,(R (R Z7481 u52 52) u104 104),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z7487,(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z4983,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5611,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u126 Z2809 126),(R Z6738 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7744 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,(R Z5125 u84 84),Z1078,Z1078⟩,⟨(R u121 Z2117 121),(R Z5807 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4407 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z6104,Z2308,Z2308⟩,⟨Z3357,(R Z7058 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z609,Z4675,Z609,Z609⟩,⟨Z1652,Z5485,Z1652,Z1652⟩,⟨(R (R Z2583 u18 18) u52 52),Z6448,(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,⟨Z3611,(R Z7292 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7596 u28 28),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5030,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1923 u117 117),(R Z5639 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2857,(R Z6786 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z317 7),Z4244,(R (R Z7762 u28 28) u104 104),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z5166 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z5860,Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6938,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4439,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1388 u95 95),Z5289,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,(R Z6208 u99 99),Z2344,Z2344⟩,⟨Z3417,(R Z7147 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z654,(R Z4712 u117 117),Z654,Z654⟩,⟨(R Z1706 u99 99),(R Z5516 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2643,(R Z6516 u104 104),Z2643,Z2643⟩,⟨Z3670,(R (R Z7357 u28 28) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3918 u93 93),Z7663,(R u65 Z63 65)⟩,⟨Z922,(R Z5064 u84 84),Z922,Z922⟩,⟨(R u7 Z1984 7),Z5677,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,(R Z6845 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z334,Z4348,(R Z7813 u52 52),Z334⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2215,Z5964,Z2215,Z2215⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6985 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4478,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u31 Z1448 31),(R Z5426 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u63 Z2420 63),(R Z6273 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3469,Z7198,Z3469,Z3469⟩⟩,⟨⟨Z691,Z4924,Z691,Z691⟩,⟨(R Z1759 u102 102),(R (R Z5547 u93 93) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3735,(R Z7393 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R Z7696 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5103 u84 84) u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2042 38),Z5765,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2946 57),(R Z6881 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4376 u93 93),(R Z7833 u104 104),(R u71 Z368 71)⟩,⟨Z1212,(R Z5233 u93 93),Z1212,Z1212⟩,⟨(R u48 Z2253 48),Z6040,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3303 126),(R Z7018 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4584,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5450 u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2507,(R Z6332 u104 104),Z2507,Z2507⟩,⟨Z3524,(R Z7267 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4961,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1819,(R (R Z5577 u93 93) u117 117),Z1819,Z1819⟩,⟨(R Z2740 u61 61),(R Z6676 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3783,(R Z7461 u99 99),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7576 u52 52),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),Z4989,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2826,Z6744,Z2826,Z2826⟩⟩,⟨⟨Z247,Z4195,(R (R (R Z7749 u28 28) u99 99) u104 104),Z247⟩,⟨Z1086,(R Z5133 u84 84),Z1086,Z1086⟩,⟨(R u121 Z2125 121),Z5814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z6911,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z447,(R Z4414 u93 93),Z447,Z447⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5272,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6124,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z621,Z4684,Z621,Z621⟩,⟨(R (R Z1656 u94 94) u95 95),Z5497,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u82 Z2599 82),(R Z6468 u99 99),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3618,Z7303,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R Z7624 u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5034,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1931 38),Z5644,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2874 u117 117),(R Z6813 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4315 u93 93),(R (R Z7766 u28 28) u52 52),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5170 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2186 u122 122),Z5874,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6942,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4450,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1392 u95 95),Z5301,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2380 126),Z6220,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7163 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z660,Z4723,Z660,Z660⟩,⟨(R u38 Z1723 38),(R Z5522 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,⟨Z3675,(R Z7361 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4064,Z7674,(R u82 (R u65 Z67 65) 82)⟩,⟨Z938,(R (R Z5069 u84 84) u117 117),Z938,Z938⟩,⟨(R u7 Z1992 7),Z5699,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u104 104),Z6859,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4355 u117 117),(R Z7820 u99 99),(R u7 Z338 7)⟩,⟨Z1187,(R Z5218 u117 117),Z1187,Z1187⟩,⟨(R Z2237 u99 99),Z5984,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3195 126),(R (R Z6994 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4502,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1459 31),Z5431,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6284,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3498,(R Z7236 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z701 u94 94),Z4931,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1763 u102 102),(R Z5553 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2709,(R (R Z6633 u99 99) u104 104),Z2709,Z2709⟩,⟨Z3741,(R Z7416 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4130 u84 84),(R Z7715 u99 99),(R Z162 u12 12)⟩,⟨Z1023,(R (R Z5109 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u48 Z2047 48),Z5777,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4386 u93 93),(R Z7838 u52 52),(R u1 Z392 1)⟩,⟨Z1228,Z5239,Z1228,Z1228⟩,⟨Z2270,Z6056,Z2270,Z2270⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z589 76),Z4603,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5468,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u57 Z2516 57),Z6348,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3534,(R (R Z7276 u52 52) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),(R Z4967 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R (R Z5582 u93 93) u117 117),Z1825,Z1825⟩,⟨(R Z2745 u61 61),(R Z6685 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3789,(R Z7470 u99 99),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z7587,(R u1 Z17 1)⟩,⟨Z811,(R Z4998 u117 117),Z811,Z811⟩,⟨(R u38 Z1879 38),(R Z5621 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2830 63),(R Z6759 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z294,Z4201,(R (R Z7753 u28 28) u99 99),Z294⟩,⟨(R Z1102 u18 18),(R Z5149 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6922 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4422,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u31 Z1358 31),Z5277,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2323,(R Z6152 u104 104),Z2323,Z2323⟩,⟨Z3384,Z7114,Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4695 u117 117),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z5503 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3644,(R Z7333 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7630 u52 52),(R u65 Z34 65)⟩,⟨(R u82 Z897 82),Z5045,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u38 Z1943 38),Z5650,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4320,(R Z7799 u99 99),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5184 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5906,Z2194,Z2194⟩,⟨Z3114,Z6965,Z3114,Z3114⟩⟩,⟨⟨Z512,(R Z4455 u117 117),Z512,Z512⟩,⟨(R u90 Z1424 90),(R Z5308 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,⟨Z3443,Z7173,Z3443,Z3443⟩⟩,⟨⟨(R Z676 u46 46),(R Z4911 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u38 Z1730 38),(R Z5527 u93 93),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2663 u99 99),(R Z6556 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3708,(R (R Z7381 u52 52) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4071,(R Z7683 u52 52),(R u82 (R u65 Z71 65) 82)⟩,⟨Z943,(R Z5089 u84 84),Z943,Z943⟩,⟨(R u7 Z1997 7),Z5705,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u104 104),(R Z6865 u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R (R Z7824 u99 99) u104 104),(R u7 Z342 7)⟩,⟨Z1195,(R Z5223 u93 93),Z1195,Z1195⟩,⟨(R Z2241 u99 99),(R Z6004 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3202 126),(R Z6998 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4559,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1509 62),Z5437,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2459 48),Z6304,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3505,(R Z7246 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1773,(R Z5560 u93 93),Z1773,Z1773⟩,⟨(R Z2717 u84 84),(R (R Z6648 u52 52) u99 99),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3760,Z7440,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4138 u84 84),(R (R Z7725 u52 52) u104 104),(R u76 Z178 76)⟩,⟨Z1047,(R (R Z5113 u84 84) u93 93),Z1047,Z1047⟩,⟨(R u57 Z2086 57),(R Z5783 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z6893,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4391 u93 93),(R (R Z7844 u52 52) u104 104),(R u1 Z405 1)⟩,⟨(R Z1233 u84 84),Z5244,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2278 76),Z6072,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,(R (R Z7029 u52 52) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z593 76),Z4616,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1574 31),Z5473,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2541 121),(R Z6412 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7283 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z749 71),(R Z4973 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5590,Z1833,Z1833⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6704 u52 52),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3806,Z7475,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7592 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z5013,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,Z5627,Z1908,Z1908⟩,⟨Z2837,(R Z6774 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z298 u102 102),Z4214,(R (R Z7757 u28 28) u52 52),(R Z298 u102 102)⟩,⟨Z1112,(R Z5155 u84 84),Z1112,Z1112⟩,⟨(R Z2161 u46 46),Z5835,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),Z6928,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4431,Z473,Z473⟩,⟨Z1375,Z5283,Z1375,Z1375⟩,⟨Z2334,Z6176,Z2334,Z2334⟩,⟨Z3390,(R (R Z7130 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),Z4700,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),(R Z6496 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R Z7341 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R Z7648 u28 28),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5059 u84 84) u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5669,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4334,(R Z7808 u104 104),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5190 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z5934 u104 104),Z2207,Z2207⟩,⟨(R Z3119 u122 122),Z6976,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5421 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6256 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3452,(R Z7186 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z680,(R Z4918 u84 84),Z680,Z680⟩,⟨Z1752,(R Z5542 u93 93),Z1752,Z1752⟩,⟨Z2694,(R Z6565 u28 28),Z2694,Z2694⟩,⟨Z3716,(R Z7388 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z5096 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5758,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z2937 57),(R Z6875 u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4371 u93 93),(R Z7829 u99 99),(R u71 Z362 71)⟩,⟨Z1203,(R Z5229 u93 93),Z1203,Z1203⟩,⟨Z2245,(R Z6024 u52 52),Z2245,Z2245⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7011 u104 104),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4576 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1520 62),Z5441,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6320,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3517,(R Z7253 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5564 u93 93),Z1788,Z1788⟩,⟨Z2729,Z6660,Z2729,Z2729⟩,⟨Z3776,(R Z7449 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4154 u84 84),(R Z7732 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5119 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4402 u93 93),(R (R Z7848 u52 52) u104 104),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5250,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2288 76),(R Z6084 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z597 76),(R Z4636 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5479,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6432 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3606,Z7287,Z3606,Z3606⟩⟩,⟨⟨(R u48 Z762 48),(R Z4977 u93 93),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1859,Z5595,Z1859,Z1859⟩,⟨(R u62 Z2787 62),Z6715,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3823,(R Z7482 u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R Z7488 u52 52),(R u1 Z7 1)⟩,⟨Z787,Z4985,Z787,Z787⟩,⟨(R (R Z1867 u99 99) u104 104),Z5612,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u126 Z2813 126),Z6740,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4178 u84 84),(R Z7745 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5128 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5808,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4408 u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5268,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3359,(R Z7063 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z615,(R Z4679 u117 117),Z615,Z615⟩,⟨(R (R Z1653 u94 94) u95 95),Z5486,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6452,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3613,Z7295,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R Z7607 u104 104),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5031,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u38 Z1925 38),Z5640,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2858,(R Z6788 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R Z7763 u28 28),(R u71 Z318 71)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨Z2180,(R Z5864 u117 117),Z2180,Z2180⟩,⟨(R u121 Z3060 121),(R Z6939 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4440,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1389 u95 95),Z5290,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3422,(R (R Z7153 u99 99) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z655,(R Z4715 u117 117),Z655,Z655⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2644,Z6520,Z2644,Z2644⟩,⟨Z3671,(R Z7358 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3927,(R (R Z7668 u99 99) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z926,(R Z5065 u84 84),Z926,Z926⟩,⟨(R u7 Z1986 7),Z5678,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2913,(R (R Z6846 u28 28) u52 52),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z335 7),Z4350,Z7814,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5213,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R u62 Z3190 62),(R Z6987 u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4490,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u31 Z1449 31),(R (R Z5427 u93 93) u117 117),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2438,(R Z6276 u104 104),Z2438,Z2438⟩,⟨Z3470,Z7199,Z3470,Z3470⟩⟩,⟨⟨Z693,Z4925,Z693,Z693⟩,⟨(R Z1760 u102 102),(R Z5548 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2703,Z6620,Z2703,Z2703⟩,⟨Z3737,Z7394,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4115,(R Z7707 u104 104),Z141⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5105 u84 84) u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2043 38),Z5766,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4382 u93 93),(R Z7834 u104 104),(R Z386 u104 104)⟩,⟨Z1217,Z5235,Z1217,Z1217⟩,⟨(R u48 Z2254 48),Z6041,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3305 126),(R (R Z7020 u52 52) u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4590,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5451,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u57 Z2509 57),Z6336,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z7270 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),(R Z4962 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5578 u93 93),Z1820,Z1820⟩,⟨(R Z2741 u61 61),(R Z6677 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3784,Z7462,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨Z798,Z4992,Z798,Z798⟩,⟨(R u38 Z1873 38),Z5617,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2827 63),(R Z6746 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4196,(R (R Z7750 u28 28) u99 99),(R u38 Z262 38)⟩,⟨(R Z1098 u18 18),(R Z5135 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z6912 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4415 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5273 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6128,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,(R Z7077 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z623,Z4686,Z623,Z623⟩,⟨(R Z1658 u94 94),(R Z5499 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u82 Z2602 82),Z6472,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3619,Z7304,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R (R Z7625 u52 52) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1934 38),Z5645,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6814,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u93 93),(R Z7767 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5178 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z5878,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6945,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4451,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1393 u95 95),(R Z5303 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2384 126),Z6224,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,(R (R Z7165 u52 52) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4904 u84 84),Z663,Z663⟩,⟨(R u38 Z1724 38),(R Z5523 u93 93),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2660 u99 99),(R Z6548 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3677,(R Z7372 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4066 u93 93),(R Z7676 u52 52),(R u65 Z68 65)⟩,⟨Z940,(R Z5070 u84 84),Z940,Z940⟩,⟨(R u7 Z1993 7),Z5700,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2926,(R Z6861 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z339 7),(R Z4356 u117 117),(R (R Z7821 u52 52) u99 99),(R u7 Z339 7)⟩,⟨Z1189,Z5219,Z1189,Z1189⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨(R u126 Z3197 126),(R Z6995 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4506,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1461 31),Z5433,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6288 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3500,(R Z7238 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z702 u94 94),Z4932,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1764 u102 102),(R Z5554 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2714 u84 84),(R (R Z6636 u99 99) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3756,(R Z7434 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4132 u84 84),(R (R Z7716 u52 52) u99 99),(R Z163 u12 12)⟩,⟨Z1032,(R (R Z5110 u84 84) u93 93),Z1032,Z1032⟩,⟨(R u48 Z2048 48),(R Z5779 u117 117),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u93 93),Z7839,(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5241,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2272 76),Z6057,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z590 76),Z4610,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5469 u117 117),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z7278 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R Z4969 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z5584 u93 93),Z1827,Z1827⟩,⟨Z2772,(R Z6688 u104 104),Z2772,Z2772⟩,⟨Z3801,(R (R Z7472 u52 52) u99 99),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4999,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z5622,Z1885,Z1885⟩,⟨(R u63 Z2833 63),Z6760,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4202,(R (R Z7754 u28 28) u104 104),(R Z295 u102 102)⟩,⟨(R u82 Z1103 82),(R Z5151 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2151,(R Z5828 u117 117),Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R Z6925 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4423,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1359 31),Z5279,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2325,Z6160,Z2325,Z2325⟩,⟨Z3385,(R Z7116 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),(R Z4696 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),(R Z5504 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R Z6488 u52 52),Z2630,Z2630⟩,⟨Z3645,Z7337,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7633 u28 28),Z35⟩,⟨(R u90 (R u82 Z899 82) 90),Z5049,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R u38 Z1945 38) u46 46),Z5663,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2882,(R Z6834 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z327 71),Z4322,(R (R Z7801 u52 52) u99 99),(R u71 Z327 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5185 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2196,Z5922,Z2196,Z2196⟩,⟨Z3115,(R Z6966 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R Z514 u12 12),(R Z4456 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),Z5310,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2402 48),Z6244,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,(R Z7178 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u46 46),(R Z4912 u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1740,(R (R Z5528 u93 93) u117 117),Z1740,Z1740⟩,⟨(R Z2664 u99 99),(R Z6560 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3710,(R Z7382 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4074,Z7684,Z88⟩,⟨Z958,(R Z5090 u84 84),Z958,Z958⟩,⟨(R u71 Z2018 71),Z5755,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2930 u104 104),(R (R Z6867 u52 52) u99 99),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u7 Z343 7),Z4363,(R (R (R Z7825 u52 52) u99 99) u104 104),(R u7 Z343 7)⟩,⟨Z1197,(R Z5225 u93 93),Z1197,Z1197⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4566,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 Z1510 62),Z5438,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2461 48),Z6305,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,(R Z7249 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z4952 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z5561 u93 93),Z1779,Z1779⟩,⟨(R Z2718 u84 84),(R Z6652 u99 99),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3762,Z7443,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4139 u84 84),Z7727,(R u76 Z185 76)⟩,⟨Z1049,(R Z5115 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z5784 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z6894 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),(R Z7845 u104 104),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),Z5245,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2282,(R Z6076 u99 99),Z2282,Z2282⟩,⟨Z3328,(R Z7030 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z594 76),Z4627,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7284 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u95 95),(R Z4974 u93 93),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1836,Z5592,Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,(R Z7479 u104 104),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z830 1),Z5016,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5628 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u63 Z2839 63),Z6775,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4235,(R (R Z7759 u28 28) u104 104),(R u7 Z302 7)⟩,⟨(R u82 Z1114 82),(R Z5159 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2162 u46 46),Z5855,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3047 121),Z6929,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4432,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨Z3412,(R (R Z7132 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z651 u93 93),Z4702,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5512 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),(R Z6508 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,Z7342,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7649 u28 28),(R u1 Z40 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5060 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5670,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z2902 u64 64),(R Z6842 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4336,(R (R Z7810 u52 52) u104 104),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5208 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z5942,Z2209,Z2209⟩,⟨(R Z3120 u122 122),Z6978,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4463,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1433 90),(R Z5422 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u48 Z2408 48),Z6264,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7192 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z683,(R Z4919 u84 84),Z683,Z683⟩,⟨Z1753,(R Z5543 u93 93),Z1753,Z1753⟩,⟨Z2695,(R Z6568 u28 28),Z2695,Z2695⟩,⟨Z3719,(R Z7389 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R Z7693 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z5099 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2036,Z5759,Z2036,Z2036⟩,⟨(R u57 Z2939 57),(R (R Z6876 u52 52) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4372 u93 93),(R (R Z7830 u52 52) u99 99),(R u71 Z363 71)⟩,⟨Z1205,(R Z5230 u93 93),Z1205,Z1205⟩,⟨(R u48 Z2247 48),Z6028,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7012,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4578,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u31 Z1554 31),Z5444,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6324 u99 99),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3519,(R Z7254 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4957,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5573 u93 93) u117 117),Z1790,Z1790⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,⟨Z3778,(R Z7450 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5121 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R Z5803 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6898,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4403 u93 93),Z7850,(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5252,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2289 u112 112),Z6088,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3352,(R Z7036 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z598 76),Z4643,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1649,Z5482,Z1649,Z1649⟩,⟨Z2560,Z6436,Z2560,Z2560⟩,⟨Z3608,(R Z7288 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u48 Z773 48),Z4979,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6723,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3824,Z7483,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37436 ok37436)
