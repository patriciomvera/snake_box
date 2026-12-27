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
private def s26072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857688062918700) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 981879282807029804) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731143) (lf 6272568601973985820684) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8191327254005001420868) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 15906250925) (lf 8043744286519220420662) (lf 15906250925) (lf 15906250925)) (node (lf 48934106603593) (lf 972854491232206860) (lf 48934106603593) (lf 48934106603593)) (lf 3227913)) (node (node (lf 14161191059) (lf 981870486713860124) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8486484164185122619456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520355442720) (lf 8781370839695903424538) (lf 193520355442720) (lf 193520355442720)) (lf 3440955)) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 828743704423596040) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040878251) (lf 999900283486847014) (lf 16040878251) (lf 16040878251)) (lf 3252619))) (node (node (node (lf 1597573) (lf 1026920777309929479) (lf 1597573) (lf 1597573)) (node (lf 1417349) (lf 7896161321232462676012) (lf 1417349) (lf 1417349)) (node (lf 5704933395) (lf 7231844329804901122060) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 127557845057616) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907479523466) (lf 1026937272601968724) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468655) (lf 981890277923356730) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 1044926382947483668) (lf 16711885013) (lf 16711885013)) (lf 3195157)) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 8412697198885266473044) (lf 4362575931) (lf 4362575931)) (node (lf 1859779) (lf 882790194729222170) (lf 1859779) (lf 1859779)) (lf 3244363)) (node (node (lf 15944730714125) (lf 131948912001064) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 828753600028393480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 93463857643562) (lf 1941733) (lf 1941733)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 116557292929082) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 8855464070661142249516) (lf 100617059360931) (lf 100617059360931)) (node (lf 12544308436063486623764) (lf 765688907164893196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141303956185273)) (node (node (lf 1433735) (lf 1080981565829988363) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1080980466318344250) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 720658408449245206) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 12282159251) (lf 7822284264148849655836) (lf 12282159251) (lf 12282159251)) (node (lf 4362477601) (lf 8486529214475047567450) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012120989734) (lf 7231916398394055458848) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359067)) (node (node (lf 720662262378037388) (lf 981901273039798312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127557845983428) (lf 127555697967112) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040911055) (lf 8781623053369664536624) (lf 16040911055) (lf 16040911055)) (lf 864776894657298443))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 7896071254737473241142) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 65426780905495) (lf 127555697999884) (lf 65426780905495) (lf 65426780905495)) (lf 210014640652382)) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 7896107289032050409536) (lf 1515699) (lf 1515699)) (node (lf 778271) (lf 1044942875756363798) (lf 778271) (lf 778271)) (lf 3457321)) (node (node (lf 10805747849) (lf 8486484144393913319452) (lf 10805747849) (lf 10805747849)) (node (lf 14161584323) (lf 101166210785318) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 999887084515360800) (lf 136905372803303) (lf 136905372803303)) (lf 3506533)) (node (node (lf 10805829787) (lf 1080990361923141672) (lf 10805829787) (lf 10805829787)) (node (lf 7315480589) (lf 5534689831825006821388) (lf 7315480589) (lf 7315480589)) (node (lf 9445818464107210014896) (lf 15570763856) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 116557292929064)))) (node (node (node (node (lf 155655) (lf 1116987273641295883) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 8191029985643268849676) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1071967769371164742) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 963880280480464968) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8412697182392592056374) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 8191327223218675843084) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 12013756563) (lf 774704901707366428) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 9150620994035402981440) (lf 1515703) (lf 1515703)) (node (lf 6913040483) (lf 7969759136447480545306) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 120407194837147) (lf 864791188308672552) (lf 120407194837147) (lf 120407194837147)) (node (lf 954873085387358340) (lf 7969660047360073564168) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857723248810) (lf 91264834388006) (lf 130857723248810) (lf 130857723248810)) (lf 3449251))) (node (node (node (lf 1204363) (lf 1035927979182309430) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 7969714092754625363980) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 1071984269562069086) (lf 16577781975) (lf 16577781975))) (node (node (lf 647185) (lf 1080980466318344203) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1116998268757737530) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 882786895523250196) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 1220741) (lf 8486322014807327686684) (lf 1220741) (lf 1220741)) (node (lf 4362575901) (lf 8486529211176512684116) (lf 4362575901) (lf 4362575901)) (node (lf 1603345246266892386) (lf 1071941381092065306) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3440973)) (node (node (lf 33537050976269) (lf 963875879145439272) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 1044926382142177288) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 101166881570864) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 1122437) (lf 117653516009483) (lf 1122437) (lf 1122437)) (node (lf 1035927981061849222) (lf 9150666019036560490540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307415701) (lf 8781415867995595816972) (lf 119311307415701) (lf 119311307415701)) (lf 1153058410315186360)) (node (node (lf 1695919) (lf 1117010364661170262) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880044) (lf 1080981565829988410) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999920078253801626) (lf 1044923084546768918) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785)) (node (node (lf 118209782145171) (lf 8486367050803601473564) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197695649) (lf 9150666044325327929434) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 8781442900588476366880) (lf 131407277777063) (lf 131407277777063)) (lf 3539291)) (node (node (lf 990879889489035404) (lf 981902372551442472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127557845983368) (lf 1044942874816839688) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129856716849) (lf 999906881764573252) (lf 62129856716849) (lf 62129856716849)) (lf 963856091224653852))) (node (node (node (lf 1122313) (lf 954868683447631936) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8855301946572114755638) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 8191237151226128269324) (lf 119311441748119) (lf 119311441748119)) (lf 141303889133760)) (node (node (lf 10805715081) (lf 1117019160485757030) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 122610245099679) (lf 972859988790345750) (lf 122610245099679) (lf 122610245099679)) (lf 3309867)) (node (node (lf 14564139157) (lf 9150611967044938924060) (lf 14564139157) (lf 14564139157)) (node (lf 1017928978064244931) (lf 130854232694894) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 132506789388489) (lf 1044953871543894048) (lf 132506789388489) (lf 132506789388489)) (lf 3457383)) (node (node (lf 14966579355) (lf 7084369473998944649260) (lf 14966579355) (lf 14966579355)) (node (lf 1495254455284219972) (lf 6272559594774731063308) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1153054011597586608) (lf 1071975470918910040) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 126452897726504)))) (node (node (node (node (lf 286739) (lf 864791193073483830) (lf 286739) (lf 286739)) (node (lf 1859747) (lf 8043645201829859950636) (lf 1859747) (lf 1859747)) (node (lf 5436416017) (lf 828747003226963980) (lf 5436416017) (lf 5436416017)) (node (lf 991351) (lf 130849266335814) (lf 991351) (lf 991351))) (node (node (lf 1946263557) (lf 1035937872303685643) (lf 1946263557) (lf 1946263557)) (node (lf 3154468903) (lf 8486529194683838267446) (lf 3154468903) (lf 3154468903)) (node (lf 8120901705) (lf 1071984264059142156) (lf 8120901705) (lf 8120901705)) (lf 3293453)) (node (node (lf 46731190509587) (lf 8043555121041219354652) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 8043744296414825070664) (lf 16711622839) (lf 16711622839)) (node (lf 6913024035) (lf 828759098794573850) (lf 6913024035) (lf 6913024035)) (lf 3522881)) (node (node (lf 8043492070650799079562) (lf 1116992771199516712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276696404100) (lf 1044917586049024008) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941613) (lf 127554489548838) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1116992771199516683) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 8486466138791496826924) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430134467) (lf 747674508655378444) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 1187975) (lf 1117009265149542484) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 1026930672914726970) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558295504352788506) (lf 127553281507348) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 14295474325) (lf 900805692213379100) (lf 14295474325) (lf 14295474325)) (node (lf 532527) (lf 9150621005030519259220) (lf 532527) (lf 532527)) (node (lf 15369789637) (lf 127553684242458) (lf 15369789637) (lf 15369789637)) (lf 3375445)) (node (node (lf 88521223397525) (lf 1116998268757737512) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 792708305905909768) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584210991) (lf 882802288686039088) (lf 7584210991) (lf 7584210991)) (lf 109960223064075))) (node (node (node (lf 13221601413) (lf 125353654517818) (lf 13221601413) (lf 13221601413)) (node (lf 162730942472230) (lf 963870381587251254) (lf 162730942472230) (lf 162730942472230)) (node (lf 972894631594852500) (lf 8191147079233580695564) (lf 972894631594852500) (lf 972894631594852500)) (lf 958525)) (node (node (lf 2214731789) (lf 1117012562409111563) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1080983764853276730) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832803997) (lf 1044931880639922198) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 12416376981) (lf 8043735265026314502172) (lf 12416376981) (lf 12416376981)) (node (lf 140750441873568) (lf 720652914045222924) (lf 140750441873568) (lf 140750441873568)) (node (lf 9076870068535266394278) (lf 999900283084193824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993)) (node (node (lf 270367) (lf 1117010363385823272) (lf 270367) (lf 270367)) (node (lf 13893198019) (lf 127552476200968) (lf 13893198019) (lf 13893198019)) (node (lf 132507192107241) (lf 122058139484230) (lf 132507192107241) (lf 132507192107241)) (lf 1116978478555529244))) (node (node (node (lf 79791760605864921497911300) (lf 981890277923356683) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 8486403093894271664182) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1108007568621101266) (lf 999876089399001100) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3252619)) (node (node (lf 1204243) (lf 1117024657037197323) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8855392024062220468288) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610177917086) (lf 1044953870872805398) (lf 122610177917086) (lf 122610177917086)) (lf 3457325)) (node (node (lf 14564139145) (lf 819749693805658152) (lf 14564139145) (lf 14564139145)) (node (lf 5704851525) (lf 5460866824533992112136) (lf 5704851525) (lf 5704851525)) (node (lf 1080992019110461640) (lf 828755801064947750) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342703)) (node (node (lf 2214846493) (lf 8043600165833586163756) (lf 2214846493) (lf 2214846493)) (node (lf 1495254455284170764) (lf 666609715362562060) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 974931) (lf 972885277557702724) (lf 974931) (lf 974931)) (lf 136348502523944)))) (node (node (node (node (lf 1106053) (lf 954863185621057590) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 7969687071156861091852) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 130857453862982) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 963886874261880843) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 9150666024534118629430) (lf 7449468967) (lf 7449468967)) (node (lf 14564384969) (lf 7969687075554907602964) (lf 14564384969) (lf 14564384969)) (lf 3260687)) (node (node (lf 1243039678521843716) (lf 9150359765465805717532) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711688377) (lf 9150666034429723279432) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 101165405175834) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 1286173) (lf 117653516009512) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 7231844327605877866504) (lf 56630687883331) (lf 56630687883331)) (node (lf 893029) (lf 101166478917674) (lf 893029) (lf 893029)) (lf 3416479))) (node (node (node (lf 872488965) (lf 105562444922938) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 8486484153190006341676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043744303020015894674) (lf 8191102043237306908684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 206716307144792)) (node (node (lf 1302667) (lf 1026938372113596502) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 963886874261880890) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439179) (lf 5903651740395191353366) (lf 121510733439179) (lf 121510733439179)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 1026906483658801180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 450607) (lf 8855464093750886432854) (lf 450607) (lf 450607)) (node (lf 1062977070778040516) (lf 828753601639006240) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490133)) (node (node (lf 121506572230797) (lf 1035937872303685672) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906181) (lf 101164197134344) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194343) (lf 1071953475719970864) (lf 16175194343) (lf 16175194343)) (lf 819740903416971292))) (node (node (node (lf 1105927) (lf 131950724382778) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1080963973643714614) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 909828289194442764) (lf 52232775721031) (lf 52232775721031)) (lf 2105565)) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1117018059967332410) (lf 1466531) (lf 1466531)) (node (lf 778331) (lf 999900282413105174) (lf 778331) (lf 778331)) (lf 3309863)) (node (node (lf 14563942551) (lf 8043744272225569259548) (lf 14563942551) (lf 14563942551)) (node (lf 4765294659) (lf 82471224475670) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 882793493264105504) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461)) (node (node (lf 6375596059) (lf 1117012562409111592) (lf 6375596059) (lf 6375596059)) (node (lf 5436432453) (lf 127552476282888) (lf 5436432453) (lf 5436432453)) (node (lf 141303419363505) (lf 972888582535184458) (lf 141303419363505) (lf 141303419363505)) (lf 9060171816))) (node (node (node (lf 900799099506311300) (lf 1035933476472012864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 8412670160794827784246) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568621101206) (lf 7969903243938975268876) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3482023)) (node (node (lf 3422740499) (lf 85765799608348) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 8486466149786613104704) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376071201) (lf 720660607472500762) (lf 6376071201) (lf 6376071201)) (lf 3309873)) (node (node (lf 972878684649324680) (lf 954857684640038952) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853827) (lf 7453115184498247565320) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040960227) (lf 101166210400294) (lf 16040960227) (lf 16040960227)) (lf 3457393)) (node (node (lf 10805829789) (lf 9150404810258172526636) (lf 10805829789) (lf 10805829789)) (node (lf 6376005711) (lf 8191020978444014092300) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 7969903274725300846660) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94561892663307))))) (node (node (node (node (node (lf 155653) (lf 1026915282369413164) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 1026915279751823404) (lf 12953329809) (lf 12953329809)) (node (lf 7449862223) (lf 675616914617319436) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8781623064364780814404) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 15906218125) (lf 8412679167994082541622) (lf 15906218125) (lf 15906218125)) (node (lf 66526426882133) (lf 999876089399083020) (lf 66526426882133) (lf 66526426882133)) (lf 3260681)) (node (node (lf 10403111059) (lf 1026906483658653724) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685179542) (lf 8855419045659984740416) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 193520355377184) (lf 828753601236353050) (lf 193520355377184) (lf 193520355377184)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 1080958476085461032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 7231790284410349322248) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040681643) (lf 127555698212902) (lf 16040681643) (lf 16040681643)) (lf 3375481))) (node (node (node (lf 1204359) (lf 1026920777309929483) (lf 1204359) (lf 1204359)) (node (lf 1876141) (lf 8043735273822407524396) (lf 1876141) (lf 1876141)) (node (lf 6107619411) (lf 720652910891106316) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1071975465952673872) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 1035944471588290644) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452199) (lf 1026926274868150330) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 101165002440724) (lf 16711885001) (lf 16711885001)) (lf 3227925)) (node (node (lf 10537312389) (lf 7896026204447548293148) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 8486484175180238897236) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 909811792090808346) (lf 1859747) (lf 1859747)) (lf 3342667)) (node (node (lf 33537051025429) (lf 136347495383080) (lf 33537051025429) (lf 33537051025429)) (node (lf 1646665) (lf 7231871349203642138632) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 127554757902378) (lf 1941677) (lf 1941677)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 116553870163979) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 9150611975841031946284) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544308434414017740820) (lf 7453250294686092181516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141303956054201)) (node (node (lf 1695879) (lf 1080981567642140758) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1117009263874179130) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410684874907) (lf 720658409120333846) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)) (node (node (lf 14429642899) (lf 7896071240443822080028) (lf 14429642899) (lf 14429642899)) (node (lf 1441187618913386528) (lf 8855464095949909688410) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 131407277777123) (lf 792721500045443104) (lf 131407277777123) (lf 131407277777123)) (lf 3391835)) (node (node (lf 990879889489084564) (lf 1026937269984591912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746287240) (lf 882780298453483528) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911023) (lf 107764488126532) (lf 16040911023) (lf 16040911023)) (lf 900805696441352220))) (node (node (node (lf 1122439) (lf 900825487919087680) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 8043645207327418089526) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038939215151174) (lf 882782497476739084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018097)) (node (node (lf 9731940489) (lf 1080990363466727526) (lf 9731940489) (lf 9731940489)) (node (lf 1466517) (lf 8043681241621995257920) (lf 1466517) (lf 1466517)) (node (lf 6376087639) (lf 82468741365782) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 14563942549) (lf 8855419025868775440412) (lf 14563942549) (lf 14563942549)) (node (lf 15235326147) (lf 101166881873968) (lf 15235326147) (lf 15235326147)) (node (lf 132506789404873) (lf 127554086895648) (lf 132506789404873) (lf 132506789404873)) (lf 3539301)) (node (node (lf 10805829783) (lf 1117019159478976552) (lf 10805829783) (lf 10805829783)) (node (lf 7315529797) (lf 5682263784414951669772) (lf 7315529797) (lf 7315529797)) (node (lf 1085498367919587504) (lf 130854232637520) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 117656804573224)))) (node (node (node (node (lf 155659) (lf 100064618299446) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 7379562415175108132908) (lf 1368227) (lf 1368227)) (node (lf 7583965263) (lf 8781325796003048243212) (lf 7583965263) (lf 7583965263)) (node (lf 958565) (lf 118753162035270) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 981894675969933323) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8486484158687564480566) (lf 3288719399) (lf 3288719399)) (node (lf 5973385289) (lf 1044953870201716748) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 8191120065332397817882) (lf 6778806339) (lf 6778806339)) (lf 3408193)) (node (node (lf 120407060603027) (lf 981884780365135912) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026930679425286276) (lf 1044916486537379848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130857723052202) (lf 127554489466918) (lf 130857723052202) (lf 130857723052202)) (lf 3473785))) (node (node (node (lf 1335435) (lf 1080963975187660854) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 9150539918246993887276) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 8781370831999322030092) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 647179) (lf 1080980468130512980) (lf 647179) (lf 647179)) (node (lf 62125695688745) (lf 954873077803057210) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 882786896194338836) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 14295408773) (lf 8855256896282189807644) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 8855464092651374805076) (lf 4094009373) (lf 4094009373)) (node (lf 1603345245797105732) (lf 909811792493494298) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457357)) (node (node (lf 10478020867438799962124) (lf 981890277923356712) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 48933703852103) (lf 7231889363602151653384) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 972878686393663536) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 117657073008698) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 864791188308705334) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 792710504929165324) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315055288)) (node (node (lf 7600842271574581133446) (lf 1026940568519524359) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328720) (lf 1117010363385823290) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990912328639266970) (lf 828753600967917590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)) (node (node (lf 7896026205551422750854) (lf 8855301932278463594524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197630113) (lf 9150621013826612281444) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805324288167) (lf 101165807747104) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 1302559) (lf 1026938369496236072) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 8781532959386884407304) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 127556503666756) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 981870490002604060))) (node (node (node (lf 40134925950981) (lf 963875882433953856) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131661) (lf 9150449851752004452406) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653084887) (lf 909804095509413900) (lf 135804653084887) (lf 135804653084887)) (lf 3162371)) (node (node (lf 11879456905) (lf 1117019159478976523) (lf 11879456905) (lf 11879456905)) (node (lf 3691307031) (lf 8043735284817523802176) (lf 3691307031) (lf 3691307031)) (node (lf 122610177982670) (lf 999881586957221910) (lf 122610177982670) (lf 122610177982670)) (lf 3326251)) (node (node (lf 12416458889) (lf 8855473069064303984668) (lf 12416458889) (lf 12416458889)) (node (lf 1613893) (lf 7852392518) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 8781623044573571514400) (lf 136904835899593) (lf 136904835899593)) (lf 3244399)) (node (node (lf 14966579351) (lf 7379517379178834346028) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061718728716) (lf 6493920523659648335884) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 958547) (lf 127558248497246) (lf 958547) (lf 958547)) (lf 126450682626059)))) (node (node (node (node (lf 548883) (lf 864791188308672523) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8412580083304722071596) (lf 11476983971) (lf 11476983971)) (node (lf 925777) (lf 693631313126834188) (lf 925777) (lf 925777)) (node (lf 8121147495) (lf 127557845057606) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020136461) (lf 1080973870792310856) (lf 3020136461) (lf 3020136461)) (node (lf 385067) (lf 8855464076158700388406) (lf 385067) (lf 385067)) (node (lf 119311441764553) (lf 675621313334919188) (lf 119311441764553) (lf 119311441764553)) (lf 3162383)) (node (node (lf 1243008891726479364) (lf 8412490002516081475612) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 9150548940839411433544) (lf 1581241) (lf 1581241)) (node (lf 15504023779) (lf 792718202181648410) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 105557411708968) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 47833655337027) (lf 693629114774667272) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584194661) (lf 1044953871946547238) (lf 7584194661) (lf 7584194661)) (lf 3219847))) (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 8855401020266358947884) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134419) (lf 7453232280287582666764) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583256)) (node (node (lf 1302673) (lf 981902375571374166) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 1035937872303685690) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765570287405265141786) (lf 972858889278717972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162395)) (node (node (lf 1237015) (lf 954848888547131420) (lf 1237015) (lf 1237015)) (node (lf 3959873583) (lf 9150666041026793046100) (lf 3959873583) (lf 3959873583)) (node (lf 15906709733) (lf 8191327230915257237530) (lf 15906709733) (lf 15906709733)) (lf 3391829)) (node (node (lf 88521223397517) (lf 954873077803057192) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 792708306576998408) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927759) (lf 882802289357127728) (lf 7449927759) (lf 7449927759)) (lf 117656804573195))) (node (node (node (lf 1220741) (lf 126450682773515) (lf 1220741) (lf 1220741)) (node (lf 162730472685576) (lf 981884780365168694) (lf 162730472685576) (lf 162730472685576)) (node (lf 990909030104334484) (lf 1044931879968833548) (lf 990909030104334484) (lf 990909030104334484)) (lf 892989)) (node (node (lf 3288473613) (lf 1035953267681312868) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1117012562409111610) (lf 3959873587) (lf 3959873587)) (node (lf 121510666338460) (lf 101165136658454) (lf 121510666338460) (lf 121510666338460)) (lf 3211559)) (node (node (lf 14563860629) (lf 8486457122796149047324) (lf 14563860629) (lf 14563860629)) (node (lf 140750441808032) (lf 792710508083281932) (lf 140750441808032) (lf 140750441808032)) (node (lf 1071984270166999206) (lf 127555698163744) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490145)) (node (node (lf 6375612447) (lf 1026940568519524392) (lf 6375612447) (lf 6375612447)) (node (lf 14698537163) (lf 909801896888844296) (lf 14698537163) (lf 14698537163)) (node (lf 132507192107185) (lf 15570763846) (lf 132507192107185) (lf 132507192107185)) (lf 1116978477548142603))) (node (node (node (lf 9740205152083120300038) (lf 981890281211904064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532865973856059404) (lf 8855337975369133785142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 999917878962176150) (lf 127552744636428) (lf 999917878962176150) (lf 999917878962176150)) (lf 3285391)) (node (node (lf 1543675923) (lf 1117024658312331376) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 9150539929242110165056) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609909481630) (lf 1071984264730230806) (lf 122609909481630) (lf 122609909481630)) (lf 3506477)) (node (node (lf 828750302433935496) (lf 94561892663336) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 6778593349) (lf 5682227753418909384712) (lf 6778593349) (lf 6778593349)) (node (lf 1117020816129425608) (lf 828759099599880230) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375473)) (node (node (lf 2214830097) (lf 8412535047308448284716) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 7453151215494289850380) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 127556502732868) (lf 811091) (lf 811091)) (lf 136348770959400)))) (node (node (node (node (lf 1138821) (lf 954863185889493046) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 7822320301741961707564) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 8191048000041778364428) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 972888576092667978) (lf 974935) (lf 974935))) (node (node (lf 6346382602072256233604) (lf 981901273039798283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 909359) (lf 900825483422728250) (lf 909359) (lf 909359)) (node (lf 16711885015) (lf 828750302298767380) (lf 16711885015) (lf 16711885015)) (lf 3293455)) (node (node (lf 1220755) (lf 819740897981153308) (lf 1220755) (lf 1220755)) (node (lf 4094124083) (lf 8412679184486756958292) (lf 4094124083) (lf 4094124083)) (node (lf 1892579) (lf 972878684917268506) (lf 1892579) (lf 1892579)) (lf 3260743)) (node (node (lf 18143888236565) (lf 119852807700520) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 720650711867850760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 972878685991010346) (lf 7315693613) (lf 7315693613)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 109960223064122) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8855419034664868462636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 1044926382410612748) (lf 1744981) (lf 1744981)) (lf 141303956299993)) (node (node (lf 1433739) (lf 1035945571099918422) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 981901273039798330) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510733373595) (lf 693636811356061718) (lf 121510733373595) (lf 121510733373595)) (lf 3293467)) (node (node (lf 10256777031044682629126) (lf 1035913683047759900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 450591) (lf 9150611998930776129622) (lf 450591) (lf 450591)) (node (lf 1892455) (lf 747685503771656224) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 88521223348365) (lf 1080973869248479272) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502109321) (lf 101164197216264) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194319) (lf 972874282441506864) (lf 16175194319) (lf 16175194319)) (lf 85770967138332))) (node (node (node (lf 73735) (lf 136348502523962) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1116992771199549494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 101164465651724) (lf 48934106488855) (lf 48934106488855)) (lf 1941725)) (node (node (lf 5435957257) (lf 1080989264223535204) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 1117019159478976570) (lf 1466515) (lf 1466515)) (node (lf 6376054863) (lf 127555698081814) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 12416376969) (lf 8412679153700431380508) (lf 12416376969) (lf 12416376969)) (node (lf 5033746499) (lf 84670247731226) (lf 5033746499) (lf 5033746499)) (node (lf 132506789404901) (lf 8781532972581023940640) (lf 132506789404901) (lf 132506789404901)) (lf 3391845)) (node (node (lf 253975) (lf 1035953265466703912) (lf 253975) (lf 253975)) (node (lf 7315529803) (lf 1071931485487497224) (lf 7315529803) (lf 7315529803)) (node (lf 132507057856689) (lf 999910180299456586) (lf 132507057856689) (lf 132507057856689)) (lf 105562176487464))) (node (node (node (lf 1138699) (lf 1035933474257109003) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 8486457137089800208438) (lf 11611234445) (lf 11611234445)) (node (lf 1108007568553951382) (lf 8191264172823892541452) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 10134659219) (lf 864776894657396764) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 8855401031261475225664) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6376005665) (lf 720660608143589402) (lf 6376005665) (lf 6376005665)) (lf 3359031)) (node (node (lf 972878685320429704) (lf 963864884028997672) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125907571876035) (lf 630578719991365640) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040960203) (lf 909828290939273254) (lf 16040960203) (lf 16040960203)) (lf 3482023)) (node (node (lf 12953329823) (lf 864785690750566444) (lf 12953329823) (lf 12953329823)) (node (lf 7449747535) (lf 1044916486805815308) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 972885277557784644) (lf 2023651) (lf 2023651)) (lf 864785695515344940))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 1035922479140782124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 7453160222693544607756) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 111056043720774) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 8855401025763917086774) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401673) (lf 127552744718348) (lf 5973401673) (lf 5973401673)) (lf 3293449)) (node (node (lf 12013723795) (lf 1080949679992406044) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9150566950839874437184) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193519952724000) (lf 828755800259641370) (lf 193519952724000) (lf 193519952724000)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 1116987273641295912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 666607516339306504) (lf 125908377182341) (lf 125908377182341)) (node (lf 15235375275) (lf 1071957877524906022) (lf 15235375275) (lf 15235375275)) (lf 3408249))) (node (node (node (lf 1335431) (lf 1026920779927552054) (lf 1335431) (lf 1335431)) (node (lf 1876101) (lf 8412670155297269645356) (lf 1876101) (lf 1876101)) (node (lf 5839151123) (lf 7453205258689818394636) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 1071978764487606352) (lf 16712130775) (lf 16712130775))) (node (node (lf 139275) (lf 1035944469373550603) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 1035933474257109050) (lf 16040452267) (lf 16040452267)) (node (lf 1117012018962530504) (lf 101165002522644) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277077)) (node (node (lf 1286293) (lf 8043600157037493141532) (lf 1286293) (lf 1286293)) (node (lf 4094124061) (lf 8855419056655101018196) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 84667764621338) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 33537051025421) (lf 900825483422728232) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120453701) (lf 747672310303211528) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 1044953872214982698) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 116557561364538) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8855473077860397006892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12544308436063486509076) (lf 7969759128750899150860) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 136904835801273)) (node (node (lf 1433759) (lf 1117010364392734806) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 1026938369496236090) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867210) (lf 7969714098252183502870) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490077)) (node (node (lf 14429708439) (lf 8043645193033766928412) (lf 14429708439) (lf 14429708439)) (node (lf 106115288670369) (lf 9150612001129799385178) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 7969786161343779700768) (lf 128108608643239) (lf 128108608643239)) (lf 3440987)) (node (node (lf 990879889489084556) (lf 1080980466318344232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127556839309448) (lf 882780299124572168) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080995317645164718) (lf 107764488208452) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 954848891969896476))) (node (node (node (lf 1237127) (lf 954868679756480519) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 8412580088802280210486) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 882782498147827724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018049)) (node (node (lf 10805715085) (lf 1080990361923141643) (lf 10805715085) (lf 10805715085)) (node (lf 1515669) (lf 8855337980866691924032) (lf 1515669) (lf 1515669)) (node (lf 6376054815) (lf 127553415725078) (lf 6376054815) (lf 6376054815)) (lf 3195179)) (node (node (lf 12416360585) (lf 9150566931048665137180) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 96764875636784) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915977) (lf 1071944679627030560) (lf 136904835915977) (lf 136904835915977)) (lf 3359079)) (node (node (lf 14966595743) (lf 1117024657037197352) (lf 14966595743) (lf 14966595743)) (node (lf 5436383245) (lf 5903624713299868942348) (lf 5436383245) (lf 5436383245)) (node (lf 1153054011731837104) (lf 999917876880851032) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 125351036780555)))) (node (node (node (node (lf 286731) (lf 100059450884107) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 7822284272944942678060) (lf 1400995) (lf 1400995)) (node (lf 663625) (lf 5903651734897633214476) (lf 663625) (lf 663625)) (node (lf 958549) (lf 122052099571782) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 8855419040162426601526) (lf 401455) (lf 401455)) (node (lf 8120901717) (lf 8781623033578455236620) (lf 8120901717) (lf 8120901717)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 7379472334386467536924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7896161336625625464904) (lf 12953526455) (lf 12953526455)) (node (lf 6778806307) (lf 1044928582373425178) (lf 6778806307) (lf 6778806307)) (lf 3440961)) (node (node (lf 120407194820755) (lf 1026920777309929512) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670170696942895236) (lf 7231799291609604079624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757540335786) (lf 972868784883367974) (lf 129757540335786) (lf 129757540335786)) (lf 3506553))) (node (node (node (lf 1597579) (lf 1080963975456096310) (lf 1597579) (lf 1597579)) (node (lf 56627600613411) (lf 8043744281021662281772) (lf 56627600613411) (lf 56627600613411)) (node (lf 14295916691) (lf 6272640659568023879692) (lf 14295916691) (lf 14295916691)) (lf 16577650871)) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 963880277192015930) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558297154224275482) (lf 81369229738004) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 1745045) (lf 9150404801462079504412) (lf 1745045) (lf 1745045)) (node (lf 532539) (lf 9150611997831264501844) (lf 532539) (lf 532539)) (node (lf 1603345246266892356) (lf 972862187813601306) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3490125)) (node (node (lf 10478020865789331144716) (lf 1026926274868150312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120453641) (lf 828759097586614280) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 999900284157935664) (lf 7584211047) (lf 7584211047)) (lf 9060024331))) (node (node (node (lf 10000375941) (lf 119852807700491) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 900819985864540214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990910679573217476) (lf 792710505600253964) (lf 990910679573217476) (lf 990910679573217476)) (lf 1121531562716496056)) (node (node (lf 1187857) (lf 1026940568519524363) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 1026940568519524410) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853205) (lf 1044926383081701398) (lf 14832853205) (lf 14832853205)) (lf 3244321)) (node (node (lf 10805764245) (lf 9150449837458353291292) (lf 10805764245) (lf 10805764245)) (node (lf 106115221553312) (lf 9150666049822886068324) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941351) (lf 101165807829024) (lf 135805726941351) (lf 135805726941351)) (lf 3375457)) (node (node (lf 2214846491) (lf 1035945568885194792) (lf 2214846491) (lf 2214846491)) (node (lf 12175256455500754599946) (lf 74772159971336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792662171696) (lf 12348686406) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035913683047514123))) (node (node (node (lf 9740061023700435124228) (lf 963875879145439243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316686594672508940) (lf 7822320307239519846454) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122610110881943) (lf 76971183226892) (lf 122610110881943) (lf 122610110881943)) (lf 3187075)) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 8412670166292385923136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1004422578034032798) (lf 127553415806998) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391789)) (node (node (lf 14563942537) (lf 9150620974244193681436) (lf 14563942537) (lf 14563942537)) (node (lf 4899512387) (lf 111058526797898) (lf 4899512387) (lf 4899512387)) (node (lf 136905372803273) (lf 8781650066171335786528) (lf 136905372803273) (lf 136905372803273)) (lf 3285391)) (node (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 1495254455284219916) (lf 828743704692031500) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 958515) (lf 130857454469230) (lf 958515) (lf 958515)) (lf 131950455947304)))) (node (node (node (node (lf 548899) (lf 864791193341919286) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 663569) (lf 7453178237092054122508) (lf 663569) (lf 663569)) (node (lf 8121147479) (lf 127558247759942) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 14564384981) (lf 828747003763834900) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 8486276978811053899804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 8855419050058031251528) (lf 16711688377) (lf 16711688377)) (node (lf 1876195) (lf 8191147086930162090010) (lf 1876195) (lf 1876195)) (lf 3162439)) (node (node (lf 981870491076804746) (lf 109955995090984) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 47834058006599) (lf 7969687068957837836296) (lf 47834058006599) (lf 47834058006599)) (node (lf 925805) (lf 1044957170481479718) (lf 925805) (lf 925805)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 105562176487482) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003266595) (lf 9150548925446248644652) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698569923) (lf 747674509326467084) (lf 14698569923) (lf 14698569923)) (lf 206716307161204)) (node (node (lf 1433745) (lf 1026938371845161046) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 1080973869248479290) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610379350219) (lf 127553281589268) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 47830836371475) (lf 963856087936090140) (lf 47830836371475) (lf 47830836371475)) (node (lf 483383) (lf 8412697199984778100822) (lf 483383) (lf 483383)) (node (lf 15638241477) (lf 1044953871141240858) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 121506840682651) (lf 963880277192015912) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166948361) (lf 7969786148149640167432) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 96762392526896) (lf 7449927727) (lf 7449927727)) (lf 85770966990876))) (node (node (node (lf 13221666949) (lf 126453166161978) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 1026920777309962294) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 990910679573102740) (lf 882806691430170636) (lf 990910679573102740) (lf 990910679573102740)) (lf 208914994790460)) (node (node (lf 5435957261) (lf 1035953265466703883) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 1035953265466703930) (lf 3691405347) (lf 3691405347)) (node (lf 1826911) (lf 101165136740374) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 10805764233) (lf 8855392004271011168284) (lf 10805764233) (lf 10805764233)) (node (lf 1153027619828400288) (lf 101164465954828) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1108013067185963174) (lf 882793492593016864) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3514795)) (node (node (lf 2080595991) (lf 1035947767908483112) (lf 2080595991) (lf 2080595991)) (node (lf 14698504387) (lf 972852292208951304) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363561) (lf 130854232637510) (lf 141303419363561) (lf 141303419363561)) (lf 100064618266664))) (node (node (node (lf 9731907717) (lf 1026926277217255488) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865974057410572) (lf 9150485880549023481910) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 9076798002144061571222) (lf 1071933684510670860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163)) (node (node (lf 1812111379) (lf 774704900767809564) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8043744292016778559552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1004422578034032798) (lf 6272613645666841002010) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522861)) (node (node (lf 972865490509791368) (lf 864785690750451752) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 55531042054213) (lf 6272523563778688778248) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664621465800) (lf 792724799251415078) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408241)) (node (node (lf 4362346525) (lf 8486322023603420708908) (lf 4362346525) (lf 4362346525)) (node (lf 5436465227) (lf 666609716033650700) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 1071964470836248644) (lf 811059) (lf 811059)) (lf 819749693805658123)))) (node (node (node (node (lf 1204357) (lf 963870384875814966) (lf 1204357) (lf 1204357)) (node (lf 1417379) (lf 7896107278036934131756) (lf 1417379) (lf 1417379)) (node (lf 6107603027) (lf 8781343810401557757964) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 1071967769371213898) (lf 974903) (lf 974903))) (node (node (lf 702640716170477700) (lf 1026937272333533268) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 954868679756480570) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026697) (lf 7969714097152671875092) (lf 136903762026697) (lf 136903762026697)) (lf 3326223)) (node (node (lf 14295408787) (lf 7084369465202851627036) (lf 14295408787) (lf 14295408787)) (node (lf 3959775259) (lf 8486466160781729382484) (lf 3959775259) (lf 3959775259)) (node (lf 15504007363) (lf 999900282681540634) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 18143888236557) (lf 125351036928040) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 720650712538939400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892973) (lf 127555698245674) (lf 892973) (lf 892973)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 109955995090955) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 9150566939844758159404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972254741) (lf 828755799320117260) (lf 48933972254741) (lf 48933972254741)) (lf 141303956299961)) (node (node (lf 1695883) (lf 1035945568885194763) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1026937269984591930) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 1044919786011836438) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 10256777044239291965446) (lf 1116978477548388380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732417493144888000542) (lf 8855473100950141190230) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 61029808136231) (lf 1044926383752790048) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 121506840682637) (lf 1117002666804314152) (lf 121506840682637) (lf 121506840682637)) (node (lf 128106595131529) (lf 972878683709308936) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 127555160637488) (lf 16175194287) (lf 16175194287)) (lf 85765799510027))) (node (node (node (lf 188423) (lf 136347495383051) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 7379562420672666271798) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 47834326425623) (lf 972878683977744396) (lf 47834326425623) (lf 47834326425623)) (lf 17181802716)) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1117024657037197370) (lf 12282388643) (lf 12282388643)) (node (lf 778327) (lf 1071957876451164182) (lf 778327) (lf 778327)) (lf 3408169)) (node (node (lf 14563860617) (lf 8855401011470265925660) (lf 14563860617) (lf 14563860617)) (node (lf 6644359235) (lf 792721503199559712) (lf 6644359235) (lf 6644359235)) (node (lf 136904835916005) (lf 909815091028377632) (lf 136904835916005) (lf 136904835916005)) (lf 3424613)) (node (node (lf 6375596055) (lf 1080989262411497512) (lf 6375596055) (lf 6375596055)) (node (lf 5436432397) (lf 1044953869933281288) (lf 5436432397) (lf 5436432397)) (node (lf 141303419314353) (lf 118759604551760) (lf 141303419314353) (lf 141303419314353)) (lf 105557411561483))) (node (node (node (lf 106507) (lf 1080969472745799744) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 8855392018564662329398) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 1044946173620207628) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 10403094675) (lf 900805692213231644) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685277862) (lf 9150548936441364922432) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973352481) (lf 7969714100451206758426) (lf 5973352481) (lf 5973352481)) (lf 3359035)) (node (node (lf 972878685320413320) (lf 981879282806915112) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377182403) (lf 7969624018563054534664) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906463915) (lf 101166210482214) (lf 15906463915) (lf 15906463915)) (lf 3359091)) (node (node (lf 10805813393) (lf 954857684640153644) (lf 10805813393) (lf 10805813393)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 127556502814788) (lf 2023635) (lf 2023635)) (lf 864785690750451723))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461003) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1080958476085575724) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 675616915288408076) (lf 16040714443) (lf 16040714443)) (node (lf 135255098540210) (lf 127556905418822) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269899) (lf 954873081225707592) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 1071933684510752780) (lf 8120901719) (lf 8120901719)) (lf 3326217)) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 9150611986836148224064) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 765696604417376282) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 85232590957989897410068490) (lf 100059450884136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276696404162) (lf 666607517010395144) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130857723248842) (lf 882796791798988838) (lf 130857723248842) (lf 130857723248842)) (lf 3424633))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 1597575) (lf 1597575)) (node (lf 125355869618308) (lf 8486457131592242069548) (lf 125355869618308) (lf 125355869618308)) (node (lf 14430150867) (lf 720652911562194956) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 130857453862992) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 1080980467862077524) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1080969471201902650) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 972878684514615316) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 14295474325) (lf 8412535038512355262492) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 9150566961834990714964) (lf 4362575917) (lf 4362575917)) (node (lf 13134604257418382426180) (lf 127553684160538) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391821)) (node (node (lf 18143888187405) (lf 954868679756480552) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 7969741112153366380552) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 101166881488944) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 117656804573242) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 9150620983040286703660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237829) (lf 8191120057635816423436) (lf 121510599237829) (lf 121510599237829)) (lf 1153058410315186392)) (node (node (lf 1695903) (lf 1117010363385823243) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1035945568885194810) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 8191075027137100775446) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845)) (node (node (lf 14429905047) (lf 8412580074508629049372) (lf 14429905047) (lf 14429905047)) (node (lf 141300197695665) (lf 8855473103149164445786) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726957799) (lf 1044931881311010848) (lf 135805726957799) (lf 135805726957799)) (lf 3473755)) (node (node (lf 990878240020267148) (lf 1117009263874179112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044953874296242312) (lf 7969876220142187741192) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1974385) (lf 972885284000301124) (lf 1974385) (lf 1974385)) (lf 954848892238331932))) (node (node (node (lf 1368199) (lf 954868679756480523) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 8486367065097252634678) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038389123694614) (lf 7969876222341210996748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248952513)) (node (node (lf 11879456909) (lf 1080990363735162982) (lf 11879456909) (lf 11879456909)) (node (lf 12349489300) (lf 9150485886046581620800) (lf 12349489300) (lf 12349489300)) (node (lf 122610245099727) (lf 909809593470238742) (lf 122610245099727) (lf 122610245099727)) (lf 3244331)) (node (node (lf 14563844233) (lf 8486529180390187106332) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 15570763893) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803301) (lf 8191327234213792120864) (lf 136905372803301) (lf 136905372803301)) (lf 3424615)) (node (node (lf 10671579287) (lf 819749694074175532) (lf 10671579287) (lf 10671579287)) (node (lf 7315431437) (lf 6124985642184786214924) (lf 7315431437) (lf 7315431437)) (node (lf 1153054011731804336) (lf 127557845844056) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 125353654517800)))) (node (node (node (node (lf 548875) (lf 100064886734902) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 7896071249239915102252) (lf 1466531) (lf 1466531)) (node (lf 7583965257) (lf 6272586616372495335436) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 15569911878) (lf 2023543) (lf 2023543))) (node (node (lf 1946296333) (lf 1035937874518523976) (lf 1946296333) (lf 1946296333)) (node (lf 7449485359) (lf 9150566945342316298294) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 8781650055176219508748) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 9150539933640156676168) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913024067) (lf 8781415875692177211418) (lf 6913024067) (lf 6913024067)) (lf 3506497)) (node (node (lf 711654513434574986) (lf 1080963973643681832) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276495052932) (lf 675614716265152520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130857051963562) (lf 999890383050244134) (lf 130857051963562) (lf 130857051963562)) (lf 3539321))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8412679162496524402732) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698602707) (lf 828753600296828940) (lf 14698602707) (lf 14698602707)) (lf 1117028512710705334)) (node (node (lf 1187979) (lf 1117009263874179083) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 981894675969933370) (lf 35737416605737) (lf 35737416605737)) (node (lf 1558297154224209946) (lf 972858889278636052) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 10537312389) (lf 864776894657544220) (lf 10537312389) (lf 10537312389)) (node (lf 532535) (lf 8855473099850629562452) (lf 532535) (lf 532535)) (node (lf 15638241507) (lf 999883785980477466) (lf 15638241507) (lf 15638241507)) (lf 3539277)) (node (node (lf 10478020867438799912972) (lf 1080969471201902632) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 48933166964745) (lf 7231916385199915925512) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 127555698294832) (lf 7584211023) (lf 7584211023)) (lf 100064618266635))) (node (node (node (lf 1155205) (lf 125351036928011) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 954863182198292534) (lf 26940786663433) (lf 26940786663433)) (node (lf 990910679573217428) (lf 7969786150348663422988) (lf 990910679573217428) (lf 990910679573217428)) (lf 1153058409375531192)) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1035947767908483130) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853149) (lf 1044928582104989718) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 10134659209) (lf 8855337961075482624028) (lf 10134659209) (lf 10134659209)) (node (lf 140750441873584) (lf 9150666050922397696102) (lf 140750441873584) (lf 140750441873584)) (node (lf 1108016365787996386) (lf 972878685319921696) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408225)) (node (node (lf 2214846487) (lf 1080981565829988392) (lf 2214846487) (lf 2214846487)) (node (lf 120410416439491) (lf 972852292208869384) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792527724592) (lf 118759604551750) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1080949679992307723))) (node (node (node (lf 9740205138888510980100) (lf 963875882702389312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532865974057410602) (lf 8412616117599299239990) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 135804653068439) (lf 972854491232124940) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 792721505079361672) (lf 1117024658043895920) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101717107957927) (lf 8486457142587358347328) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177982622) (lf 8191327228716233981974) (lf 122610177982622) (lf 122610177982622)) (lf 3440941)) (node (node (lf 14564139169) (lf 9150666010240467468316) (lf 14564139169) (lf 14564139169)) (node (lf 55531042021443) (lf 122053643190352) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117024664621465828) (lf 1071984265401319456) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309935)) (node (node (lf 35736342749213) (lf 7896026213243641315372) (lf 35736342749213) (lf 35736342749213)) (node (lf 1495254454881517580) (lf 7231790286609372577804) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 974947) (lf 107757508804676) (lf 974947) (lf 974947)) (lf 131950724382760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8855301941074556616748) (lf 15235080355) (lf 15235080355)) (node (lf 7583965257) (lf 693631313797922828) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 1071978764487606342) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 963886877550231636) (lf 95118293082253) (lf 95118293082253)) (node (lf 385063) (lf 9150620988537844842550) (lf 385063) (lf 385063)) (node (lf 136903762043081) (lf 693635711844433940) (lf 136903762043081) (lf 136903762043081)) (lf 3244303)) (node (node (lf 1243039678052057092) (lf 8855211860285916020764) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2039993) (lf 9150620998433449492552) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 909828290133966874) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 981871590588432522) (lf 116553870164008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194605) (lf 101166478835754) (lf 7584194605) (lf 7584194605)) (lf 3391869))) (node (node (node (lf 1089541) (lf 105557411708939) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 8412697176895033917484) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 7969741114352389636108) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583256)) (node (node (lf 1695889) (lf 1026938369496236043) (lf 1695889) (lf 1695889)) (node (lf 62125695639569) (lf 1117002666804314170) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610379350171) (lf 1044953870738587668) (lf 122610379350171) (lf 122610379350171)) (lf 3244315)) (node (node (lf 47832447049751) (lf 981870486714007580) (lf 47832447049751) (lf 47832447049751)) (node (lf 483359) (lf 8486529212276024311894) (lf 483359) (lf 483359)) (node (lf 15906676933) (lf 8781650062872800903194) (lf 15906676933) (lf 15906676933)) (lf 3473749)) (node (node (lf 86322065875085) (lf 1026930672914726952) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 882806691161735176) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143398363182) (lf 127555160555568) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 819740903148535836))) (node (node (node (lf 1613957) (lf 131948912001035) (lf 1613957) (lf 1613957)) (node (lf 162730942472200) (lf 1035927976698921014) (lf 162730942472200) (lf 162730942472200)) (node (lf 1761367) (lf 101164465569804) (lf 1761367) (lf 1761367)) (lf 2105581)) (node (node (lf 2214731785) (lf 1035953267949748324) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 1080989262411497530) (lf 1499315) (lf 1499315)) (node (lf 6376087639) (lf 972878684648833046) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 12416458903) (lf 9150539909450900865052) (lf 12416458903) (lf 12416458903)) (node (lf 1597507) (lf 76973666336780) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 7453367399271520305184) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3539297)) (node (node (lf 253979) (lf 1080983764853276712) (lf 253979) (lf 253979)) (node (lf 981897982089117834) (lf 999873890375827464) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074417) (lf 111063023091786) (lf 132507192074417) (lf 132507192074417)) (lf 100059182333963))) (node (node (node (lf 13490069641) (lf 1026926274868150283) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 8043735279319965663286) (lf 11879686315) (lf 11879686315)) (node (lf 1108004270019068054) (lf 909804095912099852) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3350935)) (node (node (lf 1812127763) (lf 819740897712603164) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8412679173491640680512) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376071249) (lf 828750302701420570) (lf 6376071249) (lf 6376071249)) (lf 3244337)) (node (node (lf 972878685320429716) (lf 900814488306286632) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 6778691653) (lf 7231754255613330292744) (lf 6778691653) (lf 6778691653)) (node (lf 1117024664621449416) (lf 882806693175001126) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3441009)) (node (node (lf 10625612834976808796176) (lf 8855256905078282829868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436465223) (lf 7969660049559096819724) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 909834882237677636) (lf 679987) (lf 679987)) (lf 819749699509993516)))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 1335429) (lf 1335429)) (node (lf 1876131) (lf 9150485875051465343020) (lf 1876131) (lf 1876131)) (node (lf 5704933443) (lf 828750301761896460) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 999917870841004112) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 1026937269984591883) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 963875879145439290) (lf 11879702695) (lf 11879702695)) (node (lf 14564368585) (lf 828753600833699860) (lf 14564368585) (lf 14564368585)) (lf 3178773)) (node (node (lf 10537312403) (lf 7379517370382741323804) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 9150548947436481200212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504007331) (lf 127555698114586) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 33537319477275) (lf 126450682773544) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217821735768226848774) (lf 1044923083607244808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974509) (lf 7969876238833885413418) (lf 1974509) (lf 1974509)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 109960491499578) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308436063486623812) (lf 7231889365801174908940) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141303956185305)) (node (node (lf 1302663) (lf 1080981567373705302) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1035944469373550650) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066907) (lf 828750302432985110) (lf 122610245066907) (lf 122610245066907)) (lf 3391773)) (node (node (lf 84023517546408279781031942) (lf 7379562406379015110684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 9150666042126304673878) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 828759099197227040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490135)) (node (node (lf 121506572181645) (lf 963886874261880872) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107668906121) (lf 999900281473581064) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058063) (lf 1044953872617635888) (lf 132507192058063) (lf 132507192058063)) (lf 85771235573788))) (node (node (node (lf 319495) (lf 136348770959418) (lf 319495) (lf 319495)) (node (lf 10994520702001000833034) (lf 7822284278442500816950) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 52232641372183) (lf 999900281742016524) (lf 52232641372183) (lf 52232641372183)) (lf 909407)) (node (node (lf 5436088337) (lf 1117018059967332363) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 7822320312737077985344) (lf 12282388627) (lf 12282388627)) (node (lf 778319) (lf 882787995705966614) (lf 778319) (lf 778319)) (lf 3424553)) (node (node (lf 14564139159) (lf 8412697168098940895260) (lf 14564139159) (lf 14564139159)) (node (lf 13624713411) (lf 87968782614560) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 972865486348484640) (lf 128108608659657) (lf 128108608659657)) (lf 3457381)) (node (node (lf 778271) (lf 1117018059967332392) (lf 778271) (lf 778271)) (node (lf 5033730061) (lf 1044957168468213768) (lf 5033730061) (lf 5033730061)) (node (lf 1153054011731837160) (lf 122058139484240) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 109960223064104))) (node (node (node (lf 221195) (lf 1080969471201902603) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 9150539923744552026166) (lf 11879686285) (lf 11879686285)) (node (lf 5973401685) (lf 8781559983183671934988) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 12013707411) (lf 954848888546983964) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277846) (lf 8412697187890150195264) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 193520355442768) (lf 8191075029336124031002) (lf 193520355442768) (lf 193520355442768)) (lf 3391803)) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 1044912088490803208) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040878283) (lf 972878685722574886) (lf 16040878283) (lf 16040878283)) (lf 3473779)) (node (node (lf 12953329821) (lf 963864884029112364) (lf 12953329821) (lf 12953329821)) (node (lf 6375989319) (lf 5682272791614206427148) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1071964470836330564) (lf 2023603) (lf 2023603)) (lf 900814492534374444))))))
set_option maxRecDepth 524288 in
private def p26072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc740eb829306793d4e02d81cd01b2093c01d819b1e113b0e07b805d1d853d3e0e68f4e9ddf019c77747a38cc61e8a72ac0571ca90f5e04583d681470214051409f810a027a122c06704890936033824c8493019c124424780ce091a125c0670495099e04482669c9b0224726414b80ca052a04ec0850139026e042809a81430214050407980c601e271fc0871c7d06460438190831f021c0c74195810e065272bc0491cad38ce0338e329ea31b340fb4f099e1201b27a7c07f01ea066c0c14f4d8a4200d27a5c03b1dab03647868ed48de31dec3784f4981b23b527a3c4970c4a191a355c6e70f021aac782c1d700be0bac7824f458a6a0e2a7a1c42f09953d062d182848e0f1d2c3834f3f8cb20d3a79ec14f05cd1c8e38487228d671e443594f3b81e604e279cc1e301953cde10582268dcb1b941304a5980c63cda4c4caa7066a29a234cc32d14b102b634c80ac8d6f017c35b4987930e262248dc91b065e24ba79bc04900f11a963b686a49e6b0bac3394f338e2a19f233ac05b010619d478e4f3188ae13d2797c35b07993cb6044829d01951c6602b838a8df3016c7964697815a1be409d4693815a1a4c34b87910f0219f438c8f2d80de001c1cd4f2b80ce0a7c0654f2583ae01fc7924f1b80b63c6a794c7a70cc13c9e127868585d61a12792c0f705d604fa791c0b7059d3c8629282269e3b0fd402d835b1e393c7e02d8f1d875a0e7278dc00700dd1a7634e80ac9e33016c09d42bb86820aea78bc69301593b2626c8a52930f0cb44c34eb7865e294237bca63066a2a8236cc6810ded1abe35c80728d0b016c342874b0db208e400880051d6d1a1602d86850d5e3b2278ac32d14a53c4e19a88368d6f03dc0ea8081063a0bac0c18f051d8a1ada75dc017015a3aec33746e98e961ba238fc7090e3d1a5634a80ac9d7b0c740568ebd03053c4615085de9e1f00ec02d80d7033601bc786c6a102253bc677883429e17039c1634f099dae07da783c05b019e025403786810d193c1607b813884b70c7412d4f038846135c256477980ce1de2780c08104b53bfe7728efd84a23bee370878a9dcb18247724ef9864e0abc1a146ff8f321bfa77bc05b01ae073c0fb81391d8a1b3277ac30705fd1a46374874b0d213bce073827f058d3b4e04280e704fe3b4a778c7870e193bbe14f82449ddb18d4775c6550f0a1e643cb46e18ef61b82774c47b02b211c2773c14d06a119ee33d87388ef30a7c3bc4e799cf21402772c6110c691d0e3cc87428f0f1e243c3469b8d3602b2771c10f05cd1cce3cc87329dc304941734edf86260d42350c6a10f2619fa76ec40909e119de07186769db70974372c0ad1d761b92371c7910dc53b66104853d047d1b563c086d49daf1b34340c7810d013b5602f824f1da904fe02e80ad0df204fa37ec7a50df93b5601d806c8d171e4c345477d8a5217e43be87589da7013c04d4eaf8da61b463c986e48cef0214022809a8ceb1c7c05686770d3919b636886d90cda19d433e871d1d5d3b4634b80ac9d5f3abc0384ecf815a0e7434b8ecd8f021c62765c0f70ce53b26036800302710aee15d80ac9d8f1be405646738ce602b2762c7810d551be635587810d2d19ce339869885771a6c15d86750df13abe003839c8d4f1e4435346b9815a3abc33e46ad8eda1ae2339c6730d5a04e2761c1d502713b060b082e69d7f1e4436846b58f261ad238ac7910e293af635a8ebb8f261a520c9c08703253ae605982c68daf1ab43b686d69d6f04e403686a70f2219f275ac1f702261b2c759c7930d411df63d2877c9d6319d436c46718d1a19c43518112832f021c08181969d5f1e4434947798416091233cc6790ef1085e0438196842b085410b86068cf719ec3c64ead828e0c02755c6130c653aa60fe81c89d4f07b41aa461f8c3e0e5c2314ea585ae0b9a748c6550a063a443cb4ea38c4e0c2c325430f8c4e1994187864a9d273a4c2804ea1828e11da74fc21100693a76280860d08361d4439a84409d37083402782269d33109c74646fb8f4a1bea74bc31705cd3a5627f8e938e663a463cc874e9d1f109c24a8e8d89a2049c2274e8b86263a2609682e69d0f189424d8e858cca3a0e18a864a8e6b1e2439a47418f4a1d02740c7410f4a1e0a73fc0ed058d1e8e2b686468e771cc4162c7a50e750afe16282bf019517462e8865c8ee719842e587a30f4a1dca73ec6331cf713fc73cc7870f121d4273bc5390cb61132240c60d0902106c21f4e75816602dc27847058f221c12739c3ab17a139c638d8e6f8eda1ab2736c1e509e139ae05e80c3006939a6305852d1ccf19543ae87890f35084610782110c0d399631284ea88eb17ec30084749cc707942764e618cca193a72fc6230c99397617186069cb713642814e59816202fc1024e5780c603ac03c4e5580c60ef403c4e538236087401a44ef8542171223cc4790bfa11ca275c4ef018e13aa728c4310866393e112821f0069393610982669c97182431a85291c931e143adc7990eb5391e32a86f10ef61e72722c6050bfa079c17f4e438f0639063d287a29c7f042c0c84e3d8c0217f42aa854f054e091231bc6090c2e18da71dcaf1064e28a271cc3290656285a71bc94b064e245a71ac42b085a00d2719c21305460932718c4d71c5f108c2554e2d8b2a0fa2715c2b30b2e09ba319c6090c65) (q (ReplayFast.packedGroup 6 0x105c2cb82b10b9e09c43768774a003015c4488ff3114a122c0418389081a0d7c70d4fff80a23ff61af83889ff71ce43cd4fb39f661dfa7fbc3751f6323542d0865c87d719642fb88eb010601f47fb8fb10f9a10341b883eb0e521cbc39a86c709023ea445e887b1ff318947414ff7810601f43a3872b081a0dc41f54ff38bee23ac03f808300fa3f144678ff30cb6103425787470e560fb41f585990b2a0dac46a88e50a2a159c29c4ff39f8a233c22784271f9e22f43a184e30e9e12147e8c40d09fd3f162668429089d17de2fb8fad8f0a3b922fbc5f711aa16647f9859f1f5a18243aa865d0cce3f127d6c7430e4e182403f80830cb21d547d68fd09fe73fcc4724ff586d61dc27f9c5f711aa164c3938faa9fe31ccc3ad85270be610fa7f6c37707dd12ce27184b29fd710a42294fc590f60c8442945f79dca1e143a187270bee3fac45285a11fda0dac1b888911f8a165447285151fdf15a429c4fc586e22244041807d07da3eac47285691f893fb677287850e4e020c03e83ef0b3a088c4024feb80fe020c03e8fcf095e233c266845306d60dfc4488fe9881a0faa7f3c7270e9d3f9631682fe9fc70dfc7f0c42708a13f7e26e84870a013f761bf84549fb7109c2274fd98c5a051c17f4fcd9f9a1f327ebc32b024a1f327e3c7870c693f0628a85868bef043c7e3812d114a1234041807d1f821e1437f87270e6611042fb8fd70ca60fb27ebc07f01023f0a7e0c12d1f8222927e5cfcb119e10642178441117a1ccc26e8fd58e9e13fa73bc37f1ced3f1e7e3812d11493f4e09387cc9fa3233c257c4d9095d3f3e03f8083083210a425888ce9f4b3e943a84fc7821e12347e588cf0c2201fc03e8fc70f9a18cc3c286bf035a3f3619288529f9701fc0418fa3083a1d147e4c73508813f1e246810f0c2201fc04084cf10a618cc3c286ff0e6611042fb832d063e21ec19188050b461974333841311c93f161b5841306ee239446a85a51ed93f0e18f88529f83123431c4fbf8f0a18ca7dec6670cb93eee3a787510e661e1c22085f10c653ee6209859507d93ede28c851700693ed621484c49f670c8c4294fb180fe020c26884cf119e3e8c4524fad810601f426684cf114a1f34194832b1f560fb41f7887b100a2394206837705863eb42f44faf82d2070a775ceeb0c653eb6448856911a93eae041807d08260fb27d4c07f00fa0ca40fa81aa9e073c0c7d287449f4f07b41a84fa58f0e18ca7d1c41d09613e86768800d04753e7e04280e5019517e629f87690bf11a2e0fb868b01293e76028809c9f370e7479980709f33069c04a4f978a36161a19ec28d06821a6c383833c9f2b00f41d4839d1f273ccc0374d57984a0f946ab4c7f98fe14f46354f9189ce10bc2624f8f83ce040c0c74e3f897e38fa7c6c109031d3e2e0758e5488d3052c7c1817d08d21312784c34103a23c227c4c30902953e1e0ed82eb02713e1629a838b071e0ee4266844e9f07052c236817c9f0303f40f081b1031d3dfe11382d905cd3c662d08f18877f01241df80789e9b148c7a64f7d810a071a7bdc4d10cb93af604082931d791b960408293063a1b9271cc04d1c713de61a5865c868f0d1c32e4f5981ce3d627bbc2cb1eeb199c1a84f738bba19727b8c5dd0c7e15da7b7c04d013d3db628a85389ed70a842eb82ca9e73019479c4f69808a02727b3c2951da13d660278f589ecb006404e4f63863a0a4c35986e31ebe00441304f61809a02727afc31d03ae060a7aec2811eb7163430182e69eb309fc04f4f578b8a3cee28d858c9e5f0d641cd4f258b76032a365c0fb02951a2e34586ca9e3f0d841c64f198a2a163278bc51b0aa93c3e2cf858c9e0f1acc0c24e739ce6044a76cc0f502251b5e09d86d7047d39ce353869e9ca710f408a4e398376039404e4e3786b20e72716ce670a4d38ae072809e8f4b14d41c646718d3e044a1b1c67101290d861b183610c0d0a0e0278283013d0c0e3cd875309fd0bee17d85ff060519d61fe86748cdb018433647a18252394a12dc08104b51e7e0418f2e8f3b0a5c792479980c23b623cbc0f51e1d1e4e03e8f068f23073c79d4789839e3c623c0c3f71e3d1dee1db8e7280e3016c038406d80b601b2037c05b00dd01ce02d80728a57182c295418380fe060a11cc05f04710976040825c830b01fc0c2418780fe061a1cec0610739025603e8094873701841cd43a180c20e821cfc061073d08f602f823c847f017c11f423b80be08ea09dc05d027504f602e813c8273017409c4771882638b2222c60d0889110e3068442888318342204261810209821e6c083079918d630486348c73182431c443f8c1a10fa12fc08104bd1dbe71c8e368edb0c9c715452d8c1614b2293c60b0a4d14a630585288ecf1e243b3473d8f121cf236fc7890dbd1d763c4875c8eab1e643cb47278f321c9a376c7990dd91afe3cc86be8d471e0435147138f223c5a335c7910cd51c4638987108deb1c4c37a46c78e261b1a3a9c7550ea51cfe3aa873e8e731d5439c472d8eaa1cb2362c7550d891da63bd87688e571dec395475f8ef61d7a3b2c7a50ec91c2638487708e971d2c3b746cf8eda1b3a00bc793002d19563d086548f371e7c32a47978f2e19523cac7950ca91dfe3ce86548cdf1e6c32a45f98efe17e200bc66f002d19ae33580169e13035c02d8f089eab) (ReplayFast.packedGroup 6 0x8341334fcb8b26233a7e1c52d1c9218d27d9c06508f13ec62e68f938cf21e2a7a3cf9307353c061eb858e8d43044c350806e8d2309ac34846eb8e121baa348c0950d223c02763c1d501ee060a749c7530f35394e0218e529b3f0ed421e8d9f00dd386e07980f717c5367e350811498cf042410b469780ba1a5a564c0570069248e28e862b0c0d23ae0f38103029522f60e78ec702790b46073809e85930b4405a82c8863717fc18d8e968ca31024277460f9c8219822fbc4130ee50c6e2fb810f0c4e1894311860f0bfe1c0c096831b117a0c841928323128224744a1890b05a6106c1118651128d22f63ac891b06522a7c20d847f11221cc416284dd0c3e119418b83290656292c54d89fb05d6128c10e82491afd1d66499832915390c6e18b812d0bee043c312860f0cca0c6c19583250eb222f44ff88e588fe1374402c8910e660d443a78804917b183c31285f7062e04b4332831b06560c943ac86270c4608741118249069e0aa416188bc91ab1d7c46748bd8cca043c329835102c622f44678a55158a11fc6bf82331339233e2848528917b194c3b0875b0e721dd44488ac9114b16b42e64891883611fc22047598ca62ae44fe822309ba2af428485290eb2390433085ad069e0b0c560487b8b5a361218dc665062e0c6c1a847cd8a7e1d943ac431b825a17fc38185f7021e18940f6831b126a24cc20d847f09ba3a4c220431b8bfe04b4381862706360cd4490477d8eb614a218dc5ff0e06189c312860f06360cd4491431b88360c8c19a89070446249c18d86518ca61944284877c8bef189c31185ff0bee0c943818335125117de31185f7025a2afa2fbc5ff1d2e17dc3128ac70836189c52b810f08821ccc3a787cd065e2a94429c6651fe620160f685008f9b189426e8ac68e070c5c77045f78bfe17dc56d848d090e2afc5638e8f12760ca47458aa48bef11f43128ac708fe2afc09685ff0bfa0b9c227831509a22a94194893a8903189c2b386630c91118e21784c687d703f40c74391919e0e441f587530e7e1ce42fb88eb08fa1284251849b08c622921f5c6c507d50e4638188a50c1a0e44467879a87231c0c45285f711d612041c887cd100a198c2ca88e4900b17dc4758fe90c9d1f362fb88eb0ad615b446a859311c90fae42987cd0bee23ac03f807d035a043c1f587578bfe3a5a240c65310a61f342fb88eb00fe01f42408fa9035621ec0f686c18cca3fca240c47d0bee23ac36086c70e6a1cf43ab84a30936118e44888bd09ba106c240846309fd1c0e2fb88eb09421c0c40285f711d60e442cc859511aa239428a856706fe14e2381c8cf0f361c0c467807f010217b47e148cf90a63f32402c8530f9a16442d088d50c161e6c2d1832b1009214e633839110a6233c2fb88eb00fe020c25787450e8e1cd43958d9f114a107470d8fb111aa15ac7a3866311ca14547fa85389e8f17dc47583910ad63d1c32388bd0bf611fc29c836b087d3ec642988cf010601fc25787470e56367c4528e5d80fa16647f64e1b8b22167c7d588e49b3f020c03f8853119e12bc3a3872b18ce13440988d9e9bf3113430085389b3f0e44041807d08aa3f741b588d50b320fba231c47d0bee23ac30d8463074a128c4484c6790a6233c23e85f711d601fc04184d9095e1d143a187350e7a1d3c27f84a10946126c4528891117a1074240861b074a118a429c4cf0bee23ac42988e50cc61ca2429c4cf18ce214c32e4c678b223eac2c8872b0b4223542d1860b1f662012429c5f711d6199443d832d10a51ca62cf865c87d717dc4758fa91d0a21ea1c8c5f711d622441c8810f07d6198c47284170e5222942458fcb18ce1d3c3998441088a106c1ba88bd11aa14543128e5c98cf17dc47583eb0e5222941c8810f1122122c33188e5082e3f2c27f84d509ba22f431284708e5322442fb88eb07d6198c47284170cb21ca42268429084e3f3c46788bd0e8613642428fd487d70e44087889100fe020c03e8c6707d6229426884cd0f9a233c20684af0e8e1d2439586c707da194c0d64c678e5217dc4758c67100a367c452844d0bfa191c32e85a90b4e15c26cfcc67100a1ca4448848b0cba16a42d388d511ca0dcc6fc4c679fae1ca463388a51b3e3ec2633cfd70722043c4488c671fee386a7ebcfd707213fce18a83509b3f11347e787470de2367a7f4c5f7062e23aa7e9c60d0efd319e1f585f711d616442cb8c669c3718342458ffb0889367e2cd807d010209ca397c5a50bd11ca61c887291b3e112c1b5808300fa0fbc39786c71c3620142d18fe89c37043c03f807d1c360cac7e94fe98cba17dc475866510f63ea47e94e1b835a3f4a6cfc44b0bee23ac2c8859518cf23943f5c6630cb91ca61c8836b021e2244041807d114a3fa43948735091611121c8c8911fe61fac63385a1070f0e1c010839098cf1fac4488ff3114a122c1f585f711d601f46338fff0cba198c47284171901319e4488ff3114a122c041840d1c351fae4488ff3114a0dc44488ff3114a1fac24583eb0bee23ac03e808118ce367c13e865d0cc623946fcc4171bf51fae4488ff3114a122c1f5860d0bee23ac0418081100a1fac46a83750b3640046fc8d9f0afa1974332866310f6239419382b3082e400e3bf86790b9d1fae44888050b4214543f590010a711fae2fb88eb00fa02042b388e50fd6))) (q (q (ReplayFast.packedGroup 6 0x411c8078826a08f412c05f80c3093613cc251847d1ba24124826904f0c420e5c823504f865e2182826c32f10f1412e03386231e2d41260d185ff0cca0d440b18e96a08f02fc06184f300ce22ec27f874d1c82198429e8d94a08b019c03282faa08713441c4504184ee0b1a81fc4cf0cb940f640b8233111d40ee033806505ae0c02807c817103a403c40c50398a261552818c0631772093c6d3500f8836187c27f82c50e991be6341871b075a1be2336c5830b0a153a11dc66d04753ff626781c89a7b0d641d3839a8d77351c1278d3c8d5b0d7c1eb469181ea06840c244bf897e085a347c2150489060e18e826b0d1e060c00180110d211a3e35d86ad0dd21a3c12d800501291a4614486909edf10c47a1c3670c0d179e148823e8bc7178c32b85e69e77038c03c4c5580ce091c01580ca91db1e143ad852691cf18b430348db86123a92419c32b1065071632d81c51ede070a46bc5132061230e3968760915714e402b8ffc90b31454131858890671674049877f0e560fc2416c62d08e120a626c84aa87070dec1c18034904b166c19382af04e91f9e04580891e750b4e189903500361f9c169882d1052405c4128fcb062640d400d87e705a620b480b88250b2620cc332875b0eea0c4c42ac34f05521732416c33500351fce251857085a7199440a808b011220b43f788e705a608cc310822311b6182c28485a32066162c0d1864b0b5615c424b849d0bf2230c20d88aa8fcf40d440a87e7044615ba3f3c0bb0056091481a881506261f9c41687ef1096239a3f3d0350116021404487f310aa3c642d1858d0fce0a142c585070b260aa42d585cd108a14a242acf43206a215431a87850eb6022c0448f190b46163446b85070b2614a242ac0bb0056091481a8313011602244258f1910aa164c41248559066022c04280891e32168c4128285055221462e68fcb108b1d743bb4833811602242d588448fe702ec0158245062623b441987f3109708cc6c148458b46162a3dfc62303471994324401ba06a205442c880f0626006c087812d108a088c42885930346217c332900f1096224439b875f0a5a3f2c1ba8855107e188c2b286488f73104c2e741a38446214481c8844803740d440a8859101e0c4c042808705ce1ee42ff82230f7e21442c9801b0352217c30b81a31b3506a633284a10c95006e81a881510b221442c987b90f7e203c1898085005a006c422903910be199432584a3107e0e3420b8375195631540d48e68a073164c30b903786ee3f0a3dcc085010e1ee281ac08b01123c6400d802b044d40ce05e80bb011602242fd8623203540c62af8538a05f199c1a7502d881e172a815c08b010e133c26450298c461922813c4130605409630282e6a0473a4c28050218e7210fa80fc5a50cb9406e2c6858f0b3e171280bc08b01123c6280ac75519371e1431c4c95993632540ce8bec9007022c04485991e32200a40ac08501120b0c40a5009810a021c2688131038d3fe630b86349eaf18a423b4f438c2e184c4144eed817a02e404580871e8613cc2644d9b8c123bb23fbc41d0881150e0458087099a150a3dcc1ff0381150e21484ca834b150c3034181834a1f1c0c081a5005202e40a58d9b0fee126c3dc4d9b8cca1ee23fbc1a5017200a40a581810fed20e63bf86790b9520562d382848fef3fe43dcc3351065060640a81a5107206043dc83250cb60cd4304808b01121fdc80b877f0ebe3c642c6851b104a233c4144815830206946cd88150f8d366e0c0865b103f022405e80bb01163d5a40dc285017602bc16748158cb6021404482c30509060641c81a503021ee619a87b8830306940c0815302be20540ac901e902b00a405c814b1e8620540d24181834a060405c802902963d0c40ac335103d1f1e19a8814830302e4014814b10363f6c41c81a5010a021c0c081570f8e0cd480a90088f8f1f1c2468d9a830302e4014814b10363f6c41c81a5066a1ee480a8181010a021c80d8c98a03f0604042808719ee30440d38c94a03b395c1aa501b99fa069c60c5019841219aa80bc08b0112166c80c4815865a205240dc0290172043c0a58f431072069409683350f72206c40f8181083a123422087310e823d6e26c84ac9e87022c0438f42907320e480b8f5aa0333c644125017810a021c32d81c5029a071a7adc08b011204947ad5015891a206a6cdc089010e346c18e8d9a90730214043815702a2070233dc67b088106960d287bf024a06943df8085010e07040ab8085010e071c32d883905cd402e312864a9073022c04486030b19069641c900b202a06940ac8350834b402c0d29015817a02ec04580890cae199c7abcf570b15404e05d80af0595404633c877e9f933f243374ffb9ff610fa806c6091dd5069640780b90052052c41c900b201e217c30b8085010e0d440a69009201a068e0d28bed034630420d2c1a9034a3252807c625093619943254839901e0c4c197883898530684614500d8c121244246883f108a3f841bf88510b323bb2805c839065e203a804cca71a36068462e50078546084c1235005a002082c777862b05ae0b9c0a682fea0030a7c7f94ff780a2027a10dc9c306e626ca10cc2190436181a7fac08105121a6a7f9c20b048d3fb629e839e9fd30a5c0ef8ed09fbb039c13c809e9faf03b47eac1e501953f3e14e82771f9b) (ReplayFast.packedGroup 6 0x2e62601c67f1d662e8e0588027003202741c4819918612e6e8278dd0971b1e9421d811689b705bc26d46b789b62e640b786b6914f37cc1d98e0e8d6f37c41db83b51bdd136e5cc844909b6352c35b8d43114e09fc0588019013d229e01d8c23019e229c5c6868d012a09a406080b118052e360328cc101e6019c5c68d3a914f02fc0118199114d1ade22484db173202fc01186b703322e6c453c18f114d2e6e2248b9909b62e8c35bc065198203cc0338f4b1a75136e5cd86b7173211241d1806700ca10346c48ce31b6a03cc7a4824f051619f43538789090a382c3d684da986310ec08a46b7881a30c45cd8b990892019c0328dcd1b12338c07986b7067e0bac77b46b78d6e349406080b1058e0b3c2d38e0f017e008c65884cf042d30c65cd8c31081a349435bc06519c6019c6c48fcf0d6e3682625c6450b5130c601180bf031d300e18982c689b7073c07980d70076016433e867f0d4e1c4c7598789022a115c21d84db022212925cdc449017e008c0cc819b1736063c6924b9b8892069c0cc80b100ca00645cd809d18052e6e0cc8449034e02c40338019173602746184b9b839e11240cc8b9907660edc0d380d707462e6c62b8c6318e631bc32290470b52312c14b8f26995301940318172977303040588347058d2e8e0cc8b9b81623d925ccc063081a2f32182c62d06092e3e01f81a102292e367628f869717018c5cc8b9d074a2e6a5c3c06317a22f241d28bd897072dec1d28b768f672ebc1d28bb288931ecc224806317063a745dc4b8580ca018c5c683a5171d2e0e22487b3170a05a40318b83170d2e065d183a517491ece65483b30f662e2c5c08cac971732a41d98b8a99531ecc2248b851b8605a46544b8b8892234a3d9c3ad075211245c28e7b195511265c283a3004e00643d983890892413c5c583ad19692e2e03183a3004e00641c48449171516a62d48cb1868e3dcc7cd47b38f6632c4827c3a31947009c00c8f448f671ecc5c0c16917091ece5c280630f6611245c08ca3075a3292823c027003232ce2238388995f18142ff847a971318543194b85a01e0b945c28b89195e0edc6564b89875e0eb46594b8580c62e245c2500fa01e411c1d783ad1bb9411e6e783b71b9940c60318e2120620eac5ec4e21875e3882818c06317b938861d68e20a01f018c5dc8bbd07562eea7cdc0c101620b3a6aacd55075a356274ecbb7074a2eea73dc16911a5183e319860f0f051ece1d187b29cb30eb46fd4bcf979e37c66f883b31c15384e5dc8e151b99374670783b71c252e265c483ab170d336638d8ecd1cde3b44005813a97bf18042fd84768b53030405885db0aee16a416546858a12149a2abc2970d09154e2ab85fb0aa52e463f888e39cf618e246ac3af1b99234e6e688bd875237123d2c02700321e92453c8a719f2068461148a7834e066c60948938c221982446c2eb052e22f23ffc4c109e11fb624a83888f67009c00c83888db3133432e461f8d2e12543d94111a01e396408886d90c8a187c25083a3018202c40338063004e00643ff8bb91af238541c685670fda0b3c81847ff8746018c0138019075a0e943d28bb68f87018c5e0473b802a00147cd473780ca018c5c846d9a01e187c5ef8e59018602fc24d84f28c3f044472c8317208a1b64827861e8db3128c72c4111862a39642508665022219248298dea8c3f128c40b42378b4a14e2088d0450222403c72c849b018602fc03386d920a904468078e59094608dc0888561081a224a1b7c59b0a59044672c849b0222043c251847d0c3e223446988b506de227230fc1111cb2058c24d810f0cca128c11b847d0c3e221c4498889111e0e6420d84410ffe1cdc2cd88d48c3f1034807439985860d5211bd00f1cb2044433284a3021e105c443849b11ca2222088ce590946044472c847d201e009c00c823717060e342ae85670936105c45388e3117e0dbe20d861f0e76224211bc1111cb211f40328063110e126c0b9888903da3a72088d0470076018c032817303fe07b472c84a3201e036c23e8059004e006482d82370ac215741c68e150f62221c03787c30fbe224c446867f0222164c28090590e9e205c7f8822b06de005a11bce59208e00ec82d80650936128c80780db00b241746e88cd9075a03cc3d8806f1112223c33e83990cd608dc82c8816a0bb030c05f84f2a0b7396424d80c3017e019c82ac4f31b01411e72c80c3017e018c24d904697072e0c1d683b319512e0e0318b85074a2e0a826d0550fc138561d683b31b851b6636c87ec97bf018c70a83ad17bd39668268e588fdb15ac2b387df082e1fb282bc41b087d396672c83171bc93966807806500c6396482684790fc612143ef83c90ada104c3f64e599cb20c54332864b0c4617fc80590591d16415c828847f20a939660328063062e05ec0bc81251cb14166313830b2075415e033904d1b0120ae15a83428db315742b386d9082e20ac11988e29f2b0d647ca503d88fe122c44446d98aba15ac81e42b98db20ae2825c0c3017e0194279904b09e1415645182331031414e06180bf0c4a13ca807c317201e41346ef50519176207411987e2a09b030c05f806509e613c4312904b885e11da823c4f3177d38a60318bba9b2b365470a853d1c51403e8078645018602fc24d84f31bbd403e18b849b0942128c23e90452096)) (q (ReplayFast.packedGroup 6 0x17c7f4467581b619d25c3c0ed170d30662008fec980707942794bdb807e3e62259c42309652f4e2ca8faa84b70a4c12d4bcb87fa1e7a3ccc2950f311e4e01c87928fff015c3ff479183d21e421ccc667073121662d1885883530c640d44bb98b423f0225fc1e9097d08562a28214976b049446d4bab808a3cea5d3c1e91c7d2e961518e4c847714f411d4ba388120a940654b9d882613fa5cac20b04892e4e24c84789723166c4674b8d853e092a5c5c43d022d1a4e3498001001e3d1a5c3c34504092e1610582489707164c2934b818b9e3e4c31c4b7b8c0a0c0239dc03b1e111b2e365817c84771cec11d45e78412179a3acc75906420c944a04b778b3a288a3d7c7af185233f2453c3ad114d2cc631585130a9d1dee5988bd90ef62f72598ce211ba123b61bb8b3091bb21142e644bf821612fa446c0e31ed11ffe13b85350fd3083411347cd8852131a3e1c51f0069183e308860e8f67199c2f247a58216130c10b4791880a1ffa39bc663062e1922366c03b01b201b2345c5091f9616b43e642158bf6180410a861f853e091a26dc6130a1223b431a4449891a121c44b44118b32392a115c22b09b611241d183ad00ca009c00c84111e8a33b2224c22b09b610448278736882301945c283a9075a337a1cac1b301390e4e20e843e845f164c2e5422b8892136c3e18411045608bc1c9840d072916a67498504872b0e8c0b78063173a411c1ca8bb318962f621cac06317a60ff40418067174a03cc145828308ae117c82e8bd6872708bc11584110f8605bc22480f309b6043c1d180c30162019c031802700320e241eb843b088e10345d28b9d039e0e545d98393051603745bd809d038613045eb83ff08be187a1cac019074608bc013838b08220e2420685a1088e08ac3e180c100c60d1c1ca8ef316f50e5600c83a3045e009c0618411071210ec1eb822b0f8605bc26d844900c610341c9c03f094e03cc5ce81cf034e045434f86a70d662e6c0c28bd709822e4a141c1cf01ba1a5a11ac66706a508be26d822b00c608bc3d984110f861124141840d046a05bc5c580dd039e03cc05f806300463e1c76286cd03ee06640cd818f17250a0e031822b045e136c3d984110f8605bc1a08b8a845f08ac20887c302de136c22480631716073c141822f1f3609a419f827f170600fc0d380d10d150a0e26d8063045611243e18411170e175c1ca8401046a05bc5c581cf01e600641418bc501be0e4c040807d17563f745bb43938532016479a428389b6018c11584490f8610445c385d7072a100411a853d0c8a0aa407983590726156c141845f173639c41d0428389b60e94208847d172208ac141837311b90e565ed83a517950e4e26d822b0f86104411a8b870c8a0aa429e87e911d20a0e772878b0dc2095a11ac06700c62e02117c0c101620b2a115c4db075a0ea4224803b08221f0c0b780f30746030c05f8067046a223406b822b045e36446c38645050601b42d48d750f4a2e3424a869f0d4e2e6c2798d8e85070eb41d480671b0e0e8c01d80f3180508be02c8393075a02c411782831b7a09fc5dc4393839e035c0798f49049e0a2c33e86810d4e3afc3c48397072a3e82117c1cf01ae0e8c1d483ad01e60164322904f0b5236cc7a4824f051619f434087ad1da21a9c1ca878884570e8c1d483ad007603cc033822b18ca30d46428b8d0c8a1a9434185a91e923132115c3ad07520e8c033822b1b22328c6c3422b834e01f406b803b01e601645ca806d1ce6073c06b803b01e61e443c4822f04560e4c1ca8eba972b069c01d80f31e1922361d183a9075a35546518d62846b136c3e18411075205bc1d18027003208d46598d54846b10441d1904708221f0c26d83a9075a37f432280671b0e073c06b8449007603cc1d180c300b2009c44684cf09a20f5c2528df708ae020c1fe835b0f121a5c35486b1002e1c7c11a83a0911b10443e184db07520eb46fe864500ce361c06b847d089202c402c8019013a319403e81a70fa218e43c6875309fe0ffc22f888c8f4b019c1278d910f4a361a3d7c1a703363062208c4db0f862e5420884d508be3ecc3d7441189b62e541d18411075e0ea422483ad007603cc3e1810f017e02c4033806500c604440ba90311b1a37ec5d38205174606642d48ed51b752e9e0338d8d068a36ec12787f0974702fc05880270032410c1024b9980ca11e406180bf17312e56224841109b60eb41d7810f00ca018c31c81750f1a07b43a985048823136c224810f00c610441d583a708b62f145d1849117292e8e1d180c3017e0194013801908f20e245cccfc509e12e563d787c2971f1e1c77247af862e2312208c449021e0194031817500c611243e180f309b62f541fb8063017e02c43d78205171e019c5d38059052e0bac0ed84110ce52e3e03e807f16fa06cc5ca47af80ce018c5d38059068a2ed414580e105d6076c339830d0f5d1c3e1a185050ea61c3a3e1c063171e0e8c5dd84db074a2edc65187c2971f136c1d684490746019c00c8025171e403c4698d7d1bc23d246d487a50a6a111c11382811ee219725c7c67f1732112426d83ad00ca335407983a31d6600ec05f8027004600641c48ba30876316c08a8b8f0332063c68c4c2380ca05e25cdc1dd08be04ea5ccc4db075a22f226dc4db081a373235bc10f02f1136e26d86b71736) (ReplayFast.packedGroup 6 0x3ffc2d285170a72329c267865d0baa390a473c2d711cd390e1ea8bb8994f329c5868431161e00cc11180210b4a145c04f80b5016602dc13384f1161a11f42c485ab105a390a653c033044600842d28fff0a2e14e40188f4b1756027c05a80b3016e03940738267048e085c27885891e3216ac2ea865d037e3d4c2528ca71f1212940ba4f5386ca0f2c7a9909b2142426419a8f6f05ae43644164f6f89b2298a7a9cf531ede18b47214f5385ae390e8548db58c223b947218ec89b6713ec1a08bb3976636cc1d48db49a3706242634ca7994e346c5de8dab1afe353c8568f52a1d329b42468a74a1c7393c86890e2a1cf087c87050e58c56432c30350c3a152430a871c11f05cd431e1968a4ca163073c34b4987a18e261a080c101216143862d290d5177142de587832d216e437286fc49115554376579832d1585436e55d832d15d53ffe028822305a23ffa86cc3050949435e3168cb49fff088c02880850b4a14d42f185e90cb2435c7ff835f080e3fdc35680b10262393c0c58e2aa1af14d42d282230bc6087c29890d58b1a16f413350d3823e00d2868c2d905b600d280ac6092029432e16e90ca943f287c2458a2aa19f07ac0bd50cd885e427a865c2df006943264cc832d1351431e19783351325431611587de9b4b0a9c1234d359b4a0c7469a50c395520cd453550c1881a141285fc15905f542f65e08daf2177093c6c150b98c5a10cc16f86069d933b24330412189a238d401a8121089d42de2458ab683f307240e381f9042d42d626a861c9d930cbc1968ec89d5b18b475650b3955e138c5564eb7865a3ada589cb1314fd42962468a4e961f2c3c573848b15e52c3e2468b0ea137429484d50b1a14e18e43c2873307261bda857c48f155942b66d583411a9d1a4e0308692a15706f432e50a9865e0cb452d50a794be0cd454e50a589b22c12851ca8f14fe3a5453a50a18c3a426a080c639065e1e141968733149e0e4c52940ff81fe0404303508b8c22422a0fec1fd00f1361e0fe8d86a13f133c262509d86220bf284dcb0515e63a5457346e584121b9284ccaa119622a725b2cb652005425e21b84c6a12b1654806509385420b3a3d4c5951b3518763d488928bef23bc417861d0b2a17da848c019004e018c1c783c2a11f2b7c2448ae8a11b18ac2a8508b8c361874543508989a2113a843c487163531363048c4ca10b199c15f8354a10718a430387c38a3a1f0a7b2cf650069420601982269c433884294507f890e12345104f03890e3c0a83ec4931fb519c633586708cf719ec31c4f09849e3c2272fc30b0aca397a3d1c4a30f4541ee3ae8fca9d7f198c313830b1d7d41e631284970f4541de0298f36a0eb125c3265073824e12842274fa189b23e823b1c2730dea1d8a6c8c2331b2141c6119853e9fcf04c40e444ed880a13b221cc03308710fa67f383e8a0df043c23e8440a0db103c1f4506b854e1a3a834c0b709e53c0e30a8f02a0cf10c4727506585660ac44d35063856a282a830c2b3056226aa82fc3131dc10c662b58318a0bb0ac42e6505b8862181a5c0c41305622e0282ac30b1d493a561b8840d09163a541c9431989460c64730505389ba352a827c2b512f9411e7158051038d410e15a8980a0630e0c29c502386221932810c2b30b993ebe0b78fae9e531d547944eab9f0a3e4c755500f8f161da429f4f7382fe3dca7f7c5a51fdd3fee6f88ff1854e0912715c1c31c56071a182c14706093fb61b88ae29eb710747ad4fe98c2e184c53d426f856209ba589c48b14e92c3e2488ade961b2c4c5868b1f090a2c3a7e0c0b709d93df60438f7c9f57185c30a8a609f4b032405b82ca9d9701747654b158826103458a4ddb89a2049c24f84549b93376c6e483df18bd3e8626e8af49f333ec47724f858b5a172a7c1c4dd090e183a7b9c1ed03853dc62518e5e86871c2c1a14b3589b22cd27b4ca8f065e2c127b2c62b0a3e181a724ce490c653d2e2d285130ab614e27a4c49f089d3d0e266842900ae014c2294f3b8b361d5279ad0210ec136ee6dd86329e4f16641bb8ed48e1b1d743864f1186ee3fc2222c4450ec13bde26e86609de71d943c14ef18a12184c7254eeb9e2217a276ac60d1ff53afe2b086489d7b0fbc46185269d3b184c31a4e938b561792740c04f014539ee1b28f429663156c2a985e316621de2733ce4704e53936049879b0e5a0fba71fc04f013938867248638888b1ce42224e0b8ac6154a64dcff1193536260fa8d889bef101c2f244db8b32136a6f9c47f167537c6314854e9ba313748114dc39cce14a26ddc7850e8638c26d0c6230ab1363e31485589b1b3e942804b3589ba2cd244ac22b112921861158860917f137445f4c4d8c2a31326c4cef10c65361e0fc80ca9aeb18a42384b8f8e721d821b3c36706be14e23d4cb8f0f51355621980349a9718642d686609a77189424b847099fb36a469f84fb1b59337e25183c0961b121c2488b0c998310744144cb1883a20a43088cb0996b10cc3034cb38e821d32658ce810c6932b624684448d971b2c0bd4ca3865a2b62642c5650aa131ce3aa8fac8b5307d42d44c65861a0bea631c6111b35315e15a9002910f08ac4434b138916123423f8b12989b121c7754183851a060a625c0571f0930d60f58f829863075c75e46e583ae1b925c5c04317151be606d86f89853)))) (q (q (ReplayFast.packedGroup 6 0x12dc0c946bb8d762e7a8c0c4f11dda032a863c32f218d45fe2ce8272932b0cb44ca517d864e0ca44864a57865a295a5e4c3ad074a2f228bdc04b00f145e625a9146907f0cb441f51778116022478751758826141264cc41b090611023d7c7af19313d0604280891e81203e18b90748f8f1f1c40751738b461f9a8b8c5ff0c06153a80dc0bd0176022c044901aa2df169c3f5516d86561d528b5c5930b9945a640a90349cc713047314fc38b263f0a461c59907e2230c2964f339e6644528b3c5091c59459606d90ee8893112446251638b4641c628d85888c431884838516184962e342f04fc786161202380cfc70e01457e07f8034809b0134051515d84460b228adc40f0b9d3f967f28034a1b3102486c5159885e3ffa8a8c979056a28a2056c05b01b20a240564ea1884e18b475050b789b2224a7c4c045216d33de28d8f88983f454467b8c1ea2af134422951558b5a18643b951538b723e5a8a8c1a7183d3436040807f1a19299e552833514cd08ee200823aa29f033c0384f178c1a1d5264ecf170b8932665fb8c99033a327260fcc1f0336304267bc1a119ed3e4e7c985ce9877093c61d514d862605ea8a5c0f70275086610c8266a2931a8c08c5147880a1ab28a2c1cf1dad450e2a28606a28300e40374c0f810201fc607513f87f61004636421384260a8c122513d9e6e44ee16b830700a60b9a791c2a11e4613ba889c5a1222544e62d784df0cc1092e153824a8573036415c8070a0eb189483a5137a1a200d408d82e68cf7106c241867a9fb30b5c7ec5135825a127c2285133899e1faa898c40507ad44be2d688cf0eb621563ba8854a25b103c1b988458b962114295512b85ae0bf22a8c51b0aa137de6fb85bb0b0d44a611482fca24f0f542625125886611da891c3071d494486192875498e718241928c72846b0b0c11a511f80ae3aa27ecc3091fb143ee24190fb0c71447629e8dd2a23707840c7511981c20a541fa807f0d2a1b4418e825e9a7b0ffc69e511787ee116c69e511587fa0d6c1cd4d9f8076367a889c5150b111f3626687cca2233ac411f486b9102044431284dd10d5443e196880a884b03cc21284649e930f2c2c3488984562222632c06700ca3192093c4d1024e3d22886c50908213b5e06b81f71dae01ba885c3a91bf922ce26e84d911654426115910789ba2222882c37f1fdd440e26e881ca20312346c64f939f2618d2180c06700ca180c2fd8300a1ff117c7a350fd8b4e199c16185e0a1f71e143999056a07718ac81d50f98f4e43de3ad8fca9f330ac42cb8f98a1eb0dfc46b50f388ae112423f88ac8d17186434546f987ee1be27c4c59f1f1141ce268907297b703445ed4db3899e36ca339c05d0ce50cf60e8833c9ebb09dc7ae4cd980ba3362878c1cf194d43be1d9803d00dd3d1e37c83ad1cde1e2400980031e8d43b60248e9e9e77182c79d50e78c161d52160c2c1057a032a871c14b05b60b9a86cc2a11fad435e2c48ba50ab13f9686590d6905b051c41686051fc943262fe85ff021942de071809ea167145c1be85388307034c0c1509f899e427a851c62d08ed428630185fb05fd427e84f84cb1f2207a4065509b8c561552589d0a31625009e1118026a133078410b509788620da282dc62d20b5423e26e83029f430894871492385ae248a6dac48d110d0e162de85e90bc90d4e8478483091e2b82090c07902e9009e6da90eb1f42009c0988f7d212e3fb41a981c9070a087c871816f0241425e7f68453085a393a7f6c37d0856114a7d0c86104560cbc5da88169f1316e42c44cb58c5232d27adca09065a2862754c08b21b136d628a85a51b6a22ac7a94e43824a3aa26dac5150b4a009c32e85d50b1202245dc8353043e099c06080c91b6a0f5c018812503f136d66da8e431c9d3b26197832d13cd387e05780bb058d36d608f818b038d36ce0c59096995b032487645e9853a0a842c441fd9f9e1622080c8ab1771009e268802721d642da013c02721d617a2013c10109a2133c32c90eb0b4a145470f90e7044a3d4c2f281fd0796022c86483d70b56009c84c86390f1e1c446da861d065a3e2416b90671b6642ca080d0eb09a242dc87581010bd31344267909a8203169432c90ef0bd214bc87586390f06390426884cf06a618448508ec90c1e18e43c287430e662184656810f0382021c0bf810105ae419c7d04101a14e04047ad8feca14319647494ec9976a3b2284cc60921324284191859d18e542de58790b7065e2ed4851509b976a426a656c4d921b63fb465650ef89a2387a75cc0c51d7143b605b82c6a1d707fc86f50e78b4a16ec6fb8bb8a1bf199c76f4e1f9f9e169428a8f530b12175c4554e019c020f9470f50d986be00d2864c35f1bee0f5a856c48d21bd329e079813a86a7329c0ff8223009e199c04f80e706a53ffe1b283d6994f02147ff8ca71f5f1344098845308aa1814214842b085a0b9c7278faf017e085a851c49121d1419e83388e6a137426c7b4832f09b2428a833d0d720cd36ae5de8dab049e35fa7e0c0b31f8142a60d981b702f91cee127873a994f329c1118fff0b4a145429c804f013e02d428a84cf0b4a087c32e82670baa16226d9cdb309ba3be48644f6f88fa11e45864ca7994e088c0278f6f1ea542865068cb114213e265008cb113f93dbe04f80b707ad3d4e28a90e6994f) (q (ReplayFast.packedGroup 6 0x2fcc26084f4830f041c0c38be08217042c0068bf905462fa40409193053e2fac8e8810717c201740ed869d0e461a5406480f103963cc434b469580e22f8c5f884a709822f2c5f9410b80e22f8c0858031003a008c014802f048a091c872854517f5151e2048c0284c310147314249880a04fe26083d6801b47945f880f1020e2f8400681dd08be464c09f824d239900360068be705d2041c5f081dd005e09243838244801b041c5f082eb17e209845fe853d020e2f840ee845f232603c48f2800d027d09860838be103ba2fc422f919301e2479434b824d8102020c8e98be880e301c45f3810717c2075403f8bf1232603c48f28bf507ee0bac33942399e3a2fca038c02f00e208e48e8861f17d508e60bf8071049a00bc1308238849b2fc40838023005200bc0e583f308020ffc5fe8bf9054e093406582df021a10dc2198fc080e347945fd85450a9201c45f88bfd080208e60838be100fe07540c3c0f1232619ca038cbf117fa10040838be103aa01fc02e919301e200c401782e90a8e2fac8e8824504261a540648be90d6a0c740c384a71e01001603880050471151e14f802f237d09861748248820f2fc4372810717fa0a845f582a717ce151c0818be3054a2fa418e820923a2464c5f6815b16e2463c039867d0dc609822a3c24f23a9041e36886e5020e2fac14f8be700be040c5f1879f00fe464c8e486950a8e2fb48c68b708da3040c5f186e5020e2fac14e8be9063a0a7c5f3820923261b441304107a32e2f9c0178105020e2fec5f682f10492152c8a15197a3422fc23cfc103232d1b968dc8be700be040c5f1807f2326075c8f191e50dca0fcc20484070d3a2fc45fc8bf30e4612a43cf46e5a3c647940818be323722f9c8d786e523ce2fca372d1e323d22fc48f2810317c601fc8c981d723722f9c02f8105020e46bc34e872306b6017c0e583cd094e47ac30385810dc947ae23784f4a3d3478c8f2810317c601fc8c981d723722f9c02f91af0d3a1c8c5fc91e917e612a41e6835b17e147a65f191e780be160c372c6e517d1478e8f191e5a38a2fd28f1cbfd23922fc45f691b917ce14f402f810317c601fc8c981d71da21a04766815b231e386c5b851b9a34a00bc1225193a3260a6c5fe51a9875a46a45b85193a3320a1c01791b8800f076c02e91c5000e478c33e86810e2a1a9c09c801317e20fdc3c091b50a76464a8f1d1c523c301bc1d68bf0800f076c003800302721ac4800871f0a761e045f851df87f60a6c76851dd80be2fa4040867d0e26476e5f691d983b639645f051d7880214f41ce51cf81ae01ba78dc1df08020a5404091d71e3614f48e74f1b81020a542008061238a1a7438f87130cfa0eb478d51d780c2471434e871f0e2619f41d6853b1e373c6c3c0425f853e0b2c13484050ca22fcc78e87170da209dc5f482950cea0cdc12f46518a7619448e7d00117cd194629d853d0ca22ff266cccd90735471e22d8c528397072c5f851c581b6037c8e75199852e2f9a70dc06f000e0e723cec3a51e5d072e5fa81cb17c2078c5f281eb09f62fe20e5cbf507ee47145f381cb0f3a2f9406f919908be2fe40f48be31c360a5c17591c6a3332fd43ce8be507ee037c7a38b7123ae46623cecbf507ee47145f391a303c207945b88be317f2036c22f879ca3af2fd41fb91c517ce116c8eb8be5234607845b88be301b61e728ebc4fd17e947562a38b70a3a7160c5f951d181ba03648e7cbe523462dc28e6c65f17f9472e358871f073d46e68dc8246a39310045f851c780fe19ca8e2c0c52387236c5ca51c184ee0b2a8dfc2e9048946f622d813917ee073c0b78be48e1310145fc47078a762fd41518be901020a7c5f582a717fa017414380e107f6172434e87090b6d1b5e0ed805d05d60034768813f0daa004411f400d8016003436b46c986821c4c364869b0e0e0ba41788f5517c22f8c33981f701e246da8ddc45708be46528dcc54917f546c629d85c50bae2fea8c8cbf9232211648d88bf6a36f06640c7519197f2464438a91af019a0e6c007800717da01bc178868118522f9a8dac08105263b428d9c15717d946c60af8beca35f2fd41fb8bf0a35b2fb41788be695930d8456451ab816a02dc2e251a9875646628d3c15917ed46560a58be09feb0d145f6476b875a0eac5b8816d17ed1d2e8cf8be7041603843b58ecd0e96100403091950a76401c5f48ff503b62f8412491a585e22fb28cad1950f011bae14a825d0dd616da820c29d2081468e0b58beca3432fd48cfc23b16e246765f6817102d62fdc8cdc4fd17c946665fb817117d908ee0708299049e0eb411d519783ae2f8a8cac35b17e60d645f7835717f6197c5fc9147097a312a8c9d00717d146465f6918f82b6057c5b883af17ed39660e88e58a31b035c72cc15717c92f5632f8bf88a8f056c5f641a58a8e06925e3cbd51cb22f1a5eac3a507522f5264ac42708f5307e60f8c94a317462c53283351545462e1978a67865a295252bca67065e295a8c4cec913d20cd44fd4cc3998613dc66350a5a1864624196832f2149462624690a683ef035c0fb5187828a05e268dc4cf1a3546160e7845b0279460e0798672a1ff015c1c7470f86521c3a2d4c3290b5115462dc855098a71a5c66c8c3b80260e6a5cfcd7d1a7236046658d7917420fe487f4b7f98a630ec5bf44b783d2) (ReplayFast.packedGroup 6 0x20c5f9808117d2001405b8bfb200e2fb42a2862b05de181c2618ffe801b001c5f081db000a033405a810716e2016c7688ecd17ea00345f78ff317e214ec01b400d800a02c4057800d17da0bbc179820b159101ce174800717c2076c00280cd020e2dc402d8557049e2fec5f58bf5000701cc38986730cfa000c8f04073800a2fd40038be1019a041c5b8808100162fa409c87ff1cde2fbc34190ee800f01cc0a38007027e2f9a003cbf1030e1c54002800701da2f945fa807308ae03340838b71001a0eb41fb8c19222a2ff45f9858317d20a4434981d31cb2151a0c3c073000a041c5b88007030e2f9c17886290cfa2fd406680b1015e00348778bef0ef2082c17b8ac8830f19f4002800717ea01cc22b80cd020e2dc45fd8bed02be2fdc1db90ef17de1ffc5f4829117e20fdc8ec8692800f041c0038004827f01cc0a38137800a02d45ca4073801a072c0a591ad026e2fac5f8800d0396052c00280cd016e041c5b8824f17ea0eb4039867d09e6464209bc00517e200340e5814b235e0ba405b80b5026e2f9c09f853d23622ff209fc005019a041c5b880ed17ca074402d8f9517de2fec3ff834717d104de00681cb234a052a077c487091a2ba2003d1b301dd00165f88bf5026e001c5f3828b020e2dc412791d1039608ec00283ad07ee2ff409f8be901120a94065806517c2076c3d6805b0d5d04fe0038be701020fdc0838b71075a04dc145824f23a2016c8ed86ae800f04dc0838b71027e0a1c1538bfd17ea0fec2e48bf10e96001c29d85b6800f041c5b8813723a204fc14382a717fa0a8c5f48bf517e20fec0408b85000e2f945f6816f030d04fe5fa8bfb026e041c5b88bf107ee3fcc29d854917fa0a3c2e4874b0b6d04de5f5813717e20a4c0e58bf504722fcc09f8be901123cb47958be700ca2f840838b7103b60a5c33a413f97e20a4c0838b7117ea08e45f9813f04be2f9a09fc259047204dc5fd81cb042a04fc2c7425f8522476c33a423997e22fd41fb810716e20eb48e2813705262fec02d800d0396022c7958be70472097c2ee8be90ca22fb45fe91d9236a3b3436a839f0f32115c17482eb232917760e58f9b1e59097e09b81cb01163cac5f38bf10526097c5fe82a1019601945f085dd0b062fa22eec3f7020e2dc48e2805b17da47641758347a36a1b542f3425f87ee041c5b883ad238a0a4c02d829917da0d145f281d104be2fa48ee91b51d9a386a12fc29d238108e609b81cb01163cac5f38bf105262fec2eb8bed04720b0c15f8025003201941138be105d62cc4183882684732fec2eb8bfd17ea176c2ee865d020e2dc48208be91e362fe41fb91c5052645e47ca8bee826f2fc41498bfb020e2dc406483470d2a04dc32882cf17fa2fd42e3823917ce40042b1855b04be2fcc2028bf91e3641045f4425f83960f645f78387088e13445fb8205233508e613483f304ee2fa410486ea826f1a541f98293020e2dc412f8be71fea2f9406b8bf5026e2ff4204840704722fe45f98ecd010630a209bc10716e20a645f6827717d2476478d8675026d08e60838b71080e08e45fa425f8d2a0b0c5fd90010a922ff412f8bf48d9314d41c3425f820e2dc412f8bf91e362fa412682128d2b0a4c0648bfb1ed60b2c5fe8bf5195a1b2434a8be68d93041c5b8829917da0d145f281d10cea2fcc2028bd48d2b40043bc855b22790d1e0648bfb0d2a0b2c65685db068d1a5614080c917f619742ee82cf068f0d1c5f646518bae424a149c29317ce2fec32885d70d2919461498be717f619447b586948ca32fc41498be717ea09a41fb86510d9209dc5f446c997f247140838b7100b60204148820903be3b6a34acbfd0a7a2fc2149c53b200107de1478ed0826f1c245f9407187ee073c1d5845b00e2003c6294071875601c2083d19d17e901c60e7845b19b100de1fb83a51c6d00165f88be7051601848e283f3016e00340e5919f17fa101c2048bf317f2020c1ad91a9006e1a6c3898ed11d6219f47668bfb073646ec22c82e917ee00141df8b70806f074c0ee8be517c2468c0838b71026e4452003cbed006e2fac0038bf4806f0a4c04081d101ae0ba4033805b001a072c5f686c9041607dc01b806f0d2a2fbc02b8070806f019c0068037007a2fbc038cea900e107de1a081f68d2b0ea45f841f7801a072c33e86830e0a1b3c7aa81f7236e2f8a178c2f11719151e61a8bf885e32fd4126cbed000f0ba4178800717c1061e5fb83af170a0bc45f0845b03b6314a09fc2a70a923152085c2a70a923fca083c459234d01c65f983fd17e100360188bf100e22f8c00683f307fe0ff409f8bf8801b2fd4006810717c9003608591e517e2468c3b58b71001a04de38f868700e500365f8876b030e2ff40068bf9026e10240388be30062445409fc13f17e5042e0c38bfd02162f9c0068bf9004600a40838be5234643645b8824f17d5041e0c38bfd049a479409b810717c2464c07890b0830f04dc0838be102162f9c8f2919317e214f436b4137a3ca2fc40838be108ae042c5f3800d17f201c45f180f1030e073c09b8be52346151c5b8826117fa2fcc29e835b17ea1e0438d8e6f237a2fb20c3c10717c2115c0858be705d6061c0838be1232603c4339800d17f201c45f180230052072c0418bf3080a13047e080ca830f00345fc807117c6072c06481870106))) (q (q (ReplayFast.packedGroup 6 0x2eac7268c5b1a9a2f6c0d3803f22921a32035c06b049e37846be824b1bc637341d784011bba02b40eb81df03b634646ef8cd508da23aa056c0d900b60a2405687770d4a004408b4e7981020a247684c41810201f4620444586ee11142a34a438b3216745214e6389b23a5272cc60b0b26448269ecd3d0f091fde24687f69c9b03a452c4e49882e16a2723c40707ad38de0a4810c9abb18b46ae4e1b8b863e5a6fbcfff08ed34d62b78d349abb0a7c23b491b92360cb419a891c9a7b1ccc3fb4d1b891a2a723b5c5ad0b6d0b7e30182df206111ce21784631f1e11ca265c76b099504ae1968aac823b047409580349967165c8104c558b323c4236bc6290dad01c606f80709853186c77b4c278b264552056c081015930662cf8df68307075c0c14bcb893e2f2a510c66514411c1633387048b1f0c442c7479d87ee1e7228ec6290a39303e13d8e9a97fb033c8a04bfb8072453a5fcc4951d41116622c8d3c97ef124c7f141e1899a3ed20d8c1b103c12fd62d08f6c97e7167c8a94bf180fa303a0cbc1e7032d17de08885f697df184c84a4bed80c643b25f5c16f217d2f3e2cf90d4970316745c04bc78b323af219ec0dd06790e162cf8384962313745884bc581ca3e721cac0e507290a8e26082a29787014c74f4b7b83aa452a34dc05d03b61a6a1d8c5fd16f50e9e1d88bc7075e0eac1d38bc487632f3c5e183b507622f325e1cdef076e2f0a12fc12d04bd2fa62cc875497cf1ddc18f470f83ea1c3a5f2c5a71ef52f8e0f68b8897c313546c64b899cf22e225eac2a71729109620d8615091a18cc88087850f061e3439982c50ea6326482b8465084a13fc02181cf0226037c3518f508f7f15943df4bcb82560e04228470d97221c3477c4b71804e15ca2dbc5950b6d2cc687c8d4a946b18347e4444d86f21132512cfb10c6928863118e82943f16b42848620943b0ca43374a1b8466362a4f7c5651ee10a4e333829284df165c13749ed861244dc4dbc1291d49242e84f83d3019613a468d4909865609d60498e4704e9177615885dc91bb18948ac860690f716748b6482d8b1a161c15285c4851716b4145477781023b6a3b3c5ad0b6d172e7c481728a830b5c833435d91ba0d742e5876708fe1ddc2a08a1d0ad628ba2a0c7771d0e15047ec88510ad60cbc4f94777862e1ddc23e900b0cca20b42a04851865e27aa416cfd91d911dde2c9847f143a159451885ad10a1150650585650a8228523b3c5cb11ba11f450d856b0aca289451386190b5a43e477b8d4b1442135426c8625144610bc23845cb8b9612343b389ed066a27f23b3c5cb1fb241fa2e5ca2b08fe28d47ec876713f10d7646e835d091a11fc2e58a350eee3f644fc477786ba23742e5848d0ecf0cd450445cb88fa172c31185651d0a282c15a89768b9711fc23e85cb143a28c42b58a2f12f60ad4507830f13de1986119868a8b973a1c2e590431429172e2a082b512ee15ac4bf85930b5a43dc3ba87a70b9613dc6a545419d0e11f4505856b142625d42c98509062e16b487c8d4b09aa13dc41685cb13d21ddc3b3862086bb0aa446e85c7143625e48a882b7055628341ae856b0aca28945138e87144243e4829435d91ba19845158a270c2618d43c186fb1c821e2c3b4907f090e25e47ec89ed046621ec2d585410a7e17d41ae82ed03b644e466c487b944e25e41748233170a0c4c43d466191ba286c515907f0abe28942c98909060a27b430b8ff90f0a1e2c3c1875b0cf239043308d8f0a0e14a2330c5ab0b9613dc3304909945641fc31485490a8a0c4c17890d691bb122c24883a3143e12145108e87141a0cb44fe4845890e2e22413c47f026d1ffe7a68f0e8f5b199c394479f87ee3d1a2e9c5d90ba61972181c48509ae0c0a125c54904951e663cc890b064224223ccc327064624ba3c0c32b064a28223b5c18f032a07a4262421b84361dac1b889b68ed70ddc10d471781ca0282054c7170cfe0e6c054806e8e9710f408c470981ea367a355c053009e071a12dc2090d56096a383c2d712463d92382c5a70db1064607e81908dd735741ef8c2683c303f40f081908dcb10dc21a8e4e8dc7434430346d7893211da368c5590b56183a367ceb714c11abe2ce8599146d1a562808cb309550fa620683e9218119d6724852c838b169c0e24651805e007411345dd8b2e16b446e8b908b6f104c2e5458f8946189c32642538c6a3bec12945578b7a3c922a3c3770a55147628e854e89db1654337430585ae0c121cfcd9d063a347a1a3c2d7060e0d3c1a8900505f90bde1948321126d0bce04584051fa90bc632b834e85df18ac17f42a383d213b214fc5fd0c0a0bfa14bcda50b110a4e161834e8517164c284884484bf12547ed424d865616747264239865616740498e66842b0dfc22886011fdd07de2d5911283a7168c2c341cb8ac643f20c3c36b0a5904de20d8377087d041e00e811f1c5501ce06e81f6801b19640e44007853e1de489182c6800b1714203858c8007000c8cc8003020e2dc41468beb17ea09343bc4003a35e001c5f08005019a041c5b8805b03b600345f58bf5026e2f9c175800317f50036006810716e2061c127807304162f9a0c3c005019a041c5b8800717c2076c09b855717cd04de0068136827f02d41224073800a02d40838b71049e09145f3400d80e62f9c006807f17c6) (ReplayFast.packedGroup 6 0x94c1098b8522260e3e8b18f3685df0a9c8e1425391b604fe08d813f05de05941298133067b0b5c17f42ef827e01242c7816500c6082c88f838f04a6073c02e82e9077617fc31582ef200e091c6d280bb018a0a1c2f183831e6e09a4092888d07d637845f883a9079e0fdc0388d3506790f3e70c8da31c0e446469343a9875236da129c14f05ca336a09fc38f02c20eec105822900d2018c3bc8245170a053c71e828702ca0d344f786d7027e374c1d4825308b6379a1d4cdbd00e236fa129c34113522bf47d58252871f05840b28d5285df40040a782ee86db145470d882c8523137459c420984120a4412e43638b46148c132858884b7076c0eb81d11971079e2b59074838f10dc086415d81122e8a09fccf109fa33b208bc13f00f1044e031804722bd033e0c684e908c5026e025838e80db37b488e8d8280bf01247bf4043865627f2003cca50086001c7c78d1900ca3a941738181041e0b6c0368da91da63f3c3bc8c5b1b3235f401f81a10412017c04d8357006a015c6e283591b9902b606280b303c63ddc75c409b81ea01fc338406d994a010c0038f8f1a3203d403f828d03ae01b404d8c5b007e068406981831b322e947e68d7d054a017c6f181130d3e1c4c2008dcc80db010c0038ca500da3e3c68c81d7055203d40568bbb02aa35341a6819b01ba0d044978eb5063a00fc6cc827b18b502b607a803b01b21e5c0378d4d0cfe3acc08981a1019e316a003c043015a001c067c0e51c7d001e6528c5b007e02b466a80f30086001c13482e705b6446c68c81a1019e36a40698362819f02b4021800705ce0b6c88d8d191d4a09a466a82770ef2366412d8d7c800f329462d803f015a33540798043019e36a407680071afa3e1c3548eb3022e044a067cca518b600fc66a80cf174a3f346be80c505d6057468c81a101e639cc761415d80863e3417340cf98b6329405680431b32033c08bc1a11a32446c08482e6819f09ac0698ca5007e335407983628137010c027836d013502b66528cd51a9a010c75280ad18b6033c6ee811702e502b601f81a7038d010e65281991d4a010c6a6815d19aa02b462d803f038f03440e340ad82ba02b4021811702ed0576021815d023304640e0415d808635340e882e7015a18142ff8ea506da2eac0ae81271bba079c68c81c30cb20d443258f8904f609fc6cc8da9063a0d0468d8aa883cf0e8c031819703ce23ac0dc84571b9a11c403084c109ce46046eb8287010644541fe8ecd1f123b4413f80dd1b5102b617382db041e010c6a68ea5033232945dd803b01ae074405681c719aa1ddc0c08197099e0724027836d21a202140dc8197186a377c4758dcd07fe115c6a68bbb01ae0624234911f079e371406583a9050e1a4a0e3c1d101e6044c75a869f06821a9c6d48f870ef235f2056cca5177600ec032822b038d010e02180ac86db329405a80e701ca038c6d48d4d177600ec1b681991d4a0b9c30285ff0d1e3c246be436d81ca353465280e3177600ec0738da9019a19ac66a8f8f1a3203d40cd81cd06d919ae0728d4d194a038c5dd803b01ce36a406680b3039e329407982e71f1a34640cd836d86823ad20e3cbbb033202b435080d71a99045e07183bf1bc1033e446847d02661ada021cca503323a94173815519aa05b40798ddd0086316c08b803f04d2044c34f86a30d4e1a3404a80a7194e116c6e6404382da37740aa8cd501e601740748a5907460b6c10780490332018c04281b3006a34641ab8f8904f636640218dc5223e375c6e6845b222a39c45bd404380fe010c5c5869f0d6619ac06782091af902b65dd80ad194a00ec17382db041e3a940cc80650eee23ac0d9815908ae316c6ee88d517fa19f433f87151d661d2c6e2911f038e375a056cca5177600ec752819919aa03cc05681131a321a7c35386b3019e3c146be40cf84263d7c6cc40ad994a00ec0cc80f302261a9434186a30d1a1a7c02d82e71d4a06cc62d807d019e2ff404a8269015a1b346d48dc51f9e1de41b68d99203235f23bbcea5030201946528d1901ea01fc01d805b05ce0b6c107819902261a7c3bb80cd019e036462d8da9009e09fc0038fcf006a35f46cc835720311dde652803b0332346407a81130d4a1a0c173806f00da234c366c20f00ae089c29a8de08d432eec6528cd501e61a820e3d1151b99045e17382db022e071c3668ca518b600fc1078603033203cc3bb8d4d039203440e784cf015a3ad46338da9067e3ae23bbc0870092018c0cc8227070607fc7f780ad059236a20e3c11718b60b9c1078ca50382071c0aa865b0cb233540248199044e07fc0568da91cfe0b242b48eea822f316c0cc8ca50eee045c0e0815519a91dde62d8ca50332045c366ccd502aa04667fe8196822f395c6d480ad81e6034c01f81130d3e1a8c353868d012a09ac6cc8ba51f0e35f2036cea505ce0b6c1d1806b0876088c65280ad177605746ee843d00d902b61738ea505b60e8c035843b044637341d4806d870e3712035cca504d20e8c0568bbb007601ac08c8117033203cc07a8cd51f1e3462035c269074602b45dd803b0d461a94346868300da35340358c5b019e02540cc81a122363462035c269074602b45dd827b04fe36646d4806b0d9901b635286830d461a3413483a3015a2eec01d80d717b601b462d827b04fe36640358da8815b)) (q (ReplayFast.packedGroup 6 0x17fc0d4815b030600d41be806b06050d0602b8f7e867b0a8479f42198b0e16341528218860719642bb834f1f9e0e7a051c355178a0a12035c0570526089a00dce8b0c0a04b40358453099a114424a847d22ae44d41898ea5003617fc0d482db02b60d04112822301460cf418183a9126e280419583df8b3a40521d4c6090752294449a89ff0c6e21ec3c243a98c2a18cc3c287430c06181471883cb06d10c0e55b893d15962b4c5048781081a024c2ce8b5706050e3e1b9867486830c4c7458605025a01ac8ab82db08a613340ca8451092a11f489a85ff03523a941a0838f149a2ac44988aad155e185c2cc84d71e0640340cf8b88871f04b40ed434195b22adc49e840d06e6230c69081a1195508564538bc917a101ae189812d1d4a006c74585ff03520b6c302815b00ae0cf41bc806b156e076e206800680d70c4c096815b1d4a3a2c30285ff05b6006c02b81db067a0d7c1bc822306d601ac5268ab10c2e3f0c26d8ab517e62aca035c313025a3a9474582db03b610ec206806a83b704b402b83131d4a006c74585ff05b618140ad821503b60cf601a822b0679076e02b836b1d1617fc0d4837906fa076c5018ab115b2103449c860910650cf601a8bed00ca20ec24f8178842b056c02b8f2083b704b41898ea509a23a3c71581ff039223ac2e54183979644dc1bc86a082b70b64745413f8ad60dfc24e86470cae19646fc413d89a2115208bc5fb0bfa127473b41138b2a40b203cc49f0429011e0238078820b06740c140dd961a379a068cb13065e2c3a038c20b009201c408b8079016a3fcc1fa804900e2082c35b811680e301c41438ff3067a2e52039cc6d1c0a0f7c6f74071820a04cc03883a9200d01c6335804900e2157c2a4838e80e3041403881dd02b605941a08161027e0e8c105861f170a091c6d282e9018a0fcc03983f901a2117c09d813d01c2037c3588d4508b23502068c0d101c21d2a068c3f903ba096c27d8cf880e7378c6d48dcd0806077422f813b027a029406e86b11d8a357c38f807280e3056c0b2834102c204141d1820b00e2034430f8b85048e044c0ed8da901ba35321f9c12507d5076e0ed8dcd1bba100422d813b98a6003c66c411383b605940b0811301c2037c69f411382ca05840998d5d0192031409283fb05d2096c1f584f319fe13f469940d18cd6056c024820b00c6152c2a2811b024a0b8c366807100920e8c09f810502b605841a0866b0a76152c2a2820b024a0b8c44680d107f604cc09d81cf0226037c0b2806307e60ba412280bb018a0324346869309ea37221f9c05d04b60f3c34e86730e3e004c1ce8d2307ba304a1e7c07d0106305212dc07f1d95044e0ad820b0cd60b8c2a2854b022504ee09d8d570227022c3038365022504ee1ee83d9184103460688d591ac2181c0b586ea81a3073c0688c6d227e320c640845b0276181c07b8ba7182d03460e7807d01a2096c6fd8def0802471a12dc07d07be0a9c7068e050c0e05ae25e84051ffd01c6335834102b60584082813f074605ac2a585450a920494171888d00e238947118e111aca37fc643860708b6073c1ac80d107be336470e83f3097a3ffa038c25b079e01c470183e519190f3e6fa83e518e9096e6ad83e5185505ae0ad8165068205840828133027e0124105861f170a401c1238da501760314064829f1aba378c0b58de901c20ba40b283cf04b603f410b84c11ada01c470b425b81c204cc12d86710eee0fdc6ea477780ba19cc76880f71d8a34a48c28d008ce3020403f8d0e879f059409990a105d2018c1b483cf006a03c407e825b0ce613cc338416b82d637020c8c0871c8a1a4c0c8474b81be350a366c0870d26065209dd1cb027519c6040807f1a1501ce02e840108b63cbc0398d588cd704fc1a083c088b31c7c22c454d9aa2317c0ce8d1c8683059c0adc15b0681147615782b514910efe305860d16590ea61fa8212867b041409983f4863b38d422942a786b21a8a0adc13f054e056c0b883c0854f236c3354253a0b63f920b5c3a91a91056e024815b0abe3cdc2a4867082b7082c3a5410584160124031833d02d6053c0ad86cd05ce041416b8245030244dc06282a70a3a052a0b5c33d04160efc0b5861f170a401c1238da5018a15340b08165176a0fac66e834d199e32f4129831d154a16b4553454d82d60d0646d8b8484a733241a08cd082d70cf42a6877702d605841294777841604fc19e83f50ef2091414382130a9a14ec1d18cc903a2334467980dd19c23394667835901021a8e03084011d9d1536153854d0d4a2e521dfc33d04160efc0b381710d461d2e17388db1fe245c2351c20b0c3e36942f143f58c561a921dfc33d027e0f0219ec07704160efc19e8b85048e0314064874b0eee17fc31684f307ea1a8c6638ceb09fa33ba3bbc74b067a1a945c2474b867a1b365c286b7829e236a351c4d50d4613e466146a38d4633a2341c08b08d227b219ec66b0d060c242a5833c8d4b0c2419e46a389f63312335c0490abe3cdc2a4866a8d4338d489a46938c0e10d621b84348d1b1b5c2188d54886b10d401a46838092157c79b8549029e19c646d866b8426458a274c48d138911a61b28922827f0ef409f446386260d321fac16b1d810f3e1fb83fb07ea38221d4c0711b710bbe4f28985056626c2129d17105cd04fe09f804905de) (ReplayFast.packedGroup 6 0x1ccc30b888704561ec40328059017e110420c85f30842107c03384d51cfa440430783fb01be0ce419d91df0d2e3b341cd8cd280cf08ac033806508f618a444782330c42197c6c040bf910e043c65481ed220213542fe82e681631254152401b803201b4115801b004b319440b401b80da0cd400d402387b212aa00cc06d18ca155400c849908fa01b418983f50046210440588470c6e1e143998891021e13740584023817e008c0368313073e063c00c8499018613cc0b484dd004905a619a881c804b00640588163004a1964036831306aa006424c847d07ea0e7c1d18063177e3b4c2a6833c816300642aa847d00da0c4c032806317c605ca00cc06d06260fd40b4844907621554036831307ea05a422483b100ca2e4c012848d00da0c4c1cf87c5018602fc05880670032412c2788629096a413404e8c2f1af6024c1f0831c82d301b4632806d0626060c087806300ca05ec0f683f502d222b40d488c511221ccc3a7845122ea23ba0d4c06d06260fd40b488ad105e060c087806300ca05ec0f68b9309aa14043a787330882106436b88e90466191a0b4c06d0626060c087806300ca05ec0f683f502d22e4c26a85010ea21e1c31b8fbb103105a60d481ed00ce01946e78d7f19ae3634175845f1039009629c83f5004903061958d9a804b05a403680c30182019c0318019004a0a04333834b069242f416582270abe171413391128597018c033806d02d20a041a4834b217a019417d84010a96199c22482230ade02fc06184f303da019c011909102c60b9c0c7851b0c0a17fc2ac84c70b5622cc30f85f6850301b4189816900ce018c00c80250cba0a0485e85330b46089a140c0c101621984140816308a20b2a30fc1a91b1905a6036831302d10cf6036833f0fa21f143e486150c72106c19e87850f061ccc162889108ca00ec8a2416982d210042a580bf018613cc32d824f19fa02fc06184f300ce019476982fb0c3e19ac65f84fb19a9187e05f8023031e153430f466b80ca019c17d82eb2205196e0338d3901ae01940318b9e82d3196c200806d018602fc03184f306262e5c5df84fb02d1196e200865b0a96030c05f80630046058c0b782e7031e181427984c711662efa330c06d018202c400c8f7906960a04165901f1efd196e200844900c601b41898bbc889343cc224416983da01b4032806302d20c4c0b9416983da196c0b48e288cb701b40328063229917f60328cae880317f41d8c06d00ce019418683b10801191e0338d7e8bfb17f4323806d06263de41d4464780da019c0318499062636ac2aa848d10820cd440c45558aaa20ba30fc7b7066a1eea2fec06d018202c432b859f0b460b2c189834e8b9701b40338065060e0ec44734555866a216a2a5c06d06260e7a2a4c5a30b1114e6189806c873f01b4032806303fe0e7a27ad0f320ad136e15a916a89af13347f544bd87ee0e6a1f9c5a30cb901b61f9830900d911662cc903688a3018c1e485692121100e2cc91668803019424c90a287eb127c096818287e74114036c06d065e443a1d4c06500c612640bd439f824a05ca19ec1a922010c7645188011de2088c44e42d3826240948ab42198fc632643f041e18c46192a036c86103c221e418e88810c2601b4169856f10fa1f6c06080b1059e086403382230ff6165c1588da71ae614f4512431d85a601b43ed81e110f221f482c856b1022198443a42d380da086406080b100ce018c3ed82cf2179078610c903b03c101b6036887900ce21842b185b90aa501b6430806d0ad221d416982f18c264432036c21905e2019c03642f185a6019410c806705f620442d5861310c20bc42b487db10ea08cc74e8509201d0bc6032821900ce0bec408884b0fb50b4e43088810cc608642b6886b0c910a960968b9884330c240f0c811066a20d20d4c6150c2e20720cac323064a24620adc1e1032a3a2c16d860502b604b418981a908a6015c01a8fed1efd06a60d481e100d63a2c30285ff0c06056c32d84cd088e14e4113802104320f5c20380c904ce162210ac21517b2442c70741a980d6125423e812d1d16181400d85ff03520b6c1898ea502b60a941e5911f08a61964266835103da422c19a82d309b21a546c68423150d0b4e8458a8f150213746c642a582b604b41898ea51d1618142ff81a900d6127c1528eef032a0b6c30182d30aee15cc2eb855885a714d41b48e4e854b3cfc1a784530cce14d42bb41e1854a3a2c30181e1050207f2152c3131d16180c0ca812d03c20b6c0ad82211e7e0bc418e911f0b0d078609683131d4a3a2c2ff81a900d6127c0ca822305a60c0c5c282a503c202cc05b8203210a32720f0c2a5025a0c4c7528e8b0bfe06a4035849f04460b4c23e8a590b560c0c5c285ff0526327420484071eba078485e834d03da0cf44f289e313be26f42ca850922590cf631c86110f1a1d4c6c6850509b22c52152c12d032a056c1108313016a0af4152833d069a0bc4142831d03fe3e72181c6030bfe18142aa906b22e10b4e1498576832b01ac24f8e8b0bfe06a43018605025a0c4c75280bb206a1a3c1698223102a028e2bb855480d73a2c30185ff0c0a04b41898ea51d1a1144227865b0cb2060c03580890176060481a80a30d1e0b4c0bc8f8b0aa9060e0318c2280d704b4745860508a2015c22783131d1a0b6c7e281950036))))) (q (q (q (ReplayFast.packedGroup 6 0x24c6332892f9c9a4072495c03b0072000a491cbaf074a2ec2484cde117820ecc6e548bd9c26242445e8bba92272f046f083ad1ba5243e08e82e692172a4c19a8ad6921338541d28bb691f3104c80148ef85621a4a293c60d0efe1d7c1ba85270be63b52474cef30c6922ce2ce8c62912f22cc44b48e7891a29e240dc089010a206a46ac75b0e66149c2f98442908b3e3442248758abe21d2469c48d1139122655584891571231619a8a9e8f9f3ea43e748bf8ad2009a45dc59d04570dc411548b586520c9c48748b386520c9c48348ad891a08623cfc0d70f3d229e8048fae906b157c41a401b8a3e006a451c5930d09045e2b58116879f01fc1e743bf8c120efa2aac42f0aa9010e45183250085228e4998323121d227644e8a0d06462a7244ec327064227f244bc91d065627a244aca0d06562502447c32f149d222631486030ab10b4e8c5859b2311061e0c382d28fff1ffc47c832b12e5221e44389390656280a443c323064a244a40cc4d110310b4613f82d0910310bc24c8d7490fb185430b8a8290eb144c7fd8834889b134409885fd07020874152849f089e127c226811c8be340342f886170c2621d47f44879891a421a43acf2715210b6630182d905b621ae19e8fee903304c483e47998f3220644a3486190c224541928a0490c30cac191893a9003200447d832711e9216e42d8915064e252242dc32906562852423c48d14f521161f582e68daf0e041bc8382828b051436b4841804a0e0c173483b90760c9c19089e69077292c19189e8906b18a481c48338606050c295482f83ea3be240ec03107e9017e318805e90330cac5094817902e0c841938a06902f285c1918aa6902324141958982901727dc195892a90030cac19489748fff0c9419188f4857f199c1a7835103f60afa3fdc0fb21411fc6027805303911f8e1f081c88fc3167450b47df843e08943edc2a522691b8e24686e28fb3145485c47d58b3a28323e8cc891a6606746b34297a00e0a5a3e4c37f1bb51f162dd86ac8f87121c55c47bb83ea43023dbce3f05091ed610f854c8a33146408e47b1816e031c1024799864e0ca448946b18f321ac4192832b13f51e860198021044d1dde1a8913d0e97053417d470785ae3bd2375c0b320d11b962cf85b90bbd1b8e24389be8d9b41dc17346b186521e62351c02503911a8630884d91cf91a5e19689a08d2b137421246938b3a2422338c10f11b519ae1ad86a28487090c84d44b5886a12d2175c2eb11b50e661948f16846b10c429541118cd6017e32d815b00be0cd40888aaa80bf017c537867103ef1664631405f8cb6056c0fb865b046a11f40ff812506260e6402f817c846b08d419a8ab104322aaa11ac65b03ee29bc52690e90c721e1434989eb03fe08d2349c3231e751a361ea85868d07136458846758426154a0fbc1f702b6196a338ca4d064a247a0fbc1f70cd729d419a8ab683ef3b943c2866b03ee2c4c19a90ac83ef07dc19a8c55155519ae558833514dd07de53681f714e519862e085c30195196e8638a5d218e0cd454d46478c1638b231bc3090c1d187e152844e8c1f04b475245fd88a610b421582210683087401a415d85c20d02073c0e70141006600c815c832300640c845f780321a4a21ac0190869094e00c82528b970064341415b8032056a2abc0191785047600c811c85bf006416f45558032242a2a6c01913d9152e00c87fe8a83006437242f380320bca29cc0190f8514ae00c908289eb006437144b580321c1a228c0190aad112600c8ac8888b006488f443980323eda200c01923010b0600c82c087eb006489b43e18032361a1d8c0191d510ea600c8fa0873f00642a04383803243421a5c01921950cf600c838286770064796431d80323f5a180c0191f3d0afe00c82be85d700643d042cd8032393a165c0191ca1032e00c80ca806b006401a42a5803238d2140d17d127e0cac50541f786ee07dc2f785f11e6a2e0a115ced50be2403210cc37708b217bc2f88f350a5507de62a8fbe8307146c86b41379d4641bc82a412f805e10e2088cab1156e293430b8458818717a407382cc817f006421a9127006902c6303806d80323d32035c547171e04da032c25903ed018e2cf85e480b31c8c1e64025803204bc869401b8486423200cc06d00320c5400c801b094601b474380192212044200dc019022201b47438e61004a137400d402580320444031856b0a6a0e9c883401b80da00645108e87117601ac44b8183021e006c45a85090889006e03680190cca11f4187811109aa3ecc29c864b1cc2188c03584dd112e22ec81e856d0ad6414445f868b1169006602c801b00321f8c24386150c661e143998025021e04b410c402580b2006c00c87e3090e030c036831300ca018c0bc822b093e1f7a00dc06d062602c400c87e100b20064032848d004a006c1d48b9303da2f82012c025017d06a620d8a3482d3199c39740c380da0c4c1cf86090032019403187e10fc61ed430a86330f0a1e343998753112213d4087817303da1f6428283e3224102fe30b87d4804b01b4183802480cf373c6bf853d1bd1016600c87f0804b0c042e5401ba18a006600c889500360064036806500c6009422b90f3094a2114443878508361ccc220810f062605e2012c0191112006c00c806d045600946da806d062618dc3c587690f0a) (q (ReplayFast.packedGroup 6 0x243e2cc859513b9175e2eb8d9a921b2b5c4568ac091fb0ac450c4459953a116455148b584662b3a44ac2af1b11223e2ce89f691130b846d5482d905a29fa435cdf31659211e53c89211cb229f2416c47f150d100e1bb840283f7088410e81fa9007087c21c47c38b2a16744c146e38dc6274423f89c6887310e443547b7872e286a3c0c65111f915d62ce8595149107e60fc8575208d1b46368894d064a2aa23bdcbb3121e248a3bcd07b0cdd1d2e1b480348e1f28ac04989568da30ca4190893c8d9f104c387443581fe00d211dcc8d189e2df46408c6f047630da1bec37d02390da621a83688a9700d41ea854a8d1b0d14044806d0d1a00d2365c5ef05811b06204882c8ceb12ac717841d1635176e24687c28baf184c30b88468b53104c2d4457580a215d22e5c5990ca912862dc851b1be10b4616884a114311716305916689430b44250458b899e319a2bcc1b71ec114ae1aa84cb21f6430a273c52b09cd068e29181a288a70b2c22941a380da068c04483448aef40ac21a84c68aeb07e404f80b3042d14ae19183271551139e50483211431068e03685810af202ec0d144cb8d9e0cd475b8a9e89430ca448c436987aa0da21aad0a7065a223a1a3c59d10050b8e250844f0cb2192a16dc8b511290b46195832712990b2e300901b05490b063058dc28497167c5e78586846b00c426683d50995086e7e7858a842b099c00242018e960d320d1c521068a39ac2e2411987a63e42056c3771665028e2ca85990b3a2902003c9a901462ed400340a3862604641498223015a3a1c0ad85770145057610e82211081046600381ff06260d3481a8007062605741d48021024a05cc168811882bb057400383130ce905760ae90eb000d0576003905f05c605743bc85ff0c06001c18981a30aee15c46d08f6b04021b020d1c1a3058106560ca87811279078629a8572800f001c7ec80ac800f02b4743800681470e1c160400781460854189815b000e08d417382db1f9e2e340f08225043624d478c42358146001c10a815b00a62e3408d81e104463e942778235126a2ee211ac1e1043715d45fa41e1870e1b2a003c15b0146085418981e105ce0c0c18982e7015a3b4c3bc82a90aee14d411188891ed602cc1018f8d02fa11f445e85cb000e307c2eb890d1702253a0f0c0a3042a02b40f0851300a60b8c10f8223202608d20f0c15b042a15dc088838713cd028e0ad82150626028c0f08575170a42f410d822303b626cc4de848d1261078618980a305ce056c10a81e10606092c056831301460b9c301821502b618142ff81e1044a088c81a838306060e3484b8889080e22f4165847d069a25dc26a80070da2175a165d18708e20f5427841e18aee0e1c0f040a3842a056c05183130aea2e1485e8913137626cc4de89b90b2a12342098eaa84370e1c088821b081a37f2051c215062602b408d812905c6028c04480af206a1edc11186570aee04441aa81630ef5028e31485390a5608d4165820b014508560568e870cce02b410a862d068d08562ed8a4b0cce0c4c1a8815b015a25dc273821492ef25dc17386050bfe3ba24bbc14d02c611e24a3c5390ab1176e5258313058640d415f421589a6407c7de8111070e176c10a4931937a26e44dd87ff17dd24be28d8235996a08d401a490f87660eb46d846cb8ae6085402f86cb14ea175c6c88b169213079476e46cb80be26f233ac1ff0699175e2098b1887a307fc76f40ad82b602b21a7c5b90cea33da02cc0590d39092e109824b22250cee3658ba083f70e0c48741e1921204420d2c66503c102b60568a4d015a06944988946834b02b44988577202e02b44988313125e012452c821f0a6a19641fa86eb094a2c3401880bf034a04066ee8dcf074a371a056c0ad067628d408d81290626167c1a7820303f60a4c08084510056405c113434fa1be02b2080c34501121fa40368100867702b44bb83130cce437c10181fb094a27ec029811b069e0c4c2cf82c30bae0d14044820d0fd20cec1fa83d1177125de18986670b3e437c10181fb136a058c32585fb206625da4dac59f1d2e45a4301897788a216247e787b291fb1fa41a246cb9af20eb46be45cb91fa26cc4bb83658c1a1a4a002c0050b1106963418de4815b0d9405681a50d95162e1a284ef000a14847354365815a069425243458b12162c045806c8583085408841a5862a412473040ad862602b41a284a50aee14d41128223043e405c2ba82c103f60fd44fd8b0d021e0b8c0d28ba51b5626d20d2cf1922260d940d24345815a0b0418a8665069d0b060768fcf068a0b042bb43458446172a160c0ed068a07ec1608163144227b42b885cb9ed6444a160d1231d2e1de430182c11ed6444c6d085708583168c1118f5d0b1215c404585c1058102b623183131f9e294436085770aea3c6410f82230b9602b2528c6c1094926d61d389b4949b0c4c333892e946b0c4c33382e70bfe1cdc51a49fb9d4a27ea525c313205d28d67528351094a07ec4fd49b5936a26cc33d89bc944b3b9c17d438d8a6a0e324ffc313052527f61f28c2e92630c4c49849fba1c605e24f6c3131cc228841118570871b42041c649e7862624224dfc779069d010e021866e9353395c7268462815b02b41a64947894a1b2e58683131bcd02b60bd80ad0d9524ee31582fc926b11141af821f0719) (ReplayFast.packedGroup 6 0x16941b380cf07ae2fd406480b7018e101c3e28a750bc609dc33382c6819f16940c185e30afe16e454d85a50306178c2bf823700ae0d9c2dc872f0cc6022c0b4818d019e10a43e6821f09ea0b3408e862f08de4322067c18d02d216941b381830bc615fc20385bd0b72022c11b805707121cbc33186590a8213d416684c70c5e033c235840100ee0f220c6c5a501160d9c3da41698b4a0d9c0b4808b0f6905a60c1872f0cb2198c0b480270bc616942dc857f046e130c084862f11561e4424a847282d3060c2f185a506ce1e440b4808b059a36cc0c6845104463a0403b89872312246c0498b7e83f324ac03741839f9e060c25d85d32225060e28a81830bb216941b386e50db222ac2e984b9046e015c04581f9005e13d416c81fd0477248486441fd81f60b9c17a8317136507e604582cc8307169428a81fc8213181c1088109088905fe030808307fa3b420abc47708f210bc73a411189a23f14844813d085a07e2031c5d50ba10126031825902221fa402485630ada08ec2678f430d561eb40bf8bb52316430c308818311a6092c0ab8701063d092e30885f50821060e86181830bea166471041838c721e140ab86ff03060c7a11dc11100c601242b687e90042083413380c907ae092c283860320be2ed48c5823b1486139c160423b8c221042024c1110fd2013c02980491f9e2e942f08667001a08ec0b78beb217a261a11dc1110fd2012402b83c700c5060e19a883a82af055c308845905a6060c5018ef11409060e19390a50be1055e554832f14b504460318569041a3f3c55885e280c70a7403181110b722dc2088c063004e055c2cf829d00c61fa402b804900a6013c7a18fcf174a17943d9800d03da15cc5f98bb5079604440c18ee1047611f4169918b06aa0dd41f4423b81a222244c3418382de0e9a0abc063004e1fa4027805700c6009c3f480530092167c14e85730f42060c28d8bf32262001c1eb8cad183219640068bb502ae05bc109847908aa0e9c58686831c0208ea0c1c7e90ae6014c17385ff03050a761f085bd053a178a1f0c5e10cb2018c01387e90fe2199c0448e7f0bc616ec1f045e1841a099c7e785bd0b3e1782031cac9000e198c106904104ce16f40314ac9816a3f3255dc4871b751de62c98778957301b42c342df9e320b7c7e6471796ba1c5c5a949a58cf23f4a3edc7850f061d0c72087da81a7034c73c4005a00e001414b4995800e26544d24ab38d4e1c5422f83ff18762e6a537c49911d504be097821091c339ec1eb45598812156245cc885065a217a450c8b9114219ec47041499d4a014c10f8149073d26c66b18d6f0b92351a3f0c9b1065a268a33bc2af0d25145e5378ea48697101427841498a2e18b41a58149006914662ca87e082fb19dc38b817c80f316942b4910500f242cc28c4ab18b02160c8704aa58b2e16b45524aad8ad6163a553c597154b404482e4a9b84160a5a476ce69058214244764a81852644f253dc5a307aa1b0405f417d809a05f253ac59f08a2177a539c60b17d115463158cf7174a1542537c6270cc6192c0a986a494db0c3c52ec4a3000d29467d38dd0949b164c72444038c16100a3bec5ad107117be2f7877c9497168c2348f96934311a45f94931a2c616342e08ffe8d831b042c3490d921a24c402140bf899e36cc05f4931824a07fc1e8800d04fe118a486c52500862186092831303fe0f447bf86590fe1211e3088f929053166c16047dba16e26d4414419f866a2682021c525008502ee00385b90ac633dc333859f1f9e1782021c043033e211c110821d0b32184477284110f0a141c3ad852d06d60dcc02f886101761f6a430d1770fb5211e02183698b321ac4365419f80861664526404382b616646318ee50f0a1d6c296837706d61e343a9874310c2184420885f30a0e010c110821d1de2211c4868a4b22e60c4c1fa8369126231cc2098abb09b2396c0cf84ac92630cd449940438b323b943c2875b0a5a0ddc0ad8ee50f0e1824021486193fe21820e5c5b9039516fe2df8e0a90c3001c2cc8c631de224c44304a4d8d96184431a87850eb614b41bb87589497254c1928abe908f166477287850eb614b41bb884694830f2c12c858c946b34f431c4a2186ee110a423c847149d15de0ad89c48943133c2bb4235885208d216fc5a105bd04fe2b184a0822f045c09f41918c0a06423f1c595204d12262c9912e86db3df43f140bf891202fa12dc1d504b50b7e064836c85bb0b7416f4a1b890e2e724aac4131f252436304890d224222b44aa4a079d2642da4fdc371137124e6493833512711b2e3658d9a93db16b408949e785621ee24dec3770a5926ee2488fd0899327cc19a8a028913021c04584c88907122424190ae8457123c115414982920bfa4dcc11320da26d62d58f488f8b14542d0858d0f8a444a120c14702ed00161208004911f165444749778f1619e43c2872712ed0e5e265865b072e295a4d9c1430c5d26a62ce897882f305f40bc81e3029525de3b885b7079625da4c1c6610d1925de2d58bb88a5718c429549358b3224d24a7c6b11166462249ac59d12fd24c62b1834e8a3b16742ca8a0685df147417740bb815e02ec1678f40924705841e442099d5e082247ec4951fc1147628e8b0b0a3a23f2490c11b025200d2083c4cf0316041a48cc9ad115a269a2ebc5d72029))) (q (q (ReplayFast.packedGroup 6 0x340c01c801503860bcc1318f631ae1040e025808b185d034e25e8d81098207a406981990325034e6be8d7f097a360420284c10d5a35dc01c8c9f01a6332c0798e530d3e1c5409d40d3897a11cc6c0404b8072327c069804b1a71034e6bf8039193e35f400481a11a060ab426084051cd9026e01c8c9f0097069c004403f9db2340a004cd83001235cc0258ba10206015c29a833b0f2609a413584768013012c19d804b1742040c02b8039193e00fc07a8d03010e03cc665800901e235f406a801517fa0f743408d7b06be0ec4124820d1b0235c41fc84fb1a720a846c281df05b1012e08180151caa360a01fcd7d0072327c01f809b1afe12ec0258ba11e1a2ff2025cd7d0206026c6bf80d30072327c01f804b022a1a7c35982ad06be00e464f8249228e340c25381d70d21012e081804b01a60d7c21d81630711026e04d8ba11afa035401c8c9f007e02346bc8f0d0305026e08183bb013635f4206841303f9026e6be81d902ba35f406a8039011a35e41ee8d7b06be139c8bc824902d6451c681844f094e026c5d081bf0305026e1af804b01360e242b480ce855b13dc6c0415d9afa05740ecc3e51aed05760ae81c5802a0eec8bd415d9afa2e841f28d7706762ff433e83dd1af6004c6bc815d1b020a8c8a38d03094e06fa0aec4fb1566033469c408b802a3e74045835f02ba3fda009c0ed1afa004c5d084950389004e06a81d91af20fdc01c8c9f007e0d7c22b806f0cfa1c541cd8013055a332c2368d8109f634e422b835f1af2076406a8039193e00fc03783f70cfa1c541cd8013019a0ab637c8e6f16f62e6c68182491b0107161af81c483b30d7c6bc83a307560cec6bf804b0fd907160258388837f00e464f81a101ea19f435981d7030906c672b872e81ef05b45d040e3807a473a023c1d50d4e1acc3898ec306663b1a01ccd7d008e35fc27e8d39029a332c6be80471afe13f469c80f71b02038c6bb8039074635e422d81bf077a2e840d886f91cde2dec68184c11af60c741ab41bf808e35fc01c8d7d09fa248c69c4163877a360a07bc0f71af9038e6be80e31b0203de02384f71afd038e07b8d3902c2011c07b8d39029a332c6be8ba122ca19f435380e31a062dec22b81d88277445c6bc40f79afa0ae4023cd790072011c076c3b91b05011e0a98ccb02c634e46be816717420fdc06f801516c235dc01e916506b23e5433e867f0d021a9c1f28c2f008e15e468140478f3e117423081cf00b6037c03f80f71d86005c16a851123be17e201cc047088a00e425c8d77002a3d840764039808e00e425c8d771afa27f41d9819903da00540db81bf1a0604ec03f81cd03fa059c06f80151742016c01e91651dae19f419f840b0e260a1c15682cf1ae504ee0e287ea8073011c09684a502c6059c69c8ba11afa00e427d8d80808f12e46bb801509ce04ec6be804703b30f646bd84051806433c279413b897235dc22b8d7d03b204ea273cd81097b35fc27b8d7c897304b43648d82888b058c69c41d9802a011a0d8c6f903b239bc69c8b7b0362340a1d9c3b302ce2e821abce39185d0c767998bfc85430a842038f38819b05646654015819a005217acd81051313ec6be41d988b61e7a066c0cd0dd504ee5d091650cfa03ae38a879d1af1038e0d884c107b235ea066cd7d0512115c25c8d7d016e02d405780e3185e03ac69c80e9063a2e846b9828d019a075c6818d7917fa19f438a84bd222a0d5c1248d7a819b2e8402d807d09720334389854081d7115c25c80cd03a20bd45d080eb1ae60a340ec8d7f08da35e409d8cca85eb0bd46be40e39afa038c0728ba11a720bd601c82b989fa35fa01cc0391af10a261fb8d7883bb35fc0ecc4fd1af903b60768c2e820735dc076c3e51af900e622b846d0f3e332a00acd79016602d405b8d7d1b0213ec69c8301185e03a45d0803901da35cc27b8d7f0972040c6bd841307ca00546bb8d8506be1ab414781d9057242ec29a83b90e3107666be83e51aee35cc134826b012635c402b820d0fd202fc29a90bd0bc62412081cd7d09f634e405980b5016e0c041ee8c2e81a7139c6bd401581da35cc0748ba11afa0fe425c80b707ca160c6bb8d710d5a005417a86e6802b09ac144835f00c209741038015088a10dc27a80d303b207746818103199513d67668681073613d422f8c4b029a332a2a0c67d17f913d685d8bfa89cf0f746be44bb875635e225cc3a31afa0cec6bc83a51aee360c6be80e3185e012c1ee8d7b06be3d1223bc7e91ae111ce260819688df182c2c9879488d7198c8144455862a1efc00344358c4e4272216c627061619243f98ea2882316542d4440189a204c42fe43e98ad21f145fa404d95b601341968b0887c3165c4f341af89b233044da8f28809b2b6c0268335152d01365da8adb12da0c940268223169616640ad88ec809b448c08789e3060e2b6c4b68325148e01340498b5511de2d3c33380930b3a195434986c705523a9c0d743ad809233da1b3c7e70cc10d8e003865a85eb1a045fe42e38c02180c08642d981023d9a169c6c109890636096818d05c50b1e2cb905c853b054c6d54267862e183a120c49b048107f60038ae5065a2ad2095c12b03f9092e31185610e6d08de185851b0c563a941b18a4b00a610d20fec00715c106363028e9683070eb40fc416994760abc4eb40cf8116) (ReplayFast.packedGroup 6 0x320c025888d17ad01760cc84570dd601742798405011e06741f8836b00960a9c039888d1799023e04780f11f1e34ac3358d2481e3339c3358ce2811f116c3398d2501e2063a02ec32503d207ac0478cbb00ba460c33981ad002203e40498be6811f06640cd819d04b6324c7b08c0680b3165420981cf0b6216bc22b81d109d6129c04781f303e2016427981e903d60cd45ad825b16b101662028b6d16d6020c030835b00b1023e22b81d109d6129c2f583250b2a104c0e785b10b5e16b430d84dd0a062d7c3a7875118061afc393873d080a2f4c19a8b6d16d60cdc030835b079a1c843918ecd1d8a1a741ce808f090a3b0c23241d1882613745b741cf89ba186c3b941cda01210020e3c5990eb626f20e2c2b5033d023e04781f3035501461858050837f0d54772878514e62ed43ac4183908e2bca011c42309c6309c6a587a70eb61d0c01188a282ff060c0bf40cb8196279422a8e8713c2273c0df89dd0a12056c4e2806b88fe01aa0dfc0cb13ca0c6400341838196279453681828197060c0658ee50f0a1ccc0df89cf2246043c4488576819706fc4e7898f038a032c003890d13ba1f2424381c6838b0cbc4d740cb819606644e281bf139e137419f8424819706fc4e789c5090e010c4ee82231022032c62641bf837e26bc0e2815b1fb213a448689dd038f088c40887c3202907160bf81bf135e001c40c89c509d21fbc16b862d224644ec087811f146a275c21780b0837f0cbc7ec898e837b0c4412041a78c2a2aea0d1c51f0485068624788ba833f16543dc4193844a200a0c6c51b0345061602b838c83071a5c4d7417f833e263a0bcc30b0a2d05ae2ad834e82c718d43c2878b0dda19e43b680651965057611c8a41049905661bd88d682ab03241eb413b8b2e1e6a09cc59f004e012481f83e8822b32dc6df8d9317ba322c6b481a70e75041689183070207199c07bca81144903d619580d481db2e1405340eb856a456a071c3170319038628a910481bf15ac40740d78ace22fa06ac59d0cdd034e68f8d531b3a36bc0828c608053087c014833d078d033630d84dd083611fc3068dd10352423c3cd8f2903a2037c39f83fb0536460c23240cb8c2243ec26e83e31cf902a620e87da814f08cc00440a180ae0e2c24e90fe813b189c811409b8c2623a429f408ba3ae14f4888871c80df3bb425a405b8ac60f22028c21d1d4a0b5c313851702360144251864b0d4a195c0a7881b08920f0a028c5170c4e088c028864b0c9a195c2b8881b1d4a0b5c02d8237021624ea028cea505ae189c028405b8c4e1934028c15305fd013e15a859321ce1b74023d12904a101165c28008807f14244144039a02e0522014d01700720dec01482cc807312641e0402980e220d45fa85310a6e00e41dd8031005200bc0a18b93224a1b0412485ff080a1ab449081c6802b0c4c00a403997ea0eec0188029005e050c03b8b93224a08ec0f4824908a22ee200ac031005200bc1fa4009808a34e400a8155008a34e400a8d79174200241d781591afd002601c8c9f0076013c0cc8047001235ec6bc835b008a34e418e80a9185e3acc0d9803e808f011c027cd7d008a34e40048d7b07b235dc1ee8bc5185d011e0228d39002a056402384570072014400e804f02f1014622b80451a7200540f1804f029600bc01480311081013e01c8ea4808f011469c8155002b332c6be80091af6011469c801507ba0f646178d7700a22f147fb83950332340c02380e104fe35ca023c1d50072327c0798d79008a34e40048d7b008e1aa476286b502fe061414384a91b02079418084091b0a0a3c14a8d7304f235c2023c1d50072327c0048d7b1af20ff403080451a72020c653845b1afe05b45d0833b007601bc023867c808b0a2402281dc8097016c1da80d70d72038a022c04b008a026c19d8bab185d011601c8c9f1b02013c5d0803b01ae01bc33e86b30d4e1a0402280091af635e41fe80610106026c6178051013a332c07981cf02721c4c04581e91a060ccc7a7409d9b02011404d8c2f00a235e401c8c9f009e2e8401d80d700de19f434081eb03a2022e04280091af60ff40308083002a1c4c143828d019635cc2048d8505b23f746b8404f838a0112025c0ed008b35dc0048d7b07b235f2009c56108d500260048c2f0026026c69c40099afa004c69c80091aee012c01c8c9f0116011422b846d1af2332c1fb83a51e5e39c487840459af2013c5d08f8904d222340cc80451afa0fdc030808b002634e406f8039193e0a8c681807f01ea07346188d710b063f746c28d730536172415d404f9afa013c04580131a7200e464f82a30f2e340a045c01305ea34e2027c0091aee0e946bc40139afa35e402580cd07ee012c009808b001235dc0278ba122ca19f4353868101b6016c00a8b9b1b020a8c1798d03050e01fc0ea8ed0811700e464f80f30199013e0b6804a802700246bb804b002619f48b280f68027115c00480eb1aed00260258039193e022c61780131af235f400480d5034e068469c8d0302da2e8419d81f90cfa05646658ab304c23602025c4e7080a00e464f80d31a0603d40258c2f1afe00540818d77009e028404f8f89033200845d08e530e120f5c34f80a7094e3c1a027c04b185e013c0818d770072327c0698d0301ea012c6178d7f002a02740cc8e530d3e077469c81bd0332)) (q (ReplayFast.packedGroup 6 0x9429090968003115c007800b000202ac041807d00aa0634360853b18d60e8438d871f1cde1a1c3c48c0508da31e41d791ce814b130403e8083010200646218263099e04641b64003803e10bc312818b0312078c267916f0032066403d807d219a0f5405b8555041a098c42c8bed0aae43fc001849b0149007e00f86eb016f02dc05a8019099e0db4091821d017d074e436832d1091007e00c81890b46133c1f981e322de01ec0fe801f041e180430284c30b0e0d9c14b807d0106074c21a863f06aa132c23f8c78841f01ec00c84cf22de07f42d181890246083410785490b0e098c1e9836c841f168c03e80810a360e44107828518823124800853d1859083e26783f3010601f42c28c7d0c823162106c5a3010601f40408367041a310c2c082d2841b168c1e9858309de0a120fec18b0682168c0c5818d031200cc4c18a7a83c710a483940198032169c899866317ca0484398813710e2213444d83210c1a1e542cc8223119904de33181e3106e219c19a841d026e204a0f1c32d065e210c4068e630c4e1e8c41e4019803207f204cc08300fa04843928fb8803300640fc841300fe0204683827d207e34643208d30812f20dc5da8023866a204a00cc1e30cae198c011820d0312062c04b8099031a161c2c68265003202fa106c1e30cc607f6041807d02421c947dc81f882430484438832d109904863a0807f010612ba011c1e30f22198c32b81b3036e02640118db3098602fc1e9818d041e084446e86270c7a18ec47581768047078c11181b3036e06e404b80990f220284011887702130cb442740a1832e1894657847b11c2031c3d24023832e02e413d86630cae008c1c886230a3624c48b181090b82170c05081210aca337a050c6630c8618fc64e807102e5008e29d80230596114c227835f0141008e041807d0a122f1c1bb88a91132008c44d41f990fe07ce196885683c706e41f941dd9872323c29e8c70814b0294005807d01022dd46228d9f187d076641b81d7865e20320eac33510b906fe0e7885d010601fc0df81cf11a2056c4578fa30e8a1cd419a883122463f640878891118d06fe0e781be83a7020c03e8c7c839f297405341bf837e1f4c267808300fa001c3d688f11f721cb40e788df0f9222bc30682231012023c42e41cf80fa06fc3e984cf0f5a23c4209815b115e0ddc46141bf837e20240e981d711e2073c041807d1f721cac30581d483af06fc40481d3010601f43828223115e237c1df837707de1cac0eac77f064a21720e9c599039f088c46f41bf8b3a0cac03e808102b622bc3068e66833b1a940c1c1531d49023640a881e80bf04c40c186110086149402f859909a20dcc248840d0c6a1e143c687270ea60fc4860808d03da3f9a0c1c0430262060c0ce804283074024226417580863a3c098c90d115a06fa088c11102b605d2088c1110c6e05d2088c18302ea18442cd82690a4a04c40ce811100be11f41c7419d8262127c088418384d20da20bac175121a448c0878183033a166c3088ee518c6392c3c283230be61ccc2ed8441176a24ca0c1c2690a4a060c0ba81a585ae0c1c89e8eac82eb05d419385250646184422c41838b36060c0e786cb121a18c41938b0f0b3609a4292805f06e6326c44e4183921a166c29281a502ea0c9c48c82b1121a18c420988ad0305073e09f890d02ea166c1938ef1115a2bba0d2c90d0b3609a436588ad1c75067619581758b361b2a09dc3690276284c1968a02827716743cc8c62821b134439440bd8c6e3a3c09d90c280ef109c03b9134817300cc0ce4077884e2f2c31b83790b46097c266819d00ee02e45c991310926109c7ab8bdf0d8102e60a18181006901de12f84cd0c6e01dc05c80bd22ee13c42fd8181192901de1bc825f099a067422586590b46109c5e58493006a050c0d281750dae0ef403b810d0bbe11e40f48450834b0de42138bcb04be13340ce80350286112c0ad85a31d1e124c3d886ad034a161c4848b92834b11d425b82e2833b168c291826503371624723858c82a3302422d8c708197151c2f98a20814f0c54332864f014e15b400340a782a2073c33280cb0912193c003856b034a0c3c5c2900b0336029c4e5419b82a2073c33280cb0912193c003856b034a0c3c5c2819b02b6067405389c282a3073c33280cb091216b432780070ad6402c1878a8320a61eac33c85b68197074c0ad80cb0cca193c80580070ad62cac148815083a7073c28486650c960c6c2cc82c08197073c33281a520160c3c5428b85014e032a0e8c75510a9073e0e886650c9e001c2b681cf0c9617fc0d281d3165e1c0c4a98011157d074e332864b0bfe3a220e8c1cf0cca0694805815b1639073e0e786652016069432780070ada2cf42b58b370b2627340cd864b0bf60ddc46a852d0eea1d8439683e10b6e1dc451885ab0796074a0e7c19b033b2244399874f08fe1374429419b8cca192c2ff8ee2831f11fc6f2415188fe199418a864b0bfe0b9c08788048277010c8c540f9817a14e42ac40f1932a07f4158906281170a64045408f864604ea039c45522b9017618b89ee80b333c46f38151196d004619284dd0b2a104c0e785ad0b5e16c402c87e30f2a1e6c19a8e91090a0cdc37e86c50e5a07cc5e9805d064a06640398093033a34bc7c78ceb0d3619cc374801101f2097418f407387e2) (ReplayFast.packedGroup 6 0x88c0844023800601f4040832722fd007e393807b00060cb442140038006003e77280008007000c00087850eb61bb40078023003e199c02a808f121a0c1c023408f909e0cd44119123021e0c1c333859f0db23f6444f88e5116d01ee0418e5c80ab1e143a1807f01060154257884c80ab0004082890d066a208a023c0f72245007e42b807d0102007c10e80a3100e0c8c139401f80022364486913b044e166400f40238f0a1e1c023802310ae001c89d82232246087c02a40238f0a1e1c02386ed00fa0204003913b0446448c10f80550046201a02ac07b0cce10e42b480fd0bc23432023c2230e861bb4000860900fe020c02388570ff2199c2d284af109a40fc07a87bc808f011c19a87f4808f01f40408023864645fa00fc07b00fe020c03e913b060e0b5c891821d119e14a41c885070c56181c00c8d1718b206dc0c840198c5603fc2348034801f1e143938bd28007000403e8081000621fc00787fd0b2e1f741588ee50f0a1bb4138400f80020064001887f00f601fc04182d7044621dc3088ee50b261e143a1821d04423bc472583910a0e17cc31584b10bee21c2001c001001e21dc02f8003176a1f02007c0030f820004318807b0446009c10f8225009210e408383e88007000400787fd0006219c24680010446086443b40038332000a007c0010c12020411c40038002088c31b804310ed00060df80010032003c0df801f00021ff4195800300fe01f41888023035606b40f6810f037a21b441b801110fe004c2408391007e21da011c001037e000c13388670c1a1b0c37886c5001e0c4400f87fd065601f40408837011e09cc43f859b090221da000c01f0016008c000832f0fad008e00782af065201f4040826d0de61b147d44001803e000c00081bf00fe189c01185c705660b2418582d71a223e3c17f4023801e0ca4000807d0102008c0bf82af04da1bcc36287ce8047000c313800f065201f4040830b05ae3f1c75f83910046166c28487630a51008e03e80810fca0abc13686ef0dbe011a00fc00f037e007c1928329106d007e00f8003037e01fc041807d004621c425787490d8e06b408790550031008e0df801f1f52048435e401f803e06fc011887f00021f045e985950e4a1cac37e883700fe0204192831f0bda1dfa011c1bf0002007c3e085a30006198c36c8867106e0c94011822310ed008e041807d0b320ddc7e9872b07dd007e00783291f521b1c196801f0446213a00fc60b0b95003e00081bf0f7a0cb43e0400390ba06fc1968882800300040018bb51061000e0ea8001837e003c185800f000201fc041807d18b2000c68b400f801e0062000c00100320004007c32d03b1002e19687f88003002c00087910c4e01ec03f807d20aa047c18582d7182239ec1668c0e801700043c8807f0102003c0058019804620da007c0010f220cb40eb807f0102002e1888d04800706dc82a4001800600040db801920aa002a000c0010032003c0054019865e3c4a005c813065a2032000c0030002160c5d2800b0032007c2a98d950721007e2be81b90cba18fc320801e803300042c1857d0b0a002c00c807d191e320c0fc85c90592314200ccba500fa092c00c81dd072100963118c848017197c005401f9f1242a2005c5850afa00042c18003001606e40d980190cba030c012801f03f1002e001800b0b0601f464384f709363232005c57d0016160c03e8c8709ee13ec6468c2b036a197431f8c90801700042c2857d0b0606e40d980190cba030c005801f004b13ec27c8e230c7e389a00fcd65136213dc31f8d6a8017137446040038006160c001800100fe01f42be85850016306c69b8d2f0032030c68a85c903f1002e00185850afa000403f807d0016305c00c81f90186344c698801f19f603940dd90ab1fee325c31f813d1a4234b421e835d0566219a00fc07f09f234b43228d188033198c2f283851e15002e00185850afa0004005807f00fa13ec20981f90bca0e147858e7f1819002e331841303f1000e03f80811a16000c040807f0cbe343a001c07f0102342c0018d0709ee342431f8d0c80072fc403f80810af642ac67a84fb1a0d0006000801900160f3c0cb8003010601f463d801f0c4a11ec2199099184a13ec63b401f803201f4041800b079e00040cb8c05000631ec0e9845f18d5002e0018001003201f402a80c7080e002c00f819718ce1e942c286070142189c31183911c6600940ee40558006000400c8055010201f45f881971802311c0508c4108be074a005c0190006002a02ac5830b46000c000801900fa1ab400f81970142074c0128c7118d20544090874d09fe0e940908731013207e4331810d0bbe15b409b888a804b074c03e865f18ea117c605401f8006006403f807d1836197c60e40038002006403f807d1cca000c06381e903ca07ac1e781c1181a2ffc60984eb08ae37dc0b38b730f3e305a001c00100320d2c73283cf042e319c25f802f0c0e13c403e80830192102428d80030721003e03e8081062230f2005c07d0102312432f8c46800731fc1238c328003133c8b78019012e00040f9807f00fa104c60b40018106002c00c807d000230947c0801f014a000a000c4cf22de07b40c580190016000400f400b8f22000a000c42f099e0724041807d098a31640b28b79010601f4612807b0102310c13285a30002)))) (q (q (ReplayFast.packedGroup 6 0x194c3e5894512be03f44b2861100860b5c891913b021e08747258ef10a0e2584497862b12b2181c33d809712a103f64808a6d00fa1154492823312c103ce11180f181e224441928a0081e30c8c1958936811b1644036c08d043a0c1c891913b052603c4036800505f6080407d82bd043501b63fd806c81e3448c89d851b0c560064383858d029a3f3c23140dd85d2010c174918a81b3182c30689df138e011c02b40d19cbe015a04dc21320e101ee43c886a80cb059c0b68bab183d018602b836280b30b1c032826e801f088c02b8007069e003a01dc04907d1003e06c8659019e009c02c85a50c12003c01d806100f619dc48d407b80b2184442886330f1a1d4c1978101120d0186112821f00b2405c23e80d12166047430f403b801e01645fa836b01fd003e5fa836b0a2a169430480cf004e026c067802717ea14542d2836b0c12003c505815d127d003e5fa836b02120164067802709220184007803a80c32fd41b585150c121694030403b80b22e1442582330f6e0b9477f8ca11b2601ec154816f02e203cc35d803b0b6a037206cc10501fa18242d285150bbe16ac5fa836b036201648b080cf004e00ec04dc8fb02ba25d201dc60917ea0dac28a80cf004e01642d2803b00c327a40ae891c807718445fa836b02123a7442582330c3a1e0c172809b1dfe362c5d48ca103be0ce437d85f50a1e144403083ff0076036417680f301e104263048515019e009c2d28a1502ba2522082c0fd17ea0dac02c80ff065e016430880cf004e225c0828a71125227d42488894820b01640678e9d0f1e1c443c68753004e04144f5882f123d041648d810189221eea07fc6090a2a033c01385a5065e25c40ae88f681fb016486180cf8ace033c1118f5281ef033c7a940db8412179a06ac0d515f20cb456340d5839e056c06d8b37009a182458e848d044628c431c8787158e0c8c06a40db809a03144568b1c818b18dc02f408b802e088c00dcaed0116006c578805115e63b943c289411cb22a72045cbb506a9014600b805106a9005e00b8a0d01ee2bbc1aa801b15e20b24832803d8616015c2b28dae802f03f4576801b15e228342cb80f715de0d54174886515e63b943c2878b0f061d6c3708679058a015c4d3906507460b1c1b785cf0c2216c42d785ab1c963bfc12b85070be6142c286822901b600f4045823f1b1e1b4c36a8ae9002e0314272813508cd03f61aa80f700962bba07bc01b15e216b41aa80f715e6189c00d80fd15da14ec2d08515000a03fa07bcee50f1619e400d8af101ee283416389a681ef03dc07ec01b15e203f4579868b06aa189c11480ff861644aa07ec5931de1009610980248037006c57980fd113a1f5463140fd81fa03de1118aec8037006c57789a702f203da07ec35501fa05e457940fd80360bc457740f78106297a00dc24b00362bb47a5836b15e6088c50685130b4a18241d6815d1281006e579805f00ae158c2dc801b05ae18ac0888a0d10d208845f9851b027e0f2c2fb8ae9034e2baa025c0570612021a000c0010095033600080cc81e3000475d40dd80020a0a00bc001002d034e0008712818b000476840878abe144c0d1862b0b42405c5fa82dd067a03fc173408585ae089410f852f202e094a02bc309136e031402c810b010a015c2b990070a6614bc2c440578c560b5c062805700b2082c04385450c0e0a942fb82d71fb2021402b800705ce043c06e832d01a503765738ae306a628d456f40d3956e2abc55584831469021e0038086818b0c147528bb500ae001c0628281021e04ac0428059025a12940c28b0d1b8e186c0be8c5d07ce40340d4870e818b021402c82d7044624ec2b9408585ae189c17e808500b2042c1118007018a195c331881b046e15c2062c62705ae0bfc31381830c950216042862705ae1b3417e408580ae001c0428087907e218a042c149000e3f1c164805701e20164313805705ae089410f852f0bee13ac3418dac80b33f6402c809d061218dc06e405980b20c240ce405980b20c2416b82e70612054c17d40598c5a18ac3138bb50612001c03882f91fe602d406284a5025a08140b940578612015c45e807100b20b5c21a405994b201c418286eb05ae015c173814f02ce04b47b7810080af021418480f702660b5c02b86b711b6043c09681531e3e189c315857300b1021607b830905ae3cf407b830902660b5c0038087010a0d8431382e7021e054c0f080599ba62f041d78058810b001c04280f6810f0b5c3158361010b0c2411182d705ce1ed40a68535010e02240428e1f01a503de18482fb0d4a18ac31381e100e2244a072d0710099038e0598ee10b16390a063c221043a0fd2061c4311a7502f61e2816d078102de071812d0ead007600e80148157064c1128014814b05a4581407f846601fa050d061209e284204cc4a3014d025e11082a4811f188c3d1408384660c5c02240818626011203fc2b11dfa3fe203ec31508aa011203dcccd02be364a02aca6d21b5011e80b837f0fbd008e195803e803f0d24351400f89be16cc30e400b800210fc210841f1d75000e30881f109c24402000c0010f0a003a000c01f0016088c011812d008e1d0c3ad8003067e0004318807f010602f42cc88490a5a12cc1b584d71099011e084800280470cb4001401f803e011c005c6ed0046002c00140478006) (q (ReplayFast.packedGroup 6 0x1454111800700c23b943c2878b0e4e19e40278017004e14641b8822b1372205a013c061000e0124111804f002e123c318802702d601442478ee50f1a1d4c3c587690f0a1ccc3c3860906e210fc2f9805901ea25d402a8a1480b33b943c687530f161da447d894900ab188432f89ba80a327a444b83de809f0124772878d0ea618c4003822300c2013c0138491065e225c631859d0f76241a027c04f0092088c003806100a20cbc44740519dca1e2c33c80eb00a20c9c19781a114f9014651488170455013e772878b0cf21e143938049044618442d0851500c2013c0bf87c302c627ec4bc404f8092088c003863100c2009c4008491202a167419789708093017c01ec007231500ee33382c30b4e281c012d03f002500862d08bd50135004e0098055004a1bda009c00700aa004c0108497014e00f401d80d1160100ee009802120f2015424b80a7160600ec57f803d17f201441bb8413051500f60098021092e029c02a86f68077004c06f802180aa004c275802115ea137405b83170946063c02840218132004a00dc317030d004e01e801b04d2004c024803b0041006e00d804f007a088c566401b865a006c012833514c5013e01e8049002600ec51b403d807a009402f4049807a009402c898b0c2e006c4d5804f0092088c0b1897c80b300f40278049004a006c02a8a631ff21e143c586ed0cf2088c508805906462a8202ac0250211013e012801b01e10126012802100be00f2010c0251512029400dc01b007a0094486401b807a004c00d8223202e145401080330092013c4cd8a0105be3e64112821f224616b400c8ace80a719e41f0404f8092001c009801b044600f4772878b0cf2013c3e48a2307c22702027c01b007a001c02780531dca1e2c33c8049044601541f08a3880ab168446b836b12ed014e00d803d000e004c19f819913aa087c34a88751391013e01e8ee50f1619e43b580498026006c111803300422b42019c66702710086003801b007a004c1118ee50f1619e43c285a1202e010401980310042056421c8049064628ec3b58a38809318240708754808314542d0819b00923f340aa82de80372b34009801b21d62d0a00dc03d0c22274c31a87831c8244e43c586790f0a1c9c00d82691196004c0cc85a30b2a104c2db819f1f0a16ac2d882b716823e5c1e583ed0ee2010404a836b0d1207340698b2109c21234471401b93a600f43048a370646013c5a1801b056223e2027d0eb002500ee01d8026807b004c5698335176a2a3a012cbb50025008e2d585ad01c9006e2c98597146d00561ba80608027004c00a809900fa006c012803d002a004c011805d009e014c305832f1422023c050869280a7262c4f88a63055e3cec0fa8342809f013c5444023807a017408680250036014c58080231421014e01e802500360cbc4f88023151500f600d801500ba02dc313905500a63f640978226804b006c00a805d1202257c4a28911055e0cbc49281790592258c2ee803d12c1006e00a805d00fa006c4e9895f004a2a2402780831681013e22a80a4804b274c536817915fe2d0c15a802501a211f4367402582f22d0c2ca89d314da2bfc15a8b4104ce16b402a89a50b99006e00a807d0036009407e8a6d0616189c133809d05ae182c082804f0ef22c0207ec025003601f407e810502120402082c5930c162754209877c8203006c01280fd00fa11bc3b28015002602645318a1f160103f60808014813b2d1c2018b24804b00543318729016e134a00dc0150496005400985650c1601f42cc87550eea006c012890102fe104423e809d01f90096305807d0b321d543ba8013002a006c0e2801500261594197858f1519006e22a8873160616dc2d591630a3608dc012401580ba005403e8b4500362c142cc815b164e0ddc734401b802a0cb45694013802a0414030811709160c5c05b800700ae018402e807d13822c8400d860b0232004c5928593082e315a08bc317016e001c02b806100ba045c590801b12a204643058013149a2c9208cc9c114ee020c591411780c2045c03e85990a4d045e003805700ba043654480a5865e2bfa050c0a1014904060bf8b4701062a3202ec223002a0404086805d147a25944ec8b49008e0ac41b28b2680bb0434080809900ba2ab4078405d821a045c03e8119142226ac028860d154a01745804119821a0cb41978aad14a504360038057020203c408080070592018403e80a1021a14642078b64821b015c084c32f1e29040600a80cf0202041602b80071ed1040600a80cf008e134c2d28ad3065a3ef45824015802a0412079c36b02b90056080807d002a038630887a90b3a28ea00ac1010d5e03cc08086af044a0d1c10f8439002a0404357834701c104060808599020b01f4631410180fa318c1118acd0202088c0218a89066a2b32080c32d011a2bfa079c00700ae03cc4d580fd865e262a079c2231dca1e3c38880f3124a298c41789f081e70cbc7728787044603f44a240f196060cbc54640e18a2a088c7f7819301c20dac3e282590c1201f47728c630f0e2ddc87d80f10fb203cc07e859d122103f607e832f142103f630480f481e7249411c89f081e3256411c8a2c80fb0bdc07e832513362a840788ad314da01f422a88b514a503c607e832501e62b3417b8aa101e2010c07fc5a300d903f607882f701e6) (ReplayFast.packedGroup 6 0xec04684dd00f102360518021167228bc1588954811303d44ad407181760eb409d405980960084001803d00de072c038805900f20874010829109aa13740108ac50b2a31cc4ad8221017d01e6010804b000621f431a878d0ea6242c03c833514362a0a03cc02114362b1202cc07100960084001803d0a3618a4217821100b2363c2d590b5110101c6001851b002602e402c80711b1e16ac26c861c80e3004c03c804b004201c419a8ac480e3004c010804b000621f42d1851b00e101e6010804b000621f42d1851b150601c631a84230fb501be02580210006462a02cc51b042609142e1854880070b5c02c804b00062ed409d40038096016403780a3000600845da815b110e21e480a406f80b215442b1800e80b3168c001851b0c56181c20c8ee50096016428d862b0c0e10dc8b9821d044212d202cc7831c821e143a1802100262cd425583cb1f2e16ac44940038096000a02acde7077642f2025c00f044a405c2d08159043e00d41c1804b125e235c1b590f5003a14aa024c01d0679010e010888718c500ee021803b044601443ff800f0446318c1a380790f85010e01d8021133a056c037403b8042010c0248903133a270c24686110c661e0c720802100aa016480a8935007601be19689ac80b3184431987831c8200841908323135a00ec4bf405580421844319878d0ea61e2c33c800f02fe243c84a8413173a0c8c7c286a109aa13744bf89db0026272c10e8629099e36cc2178221094211ec238806f14dd01261118049132e25cc24683df0092265c111897300860154329832713261a544cc848d0c721e343a9878b0cf2087c112800f00b205fc2098b9d1f0a1a8426a8071133d01661118631006501260218055044618c4024865306420c8c4bc8975091a1a544bd8059006605fa02cc6390f1a1d4c3c58679043e08940078413173a3e1435084d500b201c60098db310ea133c03740498446003c0248c63068e26a40c9848d020e004c65883db0d41015611188ff0ffe23d424683de808700840cc80430ffe0c94111899c80870084021899d132e088c24690150b3a25ca021c021008605fc02a848d00e2405419689ad126a023419a898c80e3010c0bf800f0446017e2b480f680ab008430489c30b4a003c111856912f214540798bf4808700842e380431386012611186110f86366a021c48d0b2a405201bc0d701ed008601080370086180421584290b46087402f819a808700dc29280550092049c021405f8112025a02ac637006f04c477287850eb61ccc01b8671019500de5da8ee50f0a29cc01080ff0eb100ae0fa8fde8043017c0108667121a149489183070eed008603885930222017c4868ee50f0a1d6c17485250c6244ec183913d044e1fa47e5852d001200ac10380db1b3a15bc31580550db61c7c01b85ab004100de772878b0cf208bc01b8d9680ab3b943c2875b1f961e2c33c86e105d208f411f82ab00aa45aa038c11100be2434891810f02b628a47ec867b1465017e0fb80c500be3b943c28bb5038e0b6a02fc83b05d2017a034c5991379016611189808007000c0a38309060a015c24c807102f5000e7ec800280171234280400380b2000c024807702b604ea001c1ed00b2012424c806900fa080c18980030086002c19a8abc8107270c02282331651002e30b848d0c661e343a985051c7e31741ee83e51bb2371c1af90fe8007010c473882114f2249c4c68611220218cc00184d509be13643c2878d00261ccc3a9842f0a0a35d45488045045a08c471f8c5d012210541f2800a80fb010c06e8a6480d3010c19f80dd14cd01660ff8bb502ea462a008c07d002201a454a401180b225a46518b07060e448c59d8ad90022040c5a6407d80d23f6454a4069866a2b6202ec2e901da013202ccad9176a0cd454a4055851e0a64128404f874e0f0c030401b95fa3b943c3800f009e283c00d8af70c1203d42ce89430f9203bc80a8323153d006e00d8fac809f3b943c2804f15f6088c02a8af6809f088c57b8593009d015602c805515f901660bc88c514c101562cc804e80371d6c5c8801b01a901463e4800e809f006c77880d48037013c028875b15f6164c296805500360ddc04540558b26182c4a19121153d01463ad804f15f6164c29485f30a362bf477281110cd2283c2d187db153e004c72c903f1285013e1258afd10de044402f8a0f00832684175400f80ae003a013c4ad1ee61402010c6511e6e251a00bc30d0401003e0248515202e18c400b800f0a6a00840b58225043e0a94030812d11fa18bc30382e103b500860248017001e14d44538223000e018401086110c6a1e1c358860909d9008611182c90a6a229c308817f0c6a1e2c3708021004e0abc02740278a6a095c034877a8043184431a87870446182450b80f51295003e00b80490b42145480b8223000e18c4304806117ea003c859836b059a184431a878b0f1e1b8438880270042014450b815d1296041c0204051843e2fd42d0800705920df4030804f055e3be412b825103da01a411486690cba36f42688447076e3a0408a404f865e27da010c0610092001c0078bf506d6009c11186110c6a0b2401082b5081a36f2010c78b0cf2018428c804f13da044c50a85ab0042154a027c2b122b5009e11186110c6a1e2c33c87850e4e168428a817f0f8626e200bc0490b42))) (q (q (ReplayFast.packedGroup 6 0x2643cd87390446004420e86711441006e04c803901920cb400d403fa2e6010200dc37700720274047809b00ae00fc026868508061d840568739104e017400d403f97e633dc31585630cd900e605d80f7015200e400883bf00ee01e402a803306ee00fc078824c80f303dc03c808b865a00c203cc09d01ee02a401c83bf0176004405f86550dea0cb4049882480ef01b40458677001500e607b80a90176027401c806d0116002c06082af015607d438b80e71d722d545c38b50807303dc05d809d00ee02a40528079019a0c2401c801a80ef02a4306807701571d54385832d1df207d401840a585d2026a04ec0e5014a02741a3859d00a202e4055800680bb18b407082d7044202c408f805d1c6d03962cc80c98446004205cc32d00a901de1968050808f011c05b8637000e026a023c047025a109c24980771eae18dc0c080b90ac6039203bc0b709263a6403b80c902b602a2064c0b7002201342848077013a191c213836b226902e609680c9092602dc21390891fc20dac5fb8077014a056c05480ef01720392077c0110b8a0132072c4931fc20e0431b842710663d5a064c4931fb6039405b84271fc20e045fb86370ade35d47ab8629028a050c07780c90d1e03e203ec07d065a012a07ec413000903ee08788db013503de5da809a81eb16ac2d683cb01ad03ce01a83350095024e049805081e30f2c5f9804c80c3122c03040ef894e13c2009c4c7002503b61ea801281d7133c00940e5899a004a070c42f002501ce067807281bf182c3bc40dd82f210b206dcf5305bd036620985b70ee617bc3ba40d79f2e013206ac071066a00f2069c36b0b890346206806080bb062c009400380060172008c0030021032e00180d88047000c01140c5800620b2060c0030e1d02fe0018f5a809b000c02640bb80061f8205cc003117102b600186d08153000c16840a7800602b2052c0030ae9028e00181948143000c177409d8006290a04dc0032185026600190dc812f000c4644095800622c2048c00311e5023e0018884811b000c58f408980062cfa041c003150d02060018aca80ff000c554407d80062c2a03dc00312dd01e60018a6a80e3000c53f406d800628aa031c003149101560018a1880a3000c504404b80062b72021c00314b500f60018ac28077000c42f4037800627e201ac003153100ce001894c8063000c49e402d8006268a013c00313a100860018984802f000c4c8400f800624b2005c00312ad00165998003802e088c0028021176a462c0078005002e00b432c81251efa11345da800300420c4c005808314f1002e0168ee50f1a1d4c00b85a30cb2001424680270026088410e80bf09aa002c30e81ed0b561a3408f818b0385009e31c878d0ea61e143a18733005a196400287f709b210740878026805b00140168021176a462a016c3d10009005e018802d002e00840198a55064622ca019c02d000a008419a832f10c22a8a018c02d002e0084264402d800a014401680350c620014018803300063b943c58679002e00dc514876b144d00de001803b0646293c560807f157d00b60028031091a18c40198ee50f0a1ccc16f9017005a00ae0158012806b18c400280310066005c0258c62806318c400b8005006e3b9433485a1207e004c028851501520d52016c6a107260f64658402b87aa041c1664017976a00160018043005a00c42d08515000a087c111802b224608542f48016805700ac77287850c121d540168031044600ac01a8ee50f1619e4001876b10b500d63b78c62805700b40189017008614541cf82231dca1e343a987870c1214642ca80350b3a00ac48b4035946603d44ae4031805a00ec0218031004204ec11085a3103618c4334865d043a000c2b7800f006a13341848fd911b6046c03d818d0d1a1d2c0028f2300a900d631b84d28063008477287870c1200c42c885a3006900c6010802d1dca1e1c3048031014600d6443866e806301b4021402d807a010c11082230b3e3b943c28743004218c40168013061218dc7ec88db0236134c59a84eb021e19d46f588a10796018c55c402d80860c2401e802d046a150c0fd402d807a010c752821d05ae0884111859f000600ec0108631006a00b4018852120b6152c14b807b04ee0bec0a7829c806b010c752810f043a088411180210c6201c485080fb006a3f6445040718086000c80d82ea807b00f409d804300e2003a01ec59f0086003c89d803d00e3405c037c21f00be153201ec0431dca1e1c3c085ab1fb23e0c01e405f8062064c3d04059a246199c3bb404b911e0cd428e404380960c4c01d800f0006010c111804b00b23a7402f815b0f1619e45c280090466223c2eb8767101501660258043202e003c0558059000600ec3048ee50f161e1c33c80f507c225aa02cc0430446000c52289150b2a31cc502404b8086088c4a740438042462c0ad804b00b23a743c586790c220084021806f066a0c944739095152501be3b58ad6808727fc0214059804224e2025c02100062a440108003066a2b52021c04b0042000c01d86091dca1e14021823312ce21ec51f40438076010c00180808097184401089f3124e167406040438042182406e807d13e619dc493403d804218240448a2e800701640258021000600f4038813f0146010c025805910c201ba038c0590096000c038802110fa) (ReplayFast.packedGroup 5 0x40038307001e021c02685ad0c32448c002800d014602743aa8f2903a21dd426a86590b9a0aa41a6814d1f020a7c009400f80020014005800d05ae0c1c00180a30022037c026913d1275002e002800d000600641df800b006e003c477801680170cd40054019803201340008005000e40d42af8313003a087c166833d02b2195c05e83508033000c2d6800b0006001400c8335006e01c4191860d154d00660058335002d004e26c8012801b000418981ff024a0f440068f590699002e01e8003000a002c016803b00a2006406d83cb005633040298746803300144308000801700f43068005000600c401688ef00a1001600f80210036000c00091232276087404a85a3000a00f42e382230022027407e80d91072137426c8325011a017400540058b5a0014011804d0b0a0062010c0d5003f088c008837700d21d843ad872d0eea000c2d1877101ea16da00dc223077d00162d585ad01ad000e002801b0002001c4ff903500be000c10f822507e9000e002801b0052007c000866713fe02741df80030042009c52883230059000e002801b004a007c00180330105000e0008667004a26fc4ff90350006001a019c0050002006c01483bf0cce27fc04e8a5107a2028a014c001000e27fc01290350cce26fc00f80c50dc6000e00185bf057d009600089ff00b2000400389ff003e448c087806f0002199c04a88e5012d007e0008007003a126400f856922d200a200fc00113fe069443080a30022001c04e8025003e013428482c0804b000400389ff10c20b9c05184991eea05840088001000e027402d804f01a6013200fc56306050016002801f00f60c94025401f976a03ca00dc31300010016002860d0122000404e879b0e72006c079801f0022029c41380ef011244ec01c401f8446006e002860d013a018c00d85a10a2a1d543d3801f00f6057411c804b06d6096419a8bf5222600d404285ab1852022200fc01b044a087c00080050c1a0274019804d0c32168428a87950e82024406d8215035e03b405a802501d60ea404f801e80671684003809111ae087c024401b800a183404e877f0ebe0044053852c8003006c03e809901ee000404580328003000407b80ad013a006c01f860d013a19bc3ae822300d2004201fc0550142183413a400181f60ca4306809d0732287436e870b0eea1cd404d82d700ae02ec15a882b03de0c247ec832d01020cc420d81a908862294026862b010e0bf4008822909b609542d7800080730b5c10e892e803700e41118011077e006c01e807f01ee02b41bb809d0efe1d7c342804d065e00fc021401b81362ed401c8223077e006c04d80ad013a)) (q (ReplayFast.packedGroup 4 0xe0008987000e000c002862300e6157428990bd17aa153a002c001000e033c8ae8001016e0d544c380070006002c0308005170a00040048dab049e126c1cb8da68017000406782230ad627bc1648b852179000e00080b706aa001c00181e70ad6128c00584ca800b001c1118001000e033c4c382c9231200145d64007800202dc8c5800706aa0054006800701a23712006c387000f00048c58987001a15942b68a57001e132c02282330f8e004400984d509f2030c06391890e1a001a009cb310d3229a2008c0010aca295c5c284970ada00447918066802300042b28987170a011c1aa84971b560ef41bb8dc6801f00048c5800d0aca295c28480b700d60d52006c00120ea132c05b84a306aa002e23f8de6800f1774534400585620abc4c4400380062eac00281251c9a296407181c0800b296400080b7000a126c00080b3108a18940748bab000e015c0ab814f06aa246c03087ae800b1bac000800501d202cc05b8bab00160fac02b800706aa246c03087d11a9e13ec6ee400b81d2001403a80b3015e015c0bb814b005e2072002c0b302ce0b9c7c6800700ae019448d4003862e000600180010c6e026a001c15b0003000400380050006171c0058307001e021c02685ad001a18340658b6916ce01b48d58f6b05622d8a006c0030016) (ReplayFast.packedGroup 1 0x20c5c00081cf0002000c02b89ef0002000c16b862705fe001417e8057200e163c0a080dd0cae042c82a8129068900160008aad00ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26072 : (runProg 6 (evenMask 217) (s26072,get4 s26072 0) p26072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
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
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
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
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4214,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R Z5227 u93 93),Z798,Z798⟩,⟨(R u7 Z1996 7),Z6905,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1115 82),Z5473,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2244,(R Z7027 u104 104),Z2244,Z2244⟩,Z3353⟩,⟨⟨(R u65 Z422 65),(R Z4913 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5627,Z1391,Z1391⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7306,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3593⟩,⟨⟨Z609,(R Z5068 u84 84),Z609,Z609⟩,⟨Z1753,(R Z6738 u28 28),Z1753,Z1753⟩,⟨(R u117 Z2758 117),(R Z7594 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4345,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5268,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u57 Z2093 57),Z6938,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R (R Z7844 u52 52) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4568,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5513 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2284 76),(R Z7105 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3413⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R u62 Z1504 62),Z5762,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7372 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3665⟩,⟨⟨Z657,(R (R Z5112 u84 84) u93 93),Z657,Z657⟩,⟨Z1791,(R Z6808 u28 28),Z1791,Z1791⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7668 u99 99) u104 104),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4382 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,Z5300,Z954,Z954⟩,⟨(R Z2159 u46 46),(R Z6975 u99 99),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3115⟩,⟨⟨(R u71 Z328 71),Z4611,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5548 u93 93),Z1222,Z1222⟩,⟨Z2336,(R Z7195 u99 99),Z2336,Z2336⟩,Z3454⟩,⟨⟨(R u76 Z522 76),Z4981,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1614 31),Z5823,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2638 u52 52),Z7436,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3733⟩,⟨⟨(R Z699 u94 94),(R Z5149 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z6846 u28 28) u52 52),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u117 Z2863 117),Z7729,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),Z5434,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2209,(R (R Z6999 u28 28) u52 52),Z2209,Z2209⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5589,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7270 u52 52),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3512⟩,⟨⟨(R u76 Z583 76),Z5031,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1694 65),(R Z6409 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,(R Z7480 u104 104),Z2697,Z2697⟩,Z3782⟩,⟨⟨(R u71 Z733 71),(R Z5184 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1934 38),Z6884,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2926,(R (R (R Z7761 u28 28) u52 52) u104 104),Z2926,Z2926⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),Z6914,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7822 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5482,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z7031,Z2250,Z2250⟩,Z3372⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5645,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u57 Z2509 57),Z7339,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z629,(R Z5089 u84 84),Z629,Z629⟩,⟨(R Z1760 u102 102),Z6744,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7613 u99 99) u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5274,Z917,Z917⟩,⟨(R u121 Z2115 121),Z6942,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R Z7852 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4579,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5519 u93 93),Z1182,Z1182⟩,⟨Z2310,(R Z7145 u99 99),Z2310,Z2310⟩,Z3424⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4961,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 Z1516 62),Z5774,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7382 u99 99),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3674⟩,⟨⟨Z669,(R Z5118 u84 84),Z669,Z669⟩,⟨Z1822,(R Z6816 u52 52),Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R (R Z7692 u28 28) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4387 u93 93),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z967 u84 84),Z5310,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2177,Z6981,Z2177,Z2177⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z332 71),Z4616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1230 u84 84),(R Z5556 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2345 u125 125),(R Z7200 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩,⟨⟨Z535,Z4986,Z535,Z535⟩,⟨Z1651,Z5835,Z1651,Z1651⟩,⟨Z2646,Z7443,Z2646,Z2646⟩,Z3741⟩,⟨⟨(R Z704 u94 94),(R Z5157 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6861 u52 52),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2888,(R Z7745 u28 28),Z2888,Z2888⟩,Z4086⟩⟩,⟨⟨⟨Z141,Z4432,Z141,Z141⟩,⟨Z1076,Z5440,Z1076,Z1076⟩,⟨Z2219,Z7013,Z2219,Z2219⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u71 Z365 71),Z4702,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5608,Z1341,Z1341⟩,⟨Z2440,(R Z7283 u104 104),Z2440,Z2440⟩,Z3524⟩,⟨⟨(R u76 Z588 76),Z5045,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1706 u99 99),(R Z6565 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2704,(R Z7484 u52 52),Z2704,Z2704⟩,Z3789⟩,⟨⟨(R u71 Z746 71),Z5209,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6889,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R Z2930 u104 104),(R Z7765 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5239,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u38 Z2043 38),(R Z6922 u28 28),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7826 u99 99) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4495,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u7 Z1141 7),Z5494,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2259 48),(R Z7036 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3378⟩,⟨⟨Z447,Z4929,Z447,Z447⟩,⟨(R u76 Z1430 76),Z5672,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2522 57),(R Z7343 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩,⟨⟨Z647,(R Z5100 u84 84),Z647,Z647⟩,⟨(R Z1764 u102 102),(R Z6762 u52 52),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2772,(R (R Z7625 u52 52) u104 104),Z2772,Z2772⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4363,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z5280,Z924,Z924⟩,⟨(R u121 Z2123 121),(R Z6964 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨(R u71 Z319 71),Z4584,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R Z5526 u93 93),Z1195,Z1195⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7156 u52 52) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u90 Z485 90),(R Z4967 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5781,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u82 Z2596 82),(R (R Z7390 u52 52) u104 104),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3707⟩,⟨⟨Z679,(R Z5125 u84 84),Z679,Z679⟩,⟨Z1829,(R Z6832 u99 99),Z1829,Z1829⟩,⟨(R u63 Z2834 63),(R Z7705 u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4400 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5422 u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z2186 u122 122),Z6989,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u7 Z336 7),Z4643,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5563 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2393 126),(R Z7246 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩,⟨⟨(R u76 Z575 76),Z5013,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6041,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2661,(R Z7450 u28 28),Z2661,Z2661⟩,Z3760⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5163 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u117 Z1909 117),(R (R Z6867 u52 52) u99 99),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2905,(R (R Z7751 u28 28) u99 99),Z2905,Z2905⟩,Z4114⟩⟩,⟨⟨⟨Z164,Z4439,Z164,Z164⟩,⟨(R Z1099 u18 18),Z5449,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z2236 u99 99),(R Z7019 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3322⟩,⟨⟨Z387,Z4723,Z387,Z387⟩,⟨Z1375,Z5614,Z1375,Z1375⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7288 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3531⟩,⟨⟨(R u76 Z592 76),(R Z5058 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u38 Z1723 38),Z6713,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2715 u84 84),(R Z7568 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3825⟩,⟨⟨(R u48 Z762 48),Z5214,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6894 u99 99),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u57 Z2940 57),(R Z7799 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4330,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6928,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7832 u52 52) u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z290,Z4555,Z290,Z290⟩,⟨(R u7 Z1148 7),Z5506,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2277 76),Z7064,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3386⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4935,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),Z5705,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨Z652,(R (R Z5106 u84 84) u93 93),Z652,Z652⟩,⟨Z1779,Z6785,Z1779,Z1779⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z7647 u28 28) u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4372 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z5287,Z938,Z938⟩,⟨Z2131,Z6968,Z2131,Z2131⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4600,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,(R Z5542 u93 93),Z1205,Z1205⟩,⟨Z2326,Z7173,Z2326,Z2326⟩,Z3446⟩,⟨⟨(R Z514 u12 12),(R Z4973 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5804,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2607 u122 122),(R Z7413 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3713⟩,⟨⟨Z687,(R Z5133 u84 84),Z687,Z687⟩,⟨Z1858,(R (R Z6841 u28 28) u99 99),Z1858,Z1858⟩,⟨(R u117 Z2852 117),(R Z7717 u99 99),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4064⟩⟩,⟨⟨⟨Z88,(R Z4412 u93 93),Z88,Z88⟩,⟨Z1023,(R Z5428 u93 93),Z1023,Z1023⟩,⟨Z2194,(R Z6995 u28 28),Z2194,Z2194⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5575 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7254 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3505⟩,⟨⟨(R u76 Z579 76),Z5021,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1663 1),(R Z6213 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),(R Z7463 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3775⟩,⟨⟨(R u7 Z720 7),(R Z5170 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1925 38),(R (R Z6876 u52 52) u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2913,(R Z7755 u28 28),Z2913,Z2913⟩,(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4450,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,Z5467,Z1105,Z1105⟩,⟨(R Z2240 u99 99),Z7023,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3335⟩,⟨⟨(R u1 Z401 1),(R (R Z4907 u84 84) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,Z5620,Z1387,Z1387⟩,⟨(R u48 Z2461 48),(R Z7300 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3550⟩,⟨⟨(R u76 Z596 76),(R Z5063 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1740,Z6725,Z1740,Z1740⟩,⟨(R u117 Z2746 117),(R (R Z7590 u28 28) u99 99),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3829⟩,⟨⟨(R u76 Z785 76),Z5220,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1986 7),Z6898,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7804,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z5229 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1997 7),(R Z6910 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7814,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1121 82),Z5475,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2245,(R Z7028 u104 104),Z2245,Z2245⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R Z4915 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u95 95),Z5629,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7322 u28 28),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3595⟩,⟨⟨Z620,(R Z5070 u84 84),Z620,Z620⟩,⟨Z1754,Z6740,Z1754,Z1754⟩,⟨(R u117 Z2761 117),(R (R Z7595 u28 28) u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4347,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5269,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u57 Z2095 57),(R Z6939 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z7845 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4570,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5515 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),(R (R Z7130 u28 28) u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3415⟩,⟨⟨(R u76 Z477 76),Z4957,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1509 62),Z5763,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7377 u99 99),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3670⟩,⟨⟨Z658,(R (R Z5113 u84 84) u93 93),Z658,Z658⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7671 u52 52) u99 99),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4383 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z5301,Z958,Z958⟩,⟨(R Z2161 u46 46),Z6976,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3116⟩,⟨⟨(R u71 Z329 71),Z4612,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5549 u93 93),Z1223,Z1223⟩,⟨Z2339,(R Z7197 u104 104),Z2339,Z2339⟩,Z3455⟩,⟨⟨(R u76 Z523 76),Z4982,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5825,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2640,(R Z7437 u99 99),Z2640,Z2640⟩,Z3735⟩,⟨⟨(R Z701 u94 94),(R Z5151 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6856 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u117 Z2864 117),(R (R Z7741 u28 28) u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4074⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),Z5435,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2210,(R Z7009 u99 99),Z2210,Z2210⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z361 71),Z4698,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5590,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u63 Z2413 63),(R (R Z7273 u99 99) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3517⟩,⟨⟨(R u76 Z585 76),Z5033,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),(R Z6493 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2698,(R (R Z7481 u52 52) u104 104),Z2698,Z2698⟩,Z3783⟩,⟨⟨(R u71 Z736 71),(R Z5185 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1936 38),Z6885,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2927 u104 104),(R (R Z7762 u28 28) u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4314 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5235,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u48 Z2038 48),Z6916,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7823 u99 99) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4483,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5483,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2253 48),(R Z7032 u52 52),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3373⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z5650,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2515 57),Z7340,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3615⟩,⟨⟨Z632,(R Z5094 u84 84),Z632,Z632⟩,⟨(R Z1761 u102 102),(R Z6746 u52 52),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7616 u52 52) u99 99),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,Z5275,Z919,Z919⟩,⟨(R u121 Z2117 121),Z6945,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z310 7),Z4580,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1189,(R Z5522 u93 93),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7147 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u76 Z481 76),Z4963,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1520 62),Z5776,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7383 u104 104),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3675⟩,⟨⟨(R Z676 u46 46),(R Z5119 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1823,Z6821,Z1823,Z1823⟩,⟨Z2825,(R Z7693 u28 28),Z2825,Z2825⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4388 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z5418 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2180,(R Z6985 u99 99),Z2180,Z2180⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z333 71),Z4625,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1231 u84 84),(R Z5557 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2346 u125 125),(R Z7217 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩,⟨⟨Z545,Z4988,Z545,Z545⟩,⟨Z1652,Z5855,Z1652,Z1652⟩,⟨Z2648,(R (R Z7446 u28 28) u99 99),Z2648,Z2648⟩,Z3756⟩,⟨⟨Z705,(R Z5159 u84 84),Z705,Z705⟩,⟨Z1871,Z6862,Z1871,Z1871⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7746 u28 28) u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4092⟩⟩,⟨⟨⟨Z157,Z4434,Z157,Z157⟩,⟨Z1079,Z5441,Z1079,Z1079⟩,⟨Z2221,(R Z7016 u99 99),Z2221,Z2221⟩,Z3317⟩,⟨⟨(R u71 Z366 71),Z4703,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1358 31),Z5609,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7284 u104 104),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3525⟩,⟨⟨(R u76 Z589 76),Z5048,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1712,(R (R Z6633 u99 99) u104 104),Z1712,Z1712⟩,⟨Z2706,Z7485,Z2706,Z2706⟩,Z3821⟩,⟨⟨(R u71 Z749 71),Z5210,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6890,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u57 Z2936 57),(R (R Z7766 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5241,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z6925 u99 99),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u57 Z3020 57),(R (R Z7828 u52 52) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4502,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5496,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2270,(R Z7048 u104 104),Z2270,Z2270⟩,Z3382⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4931,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5678,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2535 121),(R Z7348 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R Z649 u93 93),(R (R Z5102 u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1767,(R Z6774 u104 104),Z1767,Z1767⟩,⟨(R u62 Z2783 62),(R Z7628 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z5282,Z926,Z926⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4590,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z5527 u93 93),Z1197,Z1197⟩,⟨(R Z2321 u61 61),(R Z7163 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3441⟩,⟨⟨Z493,(R Z4969 u93 93),Z493,Z493⟩,⟨(R u31 Z1564 31),Z5786,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u82 Z2599 82),Z7392,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3708⟩,⟨⟨Z680,(R Z5128 u84 84),Z680,Z680⟩,⟨Z1831,(R Z6834 u104 104),Z1831,Z1831⟩,⟨(R u63 Z2842 63),(R Z7707 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3939⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4403 u93 93),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5423 u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R Z2187 u122 122),(R Z6990 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z337 7),Z4674,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5564 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7250 u28 28) u99 99),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3500⟩,⟨⟨(R u76 Z576 76),Z5016,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1656 u94 94) u95 95),Z6057,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2662 u99 99),(R (R Z7451 u28 28) u52 52),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3762⟩,⟨⟨(R u7 Z714 7),(R Z5166 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1911 117),(R Z6869 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2908,(R (R (R Z7752 u28 28) u52 52) u99 99),Z2908,Z2908⟩,Z4115⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4440,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1101 u18 18),Z5451,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2237 u99 99),(R (R Z7020 u52 52) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3324⟩,⟨⟨(R u1 Z389 1),Z4724,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z5615,Z1376,Z1376⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7292 u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3533⟩,⟨⟨(R u76 Z593 76),(R (R Z5059 u84 84) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u38 Z1724 38),Z6715,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2716 u84 84),(R Z7578 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3826⟩,⟨⟨(R u48 Z773 48),Z5216,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R (R Z7801 u52 52) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5248,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z6929,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7833 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z294,Z4559,Z294,Z294⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5509 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u76 Z2278 76),(R Z7072 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3388⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4952 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u31 Z1448 31),Z5755,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7358 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3647⟩,⟨⟨Z653,(R (R Z5107 u84 84) u93 93),Z653,Z653⟩,⟨Z1787,(R Z6786 u99 99),Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R Z7648 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4374 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z5289,Z940,Z940⟩,⟨Z2136,(R Z6969 u52 52),Z2136,Z2136⟩,Z3103⟩,⟨⟨(R u71 Z325 71),Z4602,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,(R Z5543 u93 93),Z1206,Z1206⟩,⟨Z2330,(R Z7183 u104 104),Z2330,Z2330⟩,Z3447⟩,⟨⟨(R Z515 u12 12),(R Z4974 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5805,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2613,(R Z7416 u99 99),Z2613,Z2613⟩,Z3716⟩,⟨⟨Z689,(R Z5135 u84 84),Z689,Z689⟩,⟨Z1859,(R (R Z6843 u28 28) u104 104),Z1859,Z1859⟩,⟨(R u117 Z2854 117),(R Z7723 u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5429 u93 93),Z1044,Z1044⟩,⟨Z2198,(R (R Z6996 u28 28) u104 104),Z2198,Z2198⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),Z4684,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5579 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u48 Z2406 48),(R (R Z7255 u28 28) u52 52),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨(R u76 Z580 76),Z5023,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1672 1),(R Z6273 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2693,Z7467,Z2693,Z2693⟩,Z3776⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5178 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u38 Z1927 38),(R Z6877 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2917,(R Z7756 u28 28),Z2917,Z2917⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z194,Z4451,Z194,Z194⟩,⟨(R u82 Z1108 82),Z5468,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2241 u99 99),Z7024,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3337⟩,⟨⟨(R u65 Z415 65),(R Z4908 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u95 95),Z5622,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2463 48),(R Z7302 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3572⟩,⟨⟨(R u76 Z597 76),(R Z5064 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1741,(R Z6726 u104 104),Z1741,Z1741⟩,⟨(R u117 Z2748 117),(R Z7591 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩,⟨⟨(R u76 Z790 76),(R Z5222 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1987 7),(R Z6899 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7808 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u112 112),(R Z5230 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u71 Z2018 71),Z6911,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R (R Z7818 u99 99) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5478,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2247 48),(R (R Z7029 u52 52) u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3357⟩,⟨⟨(R u65 Z427 65),(R Z4918 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1393 u95 95),Z5630,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7333 u28 28),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3606⟩,⟨⟨Z621,(R Z5071 u84 84),Z621,Z621⟩,⟨Z1758,(R Z6741 u99 99),Z1758,Z1758⟩,⟨(R u117 Z2764 117),(R Z7596 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5271,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2099 57),Z6940,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),(R Z7847 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4571,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5516 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u112 112),(R (R Z7132 u28 28) u104 104),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3417⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4958,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1510 62),Z5765,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2560,(R (R Z7378 u99 99) u104 104),Z2560,Z2560⟩,Z3671⟩,⟨⟨Z660,(R Z5115 u84 84),Z660,Z660⟩,⟨Z1819,(R Z6813 u104 104),Z1819,Z1819⟩,⟨(R u126 Z2809 126),(R Z7683 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4384 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5304,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2162 u46 46),Z6978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3117⟩,⟨⟨(R u71 Z330 71),Z4614,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,(R Z5553 u93 93),Z1228,Z1228⟩,⟨(R Z2342 u125 125),Z7198,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3456⟩,⟨⟨(R u76 Z526 76),Z4983,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨Z2643,Z7440,Z2643,Z2643⟩,Z3737⟩,⟨⟨(R Z702 u94 94),(R Z5154 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6858 u104 104),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2876 u127 127),(R (R Z7743 u28 28) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4429,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z5437,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2212,(R Z7011 u104 104),Z2212,Z2212⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z362 71),Z4699,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5595,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u63 Z2420 63),(R (R Z7276 u52 52) u99 99),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3519⟩,⟨⟨(R u76 Z586 76),Z5034,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),(R Z6513 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2700,(R Z7482 u104 104),Z2700,Z2700⟩,Z3784⟩,⟨⟨(R u71 Z740 71),(R Z5190 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1937 38),Z6886,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2928 u104 104),(R Z7763 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4315 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5237,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u48 (R u38 Z2041 38) 48),Z6917,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7824 u99 99) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5485,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u48 Z2254 48),Z7033,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3375⟩,⟨⟨Z436,Z4925,Z436,Z436⟩,⟨(R u76 Z1426 76),Z5663,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2516 57),(R Z7341 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3616⟩,⟨⟨Z638,(R Z5096 u84 84),Z638,Z638⟩,⟨Z1762,Z6756,Z1762,Z1762⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7623 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4360,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,Z5277,Z921,Z921⟩,⟨(R u121 Z2119 121),Z6959,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1191,(R Z5523 u93 93),Z1191,Z1191⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7153 u99 99) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4964,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5777,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7388 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3677⟩,⟨⟨(R Z677 u46 46),(R Z5121 u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1825,(R Z6829 u28 28),Z1825,Z1825⟩,⟨(R u63 Z2830 63),(R Z7694 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4391 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5419 u93 93),Z969,Z969⟩,⟨(R Z2183 u122 122),(R Z6987 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3121 u122 122)⟩,⟨⟨Z334,Z4627,Z334,Z334⟩,⟨Z1232,(R Z5560 u93 93),Z1232,Z1232⟩,⟨(R u126 Z2380 126),(R Z7225 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩,⟨⟨(R u76 Z573 76),Z4989,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5860,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2657,(R (R Z7448 u28 28) u104 104),Z2657,Z2657⟩,Z3758⟩,⟨⟨(R u7 Z707 7),(R Z5160 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1897 u53 53),(R (R Z6864 u99 99) u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R (R Z7749 u28 28) u99 99) u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4103⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4435,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1097 u18 18),Z5444,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2222,(R (R Z7017 u99 99) u104 104),Z2222,Z2222⟩,Z3318⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),Z5611,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u112 112),(R (R Z7285 u52 52) u104 104),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3528⟩,⟨⟨(R u76 Z590 76),Z5049,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u38 Z1713 38),(R Z6653 u104 104),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2709,Z7487,Z2709,Z2709⟩,Z3823⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6891 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u57 Z2937 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6926,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u57 Z3021 57),(R (R Z7830 u52 52) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2272 76),(R Z7058 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3384⟩,⟨⟨(R Z462 u12 12),Z4932,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 Z1433 90),Z5684,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩,⟨⟨(R Z650 u93 93),(R (R Z5103 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1770,Z6775,Z1770,Z1770⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7630 u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4370 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z5283,Z930,Z930⟩,⟨(R u121 Z2126 121),(R Z6966 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4598,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1200,(R Z5529 u93 93),Z1200,Z1200⟩,⟨Z2323,(R (R Z7165 u52 52) u104 104),Z2323,Z2323⟩,Z3443⟩,⟨⟨Z506,(R Z4970 u93 93),Z506,Z506⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5790,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u82 Z2602 82),(R Z7393 u52 52),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3710⟩,⟨⟨Z682,(R Z5129 u84 84),Z682,Z682⟩,⟨Z1833,Z6835,Z1833,Z1833⟩,⟨(R u63 Z2843 63),(R (R Z7713 u99 99) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5425 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2188 u122 122),(R Z6993 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R Z5572 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2401,(R (R Z7252 u28 28) u104 104),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u76 Z577 76),Z5018,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1658 u94 94),(R Z6061 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2663 u99 99),(R Z7461 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3763⟩,⟨⟨(R u7 Z716 7),(R Z5167 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1914 117),(R Z6874 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2909,(R (R Z7753 u28 28) u99 99),Z2909,Z2909⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4446,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1102 u18 18),Z5452,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2238,(R Z7021 u99 99),Z2238,Z2238⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R Z4904 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5617,Z1377,Z1377⟩,⟨(R Z2453 u127 127),Z7295,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3534⟩,⟨⟨(R u76 Z594 76),(R Z5060 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1726,Z6719,Z1726,Z1726⟩,⟨(R Z2717 u84 84),(R Z7583 u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3827⟩,⟨⟨(R u48 Z774 48),Z5217,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u7 Z1981 7),(R Z6896 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z7802 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5249,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u57 Z2089 57),Z6931,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7836 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4566,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5511 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2282,Z7078,Z2282,Z2282⟩,Z3390⟩,⟨⟨(R u76 Z470 76),Z4953,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u31 Z1461 31),Z5756,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2547 121),(R Z7359 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨Z654,(R (R Z5109 u84 84) u93 93),Z654,Z654⟩,⟨Z1788,(R Z6788 u104 104),Z1788,Z1788⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7650 u28 28) u52 52),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4375 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z5290,Z941,Z941⟩,⟨Z2151,(R Z6972 u28 28),Z2151,Z2151⟩,Z3104⟩,⟨⟨(R u71 Z326 71),Z4603,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5545 u93 93),Z1210,Z1210⟩,⟨Z2332,(R Z7186 u52 52),Z2332,Z2332⟩,Z3451⟩,⟨⟨(R Z518 u12 12),(R Z4977 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1574 31),Z5808,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2632,(R Z7421 u52 52),Z2632,Z2632⟩,Z3719⟩,⟨⟨Z693,(R Z5136 u84 84),Z693,Z693⟩,⟨Z1860,(R Z6844 u28 28),Z1860,Z1860⟩,⟨(R u117 Z2855 117),(R (R Z7725 u52 52) u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),Z5431,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2204,(R Z6997 u28 28),Z2204,Z2204⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5584 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7256 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3509⟩,⟨⟨(R u76 Z581 76),Z5026,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1675 1),Z6305,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2694,(R Z7474 u104 104),Z2694,Z2694⟩,Z3778⟩,⟨⟨(R u7 Z723 7),(R Z5180 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1928 38),(R Z6879 u52 52),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2922,(R (R Z7759 u28 28) u104 104),Z2922,Z2922⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4458,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z5470,Z1112,Z1112⟩,⟨Z2242,(R Z7025 u52 52),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R Z4909 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u95 95),Z5623,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u48 Z2472 48),Z7303,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3589⟩,⟨⟨(R u76 Z598 76),(R Z5065 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1746,Z6727,Z1746,Z1746⟩,⟨(R u117 Z2755 117),(R (R Z7592 u28 28) u104 104),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3833⟩,⟨⟨(R u76 Z795 76),(R Z5225 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z7810 u52 52) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4243,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5232 u93 93),Z811,Z811⟩,⟨(R u71 Z2019 71),(R Z6912 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7821 u52 52) u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4474,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5479,Z1129,Z1129⟩,⟨(R u48 Z2248 48),(R Z7030 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3359⟩,⟨⟨(R u65 Z428 65),Z4922,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),Z5641,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2507,(R Z7338 u104 104),Z2507,Z2507⟩,Z3611⟩,⟨⟨Z625,(R (R Z5088 u84 84) u93 93),Z625,Z625⟩,⟨(R Z1759 u102 102),(R Z6743 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7607 u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5272,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u121 Z2112 121),(R Z6941 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R (R Z7848 u52 52) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4578,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5518 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z7133 u28 28),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u76 Z479 76),Z4960,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1515 62),Z5766,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2581 u52 52),(R (R Z7381 u52 52) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3672⟩,⟨⟨Z663,(R Z5117 u84 84),Z663,Z663⟩,⟨Z1820,Z6814,Z1820,Z1820⟩,⟨(R u126 Z2813 126),(R (R Z7690 u28 28) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4386 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z5305,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2173,Z6979,Z2173,Z2173⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z331 71),Z4615,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5554 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2344 u125 125),Z7199,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩,⟨⟨(R u76 Z529 76),Z4985,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1650,Z5829,Z1650,Z1650⟩,⟨Z2644,(R Z7442 u52 52),Z2644,Z2644⟩,Z3738⟩,⟨⟨(R Z703 u94 94),(R Z5155 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1868 u99 99),Z6859,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2878,(R Z7744 u28 28),Z2878,Z2878⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4431,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u93 93),Z5438,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2215,Z7012,Z2215,Z2215⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z363 71),Z4700,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5596,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2438,(R Z7278 u104 104),Z2438,Z2438⟩,Z3521⟩,⟨⟨(R u76 Z587 76),Z5042,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),(R (R Z6561 u28 28) u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2703,Z7483,Z2703,Z2703⟩,Z3787⟩,⟨⟨(R u71 Z742 71),(R Z5208 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1943 38),Z6888,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2929 u104 104),(R (R Z7764 u28 28) u52 52),(R Z2929 u104 104),(R Z2929 u104 104)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4316 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5238,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u38 Z2042 38),Z6920,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3018,(R (R (R Z7825 u52 52) u99 99) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z262 38),Z4494,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u7 Z1139 7),Z5486,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z7035,Z2256,Z2256⟩,Z3376⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨Z1427,Z5670,Z1427,Z1427⟩,⟨(R u57 Z2521 57),Z7342,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3618⟩,⟨⟨(R Z646 u93 93),(R Z5099 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1763 u102 102),(R Z6759 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7624 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5279,Z922,Z922⟩,⟨(R u121 Z2121 121),(R Z6961 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z318 71),Z4583,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5524 u93 93),Z1193,Z1193⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7154 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R u90 Z483 90),(R Z4966 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5780,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u82 Z2590 82),(R Z7389 u104 104),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3679⟩,⟨⟨(R Z678 u46 46),(R Z5124 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1827,Z6831,Z1827,Z1827⟩,⟨(R u63 Z2833 63),(R (R Z7695 u28 28) u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3915⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4399 u93 93),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z976,(R Z5421 u93 93),Z976,Z976⟩,⟨(R Z2185 u122 122),Z6988,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z5561 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2384 126),(R Z7236 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨(R u76 Z574 76),Z4999,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5866,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2660 u99 99),(R Z7449 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3759⟩,⟨⟨(R u7 Z710 7),(R Z5162 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1908,(R Z6865 u99 99),Z1908,Z1908⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7750 u28 28) u99 99),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4111⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4436,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1098 u18 18),Z5448,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2234,(R Z7018 u99 99),Z2234,Z2234⟩,Z3319⟩,⟨⟨(R Z386 u104 104),Z4722,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1369,Z5612,Z1369,Z1369⟩,⟨(R (R Z2450 u112 112) u127 127),Z7287,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3530⟩,⟨⟨(R u76 Z591 76),Z5054,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1720,(R Z6677 u104 104),Z1720,Z1720⟩,⟨(R Z2714 u84 84),(R Z7488 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3824⟩,⟨⟨Z761,Z5213,Z761,Z761⟩,⟨(R (R u38 Z1949 38) u46 46),Z6893,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z2939 57),(R (R Z7798 u99 99) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5244,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u48 Z2047 48),(R Z6927 u104 104),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3022 57),(R Z7831 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,Z4554,Z287,Z287⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5501,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2276,(R Z7063 u104 104),Z2276,Z2276⟩,Z3385⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4934,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5700,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2541 121),(R Z7356 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R Z651 u93 93),(R (R Z5105 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,⟨(R u62 Z2787 62),(R (R Z7645 u28 28) u99 99),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4371 u93 93),Z35,Z35⟩,⟨Z932,Z5286,Z932,Z932⟩,⟨(R u121 Z2128 121),Z6967,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4599,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1201,(R Z5530 u93 93),Z1201,Z1201⟩,⟨Z2325,(R Z7168 u52 52),Z2325,Z2325⟩,Z3445⟩,⟨⟨Z512,(R Z4971 u93 93),Z512,Z512⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5802,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u82 Z2605 82),Z7396,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3712⟩,⟨⟨Z683,(R Z5132 u84 84),Z683,Z683⟩,⟨Z1836,(R Z6840 u28 28),Z1836,Z1836⟩,⟨(R Z2848 u53 53),(R (R Z7716 u52 52) u99 99),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4062⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4411 u93 93),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5426 u93 93),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2189,(R (R Z6994 u28 28) u99 99),Z2189,Z2189⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z339 7),Z4676,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5574 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2402 48),(R Z7253 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨(R u76 Z578 76),Z5019,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1659,(R Z6081 u104 104),Z1659,Z1659⟩,⟨(R Z2664 u99 99),Z7462,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3764⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5169 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1919 u102 102),(R Z6875 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2911,(R (R Z7754 u28 28) u104 104),Z2911,Z2911⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4447,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u82 Z1103 82),Z5465,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2239 u99 99),(R Z7022 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3328⟩,⟨⟨(R u1 Z398 1),(R Z4906 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5619,Z1381,Z1381⟩,⟨(R u48 Z2459 48),(R Z7297 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3547⟩,⟨⟨(R u76 Z595 76),(R Z5061 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u38 Z1729 38),Z6723,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2718 u84 84),(R Z7589 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3828⟩,⟨⟨(R Z779 u12 12),Z5219,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1984 7),Z6897,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7803 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5256,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u57 Z2091 57),(R Z6936 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),(R Z7843 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4567,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5512 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2283 76),(R Z7097 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3412⟩,⟨⟨(R u90 Z472 90),Z4954,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),Z5759,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2548 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z655,(R (R Z5110 u84 84) u93 93),Z655,Z655⟩,⟨Z1790,(R Z6791 u52 52),Z1790,Z1790⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7663,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4376 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨(R Z2157 u46 46),Z6974,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3114⟩,⟨⟨(R u71 Z327 71),Z4610,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5546 u93 93),Z1217,Z1217⟩,⟨Z2334,(R Z7192 u28 28),Z2334,Z2334⟩,Z3452⟩,⟨⟨Z519,Z4979,Z519,Z519⟩,⟨Z1606,Z5814,Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z7434 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3722⟩,⟨⟨Z696,(R Z5148 u84 84),Z696,Z696⟩,⟨Z1864,(R Z6845 u28 28),Z1864,Z1864⟩,⟨Z2857,(R Z7728 u52 52),Z2857,Z2857⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u53 53),Z5433,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2207,(R Z6998 u28 28),Z2207,Z2207⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u7 Z343 7),Z4687,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5588,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7267 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3510⟩,⟨⟨(R u76 Z582 76),Z5030,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1692 65),(R Z6329 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,(R Z7479 u104 104),Z2695,Z2695⟩,Z3780⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5181 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u38 Z1931 38),(R Z6881 u52 52),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2925 u104 104),(R (R Z7760 u28 28) u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4459,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1114 82),Z5471,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u48 Z2243 48),Z7026,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3352⟩,⟨⟨(R u65 Z421 65),(R Z4911 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u95 95),Z5626,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7304,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3591⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨Z1752,(R Z6729 u52 52),Z1752,Z1752⟩,⟨(R u117 Z2757 117),(R Z7593 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3839⟩,⟨⟨(R u76 Z796 76),(R Z5226 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1995 7),Z6901,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7811 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26072 ok26072)
