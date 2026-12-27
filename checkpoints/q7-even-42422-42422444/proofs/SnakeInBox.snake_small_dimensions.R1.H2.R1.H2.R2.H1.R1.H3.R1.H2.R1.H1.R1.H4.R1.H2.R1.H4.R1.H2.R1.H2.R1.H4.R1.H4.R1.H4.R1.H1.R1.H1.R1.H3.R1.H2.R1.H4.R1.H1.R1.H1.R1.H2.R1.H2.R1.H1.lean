import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244399) (lf 7010510435711887654948) (lf 90117)) (node (lf 125905692565667) (lf 8412526031313100505116) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 9150620988537844842550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214755541699262988326) (lf 891800696276959240) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 221195) (lf 963864887586111532) (lf 221195) (lf 221195)) (node (lf 3020201997) (lf 1035913683316555804) (lf 3020201997) (lf 3020201997)) (node (lf 936861435992506508) (lf 8412670166292385923136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 105562444922938) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8486484153190006341676) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149))) (node (node (lf 156132597514260) (lf 981901273039798283) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576148527) (lf 9150539922645040398388) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 101165808435226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3539321) (lf 1071957877524906022) (lf 1597573)) (node (lf 10847144912192639614982) (lf 918820090991296540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 125351037042746) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 98965375107124) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 7527091331768779194412) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1035933474525855808) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 792721504743063564) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 126453166161978) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 7822239241346715402292) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 9150566962934502342742) (lf 14967038163) (lf 14967038163)) (node (lf 3424537) (lf 7674737328758622568468) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682637) (lf 117657073172566) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 8486529193584326639668) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967038159) (lf 720652915320127496) (lf 14967038159) (lf 14967038159)) (node (lf 3342663) (lf 891813891624452122) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 85771235573788) (lf 909820590197129258) (lf 4630585349)) (node (lf 12416589989) (lf 954848888547246108) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 117654858416186) (lf 1663051) (lf 1663051)) (node (lf 827437) (lf 936849886690279432) (lf 827437) (lf 827437))) (node (node (lf 647215) (lf 1008905281906409524) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1026938369496236104) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924200) (lf 765688909446594572) (lf 25233924200) (lf 25233924200))) (node (node (lf 7822230220957683957892) (lf 105562445267008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 98963160514612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034138836) (lf 9150621008329054142554) (lf 15034138836) (lf 15034138836)) (node (lf 3227941) (lf 891800697216483350) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938193) (lf 1117015861950873696) (lf 123705863938193) (lf 123705863938193)) (node (lf 6644359235) (lf 1116992771199549494) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976714698912) (lf 7231790284410349322248) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359063) (lf 792727003643379754) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 85771235967004) (lf 7674737355146901635140) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 954848890023739420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 954868679756546112) (lf 1679437) (lf 1679437)) (node (lf 1949904) (lf 909801898499457032) (lf 1949904) (lf 1949904))) (node (node (lf 3288473609) (lf 954863182198259723) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 7896125292435443646508) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 954875278302806092) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 720660612706942996) (lf 3162371) (lf 3162371))) (node (node (lf 18790645768) (lf 126453166161992) (lf 18790645768) (lf 18790645768)) (node (lf 34638576050203) (lf 1026919677798449204) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867210) (lf 134699302060040) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424565) (lf 891813891356016662) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 6641602571436743295004) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 8486457137089800208438) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 891820489096872004) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3482023) (lf 101166076461092) (lf 286727)) (node (lf 15369347237) (lf 819740897981153308) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 954868679756480570) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 87970057879560) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 1026915282369413164) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 7084360466799689891884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8412679173491640680512) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 112155286781959) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1008900881645305900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 981901274113589332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 6494019607249497178132) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 1035944469373550603) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 8486466143189543338036) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001951) (lf 134701181108260) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506497) (lf 87971265839130) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597575) (lf 3383707) (lf 7010555475006696325162) (lf 1597575)) (node (lf 15503515811) (lf 1026906483658801180) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 981896874993221690) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 8781397851398063046664) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552966797) (lf 98965106786356) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 8486322023603420708908) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 963882476215304264) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 909815095054909452) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 136348502523962) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 8412535051706494795828) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716439) (lf 1026938369899003990) (lf 16577716439) (lf 16577716439)) (node (lf 3195163) (lf 909808495569223700) (lf 3195163) (lf 3195163))) (node (node (lf 8117288054694580748428) (lf 1008926172627337306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 9150620987438333214772) (lf 106115557171361) (lf 106115557171361)) (node (lf 23623114846) (lf 6493884492663606050824) (lf 23623114846) (lf 23623114846)) (node (lf 3244363) (lf 7453376403172240179226) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 85771235688476) (lf 104465953521726) (lf 2483200005)) (node (lf 828759099600830600) (lf 1035913683047874588) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 119853881704506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493627318318) (lf 7453340364479616499720) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1433745) (lf 1035926877187244043) (lf 1433745) (lf 1433745)) (node (lf 1369129474381414416) (lf 8486367059599694495788) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085556881) (lf 1026940568519524424) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 891813890684928012) (lf 2007229) (lf 2007229))) (node (node (lf 3691241495) (lf 112159246352456) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 7822284277342989189172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644833492) (lf 9150612004428334268512) (lf 16644833492) (lf 16644833492)) (node (lf 3260711) (lf 87970997403670) (lf 3260711) (lf 3260711))) (node (node (lf 123156108116112) (lf 1035953265466703883) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161584323) (lf 954863182198407222) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 855780696961564720) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 936856481612562500) (lf 581639)) (node (lf 95669055742090) (lf 963856089278496796) (lf 95669055742090) (lf 95669055742090)) (node (lf 42336231399437) (lf 1026926274868215872) (lf 42336231399437) (lf 42336231399437)) (node (lf 1704112) (lf 1071931485487693832) (lf 1704112) (lf 1704112))) (node (node (lf 10805715085) (lf 1026920777309929483) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8265123241897275113548) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 7453178241490100633620) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 136348770959432) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 7896125296833490157620) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 1103478675124649996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 7305766419586253045782) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 963870382929657910) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134155788370116) (lf 828747002958528520) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391845) (lf 107762877792324) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 828759099599880230) (lf 286739)) (node (lf 125906229502117) (lf 8043600157037493141532) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1035933474257109050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 6493992579054663139336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143932933) (lf 94567328989228) (lf 42333143932933) (lf 42333143932933)) (node (lf 846773498580123788) (lf 7896017206044386557996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 8412697187890150195264) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 6493929530858903093260) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 116557561364538) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907527) (lf 8486529211176512684116) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1117009265149542484) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 8412697181293080428596) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913148743045081579550) (lf 134703329247300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195205) (lf 828753601236353050) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 136348770959367) (lf 8781442906086034505770) (lf 1335443)) (node (lf 127005875298467) (lf 864776895194464284) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 112157300195386) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181459499) (lf 7231889363602151653384) (lf 7181459499) (lf 7181459499))) (node (node (lf 7527046286980976582794) (lf 918833289358835764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 981879282807029804) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1117004865827602504) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 6272640659568023879692) (lf 2023607) (lf 2023607))) (node (node (lf 99516339626117) (lf 954868683179196480) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 864790088797077556) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 1117010363385987158) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326235) (lf 828747003898052630) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615890572) (lf 1035947767908483083) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 918834384642457654) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025212065) (lf 630578721601978376) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244369) (lf 792723705108496420) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 936857586492899398) (lf 11074084997)) (node (lf 101166882275464) (lf 8412634117704157593628) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 123152416636986) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958119) (lf 8191237149027105013768) (lf 1958119) (lf 1958119))) (node (node (lf 1433735) (lf 98965375500340) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 963864884029227052) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 123152416637000) (lf 1728595) (lf 1728595)) (node (lf 16577847487) (lf 891789699013197836) (lf 16577847487) (lf 16577847487))) (node (node (lf 118209782145171) (lf 117656804573256) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 8412580087702768582708) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 9150621013826612281444) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 738672809240461334) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1117018061242564708) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1035927976699035702) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 104465953980478) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 864785695783780396) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 9150566931048665137180) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 8043699256020504772672) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 100062672109575) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8412670155297269645356) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 792721505279934484) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 8486421107193269551156) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 134702523645972) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 7674737329858134196246) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275619) (lf 9150359765465805717532) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 981884781439172662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455)) (node (lf 3178857) (lf 108862389420102) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 909828290939273254) (lf 1106053)) (node (lf 56628540137507) (lf 819740901202378780) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486173379) (lf 116553870278714) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108012517094375590) (lf 828753600028393480) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 819754091852234763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 6493947545257412608012) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 123154631229498) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 819754092120686644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1117009263874359380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 7453367392674450538516) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 1026938371845161046) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475369022) (lf 8412724202890844700724) (lf 21475369022) (lf 21475369022)) (node (lf 15101321431) (lf 134703328591940) (lf 15101321431) (lf 15101321431)) (node (lf 3211591) (lf 7010528444612839030810) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 810733698323546123) (lf 1071957877793341482) (lf 1089541)) (node (lf 11208532105) (lf 8265006121918684200988) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 116555346772026) (lf 57729259970569) (lf 57729259970569)) (node (lf 876645) (lf 7305703361494888349704) (lf 876645) (lf 876645))) (node (node (lf 385041) (lf 963869282075574283) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 94565114003500) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 116555346772040) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 981890281211904064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 981883680853540916) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711868629) (lf 9150593986731289870426) (lf 16711868629) (lf 16711868629)) (node (lf 3490077) (lf 792721505414152214) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1008906378532044854) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 6124985639985762959368) (lf 15101305041) (lf 15101305041)) (node (lf 3391829) (lf 891803996422455334) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 1008892087766876188) (lf 114361558171728) (lf 13221601413)) (node (lf 58827831894059) (lf 8043735265026314502172) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 126450951569466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958063) (lf 7674737322161552801800) (lf 1958063) (lf 1958063))) (node (node (lf 1187857) (lf 100059450884107) (lf 1187857) (lf 1187857)) (node (lf 1450157) (lf 1035922479140896812) (lf 1450157) (lf 1450157)) (node (lf 5839151171) (lf 1117019159478976584) (lf 5839151171) (lf 5839151171)) (node (lf 16510730430) (lf 6272568606372032331796) (lf 16510730430) (lf 16510730430))) (node (node (lf 117659959222406) (lf 123154362794056) (lf 117659959222406) (lf 117659959222406)) (node (lf 136902151184565) (lf 918833285130944564) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610379350219) (lf 1103464381204840456) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 1117019159478976523) (lf 3422871587) (lf 3422871587)) (node (lf 46734143692867) (lf 8486421108292781178934) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 12349341800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 94567328710700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251149) (lf 9150593952646429409308) (lf 3020251149) (lf 3020251149)) (node (lf 121510062301381) (lf 918839884214009920) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 963864885371519020) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1035940071595622476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 891800697082265620) (lf 3227913) (lf 3227913))) (node (node (lf 119857170497674) (lf 1117004865827602443) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 134702523662358) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 936831192845123606) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 810733699665920028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 8486529194683838267446) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273252903) (lf 792721504474628104) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391851) (lf 114359947558992) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 828755800930730020) (lf 155653)) (node (lf 125906229436579) (lf 8486313007608072929308) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1116992771199942710) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 909815094786473992) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 352267) (lf 981879286095626284) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 9150620974244193681436) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769868) (lf 954868681233039424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 9060286522) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 981879283881033772) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804037) (lf 9150548947436481200212) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 156132597514252) (lf 1008922873824018516) (lf 156132597514252) (lf 156132597514252)) (node (lf 96111964126363120197550110) (lf 8043744285419708792884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1103475378200330276) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375425) (lf 882793498230161434) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138823) (lf 3187075) (lf 7305766428382346068006) (lf 1138823)) (node (lf 10847144912193109417990) (lf 954848888547131420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575395639430) (lf 7114129466) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 7674593206973476683784) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552868493) (lf 864790093561856052) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 101165808320524) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941829) (lf 7114014731) (lf 3556941829) (lf 3556941829)) (node (lf 11437512784544503578662) (lf 7896026217641687826484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 8412724221582542372950) (lf 14430134471) (lf 14430134471)) (node (lf 3490073) (lf 8191246162823429537812) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1117010364392734806) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 1026919678201331764) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973774) (lf 6051162634893771505672) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457353) (lf 909828290133966874) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 864776894657298443) (lf 101166881767472) (lf 1409392645)) (node (lf 11879620745) (lf 963856087936204828) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 1117010363385823290) (lf 50033081294923) (lf 50033081294923)) (node (lf 630829) (lf 101164197412872) (lf 630829) (lf 630829))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 7896071249239915102252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 1035945568885194824) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 8781415867995595816972) (lf 16712130745) (lf 16712130745))) (node (node (lf 954862087519248516) (lf 1116998269764829248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 1116991671687921716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354475983060) (lf 1117012562409242714) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162407) (lf 909815095725998102) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454621) (lf 1117015860944044043) (lf 123708011454621) (lf 123708011454621)) (node (lf 97322144410151951708749891) (lf 864791188845625398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 891806195445710890) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 8191246189211708604484) (lf 73735)) (node (lf 96218878664867) (lf 9150539909450900865052) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921925) (lf 963875879145504832) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949872) (lf 8191291192222633558024) (lf 1949872) (lf 1949872))) (node (node (lf 5435957257) (lf 963870384875814966) (lf 5435957257) (lf 5435957257)) (node (lf 1581233) (lf 8043699245025388494892) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 7114129415) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1035926877187407924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867162) (lf 1103463281961631756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 954863183674900534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 8781325793804024987656) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 909834887606386756) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 6494019617145101828134) (lf 155659)) (node (lf 12148056197) (lf 7084369465202851627036) (lf 12148056197) (lf 12148056197)) (node (lf 56630687883331) (lf 981890277923356730) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 1071944681372106760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 1035922479140667403) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 810742495758942252) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 8486466149786613104704) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 720658413146783756) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 112155286781963) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 9150593961442522431532) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761367) (lf 9150566961834990714964) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 7010528441314304147476) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 116555346771979) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 963869283418030132) (lf 12953575607) (lf 12953575607)) (node (lf 52232909938767) (lf 1103512761596231716) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522881) (lf 6272631660065350516762) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 98965106622475) (lf 7305703380186586021930) (lf 1204363)) (node (lf 12282355879) (lf 1035913683047759900) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1008918473160097850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598295112) (lf 6494019600652427411464) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 6346382602072256233604) (lf 98960878764043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 819749697295401004) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 981896874993221704) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 999887087602483212) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 136347495383051) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 8486322028001467220020) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038103) (lf 9150611998930776129622) (lf 14967038103) (lf 14967038103)) (node (lf 3244315) (lf 936830093333495828) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939732) (lf 1026940568519524363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 1116991671688314932) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556818512) (lf 828739306377019400) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260747) (lf 891797395594592282) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 918820095219302428) (lf 891820490707484740) (lf 4630814725)) (node (lf 101166882275492) (lf 85769021095964) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291179273090748661770) (lf 1117012562409111610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 7305793433487435923464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 1035926879670681652) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 864785693569187884) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 119853881704520) (lf 14027432081) (lf 14027432081)) (node (lf 1810621) (lf 936849886958714892) (lf 1810621) (lf 1810621))) (node (node (lf 5838725143) (lf 112159514787912) (lf 5838725143) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7896071253637961613364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 1071944682311630870) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531868) (lf 1035953267949748324) (lf 123158188531868) (lf 123158188531868)) (node (lf 15235326147) (lf 981884780365283382) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 666607518621007880) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 891809493980594224) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 8191291226307494019142) (lf 1122439)) (node (lf 94569476931722) (lf 8265123215508996046876) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996941) (lf 1035933474257174592) (lf 5167996941) (lf 5167996941)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 918828889097732140) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 981896876067078220) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 738678309751390228) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 954875276826345483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 8043699249423435006004) (lf 12953559221) (lf 12953559221)) (node (lf 15101305051) (lf 1103472078591655956) (lf 15101305051) (lf 15101305051)) (node (lf 3424567) (lf 7674728322658879438870) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 8265123229802647207990) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370084) (lf 7010456377123196321800) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359079) (lf 909835987118014534) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 855785095410728998) (lf 548883)) (node (lf 125906229436549) (lf 8264961085922410414108) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 105560230330426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 7305649318299359805448) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217805837) (lf 1116987273641295883) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 8043591158634331406380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 720660612170072076) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 117653516009483) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1035922479409578028) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1026937270387376212) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 981902372551442443) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8486484157588052852788) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 134703463465030) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227973) (lf 7010510430214329516058) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 891813892698193962) (lf 1597587)) (node (lf 8486322024707295297670) (lf 7527136358968959959068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1117004865827602490) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 7305676339897124077576) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046286980775231620) (lf 954862086109429812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1008900880973905964) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 981901273039798344) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 828753600296828940) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 954868679756480523) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 98960878813236) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8412724223781565628506) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 738678309885607958) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 119856096428122) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 954863182198292534) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101321425) (lf 5534689829625983565832) (lf 15101321425) (lf 15101321425)) (node (lf 3342673) (lf 855774099891798052) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 963856087935844363) (lf 108864000032838) (lf 13221568645)) (node (lf 101166882259080) (lf 8486421093999130017820) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 1117015860944044090) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 882780300735184904) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 981879282807144492) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 125351439925320) (lf 5839167571) (lf 5839167571)) (node (lf 16577716415) (lf 909804097522712588) (lf 16577716415) (lf 16577716415))) (node (node (lf 100065692762246) (lf 117657073008712) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 8486367063997741006900) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 1117018059967381604) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 126450951569419) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 100062672257078) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3211615) (lf 107764488863812) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 94562832187399) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 100064618692662) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 954857686116761644) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647172) (lf 8486529206778466173004) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 101165808386068) (lf 3383707) (lf 3383707))) (node (node (lf 85772310036618) (lf 1026932874555457612) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058205) (lf 918833287144243252) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1103489670777962516) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 8191246163922941165590) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 6715425576528734748700) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273482279) (lf 738678308946083848) (lf 57731273482279) (lf 57731273482279)) (node (lf 3228009) (lf 999910178688843850) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 936849888703545382) (lf 1138821)) (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 117653516124218) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 7010510420318724866056) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136398098442) (lf 819754097556504628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 810742498040643628) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8486529200181396406336) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 125351036928011) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 8265123247394833252438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638229) (lf 1026938372113596502) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028272) (lf 8486511179185817124916) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 134703462809670) (lf 15101321423) (lf 15101321423)) (node (lf 3227975) (lf 7305676349792728727578) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 810733704162213916) (lf 7305766430581369323562) (lf 872488965)) (node (lf 12416589991) (lf 8412580074508629049372) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 1117009263874179130) (lf 57729796874249) (lf 57729796874249)) (node (lf 876621) (lf 882806691161735176) (lf 876621) (lf 876621))) (node (node (lf 647185) (lf 981883683873701940) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1116987273641410604) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1117009263874179144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 7010528436916257636364) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954848892909928580) (lf 1008911876090232843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1008905279020417076) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950551) (lf 1026940568922259546) (lf 16711950551) (lf 16711950551)) (node (lf 3522845) (lf 101165808402454) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 1026943869671735392) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1026920777309962294) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 6272559592575707807752) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 909818394931970086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 1026906486276390940) (lf 122058139566174) (lf 11074183301)) (node (lf 58827831861283) (lf 8265096193911231774748) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982156300426) (lf 1117019159478976570) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911055) (lf 8191246156226359771144) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 100064886734902) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 94565114118188) (lf 106114751766673) (lf 106114751766673)) (node (lf 102157552558725185994768402) (lf 136347495776328) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16510599358) (lf 7010438369321756573716) (lf 16510599358) (lf 16510599358))) (node (node (lf 1543675913) (lf 125353386082376) (lf 1543675913) (lf 1543675913)) (node (lf 16711622837) (lf 954862082686779444) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 134702523547656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 765694407004733462) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 918834386655871030) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 7305586267904576503816) (lf 6778806309) (lf 6778806309)) (node (lf 3342687) (lf 130854233047150) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79174032212100) (lf 918828891043889196) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 8486529180390187106332) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9150503900445091135552) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252833928) (lf 1116992772475125814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 9150621000632472748108) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293449) (lf 909815095591780372) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 8412670159695316156468) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 1103489670912180246) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 738678310154043418) (lf 3244351) (lf 3244351))) (node (node (lf 10773348927598900822020) (lf 7822230220953321111580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 1026920777712959542) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 101165808287752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 122056528953438) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 765702103586127908) (lf 286725)) (node (lf 12148121765) (lf 810733701947621404) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 105557948629050) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 936836692550746120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 1008900883859898412) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 1116978477548781596) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 9150539929242110165056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 4832313355) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 9150566939844758159404) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803989) (lf 8265123246295321624660) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 6272640663966070390804) (lf 3260685) (lf 3260685))) (node (node (lf 1279038238836817932) (lf 1026937269984591883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 8265105214304626065460) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034767) (lf 1103478676735262756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408193) (lf 891800697484918810) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204359) (lf 3219847) (lf 7453340380972290916390) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 981870486714007580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 136347495497786) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361843598311524) (lf 8191102041038283653128) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 95118293049477) (lf 864790088797028363) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 7896026213243641315372) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1116998268758081600) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 882793497290637324) (lf 2040055) (lf 2040055))) (node (node (lf 5704425477) (lf 9329000506) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 8043600170231632674868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134423) (lf 1008923971389489238) (lf 14430134423) (lf 14430134423)) (node (lf 3522841) (lf 891794097059708948) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 1117010364661170262) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 9150611980239078457396) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 6124949611188743929864) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 936849887898239002) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 864776899690758172) (lf 1071957878195994672) (lf 2483134469)) (node (lf 12416491657) (lf 1008892084880998428) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1008926169741606970) (lf 58829979623499) (lf 58829979623499)) (node (lf 1639368545190641708) (lf 1071957875511640072) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 1187979) (lf 1026919680415924276) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 8043645201829859950636) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206735) (lf 117654858416200) (lf 15101206735) (lf 15101206735)) (node (lf 136905708437688) (lf 7010555458514021908492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1116998268757737483) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 864790089333997620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644751572) (lf 8486529217773582450784) (lf 16644751572) (lf 16644751572)) (node (lf 3211559) (lf 936836693490270230) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 1117015862219309152) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 7527136373262611120182) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7453151213295266594824) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 999892586502799402) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 891820485338775620) (lf 188423)) (node (lf 783720904639398026) (lf 8043744272225569259548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 981890277923422272) (lf 5436448843) (lf 5436448843)) (node (lf 15973613744) (lf 936823496263729160) (lf 15973613744) (lf 15973613744))) (node (node (lf 5436219409) (lf 963870381587218443) (lf 5436219409) (lf 5436219409)) (node (lf 1450129) (lf 8265060173910305767468) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 8486466156383682871372) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 7114129419) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 98963160629300) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253801626) (lf 1103472078054785036) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 101165136936982) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 774704902646890524) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 8043744286519220420662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134550210374361710628) (lf 720660611901636616) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 936856485370658884) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 828755801064947750) (lf 286731)) (node (lf 15369412773) (lf 819740898920677404) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 1008911876090232890) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 6125057697579801018376) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 1035922481624170540) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 7527082324569524437036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 963875880487796800) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 6051207673089068548108) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 116557292929082) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8486529189186280128556) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244303) (lf 7010555462912068419604) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638235) (lf 116557561544788) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 9150548929844295155764) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 134702523793446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 117656804573195) (lf 7453277332776530870314) (lf 1335435)) (node (lf 15503581351) (lf 85769020981276) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 1026932871938015290) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 828755799051681800) (lf 7449960491) (lf 7449960491))) (node (node (lf 7526974222789667537028) (lf 98965375221812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1026932871938015304) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 87970326315020) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670547) (lf 136348770959418) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 819754095341912116) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 1035945569153761366) (lf 16577650887) (lf 16577650887)) (node (lf 3277083) (lf 999880488116797460) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 1026940571136852058) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 864791188308705334) (lf 106115288670369) (lf 106115288670369)) (node (lf 23623114832) (lf 7010393326728413020168) (lf 23623114832) (lf 23623114832)) (node (lf 3342667) (lf 7674755346455666966554) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 954848891969896476) (lf 107764488405060) (lf 9463472261)) (node (lf 96768164659336) (lf 1116978477548503068) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385788735498) (lf 1026943867054456890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648378493627121710) (lf 7453367386077380771848) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1433739) (lf 98963160465415) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 918828887084433452) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206673) (lf 1117012562409111624) (lf 15101206673) (lf 15101206673)) (node (lf 16376365244) (lf 101164465848332) (lf 16376365244) (lf 16376365244))) (node (node (lf 5838921751) (lf 116557292929096) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 8043645206227906461748) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 1117015860944126048) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 6272631657866327261206) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453062800) (lf 125353654567012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624729795) (lf 1008906378532159542) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 8781316786604770230280) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 999895885037682736) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 94561892663307) (lf 936857581124190278) (lf 1237127)) (node (lf 95668988559498) (lf 8412697168098940895260) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388872717) (lf 105560230395968) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1035927976698888203) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 747685509006147604) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 963882479503720524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 8265060178308352278580) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 1103475377126588436) (lf 14832853205) (lf 14832853205)) (node (lf 3506487) (lf 882787997316579350) (lf 3506487) (lf 3506487))) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8412697182392592056374) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 7305604282303086018568) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424615) (lf 936857584882286662) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 882806693175001126) (lf 548899)) (node (lf 8412526040113556504708) (lf 8412535038512355262492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1116998268757737530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 6272640657369000624136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 8264952087519248678956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 981890278997311552) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 6051225687487578062860) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 119852807700491) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907479) (lf 9150611997831264501844) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162391) (lf 101165002719252) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 1008923973335646294) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 981883681927544884) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 16443179112) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 6494019610548032061466) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 774704907143184412) (lf 909828291207708714) (lf 1597603)) (node (lf 11879637157) (lf 7822284264148849655836) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 981901273039798330) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 765686710423339016) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 954862082686615563) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1026915279751823404) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 1026937269984591944) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 7010510422517748121612) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 963875879145439243) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 954862082686664756) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 747685509140365334) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1117012562409111563) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 963870381587251254) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321377) (lf 5682263782215928414216) (lf 15101321377) (lf 15101321377)) (node (lf 3277139) (lf 90170691747876) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000375941) (lf 981870486713761803) (lf 1071965575314260038) (lf 10000375941)) (node (lf 1400875) (lf 918820093004709916) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 125351439925306) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911023) (lf 8781532959386884407304) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1008900880974020652) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1117018059967332424) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 5682272796012252938260) (lf 16040845503) (lf 16040845503))) (node (node (lf 117657878806662) (lf 119855827861576) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711622839) (lf 864790091615698996) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 1117019159479009382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 7010510428015306260502) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 126453166194790) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 8265060179407863906358) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 828744803935240200) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 108864000491590) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899020805) (lf 94567060275244) (lf 4899020805) (lf 4899020805)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 8412634137495366893632) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 100062672109579) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 9150539918246993887276) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 1026932872340865100) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 855771900063236116) (lf 3178761) (lf 3178761))) (node (node (lf 119857237680266) (lf 1035940071326973963) (lf 119857237680266) (lf 119857237680266)) (node (lf 12684992669) (lf 9150503893848021368884) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1103490770289606676) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 891795196571336726) (lf 3473723) (lf 3473723))) (node (node (lf 55528894275589) (lf 810733698726395932) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 747685508200841224) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 111061412675658) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 999900283486847014) (lf 1204357)) (node (lf 10846928735012479320070) (lf 864776894657544220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 119852807815226) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 7231871349203642138632) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112709673787525) (lf 98965106671668) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 9150395803058917769260) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1026926275271098432) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 738678309214519308) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 125353654517818) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 819754093060210740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 8412697199984778100822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 882786897804951572) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 1035945571099918422) (lf 121506840682645) (lf 121506840682645)) (node (lf 21475369008) (lf 1008905279691817012) (lf 21475369008) (lf 21475369008)) (node (lf 14967070935) (lf 134704133898320) (lf 14967070935) (lf 14967070935)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 819740903416971292) (lf 7453340383171314171946) (lf 1409359877)) (node (lf 11879637129) (lf 864776897476165660) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077023300) (lf 1008923970718318650) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 876589) (lf 891813890416492552) (lf 876589) (lf 876589))) (node (node (lf 385035) (lf 981883680853491723) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 864785691287486508) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 981902372551442504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 7305676342096147333132) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087519248530) (lf 1035933474257109003) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 1026919677798334516) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950549) (lf 9150612001129799385178) (lf 16711950549) (lf 16711950549)) (node (lf 3178789) (lf 855771900197453846) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1035927976698921014) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 828743704423596040) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490133) (lf 999890387479543846) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 1035913685262712860) (lf 1071978769453793374) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981896882577490058) (lf 136347495776314) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911023) (lf 891787499989942280) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 100064618414134) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1116987273641525292) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 15973728446) (lf 7305586274501646270484) (lf 15973728446) (lf 15973728446))) (node (node (lf 18790662164) (lf 125353654517832) (lf 18790662164) (lf 18790662164)) (node (lf 16711688377) (lf 981883680853655604) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1103489669972656136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 792716004769005590) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 136347495776267) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 8043735279319965663286) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 7453160220494521352200) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 891817190561988670) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 918828891312324652) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 1026906484061798428) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 8043735284817523802176) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 105562176487482) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 1117004865827848268) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 999887088139354132) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 963886874261880843) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 8486457135990288580660) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 134703329050692) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 765699907918315546) (lf 3277119) (lf 3277119))) (node (node (lf 12148056227) (lf 8043591149838238384156) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 9150611981338590085174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 855771899257929736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342701) (lf 130852622024808) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 792723701350400036) (lf 548869)) (node (lf 11611185285) (lf 9150395794262824747036) (lf 11611185285) (lf 11611185285)) (node (lf 56629748359235) (lf 918839882200645690) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 999887087334047752) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 1026915279751708679) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 6715425585324827770924) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989720716) (lf 8043744292016778559552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 666609717644263436) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 9328721978) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 8412724198492798189612) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295802005) (lf 8412697198885266473044) (lf 14295802005) (lf 14295802005)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 156132597465100) (lf 1035944471588290644) (lf 156132597465100) (lf 156132597465100)) (node (lf 11732412989545260630046) (lf 8412679166894570913844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 1103490771363348516) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440961) (lf 909815095994433562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3416479) (lf 828759099868315690) (lf 1335431)) (node (lf 12282290339) (lf 1008892084880883740) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 954875276826345530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621353597059760200) (lf 747672311913824264) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 864790093830291508) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 954875276826345544) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 891800696545394700) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704687637) (lf 136347495383047) (lf 5704687637) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 8264961099116549947444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038151) (lf 8486529212276024311894) (lf 14967038151) (lf 14967038151)) (node (lf 3162395) (lf 7674755343157132083220) (lf 3162395) (lf 3162395))) (node (node (lf 6936696433977169445004) (lf 1008926169741606923) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 1035926877456089140) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 6272523563778688778248) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195211) (lf 101165405372442) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 85770967253020) (lf 891817192172601406) (lf 4630618117)) (node (lf 12416589961) (lf 1026906483658915868) (lf 12416589961) (lf 12416589961)) (node (lf 50033081278531) (lf 1026940568519524410) (lf 50033081278531) (lf 50033081278531)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 1035926879402246196) (lf 1187975) (lf 1187975)) (node (lf 1369129474381430800) (lf 8412580083304722071596) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206733) (lf 1008926169741606984) (lf 15101206733) (lf 15101206733)) (node (lf 2007261) (lf 792710507210866700) (lf 2007261) (lf 2007261))) (node (node (lf 5838659603) (lf 1116998270033264704) (lf 5838659603) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 7527136372163099492404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16644833494) (lf 1026943867457142880) (lf 16644833494) (lf 16644833494)) (node (lf 3227943) (lf 999887088273571862) (lf 3227943) (lf 3227943))) (node (node (lf 105563922071696) (lf 1035953267681312868) (lf 105563922071696) (lf 105563922071696)) (node (lf 13624713411) (lf 864791191127326774) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (node (lf 3490135) (lf 93469226631210) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 8191291225207982391364) (lf 319495)) (node (lf 783720904639398026) (lf 8412679153700431380508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1008911876090298432) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973613744) (lf 999873891047030792) (lf 15973613744) (lf 15973613744))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 8412634126500250615852) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 963882477557563468) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 6493947549655459119124) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 136348502523976) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814563866) (lf 1116991671688036404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 990912328639266970) (lf 1103475376589717516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 1071957876451164182) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943859833552900) (lf 8486466144289054965814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 6125012661583527231496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539297) (lf 999906880153960516) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7010528451209908797478) (lf 548875)) (node (lf 15369281669) (lf 7822239228152575868956) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 1026926274868150330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 6272631650169745866760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 94565113888775) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8265123235300205346880) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 6272568601973985820684) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 116553870163979) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1026915280154820652) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1008922871877861460) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 882806691967041556) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682651) (lf 1117009263874179083) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819292335) (lf 8265123228703135580212) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393488019486) (lf 1103478677137915946) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359043) (lf 6272640667264605274138) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597579) (lf 126452897726475) (lf 792726999885283370) (lf 1597579)) (node (lf 15503646887) (lf 1116978477548388380) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 1035940071326974010) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181459531) (lf 7010528434717234380808) (lf 7181459531) (lf 7181459531))) (node (node (lf 7527046280383705464964) (lf 918833285130780683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 918828887084318764) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 112157300195400) (lf 16040714439) (lf 16040714439)) (node (lf 2023639) (lf 738667311682322444) (lf 2023639) (lf 2023639))) (node (node (lf 117110136283283) (lf 105562176553024) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 9150404814656219037748) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 9150621006130030886998) (lf 14430036119) (lf 14430036119)) (node (lf 3293467) (lf 6272586621870053474326) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 1035947770123173978) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 100060390441014) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321437) (lf 7305541231908302716936) (lf 15101321437) (lf 15101321437)) (node (lf 3178833) (lf 765702107344224292) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 954848888546885643) (lf 909835988728627270) (lf 10000343173)) (node (lf 101166211170440) (lf 8043699236229295472668) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 1035951066443415610) (lf 113813212455107) (lf 113813212455107)) (node (lf 1648378493358686254) (lf 7674728314962298044424) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695883) (lf 98965107064884) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 954857684640268332) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 1026943867054456904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577847519) (lf 1071957875780075532) (lf 16577847519) (lf 16577847519))) (node (node (lf 84023517546408279781031942) (lf 116557561364552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 8265006135112823734324) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1035953265735155812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 6493992586751244533782) (lf 3195179) (lf 3195179))) (node (node (lf 123158188531856) (lf 1117018059967332363) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161600707) (lf 1026920777310076982) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 720658412878348296) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 96767761514544) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 936859780147445834) (lf 1368199)) (node (lf 1417261) (lf 8486484144393913319452) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 7896125303430559924288) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 720657313635139596) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 8265096202707324796972) (lf 3557187619) (lf 3557187619)) (node (lf 8043744303020015894674) (lf 8412724216084984234060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3449251) (lf 765699907515662356) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 981896874993221643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 8412634130898297126964) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 1103478675661520916) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 7453376400973216923670) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8486484158687564480566) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788124324) (lf 7453178234893030866952) (lf 134155788124324) (lf 134155788124324)) (node (lf 3457383) (lf 999907979665588294) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8486322014807327686684) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 112155286896698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 6494001586253917896712) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 819754097288069172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 9150566950839874437184) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 123151745237003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1116987273641803820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9150621005030519259220) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 1008923970718318603) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 9150566944242804670516) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1103490773510832196) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 828755800259641370) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 810733703893778460) (lf 101166479114282) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8043645193033766928412) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1008922871206674490) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 7010555456314998652936) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253969) (lf 954862086377865268) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1035922479140782124) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1035944469373550664) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 6494019602851450667020) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 981890277923356683) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 963869282075623476) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255893) (lf 1008926170412744794) (lf 15101255893) (lf 15101255893)) (node (lf 3440925) (lf 765699907649880086) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 869298094524989600) (lf 981884780365168694) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025113761) (lf 720657313366704136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375445) (lf 101166211137574) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 1008892084880637963) (lf 111063023288394) (lf 11074117765)) (node (lf 58827831877675) (lf 9150503880653881835548) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1117018059967332410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958095) (lf 7453376393276635529224) (lf 1958095) (lf 1958095))) (node (node (lf 927837190414745734) (lf 1116991672963498036) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879686289) (lf 1026915279751938092) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 126450951569480) (lf 6107619411) (lf 6107619411)) (node (lf 16510730462) (lf 720658413683654676) (lf 16510730462) (lf 16510730462))) (node (node (lf 963870385950048390) (lf 119856096297032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 9150449850652492824628) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 1103463281693196296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 7010438362724686807048) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 111063023747146) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899086345) (lf 94562832187403) (lf 4899086345) (lf 4899086345)) (node (lf 3020251173) (lf 1008892085552283676) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 8486421113790339317824) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 6493920523659648335884) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027071633) (lf 100064887128118) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 9150611993433217990732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 882793497827508244) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 112159515033676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864795044384964764) (lf 8043735278220454035508) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 134700107366420) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 8191264178321450680342) (lf 3506491) (lf 3506491))) (node (node (lf 10773132750418740527108) (lf 7084360458003596869660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 1008906379203444790) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 765699906710355976) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342697) (lf 999913477223727184) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 101166210678822) (lf 1335429)) (node (lf 10847144907794593103878) (lf 85766739279900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963883583311200390) (lf 123151745351738) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273498697) (lf 7305658325498614562824) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 98959939239947) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 819749695013699628) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 9150611986836148224064) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 765699906978791436) (lf 7986798679) (lf 7986798679))) (node (node (lf 3557007381) (lf 126450682773515) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 8486484176279750525014) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3408153) (lf 7453376399873705295892) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 1035945571368353878) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 9150593965840568942644) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 5460866824533992112136) (lf 14967070927) (lf 14967070927)) (node (lf 3293511) (lf 8781415875692177211418) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 85765799510027) (lf 891806191687614506) (lf 2483101701)) (node (lf 12416508041) (lf 9150449837458353291292) (lf 12416508041) (lf 12416508041)) (node (lf 12101532526851584983048) (lf 1026938369496236090) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 827469) (lf 909828288926007304) (lf 827469) (lf 827469))) (node (node (lf 647199) (lf 981883684142137396) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 7527136367765052981292) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 1008923970718318664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 7453250294686092181516) (lf 25233924214) (lf 25233924214))) (node (node (lf 954862087049461892) (lf 1035933476740448320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1035926877187293236) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354475983060) (lf 1035947768177016922) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195173) (lf 882793497961725974) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 123154631311456) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 100062672142390) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 7010429355525432049672) (lf 15101206689) (lf 15101206689)) (node (lf 3539285) (lf 91270203375654) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 1035913683047514123) (lf 130854232637544) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 918839882200711232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 8781541966586139164680) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 7822338316140471222316) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 8412670172889455689804) (lf 14698586323) (lf 14698586323)) (node (lf 135255903944894) (lf 675621314945531924) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18790662152) (lf 126452897726536) (lf 18790662152) (lf 18790662152)) (node (lf 1116998273120780468) (lf 1008905279020531764) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245001371) (lf 1103490769484300296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 882806692101259286) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 136348770959466) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 8412670160794827784246) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 7674521149379438624776) (lf 7047258149) (lf 7047258149)) (node (lf 3408225) (lf 104464342908990) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106507) (lf 954857688331354156) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 9150611967044938924060) (lf 3288702989) (lf 3288702989)) (node (lf 990906280989769924) (lf 8265096213702441074752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 819754100241744018) (lf 8412697176895033917484) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916693) (lf 8043744303011894837332) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 87970863185940) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 981901276059746388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 954862084163272756) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265136760400524181660) (lf 16442982504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309887) (lf 792721505682587674) (lf 3309887) (lf 3309887))) (node (node (lf 15369281699) (lf 8264952078723155656732) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 1035927976967716918) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 882793497022201864) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162479) (lf 828753601907441700) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p33464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ee8ac8098a3db01c48f6516b81064572890c7970de905e6044916b02f11c2606191210e1147e616880d6a3ef0efc8e4515ba2b6030a8fac2a1227d47ce3cc87a7904a1e9a8f8c08b055a035a22dc08d08b547be07a80d6a3db14bc0aa51eb80c6030c38488230dea01e40029142a3d30b7c06b51e181ea07223cdc5b30cd11c3606187090e1a208c40986f50f364784207445f811a117a8f3c06f055e035a8f2c4b30cd1478e2638668a3bf06d404091dea3c3001c03c51df82064776190915ca3b700ec04c471181861c448ecc7d9100a193a8ebc0e1092647128e9c48b00c60efc8e951d580c6474e2188410a3a30b7c33451cf81c212642fc91c4a31f0a848c747138e26030a8e6c0c30e12208c37a8078a397141c2a451c98c6a11328e3c6f90f614716219917580c645d28e1c7090185450e8a1821e8efb1df4061480d904e203433b50b180b642c28e0c3610705456e8ad82228efb1c3c401877ca297005c061914b0dc91d4e3ec8752a2a3022c8a8428383be0a0a3c9c8130f251e863c087a0a37f1f643975159a2b2030a385c70b018545361b080c3229a05aa8dec2b30cc146c604591b0a37746cc1ce428381160a0c13551b98df21c0a12ec36104b946de26b85830aa546d6041825c8ee3209c3b8517f810e03ac144917ea36720643c351b183ca0ad413651afa35a2dfc0908a04a35b047c0938a60a357135488346f18de21ef2884d0d30b511f2e41387ca8edf44243b74819903620628d4c71101851ee641387b8a34f0bb418351a5a24a0c128d1c4c70ccd46861768304a33f1d943c6882120f5467617183aea3371d943c688210d7d44e60749138a3330d943b78829102a1af28cbc4a501ad1bb607386eca32b01b41988152a3170bb48c5519384be1d3e061914b0e9d46460eb85fb0449463e061915b227d463640987468df3204c37c515d80ca030c8ae814ea3170c148c4d10106c9461e414876e8dd31d1c37488010c95461689286bca2c31d3c8b082c4a307013c851518185da449e89386bc8e032094380517f80ae02aa8b7c08300ce075c8b7825f0e8a45f6412874ea2b7456c3a3517b83860eda8bcc06722dd456638488230dfd1d0e06e827b05891bb6043804d01551b8e3a1874b0dc61bb437a879f22b145de38680c2a2eb030c384870d0dc61ba437a879b22b3456403c517390261e6a8b8c74b0fb21e7a8b7c1d7043d45b61df8513082d45ae018826ca2d303dc8b3c5bf039d459606187090dc61d5416251638e0245864128756a2bf023424f80d68e33204c38c515d8e32456e409870c8eb71bb43ad5159800e104289cc087033244e238ac8230e29455e1c982c68e5b200c3965149a2921d0a8aac8230e851ca64128728a2a70a4414a808b056e45460ef826c8f2f208c3cb514f81864536394914b904a1c2a0bac08902e91c6e38d88030e91452641186f4a28f0b8c1db514181164502859c08d21654516376874a8ff3209c3fc51438e96030c3768710a2830adc134513d811244f289fc1d7043944f60868178a2770b0c061875510461c2289cc0550155432610690c8a26f02240bc51358ca21b62880d1010edd44ce0f381e90d19437e1b7857d21bd44c635286c58d1e0d74362510789ea1ef435f86f18de2207a3e4c2e30cd11bce88386f30ede1f241b286750aa544be0508486a25b1a6431086baa25705a40c051298f7a0bb43788763060d43b6876876ea24f0c1c892c8170ebf209c3af5123902e1afa88cc69522311bbe40c86ef0f0e0e5a890c6e30f5e12f288fc4d309e944761b986cca2371a7c2048518a2330bd418b511782320c1a88ac68f0d89444e33a8306a22342dc01b510f8f7613d2886c7e30de21e241cc510b89aa154a884c6f3220f1e0c1cc510587320c94881c7830ecf20a43b347618ec20e643778786a20320a43ae50ff85d60c1a87ec56f0d9943ee0a68324901f203c33b50f98996199a87bc7370f77206c3dd50f58f9220a439950f38d4a1b62391c6f10e4543c63db90ef90521f22876c829102943ae3db87c190521f02874d0e30d19439e39b90e590361d82169c2e705a6035a871c0310066175a870c1ed0572099a86fc1bf014206b286ec6a3029a146a845c67b2115436e1b786cc84cb0adc13250d9856a099a86bc57907e211fa86ac5a721a7206440d87e08bd31a442f450d189a613ca867c01d00660fea142c1df050a0992298c5330a62045a866c57503910c3618681090271432e04684a7079a117a864c69506ae0dac18a50c7820a04e2862c2c521871d0c4118754a18312b429985a2a17f0db436650bd819607223cec79d2177200c38d50b9819e034c01b50b783c2078c34650b580e2129c20f50b38952117a858c313027142be3308669056642b625880d6a157042c27750a98aea120a853c4a30b45429607781c8a14703bc03dc06b00f54286082813aa13f15d424345bd8b7a1b3284ec695041a17ba84ac08d078e425284dc4a1213301c41e28420a12f01ac079807aa12b11c424f8456a127128420f50918afa423e1ba86cca11b19f4845c36f211315f43665087857209a23f4c8270fd1421633e90838aea1b32840c4450aad41fe3079072a0fb1a6c35f507b8d3a1afa83cc4e109c600da83bc6bf0cde0c1283ac2f306f60d8a839c1e5056a08ca838c58309ae154221ec4090879) (ReplayFast.packedGroup 6 0x23264e4891f2576217c04080830d221b3495c888b06e2232417689d906d24af68c38732a5774aec4e4c9c90c72274a95dc6910d9a0dd444592b98c7a274a142c2b705094ade040808306f20d9c48f52b58ade25d2959c2ed06d14ac60ef8266a55f0b541d749d9810201fc0c148ed8d4a2764358869711da247c040808305e60da43b988190d7d4ab625184cd01ad4aae26a85568dbf1abc36f52a980ce1e7c8b9914522ee003410f52a7810a125c3f252a5810e03a406b52a38d9611fa950c56f0acd4a7e1e2841ea53b0164056529b88b6117c1e3909ea49703dc92552998e021e6294bc3bf08664a562089121a24201e28fec0f723f94a4e0328513100e1e740a752918e2a1bfa947c04101c210e403c528d8aee06c2754ce0301b63aa2026c04d01594a2e0868152a51313942b05287821a05ca942c5f50c954a0e0898172a50313942b585930ac149fe1e28533246d49f606f804708da026293dc17302ea04542b05279833a066c3665277874e073a93ac6050c161a32920c52f248149ce3e3851ca4e3175c3465167875a03d48b3526f8342067c366526d8af61b321e7c3d1079e1a32935c7a1081d453604182a3229949a61b983148e9f020c15183610e9d499e2ba847ea4cb452410f526387960fea1d5c3ab0d9949862508420a4bf04fc2bd81aca4bb166c92dc6570dad496607a81c6a4af452410e52558d024452929c2f50629494635785990db50e8e1d183908dd31ba48bc524f80da035a926c0d5099d492e2db81cca49315e4366416b86c206d40b5524786ea0a4a3a8c2b123fd097e0ea825f0ea207e2922c3bb081d490e0369210a4830554019841ea47f0eec372523d87960ffa19ec33d06721a3291dc29b0bee192a856c2bf215948e62568533084948de256841ea46b0bb41b1523388da025a918c0e9038d48be25084cea45b0a2c366522b878a0fea914c03507f9489e003840ea18b0a6c2fb90c5043d4896289814ea44700c410a51fba3f60e42910c52b02b1487e1e28426a43b42dc10a521b8df201e290cc4af2131485e34a868f06bd4806375875ca28717e48a19178a3f70afc36b51f78d5e1b5a8efc2bf23b712bc06b51d7833e02aa8eac2bf01ad473e15f83908f8f1f1c33b51c981da11ec05751c381ee07228c8c78b07310f2e1e583c90d1945c61c882bf22df1abc2cc86d6a2c30a6413881d522c2097a3a8c7410ea145b607b84cea2b7055435b8342869314bc20f434186821a141a45143a2e210422c5c1bd0b15433603f91fa9053019c8a1482780ce456a412c04f00f5208e04291d690370a6c8e746e380d21b8a3bdc0670ef50976041825c902702148e44811810a47da407c49d0b21202e15391de901301a48c84807892a45b2402c57d2199200e03892008fff12348ea47fd80fe476a3fdc2a122dd01e6031807882d702040b5421d80ce087204cc07f0131097e041825e82db02040b6416f810205ba209c069082510460348410812b01fc04a444b810a112a207c069081d105e0348416882b01a420a422180ce0882112c0670449088e0338222829f01940a74449810a112204bc07f012d026e03f809a84c3020c130444d810a11323fbc81b101d1fb640d87ec8f8b206c3e2476b90361daa390c81b0e411cd641387348dcf204c37347f390261fca3a0c8130e811f9641191c28dc3208c37047a590461ffa3c6c8230f491e2e3c6878a8ef31e343bc47658f1a1d9239dc78d0e751c963c687248fc71f943f147cf8fca1f3a3e3c7e50f8d1ef63f287bc8e731f9439c47ef90121fea3f5c8090fdd1e8e40487a28dd720a437543c390520f0a3c0c8290fd519163c086448feb1e0440347db8f021fda3ecc7810fb51ece3c087b28f2b1e043ca47d78fb220123dac7d90fe9136e40184da8f23200c3eb46e5904a1b923c7c8250f211cfe412873e8cef204433b46eb901619da322c7fd0c89136e3da84da87871e3c1e140178dd6005a373c6e7002d1b9637280168dc31b8400b438386c206d41518382a42b0adc13651f580ce47d2870c08b21c1436604590d884cb022c132430d80b60c32142c08b0509424e038909288af023422b40b3810e02ca057c087015d17ae34885ea86331a5418c431b8d2a0c6a83fc06f20fd1166046845888bb023422e423380de08ca136c08b04d9099e045826684d3022c134426b811609aa210c071084105660368158815b021c05640ab810e02aa058c0870161055e036815682ab01b40aa45ef8d2217ba2f6c6910bd914263498508862f1a5418b431d8d2a0c7218ac695062905ce044817282ef02240bb442380e2108a212c0710849107e038841ea16b0f3485a521380a6428a839c06f20e5484615f9196a41f04140a9520d86da0a320d4d1ad1681069e0d486cb034d482e754817d1df5054e0368152a14f0134073807a8efb16dc853458b8b16053c38e83878efe0e1a2c5c58b0efa0e1a8e0c5b5039146fe2df81caa27f16d40e5442780e2109a3bfc7d90efd1d1e1538067036a47043a3913e8e9746fc3a5477b854e06d41b0913f070e1d1e3a388130ef51eb63c087ac8e4f208c393520980fe037413d80450129481e04491fe8e9f1d3c13050878116421a84bc053212d48161389164843f019c10f52038946199a387c5bf0391030e38780c2a40303e425080d6a3ff03e48fec4a301ad)) (q (ReplayFast.packedGroup 6 0xe062f881b507023a6475f8e8f1d6e3b046d380651046038475e860f0e223b0a74cc5f104f601147ac8e2b205e40b403280db252e40ac30790310e23125c388489b86ae18f444d48e7810e095c74c83611d8a239a74cc2571d32239e47b889b91a2467c8d0483d86ae4d2c062802b003604e441e83ad074a0ea40e493631136239c77188b71adb1a4c97548e78056006c09c808702d20d847738e7b04e63c3244dc0c503920ea41d283ad0056006c09c808b01123b5444d811f1ada3b940b488e70ad61b3276ac02b003604e4043808b011226840b493811dce39d413d8ed49dcf22dc76c811f117d3b5676a8f0b1e020c8411b8f0493433a5c7978f951f320c8413d8f8f046e3e2a41ec35706ba26449a589a1107a3b9c12b88609dcf20ec77390eba33e469a773c0c50036022c79b815b00f637da4d0c02b00360d5c09c808701124d947738357270a00ac00d813926ca095c9ae808d01124d342b385651db226842688581131a43ac47b535d8056006c09c936504ae4d729c2c02b003604e49b28257270a00ac00d813926ca021c0448ee79d2609cc13a8f7f04823dea771c087011239b413982751dce09047715385a6ba15bc9c1c64312ed4e06043808b1d6e05f47844ec584ea09c4762537f902e1d7c8d04e99810e022413a82711d314de60468087098e120a9b9c08d0112165c2b2536581164d949b9817d1ddd4dce043808b1d3d4d769ae8860a6d715dc0e181aca1f718f44bb4edb89aa13d276cc08d011215b49b94ed59daa3b5c1d28eda916f3b64090811f116d3b6641d812710a13b5676c83611da93a5635190fa932324b447d8e9526f2219c0b489b726fe15b44c8936b05e604a418387630f7a447c9ad89a4a6ff24b474a937910ce05a44db88fb011a02249a685650ace26942c084d109be43ac4c8537d8ec61ef488f50eb8d460534090851b21d613d29bcc8fb05e60dbc043802b003602241ab88d726f206bc09f937b8d261b329bcc57b0ae226444db937789aa049c9b8c4f526d30c1c92fc7650f7d3e36043802b003602247c64e95810e00ac00d808926d2219c1b7835726ee4dc444a8e95075a3e3692f81a69d2b021c04580891d2a277c12b8e9704f63e5274ac0870116022474a8f8b04e63e329bbc35711ae23ec17981ef048246843ae918706d24ddc44a825713bd4dde1b79375810e022c148537389be159a9b8c36f26df021c0458292a6d34da49b7817b010e00ac00d808b01120d5c09c88d7023e39b477182751dc94dbe0bd80870056006c045808904820d5c09c88d7023e39b477382731dc94db626b9080a6d32254043808b26d222541b6808701160904148536b86ae235a9b4c2d5051d4d4e1b89352a6ab0db49aa536786da0a429b2c08b01123df294bc493252d4d8e31e8860a6c31b2c9aac08701164d529afd34f10d54d760b489b2a6b70234044935989ca16742b4535790d218f4468535585aa0a429a9c20505254d463b88768a59b1a54966534f8c7a23da9a6c08d011213942b3534b8056054a977c36d25dd4d2636583b6a68f1abc36d466b8cd619c428c53458ebe0a0418541eb83d607b434653438fbe16a29a0c083053246a299fd2dd06ea02b28f9c493077e105c8f9844ca67b125c1df85fb082d4cee22c845f267315bc9735337810a12543f25335854e06f48bb53339e2610dc7875331895e1092997c2b1074e0e4283bc3990f0a1e1c3af881920ed4cb6028807aa657017c91e532988ce118c73e5327a2e2073a992c88b20f54c8e2e285c917f54c8625786d6a63f03dc0748e82a63b123421891210829181629383d10dae1814210531b8c6a458298cc54f08914c5e02d813ea62b183c11951c7a38e12f2326c6350c994c4e04582b701ad4c460899136a61f1b9437b4de38f0a0e626eecde30c6a3772986c05f006d4c2e2e993098d6a1a32983c2db06da028c1485305893617d420853038a5e4c060868156a5ff149c97ec4ad08494b7e25392dea5f70bd41b98316a5f30adc1c852f78a6e0fea97ac0eb015d4bce8728786a5e30ec40ce86cca5df0b541db52ed840a0c52975c5730d994ba63559114a5cf13942b14143820e05ca09ec143003a04f2972c12103094b8e1eb84f2a5c31a3c36652df879a1082200c0a905290fe61fc802108014b7607680aea5b71ee427952d989be142296bc3f10a114b5635b8534a5a70b8c33152d186d6083418e52cf8d0e17ac2f4805f07920fea966c36b0d990c6617a8318a5970fc42f652c98ee643948d352c783860ec2962c5cf0bd14b0e2e88036a583020404292ab09aa443e88787cca57f4adc18352bb8266142295cc5d10b9e00da95bc66f0d7d4ad626f8560a3d31a0c2b051b38d221b324e9c4c70cc1272616791e893631b744c4c6590cae035c0e08975899a170249ec65901ad23b634d88c98d7e222e8d983988383070406b485f826a0c6a417c1290309156e464855b0eee1f3c417885f00fe1ce40408182905f0204042857b0ae220ba2adc8c90ab6217c2be89750c76274a417c9b1255626222adc55b127a276439c87890e6643bc4178379073120be46488ed0102021436d85810aaa274c4d8863b2569156e46486cb11da20bc040808500fe020c95b86db0db2160425889d90e6643bc2aa89b10ade156c2ac89751f3a3a6c32182b9254a222c48fc2dd0765) (ReplayFast.packedGroup 6 0x4f2c7048df51c02373c2fc832111c6257a9f1c0c7039e4f8a94ac07100d638f42178e42926301c403589309e97031c0e793e311b924c66e5842f1b851b8e9f386e31262053446e8dfd86aa26fa498d3e712a11b8e49893e72262031c0e788b301c601c4037806d1e8e3d247a08f35091a17e43718f3d1bfa087a79ec015000a4a526fec2a9054e3d2c36a8f3c926344c406381cf00da01ac6e793e7126205344a848e391c637f2498d131018e073c038806f00d638246fa8e010d4a17e488a835512614f9e89880c7039e22cc9f1d3e327bd4f96038806d00d637842178ddaa7c701c421d93e188623fc29efc07100d638242178e00a7bb134c88d53db80e24f6c21884371e2d4f6e038806b1b8610a46e053d986de49b2825c431086e412a9ebc6f50f2e103a9ead299012d4f4e355835322294f46218842f1ccd4f3e35486c4a79b049c27d53cb818e01ac0e78e06a79301b49e2806b1bf54f1e012801902760dcc09f53c59de6056c79d474780da01ac6d9806f1b720344012802707260db41b7839f04ce05cc6df8dbb1b6a0c843a348c7844a1c6c0a7485d918e4ed442e4f6382b63d8a9e1c35511b94ef606381cf06de07224c1c02500324f0c4c193bca78701b47a353bd82b63bf29ddc06b1c0d3b7e1ae81ce93070d6c09f48e38daa186a459c8b3018e1a944df86c5039e0d54038806f00d637d47048e010bf2238c498d3b911d5238e35289bf06aa031c36281cf116601ac70380711c0238240378df50bf201b46e7835b064205346fe86d50c364ef429c899c916726fc1ad86a50d8a0d5447188b32786256446e93bb1151237e3af8306916701bc03588b31306237c49885ab05d61f7c3f3875f0f160c141ce81ef0582093276ecedd0bf23b7a9e1c9bf06b6238c06386a50d8a073c0128019027e01b49e18f4902b63bfa9e1c025003204fc038806d08664efe9df8f40a78344dc0d353bd937a231c475898727770bac09385ab060e3ff687287e091c7031c35289bf0d8a073c1aa807100da14e49dc93bb11c623ac4ce814d1e9210cc7a048e3a776031c0e7806d277a3d249dd80c7039e01c40378ffb1f7e3fc42fd842d08123ff47f488e302b61b5428383211de94ef606381cf00e210cc21c93bd1fc2141c9dfc15b1df14ef6219807100da3d029ddc0c7039e01c4037806d11ba25444af814d1e6a3d242fc8f40a77301c403786510c354ede2198f78a76b0dcc84453b38ae21b329d8c0711fa94ebe038806f275b173430c47c78d3e1f1c88d53ab824e447a9d4c29b10514e9e371821ea207440c1cc53a583a64e8e154821ea43712ec90d87b0a74342e4210539f895e10829cec3c708ad4e6e35886d8a733153c0b753978366040c0a7539580ca06ec8d4539389ce4e461ea868ca71f0a84112538d8372053a9c5c88b0d814e260c98142a70f071426485c0a70b0dd40d6928d2707041c89b538189560f5422c5379838243ea9b9d373023e049c52e5373940204845bd484da6e620dc093884ca6e7048408f88b2a6e301b40aa802b01ad4dae2a990f5a1ea060a9b1c65126bb1ab436b534f8d321aea932c4dd233f1adc34651358cda19bc9b850fb8aee170281ac6b107161b6a818c4e50ac24b7c29a502d8b9a17a217cc2f9025e0c6a815c37501520a42805d00b106940a6043808b04220a4a805c08701160b54102828e9f33499403c48e7a06e3b341399042906b20d4473886e9f2b1f0428d4f8b811a021c8544eb78242447a41ac8351d6e3cc678588949e5f0de4786c6ad22693c2e31e89de9e0b19044e84ee784f63ae2772c6a922293b8e04680890ae2159276ac2a10fc93b1635391149d6f0e044dfc6a5222921a62ba9378906b20d431e8869137e20d475b937927053ade41a88691d6e15d475e4eb78c7a26fa33bc6770f7a13ca4ddc641137521a641a8eb726c6023404388690fc616b4259864321f63b0e2be84829d7b190c87d4eb79d6e20d4320808d010e190c31e90fb139a26342bc83f109093ade41a83811d6e18f432089cc9d6f21a43de84f102f6021c015801b1d6e0c04094814109ea19b435f8e79268a205a75bc6910c864d5c87d82e306d6427436684790cd121a640f907b269d20d61c0886b106a21a24c8c20d0bd521a643f82f30d3a21a2441c56b26e521a6046808b0d7e205c74c887d10d22034448862f0c6240d2434c08d0112134426a92a1110520d643583812696264476c8883011221a441a81691e6205344408537018a02240e48f8090d3021c044836f035e046409a907b10d2268640b875f234d26462bc883d9d3221f21c0c35d13220e044d0935510d60d5c75e883d0af63ada41ec86905e621fc093883c9d7b0d5c43482f30d3a3af443f81271d613af634990db1d6f0d5c43482f3113620d2758d19b060d3a6631d889093430e049aa886e91b70824147471185d6047c183438186ba26441c0871111b524461b7808701124daa473c63d12491c461ab88a105d61c44420889b823e20f68cf83068e232284175808701120dbc83d88170ebe0c1c08c8127035e15ec488438186ba26449a58087011602241ab883d06de3e341d683a511ce4d3c4d0835706de3e341d683a511ce0334046808700fa022c016889b0e220e0474c827b1d1e0c847584e999eb20c848054381846608fc1c04711810e022c814827b1d75))) (q (q (ReplayFast.packedGroup 6 0x10c421681db01a6031c83484cf0b7e3fa20edc1db01a6031c014801912fe186c3cc83fb0a0e1d1c21884331e56133c2df8efe8e8f01ac014801907f6141c28183fd09fe034c063806f00da36cc6dc89311b96144c6e385f9099e4bdc29e899d0d9a4ebc2e687470d6a17ac106835e8f33379430d89bd0f323c8421984c71e553c8603584c71b8d1e664de81db0c361e6421984ff28023caa3ccc06b08c21264037806d00c2371c6d98db908e237141df8dcb0bf2201c3cc87a70892152c2a793cb1b6926f630d806b086210bc6e5461b80e201ac30d89bd1e5a3c82835c5030d9941460e9821ca09f095c83a4e4380e201b434386810a69186e30d8e43137b141c4de4e4380e216fc77c461b80e2034c06384cf1bca11e427f861a92ff13fc1eb81db00e200a400c906b20a245e41fd83ff08e2390c78891cb00d601c4827858100de3e842b2854f12fe093c0f7820d09f622ec8cdc7bf0eca0c2a721d05122f241ac03581db233636f4035802900320fec2388e3f08c213fc72183bf00d601b46ea806f1c32126403085f9100e1e643d384490a9e37a48e5d3890d99466e014801922f20fec6f293eca2f301ac038850727f236f2833cdbd1e2210c4789505180d641448bc90671c8145e682884312529414603580711c7a414421d9052a0d701c4281917920d626f4788517980d6140c4de8dbca0d700a400c850307f611e4218906788664162831c0c7033a0722734c1d710510c4615091788337009400c8311033604e2733c1731bd9394639f87569c9f09ec8b249c1a31a087a4dcc3911c8d265634e918521fd13fe01480190d261a441ff41db89fe076c038806b005200644ca89c10b66396c733842b137239426f2c507281927064ca81db00d637947278e6703b613fc4ca8de51c9e16bc734842913813d8601280190d2a3d824e0c06b1ac227047294f618d2604fa4e0c507138139a60ed89951bca393c0358e649c9f01ac0148019085e10ac4dc8e4e9bcb26540ed807100d600a400c8e591bca10d44dc8e4a8cd719ac2fe4de5932a01ac0388e5c932b13fc0388995086e10b46f280710b6616fc7f74de5a0d616d47f6499583b6265427f4d75a336469a4dcc507137127069e386cc937b00a400c89b9a81a0fea4cac029004a00644ca850707fe0fec09f813b0d224ed24cac071132a10c483185b51fc126564ca90670b6a3f924cac5b30b7e3f9a27fc1db1aea04947b084ff137a265421689c10c4215242828693239650224cacd751ec213fc4de8409132a04944e0862103b601bc03591cb1c86399c7138e530a4217ec21485491cd239942828de489ff076c6ba8f6127ea04944e0807100de01ac30b91cb27de15242a384ff0a0a26e472984291bca39929f7ce43085638ea7b0c1db27ea35d409289c100e201ac2a38e5d137318844dc4f23902e1d7c87f41db83b601c47918f2100e201ac796cdc308763c92791cd7503b601c47918f250b6604944e08621277226f20edc0d3018e076c218842d08664fec7958f1d1e5a16cca0141dba836076c29d812483b701ac0ed8dc89373188c4de93ef1371076e035941900d63d840ed541b80d637249f9806b283316cc0edc9311b8d07660ed81d90dd5505635d86eb10291bc637886ba9ec3034c06384cf0a92151c9f8806b00de36e40388dc31b964ee42fc89c713ad35d62d28d751ec25052a0bc42b1c9d3796092869300e201bc036806b004a0064013865f0d9a0c4409c83751bca1adc1268535042a17a434486d5069550562d587e10e420582a07c5cd0bd5271e3108623138d50360128019027e04eca05c695276950163d38744a7eb4fd409291cb0a921a4c2829405085a5022a02c1250a921a4c038940aa7eb01c4092843908664fd26bacd75280a503421c940ea8274ef4a08c4790d99503e09280712396365c7f085490a0a501aa06c0711b3604942a485052817501c7f854059ec2049406980c7085a10cca028d9920d2133c2a4857928133fa4a03d3bd0d9950166ba8125239535d67b080d3018e35d4216843327f63cac78e9403899e500623c86cd277a3bfa9ffc75f061535d67b080d3018e01c47908d751e4a133c21c8f1708f2186e36693bd1df1185e30d86810c2d4ff606381cea7f700a400c86930d220ffc6b953f99e224fb62198f14a7d34354360504b801e105a7b0c12500e201ac9f493ed1c7a412c7b091cb1e213d869f4806b00e24fb471e806d02b63d829fbcf8502fa3a9a9f9c1250a8d4fb69f6843727d2049403893f327eb4fd48e58fe0a7eb049406381c9277a06749bd8548a7e74fa49f693bf024a4fcc2a453bf80e201b49df53f38d26031c0e493bd24d94fc626e857925ad4fbe35993aea7db01c49f4806b00de387c0368ddb096a12e409280c70a8e142c70081c9039e0e9472381b906420a9c4058ded031606246d78dc300fe03fc8ae53eb874a073a9f4c1250a9201ac21784310852394c2818d6127cf1b349f1d3bd27bd4ee635693b8a797009489b4f4b86fa0d8a6f2c31106de0d7a4d0c75f0609260e4d086c091c736dc6d0817d1bc922ce06381cf27911b8e3b091a6824b44c445980c700e201bc03681cf0dc6142c35485391bfa3d2c9f18959129a16a43ef87b911c6038c88a89830b3a255476d815b024a3d247a08f350bf24c72471c0c7039e01c4037806d00d6) (ReplayFast.packedGroup 6 0x71a23cc021083d076e30e941481ff17ec9d140d380da01ac07f81db137a357c0698d591b9e37044eb40d381a6031c0148019085a13fc23c84cf12da266223cc42d086211e427f86cc88f3031c036857d08f207247a2447989fe01b46e084791e7d35ee2be81b09abf26f49de806d00d603fc0ed8dcf00da10c42198f7908661b240368dc11e9126f607f81db137a36c46af44ff80da13fc6bd4db1886616fc0368f489abf26f42df806d00d603fc6e749bd80da03fc03589bd13af4f946ef49c78e061d040fc49bd83b603fc0368431276d26660368dc7085a10c47b5485d8b7e066e349868f0a9103fe0cd815b01fd20b62bc850881ff03fc0cd81db10ba20b44cc499d8cfa19e429a499981fe37624c3c18b015920b62df882c90bb261c42e8546930f01ac34789bd096637046d8842b1bfd217608c80d3018e21742a484dd0a1215ec2bc81c9099e38ea42ec0d3018e01ac3478539024a26f42c084b3099e390c6f2885c8b1f135427940ff81fe13fc2c781db0336034c063806f00d6056c6d8898713324ee46af8df51c0a17e44eb89c707e2133c29b85b3133a144c9dd4d5f8a0613fc037806b1b82388c2fc94070a6e16d44ce85131cc5261e27f802900320ffc1fd885d0b9a4ebc6f286c30a892176037806b1b6221742fc8e231b8237d242ec987024e048442e49998d8613fc29e8539024a144c6af89991b62187c9dc899c9b6301ac7328dc11c11357e06980c700de01ac1f893af099e267473285f91c4511d626a92da81ff076c21880ff27be13fc0638029003207249de847512db41ac1fd447589fe422207fc0ff03b610bc21884ff00d6389c6d88e670386357a07fc1db0862066c2c7847501fe37c429b93df0b6a38d4217843100d639849e884670a2625b271ac08f096642a2713c43127bd03fe07f819b03b6163c23a8df18a0613fc366843127c503fe0cd81db0b1e11d406f8043086213fc07f80d300d600a429e93df0b6a4f442898df108b111d602184749be31184063806b0b6a420c1d481c702f606349da809706be1c0c18f8719272e053c0dd8df088eb13fc2188029011e3b7c00c83fb08ea4f9c23080df00fe10bc24680d1018e01bc0358061004e4f7c71385b521064f441d481bb038e05ec1ba809704ce1bfc76a8e349dbf00a400c83fb0966031c76f90a90afa07249ef4edf8052006424183fa8ddf1bbc3604e418b66152c2d14dd5863e4be2416c06b1bfe10ac7044799885a41a22c7c19b02324f2403581db00da163c6ea8d79085a10c47af87991ec5163e0cd815b1e2e01ac0cd815b02324f246ad87990b1e39023ccc0d3018e16fca0984ce8b1f066c0ad929483b7163c27f819b03b620b46e087989ccf031c00c81c7039202ac2dd90be9cb70e941c8479982b601c403687988b1f20b40ed80710b1e37044984dc38a8e15ec7904dc181a6031c2df81c9099e15f4a034931926210dc21c906c9b2f09042f54d5f818e49bc0e3458f80e213fc2c7482d8336076c08c93be8f333dc421d8f748b1f365c21c8d9a870b16e436641db80d601c40cd8e3d03b63804038806b00da376c07f858f27fa0e4c035807100da376c1d28e47037201bc70f83ad1c720a6c190814f0e3a1dfc1c2458f80d601c40368ddb0b4a16fc2da8e591cb606ec6e08799105a268c2c78e391cba188c3108999133a0904a07458f80d601c40368ddb0376123c0378e1f00c20a6c07287130fb2163a3ccc07100d616fc0368ddb0b6a396c0dd8dc11cb2123c3cc81c30aee14dc6ec806b00e2357c014801907f64ed4366835f063e370a3ccc06f00e201ac70f806d1bb6031c01291c1038e072472d83ad074a16fc71c8e471cb20394247880b1ccd076e03580710f3239640ed806d1bb638f46af814d029638042dd85b51cb6123c3668dc380de01c40358e1f01a2031c03080270752071c0cf83751b5e099c03f80df231e38ca6e0c06b00e239642da8e5b091e16ec0378e1f1abe0344063806100520064013853d1bb20fec36684610752071c0bd819f06ea36bc133807f0086037c04b8e331daa1bfa3ccc1db00d601c42df8e0083b701ac03881db1c791d1e2f4861b8d0e14220edc50b00d601c406385471dbe38020cdc07100d6076c30d819b0f3237046e187471c0137063cc806b20c237043a38dfea0c31e64035842b1b961d1c7044f618a92151c796c5791e4313742844f1780e201ac78b4e3b80e201ac6ff8e05085238026ecc07100d626f47258e59086a39724decd571ca610a4732419b8c36076c038806b1c761e646ec89bd1c02066c6e149bd9bb21e6403589bd1b82066c6ff49bd80d610ac4de85bf1c1126f62148dd90f3201ac4de819b1c0938ee30d81db00e201ac71e8e3b1bf610a42df8e409e2f4fbc71e4de580e201bc35986189bb3009400c85b90ae615dc09d89bc9b8f01b40358dd90852377a6abc42f282d26f603593db1b8d1e66035802500321a54349813f1aad186e3cc84390c3626f46f285bf00e23fc26f2c7990872186c0388d9b1e4a1d1c7f849bd8f3210e421b861b00e241b20cdc19b0d9925fe13d80988f33186c0ed879900e224c6830843b20c91e6603881db0c363c5c6cb87990e8e3f823ccc07103b6186c2df8fe08c3710cc218842d03b641a43cc84c70c351e66219842d03b63c747b08fe90e8f418ca03461b8866)) (q (ReplayFast.packedGroup 6 0x54362c09362aa17542c321863b1555542e5ed95098c7a2a8286ad0d50d7d5186a3086430c762bcaa30cce10c7a2b7aa2fd46128bd541e00f803507f5539e029824ca9cb31941ed8c7088eb11d4a7253098d22173498454e5a9ce18ec31e8ae2a9935394a645505841e17baa54d4a91a8552e6a5c8d18aa07132c241550182aa0d02a7fcbab16ea11145cb54fd88b653ee25484ab28f553e606281cf1f1953de06585a2a9eb022404381aea9e7432ca6754f186f21b6aa15d42b090953be06a85a2a9db0f1c22c546b846e4452a31d46b28c553ae0df83b2a9d31ad411785cd0c29539e581864319d5445e2688675222d539631e863b15c9538e30c8615095e107a88bd1170a1153860b18556a9bf1e141ce54dd87aa17a2a6dc11f061553663af87c2a9af1f343e290dca9ab0f1c22e54d38f8a1f32892d1250615534602a80aaa99f054c29a54cb8c7e2f6aa45c8170ebe522ca658641299b1c4455554cb8e222feaa64ccf10c862c22a63c6411595531688486bea987046487f54c18ba207fc2f553e38d7e07bc9f14dc19b822e82a5fc63b17ad370635a8dc0a97b0b048dd54bb8ada137c02f805b0a1152e631e8af4a96f0b041ce54b583e62aaaa59c4d31a4144be2be912ea9631f5c3cf54af824e13d2a56c3df09e5529624f94a4a9570bac4069122a95318f458254a7824e4ff2a52c4c708b5528e07480aaa9434da427d549f8f6a1e7aa4ec4090c421afc40e87eb0bf9521e31c9486a9370bac35086eaa933190454d549785ca19a2961c5ef0bd60fd49615495a92a525c3208d12a92f18f4a4acaf10c722bca8ded1bd0cd1524e4f2863d149552465d5863d1539523e35a8346a913170c0f785eaa7eb134c9fa90fea8af173435a945693db27b431c948893db27b453e548d8c822c5aa45c9ef0c8229f28d2d1a520f5522632089eea90f18f456349ed8c7a27b2a42d3692755520e26385c0a90351f454d8641174551fe3df872502b947e617291f8a8fb18e431e8a96a8f71a9436b54798c7a18ec56f54778c8e199aa3ac057016551ce31e94718c76279aa37c1f328db0bac182539187a64e42a35c63b0c7a2bb2a34c1ef281d518631e863b151933d616091e495d7518467a86410c7e2baa67acb0f0c8633d2a33c64314a951963418562a8c72c5c3218cfca8c318ec31c863d15cd517e54d864316e5517602b80aca89f0baca27545b8c7618e466f534f8c3a4d3aa2cc12927f9515e1178618a7fb44d49fe543985b250e2a21d4431aa5515631d863919ed514e14682910cd2081ca28c0ed0159513e0f78304a89b013414a544ba80e1162a24c49f08b1511e5b7863b1745511616c8668a88718fc67e54418c7631d2a1dd43b174618fc5b9543f879a129c22c543d8c7218ec528543b8c7618e45b7543984120a328bfd17f0bdd50de26a84d31a3925660698958a34b0bac8d2543582524b02a19c6af0d1950c603d824ca7330db49cc542fa7c61afaa16c12d006d449689286c0a857117c2618486a1a716a486986baa85300cc22f53d1a7a22d9295dc57907e64aeaa13c351068150961b692e0a64b0dec992542381a6259a497c0d3125d50860b192b2a83f00cc010813ea83b18e45d2541ba83634628ddd1bb0d7d506e31c8d14a83318e469e541785b20a52a0ac69d0d794f9626393e4a8272724333540d8b921a64a0a540389560ae4a01540988be501e1ea83c70bd107b60f681df0bd5500e136803508bd4806175920121fd50060868176a7fb1afc9fdc81727f31d7c3dc9112a7eb497c27a53efa34a1b029f6d39308bd4f9e0828534a67f0b5499f53e585b2199a9f1d3ff102d4f7e352925aa7b7135495590f109e54f4631c8b60a79713a40a892d4a7934bcc1ce53c781ca1c229dfc63919011f7687787dca77b04848d553b78cf21b329dac6391731441e2699106a75f0b6c14a53a7a1a61b02880d2b3220246829d1c3df21a14e6616a8294a32346443df51078d36441a791cf2320f54e3e16e8666a71308242f648a981a622a29c2c2090bdd4cfe1048294a66b04a498e5327a1ee060298ed19b09f54c56069894ca5ef18e464152db819209b40188172a5a31a9436d529585ae0a52949c48f22c9343668686391a1d4a165cc86391739444e88984f4a4ef2e9431c8baaa4cb18e45a8521b81c6486a919c577270918162968604a29b06d48a6474f836a1d3a8ebc4ab2675472e0339334a32b038c98e518f83764a4a8bcc49b2509209607988249bcb12cc6f250d981ea49da4bfc04512fd355e2198d56a11f06dc9cc50698d264992832c0df2465418e15891ee84bb0a8c12e4813892e204a408c4931021203e0de880e90130a94404480780d2201a830c2bd262940a6076933e9ee30d5c96847fd81b61ff27b5c37120513a663218e989ec7116c22c84df078e14227afcf3f12353d162fd8e3a9e7f020404192b29e7b12c4790c2b901ad3c5e2568527253d3b7e0e190fa9dab1a9c3624e6787164e6a731c6af0db1398607491d69c870e949934e3b9e7a4e9a71ac1d7271d389e2ce92e69be31adc35a84229bcb10c44984ddf96c232d40948a469bb31adc2998346809b039c0264dc789be158a6e0c68d079636c62ea80369abf0f148494d5983ca43621f2c04b086a17841f249d7821a46524dec577211d26660ee823292db016405544ffa17e) (q (ReplayFast.packedGroup 6 0x4f248d3427f84fe4d14a6f42cd85b60b3406b465d932223b47f18bf10cba300c5df8efb17c615cc29b85c117d216045e98ff30f9a135c2a9855102d2110450c937b06ea2aac3208bfb21ae542a7f9c69b1032583435d4efb977e26444768fe317e23bec5f4859921f658527f1c56b2be13bee32e8c030d362efcb0b93bd11e628645968695223923ce9d582ed26d1197632e8fe31431197632e88ed13223bec2e0859711ee23cc2cd80d71fe64b841ba950a9fe70284ab44fe38a7a2f8c47689911df617042cb8bf121ee2efa77dc53b17d214f45f184d317a623b44c8856b0aee15d42d795ff17e228645ed94fd0f7e04841ed873b0302061c7f9854f1df63f8c7fbc05d219e04ea7f9cff708ce3fca32ed6190cba2ffcb09859917d2165c5f884d70b0223b429e8bd317c658043e1911aac33584c2cc8be90b2e2fc426b858101aa1a9447690f3057614f45e98be32c021f0c88d8bff0c2e18542e9841eac2f15cc2bb8be32c2b43dc50c56138d4a1b5c15f92d0ac23047c8d348ed91ee23cc266893d22de2fa426288f711e61334b088c030b661b741bc95f311da2f1ab08c5b328f54bb61b892ecac1f197c36e560d91ee23cc3108bff2c17553478656098252469ab03c3710d99581602e83faac0326443dc87cb2bfe17042c0859717e2163c2a883d707b6110423f8bdaabff15d427983db17b552d607b9196a64744ac87391a6932316d44c888f711e61b5c36d925b057e418c06b80f70cd126c60e295f289eb048427a49918d2e1abc3568bff0d4a300caff8be90d0226c459685b50dba2f4c323949d13224c8a4d8c6a5180616ec33c86972c021afc40b875f2bfe1a0447b88f3296a047c50c85b5136152d618594b503de17ac5fd5601977e1b341b88375165a57f450c55ff8d4a300caff8bc70d5a2ffc1bc9600ac07222c35e5601911644b45e955ff8d4a300c0e18a190d2e16ec9668bbf165a57f617695fb823e3ac249ec657127957e632c86dcabef11442b050f789aa048427a90f7225557d615991eeabe70e3406b55f18b2e1702af7c5cd13214ebe04f93aeabdb016402e81a6abd70dd40548209282d57a6043808d0909579e044808d0acd579696f926108fd578e0a88346abc30d1411b834aaae7022404380c52ae5577e3418685022d57761f885e8abb70fd4a8255d98b9e0fbc2f455d78bde17ac2e783faabab0fdca8255bba04e56eaae9c23b06955746344868106894d362b8934c8c1b183434655cf86de070c9464475902e11d4a3055cd8d6a186217cc3f705f1572e2e882010bd5572632a826cab8f06c40d68107262d571602e813ea69b4d34a598036ab870a0c13680c901aa0ae42678664a0070a4c14a82cf04d904ae1b981b1035a04ac80155c18b264b9aadfd0091d9a09d481b55bda78a37eaaddcacb2b7318ec55f55b784e20e5aadac3ef09c21422ad9c6430c7a30c2813c6430c7a31e2801c089006d3b9e8138ee7200556ae04695aaaae305c4ab855b1855a09a28cfc4e5233d56be02f85e8a0cb011c83255ad83be09aaad5c3c7006d56a622e85cf078e17b2ad3c3d308ad56960aa83468ec31d8418255a389aa19daad0c771101a15341b2515ba2b60d02acfd261273e1992a59c57109da05c4a599577aa36159aa59c5712aee158c22c81712171340e68194b31a15563e334958f0cc5567666d863b1961566e35a958d0d1956661a3959782221a32294c5210a5242daacac5eb0d120c52ac9c5eb0d12173c2e8831b025600da17cc37307de0be2ac6c2fb2b19472602c91c8ab231394abb558f894a133aac6c2fd006d562e25184ce85f304d417c5589896e16b2ac3c1710acd0be617c831b05ee00da0f6c1ed04d9561635b84e905fa1a32ac1c5770d993b0e0548ec2ab0315dc970557f8212042c346557d8196073aabdc2fd068555e62be8484aaef15c42b0557585da0bac5dc5573839e069a919c1c101ae027c919557189da158aab7c09f052155b61ba809f05b60a42ab5c4eb08b1113e22790a8aad3120c227d29b089e42caab3c02b2aad2f0e631814d178555965e3814d1919558e0698874a96b0c1c18582eb296955860f78248936315dc4d8555f878a108aaaec251265a092aaadc357228d55561f09554aab316649b15557803604fca7a555587be32c2aa9c57713121b5a681c4d509ae340a264c4c90982035a5b5c63f16d553ce22d94f2aa230b4c1db4db18ba636c22eac5d52a213e561f5850884173e5440a41fd83fa082c01b55518c7a3272aa7cb110c7a354aaa6c65126c6198c3a88660aa971e3437f55498c8218e458b54ab8d3a52aaaa3c6410c722c0aa94d5290eb9551632c82d329d6035aa6cc30729b2146aaa1d2d12a6a168aaa0c2eb024e0c1aa9fc2eb0d461fdaa9ec05b244554ee1ef858eaa730ae487952f387324bcc18355378ebe1c7aa9ad0f309624b428edc07123b513be01a84eeaa670d6c4df54d789ae160ca6b91b6a6d3049c9b4553185d64ddaa97c127294154b673185a30db9534ea69907088b712a422d552b951618f45b25529a1de154a098c13104260c6aa93d1150d521502a92c5812a470de496850dd89ae160c86e55218b0214d2a8fc57125c152160939484aa3b15f4970551b89521162a8cc3db21a1545e40e87eb0bfd545632386d6aa27049c76d551184521862a87c5810db5) (ReplayFast.packedGroup 6 0x22dab25c1532c9300c411956478c7e33eab22c6590cc5590e31d8a84ac831a3c34a8127175158feaf385a2ac7b4e7c29a563b85da095c1b456398cc258ac3315637a9f6512ab1ac09f052949b6349837524d958ce29390b487a70f4c2ae845eac6304644c1562f86da0e2c9575229803e48a28c5c169231557d625895f4ac5b0d7c12555a789ca569a728c2ef060d0b0e54c8b3f04ae2e9a0fbc0e10532075401f8271058639440fb510981c24422a6fc69329bd58aea3d875121e558a62b5857702ed589e3658290aa47015c96e4ea3aa463a8a085c1070216158ab12c57b0a11494e1a79252a4cf131c933562381160ae4a5a5047a08e17e48095621854e088a7a2c49b1e89587e06d8078ac3b0ae4136561989421092ab0c351045e092a7c1d5f30db50c9619286750a393a967c1817d1d49548e0be8f80a963274444a81f311ad51567788eeb138f011413d89c712fd510e0188138a7e755fc09c53eb820605b29e1c36f03594eee0f58266a6fb11c49be53b184e60a64161537d893e53b297dc173244b0074912525585e60d9274bc08301023a5a91fc5e71541489601983fca39b268c07980f10cd146d601a803305fe0f2a884c299058d441608681549fdf013c09f4fe781de073a7e6c4a7079a109a7e5c5f7274a1d343ed86269f7b003c00a88288c9718f43254fb9878e546a79ac5f5082e52c43254ae780ca019c1934ae586da0b541464ae3a14e092212fc63104bd2b862b585970ac521f62b68e2690f74684557451b8a362bb4566887d10f61884b058ae8897b122c25e4aa180be085228dcf35151a26fc1ae8abf06aa2a84175851b15c21aa429c8adf26ee049c57192f30b3a53c228dc9bf1e6a2a345728adf09a60d545508127029a0bac35183070eba1a943b387c1064a02f428d4ae595ce14f45724ae7937e2b9c5748fb906aa2a827dcc14d0d463cd454682eb137e0d7455f8f0d06f24412573c9bf159a169428585f10c3e1024573835506ba57645508423029a05647a081cf22d2525a79acf3515da3e14573835b222a1a9c574861f15993e161ad820d24aa17aa7a3c12109f53cd67a38f3515d13d1eaf78aea9e77174c20d86189e6b18845664f33826a4bea76bc6870ac6159c1ea951a9b9f1efc3dc878b0fbe5862494c36b1251371e53a940f14e5268e029807a929b18e453b4943869a4462494c34d24a5247e1b6891e91f3017cad548d38b3a5642451c5812a460e6244ec5fb0bee414a431d455288520ce0c58173004a4a9204dc3bf092601a404281b30e261c2c3d6917d0e0211248da8169013520ae07284bc8f07018c8e6476981160ad406b458989260efc207451787421b3228ac1bb2449144607985b32b15143e7e68fcb0a263ce2286c9a30f09102e2b68dc68783543c2d4430386de1a4c936406180c23b5a0ecc0c727d5018603085471152053443181250b021b6c1bc89590b061a8c06982eb064a1da43b887b9275625344aa856d09be158c0b193d9120503469be91a6817b0de4a8740b981c201e205ac5810b510186030858127e501860698061206a2372030c92f0a1e031c0e7851712b222a42c1858901a601c403580250032018428a8513028e38049d8815b1df204e409f85071fc201049e180b501c246ec4768928816b05ec038806b1c02034401380790dea1bdc39391550e0205b48fa8f851f8606441338ea704de0252030c50f018e073c038806d1e821434288806b1b9e3cec454851701a6018441583990f0e1e0c39081d902ba048c08d80b500f21bd48aa821d044202f4205930e816b01b40ec806b1b9e01c47a08061017202d4070821d1e721d1412086e51e660f0418186ea9057218ca78451780e201bc0368f350a263ee2287c12501a6031c038806f00da01ac03085431056227447c8833206a250c0e795611252046428388ed1e8e381c7de8fef1fce469c070850f028e145c02083bb0eba0764987489d92b2225e884907c9057256409280c700e201bc036806b00c2234c415889720fa1a6c81a8815103e208445181cf113a1f8c3c593bb23760e647a385ab1c0e3ef47f78507053a03841bf850f028e12347f3870b03b2010491f561b8d72151a12fc5db04bd4eee03693baaac3031c03681cf27774eec77e94c582b63d1a459d0e70301218e43186a52845218e431892f0d621a5ca6286bf10421e2c35c886300de01ac1ce82c106be22cc08c9561285d58661ce961799ea16b2a62c6b1112e41ec410878b07320dec44e49a38ee24f62431c86312b2268c34b94c4ac2b0bacafd53d985da0d924d1c6af13463b5e0698950934725642c188630b021ae43578ed71346150a76bc0d312a9268e33c86832c291466269851890c7218c35288d290c71abc43186a50a85218e35286af134619e4ab4835111f205349ec80c700da009400c88630272072408f8ed6ac2b15b42b180250d9a0dbc0b9560d85ba19a2b00d109225957fe09484faabe313942ce8534ab83056c704557980de01b4ab8c6890d020d1aab4c06f00d60b8c128555b85da1baaa6fc56d0d994c3e987807886470bcc1bd8322a94b095414653c985ba198a9ded4a525354da615c934583d609b299fc36d267d4bc605495789fe70dacaad413186e604c24bfc0dd12fd3bee2b595c097e315c4ab84be9820a05522c5c0650b1526461b792f091db))))) (q (q (q (ReplayFast.packedGroup 6 0x1a14344861290630d3c17a92ed2bde24c23eac0910faa20c416c89b913a2198c32889db127f187c4b4483181221f54418889492633c1444a4871807618acb0f886b8fb61bf2418c0911e161f560158dfd0faa20c406680c500360e444358139038e24c443888b692630224770486b819a20c46fe83910056021c00d808910d6069c438813e8fab20c406680870056006c04487d510d6069c09f8dfd072221c63e992d090d720c4017801b018a073c29d853d22d23e2c1fd8841120e22b44a788f312a5210621989308fab20c406281c70fa920c69e996608fab033c06680c50faa22dc418853926e120c676c87d3011a056ca628f431e82153c41847d5803600ac09c808d010e02243ea8da324160334043802d1cde3bcc06d803b06aa4a5c2f885f904663bb23eac01b005604e443587d5108121ae01593d306ba054c9e247d5819a37f41c887d4906310cc4ab47d58faa0d8477a47d581163bba0eac3850cd1040e031808d010e01f40458089201e3e4c75a90251eaa408c80081d501b600ec0818433077e4c3a3e9c0cf1db214f429c85a2812302446fe87d3129626e4435808b13be276c44a87d5125a095c49f866910e2091484b85ee8fab1f4c4a589b9112a277c49682570faa20c411b8e2c8fab021c045823f0fa9252e0488dfd05b23cc2490c3751f1921c680685f9206521ae04894570fa502463e9809110d6503c11a894a90d702443e980cd010e022c01682331b4a36a4b30899f1b5a090449089cb127e36bc13a886b10de36fc4384daf9c2617e4706493f9c6617e470a4921933e022c49088ef127e2754446825706f638ba6d6c7d301223694066802d046626fc4ed8e190bf238f26d4c2d901213696121824705c617ac3409115019a0e44016823311f6251c49689db06f6411a6d1d3f71df1272e6d785f91b49024604887d31372267a4a5c6ad275920c6043808b0137252c04d8da304e236a204dc27304ea3842048c08d010e01f404580891396266c6da883111f6277c4a3934b125a36ec1bd8deb1c5e36b47248e371bae096412b825b01ba124c1df81b30206026c061914b088a1cb4048816c9b7f36ec1bd85f91c3536d64cd8db525a2272c3348dbf1082021c04589250c7a21bc1ba82909b7f05ec9258925011a022c70186331bed36d63e9899b1b6936ee04580891c66376c6f646198b9a1a9c30c946b281d36d696886a5019e0314015802d1f0a0bfc6e986690b6637742f384cf0056006c04580892bd215e42be813f116e36ec6da83611b7d3776348868d0bd213f429085409ba703340168dd1849a503c11949cb810e022c9b388349373021c04588da8fa7266c3e9499f819a20d41c8499b818a006c03d496184e239da440ce710bc239f23eac2391dcd1f4e3e98dfd2cf51f4e4dc8881019a00b4119808d01161f4c3ea8e211c8a38a42fa89d48fab00ac2fc89db11de1f542858157011a022c4ea814d1bba374a3eac5f9011a00bc00d808b133e14e44b083ff085638c47268e550542124c1df86351e691f4e3e985f9139617e431c89d48fa70334016823300561f4c4ed88ef0faa267c0ab814d1ba11f56017801b0a7225841ff842b1c391f4e066802d04661f4c9a58dd08fa703340168233011a388424980871b4a02246f3808b1c2a01a4067807d020606cc3e98e250daa386c15183610faa142c4cd85a30a9605bc39680c301ba037c70b865f1c45266e2da8df48fab022c70a80891bce386c1b0802f0036241c30f842b13a2266c70e853907fd1f4e0448de70366023471083bf092600bc00d85130a9e16443ea87d322e61e9c2078449085611841fe8e1c9c8b385431a8e289c7f142c0aa4e398a0e0ffa716c08b1c59387e35a8e1e937326e47864e2b86da4aba70fc22f0c321a241a14e0f86a20e026d3d18727b126e64dc89bf13be02340458e2d1c7e194431a8e44937359ec4dc8353070126e64dc86510c2d26e6066832f0721252e6d38e0f04f638aa440c94b110219444dc4ddb86c2391a4dcc08b1c66023472b8e5f0c6a277a440c6a7222a3b541ad8355110217c40448ded011638cc066801b005a387c0eb83110e8a45f46ed8e13042a09bc4dc4ddb811638cc0eb80891bda021c6d780cd04ea26e612e89b8910300ac1aa81531bb6022c71980c5010e08ec11b8e39051e384c138886b029a220429d81cf1c01252e062802f003659dcb3d89bf12960d7470081cf10d20ff24a5c08d010e36bc72b8e4b08d2252c240835d22d238024a5c9730c3e252ab3dc9df0c722742b3cc4e50ad159de4ed80cd005600b46fe823311de387c71e835d02a6376c19089b8aceb00d401982feab9308bc16c824d214e0a3c334866301e6572400f807aace715ec1b791b28c3715e41f8861b25954a8601984eb02e64a82b38c4510b2a1582b37c2932cdb03ac056566b8ba20804965566986e2081414656678b3a47da08ec2f1023a0c1a4d0cd6113423672b32c0ef2659598e0458087052220d2b30d3551069366e34786930a8926862188d9a8fd3153c5cb45e58fd2268433985e4acbf157c2d1565d83a608828c2c69d230a51b223dc47b25394f5606f858908ce4f52b2dc1df11f15966233921aacaf18e45255655927a45bab01c69d2c05594e2d0925a909718ec4255651894642bab27ca63024e281ab26c1190d8e1b24349869529ea) (ReplayFast.packedGroup 6 0x3b542a34e57885e3a1a72ac1d30536039425884ab1d0a3a047378085091a01a471e8e550f3e45cc8a29177043a06ec0db831f1bbb37747354e55877e1044729c5f91d0d3936077931f1b3e38f401f8e469c93055c7354e4781c601e2313c627082138c69098e7d07763a243258e77048638c2722c0e5097d38f621884291b3e484c73e4e3784e20b12719c3331cf138c62fa8e7d110210ac9828627a93e189a717c3bf10221ea48b99305085610cc73e90971b3d0f4e25483d29c5b0cbc73c4e29810639a270dce1b0c93039415484311e89157605b85f706221d343fa86490c6a15747404e2583a2075c90a8e748c9317dc14d864884d317dc7118083001a39d486282b704de09a2711c29b00ce20a48b281d103ae09bc1328e748abb15742598e1d1c434c7c7374e1d894e01c42fb93131cea075c18890c522aa09c437a8e71287e11c473e928f1c37367c1228e788abb3a0c3258e7f2196386c2ae8e7a9c3706f40da8e850abe39b22aece830c9639fc1e680710bee02fc011829b1ac6386c73681b3036e39ac74285330aba15647e6815502b2007418f959b04461d3476b87b308c220aa70dc55f1d0a06ec73589d71cf1385e000800d1f31384e2f884ad00e2183c7398e870536008c32a91fd01ae3a0c0778d9f0876384c70ad6331d01384e042848b23d5384636a8e7b036a06e47368e6b0abe44f23f9ce870c970a7c0728e11058a17d424687f31002192a3f9c29f01ca384416285f5085e1fcc32086269c2317d414f848d0eaa1e943274ded9cee0a7c07284311e8a39cc6f68e0d846e39e26f6ce771d0e10c414f848d01ca39c401f80790dea1bf43d287b322f218ec4154deb82a604340ac8e6d036e379e2958e849bbb4a2c7364ddb858e39da6ebc0ff1cfd374e2fd83bb0936105a6dfd2c927b136ee2da85349b6b0dd404f81b09b5f035c49e920324b536b6172866901e6094a6d4c3152232016c09d4d7989ba58f24f4c2d92cd1272e7518ef29373266412949b3936609d41388e9093673a341398f4e935b321451f812916ad268e31f8aec931b26344f4812713c1263608f8121151d254e2be847e929f4ca478d446388c63c9c2348e8288c711b42318e80929714bc490c15b1af112f623184bc923b2754149490785461c22152c2a50c9922de52f8127140522b6219887091231354887855090f316cc07b83a9039d216e07889a290a310c42148e529063173432886ad1062184a425c6390c82224227ac13509e92126117825089eb0dcc2bd94f488d7006c016821513aa272a13cc63f0c7627320cec639136504ae16c89b88123135427a402384f2212c048801b033a021c0168023005e09e4095857d129509e60ce809108d624849ab409184f2024476c86b911064d6c2a147fba0f643b483a427984f221243fd484b810e022c9a94849810e022c9a9894a8ff709e4235819d0056006c09c8645917e20ec45888d1088a214213cc46b01221ae443482790ff6191446247fb88d6024431188ac8e0f1ae42a4427981221ae413c89570c461c1c4d64279833a021c04580890ff6212448381691efa3a4c13c935310f11fee048819d0d72023404580890c461c1c42d891d02d227347c386331ef91c1e43486458b621522235c84b023e006c015830102f604e40ce885126ca021c45b8ef31cde09e423587fb0c8a1c1c3fe81611b6e1c7c12282470ebe3944a2a47fba6ca021c7378279012218742ef87fb1dd608dc77648b7823e253a428c08d010e02249058f86909721440ce8087011222dc2d88953034e212c430495390a222dc2d88301033a00ac00d81391242252a45bc851060206740438089116e069c2bd89210a0e57a44a548b790b618e4430485181220c040ce80870112006c015813f034e22dc42880890602021c00d802b027e069c45b895327fa26324a9c301003600ac09f80870112069c45b894f929e18cc9b2494f811a021c044920b1dd121469fe88508b6315e41f895e8833b03142d881cf03920dbc9aa819d0056252c2be937b2aad16c60ce80c510d216c44a781c712a627544a58da5810e022c92349d5803600b449f4953818a253c0e385b1033a006c0168953042a272e1ba937492a721a4043808b051e252a4a7d355106a0b8c00d819d0b6200b49aa8215018a01ec1a882528b63253c9aa88350d2240d42d885b7075619a24a7c869018a071c2bb86910d9a0dd44a5cebd1d32146a0cec19d018a073c0e3894786e61a54ac1419d86d6402c4a192cd018a00ac00d819d039215cc09d493f85b2085247dc08d010e120a048c091005e00ac00d802d2742033c0178091083e149c9b148ef84ea09cc781488d85b2198a418c0cf005e19448b7841e8fab05a47d1410392f618ec4ef40918faa02446fe834f05ea4bb479840918faa0244a99892c81231f5480580912a66251a048c831019a00b411987d526960244062839307222234a9988fb06f623bc08185f91ed205344d28fdd24a2073a477c7d5041a24fc4e8488d819a1f541c98391106200b4119809100e6276c477835b06f6093c4a58205111a095c4ea48318faa20c41ad8ec49297021c045894e906317c43ea8091010e022c496883111f6194430b8931129620d444a899f128e0dec4ef8257129f3aec01d80db011a022c81e92972075252e043808b040a4bb411d828e9263)) (q (ReplayFast.packedGroup 6 0x164612e8e89092e00ac01280e101ae03641508e7300ce04347368081021e0a5c28585311d0a06dc2a7859101851136413831f24410976015802501c2035c06c80bb1cf60a847398067021a39b40408111052e00cc01886d51d0a06dc81d8e81092a4cdc8d48755228a09b473a91f5063e0e441c982d31bb503861508e7301c2402c73a81d7091204347368081052e097473f84ad095e3a1474481b71c5e20a212ec7ff1d060a8473980e1201639d42448067021a39b4040829704ba3a2425884ab1d0a3a040db854f077e1c4c3d68633089909760eb8489021a39b414b801d01fe17ec3a68e290f4206dc12e8e85077e12a474047ff81c2402c73a8489019602ec73d82a11ce6043473682970056128492184a31cfe3a2474285fb036e38a2070c0bb1cf63e14741848b1b3e038473b8e6f074e45a2245c4111cdd097606587ff00f6367a05dc10d1cda03f401880bb09161cb412e84b1095640f4742425d89161cb405d87ab021a39b41508e730222043c0188d6304ba17c493a8e7f0e7e40ce0da829701fa00cc1b08e290ea705bc249874f8a96117c740425d806602ec3d5810d1cda020414b81b5054239cc033802b004a035c81991a90ea600c41368e7503ae097431e874ea07b3a0484783610e7d40ee22f84590ade158a819d0331d0a126424a8e7f1d0222068eb8880a067387473f848d1d0640cc2498e80a067132ca8d4e1d8a662202245c0bb0f56043473681b5054239cc03380810222043c14b80331ac6030c70e8e85206612342458e7f1d0214cc93a8fcca06702ec0868e6d036a020414b82a11ce6019c3d580c30056009424490259c42035a70ecd63093239fc93a939e8f57009401580d91f0a035c2528e828177043473681b501fa009401580311d12387406c8f8501ae3a0c25084a3093e39fc7428e810a9e02ec3d588110e7d02ee7c28e8309463a1424f8e810a9e02ec396879102da16340bd85a5217a39ba70ece89054239cc70e8e2f8bee3a1a70ec10d1cda06d41508e73052e00c41368e751c52043c0868033093a124424d8e851d0639fc2989092854338cc1504deb807e1e0a3cec49b0fb6367c21891750c1317d474342a18222043c0188d6304660a8473f833f8c12184434642a19ac6044408780310466181c744810d1cda0a5c19f82a100623e14741849f09463a047428e870a9e38bc39fc26d1ce90a8639f82a11b3d0cfe6b18111021e00c411986071d12009401580d7067e367c3ed80f31d050cfe015802501ae0364088810f006208cc0868e6d052e0a866b186071d12126c2f880811d0e10cc6f59174852f0a8414b8e89053e3872151c33f029d0a5e150829701fa00c481284a5095e12c42558e831cfe3a14740903304660c7c72b82a31cd6144c28a833f8f3a1622151c03105420a5c81982331ac6044419f833b1cf64da415150338cb6409614b8025005600c406b826d1cea0a64306c2e51ced181e303860c854339cc1508e75052e402e018826c8b231e442c85001837a37ac1988e7a9c6317dc154821f0e9a1fd4718402780623ba42f88027045239ca013d001005a009c8058083010a39d474082ad094e408e06b900f81ea39ba805c2a909223e140e88828a00300b401381bb03723a147378e7b095a418a79ac2a90a2617ec79a42a3854639d27f3c5f10c1e1ffc73f4fdd8566465a7e5c08324093e8e8a28e349f3310ec7434f8581c63e127c9c02100f53e3621492449f170a0c73a4f8781c23e1673784111b3d3da614f82c69eab15cc2844e158936127424b8e7f1c2a3a1272ac513082938de39f8d9e9c3b39dc70dc23b1cf11576038802301ae4c4c14b82bb056239d47398e770106075c70d821f01c24ea43a6855d0fea10ec91d8e830c6a38747404e3185521224327496181c61e0a440c4af084d1fce07a924e8fb708f43f98e768823104439fc23f1cf1104674380ef1ce61f6c90984111cfe3954851932d1cea008401c8e711102075c39f44119ce63a1c2fc92131cfa10ac1dd8e311d0a1264208879f228a0c4473a87db1cf209141238e711c6e39da39fd39f0be20c443a2873f1cf207e412389608fb7484c7448e7d1d0e39cc2fb80ef2cca39c44408f55274a10ac21a874d1cfe3a0c3ed84a10b7e189426786b91ec13d5673888811f953d3e21c8f2188420f1473e4e55895e03bc035808b1e4138de15c808b01de01acb118e831caa035a70dc0230bf217dc73f91df1d110d26744849101ca17c414b80d50a160d2473580650372089473982b51cea47649a042258372019419088c722ee45748c680110449231e005800d118d106e072829705760adc7398e751c3639c418890c31c6d0d2620d83489e870a5c15782b11ce639ec0eb83211e6b089438d93969e63149c7424f1b9cd60cec73d4f0b853238da782c10f2b2d3c0e8a480789dd3054c7354e498a16144c7244ddd837606dc6ee4ebb8f2e38b483f90731cfe17c420a8eb588663a1a751c3a31cf13a6673c82371ce13a4e21885b31d053a4604182a322ed3a3605d80bf091a122c24784911cfe3a047428e89011a3f34afa8e131ced39a61e690929cbf0f2c98643339cf20ccc7354e3180d603bc90985b5238239f47f3836f1cbe39a473f8e83077612342148e87004638c425880d7052e0ae415e8e75228639ca734c5112a3a3d8272fd2ff0a4e) (q (ReplayFast.packedGroup 6 0x105a061c0c307063a24012802b05661eac81183831d12019c73581b301020b1c73f8065052e122425584b1094a1c4c7408e851d061e841df85131cae103a061ce7700ce39ac0618e7302d639e41908e7b063e04341c883a51cdd05ae73b810d058e39fc012802b093a39dc0b58e7b1f0e0e0c74480671cd606cc04082c71cfe0a5c07e915d0a63144c36a8e8482d704347c380310a6205ac39f4531858e39fc012802b093904367c383831d12030c73980671cd606cc1638e7f052e03f401980d5057e0ae473d8e7506420d84086875302d50e0e0618e7300ce39ac0d982c71cfe0a5c2fd849b0706184473b8f870a620c843a58e7a8c230e0c06a82c71cfe030c73985fb00ce39ac0d980fd055a0ac473a8e7b03ae3d0c1b083211e6a142c40485311d0a1d147c287291d0639040b74383858e39fc0618e730bf6019c73583830c223e1c19f8e770c270c847518e7a8c230b1c73f849b018639cc2fd80671cd606cc0408065052e46a438991450f4214c407f8015029a105a298c2c71cfe126c0338e6b03660a5c04080c31ce617ec4134383858e39fc24d80c31ce617ec0338e6b0366020414b831f104e0cfe1638e7f00ce39ac07e8025005603647c280d71d06128c24f8e85231e3a02061c2c71cfe019c73580fd004a00ac018833f018603647c28f871d0639dc15791e71fba47fc119849f1d123a1418f8e811d0e17d48c740c38706019c73581b301020b1c73f829701863a2473c823f1d0e367c2fa91c48747128c2d985a2818702040338e6b03660a5c0328163067e0e0c06190bb058e39fc07e8031057a08cc18f82fd22ba145408b850b1d0a13b425885a30b6a39ba1c1c2c71cfe0094015849b091a3a2474182bd296a39ba19fc33f1d0d05ae1638e7f00ce39ac04081b301fa0a5c8ae85131d0a01948d4877f0e161ca40b5838302f60e4c89f8e6e867f058c1638e7f00ce0094015833f057a0e8c24ec489091a40921d1c067058e058c19f82bd0f5617c40338e6b036602041638e7f052e39e411f91c51b3d0cfeaef89310c261a1c08b42c780ce39ac032871b1ac614c41638e73067e39b40d982970102183c744822d0c2217c4012802b0dae193c25687f501ae0364389433f8226045419f42c7893a019c735814900ce39ac24e83211cf60a5c29885f10e361d2c18f8e79058e0e8c73b42c7852e3e1c38d85310be238a473a80671cd612741908e7b063e0b1c1c992f8858f3e1c71182c7001a27043ac474b85620adc73b8e751f0e38a238dc49d063e019c73580311c2a39e47378e8920c239cc19085918b2239ea36fc0671cd6009401586de8a6300cc29884208dbf1d4407c8e7b23ce0c847394591874a473a2aec29720e639d404187828a63127418f80671cd600cc01880d5019608cc73983211cf639e42118e431cdd12760338e6b052e03f4019849d091212b425384a11d0a3a0474181bb010a3e148ae850b084612742568e8500ce39ac24481bb09423a0c7c28297094e3a04042806523521f5c2578e890be2193a24ec49d1d06358c73c8e6f263e16fc8b484cf03920ea4844449d8066107c7988f85006610842f8841f09d2142c0338e6b052e03f46b181bb091e457404088c71cda39cc089833e889b02e4002821c8543038474442619c2e209a12ec71b1c69044670d8e72821b1cac8c681d701770c8410e4067852e03f4019810d1cda020405d82a104ba3a2415982bf05720af473b8e7b1cea39cc7c3836100ce04441308e7f1c3a3a144408e81211e12548a742618176097474482bd1ce6098415c8e7503ae0a5c729821e84c302ec12e8e89057a39cc033810d1cda0afc73d82b91cea0d841598e771f0e0a8406a8081052e03f40198745231a1ca43a99176822302ec12e8e89057a39cc15c8e7503ae0acc73b8f87057e39ec06a810d1cda044408782971ac617c493a8e7f20661d2c10f425d8176097473b82ad055e39d473982610e8a11342f88310889b09843a280bb04ba39dc1578e73055a39d40eb8dd70176097473b810d0562043c32380d50066109c29886de84c3043473680bb04ba39dc1588e7b055a39d41b082af1ce6075c15080d5052e03f4019917d0e5209840b786350e9d09762268e7f04ba39cc05d80d5006608b42978426889b0974739848b1b3e018c0868e6d01760aec73d82b51cea3e1c15080c901020a5c07e849b235245343ad817b089a0e4c0e38e6e889b3e1c7b4425d9f0e0974742849d0542019c0868e6d01020a5c8bb9173235245142268e7f0bf603fc4138015063e105c2858158889b02ec06a924084bb0974248849b092e3a0c73f8e810a6639a212ecf87054204347368081052e02ec06a803304ba39fc2fd844c854302ec06a80c9021a39b414b8025005602dc05f81b7036a3a147378e7b215a104415d8e891b3e39cc0708e7f1d6a3d12070c55d1d0d02ee0868e6d006603844008e7f017606dc742825d8a66107a05dc02b004a038406b8e6f263e097474487f31cee124406c80bb1cf60a84739810d1cda020471188011cfe164474085f10a5e3f32400c25d1d1200ac01280e101ae0a8473982971001164612e8e890056009407080d7054239cc14b85911cfe200673780d908224c7c3ffce3d1e8a367a2c8c25d1d12125c07080bb1cf60a8473982970066164421385f10c9e20048c68e25043d) (ReplayFast.packedGroup 6 0x1e44118816b1cd606e41908e1504c108c62458d9f087239f478b8e1523963a12013c411068a3a2401191e7004e39fc11a8e71039a106a013c489055e008c0338803083210747418497007242e41188026892f122c6cf82af0046200c741843b1f0a391c37d86fd0f6a1ecc31484bf0d7216942a344118822044220dc48b1b3e10cc01f848900ce4a5c03c8e810dea12a43cb8e85082a39541998e4888230d14744848b1b3e0aa40eb91f11cea073418891550dea104473f849b079910462458d9f1e9e122c6cf807900823c820ebce3103ae39d414181d31ce10f362198e3a868b008c2458d9f01860acc74180d71f0a12bc2558e7f1d02474c3cf9145252e00fc73882351ce60c447c5433f878a0f3473e8e81086a12f2163c31f054b0c8477441e59d1212c474280691f0a12240ee81e51ce239d414c8fcb04ca377214bce771f0e12bc2538e891d020a5c0ee81e51ce24c6c73a4297894e3a042568e85095e3a247c380670466099471b825d88760972132c1bb037a3c6a12ec063010a0a7c24493c70f064ca401c83c5217103fe8aa879701fe00549824223810a3a020b5c06702aa054c2858533063e3a14407877b0a9605aa0e6ce6f1f0e39dc7c28e8322ce39e20b5d1371cd9045603787691cea1bd43d2802301ae0af474484970549030e07c8fdc816f008c743406780660b1c73f80c31cda019c2448499092615747424067804a00ac0b58e85016e088c74484b101ae38840338e6e821b394c0864067816e088c744859102d63a1412e81cd022a39cc1638e7f00ce39ac0328297004a00ac20895f51c7a367c73b870d04ca1e7c3d091450dfa05242264265858e39fc71e82231d1205ac74284111b3e019c735829700ca073405b825d0b221c342c48e111d01088e05b816b1d0a00940618e6d044639dc9038e83058e39fc08a8e7304ba0a5c73784110ffd088e1638e7f022a39cc0b58e85016e00940158e6f082247f46cf86491d0502de0e681151ce60b1c73f80671cd60a5c11180b704ca3a242fd82251cf60ac415b8e771cea106c1888e830e9a1e8499e8dd31d02425473e40b781aa073408a8e7302d63a141638e7f00ce39ac07e80b71f0a3e1c7418e770dbe0acc156814f1d1239d438e85fb1f4509960e681151ce6019c735829701fa0afc15c8e7b1cea06e4190916a8447073408a8e7302d63a140618e6d00ce39ac14b80fd0abe3a04042822304ca3a2415f8e7b03724772132c223018639b40b58e850abe3a042a581cd022a39cc1638e7f00ce39ac14b85fb044a47cc73d8635056e39d2111c0d5039a05ac74280671cd603f405b8f851f0e3a0c73b86df05660ab40a78e891cea1c5c3d3833e839b0454739816b1d0a0b1c73f850b039a3e147c3825d1d0639dc06a85b30dbe0acc15685a31d1239d42fd8e35280a0cfa0e6c2c71cfe019c735850b022a39cc0b58e85018639b4012802b044606e47378e7b082216d436a8d9f1d1207348fe8e830c9239dc8f783a72af907362da80c901aa168c1c681710399088e1a281151ce6088c18f86071cf60b1c73f8e53022a39cc0338e6b00ca0a5c0188e29105239d40e9826525f239c4141826f072644ec73b4223858e39fc08a82231ce5181e1638e7f00ce39ac08a8e730642088e11185911ca60a5c08a88271ce50d160b58e85018639b401980851d0212a41a2422382d63a140618e6d0066035411180850abb3a041a2c55f08bd088e08a8e7300ce39ac032829722ee46341118e89057247d473a4223858e39fc14b85fb0445045608a8e6e867f030c73682c71cfe152c2af88111d01045608a82bb057a0354064816b1d0a030c73691c10b6a05c473185a2822b05ac74280c31cda045408980671cd60a5c07e80311ac609741a2833f1d12181c2c88233063e45740dc86d51cf50cfe19f855d1b3e0b1c73f8e1b1bd90d1619f816b1d0a09740618e6d058e39fc0338e6b052e142c0a583451d1239bc2da83831d0202143ce434580ce39ac0a5833f096605ac742825d018639b408a8113058e39fc0328297004a00ac0188d630c0e164425882330fca035c37a86d50d6257841a28e71047608fc72680fa8abb0b1c3ed8e7e870712a4b2f433f82d63a14012802b1d0647f4737425d804a00ac06c8f8501ae128c741416b818639b42c0825d067e0c7c018816b1ce60aec1198d63022a044c303935c867f05ac739825d0576019c73581bb058e39fc289829701fa0cfc8ae8083236239d219fc2c71cfe1eac19f425d82d639cc1638e7f004a00ac12e838301b23e147c38e831cee3f74157833f9d12182419f43839cf60b1c73f80fd00ce39ac12e85150e3205ac73981bb0a26019414b915d1d2239d415a859084bb05ac73980671cd606ec1638e7f0a260a5c18f8e1b1cee39e47c3823f046e09746cf8e71007e01e437e855d0f061e842f8904a84bb08fc74384331b3d05ae1c18e77058e39fc3098e890bf609740338e6b02d6184419f425d858e39fc0338e6b01fa0ab41588e751cf60c8412e85148c270e0c73b80671cd606ec1638e7f0a260a5c07e82b30f5616448ae8611863e184a2c8c03101061cfa24ec5fb02190e0e7c3816b80ce39ac0dd82c71cfe144c14b8031021a17ec744816b0106587473a416b80ce39ac14b81bb1cf20b1c73f851301fa457418f83210b2239ba086d2a91f7a)))) (q (q (ReplayFast.packedGroup 6 0x10dc3c186f5001a455410e40b78006009c7358e6f042e39ec0dc80d900ce142c35b880b044a0d2c73685f10d1605cc89b8571016e149c81840b78916367c001931f004e39ac06c8e7f25aa10c4088855f0445009e001900f01c202dc08a86f5017e39cc070850b1ca614ac0138e84822b019c0a98e77017e39cc070850b063e379c14d848b1b3e000c24c8e6f263e38f407f844d000e49ac3a6410d8006036408640bf80ce38cc0a9402789321e5c001848b1b3e10542188e208007000c73f8027017e12b40b58e84817f000c73f848b1b3e009c08a8e6b037239ec05f81b31cda022403881bb1d0a42b415040e180ce055205bc52f1cfd009e0708e83017e000c73f8071004e02dc739829b0916367c7c3806703ca39d40ec8e7d008210dc0eb87830dea021400691551d020874253831f26260a9473d41d9800639fc1e281e51cea022c0708e83000639fc038802703b2108498980d7083e39ec15c834883b302fc0018e7f004e02dc7398f87094e3a040428229084617c40ec8e231cf508a601380b71ce60a6c7c3848b1b3e018c05f80031cfe129c740808522ca09bc06a81e51cea358c291852d277507960708e83017e000c73f8027016e39cc14d848b1b3e3e1c03180831c524d048bb85f10fae1be40eb8e7d078a4b7c9cf8e810c9a3a220ebc041086e391a070c0bf000639fc0388027016e39cc14d848b1b3e3e1c03184a101c23a1c01180d7057239d404181d722ee38a437c85f1251e426c73e41d781c2000c73f807109423a1c01180d7057e075a070c0031cfe128403880b71ce607940eb93131cea03843d4918d029247d2070c0031cfe128411485f108420ee40708e811d1201c40f281d7262639d431a80bf00ce358c409844b0a96118491782311d0a06dc7378e6d0b7a06340bb42318b6e39ba114c0e11d023a240018e7f094201c40f281d7262639d431a80b71ce602fc013829b0dd1079601380b71ce60a6c7c380e11d02122c6cf80631d124a9c3aa81e51cdd076605f8027016e39cc14d8f8700ce0b1c41341d79cf606e40de8e6b1d0a3c3491c40e1800639fc96f85f1016e000c73f80271d12038473d80bf1ce60a6c7c390b50a1608942978e6a81c3000c73f84a1017e122c0708d9e817f000c73f80711c2a3a2405f8e85091e12547418e8122be195496f40bf9c2a3a2405f80031cfe009c7c385271cde384c9984115800639fc03391ec8007019c08a80bf0005052618f806702923ba2066c0670a16052c0664115816e39cc729848b1b3e009c14d8f87079a3a1a001c0031c7e000c03681d70926126474081151d09075e01380b71ce60a6c7c3810c822b045474184a30916367c8af81d7085a3a4c11441d7804e02dc739829b0916367c7c38f451d123a1c15c85f91cea0c443a691550f421bd420980070171000e08a8e83004e02dc739829b0916367c7c38e6b1cf2075c2f882311d123a1c0118433079a208c24c8e811d0a39bc2db825d000639ec0ec90ac80070c84b10874922aa42ec37a938d000602e212ec1151d0616dc285877d0706156443c81af238108c60eb85f10916367c01380b71ce639ac08a8e8305363e1c7a2849b093a034c71485131cea3a1425193131e19075e7358027016e39cc14d8f8703ae3a242fd849b093a156c0a6882683af04547418027016e39cc14d848b1b3e3a1c25285f90866156c411881b1d023a1473785b703ae39d418891550dea4a3c114ce7d08e2133a0ebc95f2c45045601380b71ce60a6c2458d9f1f0e10c42468e531c75044603191770f061c348c68005029a0872066c1551cd502de01382c10916367c05b82bd1d12044474180cd1bda39fa066c0b7004e044474182b51cea3e1c2458d9f1d0e10ec08a822d1ce24b7c0664115807e01e437d875b1e15044605b82b51cea0af474480271f0e122c6cf8e871c1a39c48b08f0b0c6a1d6474086f926fa4a3c73e40cd83ba009c2458d9f016e0ad473a82bd1d120354066806f00ce3a0431a8115251e39f402f8037078a39fc21985f5045a335a05bc06f02223a0c8af8e81016e075c73f40b782223a0c03784a1016d075e0888e8300de075c74284a3016f02dc06b41e5853e455c8b441d782223a0c0378e87004e122c6cf802301ae129474485f5053e208c0b5c16b1cf1044603780270582122c6cf8e87004610ec06b8111052e39fc3258e8903ca12c425582331d0a3a0418f82650666144c151858900061e8437e80fe8223122c6cf8e87004e3e1c03381d71cfe183c25684a7083a3a247428e81045e08a40ab811104b9075e2f884890916367c21d80271f0e192c74484ab1d02474c3cf91730eb61ec472285a51cde073c1c99109059239d40e6c26f1ab105ae8008111837639aa013c0271ced03fe2188e46804f3a1c0888027004617dc2fc8e891cfe0acc8ed40278916367c013806d00de01c473581cd1ce639fc219816b03ae23ac1908e7b1cf2090473881d3007e01e437a879722aa03fc10f8e8901821b5472a8e8483af009c2458d9f00e239fc219806f1ce6073418f81d71ce2090473c41d7acba00fc781416b804e05ac038806f0c2e1b549b1416b8916367c0378e7300e239fc0e68e7b054e0f342468e791d06459c7374027868a3a24011848b1b3e10440138e730c2e0aa40eb91f101ae39d40e682b101060c4473d8749231a) (ReplayFast.packedGroup 6 0x131426686791f05184646888cf0c0e183c5b98b6526c62e9c31086990ae615ac5bf8b9507b61bc42c7460d91a2233c303860f16ca4d8c5d386210c1a28145b9860726c62e9c5b288cf11a2170426284cd2be6494448f8b8b2c322a6c058840901263b42306c5bf038a1832307c575098e18249c3860dacaa24f46cd83ab0ccd09960ff82648c1315d4a4146078b66198446788d1292e24f2301c3f1205916f62e2861f0bf91646051844e8abb40e47678273208915668ad81528a6718e4a634531a4f61592296c68f0d52569c3464523821e0bfa28ac2d929820824331893d01da12f6b0e828e895b12941b6919d228e03dc8ea449d8106464a24dc05d1c710f1e1e389b31d1d125eb3a83ce852f053414b448b80ba141c867813e89130aec119448782d20dec89592bd24a911ce31c8ada889b0f3436d444b85e62032032c06500c6057a20dc11f024e28d220cc11f024e288a20ac1110bae438c00f813888271ab42cd865b0dad104634f87c10f0219aa1e6c3b1075e57d436c43c7811e26cc7a6827b1eb10e0e1e7841e8693007c018813a868b03240e3433f806200d4a8392c307fd0cd61899316866722dc090811f16f90cae07480b08623016491e42c9a3f61b6a163c2bb07210b1624a931881ff03fc24693d6856b06b402a81aa855344842c442a58bd2173ca1542a386da537a150cead08d23fa214fc05528a105de0838176853703a402a80ac852f047c0ae953721fd0a161e7842284d316a43ee855084cb4ae42f6426187aa117212ec63f0c7233aa118c207282d08a61bd9602844b0b44b22421d87e620b208ac21d0d3234d4786821d0d3234d408a869d17d653a4699869d043a2fac1c789a90d36346c4ac81150d2e190431f8afd19d2594c111c9c921f236ba10ec11522de1a6c34c8d1f0d3a2f94a748d1d0d2e1b641c58c8706f232f4311938a83cb1b040ae8723103d0776824903706c23e9a0ecc371040a494a0e6c28f052a1b2ca018482822b194408a418f890e120c0b6c3c708bd05ae1c592508293095c81b4115822a1a6469a86990d3a2fbc34d8d1f0b3240d4649925106f24e2a08ac6990046194432c86571a6a26bc69f80d7099a18f48e88b00822300cc0108138821b048409389fe81c3033452c811f16ed0336090812713f9031e04684a901ad00360068ec71d5e09c476040c18812180a05fc36f258d02ee094912909f502e62b780b78d2a581a033c37310bd00e631c8c50804f03b405540118412503a007c36f0765001e24780df08ce153c0b687310e5a1eb43828449000e025a006c00d205e09d4803400d84f609cc802400b88e64b740109448800b0dac4a1400388e602c2000ce6f0002000c07a8e77053a39ec14c8e75053e3a2414d8e730182009c735848b1b3e001473f800b0dea14c475d400b800603d473b80051cfe000414d8e731c9a3a62002c001053a39ec14c8e75053e3a2414d8e731c5a41fa000c003201e000405f848f1d0a12cc0028e7f0006031c24580fb0a4e3a32002c003091a3882000c0051ce6000400180c91cf239bc1978e5a800b001473881d3001a1bd48aa821d1cf2000400180d90916367c03181491cde1f941d2800a801b0014738848b1b3e00fc00180d900f239bc7cc931e800b000c063848b1b3e019c737931f001a1bd40eb8e7d000a1d348c691450f42003c04180851cea596c740400f8916367c00180271cd639bc98f81d71cfa03640319177272a03347428f171cfe10c491380fe800b000c0138e6b0916367c737931f001a1bd40eb8e7d00be00143d780f51cee000406c821f043a17c40a4814d021a3a1c73f8269067e4e7c74440058916367c0eb8e7d0006031c062806703a2001401b80ff078a39fa006c0010916367c0138e6b1cf239bc1d2800301b2018c0338d6322aa002c3f28149036647d47368e7502e60a140c786cc8017020c0068e751baa0872000c0030c1a000c06c848b1b3e018c0138e6b1cf606e40009177231a1c643f286f50196003c73e800b1ce60c84413844d017602fc2f88075002203fc9c68e7f0a16487a005c00b004e39ac73d81b90916367c031800301b200043f286f5001e39f405b8039007e39c40ee80030192031c062848b1b3e019c11985f1006e56ac1e28e811cfe208c74340b7804e39ac73d81b90916367c031800301b200043f286f51cde044498f40019cf6009c7358003018e019c0418085001a39d474080011ce2077c47c8e7d001e1bd48aa80bb1c1a39ca007c0030916367c0eb8e2080030b0424581ef049a000c0058e6f263e03dc2458d9f010639d40078001058203648398e87087601e437a87971fce1992005ce7b000602dc73980b901c239f471080851d02000c0408e6d0016000418f80271cd6032c24584b31c3603ec08886f50e2a4e34285929f1cfe145474285b5070504462458d9f000603647cc807881c3000c30680b9010639d40018e210006036407086fb0eb6073416240e18916075c6cf40b9804e39ac0dc800301b2122c6cf80630fca1bd405f80b903ae39f205fce21000502e60138e6b0372122c6cf800301b2031c06280671ac639e41958335017239c401f8f990f0502e60ee8e5e816f0c7c0138e6b1cf606e400180d90196122c6cf8e6f263e03d473b80b7017e39f494f8e7f08620444000800d24ae02e205fc04103ae)) (q (ReplayFast.packedGroup 6 0x45446447dd9db605a43db87bd230e207c95b8364819b20b429b853b0fae0dd41b880cd13fa281c4fd89f90d5e166436d87dd23561a649b18a028fbb22041bc888a819b0dc429d8375105a14dc3eb80cd1446298c35785990db60de43ee88c90d3221e23eecd750d324d8c52f40cd8b4a1f745388a25022a03346ba47dd916e1f7451748b79166529c41448b3a2523b6a440d12d10f34d8c199482d8a6e14ec3eb837506e20db44168a35147e529c4fb482d8a6e21e4416945918fa302408f86af0b321b6c1768169234e0de48c448798a6e2d345a48b3109aa1abc2cc86db02d202441bc87b721de461c2ab836710bf18cc0b248518b024d1a416c5370a76325c6428829182a3b6c35785990db605a43db83791b4d20ae45991a69053593c090811f1701209e948809890470dec92a481b8b3a1abc30282c8902731cc1ed8c6690233bfcae08f48901f4a0c8748172901718e465c47d786ea18143eb480987be02ea400c63918611e9e16c91e28c0b139436586c90b3a599c71387a70ac212ac30247ff86f63bd23fac3d727091fce87f8eff0ec61f9639187e302c210ec2d647dd88324ff23edc37b25e51816943860525a91f5e1b687b58b3a1abc16447b3a36209323d7d2db051d1eb69c085608f570f5c05d47a9a4be0c223d3c4e51c4e4a0ca1947a5a06214ac94392e68f3f13942ce887d0d5e1c4c943943f0a691e766268a732bfa2e6233fc6850cfe1a2c9a245a18b424c823c8c1730acd1e06a0c8d428eff34cc31c8d368efb03dc908477b87aa475a3b4c42f10a11d6e22992a08eab03749d8475386de53aa3a7c4911055193e018864e8e970dbc9d7467b89ea53e2326c64d1e190a1633d82848e7f12347c6472d8af23e52394c56b2ce11c761a8962e83c7078c91f471b8076587a38cc6b31e751c562ba93868e2715b495a429b83320a6a0bbc18902ed1c3635796528e1701fc74b447b81da11ea382c3732b251bee0ef95c28deb15dc4c446f185fa5662374c69b29391b7e35386148c9f0074a59464da7725532325c9b904a1184e07489868c23016c888444d81ba393a21ec2b925610a16340868905090e6e099812d1b61088e9d385a882cb088c5d5843d173a05945aa839b17161a6c83e881f0fc6585c8dd439b84462eac21e8b9d119e23441cd85810b521f8440c86bf0d3218421cdc43d173a1abc0b28b5504462eac9b186db174e0de434c86bf103e20843f1878b0b5a33d41cd422396ca10f45ce816516aa088c5b995890fce1e2c1cc8b4106f6184a152c37b0c19088e1528ba304461a3c320909115350a96111843d173a05945aa88cf11a20a8c6e7844d0d52445446888cf05462dfc2be96392c1612745ca858f07ae15f415280a112791276354859d1c4e4b444eb9030889b10f42a042a387e257642f486870ba2589495d942c8447088c5d1816516aa10f45ce8dcf0d4a44541518b8b1bfa576ca608b2d029a2d945c5843d02ca072c46788d10a8215e41f895d920f214248168423218e2e9c2048f40854710f40b281cb140a14e45b28b7f027a048477f84fb08720f5c6db82450bdd088e0b28b55087a2e74502822316ca373c29c8b7f07be3d1a111c16516aa10f45ce8b8b04461604968837907321e243f185ad096619a432082d91535088e46788d12c162e9c352843d173a16a43f087c50fda2d942e2869f119e2344204861f2236147c2fe84d7029a191c3208b95165a4e6c36b8a9b0b3e0e3c111421986f23a520edc3510899059696988d1119e24f40b28ba305ce19a426580ed267e517a0b2d1311756076c9b18ba7269e205c2e29035165a05945c5869b29320a8c2258b4083b7160421e8b9d22622eac0b2889717150596a4c826f279244c45d5864b165a1a74357843d173a076c50288cd119e23443238651127a2e9c06c85c50c3a4d3c40b881d103e1dc43f587e30bfe17f42d4821b043212642c086db16820de492a82f302ca12741b1464b887a2e748988bab206a399c2c086510b522e9c3f08819269d12b69e484ad2c190a8e26982a283b710f45ce836f0c9e16043258b8b0b062e549b190350ae22e9c59691b317461714350951f29be2eac5bf8b4109a60bcc0ed464b86de233c468864b0c99193e327836f0c9919ae3288e668c9f2344467864f1716192e1b786af2ca619ac36f891f071a192caf946df8d5e594c1b783a52a8a398a335c2dd06de0ebc97781bf2be5193e21e8b9d2262225c5d5464d9536517c320857d23662e8a325d3af22a255b2151cb7f09ae0a8c5ca464983be587231ac59f24b518a6353940f046e4eb2308d60b174d183e1ba92e08c1b0bcc74a420b84161aea303c22f284d10f63039363174e183c5b98b650c222dfc29b853d17162eac21e83d707ba2e8c2f4869b0b861a04a8a949c887b18445bf853d175614dc5c5860d16aa41f440e87a30c0e4d8c5d38b650c421a6c21e84b3297a19a2308c60726c62e9c3078b7316ca18445d5853b1716134ca8c869f08121edc3e0851d029a184e6fe8b2c8c23183c5b98b6507b613c43039363174e233c46886b90d32151435786bf102e1ee427d81212aa62812307c60726c6183c5d5860d0c0e2e9c5b28b55225a20843c5862107320de436d86b1165a08a45a0460f8c0e233c46892d12c26183c6fe83908c1b181c46788d10c2218341b78edf0d9a) (q (ReplayFast.packedGroup 6 0x207c39a8723089b1f8c01fc16102ba06040c385ad01c600fc9cb846f104d088e1b68009180a088c0088c0e8447188c9b18581044500261ba837d021a00244408379089a3ac418386970c621d8a226c66f05d61afc504881f0d6e18c2004c7d706fa043400481cd873a46ec3c2866f11bd002616081cd00120c2c3b187e323ca16b2004c881053a177c24386bf0cde0c1c3b187390fc606040c389d90b5216b40da848f08de113400489c6890f205c40f87350ebe1f8c0c38e510b5a11bc4e341cd91020a74160826f0d82449440b881f03de1cd43f18181030e16a42d681b5011e011406e84b3091e11bc8668909039a199a232cedb21e2442a1bec37106da03341be8b3b166211943c387e1073216a41bc885088cb0dc41be836d1662206483d854c86fb0df406687d706e20db40868465169e2e3c243816922562c9c39987390d6e43bc8c3878907320de436d85810aa6155433a885f06d111961be810d00ca1f5c1b888bf08ca16b43f088190c9a1afc34c8b9288cb0dc43eb88bf117612cc38688c880cb05a489587370e661cec40c872121de461c3f386bf0d8201940b085a90b5a19b4337843b01c6161c2c2855706ca0da40428465120d0df61ba837113ea0db44fb837d264a27ca1bec37506e203344ff836d13ee1adc4fc885906ea0dc4311862114020044501416d9b9e3b6a086c16d0d6e03341b8837d06da043401188c110b2229a086c62f06ea0dc4426898706e20dd4066837d0c5e04340b686b706da2d2442c85150c9a2df228ac37106da2d2434c861d237614545bd498786fa0dc41ba80cd0c5e04340b686b706da04844fb88590c9a280c34c861d2376280428ac2c10a2a19a2086c10d16f105b61be816d06e20dd44f9862f02422c82317c0cd0fae0dc41ba837d0c5e05b408c86b906da1b2c3168987164e2c745948b1b0c461abc42c49878d960db41b883750fae033435c811902da18bc1be862d130e05d49e884dd043a1b2c28483eb0d6e22a436481650c722d444628b992b1a21648348621119e37024c3c36d06e218bc1be80cd0d721f5c1ba86cb023205b4316943a8c8b18ec5b7462d839622a426e85092b6a4fc41fb862d0c8a2622316c1cb164a0d7c4f9841b82d218b21bec16d02321f5c1ba836d0d960df44c3841b09ba1424ada83f7135e24bc4c4811f141526be08f88449313563483492b902ea233a20dc36d06ea0df420d498786fa0dd41b68987023e28ea4c3c36d06ea0df431c811f147925363ef878511431e741cc48598d82207c3f1938b0f3b02f42d446318fc60f02286c6230c4229cc0088a7486ff14341cc437d8c5e0dd41378631023e1e741be839920ee4e2c3c387890bbe20643f18a470b5244b42c0936314f50df61bc837d0d821afc34c837f0c463c34524437f9e1a29ea1bec37f06fa205c40f88210ee21c8c3f1878b1e7e01942d685a910b20e723cec1270c62047c317826f0f3a1a6435f91bb102e20843b8878b1e7e0e641be837f0d321afc40f872300ca1f8c2d685a910b30394949479d86ea04643ce93f10022294c31d8a808f3b0dd40088a5e8c630dc41ba87d7019a046408f816d1426049c52d8a450d6e21644ac863106f21b6c9cd852b02ea194453a8699114225343ce48a18d96137428486c907ee56d4ac69433022e4ae2318d077271607bc31186211b8d18be0b680cd06ea0dc41b6844b0a9a18bc08f8a268c5f0dd41b68371089605b42a6862f023e282435b86310b5258043f38a2b0f160e641bc8651273518c62c086db26c60de45158621271518be08f8a1e8a9b0dc40668b3b16321adc1b888a10a9a193459f454d86e22ccc4c39601017a4e2a0b6c36d06ea05b4066831f0c5e1534513462f86da0dc40b6831f019a047c59d854da0f6207c3f186af0b521604164444b943a047c598416d8fae0db41ba93250d3a0dc40b6844b146e27dc26a91a529561afc0f785db0b86205c51d87b925c617b2225c129169a05a426a82f30d3a1afc40b877108960da4318816482db03343eb836d06ea4c9434e83710d7e205c3e5854d089605b463e8a3502d2155c3178c8282db1b2c1b683710d3a0dd406693250fae0bcc26e816d02ca57ec51e454d8d3a1afc40f87e305e60c7c35c81cb06be1534316c1751f0115363168a39146e15342d4462d82d257ec5a6416d8d72046434e86bf103e1f8c40b87710c7218ec4c4816d02d231f463893f1192105b618f82f324aa0da41bc862d0c6605b463f89a990a216a20b6c50903960d7c7ed8fd7095605b24c4ca3514764b5c519498786ea0dc430e862116c2250e10482d90bde198c25ed5cb0cd211ec25e4931810e0a3a475c04d051d236e5cb912b140d234662b863918b9233e3448687119b054408b48c9939219a2463c63902c922de0b49529234d222e09488b2905b2d3487b8b488fbb047c0908b34872b1ee476d40cd905a14dc29d87d706e203343ee888b0d5e166436d837902524ff43eb88b7199a312c05d91a707be1d743b1875f1a7a461c39c8785246a061c1ca8255011e0b0446d48b78252464476d488b91160de4928488b823e220461d93231a1522061cc87850f0e1d7c40c92be8fbb1f745ad8b810d5e166436d8379271618849b18b7c8fbb04843ee8b390d5e166436d809106f246423eec5a50d5e166436d83790fba43dc5cb47dd8fba) (ReplayFast.packedGroup 6 0xfc0e6836d04de072c09e841905d64ddc52f8a230d420dec4a6839925e61d843b887870f12048c83a876b0fc60c8c2d4821b04be568220cc4191bfa283a20cd37705da282420c8442872b00fc3eb80cd06ea0dc429c81cd06da0e5451282ed14b2072c09e812725e63bcc1bd835514210e561b883750a7200fc0e680cd0fae0db41ca8c35039604f4070851508870d54779439586e20dd429c813d039a04a4047803f06da03340e587d71de60d54318938507ae373caff408f8fae03341ba83710a7207341b6808f14d634146228cc710120e54699408f8a72023c5138c370252072c09e8ef306aa55d42328306811f1434221403f839a002406687d706ea0db4365803f181a323c51c8c9902d214e463f9609025213543ae876321de1ce43de92ab105e13e4220808f07ae1214409403f8fae0db41ba81cd001200fc64b8a37181614e463e844b19222024632444b807e1f5c1b683750012325c29c8c7d181628dc0e683958f564e1201fc03f021b0b641ca8662807f002401f836d193e18e4652403f807e0db41ba85391812002408681cd05b219a4259811f234e3ff42d6410d821a28fa01fc26f06da0dc41ba81cd06fa142c2258edb0f7e1ee439287df2a62544c3df873b0eca049c8d3830b007e2872232d25f1db507361b88375019a15444ff81cd13f214e44fd87d713fa13541b68465097a373ca5684f30fea28022a8c37106ea073429c836d0fae119425e80cd0aa22cec59c8b351b9e02422a8c371039a14e43eb846502d22ddc3eb8371039a11940b48b5d019a2e3c1b68375039612f435484f1024204f46fe888d164a154436a87fe8aa3048436d83790cdd12f65a689f702d22cc2232c1cd019a1f5c1ba837106da14e423289f7105a2cc2232c1750a7211944fa87431bfa27ca232c1cb027a3b8407087dd1bfa1dba0e6c0cd0fae0dc41ba800906da1b2c5038b57172e2d0c0b481cd02ca119439a87710f96236c411910b02322e04316941c88cb00241b880cd039a4d0c5cf418f8d96063a0e6c37106da160400487d7172e1abc36d837916ae07346f1439586ea08241b2c4bd270907361b88b4306ea281c0b487710f960d941b3867510be155a0b6d50d06e200240b68395168607343eb8b9702d20db45ab8f2f0de50e5600483750fae05b40e686b306e20db41ca8c15192e0bb40b48551135a32143ce836506f2543c232479d8ee61eec76d455186da00240b68395194a18e431d8c9f0c0631ea1cac00902da15443ed839517821e7487f439582da00243ed839509ba15443ce830705d24c2446847db8aa21f6a2a6d3231a710e562a880090fae05b43ed8c4b18760e542a647dba34e1e763af854d8f0a15322a8c11f0399143608f932282db14340e6816d0aa24c8c0e6811f0aa105b62a881cd0a1a03341ba837106da1e7408f816d12b22464b05416d8a7204f40e58eff004605b4486960a8f3b23f4480960a8aa3073428680cd06e21e7459d85510fbe1ee4048853916691e760e687d706e20db43ce853910591e761b881cd0a1a37f429c876f82d21d0c87b8b208e870dec3b788228a1b073406687d706ea0dc41b68dfd0022072c29c813d01c214343188b39171e2d74592837b0cdf3bfc1cc87e50f1118c63188c45183a1fcc5db463185da469c3af87850a2a18c440487db179518c65f6862f86f60e6228ac2ed0fb62f72286c37106da302c5a68c650a2a202463e41cd80121f5c1ba837106da07345128a71146e27f41768dfd142214e41bd80e125e5073600480cd06ea14340e68dfd14f1168653f8639150907361b6837106ea00240e685a10a9b3cbc1cc450d86e20dd4286883b106e582a286c36d06e20dd406680090a1a07342a68a2f14360dec1cc85a18f121f8c2a8d50d0b5115361b6837106ea00240e680110a721534504953114451536176937714ba283c1bd92f30c7246ba286ca2713fe29e429c844394b60df609388b2839b28744fb8a3f05da27dc9bb810d8a7228d2004c443039a0df4004810d1306188431181e50a1914560088c908a1b0dd41b689431935121e35783c50b421082221c7d7021a0df40048443090e469c3ae918721de0bb46ba866d0d2e04540b48365017a154a243d1a70ec61f8cb0b88ec88870df40868009234e1d9441081cd019a0dd4221850d0d81110e1be810d0012469c3af8d750d2e25320f2c0230c9907361be8009021a1f5c1ba81cd03ca43ac22191a70ebe1e1450683990d6e469c3b187e30f39110e8d3875f0f0a1d8c3f18739073244ac1bc8bcb0d6e0f02111d2f7190107963eb836d06ea0734004810d1462019463241cd86fa0024176810d0fae0734111816903c9088e0668375148907360e6837d021a002417687d703cb045475841cd86fa043400491a70eba461c176836506f24acc87780cd0d5e1b6c2c085550c663342004c009019a307c0e686210c46313c0088c4c839b0df41b680cd001230341ba8a27021a0794626863f0d82449440b938b0e6a07340c3829d12fe458c3a141e586fa0db40668009181a1f5c6228375021a176448b8a270a161b0489288172716079439a875f0f9607340c08187053a06cc87f83071ca2047406e86750b1645744e384430aa100261be810d06da00241118f231759088e1ba810d06fa0db40048a1d0a1609bc18f822318221a64a1786bf102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6a3bec0190ef90a8e00c82a2895b00642564967803247e2063c019018d0cfe00c833e92bf00649bc472180321c824adc01922bd256600c8e5e91f3006447c40c38032030a4aac01923a9254600c8dae9293006495c493d80325942497c0191f05249e00c962a922f0064b1c42cd80320b32486c0192be5242600c89b0920f0064a5a4903803224f247ec0192be923be00c934c8e0b006438248ed803256aa46fc0192aa50be600c82f88993006426448dd8032563246dc0192465234600c951083fb00640fe48c980324b0a45fc01923dd22ee00c93129153006483148918032272243ac0192549070600c81c08deb006437a485180324ab23fac01923f90b4e00c82d28fcb006485740d78032035a01bc019006d1dee00c90788b27466c9d5452d8b261a9436287f50fca164c35286350d1e21442b7889109ca1674b3392d126c621d42b4877b287e1164296853500660ce40a948518fea1f9442888918fca164c2a085971bfa206243ac17309da203a405c59715c255ac2b247f58b261f942b887f50ae2183c23947f58c1e1dba2c9c80b0fca164c2b7885f0fea21462ce93630f491fd63f2859310be214423980b90fe921463f2859310be214405c876e90bf164c40987fe90770dbc2b8883b0d991e1e31f878690a333546608ddf220d1e9635787a4909b47a41a0484780321ac4aa9483b8032220c2cb86792aa51b8e08f86e2906f0cc40ac482d872e0954160902a83b71ac40ed482783de4e622c8c01910d2131c4e486670b2224f240cc6a505911ea626a81270f5252ba406c63d19b51f963ff880b0b26204c3f28819101a332240cc81921ee595a40cd0f7148d202e4058cb49027424433c82d9080240ac0ef82b784da587415b86d888830dd405492f1035e1104a70480d8c72332a3ffc76f08e7190423947f58c720594525945919b51fce6ef93fc8fcb308431c8c2283b700641c581da8fbb016473047db81520a4a3e3c5270c2d1e7600c925d255a504a2c9c593195a1e1e31c8cae8ea3454414847098c72336a2c9c63f0c76334a27cc0190d624e6c3a886d6869b0064358834c89df00c427744519976555466a43418b2e1b5a132c5450d5e4b9c9459030842344342d641f380320992092c51309f1034e00c80a908020b3c16f857d035e18c42618ec308a2400c018913680e303e48f3406b9e0a055200cc01900d60d74038406f84225652035c01905c60494a11806f00d6093400c80d306a223741ab878711510496037806b04a103961b7917a80cf04d4033868b2c4901c6ab4801880db053417594d8805315b496c40258732123c072829d037a4594321870880330d04069892f00320d3c1ad88dd0f3a259a00cd3b90682034c4af88a9004a0d7c09285930232047c42386b10d26034c4b386990d7e205440b875f00da240c8d082ed03de006430d8949137a1f1a00cc57b0d261a6406980290032256c2e281f30dd621d488b837521060ff2036c0d312ce1a6435f881f0fc601c403689590a8e137405a85348b27034c9dc895f004a259c34c86bf102e1d7c45491a7120504969dc80d312be00944b388a9294e4c52030c593206100961a088a901a601c4036802500321b0c6fe806111ba4c5409f82eb2a82049c3ae87630ece1ef476d89550fb605344a8853b09ca04923edc6a100e201b476e83268faf0baca4247c78c86558a3d5c37b2b6e41d20d5c1ab2052069a3c3c1ef234910061ba8400868326fca11892f01a61eac037806d068255e41bc80d300e201bc1cc87871032573435f869912bd1eae46e80d30f3b4c9448140618a7a14e40304125aa4204923ccc5c52a2d1d1e3a38e650f3241b23b7ccd30c7a2b5a3b4c2b70cfd1d1e6f287691cb91cfe615864315651c961f885790e8d1c8649e95f31cc51c5e176875f2342522440646f388ce1ff2337d1b1051918c604480d68c5b00fc14a45a180fe021474d458b888a22422a8d0790a11126624c8f6f092a3dca24cc49909263dda2a6c4ed09d600da23ec47d2539089e113824880f3141c09e403d80f21c6c01e80008a2b12ac22c44f98e7e4a6493e44f381163cf225ed37f0d7511363499248889706ec7a4444795a22a7c545829713c910664778000879b1b64afa86da869b40d41c5834d07990f062ba84c70cd2120c0758395890625b423f4323864633dc3218b10864719044d14269aa92553a066c3750199073635885970db5059e0b1837e8247135c2c187c6811f590c52b403f811e0dd4004803f019b04342d0403f819a00243eb808f039a00fc629811f0a9901166a1863b19d900fe01f80090fae023c0e680450246059a0b6c63f19d9059e176811f0a1a4bcc1bd8bf28247011401f81cd0d6e047c06ec21b234d01163eb808f0012312c01f81cd0a1609bc091867505d60bbc1788bc10d6e047c10d830b008a05b43c44045823e086c185892712560e641ce8379053a0f043ef87e10e6a1c840c0818702ba059c06e8045272e45742c5871704d2111c372416d8e461ce42264123823e249c18392f30ec61d7c39187390fc61e140c08187073a059c06e829d184a56242d481610b0a01d4866408f807e0734066837506e20db429c808f072a048c35481cb027a047c779835502da14345d9825fa1fe086e3af894c82db544c3dc894c82470e5404780cd06ea0dc40b685390d52) (ReplayFast.packedGroup 6 0x82419d926d05b20d92004c0090d7219b42a34ad78d22179c59047ad8d0e165c3d6834094730dd48d949598d361a645c447f58fea0ed23efd44d04991c6608694388cdb1ac401185a79692497427ccad701ad139e2cd80d6871317349d683c529c50cee011866109f2198a0ffcb190cd1045e129832f049900260ff84dd07122de41fb802307de2374834894902a21c64283811702c6140c358833b07e214dc38691b3090e259c0048669147212cc2c094c90b4e43543ef866d0d321f2c2a98d3f0c7a2c0219dc59d0ada40c20ffc3890e321ac4348802316f21c1c9288599090e4f2c19d81ff16822564273833925a90cee9e58b1b06764b3c96a433b86620cec42d4b7987121c6435880230e1a17bc2f4950512ce1a242e789490cc6567c0a893cb0daa57825a4c38f0cb24e6a38cc3890d221734ac2822f0e322d225b9c5990b812dc62ce928896cb4f8c2f74b578aee436a5aac54d0ac12d26011940f1683530410780369673173c2e88822873f0e7c3664b3593ae17021d5c3ab0b812c7600e83f713f62c72598c3771ad9146e28d8b2d99f2190c5894ad999ae18f456c49fbabb21a4401185e90d0e1a044fd432d865a498a28dc63b0c7a146a593d1230f7213eca304a49949232dca2c8b62964313f43464b1d804617bc2f583f712910fb61f685e89637008c464c5ef07da23223bed3c92c1a1df47154b198996130c06b4afda1c655fa1c4c3890d6249740f2802300ca188c3108d4f12ce2bc68f18a5295af259c5014a9b95e2190c66f4a7989a6556a53ac63d1619294e31d8cf28713294c0f2838914ea3512531c64727350e26529838900ca1ac40f2862114c6349c83e881f10421f8c3c588a094c7298c679863b1a9d0e261c48a5303ca326c53ac62100c929ae586863d1a9d298e112802314bf1c3452dc96701ae132c3344a538c460192525c63f16e1291e8719584948b190431c8b129487128c33040258d7e20843c5881f0fc616a42d68025237512b64488668871312b4521838905c6008c33492d312db12944b640af803a02ba521c02306a20b8c3318669076a129407b80d7057a5572256c02325a6290c17184ad1fe61df433444ad8d7207949698a430a8e008c1a884ad05c60e242a4866909ba1a4c35b8023094a035c0798dad04a2487419d80210daa35e2521c35105c646741da866906de470a51cc4dd0a6912a620584a9146128d66948af7187e58ec5c342b5856a02bc9e14a3380524bec2054a3189be15b42b3c791020e159a515d591250e59e250fc69309be1a3250ec38f01ad284e01f8292904704dc4114a0f81ae58a44ba431188fe0c442414a05a3c603ac2274a03899a19a24fdc6110a1127de02f94e693eb1ae42a249b1898a19824b6c4cd01ad217e32893630f0f185430b85d3246d14ce2998786905740d42588e66904704bc01b481b838a0d4417083b48fa716542b087291dbe1154a244787aaa22b1a302c6f12b4914b66888ba128b229ea239c36d089911060e1800e883715f4220406580ca1a94362841b0a5a01946fe853908e626c220dc0651bfa14b4032841b1db21a9431a88910c0a1dbe35282250ede19a2302c52d00ca106c29e856d016e137c237926d0d4a1a4c16c82250cd2563c9a280ed0592203c14789f51dae52ec9f9441b9bfa106a237d3630fa6193220dd5330a7a49b429c841b05b219a4259846f0c0a206c1bd87870422331a40dcc63052e2d123c3c16910460dec1084605963a14345e5446f946227dc506441b943e2ccc5d7829718350d362d182c880cb1c24032847308360194296836d089a1e1a032c52d08360c0c5238c21069a2d84176881b199e047cafd8a1300ca1a746648bcf0c0a537a1a6c81b199e106c296836b069a537c226896d199232b483d8a4702d2205c40f87350fc616b423781829037106c29686930ae614dc36692cd06de28123b7c4cb12a116462cd85908e131c2466a441b90be1dbc296841b103611cc2a3803f089a537c31f8b59182e1434655481b8ede217c0bd8c69199e30845b08a13023e1abc06e441b883611cc29680b70af21e1c20dc85f02f61dbc0e5852d141e2f3c1a7854708361e7c40d844c883730840bd841b19911dbe50e885f0a5a1dbc5b38c25023e27ec415476f943a1dbc42f852d0a6e18e461181651406331250ec52d0ae602dc50e4a23a1ea155a50ec4730edf14b429b885f02f61dbc509ca0518411dbe2968573016e1dba505c2a520ea2b4412b8cc490bf217c5054a0f98d233549928c209417595c523495d82d2535a1a6c36b12ba0d345e749fb82c605a44fd8ccc941321d41474a0599aa291c6608b6114071a6cafe49fb89be2b824fbc9af148527d626f859f0a1248947b1879093e753bc1c847a58b3a1e924f2c0c9057a50c2092d0531d9a416c82c8f65024a41324ebc0cb038d0cde19b824893930e9c1e649c18716267c48649b9a26e4f0a4d9c38d11b501b6351806c9047307c5e68cbf06f6208c9a8860c936330846348bcf198226be1bd91030c1926b6a5b84008fb70dd43ed49a3849e2624125485b849e216c125498981e201ea4c3d6750705257e4af81c101ae03b4946496d8af61a4c88e47218e1a1c823f9c7f316c115460f782d90801006600c855089e700642794631803218c22a6c0190a99184600c8610879b00641e6439b8032)) (q (ReplayFast.packedGroup 6 0x1fac53385c90bfe085c124807324ca4e2c190815e8bff18042ff84090c8e468c5b44a6796a608a459f4a298c72299c51d82a5145113660f286bb102a1d9c0b284d91e452c86263947696371ae4524c54706e235b22c8cb8114a913d61518a4881a70dd406944878b2e16421eac4872abd0cfe016833e85971a1c1ea4067859613d4033493d898e427a418c8310c991cb6065893c8c9f00cc32743ed8b9e0fb22d0c0810b411386270872c95b30bd46d440ff886203fa19fc01f067d001e0db800687ab0f5481d42a38b620a8a49ec0cf1279172e0f286c1102a1d9c3208ad915950a9e2e586930d72151c4de82a695cf51a48d2411b80921d9c1758ae702352b665558af9054a2ae24c6c63d1319172e4fa86b90a8e0c942e5857315b22c061bb91b295e318ec5a34ad98b962b64574c2f71e46047c4f64ad9864a172ca3e83250b961ae41af81e502ca1b0451888170c06503caea875f03de02cc372946d1d9a28640498bda94630794a4586c08dcb53344f745cb8d72151c19286b906be079416c86690b7e3f6226cc11f14d228f41528a2c85f34134829842920b10b2e27a82f8845b08b416582488953028c94a4143946211640a184a888371a2c9418ae0864b0c941b88b00864b0a9c17a834f0d6a08bc32893630c2e37643c3424bab62092a153cf0d133e1932109c14d0649080e0e185772b9e041c9e1413587ae106a08dc11b0ece053474a832703a60a9c10f87450dca172c26c86ea80cf04d403396250426080a144c28925e90da61798368959f583c1d94ac98946129436b4abd95321d9441086bf154f1a7434c8bf895334684a368bba9523311c2c18c3e94f758b4839828c814b0dd405282308fbf0b641b889e920e608143ef466f8cde0932037c37100dd29ae01188911206198a529c16516962cdc548904f164523461b7870d0e4206fc4684a0d8bd21a1c29a49f79206398a4b2cd1328b229f228dc6990a35258e171825304a2266443bc2bd0cc521ce11d866488f713945f894ce807300e462642f785ee2a9c31c8aaa85ef18f43208bfa83cb079423d89f705ee208c506847b14a60bdc0f289f715b21a6410685eb0d1243244b1863d10ee21cc56a80251579258e4b2896319a200946364a5380ca0bde0f2847b13ee0bda50bc20d13f71c142f58689026127de00487fb86e227a410282d920e61fce5ce82948a371a6c34e8be685ef079431080090ff6146c23d87f305ee2b3a3fdc51b08f61fcc2bc83f10e4a17bc09789fa8c3b33e453d8bd88a37079430e86210a351876506870688f71fec23d81e513ee2d8c30e8b61142e04346b68ac91285285e3fd952b13ef1fec23d8a530af627dc1ba8a1694a727dc4a187fb00c927de3fd882314d6294c34c89f694d71fec3ff4a538ff6079456c47fb88f6079400486230c421fec0b28b2b1742294c2bd91b32ce604345a98a9916422cfa529c6230c422e844a1862117451fee310862308f60794535857b0ff60dd48d98d4f0c42188c004857b06ea46cc5fc869d0d7e205c3af8a530c42188c0048bf905b2513c2004acf97562cb431d8a7b95d231dc5908c2e94d71fec0f289430c42188c0048bf9170229ea524c4c707e2478c8bf909e8ff71fcc0f286210ff61a7428d89f788f60fc4392811916c91fee31089f68fe7188431181e514d514b61ba8b1a88f714b43fd847b14921fca564c37516c618745678b6094930dd42bb8a17a36601923f9c375159e019223dc7fb0a5a079423d8cb70c3a250c65a47ad8ad61eb223dc7fb0a5a0794524861d05b21fcc086847a8a5b1fec0f28a170a5a0dd42bb91b30c42188c0f28d4f05b22bc250bc7fb0c42188c0f28a1706ea2eb45648ba717412eb61ba86210c4634445d3c2d904122c6e2008295014a575a564c37515922b3e348909105b20824b1a958e95930dd4310862303ca00245fc8d4f0d3a1afc40b875f27fa51b431d811903de034c6794a178ff60794296c9430a5911ee9c28209052a11ec33447ad8d021eb2506c02313a6478c32b896693ef00245d547fb942e54ac50b8a0d159246940f7800900ca07942f785eb298208941eb85c3046652ac4fb87fb159e306465c8b2118c11fee34e86bf102e1ee48d281ef00ca163c269882316361fec5698ad116f316745f847fb8c7a09dc61187fb18d92b260048bd30c7a2a7a506ca17141a3c8ca49812916f128360048bc928b2283250bc62103ca285c5d38ba3298200240f28225046618845d591a503de27dc34e86bf10421e2c40b877115922eb49928ab6975b18f43d58c589593328431e8ac893ef17ac2f782e3211627dcaeb4bab97fe2aa631e8aa8974f18843118a6a942f18840f28a171747059431e8a98942f07943108009142e0ccc7914acd844a08ca50bcbe128b2285a296c6210c4614b23bdcba32b1d080e101877a9047208c566863b15b5208e31e8643195d0bde011909d1ee243241f782f7104512d62d684b9096a45925d1c0ed05212e76853824c972b15e4a8148419082355c72584351cb12e4e1af90a704a52e2e076945c89f3008c27c4b898d5a194478693632ab20b1c3c34b818d3a58525bfc13d00012df631e816496f332e431e8ace8f2315ac3c84b2184ae1fea2c5c1270b152c0610282d913d20a543d9d0a70f6519b62009440883b0324116955c86cb194c20e86168677) (q (ReplayFast.packedGroup 6 0x17bc1eb83250ff61a742c881e50d76205c31e87b915823d1c4f14591864a1fec1068a670c7a56e2098c1e500ce04c408686b906be164409e898d1e29164629b822d83963f62098c0b9021a1ae410480110459019e05c8591041a019c2f586890261164635c810d01720c84a60826b03ca0d7c81b870d0c66415c046944b280e576c22f8b79006d0dce3199056864308240088373045b00fc28e40b98bfe13d431c80b920f6205c3af822d09e207942c8937321fe0c822c8c22d03ca1ae41af84f11b2a26f42a440b9845a079434e86390d76205c3dc85910b8e28ec09084fb0122324463483db017231d22e3c20505b219b22c8c1e50d3a1aec40b875f2a822d4228ec2d914f508b6116851d09ea171a28ec53309eb0c943fd441d8c7630b2116c5ff03ca1a7435d88210f16205c3af822d277e18e45bd946d21fe07bc9b989ad28b508b608681e50d3a1aec410878b102e1d7c35c835f09ea107431c851d045a0c861148b3c845b1374349803f28da43fc0f781190952087403d839d06420b04359822d268a0a3228ec645170250f220ec4f5021a079428e8591021a1acc26e86930d720d7c16c902b083a4d122c8c639007e1ae41af869d0d76205c3b882d9064240ac0f78255230a41d459e451d83ca043431c803f0d3a1aec40f87e30d72146c0f7918516c22dbcac48537173113d60f2869d0d76205c3af84f5021a00fc35c851b85b22e4c14a44f583de18e454c8b5086430b64190410d821a27d2223d4a716510dce7b589fa82630dcc8d981310afa575a161c121024e27e2153c34510e905261578232823704c4382410d821a15ec0f286b902360a9c5e9806500ce0d7c51c8a9f044a53040a48bae854f0794153810d02361ae4223835f0586146c28e84f50b9610242c845cb954a0894a60814917691646aec842320a514762c882f68a371ae408d865d0a8d0b0e08d810d054e2ffc16184f515510526133814889eb15ec51c4447821a1ae40338a4905ed0b0e5fc863917fd046e086857b054e146c0f286bb102a1d9c35c86e50586111c1af811b168a31b46358bc305d646942e4832703de2c8c10b885a82371ae4153810d0dca0b0c223835f0af6146c0f286bb023613d42e480650a3a53041128b33234a08cc59181ef10b5147640a8767102e1dc450544f58a36079435d88170ebe2b6c0b28641234a43fc66981ef0232186c411411b8236335a223c0670ffd0b0e372810d054e146c0f286bb102a0b0c28e84f51462172c28e85c90a36527420481e50d76205432387c10ece053410984470a3d172e31e8ac289eb1aec40a87c10ece019c31c8c9b191205342e48409293a147c1098647088f16041bc86dc85871b94153851b03ca1aec40b87710d720b0c27a835f088e5754aec94c1044a108c1199053134610240f791a514a5111e35c84f506be172c16185c90dca04342bd82a70a36079435d88210f1620543b3881d0fd61e8c40b875f088e102430082170c721874a368b2303de0f5c21f8073296e092230ec2a51679111e31c844689eb13d408644478c7a2bda161c5cb0dca0434153851b03ca1aec40b875f0d7229d41af84472baa5304112826b046640dc4d1944f0585111e0f286bb102a111c31c855b0c3a2e8253ac0670c7229d22e5c6e5021a0a9c28d81e50d761ae427a835f02ca46942e581ef151217acaea85d1159b2b344d14a89902a1d9c69482a518a913d634986b906e613d2033c20d00cd046e2ad8b630236330a518c55b16a61874645451d8a36079435d88150f821d9cab28c8d0a3a3282372c10d0b230dd434986b909eb560c2a344478c72349a08dc8170ebe2054a36811b21fd0c86146829520e62b8a17cc3f10bdd043608682f90d720bdca8584f50a8d0be60868321054e146c0f286bb102e1d7c58d859105f22e0431e8a8885f31ae42a382a70a36079435d88170ebe0434190859105f218f422342f986420a9c28d81e50d761ae41af88210f160e747ec82c1068a275c2df864b084a484c17c459182ca1b9451891a51e4607bc08c861b0c86164258dc6b90a8e043458d94929647205c3af8815222e526a30ed1a502363c8a190c10d06420834533861d2a152c7e5e3863b17892afe31d950894532f6c3218aaa8c3b28a4190820d14ce0434153851b03ca1aec58f861d0c76317a30ec20d14ce0a9c0f285eb29820a1431d861d180e09ac55f8c6f04ae2c86204903e963f20843c5863b041a299c0f295d5016653041358229155e0e74160800c94531ae42a38321041a299c0868a291045299e96585b114cd2c6e0868321145213d4a394abd929217aa514c2a70a36079435d88150f821d9c5148abd191a559428e4abd83ca13d411495b31571299e59c861a945334b465082a518b11476204851f0a3a084c2c0867106f21ba432386dc8643043417b810d064217fea4385c78c72079411484d98c7a2ad2190c10d0a6607941148ab90c823152086c2a70d720b64190810d04120a543fd8b9286431ae42a38b1b05b20a9c28d8065064213642ff85c70c76146cafe95fb177a2ec45da8673098e51dc37445c796522cac59185c70c7e1ba45908b1e8bff18e450a44d982ca2864afe8bbe86431ae40328b1b06be0a9c28d81e50d7620543b384d914520c840f78639157a2cf45c382a516a10c865c086bb0c760b6440f8723103a) (ReplayFast.packedGroup 6 0x276192895d05ea28c45758a7506220274016802f0bae41a204ec5791e661adc17a869516921c345148a47089a4fb406b89671632120c95186ed013a0fac01b81fd044d0c464ae8a7515d628c453d940b10d215d426382f5026e1a54188849b0fca0d243ad85fe94f728c41b543118d6e0bd434a8a7b27260c4253dc6950632291c0fe4a7595d6586c4ae8a5390d21ac492e8a4992ce478a51dc2350cc528ce01783ff2bd11d6e3ad85d7233d0d0e358838f04560d0a0b8d35b02e11c9e393816e946304dc1a78024945315b43d24a1997fa315c4d78d2a942f336c6588445199923ae12388ea942b2244126409b878e056c04d4a0ba66258643304a05ab62198a4fdd32d0486280a24dc507093527e6a608acc93eb23b485449e798ae095c58849e3a9aa3ee451949299bf624a47e9435786ae2c524e9c6391aa926a631c8d42931b2a6c31f864115bd0a36b37828c92e725cc4c68d148293094c0a4824e907b3af441e498d87b60f7c67b497387ba0f7c671492d912a095c4964961804a09a24aec137004924a62168fd491a303c414a436b8a823b942a443578c7a35521a3caed0c7a33f218acb050c8234f209bc36b0d2a0c54ac18137062a0d5c79993d30a9104de18a8357026e0d1c9aa88d0868f0c541ab8137106a234218ac95d06ae04dc1b5896112520edc35b82f50a6e2b6418a803309d20d1c6dd822f2b3d24a64b0895d06ae04dc1b5869525d61adc17a892906d60c5411a834692c30b8c1b5895d06ae0edc0e289610e4204da4aec95d279e04da4b0c36b2cc525762a4895d0af24b324aec2e306ae0dac1db90bd22da19a222ed4f3006611724a7c5071fed25062e495a2923b4f847fc431d863a378247bcda311c610b475288f688c7118c4a78f1891ef3bdc2168ef891eb00cc1ff413786ae04da3ffc90d159d0c767bc84371ed904de18e836b0ffe04dc0778ff28efb1df4977435986b238623ffc7ff063a0dac6b648f1960a2ab455d8b0b15f625744f847ff8ffe151a42dc9610f06036c765480b901617dc2fc90549017405c2fa902086b3405c218901a85730ae4133431d86d6202c1ac8ff306ae460c18e484180ba0ffa405c36b06b20914b32914686b315141ac87ff9d8a4f4c4b147f3838a240a3bed3550ef91f96019802102751d1e42087468e0b08dca714137a65a01ec09b831c8dcb144c82a46b3a5fa4cc4a3d466d8ad6202a18bc639160d0c5618a831700b64282322d055204217e482f449b80ba126c019813a8c67259c334462f8ae246ca30ec94911ba41a22ffd26708be42cc4eb86088033006430d40ab898e121c2e040198b620fc42bc95b52856015c00c966b0156032c076845f21ad172e358856b0b2e0d0429884ab08b2202c2e3c03302e5164635883408a6710043ed82ad2689114e34c869b191505c65b88e2708a605c401b425984b23d2a28ec6b10db5146e16c822f0fe513ee15e86d8826b3b6c2c78119026913d60458087123a0a4225ac379268d111e6d288912c6a035a20dc27912e50f0605295d686e7516ca2c943c8643106c346427787e200a2114ca050fc904ce31c94be826308042f6411b826604b44a4410d8d061b6a033c891051900960f2806702362f1c36088210f16043435c802502622aac13b839d058208a4106832123c628a2190c1cb04fa3ed213bc02500ce046c47b8a170453019c08d80250d7204340988bbf298209ac55581e50d82205c3af835f02ca40dc13b91a0826300fc10480110ff61472012c06702362fec17b81e500ce046c5e386c110421e2c40f87e311e223d4086826f007e04c450c938b073a08a434a832517fe1a640128bf72106532a012c29d0b5200940de84b48453046c0f282d90d82207c39186b906be059408f912502c207bc039825282630b64033811b0262081420094ca8263019c08d8165294e49b45f1411b823608a4098822d00ce2afa116c4c710d20f048f189d3237a0b9425580d6826313d435c810d007e046c03381e50d82205c3af81310a3508a603386b9064208b455f8229041a299c2a4422984520c8627a822d8236079435c835f045904c60f782090c722854a6d8b288237019c098832106e608342f5868926be046a1b9c06705ee0c8627a81318262019c190863d1546529c543432183ca1ae41af810d06420a8caec822503da1c3422c8373206d0c86098822980ce0bda098c067021a1ae4190926d0c72111c5ef40ff877603fa033c10d00ce02e68b8925080cf043403380b903ca1a7435d88210f16207c3f1932507320de44d48c50817304c405c81e50d3a019c35d88170f722b2c1148a3d0a66320c09084fb07ae190484e8c9c8a6702e40338acb026214cc10685ef07e2409a114c13100ce02e44a08a170a6504c605c81e50d3a019c35d88210f16207c3f188170ee21d7c086816505d643fc1828119026208a42c887ab2a8230e22c8d54115e508a629b822928de1eac62a8c5118464fc4ac48c30845318bc55c413182ca43fc08c8acb2a8251bc6418c9d27e2409a05cc4f5021a00fc0f2869d00ce1aec40b875f0d720594a3681ef0a35019e34e8067026202e410685ef07ae0c943fd859103ca043411486b90c7a18ec2e3854910d2131c2ba91e324a21c344548b728b8f5184593812113cd08a61068a670c7a18ec1148aae8b23019c09880b9041a)))) (q (q (ReplayFast.packedGroup 6 0x2a662b985c093b73d542a249a58062007410a492d9e263c3c2148f10884f033c01784270046022c4ed89a512d22c84242c92d13bd0a2e365828b090904c62e8813094ab1adc52a4a8d880204b2544c68f212113a617e84e88b4f1ac42d34a87864a3f8a113c22716090e2635a902d045e0e223facb4905c60e2c81a87f50cd129f6263818e94f7439c0c34a75950a04a468c4a7395ea04a44f8452586ea547a20cc001083209ec784433d8a4a0cf2533c169172d295617e95e294a30444270482b9056168c81a4a478c8e17f2302c6870d161812519c3f90e8d19de269869f0ced07ae0f5828c9037399c1c5881b120528c6117948e919b1334050844e89d313a446643258d620c92256cb490e1a2c642564a19803628ca394c5752bce1ca406b4931811624c24f9c289004925768dc871a8fcb137c2cfc59f2bed0d0ea149136856b0ad403d40c7818e0d0a32dc59f0cb64d7215ac0f3225d02be15a80af226d0a262f183030e0e178c17186b90aee1104144926d12ba198a32ec6390cb90a261718441071a24444f982890fc927ce2bb895d22de15124f7c5d915d5178e2f1802492ef171437445e38bc6226e311867f8bb201922f1c09d0c7219fc44d84730d82205c44d81650cfe1d7c2f18977235a43fa2f1c7b90ebe4d541b6867f145a29848d081ef0bc612a4868872114d1226e0b2864113de2ae455582f3113525de1b69459089a2f8a3d9c639157119fe04e81e50cfd0dce02d9223027109e69148aa084bb0274096825d00ce2dbc13c8067025a09740048a51146230b213cc067025a09745288b6f17022f5a033c09d025a097431d8a1918aa019c00494471a5229f4176869b023e449a033c09d0f66009435b837309ba1a4c096827900ce2baa1b9c25d025a0dcca234321807e0dda12ec09d04ba291c349863f14321ecc096863915d625dc358832119ce1374033c03f0e1a019a190c9f320f90976523863f143218e40b28a5518621ac4190850d04b9291e04e863f148e231c31c945919c1291e31c8a549463047c4c143218d26137c3d6832094331ecc0124a0f941e2e6233fc6c1102e1d7c31f867e941f29cc3888bf48cff18e433f4a0985c655824fcc6410c7e2a324bac8bb1411257632b86d5133e270448489748f670b8c4ae8ae50f664e62055c575015507ce00f81f2859712ac16542138d46084a4f4c089141d279604e962c92cb0acc4f241f3805a07ca070c17b01c125760968aea919f519436b47e59222070c1b78edf099a1f923e9c44502c91e4648885770fa6035a1b9c37312c911ee26f879108f62572450ca970c862dba369c2bf076518ceb3a93908bdb022404685648b6f0dbc9d9447591da2d521e0c2d90cdd04b62db812d24da0f02096c5b708ea04b42f6883d023504b623a86330b6e17ac1fb86d30d721ffc0f2883d157a04b48e68547119e05440c6881088eb17bc45081e507ae11d436048a18da61ac431985b70d7218d4a2588d30a7d18ce2db86d3169215dc51c86b1107a497446f88510c651e760ad8f408b6f1b4c3ce81e50d8220843c5881f0fc61ac42db8943114256ea3cec79d0b6e027434889e925d5228645094c893e720843c5881f0fc633c44508c7893d3250c1bb49e789ae556a033c22d00cd1e764a1879c9373006c4b3479d813a0794a30945f0ff61e7431e946682371a1c08d96248c3b0fdc1f7861c815f02bc10142b5838615dc1b782b48b6f0b8c2db495d8f2200a22dbc6d31372257481a838b076a16dc33449e3aaf654024dcc3510da525766d6958e91e3167481a4203838615dc10189b880c315ac03048e3813a517a3ffc57b23651fee094913527f61aea3f2c4c50ffd1e76a3889ee8f2304440a146d3804a17bca0782e3044a530411987de8cff059452a871117b5128e2b585628127338c0498af487970f2c13b4317862e2c22105c69b04150e3e2779132869f30cc2228c4a864b16cc264838f0db50c3e25284a30db90496473812485131b4c36a879c809b01345c5874684ef42dc93842058d5e234c2ce820480af015c144422d83d60ada00cc11904ee0062113c09319d9083607c84ce834b02d4205409d864a027205cc05920050276a99809d2816069204ec0b90cfe0274134820d034a089c84e420d81721e440d2820d2bb627e20ecd11f1a4102e61a787fb069e069409b822d061e076422680b90a910766116830f048208341a781a5013a04dc34a91e30d9a15bc0ec864111e11f7e8e6824c845b08b43c8c09d04d108b60d28a67045a152223dc9e3244a1e42228c97308a106960d2847b0cff19fc97645018c7633ea23dc09d2a66518a1b8c9e71aa50d0e25586d6863751ec4f990f2840b50fc23d41a5868619fc2808343040a0dc40d2831a8eb7488416441a585b2069233fc9e9044a19fa2ffc4451edd14061a1834f0fbd13ee119848909f5126e0008da102b63a2a1adc5b505910d266d1843311c50d0e1ad8342834b02dc0d2829486870274a314319a4520f2c2eb4311a10e450436c41d99432327a04ec09d03b22572097cef11bf2056c79c409d813a42744ae809d025e1ae4113c20d069e0c6402e82f50686299c934813b0056089c3868dad01ad089e1068a670a8904be04e909d12ba0bd404e86950d620f2c106834f063201741fd869500ba04bc280868d107a25220fec4191e01) (ReplayFast.packedGroup 6 0x32c43a8eb301de38642478469077e119c22b86f30e061bfc8b9878d0b12160c22444578192121a073d01d01ce115c759449d897e127480c44bf81de386401d84192036123c234921b01d7106480d80cb08c211b4a76901481cf03ac073825088af115c20c901b091e11a425f87b10a031be438d44fda02203d47db44f381d23eda25fc4690832406c06c84be893b386401d84192036123c2349658890f09bc13d82731ffe4ac480644698832406c80f843b08af3864227c0ef1f6d106607980f904a1104635283910db110366bb86cc8803421c50243f5a2a60eba0d7c1af04aa50821e3c54d2b0e00da1bec20902590d86200864920550b0e1618a41023e2d6a0c7c6cb089e2cd40c74357917613cc36c433fabd6250a19dc025194a300c1bd8c5c858b13540949200846f1cdc39c90e50f1209f4185422b98b60b141158ca3013a2ea41ab833b18020dec0b3823686770cec162416782ce04648d3875d0ebe461c3c2882d2469059e2be80a906ea059c0d7433b8d620d5c04e8ba90456328c19d926d1a962b3c68b433b86760de41158ca318b60dec600851d1aaa121c280433b8676316c19f8577137a251c51c8ba91aa20b6468b9641234e1d748c3923504aa40acb23433f86760cfc68b433b8d26316c04e8ba9137a0cea19fca83013a2ea462d81292c121d743b191870f7a4f640b181691a823bec88f8d2e867708ac65186e3150508de11b8cfa8457316c11582c586ae250c162422b84560d5c162836d06761ffc68b433b858a1a441be85b71a810cbe08f8a7b0e210c9e1a892ee858b274c6a842378c763552115c09d1751085e82e86e51ecd082e255938108ae17a401a8021127d07f6adf889483ef165c2ba867d0d9219e42b183410db60afc39484c901464b6c7f180f5052107ce04e816483d30ef423482c52a96025a0f3c5072b89064618f814d03222abcaaf84232c3200cc0ab831c832305647ba412f8ade1272060c023046e04bc34880c106aa1a9427d9133003e00c40f381f309fa232493140c1846e04bc01180c10bd617bc34085d109f6169c2a483f10676518a097c023047604bc11281fe82bf13f41ff412f813a50ea060c1e50d7204bc11d823f046e085c04e835f0d620cbc115815f04ba04b40c88ba1118a230c34c86bd102e207440a87cb0fd607a492881cd0db64e6c5c38b910b0212c432380c10822103426b85530382035c10581b31f6a3f3c7ef8e0901b20a746f541e99732434c2c0851c8323298c0f4809d1495057e04e812f0d720d7c197823b046e085c0af819123c64e6c28e86690c8e160425984cb03d2232c5cd89f712b243520f4c6990f324d3a0afc6b902bd064604e8ba10d321af440f87e323c614743348b990b0212cc2d5415f954a2282097c23706a204bc144833f07e904be1a8907306ba08ec11f8237013a235c0f48965153a04bc0fb815f078e0564b2580c90321057e04e8237047e08ec1ae835103d2259456d812f03ee2cbc0af94a3003e21da0afc0e917521a8446b821708822e7c5a182f3064e1db439187e302be240c36e85810b5610ec5b341f7813a08dc11f823b06ba0d440f48965025e2a7446b8b2f20e605140a68b8d03ee026c0748191a4a206440e4409b813610640fe41f7813a2cbc0a68b8d11ae1abc27d8191003e510a0c8c1bf13ed04be54e907307262bb40978a9d20e60d847d88fc11f9209d47508adf032207dc7bf4361953a41cc1b08faf04f62b8c74f4361953a09cc1388e9d1f662b7c0c88f7b03ef0d845a1412f828a04bc579815b1dd607dc7774af3828a04bc6fb82711be52bb654e8aed15e621de43b823295e7007c334800f004d2bb683983c72c960af4731815895c7003c56fc05529a204e4064964895b702741ae896503d20d448398393047608fc11b8adb20e62a7400688d701d227dc5978b8d02b205347a88f5b04e23d724b2c35120e608ec11b920c83d30d441d29073072608ec11f823715b60d4424481e9046e17ac04e835d17520fd430f8b6687eb0d7404e8ba5047e07941a8907306ba0e4c11d8237013a2b9456d83a907ea1134450d1e30a910fd614488a0867f04b455285ef07ea0cfc119896525a52b6e7048fb51f9e07dc7e3475b8eb62b6c219842f1c092b6e7f6843b1c010e8636583a10b812b6682b84671d9929ce5398a9c95a30dbc348908884fb09f41ce47058b9a1a9c3824acf824e4fe44a64a8d92860b541048a8c8cff2b3c568867f1982250c5678ad1198a19fc6608691212218ec6544acf8c7a331248ec35d0ef923e6194835e8eb7247470446b58d021a24ae995d08a470784291467b8d1a42dc08988f88c2b51249be94dc8ba703a4a2e4107836206b40838fee87371a943ad40a593e61ad405240b980be02e2052c67b13e608bc30a809d0bb202942358da515d50296343857b073614242e985d907fa17640528aea8cf70c0c32688690cf60dd442546158ca21852566d39f24c21982560cac1085610e47004987930e107a565c0c907212b0e27790b695833f842198dfe91eb007447a435b8d4a0d6a55fd39108ad2af6064924c95730ac48794aaf884a108c0658f92955737a47d284311f412aa67648dab08623b2a493c65f124d1e0e0dc8782849756b41254a9f90362a7a552c2f902592a8e30d812c953f4f4c2a34a9b86a21fd2302c6830c09)) (q (ReplayFast.packedGroup 6 0x13e31e8d0e808f266415e8a3a80870704020c59706820afc36d4015800a227432240078962035a002c00520363edc02085bf03923edc6c692791f6e001480d85bf1b1a45a41b78015000e50448b6400780863864783815b1ea6001c759803b01b6001480d80cf0942127c80b9019008e142c1548433203d011e54f8158802b3edc002901b0b7e00540234043800a406c7db8041212e20942df870f0086011e6e18548808716fc00ac36b222a1a0cb1240079f6e001c002901b1f6e01043874005800a010c7db80410b760722002c0470b4a010c00a9017091a00142598fb7008236340278e1906b2038c02891390656528c7838461003a01640ad84bb202a3d4c3d883bb02aa45cc285840e80a336340208fb7008613fa027c4ff0dd9011e0218fb700820722021c0051f6e001e0cf81a1000d005600290a7000a3edc0218f07053644e40cc8e19002a12cc0208d8d008e11dc27f40478536201423f40439c32056c7a9852f002a405409d8155006636340ac8605086e108c9848064802b00147db8d8d078a0054783815b1ea614bc78b8159220a181485a8df1203a3e442b490190a9e407c004843b222a333200ac3c5033244e4283884100de04f2002c015202a00147a98fb70082363406c8e1902b63c1c0219279038d010e0208fb7002a4054027800500863d4c06c8e1902b63c1c9978507008e02fc04a4047809e3edc0028f531b1a010400a90150086036470c815b1e0e4cbc4c881c880873d4c0208d8d2ae2027435886f101b2079c0dd8e18800f36343664005802a40540278005008e386400384b306b23edc75981550056039c0ac8041203e0024021901900ba202c30b92e919b1011e9098fb68087119c0234007800a2fa47838eb3220a3e440be815501fa005480a927f216a40740039018800b14bc7598fb7000a483c783804325163e440be804f02a600ac073801d0a16037c2598041202e01a4028901927aa01ec1ac40519f6e483c783804325163e440be815301fa00c40208051202606d48a6900d055a01aa028c15300560ac445486af018d0016285804f002a40547598fb70d6e29540288f07008600140bd901f0046002407588a921b214ec07f9017012e10bc2ea93d504564064255880a81ff12cc078c4af0cc103ae7598015202a013c028800502f63c1c0218a550a16156417d813b012f407c0118041202e10bc9ea901911da014c70c91951016017615984ab249d00167838fb7008247840e3853b0a6e00144148009203d014600a9015013a04140f3404f802a40547db921304a1011e01d8e470dee1c0406f8097243605ec2d281c8802b005421a901e802b3acc236804707ae12cc00a804f00a20174046901909020ef41f1809d09e200ac00d88b1027e049c783405d9c3211b406f8fb701ce471c0eb4051802a3864759879500b9013e00a8e1920223acc280846d0e061ec43fe897f0e9e09bc1398fff204210f480640159d6603ac00d8051009e3ffc783901f0bc211b40238fb70082557407380f10e821e4c1f2801507d103c623680df1f6e1c0c3d89065097605ec2d290a481d7010403d40e78922123c81088fd2039005600a812703f5036602989a30486557204ac09d027901ae03f82672c3a09bc81080950556456202ec6fd0e3501067db80e70196032443a80f51d66404407880410e06032406588751d6603bc70c803b00d6106480d80d924fa1bcc04c9015203211849ce404181fe3c1c06480cb10ea3acc0778e1900824074073846922e6056c7a9810f02aa04ec285901701d6162402e40ff80d6010480e81771f2206dc07380c9019621d4759807f01de386401d80f52022106480d8041203a123c234885b053a0a648098769201901ae2a5806b01fe3e442798eb302fa3edc78380ef01ea042402d82488213039c2a5806b01fe3e442798eb302fa3c1c084804108160e0a07fc06b02f64a0c073406b8082039c23484f31d663edc0778e1900d603ac80b80ff02763d4c0de93eb03123e420dec5010e5506260778e1901ce4a0c0c481bb82b63c1a09dc10f23d903fe02080eb202e407407381b7037606f47c88f5320260ce4981406b9f6e03bc2798eb30082127480e405d897e4062020cfb70082039c34486851b1a03bc70c805d202a01ac7a9815b0b6a3c1c28389bf0a85017606480cb10ea3acc0778e19018a22fc80880e700ba03c6137827b04e63ffc80681e104cd017620c901b08da115a020c44f0a16017480a8419203638642939017008203fa02ec419203601742468f17202d0176078852b1ea6113c07380c91c323edc0ad8f0702120174283813b027e06fc17a8390870705ec04e814081e3404c06280cb01923edc45f9011053a13cc75980ef1c3200ec03f846901b214ac3c18f5281cf039c07884190cd1039e2798eb30832406c1c19017091a3864224846101ce13cc75984192036119c80c846d1f7240521c1c4fd01ce10646c680cb0a4e0b0497e83830c161992073c4192036032c064901d091e3edc07788751c323acc073844988d2106480d80d9238e1c6a073c0e701d6405c06480cb0832406c7db88751d661184233943f203103ae06480cb203a3edc43a8eb30892406407580c901963edc43a8eb301ea404424380c901963edc43a8eb301de386422bc46912ba1ff2224c41920363edc07a90110192) (q (ReplayFast.packedGroup 6 0x20acb30406788c2019a03cc6a3058900ee66d84091a61003601d856b020a00f400685610b2a579c4b3879a80b3425c99685ee801b501c00640518bde17a42e78b40807b137c967400d807615ac082800d2a3651242e0403b8076014429e803b1bfa00ec01e85eb00f20414023805929aa04d405883fb0772037c081853b0d720424075800d0bb20274245813b029218943f8879702aa10cc6e28dc9100e36ca0aac4030c4e2f440a68498829317e4776413b8cfe10cc6e28db90bf20522023cdfd008d016601d8079020a0164058d0cf0161016601d8079007a04d408c810507f60424006869100b256f206fc03d026a041403c803b0212003434880df0a7a2044867853b02ae4ba4355832c80a3041402841038076041408180518a7a0142081c03b1bfa00f409a81050d2200ec29d8a0b0a7a01e408186c3013a46d41fd4103801a3f5206fc079020a02742454059813a37f436191b4807b041403c803b0a7614f4867803d1bfa055a01ec03d00f200ec29e81050d221a24340926300b2173cb0285cd0a760a142e886b9021203ac006881101be000477c813b1b9236cc28981490bf217d46dc81031b9905266968d1f088a339209dc5d91159037e0068109007614ec2e6828501be1e7470040df8bb20034082810900761ae403c853d0b9e581434886890d02498c02c881101be10cc438849a81bf00340828109007617442e680790a7a173cb02881101be17e42fa8df51c16040e15e8dfd0465037e01d8681013a01e429e81050d221a2493190cf0b9a003419991372bd9036e7558ea70a263a2a01ec03b0a761a0403c853d020a1a44344926300b2433c2e796050b9a0a14a6a86b9021200342ec80b1007a2042058c53b02a900f67548e031fd610cc01e886b0c5501e601d80eb0d2217a4340911500f216e4968839f1bfa0b22049c409032101e601d853b0bd2027429e810504c240b450585ef03de0424075800d0cd243ec3a38057027a0b0c33f846316b2164c653403b820a040c00680eb007643ec03c809d0b8215cc41480930c762dd467680df19c5024e41481651a8602c468c4079820a027401d86610cd2024c00680eb21f6040c2e08573105204f408480792b39024ead494d5041501e67948f270876371201dc09d021203ac082800d0076008c03c857723660dbc423883102ee46cc1ba8093091617bc2f4805b0d0e1a042e7811b1292151456693e6812756f494581ab034e57b4a9185ee80f3040c04e810501b605f403c811f29fd01e6082810301b6285c266803b012615cc58e80ad001a14dcaec9093013a042409d8db700f22b0209dc1050206285c006809d021204ec2458ac08277003408185d9000222b477c40938a8a0034075810301b6041404e817d099a1a4404940df91660d3a058c8b318b9024e414813d1dfa0e1401f80b101be024c113854f264e024206dc1050c2a00347eb8103106208ac01d8023020a1854266809d01d600340bb90350e42282ca60822504663fac2fc8fba8077041430a800d1fea042401d800d1c1100ee08281030276027408480eb001a00ec08c95c110223fec0a4940102fa3e2408f87e88077041404e80eb001a3fec77f818902f615dc8d981a303263ab47c4848b1fd2036c01d81e88313003477f8103013a041409e829f00f214dc81682a11fd2282c658842d1fe105f65428a71088a295a0bbc5a706bd0526081809d01d61a442bb8a3916ae10041af851d0b4e0cc42428f5a827700347ec4103820a04b4104810501d6052409d80250d621b5c08184cd107a240a081c0eb029204ec012851d06f20274082812d03de0794006866921f60b0437781030b4d052632b89b0827700340848105025a1a445ab9475029203ac81a89c124a2056409d4149899a0b9c07d413b8d2204240f28b57020a04b404e800d1022016c09c802b25a61f24112896c826b56bc2f5410981d6041400689fb0bd617bc2e78053212e2a641fd40eb8212166407541098b6619842588669020a14f44df82411372575a075c5b30cd20b64172866109621f2441886cf0daa03ac4b38241046a109c4f18024820f166c1694105801a131c7f1860910d208a2006c1050b7e19a400682830cc216ec2da809d05c61c648d986f506ed04162df86690b7616d400688690bda0904011808d010e022482d905920ae3e9c56c854f12e1040e48088451272462c453400d801a16ec2df85b50cd21a441d5835b1bfa0032075c90310d204b4081400d8b7e03ac00683ad0cc216ec8d980f5038e06342f782d90fba17ac2da82cb090604b4a3140eb8b7e03ac33040ff95522aac0be906681d703ac00680f5281e16ec2f585ef23661a1c2e880ff0daa0b640e3921321c21f740c681490946169c32b8a7d004604b40fe40ff801a17ac16c90e10d020acc32b83cd09f221a481b812d090903ae171800d801a03ac07ec5ef0cd2425c12940eb875216ec8d9400d8cc600340968a530049003632b86590d2203ac2bb926f038228e48438023001a2252075ca03038d039e1128a5a81c70b8c1da86690cc60afc36880f312a1037e4148b7e81b31b5c05780978d061e4204ad0a7020d01be5a48b190ccd01ae4b3876e80d3135409a405d8afa0dd405481af0fb500d601a802104290146353902d281e4454314805f2455013e0278aef1a1e343431d833f19b9) (ReplayFast.packedGroup 6 0x102a05bd26d06da072c0cc80b701fe063c92c81cb0a7a0d1412e828f04da04c443140ffa4da0db48df40b7a4da0db40e585bf06da49b4909819913ae0d1407a81cb2536063c12e803f253e03fc29e926d04ba1b2c05b836d007e03340af959d0342067c02241a1988631741a78b43023e068420495c9045506862838f1e833f05a40cf81a1023e1f4c5ba41a19bde3eb42188fa8833f05a40c093230e662dd45c6816521de4db207fd26d06da063c29e80cd033e14f428380ff0199067e50b8c250faa33320ccd26d06da48c207ac631106603d43d74193aa7a42c20c8cadd0c3e2c420c6d3bd2151062e48180d70db20ac4333418985662ae20bbc6a5069905ce1f0867682e3036c28782731f863f142898f3682bf02741af415b8c8e4f920abc70d1692035a0aac0090d8104d656081348293119487f412f8792057a001c0ed000504962b787e4822315bc2cf410d8bda11d2085c375088d042612288ea820b15bc0b840bd825213540b488b7017a36fa081c11f030103e6006806481d707bc08c8aa281cf082419f812c81cb572c446961d0e3103662e486768183572c19f93c92c1a12948b68033242a247a04bc4bd003900460388b9f0022025c546928480e3004448e809680d31ee43e58068802305949da80711736004404b407180e203040f28b9e818301c44df85f1012e03040738b990c3e2d7a038cb5f01b2025c0728a8913fe01c45c785f101d62e143598409003a05d40b48faa81d7039404b88c1118e2e6425680ea81cb03945b680eb0c7e2e62075c0d90d4a025c2f895cb09f6039e104938505b21f7a072cdfd01b3025c5cf80d916da18fc1be8b9881b323045a78b9f01b21a6435e88c7173220543e0804f012e059401285c916be1ac45a480e500de191c3748b85007e2544051862d05220804b0e40e5812e230416082df0dde0de44fb851d170a16049ee40d9a50a025c936894280b303cc02c409796fa2a52038c6a5118218d40734061825e26fa021c31d02b63cac21b8f1c808310841ea92c4803b00e400e8041009e027459d8127263a0f5c9c28060803b010c0f7801d00c32acc31e8c50803b00e4020801c8087010c020804f144e04a40f7806118a6010402780390bde0f5ca508dfd2ae90186020804f013a07943fd8b3a808301046298039183e027459d806117721a740388c4f0c421aec40b875f289e530c5514071813a2b9c59d406180720184301803900221cfa030c0410a8e00e4627804118a6002434c86bb102e1d7c55281ef013a2cec18581190e4a30ac1828675123257645a094c12baa1f2c2748c5102c6420408f8c4511de289a020c0390a720102021c09d1675010661e8c1f123237f4aec8bb9029a01046278a0b08120274aea94c1167600dc021875d0e22289c151944f185637f4628864f188a56a40ac85fe808730f45dc814d0d461d9c3e082132a4a147a020cec50e0a503a019c36d05ba1decb06401d85b214b200ac59726c6220c2cb80331fc6005400e86a52c26197c2668950803b027400a80331fc6025c021801d1106165c03886b1039a2a1c06180410f5a035c07980610a8a1a4c26f840b0e2600a450f867b11f20cda030c0331fc6220c3588041150e1eb40e68597012e010c2b587a500c2257c364833c80e300cc7f180430b2e15ac132871326fa00a200ac0331fc6025c00e88830b2e15aca3d859122de0d0436e809d0d0615847e6835f00e20054012822a80e301c415d895b01e6192a04bc5970ad6127c252884c808700cc2cb8609008615ac2cb810b00663f8c06c8341094a025c33640d99fc6165c2b586830ac202740889448812f00cc2cb804113d1010e2b580430d062b840c993b6808700cc7f1856b0b2e042c0208341094a010c4f48ae0808719f402181932765010e0198fe3068212942cb86090cd900ce01985910b2e1ac4441856b012e010c25585650ac2063433e93b2818f2a740938af4812f00cc00e81c701ea478c2e54033803a165c40c801d004a165c2b5809d045600cc04b916f0682031c34185611f9a0e4415d835f113a001204bc0970065031e04e801d004a165c2b5916f06821a0c33c856115c23f3498092f915964cbc1c880d506be071c06389bd042e157457d4097803a473a019c8830b2e15ac36d86dd012e1a0c32b86590ac22b840e081730066478c22c409781ea165c2b586db0dba1a0c15985610956025a063c18b054d025e44185970c6225540868ae0803b220c2cb80c7003a24240e295f901ad007600e84cd1fc50076072800d013a025c23d80c7003a27042cb92d101b103962cb860881b349442a240979fc6165c06c84410db61b7415980f9012d036606c8883071a0dbc063859712be00744e081370e2a0c0c7f1941f289103667f1801d018e27042cb80f901ca1c4c940835d0a89031e00e85970ad6035406580c71fc6127c26084a501b214c2063c0cb01aa165c2b581c30a6212ac06386dd0cf2145a00ec597206a220c2b5836d236603ac41d810302124a1c2b08105093e196c25584a708aa53ec0b98fe30dba00c400e83a50c260e9c90a848907fa049400a813b83ca08aa082c83b1106042408241359fe23fa42168e08821315ac0fb90be820b15ac2cb80eb020615842e38458820713b40b940eb86da165c2b58ae10aca233c27590850a29037ea6990dc8163))))) (q (q (q (ReplayFast.packedGroup 6 0x4860818525280651ea081c52501522a2422d86a5010a01fc0418ebf0b4244dc01882b681530dd434793b3013a02a4081926d0256048431f896e824302040428121255504ae31f896a8243048431f88ae82431f443bc8f3f0c7e242a081c09d01020214081891b1356230c79f877724da1f3c95589848207040c05495cb0d4a0204042808329fa0adc7ce4103832e183a07ec0fd06ea560207ec05b013a14f429d80fd020622d207ec0fd001a231c46140fd824e0644436800d01f9040e499897d121e3cfc3b9876b054a37f447040fd824e19040c8891a80b7016c07e81370a7a040c45a8121109e047c0c8890e820704dc29d868f020604ac5ab8838825714ec09b8103024e064441f812186de5602081c1030e6e43943dd81210252444a090ceb71171040e040807f25c903f602d80fd001a273a06fcf3f0255016e02d817d01be26d404e88d502f6263c04e817d00b6037c4da88d506062194286892a81bf0274081812101be021404081990aaa16042ab867120e201fc0cf8541060640d40a88852833f160404280830a7247dc48786471e7e1dd43f78637131506663e687d10f8a1de479f8ed50ab606644898539121d066626b85832236241206fc081010a22d429c88b91156135c2c191b701be1f3444c87c506a6446c762855a82434b040bd812110720dbc0cc951d115d0666042808127b60f6c4554103917a040c4c985391302049c48a8191a5923cfa081c8bd010206444c089151e7e1ddc39c8103060621520c8c8f31229061679f891482fb016c4e189a702fa265c26b8081010a02742ab80710fa21de479f801c82fb04dc29c8071009e05ee09392c082a30cbc47241399e7e1ddc39c81028257027446a410f8c7a277202dc08100fe027489888d512563cfc3bb873900b621944178185131e0464014810f0d2615b485f8892821f19044e7864307e225e202dc05b139e03f631c89dc80b70dbc317402d8efa016c07e812b021e00b400d9661042a2822095c7c9212e40b2087c2e30cc6016c17180fd0ca6195433480f301ad03f602d82e3109202e6b30864c80b7016c4b180a78efa0b8c1c581990fe9016e3be805b22620b8c1c990a7017204e4853877d00b644c4171839301fa029c0f281911dce0dc430f8c2504ae336a053d0431d9a40dc47387550eae1c0480480a7162225fc9048a9d15ba11840bd811f07ba3c544a7904c817308ac0f290431d9a40dc47382990eaa2adc58987590eae096c8c68701043e001411c80a7a01225fc904817b00cd016e6ac824a80af14e40194055877e124c20b4033806e0154019802480ab49b402a8033807e113429b86af09ba1a4c116803280ab00fc02a94df02e9015629b81cb006e057c357809d09ba21f47c0805700aa3bcc10e845d1fae043c0be40578a6e00dc0af86af013a00fc349805700b61a249f9803f013a14dc01b815f00ae016c0e580a7214e02e2087c11f14ce2d0a05cc15f2b7a043c0a940a785d2272c5038a1b147e28bc1bd87611fa207bc3b48a1280af072c017808700ae272c433405b8d261374a19887d0a6e00dc357809d007e193492481cb02be00fc22e8fd7142e05f44a18319082a068c4e583cf033d015e016802b025500de9368037014e069c02d86b709ba1a4c02b906904ee0f2c1e885370172090c09cd32d01e619a205cc1cb026a019202bc037026e029c0d3805b0d6e1374349906907961054053803f1e5a04e201bc0a7040e00fc22680370d2600fc36640378af6029c01b8057035d00de01f80a709ba016c349930b045e1adc85b815104824dd4b1380b9006d054602d8a310a564d8a09cc32706a20b542e983f4814f029c01f851a81731adc0a892150695029e0da84dd014e087409c40a7807e016c0da8537034e1adc26e8693014e58940329069034606840108abd268a0a32053c1a7007e48a405c80a6834306d40d3805b0d6e00fc26e869320d20c64b1281a1079e068a0d0c05b20d206d40d386b7007e137434996250e8e068401081a2836b00fc34985050d99069e104803f26de069c0a8861d0bdd069e02d90690ba2069c90a8718834f00fc02d906904124e141fb81a10d6a19ba0d1c5d704ee007c0f5405b8d12068c9c4853924da016a09cc03f014f0b640d0866e80b7029c17a82fd05f604e4186805b04ba218a053c1a30a6e0bec01f84dd2c4a3cb40d38207014e59b40d7cb8b0cd1069e80190a70781068e01f869320d5029e16c81a280b700fc26e80a7043a016c80141a38df60a4202ac055007e08c20d0d0a711a201ea0cfd0a7125104ae01b94f9027103de6668b67184a1434526409b90523bca028c6b10e1a04ac32689670082198c04d85e90bde014434481510346578204dc12b0e1a259ca6081570cd203b40d7826b034203cc6fe86b1013a03dc0cf861d05fa122c56b812d068e026c31d8b1681ef1ac4386812b0c9a01044b381a10cd218540da815701da06bc07b8a9b013a054430e81a72b8a4f020dac59d145657c20d7c6b1007e18b48d98201056e589a0d3c09d0afe2c020d1c6d5141906860958b4914bd04ae09585b1033f37f42a441998046021c045808903ba239c437412b825620f20c7c38b06a2387a098c2e10ea503fe6b886cc81eb17e42f99272816f49b405b836d039616fc1438668816f49b41b6834513ae072c07a80b70b6a) (ReplayFast.packedGroup 6 0xf61f783f1001a1a1c26e803d09c617ac0588b4082870c0c0ce856d0052137c2b39407028640b4514800d2bba151c34086c4833b40b400680d525a6195c0ce9409034e014441a872105ce067c0d785ef0cd203cc0d041af801a035496986572812069c0288835033e06bc8b687c8835f069c26e8509001a035496986572812014441a8721033e0b9c8169349008217bc12281351045069e006819d03471b142a341a18d8a002c4b1419f9632435a0cec6810bd1035606a838d0cb254b20cccc270ff628820cbc9bb1109005eb0689072791000e0018016832b000c370419180061b9a0c6c00322c9062e2a380370a9106162cd835682fb00342a3412b8252119418440ad9d8a08ec32893630f8e02b2026d547033a013408484c328890426448876e815b1a9442f404da88a05f4026913102f101362d984cd0d1e26f42ec817d07f21a94968961326c651ec32f89bf0a76282c2df8175030637f404e813d01be042409588f7009a02b4126801f091104ae5328a59025627f20c1d34509de09b20bec0570d4a44c46fe83a3059105ee267958b27bd05e635286390271054692e88691491043e352911526c619442d988730f0d037e06f810f00c904e604e813902c9043e006810f12ae333463289170cae332ca0481510c7618f46558ad3089a0be41f8828a82a3331c04e8b5d0d4a2b3c65941399a6e32545678d08826f19641678662825b572c35882b70e3104ae3eb88f3176d04865cb822b14e234846258d0b1a061a7c094955b0f6e0762087d1311999029e1a880a6820702745b540df81be019207ecaff0c7a34ea06fc0e715a618f466540198d7a205c3af80df0616006406140df8d7a205c3af91a1144a516461a40c383ca1af440b875f2342312431d8c288147032406588da8137049c9fc4097812e09d413d8d8e812f360c1398d84810b0cd434986108107025c00840818dba030c2e0407f802a352203ec00d10c5017626680a30319016e08c805c805b04f40e5809a80170824189811903de518c0f2912528bd000e00580030726009403e80810106027406f881710421dc43fc878b005a156c03f837901fa016c323863b072e0d9c48582c100dd01fe016855b01be205c3fc8771013a002c0018393004a03f4531805b810a020c087402d80fa1932001c00b0206000c0f2805b005a5054474405b8016040c02d82890cd60482001c00b03ca016c3e4800b01ce04ac969807f0106000ca91843d1d81000e02d92d30f921294a60800b01ce000c042808307da117c13590408257002c042807f03ca04b42f7847123923b4a090d34f0ab5000e001802d813a016c1a8802c8007016c09086910b6e002c042807f0106039c3e494c1025609ac7608003208104ae0f2800a8243002c02d8289020641ec474410380b6040c40b8771013a04843b8863901f904867af88c28207027440b877102061fe404280831cce19ac32380fd0ab6043e2e486368183003406041038ee21d7c0408083013a040c79f83691131040e04e800b010a020c44f88d928da07bc2f787c9044a079409681ed08e2410207ec1651e7e248a02dc0df00b6205a06fc00b01530794360405b8ee2027407e400b8152002c04280df013a0484081853900b6215442b883910a604ac838405b8152040c29c809d01be043c02d89d90e66461c0c2405b80b6048405481030a72020403f8137127624d42c184d726d504de0548081010a2764399873921de1e244518554821f0204042807f117a043c45c4103813a037c0058081010a01fc09b88bd1072040c26a8a22826f048405486a501be016c09b8139130214344874139a86a269c5678936826f037c0058081010a215442792ab02571f443bc8f3f107d0486054853d0152020404281210e6643bc8c3812b2556155c26b853b12f904ae04e80df030a22f2090c09d01be002c040807f0242215445e882f13010486005808100fe060c04e883902f6213a087c4d7144503f64528f3f11fd037e06f8015003a02a435280fd01be016c47f89d90e6a253207ec0df001620fa06fc00b01be03f404e88391e7e1dc400a885701521a944a640fd81fa027400a80110322005404e811f002103f6054808101062764399918706ce0de407e4103813a22d207ec9d90e761f9c05a92d081bf002c02d80811086027409c88a48153002c43289d90e66461c06f892a8017002c495805b0016251404e88d50152224c04080831e7e44043b881ef0f0a26b44bc863b13b902a6087800b80b603f405486a5020653ec090800b2c260c4404080830e1621d47be400b8242040c05486a50d1e0204041812b001643cc09b809d0c661c2c03e951b0142240a09bc3551f2d002e09080a9020604ac38594fb0d4a0274347807d00161674a7e93ed2166028450e967480170484054810302561c2c00586d529f61a9403e85a30ae204dc76b80a1031504de1e9868f0102020c346813706523e5a09bc08301023e7c1638f8f0dbe156c7e685fb1f3504ae352831082431a94054831102060484a7d812b0abe0d0a095c07f01064b44b09839106aa3ae2081c0a90d4a0204042808302060c447ce41038152040c090c68f032a065c36641038d4a021403f808306223afa054c08500fe020c05485250206048475f85a12c2605e2090d4fb0a4a02a434781210e161a945449311157d)) (q (ReplayFast.packedGroup 6 0x1b742cd8060816324441c684c904063b7c05084e680d7070c1b7806b1222132476f859b0daa04c406b409182aa207c3f190350b02005c1c5836f0e3a0d440ed80bf0b52065a035c2b30da5005e035836d013a583427a82dd279204dc2528017123e24340ff84cd04ba1beca29401780d604dc04e836d09ea005a035c06b014e20d4048859b020e03dc32c88510cd10246053883500d602443f98663265e1b72048c0e300d6029c41a80b901621ae404e86090b82097426284cd04f2024449781930d06276a071c06b0d961b1c17181d481731c841738a028123038c4b1406b85c602c40f28047014e0a2404e8aa70d721aec40b875f141e15242a3869309ba1abc33484b321aa160436b86db094a0de44e0809101e601ac0f7824d22661222058c0b10172206c05c80b102d6104c017841f031d03de1698662816302e402390350716181c860818e81232ca45c88a01167a0bcc0b4919880d746848d28bba808f011c35c859d002a151a030c36f001e0ec470782d2808f018405890350512011c04880f702c60444771806a81ef024403080b1008e40d414481e5026619e42db80f68267024403080b103ca40d414480470db61b5c08886571dc615c41bc8289008e24340df809f1b6a04646df8bbb0d3a0bac35e88170ebe209c184411183ca03de12e81ef230a04cc5fd40b18ade42fc2f680b08123018481a8289008e027446280910ade42fc058c67d0cf204442b186db0dae243416d930706c24b6a048d0350512011c04e944680c3011c5759035013a011c030908d022215c41b7883503ca520417b93b7132a24bc08c81bf014206c2035c5710ac6233c2b2868309d612ac36d845921be2432030d035008e02745749480808f0054023870680b323c4102404781ce002a020c09d001a039401e91311bfa010491086a50162011c2ce805900d603dc0a48061012205c20a4c149163e2b3ca2f414997aa18ec5fb40f78d4a02c40068dfd2262039401e804124420164035946080b3006c01580c50046266c07b40418082003417282d11bfa011c29c86a92a4e09046cb940f0d0e173c566853527be054c015924e808f03940068148808319a402c80472982198c6fe9061049a01041f693632b3d010610786690cc612940ba902d008105d66af8539245505c65788164829300f42a040479bfa186402386c306ba0b22023c251008e094a0a1c69f14f104e68d0830b035218ec0cc411b81821c6416c82092362279206dc0b12c7e036a08bc8910ccd044e358800910b1042609680b2820b49b401e408f8446037c0478c8481bf039c059802481271c34084408f9bfa320c97b8c8101ca0034082947880db0bac87f806d0eba16043b382190db501c6285809280c351843528061013a059456781270fae34940a4808f0271018604e80df00c201c206fc0df011e150206fc2eb01be07bc2f783d72a5d037e17583050ec61ef403087a9279a33a41ed80de820b1a94058809d2bb601ac01580c50046266c0a980f7827e073c408409185d6049ca9894e52941018635280b1044a373c0308acf28c218f443f8a5a80c3150404e88e326ae18f4547864d013a2a2caed86a50162010403094091526163c04883d713c20ad44a9916902690366059802504560364556863d1805036604e80b3004a530434880f701b20f5c2f785e92a0a07bc2e18113022e51b43ae811b29361354a3181051609046e1eb85ef03de51b43ae85e90b86541407b94c10c7a027405980250d22526c32184d519fa350c082c105064243f208bc09d2921044e07b80d907ae17a42e185ef03de0274059802529221a84175946d0eba044c31e949b09a62bea089cd3109a61baa07bc03d01660094a5c40d98d4202cc01280f705d6045c06c863d194a34c462e84d30226434206ccafb01b22c5a08bc0f705d61a8405980250f6a045c58b89411609045e059802501ee1ed4350863d194a31746a184d50b1e044e38b87b70f7e1e148c387650f5651b207bc09d01660094a4840db8162035c481866305621b62059cdfd001a014401e8542811f003402887b4807b0274005808f007a1c34a2580b329be234c19040b38016003401e8051004a023c29c870d289602cc062802312d226dc4ef89c512f6133c22284b720dd02ce005803d0c9a003402882250a7202cc172866901e6057c32540b38e1a035a01ec03d02f902c632b8a4324b500f6005800d016200f42f785072ae6245c32b896701620034005803d0bde141cab989170cae17ac2e895d9011e58dc1fb857b078e563c33480f32a86045c0bb403d8af600f4aec89bf011e002c00680b307ee141c56b9573048208945a089170cd2241c08981aa816700342f4811b018a0904ac740b1937e11bc359808f0d72002c00685d90396036c97094df0a0617bcad6824528ea03dcac794f72a8620dc05881430cfe02cc06f4143839604d207bc241137d036e005809d06ed02ce2c1817115a902c60e58135039619fc7038ffb10e2036a047c00b013a11341518376807b1a9400586b1004a1a04aee94628017002c35786a502f9002e0a183f106060fdc059800d013a1a4401e819d00a214e43cf883502ea0354326872101620f54173866901e6258ca608dd10bce1a34291800b011e0794408408f81ee20441a4808e833b00340d140b19392198c3348659120d) (q (ReplayFast.packedGroup 6 0x2a9422981ef003101460288d390046037c3bf405180a2014c624863d12862ac2029c051189218e46234051813a01445cb802302260092028c2ed00a207bc8d087630fc6014c3b0837906f62fcc05a851c80a746843b2882100460554012405180a61e0404e940f0456350c2e48095024218f4028811b160902564a1803c80a7097404a805300b90256089800480f7191c4bb4005804600142f18bec80a70794b18861a8063047c0938a58805702bc50840238016008c8988d3d226226a2011c00b22620304a544005863e0092000c097004602e40158031000a1b1c364868f0d261a5412290a7012a20a4058823f0fbe0002011c0b9005600c400286c90d1e1a4c34a80ef048a460c03d90a7003e014c14a8001018e0ae40114001800a1b2414a86c70d221a3c2068d6b1ade35cc00085e104f62c4205cc69300b902c63498695027900ae0cd86910d1e1a4c01584c700ca36541fc8d9103ca25ca018c6930d2200c4347802b01720fe2018c02b10ba019401880b1087235fa05cc4c70a9102c642e8d7c812f0014331403180561a4434786930336131c1fc8d5d08a207946b0402b800a19a2011c005012e35a46b282711acd00166cd82e30d221a3c00282d912c1001600286c70d921a4c34a822f06ca259c00d802b00465934ab3814108190016349800500ba02c2002c00505a2259c39680bb1339001605c80310d1e091c2978d951b2600142fc813a8177200c07840b980620b8c34780b9016208ac05d81ef049e485c172815681770b6405d80bf048236042fc85f71b0e362c2578966817f1b1c34886c90d261a541278d5b000a26942fc93171b26252c07f40b98172079405dcd890482365205cc2e300621a3c0f7824f242e002434980b90a9216fc6bf40b98cc236746b080651342486421b8d9881630b64348868f0d2a008c4ea94b11b1100c611d823d055e1b1c36486930d2a356c0588233003e00c409f80ff02a62482058c23b05ca3654011815680e318e40f9406580e20104032407181f201c2057d18501d62652038c0af00ca02cc0348070815f01940c5811a80e31c2440680e515b9013e02e8d1500e237f4027407180ba345429d807100ba37f468a4071802a341c68084d700ba3454032809d16f61a3c0238bdf02b20bac0a686a324ba043c2128d1100e2005c20480f51ead013e0278bdf013a017468a8b7b008e01940588a5d015e337c25b80b9011e2534108875f06f251b4879953503de263432c810a817301748988d148163013c02e8d15013a2dec02387110ebe44c44a6808e815f017468a868f21225252038cbdf00ca34440388d008147027c05191310bb201941ef809d02ca017454280bb18b9028e04f805d2262346204fc0a3013a027c02e8d19027a46bc0e58442814702740b2809f011e013c0238be3235e097a04fc09f013a059402380a30bbe177499a40a3813a028c0b2409f813a0594023809f014729dc5678a3c813f02740b28129027a072c77f4011801602740f2801110b22d4202ec05d00d10246448808786ea55bc4a8408396920dd4041405d813a01740599481294e525202ec05d0d72062a041c1570e1a0b7c04f87510215017602e806901062d24023925d001a005404e837509ea236a041c08310d220f2041cb49008e4974006805d11be035c5758081802a233202ec05d001a5254006805d13da01a40068009013a01743fd948080f315d450c405d80d20274006805d10d201e202ec0691692011c92e800d002a027406b805d00f350ec12e81ef02aa205c3af80090271011e35286b100d21ab4115808700c2011c00a86af1a06020434b8679010602440519083019a04a403c92010cb901e65fe8d2b00f234f2051c6a50d6201a40438268812301a404e92768107011c35880690105021e006804681071a9403e4081808e0034352941b00d71ac4034c00b004901862e285c91aa5011e35286af0a7d005e1c784fa801f1a2c94196752aed002e00780e7001e0034007800b0e0d003e0078aeb008e005c030800f003a024441a80d51632240c330401d86de06fc86f80a1270635ea007c00f00c202441448017008e0274034801d00d60e345648081037e4cbc486846b12e90206564838d0102035c043874a80d70794259809d061e1b6c2c085a300ae4fa4035401d802e0244030809d03ca1a5c35d88150f821d9c40b86af001e12cc144836f008e020c0f782d5126200741bc830f0ea6240ca96401d81462fd400e860d1a45028e3b890d51522028ca52923481071aec40a87c1102e1d7c04190d515224684051cb29172243745c34087871a2b248a8956d121901a600784b301220a24030801724da079402386c1102e207c3f185ad1a6601a4027406b802234cc6778d470b16013a007c06b002e024400781bf06de0b541d78381010d003e035801705aa003a044c6db09621b62035c06b0122005c0df80892cc22432044c01700d606fc067808680d7005c040806b0196021e481938e81030dbc044808726c206b2035c01706de0b3448683b7013e03ec122874a80c3005c1b780471222070c030806b1dbe166c16689b3076501ae00b80611222011c2d980a300d62b24497406b802e15dc1b793b680c3005c023806b00c2080c05780ed1dbe1b543304061838615dc488844100c2166c040406b802e070c023806b0162) (ReplayFast.packedGroup 6 0x22468a80470286001c3ae944e811315b42b980890009001e572825527320bb415b80ab04c61344a9f877306c60de448f86d90db603a4003401d93a21abc38687210192025c62b809b003a0c8c04891510215026e04e8ba514fe025c00289d10e420bb40b4809b0b3218f4588836d00ae011468a857f025607bc254409b813a2e941768097000a40d49b1934717fa08ac1bc86a10b924f6431e877316221fdc02b84d51a29025e38686af013a0094272859d11e24d8c047935901864cea044c089013a2e941768c56811334ac0308d4902460192012c0250135021613f8237030d01fe53f807f18ae1434002407f8b4a01fa03cc0972a9d00be02b8268803715d402240018002006c35292ff1bfa1b145c4400180ca0004017801b0b6a014c7f68ff908563f92029c0531fd210bc7f04053886a10a47f8402f8a7a00bc02083f8805f1a940a8401b808214ec352800126c61acc0a880e10cd1000600a802f0a7614f404e941f2156209400d86a50b661b6ca3d865f00824d8c6fe89bf0176267c0428000805f37f435285b328f6129401782c9122224bc07695ce805f006c352809d0d8a0ddc029401b803600bc12289be805f006c104853d013a006c01785bf0b72013405880150a761a9405b8089013a0fe447a80af00f20c9417f40b186ea571a044c02f0b6614f4032809d01124dcc058861f10f102c604e853d027a14ec35285b30db626fc41b85bf1021022629e809d027a14ec01785b3011201940588dcb1e3a10b479240b1805e16cca3d84a5099a29aa044d3630d6500be29d802f0d66104c063402f803614f4032802f009a15d40208a32805f006c00a853b0d4a14f405b8065005e1d1c1fc805f11ea27d2017c2090037033416b80cd003616bc00a853d0a7615dc2dc86a50db6497404e86cb26de06243528a1d016200bc05f8292805f0194853847d0e8d006e00d86a5019e166c044892725c217041d0837513ad006e032853b0a7a038c00d802f1336107c07283fb0e8e16cc32f947a81cb0cfc03c40e38312035a070c0e1048e26fa070c53d07f21d1c03240cd819a1a94147853b01c2061429e9613002a02fa070c0e101e65112070c53b0a7a000206ac0d7117654e2066c53b0a7a429c000c0150d4a043c6fe80010499031e352809d1bfa02c202dcbf10219005e8d091a703de016a000c001002d030e00086328183000487e40bf8002060a05dc00115f902e60008496816f000456140b18002261a057c001265502ae000822c814f000413b409b80024eca04cc0010a65025e00089bc811f00044074077800246d203ac0010a5101b600093ec80c70004a19405380020e12027c00122650136000922c808b000485f4043800242da018c0010d1900961ba826880472e945fe8d2b052e29fa010c01f0042175a00cc50b2c350016012804100460014648804d004900160028019004a02740208b90800b000400280312122006408140318032190404e8a928033009402680310032009402180450a7200940268d1d135e311a022c025009a1a940228d070a76049c68e943700d901161c9802502f201140208d32808b00941c98179004a1a945678041009d010e0208024806337f4012c025000a0174082803124da03f2018c025000a017493681050c822c0c31c8afe8057029c144400389b6000a012c045000a26a469e95eb295100160028064803301045f64005804a00140158d3d02da010c00c803100a335b405b80aa80870094002802b062900160028043023e00642d2811500a2014ca17888123761afc5c095fd2bf607bc14e8817103e0bbc17880670e6a1c8c0ae89c7037205fc0b783870e5d014e00c8023001a3242028c0190b4a04540028043023e178c31181552302205c40f87350ebe19049ff8723023a07bc0fa806702c2057403b8187030202640d987270dfd010e012809d003216940118b4d172e04548dd82c100562e4408191e3003100c6012809d006201745cb4031804a006402e8031001a34f2018c005004a0174685880918950016012809d003216944fe8a71022a1afc40b87b9008600140188a59285e3ac40f7867509ee0f7ca078a6c800b006429b802514e20794021802514e202744fe8005071229b432089eb0032169408a95c905b207bc8f180c2808700940218a6514e229bc00c802b14da190431f897713d6056c527402b801a0062002c09d13fa00ac0024043808614dc00c4043804a29c404e89fd00624ff452c4025804a006429e8031013a04f429d802300a2014c67f809b0e3e05740b0814500e60d545f282eb29420f5c21c8eff237e010a029c023013a006429d853d027a009401880510b4a023c031807506aa014c38f87c302ba05340a3814b17ba284447993ab290a44d426987b70f7e19cc177873b030205bc395873103221f6420283d90786146424a858c811f006429e80250062058438f8dfd00a700c43af90ff0f724eac5ee40519de6275c8df80511b7a484c8518479125901460399333253e419a012cdfd013a00945c189fd00322c940a6853d16ee0384a3f8eb6804b14ec00cc09d00320104012804d1721009600c8dfd004a0064020804d0d4a29b46998bed04361c42012c023003201040268c908033008c0288c97004602745a68a3728b2023c0128c9503ca18ec31e863918e22b1464880370c06)))) (q (q (ReplayFast.packedGroup 6 0xec2de4009800602740b289df18ba0bb40058ca500220424004800706f219047868b170456204c936808300c233f468c81731a610046001800b13be004408d864d01b1004600180070c822c5c40988628017000c005801124da3462005c0030016518a008c003001602740b28c5d05da4ddca42800500b234c2005c00315a2204c1344009800602740b2800902ce04b44314009800602cc134400380ba005c00c825d05f2005c03480090016008c0e58fd9002e002c01181cb0006017400c825d013a29440348009063e15e403384f10d72004401295e50be208bc7df8fb51fd2074c11085470a4e012c3a287490a1614bc7fd878f21763d2422583e70026053a012c011002e002c01181cb00320974034800900ca1ae402981351ff220947b0401180460044012805d002e006412e92df07e611c400581cb00ca1d6c4c4823f0fbd0096046864c80230f5c00b800b0046072c02e8019015220743d1806900120c7c03286b9002217c41178fbf1f6a3fd40e985470a0e0884285874d0f42015421f8ff100e614bc408401180ba005c00c825d07e6002c01181cb000602a440f87e300d200240088fb5004a12cc0138ead0b5a0a04583402580ba005c00c825d00ca15e40088483072a1bb406590990eb5006600c8023813a004400b800b1662017200cc0690032004400b809d06e6008c04e801900222a8417d81e300be04bcb0d86b70061008e00c805d00463cb4b0d402380222baa00cc00b01bd004603486b1002e006412e820900720b645a4801114062542008c01700320974104806902aa205c00186b10ebe07bc00891a10055006603486b90f4e062a00bc069008a008c00c863d009a01140348155102e1dc43af800b013a000c014802516a2005c56340258052019400c804d000601ac022805d005e0fac1f9806902aa20743f588170ee21d7c004831f013a00944448a97110e23748d082ed13060964024864d161a1a642e4940d09a2040401885d703a207e439e9155032a41442038600805301340018ab5004b49b402e401980320094002859d2c35009602680031a8e017403480190b022734022802f07d6152c859802d02ae225c694401980160134001805d00d20554410878b2c36015c01b8019193a09f458740198c7a0134001805d00d24d8cb0d805700320014005815510421e2c40f87e3102e1dc40048065013a2a5c4438ac7160e2c3455a869905da434c2d6839d04b216142c3802480330064035805d008a00bc1f9804d00d2055440b87710af6027400184df0816016c0b18043013228d4035805d008a137c2bd802f07e6016c0218099009a000c014804500ba137c034806b005e0fcc2bd805b008602642058163009a055440b8771013a520425a93d8805f0174034804500da3cb408c8057009a000c004802f130600a2017c04d005d01b6b0d804500ca131c49e9267214e42d43a34037809a000c0348155102e1d7c04e8036809b041402e40458016037c02e926d15d500e6001841a806f00a48d09480805f0274a40402b883a3152014c4d918a9008e434802e800718fc00180231001000e03882ed1136008c02e800327de07bc936825c8047019403889f302aa205c3b8875f0012000c01186390052005c62080570aa230e41ef85e4805300ac31c802300e20c044f98155102e1d7c0018a2d14d2469c01b91ae804718e4015807113e6055440b875f0006008c9ff91a70071008e01589f302aa205c3dc80652746008c038875f0012000c08c8045234200a2022c119005627cc00181ef01a60194001886105b25724037807b150100a661c803900520f5c2f240398aa228b2015c02313e600242ec806d0c7200ac60986b1002a216401c402b8ade0114001402380e227cc0aa88170ebe2054002802b234201342ed802280db01c44f9815500da205a026c9f302aa205c3af807100561dc400180170f720194002953b009a27cc0aa881700e200ac036c75f2c210136001863914c200dc534402b8c7201c44f98155102e0024026811927fe07bc001881d005600dc03287eb0ebe249462083070d3619cc16c95c918b201b4037404d800627cc0048155103a00ac01b80650fd613840268639124a310434d82d92b92316403785c500db1024523404d800627cc0048155102e01c4015857903de17941eb804d285500ae4f98155102e1ee403280052a7618e461c40038056000a011c69b13cd000e04e800306ee017431f844d0045009625c818c8007212c32087b30bb227cc4f7802f0c82017403280a509e202740aa881d0fd6205400480250ebe0c5c31c8a452902223c34c85c505da46848d381f503e2556c08c84d10202138495d88dd00da152c092896700de191c37485fd080e000a036c0650d6200140918af902ae1c34036802d81422e52012c81702aa27ca011c5e304ba07bc0aa88170ebe190443d89f8800f008c358809d174a009453f811f000e327c0168d4901ba315a016c09d174a009403f4023813a0094011800702be02745d2802514fe047c64f807906f24944016808500ae2c4203cc09d174a009453f8bfd0e221d7c3c280070732327a012c02518ad00be35888471692497404080d6804b01e404e8ba505da009400293771a2a00bc2a3401d808e02f2003c2690e3a2ff404e8ba518ae01144e88d53003a34ac326822b0b92) (ReplayFast.packedGroup 4 0x6c41a863d0022002c00c8017007a4b4c3e48ad1008e195c2658005125d006e00a800701b2004200ac11b0005001600e8047013a009401193f5017a00542ce8004800f193400382d9015a002431e801a801b3b6450c40078ca2198a000c001001a0024001c6390006001a012c00314e5008e00189f0803b000c57a401b8006225200cc0031575005e0018aac802b000c57d401380062a72005c00328c500260018c5d000602740b282ed0012004c6a6800b194a2a1408f850d060e00143b187390fc606040b18015016a40d200ac00300122a1404e816518060a5c69886af2cce16749ac93390956030c22c4013801a000c003800b194a002413488630026006c0514013800609a423988628023000c134400b8006317404e816500122a140058d1914ea011cb04888b01a21d7c0028d310f0a1674a7883988017002c00480948017000c003948d000631740058d4d0022000c00a8005013a05940048a85003a3462008c00300a201f2005c00b0006002454280070726169404f8c5d18060cec3a1839902c605a43c480050fc60692005c003013a05940048a85000e0e4c2d2809f006631744ef8b4900160de41bf886302c605a458c8005024a102c36a81168017000c3588f0d0a3a1b6411585810c8e000c698869f000e16a43f087ed00ca)) (q (ReplayFast.packedGroup 3 0x4e00280110d4a0104003809d00ee23d41ff801f05fe00840314011800a14e4002800b0002550c006822507210036898800480170014006804100162baa007c04f09f5003600280410ade003400784cb1206245c002400f8cd200142b788fb0d4a18d44b3400ba88a002c06080050ade509404e88130642132c3528041000e00042a084df011e036c2b1400ba88a0004007800b000a1a9431a800702f6083455e80c501da021cb1387a50a81003e00286a50082001c04e926d09be15b40478ed70ac6003c50f400b800a1a9431a91b106220adc0ef9445011603540798a14800b002404e8015000a18f40094005802a) (q (ReplayFast.packedGroup 2 0x1a94003809d0e1a004400785210591004605c8420801f1c34002801100161a940208001013a003c01f84f511224b84049857f01560894043400f800a1a94006809d073614d40098007001e01940209115002e00540c482470e8e197c20840158cd20054126401780ea00d405389a505fd00564cd876f0a21) (ReplayFast.packedGroup 1 0x237f4004800302120006000800500160034003831b0cae05da003c00d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33464 : (runProg 6 (evenMask 217) (s33464,get4 s33464 0) p33464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,Z7492,(R u1 Z4 1)⟩,⟨Z897,Z4946,Z897,Z897⟩,⟨(R Z1764 u100 100),Z5501,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2637,(R Z6786 u16 16),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4220,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5047 u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1973 u118 118),Z5611,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4372 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5287,Z1288,Z1288⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4559,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1564,Z5380,Z1564,Z1564⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3613,(R (R Z7297 u16 16) u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7596 u28 28),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z4968 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z5526 u93 93) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,Z6812,Z2674,Z2674⟩⟩,⟨⟨Z288,(R Z4260 u93 93),Z288,Z288⟩,⟨(R u7 Z1141 7),Z5211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z5643 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z6935 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4404 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u108 Z2216 108),Z5794,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3434,Z7153,Z3434,Z3434⟩⟩,⟨⟨Z693,(R Z4608 u117 117),Z693,Z693⟩,⟨Z1635,Z5403,Z1635,Z1635⟩,⟨(R u127 Z2444 127),(R Z6716 u16 16),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3651,(R Z7355 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4068 u93 93),(R Z7676 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R Z4992 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R (R Z5555 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6843 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4288,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨Z2058,(R Z5674 u100 100),Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6980 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z491,(R Z4456 u117 117),Z491,Z491⟩,⟨Z1388,(R (R Z5336 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5830,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3491,(R Z7195 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z799,Z4666,Z799,Z799⟩,⟨(R u1 Z1675 1),(R Z5429 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2504 u128 128),Z6740,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3716,(R Z7423 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4108 u117 117),Z7798,Z88⟩,⟨Z1049,(R Z5017 u117 117),Z1049,Z1049⟩,⟨Z1924,(R Z5588 u100 100),Z1924,Z1924⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6872 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4331,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5259,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z5713 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7053 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z4496 u100 100),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨Z1461,(R Z5357 u100 100),Z1461,Z1461⟩,⟨(R Z2342 u125 125),(R Z6022 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3566,(R Z7250 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),Z4921,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5468,Z1729,Z1729⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩,⟨Z3760,(R Z7461 u16 16),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R (R Z7529 u28 28) u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),(R Z4952 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,(R Z5511 u93 93),Z1773,Z1773⟩,⟨Z2655,(R (R Z6791 u16 16) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4232,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5195,Z1114,Z1114⟩,⟨Z1977,Z5619,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4377 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5294 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,(R Z5764 u117 117),Z2187,Z2187⟩,⟨Z3382,Z7107,Z3382,Z3382⟩⟩,⟨⟨Z679,Z4571,Z679,Z679⟩,⟨Z1584,Z5385,Z1584,Z1584⟩,⟨Z2408,(R Z6394 u116 116),Z2408,Z2408⟩,⟨Z3618,(R (R Z7305 u16 16) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7634,(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R Z4973 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1819,(R Z5534 u93 93),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u56 56),Z6817,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z293,(R Z4266 u100 100),Z293,Z293⟩,⟨(R u7 Z1148 7),Z5217,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5654 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R Z6940 u16 16),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R Z4414 u93 93),Z459,Z459⟩,⟨Z1368,Z5321,Z1368,Z1368⟩,⟨(R u108 Z2221 108),(R Z5803 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3443,(R Z7161 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z700,Z4624,Z700,Z700⟩,⟨Z1644,Z5410,Z1644,Z1644⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6720,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3665,Z7377,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4076 u100 100),(R (R Z7739 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z4997 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R (R Z5562 u93 93) u117 117),Z1893,Z1893⟩,⟨(R (R Z2847 u56 56) u63 63),Z6850,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4295,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5242,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2071,(R Z5681 u100 100),Z2071,Z2071⟩,⟨(R u126 Z3206 126),(R Z6994 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4470 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1392,Z5342,Z1392,Z1392⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5841,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3503,(R (R Z7200 u16 16) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4675,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5444 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z7435 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,(R Z7810 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1931,(R Z5592 u100 100),Z1931,Z1931⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6883 u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4347,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z7062,Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4508 u100 100),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5364,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z6058,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,Z7258,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,(R Z5477 u117 117),Z1738,Z1738⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6769 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3776,(R (R Z7466 u16 16) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨Z908,Z4958,Z908,Z908⟩,⟨Z1788,(R Z5516 u93 93),Z1788,Z1788⟩,⟨Z2659,Z6795,Z2659,Z2659⟩⟩,⟨⟨Z265,(R Z4240 u117 117),Z265,Z265⟩,⟨(R Z1126 u118 118),Z5199,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z5626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6906,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4384 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨Z2206,Z5774,Z2206,Z2206⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z683,Z4584,Z683,Z683⟩,⟨(R (R Z1600 u79 79) u93 93),Z5391,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2427 u63 63),(R Z6538 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3633,(R Z7322 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3966,Z7642,(R u65 Z31 65)⟩,⟨Z958,(R Z4979 u100 100),Z958,Z958⟩,⟨Z1825,(R (R Z5538 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u54 Z2726 54),Z6821,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z297,Z4272,Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z5227 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5661 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6959,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1373,(R Z5327 u93 93),Z1373,Z1373⟩,⟨Z2226,(R Z5812 u117 117),Z2226,Z2226⟩,⟨Z3449,(R Z7178 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z704,Z4631,Z704,Z704⟩,⟨(R Z1655 u128 128),(R Z5420 u93 93),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2484,(R Z6729 u116 116),Z2484,Z2484⟩,⟨Z3691,(R Z7400 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5006,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,(R (R Z5568 u93 93) u117 117),Z1899,Z1899⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6860,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5249 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2083,(R (R Z5689 u100 100) u117 117),Z2083,Z2083⟩,⟨(R u127 Z3255 127),(R Z7020 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z535,(R Z4478 u100 100),Z535,Z535⟩,⟨(R u84 Z1425 84),Z5346,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5855,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z7213 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z811,Z4688,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5449 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R (R Z7444 u16 16) u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5034,Z1077,Z1077⟩,⟨Z1951,Z5600,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4353 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5271,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨Z3337,(R Z7071 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z632,Z4524,Z632,Z632⟩,⟨(R u126 Z1544 126),Z5368,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),(R Z6130 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,Z7273,Z3591,Z3591⟩⟩,⟨⟨Z873,Z4935,Z873,Z873⟩,⟨Z1755,(R Z5484 u117 117),Z1755,Z1755⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,⟨Z3793,(R (R Z7472 u16 16) u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7591 u28 28),(R u65 Z19 65)⟩,⟨Z932,(R Z4962 u117 117),Z932,Z932⟩,⟨Z1803,(R (R Z5522 u93 93) u100 100),Z1803,Z1803⟩,⟨(R Z2663 u116 116),(R Z6808 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,Z4255,Z270,Z270⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6921,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4396 u93 93),Z440,Z440⟩,⟨Z1338,(R Z5313 u93 93),Z1338,Z1338⟩,⟨(R Z2210 u44 44),(R Z5784 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z7146,Z3425,Z3425⟩⟩,⟨⟨Z689,Z4598,Z689,Z689⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5397,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2433 127),(R Z6622 u116 116),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3644,Z7334,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4059,(R Z7651 u28 28),Z35⟩,⟨(R u84 Z999 84),Z4984,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,(R (R Z5547 u93 93) u117 117),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6832,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4279,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R (R Z5668 u100 100) u117 117),Z2048,Z2048⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z487 u76 76),Z4440,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1379,(R Z5332 u93 93),Z1379,Z1379⟩,⟨(R u108 Z2271 108),Z5821,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3456,(R Z7191 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5424 u93 93),Z1659,Z1659⟩,⟨(R u108 Z2491 108),Z6735,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3708,(R Z7416 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R (R Z7761 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1038,Z5013,Z1038,Z1038⟩,⟨(R Z1920 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6864,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z334,(R Z4315 u93 93),Z334,Z334⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5253 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2097 57),(R Z5700 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7041,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4486 u100 100),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1433,(R Z5352 u100 100),Z1433,Z1433⟩,⟨Z2323,Z5962,Z2323,Z2323⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z4703,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1714,Z5459,Z1714,Z1714⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3756,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4208 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u54 Z1086 54),Z5040,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1961,(R Z5604 u117 117),Z1961,Z1961⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z5281 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5743 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7075 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4547,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6194 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,(R Z7285 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R Z887 u20 20),(R Z4940 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u100 100),Z5494,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2623,(R Z6782 u16 16),Z2623,Z2623⟩,⟨Z3803,(R (R Z7481 u16 16) u116 116),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7502 u28 28),(R u1 Z5 1)⟩,⟨Z899,Z4947,Z899,Z899⟩,⟨Z1765,(R Z5504 u117 117),Z1765,Z1765⟩,⟨Z2638,(R Z6787 u16 16),Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4224,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5049,Z1103,Z1103⟩,⟨(R Z1974 u118 118),(R Z5613 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4374 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R Z5288 u117 117),Z1296,Z1296⟩,⟨(R u108 Z2173 108),Z5759,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4562,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1574,Z5382,Z1574,Z1574⟩,⟨Z2402,Z6354,Z2402,Z2402⟩,⟨Z3614,(R Z7299 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,Z7598,(R u65 Z24 65)⟩,⟨(R Z942 u20 20),(R Z4969 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u100 100),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6813,Z2680,Z2680⟩⟩,⟨⟨Z289,Z4262,Z289,Z289⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R (R Z6936 u16 16) u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z4407 u93 93) u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1363 u28 28),Z5318,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2217 108),Z5796,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3437,Z7155,Z3437,Z3437⟩⟩,⟨⟨Z695,Z4614,Z695,Z695⟩,⟨Z1637,(R Z5404 u117 117),Z1637,Z1637⟩,⟨(R Z2449 u79 79),Z6717,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3656,(R Z7356 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R (R Z7695 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z4993 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,(R Z5557 u93 93),Z1873,Z1873⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4291,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5238,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2059 120),(R Z5675 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u108 Z3107 108),Z6981,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z492 u76 76),Z4462,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1389,(R Z5338 u93 93),Z1389,Z1389⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5833 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3498,(R Z7196 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z800,Z4667,Z800,Z800⟩,⟨Z1680,(R Z5431 u100 100),Z1680,Z1680⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3718,(R Z7427 u16 16),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,Z7800,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z5019,Z1050,Z1050⟩,⟨Z1925,(R Z5589 u100 100),Z1925,Z1925⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6875,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4334,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5260,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4497 u100 100) u117 117),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5358 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z6030,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R Z5469 u117 117),Z1734,Z1734⟩,⟨(R u54 Z2579 54),Z6763,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3762,(R Z7462 u16 16),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7567,(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z4953,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1779,(R Z5513 u93 93),Z1779,Z1779⟩,⟨Z2656,(R Z6792 u16 16),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4235,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5196 u100 100),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z6902 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4379 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨Z3384,Z7109,Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4575 u117 117),Z680,Z680⟩,⟨(R u127 Z1586 127),(R Z5386 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2412,Z6398,Z2412,Z2412⟩,⟨Z3619,Z7308,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3911,Z7636,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z4974 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1821,(R Z5535 u93 93),Z1821,Z1821⟩,⟨(R (R Z2692 u20 20) u56 56),Z6818,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z294,(R Z4267 u100 100),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5218 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5655 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6943 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,(R Z4415 u93 93),Z472,Z472⟩,⟨Z1369,Z5322,Z1369,Z1369⟩,⟨(R u108 Z2222 108),Z5805,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3445,(R Z7165 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z701,Z4627,Z701,Z701⟩,⟨Z1646,(R Z5413 u117 117),Z1646,Z1646⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6721 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3666,(R Z7381 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R Z7741 u28 28),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4998 u100 100) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1894,(R Z5564 u93 93),Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6856,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4296,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5243 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2072 120),(R (R Z5683 u100 100) u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3209 126),(R Z6996 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4472 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1393,Z5343,Z1393,Z1393⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3505,(R Z7201 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4676,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5446 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),(R Z6746 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z7437 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z7824,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5029,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u54 Z1934 54),(R Z5593 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z5264 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z5728 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z7068 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z620,Z4515,Z620,Z620⟩,⟨(R u126 Z1539 126),Z5365,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2377 126),Z6114,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3575,Z7267,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5481,Z1743,Z1743⟩,⟨(R (R Z2608 u116 116) u118 118),Z6770,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3784,(R Z7468 u16 16),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨Z910,Z4959,Z910,Z910⟩,⟨Z1789,(R (R Z5517 u93 93) u117 117),Z1789,Z1789⟩,⟨(R Z2660 u116 116),Z6799,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z267,Z4247,Z267,Z267⟩,⟨(R Z1127 u118 118),Z5200,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6917 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4387 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5303 u117 117),Z1328,Z1328⟩,⟨Z2207,(R Z5775 u117 117),Z2207,Z2207⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z684,Z4591,Z684,Z684⟩,⟨Z1606,Z5392,Z1606,Z1606⟩,⟨Z2428,(R Z6542 u28 28),Z2428,Z2428⟩,⟨Z3635,Z7323,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R Z7645 u28 28),(R u65 Z32 65)⟩,⟨Z969,Z4980,Z969,Z969⟩,⟨Z1828,(R Z5540 u93 93),Z1828,Z1828⟩,⟨(R u54 Z2729 54),Z6822,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z298,Z4274,Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5228 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z5664 u100 100),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z6961 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,Z4431,Z484,Z484⟩,⟨Z1375,(R (R Z5328 u93 93) u100 100),Z1375,Z1375⟩,⟨Z2233,Z5817,Z2233,Z2233⟩,⟨Z3451,(R Z7188 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R Z4636 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u128 128),(R Z5421 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2485 108),Z6731,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3696,(R Z7402 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R (R Z7752 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5007,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,(R Z5570 u93 93),Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z6861 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5250 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2086 57),(R (R Z5694 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3256 127),(R Z7025 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4480 u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1427,Z5347,Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z4695 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3752,(R (R Z7445 u16 16) u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R Z4205 u100 100),Z141,Z141⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨Z1954,Z5601,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4354 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5273 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5738,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R (R Z7072 u16 16) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4532,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5369 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),Z6138,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3593,Z7275,Z3593,Z3593⟩⟩,⟨⟨Z882,Z4937,Z882,Z882⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨Z2617,(R Z6779 u16 16),Z2617,Z2617⟩,⟨Z3795,(R Z7476 u16 16),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7592 u28 28),(R u65 Z20 65)⟩,⟨Z935,Z4964,Z935,Z935⟩,⟨Z1805,(R (R Z5523 u93 93) u100 100),Z1805,Z1805⟩,⟨(R Z2664 u116 116),Z6809,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z271,Z4256,Z271,Z271⟩,⟨(R u7 Z1135 7),(R Z5204 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4399 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1339,Z5314,Z1339,Z1339⟩,⟨(R Z2212 u44 44),Z5789,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩,⟨⟨Z690,Z4600,Z690,Z690⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5398,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u127 Z2435 127),(R Z6646 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3645,Z7336,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,Z7653,(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z4985,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,(R Z5549 u93 93),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6840 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4282,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5233 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5670 u100 100),Z2052,Z2052⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6973,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4443,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,(R Z5333 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2274 108),(R Z5824 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3458,(R (R Z7192 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4652,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5425 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2493 108),Z6736,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3710,(R Z7417 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R (R Z7766 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1041,Z5014,Z1041,Z1041⟩,⟨(R Z1921 u117 117),(R Z5579 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 Z2868 127),Z6866,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4316 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z5254 u100 100) u117 117),Z1222,Z1222⟩,⟨Z2105,(R (R Z5703 u100 100) u117 117),Z2105,Z2105⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7044,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4490 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1435 84),(R Z5353 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2325,(R Z5990 u28 28),Z2325,Z2325⟩,⟨Z3550,(R Z7236 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,(R Z5460 u117 117),Z1723,Z1723⟩,⟨(R u54 Z2567 54),Z6757,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3757,(R (R Z7452 u16 16) u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4210,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z386,Z4364,Z386,Z386⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5745,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R Z7076 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨Z1554,Z5376,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6202,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R Z7293 u16 16),Z3609,Z3609⟩⟩,⟨⟨(R Z888 u20 20),Z4942,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5495 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,(R (R Z6783 u16 16) u28 28),Z2632,Z2632⟩,⟨Z3806,(R (R Z7486 u16 16) u116 116),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R Z7510 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4948 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R (R Z5509 u93 93) u100 100),Z1767,Z1767⟩,⟨Z2651,(R Z6788 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4228,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5052 u117 117),Z1107,Z1107⟩,⟨(R Z1975 u118 118),Z5615,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4375 u93 93) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5290,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5761,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,Z7095,Z3376,Z3376⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4567,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5383,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2403,Z6358,Z2403,Z2403⟩,⟨Z3615,(R Z7300 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,Z7599,(R u65 Z25 65)⟩,⟨Z943,(R Z4971 u93 93),Z943,Z943⟩,⟨(R Z1816 u100 100),(R (R Z5530 u93 93) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6815,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z290,Z4263,Z290,Z290⟩,⟨(R u7 Z1145 7),Z5213,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5648 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6938 u16 16),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4408 u93 93) u117 117),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1364 u28 28),Z5319,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2219 108),(R Z5798 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3439,(R Z7156 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z696,Z4616,Z696,Z696⟩,⟨Z1638,Z5406,Z1638,Z1638⟩,⟨Z2454,Z6718,Z2454,Z2454⟩,⟨Z3661,(R Z7357 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z4995 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R Z5559 u93 93),Z1879,Z1879⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6847 u28 28),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4292,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5239,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2064 120),(R (R Z5676 u100 100) u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6983,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4463,Z493,Z493⟩,⟨Z1390,(R Z5340 u100 100),Z1390,Z1390⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5838,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3500,(R Z7197 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z804,Z4668,Z804,Z804⟩,⟨(R u65 Z1689 65),Z5432,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6742,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,(R Z7431 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R Z7801 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z5021,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1927 54),(R Z5590 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6876 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4335,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5261,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2121 121),Z5720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z4499 u100 100) u117 117),Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5359 u100 100) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6046,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,(R (R Z7255 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R Z4925 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5473,Z1735,Z1735⟩,⟨(R Z2584 u58 58),(R Z6764 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,(R Z7463 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R Z4954 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1782,(R Z5514 u93 93),Z1782,Z1782⟩,⟨Z2657,Z6793,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4236,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),Z5197,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5621 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6903,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4382 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2200,Z5768,Z2200,Z2200⟩,⟨Z3385,Z7119,Z3385,Z3385⟩⟩,⟨⟨Z681,(R Z4576 u117 117),Z681,Z681⟩,⟨(R u127 Z1588 127),Z5388,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2425 u63 63),(R Z6410 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3620,Z7309,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3939,Z7637,(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R Z4975 u93 93) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,(R Z5536 u93 93),Z1822,Z1822⟩,⟨(R u54 Z2723 54),(R Z6819 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z295,(R Z4268 u100 100),Z295,Z295⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z5657 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6944 u16 16) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z473,(R Z4416 u93 93),Z473,Z473⟩,⟨Z1370,(R Z5323 u117 117),Z1370,Z1370⟩,⟨(R u108 Z2223 108),(R Z5807 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3446,(R Z7170 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨Z1649,(R Z5418 u93 93),Z1649,Z1649⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6722,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3670,Z7383,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R (R Z7746 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5000 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1897,(R Z5566 u93 93),Z1897,Z1897⟩,⟨(R (R Z2849 u56 56) u63 63),Z6857,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4297 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5247 u100 100),Z1210,Z1210⟩,⟨(R u120 Z2076 120),(R Z5685 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4474 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨Z2308,(R Z5848 u117 117),Z2308,Z2308⟩,⟨Z3506,Z7203,Z3506,Z3506⟩⟩,⟨⟨(R Z808 u79 79),(R Z4680 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5447 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6747,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7441 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u93 93),(R Z7825 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5030,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1937,(R (R Z5594 u100 100) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4351,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7069 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4518,Z621,Z621⟩,⟨(R u126 Z1541 126),Z5366,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),Z6122,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3578,(R Z7270 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5482,Z1744,Z1744⟩,⟨(R Z2611 u118 118),Z6772,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3787,(R Z7469 u16 16),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨Z915,Z4960,Z915,Z915⟩,⟨Z1790,(R Z5519 u93 93),Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6806,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨(R Z1128 u118 118),Z5201,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5628 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6918,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4391 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨Z2208,Z5777,Z2208,Z2208⟩,⟨Z3422,(R (R Z7135 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z686,Z4594,Z686,Z686⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5393 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2429,(R (R Z6562 u28 28) u116 116),Z2429,Z2429⟩,⟨Z3641,Z7332,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R Z7646 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z4981,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,(R Z5543 u93 93),Z1830,Z1830⟩,⟨Z2735,(R Z6827 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z4275,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5229 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z5666 u100 100),Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z6962,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z485,Z4435,Z485,Z485⟩,⟨Z1376,(R Z5330 u93 93),Z1376,Z1376⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,⟨Z3452,(R Z7189 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4643,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),(R Z5422 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2487 108),Z6732,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3703,(R (R Z7409 u16 16) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z5008 u117 117),Z1023,Z1023⟩,⟨Z1908,(R (R Z5573 u93 93) u117 117),Z1908,Z1908⟩,⟨(R u120 Z2858 120),Z6862,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z5251 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z5696 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z7037,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4482 u100 100),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1429 84),(R Z5348 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,Z7218,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z4696 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5457,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,(R (R Z7446 u16 16) u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4206 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨Z1955,Z5602,Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4355 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),Z5275,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5739 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7073 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4535,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1546 126),Z5371,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6142,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R Z7276 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z884,(R Z4938 u93 93),Z884,Z884⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨Z2619,(R Z6780 u16 16),Z2619,Z2619⟩,⟨Z3799,(R (R Z7477 u16 16) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4966 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,(R (R Z5524 u93 93) u100 100),Z1808,Z1808⟩,⟨Z2668,Z6810,Z2668,Z2668⟩⟩,⟨⟨Z286,(R Z4258 u93 93),Z286,Z286⟩,⟨(R u7 Z1137 7),Z5206,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5639 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6932 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,(R Z4400 u93 93),Z446,Z446⟩,⟨Z1340,(R Z5315 u100 100),Z1340,Z1340⟩,⟨(R Z2213 u44 44),Z5790,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,(R Z7150 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z691,Z4602,Z691,Z691⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5399 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2439 127),(R Z6682 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,Z7654,(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R Z4987 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1839 u44 44),(R Z5552 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6841 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4283,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5235 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R Z5672 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6975,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4451,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1386,(R Z5334 u93 93),Z1386,Z1386⟩,⟨(R u108 Z2280 108),Z5826,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3488,(R Z7193 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),Z4654,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5426 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,(R Z6738 u28 28),Z2495,Z2495⟩,⟨Z3713,(R Z7420 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R Z7767 u28 28),(R u65 Z70 65)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨(R Z1922 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u127 Z2869 127),(R Z6867 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4322 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R Z5256 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2112 121),Z5710,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7046,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R Z4492 u100 100),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),(R Z5355 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z5998,Z2332,Z2332⟩,⟨Z3563,(R Z7246 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R Z4715 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5465,Z1724,Z1724⟩,⟨(R u54 Z2572 54),Z6758,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3758,(R Z7454 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4212,Z194,Z194⟩,⟨(R u54 Z1089 54),(R Z5043 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1968,Z5609,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4370 u93 93),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2164 108),(R Z5748 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3359,(R Z7079 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z657,Z4555,Z657,Z657⟩,⟨Z1555,Z5377,Z1555,Z1555⟩,⟨(R u126 Z2394 126),(R Z6318 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,(R Z7295 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z892 84),Z4944,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),Z5497,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2634,(R Z6784 u16 16),Z2634,Z2634⟩,⟨Z3817,(R (R Z7488 u16 16) u116 116),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R Z7520 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z4950,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1768,(R Z5510 u93 93),Z1768,Z1768⟩,⟨Z2652,(R Z6790 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4229,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,Z5193,Z1113,Z1113⟩,⟨(R Z1976 u118 118),Z5617,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6899 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4376 u93 93) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5292,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z5762,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4570,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5384,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,Z6374,Z2405,Z2405⟩,⟨Z3616,(R Z7301 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7633 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z4972 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,(R Z5532 u93 93),Z1817,Z1817⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6816 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z292,Z4264,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z5653 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z6939 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4413 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1365 u28 28),Z5320,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2220 108),Z5802,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3441,Z7158,Z3441,Z3441⟩⟩,⟨⟨Z699,Z4623,Z699,Z699⟩,⟨Z1640,(R Z5408 u117 117),Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6719,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3663,(R (R Z7360 u28 28) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4074 u100 100),(R Z7734 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z4996 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1882,(R Z5560 u93 93),Z1882,Z1882⟩,⟨Z2825,Z6849,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4294,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5241,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),(R Z5680 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3205 126),(R Z6990 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4464,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1391,Z5341,Z1391,Z1391⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5839 u117 117),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3501,(R Z7199 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4674,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5439 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3722,(R (R Z7432 u16 16) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,Z7809,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5023,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R Z5591 u100 100),Z1928,Z1928⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6881 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),Z5262,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),(R Z5721 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z7057,Z3321,Z3321⟩⟩,⟨⟨Z603,(R Z4506 u100 100),Z603,Z603⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5361 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z6054,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3572,(R Z7256 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨Z2596,Z6766,Z2596,Z2596⟩,⟨Z3764,(R Z7465 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7569,(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z4956,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1787,(R Z5515 u93 93),Z1787,Z1787⟩,⟨Z2658,Z6794,Z2658,Z2658⟩⟩,⟨⟨Z247,(R Z4237 u117 117),Z247,Z247⟩,⟨(R Z1125 u118 118),Z5198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z5625,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6905,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5299 u117 117),Z1325,Z1325⟩,⟨Z2204,(R Z5770 u117 117),Z2204,Z2204⟩,⟨Z3386,(R Z7129 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z682,Z4583,Z682,Z682⟩,⟨(R u127 Z1597 127),Z5390,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2426 u63 63),Z6450,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3621,Z7320,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,(R Z7641 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R Z4977 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,(R Z5537 u93 93),Z1824,Z1824⟩,⟨(R u54 Z2725 54),Z6820,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z296,Z4271,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5224 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R (R Z5659 u100 100) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6957 u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z476,(R Z4422 u100 100),Z476,Z476⟩,⟨Z1372,Z5325,Z1372,Z1372⟩,⟨(R u108 Z2224 108),Z5809,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3447,Z7176,Z3447,Z3447⟩⟩,⟨⟨Z703,Z4630,Z703,Z703⟩,⟨(R Z1654 u128 128),(R (R Z5419 u93 93) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 Z2481 108),Z6724,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3689,(R Z7399 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5004,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1898,(R Z5567 u93 93),Z1898,Z1898⟩,⟨(R (R Z2850 u56 56) u63 63),Z6858,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4298 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5248 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2078 u100 100),(R Z5687 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z3254 127),(R Z7000 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z519,(R Z4476 u100 100),Z519,Z519⟩,⟨(R u84 Z1422 84),Z5345,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z5853 u117 117),Z2310,Z2310⟩,⟨Z3519,Z7204,Z3519,Z3519⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4687,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5448 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6749 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R (R Z7442 u16 16) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),(R Z7835 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5031,Z1076,Z1076⟩,⟨(R u54 Z1940 54),Z5599,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2941 57),(R Z6886 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2131,Z5732,Z2131,Z2131⟩,⟨Z3333,(R Z7070 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z625,Z4523,Z625,Z625⟩,⟨(R u126 Z1542 126),Z5367,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),Z6126,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,Z7272,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨Z1746,Z5483,Z1746,Z1746⟩,⟨(R (R Z2612 u116 116) u118 118),Z6773,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3789,(R Z7471 u16 16),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨Z917,Z4961,Z917,Z917⟩,⟨Z1791,(R (R Z5521 u93 93) u100 100),Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6807,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4254,Z269,Z269⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5630,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4395 u93 93),Z436,Z436⟩,⟨Z1337,(R Z5308 u117 117),Z1337,Z1337⟩,⟨Z2209,Z5781,Z2209,Z2209⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩,⟨⟨Z687,Z4595,Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5395,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2430 127),Z6602,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3642,(R Z7333 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4058,(R (R Z7650 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z4983,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R Z5544 u93 93),Z1831,Z1831⟩,⟨(R Z2745 u61 61),Z6830,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4276,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5230 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z5667 u100 100),Z2041,Z2041⟩,⟨(R u121 Z3060 121),Z6971,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,Z4439,Z486,Z486⟩,⟨Z1378,(R Z5331 u93 93),Z1378,Z1378⟩,⟨(R u108 Z2269 108),(R Z5819 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3454,(R Z7190 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u128 128),(R Z5423 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2489,(R Z6733 u16 16),Z2489,Z2489⟩,⟨Z3707,(R (R Z7413 u16 16) u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R (R Z7757 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨Z1919,(R Z5575 u93 93),Z1919,Z1919⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6863,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4308,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1220 84),(R Z5252 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7038 u16 16),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4484 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1431 84),Z5350,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5958,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4702,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6755,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,(R (R Z7447 u16 16) u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4207 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u54 Z1083 54),(R Z5038 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1959,Z5603,Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6890,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4356 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5741,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,(R Z7074 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z650 u93 93),(R Z4540 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1547 u93 93),Z5374,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 Z2390 126),(R Z6162 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3595,Z7280,Z3595,Z3595⟩⟩,⟨⟨(R Z885 u20 20),Z4939,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,(R Z5490 u117 117),Z1758,Z1758⟩,⟨Z2620,(R Z6781 u16 16),Z2620,Z2620⟩,⟨Z3800,(R Z7480 u16 16),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R Z7595 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z4967 u93 93) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u100 100),(R (R Z5525 u93 93) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6811,Z2669,Z2669⟩⟩,⟨⟨Z287,(R Z4259 u93 93),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5210 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z6934 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4403 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R Z2214 u44 44),Z5791,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3433,Z7152,Z3433,Z3433⟩⟩,⟨⟨Z692,Z4604,Z692,Z692⟩,⟨Z1633,Z5401,Z1633,Z1633⟩,⟨(R u127 Z2441 127),Z6713,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3649,Z7342,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4067 u93 93),(R Z7671 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z4989,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1842 u44 44),(R Z5553 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6842 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4284,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5236,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),(R Z5673 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6976,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4452,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1387,(R Z5335 u93 93),Z1387,Z1387⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5828 u117 117),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3489,(R Z7194 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z798,(R Z4660 u117 117),Z798,Z798⟩,⟨(R u1 Z1672 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2498 108),Z6739,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3715,(R (R Z7421 u16 16) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R (R Z7768 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5587 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2914 120),Z6868,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5258,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),Z5711,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7051 u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R Z4494 u100 100),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1443 u76 76),(R Z5356 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2336,Z6002,Z2336,Z2336⟩,⟨Z3564,(R Z7249 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5467,Z1726,Z1726⟩,⟨(R u54 Z2573 54),Z6759,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3759,(R (R Z7459 u16 16) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1092 54),Z5045,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1971 u118 118),Z5610,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),Z5286,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2166 108),Z5753,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3372,(R (R Z7080 u16 16) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4558,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1556,(R Z5378 u117 117),Z1556,Z1556⟩,⟨Z2396,(R (R Z6342 u16 16) u116 116),Z2396,Z2396⟩,⟨Z3611,(R Z7296 u16 16),Z3611,Z3611⟩⟩,⟨⟨(R u84 Z894 84),Z4945,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z5499 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2635,(R Z6785 u16 16),Z2635,Z2635⟩,⟨Z3818,(R Z7491 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33464 ok33464)
