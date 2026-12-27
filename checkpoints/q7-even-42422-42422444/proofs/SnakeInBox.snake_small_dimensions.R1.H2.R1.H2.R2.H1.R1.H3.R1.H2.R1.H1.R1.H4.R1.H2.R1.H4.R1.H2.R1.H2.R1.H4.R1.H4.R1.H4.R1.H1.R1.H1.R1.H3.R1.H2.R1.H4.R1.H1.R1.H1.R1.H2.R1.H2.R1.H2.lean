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
private def s28521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828891043889196) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 9150620974244193681436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1116998268758081600) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 6125012663782550487052) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 105557411708939) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8265123224305089069100) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 9150611998930776129622) (lf 15101206733) (lf 15101206733)) (node (lf 3449251) (lf 8191237155624174780436) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 116555346771979) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8486511179185817124916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 134703462809670) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 855785095410728998) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651873428) (lf 8412526031313100505116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13356277955) (lf 954875276826345530) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 7305658325498614562824) (lf 125909316706469) (lf 125909316706469)) (lf 3391851))) (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 1138823) (lf 1138823)) (node (lf 12416491657) (lf 7822239236948668891180) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 1008926169741606984) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 101164465848332) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 9329000506) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 7527091336166825705524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 9150621011627589025888) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 7010510428015306260502) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1008926169741606923) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 100062672142390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 5534689829625983565832) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 909828291207708714) (lf 3227975) (lf 3227975))) (node (node (lf 532509) (lf 1008892084880883740) (lf 532509) (lf 532509)) (node (lf 97926681115941660810297348) (lf 1117012562409111610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 963869282075574283) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 7822284272944942678060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989720716) (lf 8486466156383682871372) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023639) (lf 7305586274501646270484) (lf 2023639) (lf 2023639))) (node (node (lf 1433745) (lf 105562445267008) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 7896071253637961613364) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 134702523645972) (lf 14295802005) (lf 14295802005)) (node (lf 3178785) (lf 7674737329858134196246) (lf 3178785) (lf 3178785))) (node (node (lf 118209782145171) (lf 1117015860944044043) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8412670160794827784246) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 6051207670890045292552) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277139) (lf 891809490222497840) (lf 3277139) (lf 3277139))) (node (node (lf 11476967587) (lf 981870486714122268) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1026926274868215872) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843598295112) (lf 882780300735184904) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 819740903416971292))) (node (node (node (lf 1105927) (lf 100064886734902) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 7822338316140471222316) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 8486484175180238897236) (lf 13893198023) (lf 13893198023)) (node (lf 16577847519) (lf 6493992585651732906004) (lf 16577847519) (lf 16577847519))) (node (node (lf 401425) (lf 136348502523976) (lf 401425) (lf 401425)) (node (lf 169328347856932) (lf 8486421107193269551156) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650887) (lf 1103489672657010736) (lf 16577650887) (lf 16577650887)) (node (lf 3178801) (lf 891797395594592282) (lf 3178801) (lf 3178801))) (node (node (lf 119857237680266) (lf 774704902646890524) (lf 119857237680266) (lf 119857237680266)) (node (lf 105565935550638) (lf 1116992771199942710) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 7010456377123196321800) (lf 1859683) (lf 1859683)) (node (lf 3162463) (lf 891820485338775620) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 8043744292016778559552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627121710) (lf 6124985642184786214924) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 1008892084880637959)))) (node (node (node (node (lf 548869) (lf 963864887317676076) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 810742495758942252) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 1026932871938015304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 7305604284502109274124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 9328721978) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211529) (lf 891794097059708948) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1026919678201331764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 5460866824533992112136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244351) (lf 936849888703545382) (lf 3244351) (lf 3244351))) (node (node (lf 253979) (lf 7084369465202851627036) (lf 253979) (lf 253979)) (node (lf 13624729795) (lf 1035940071326974010) (lf 13624729795) (lf 13624729795)) (node (lf 134155788124324) (lf 747672311913824264) (lf 134155788124324) (lf 134155788124324)) (lf 3285391))) (node (node (node (lf 1204363) (lf 864790093561856052) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 819749697295401004) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448781) (lf 1026943867054456904) (lf 5436448781) (lf 5436448781)) (node (lf 2023543) (lf 882782499758440460) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 105557948629003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450159) (lf 8486322028001467220020) (lf 1450159) (lf 1450159)) (node (lf 8043744303020015894674) (lf 1117018059967381604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 1035947767908483083) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 6272559592575707807752) (lf 15101304989) (lf 15101304989)) (node (lf 3457353) (lf 855777394668585002) (lf 3457353) (lf 3457353))) (node (node (lf 532497) (lf 864776895194464284) (lf 532497) (lf 532497)) (node (lf 125908377247941) (lf 1117015860944044090) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 909828288926007304) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1008905281637974068) (lf 4630683653) (lf 4630683653)) (node (lf 94569476931722) (lf 8412580083304722071596) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 9150566957436944203852) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 6051225691885624573972) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 112159514787912) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 8486367063997741006900) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907527) (lf 134702523662358) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326241) (lf 8191264178321450680342) (lf 3326241) (lf 3326241))) (node (node (lf 117659959222406) (lf 1035953267949748324) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685058205) (lf 8486466144289054965814) (lf 12685058205) (lf 12685058205)) (node (lf 15101321423) (lf 828744803935240200) (lf 15101321423) (lf 15101321423)) (node (lf 3490133) (lf 891820490707484740) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 85769021095964) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7896125303430559924288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181262891) (lf 8191246156226359771144) (lf 7181262891) (lf 7181262891)) (lf 864776899690758172))) (node (node (node (lf 581639) (lf 954863182198259723) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 8412634126500250615852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 8486529211176512684116) (lf 16040714439) (lf 16040714439)) (node (lf 16510730462) (lf 7453250299084138692628) (lf 16510730462) (lf 16510730462))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 8412670159695316156468) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 16443179112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309873) (lf 765702103586127908) (lf 3309873) (lf 3309873))) (node (node (lf 1946378261) (lf 8264916049926136627228) (lf 1946378261) (lf 1946378261)) (node (lf 106115691421881) (lf 981890277923356730) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181459523) (lf 8191047997842755108872) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 936857581124190278) (lf 3318163) (lf 3318163))) (node (node (lf 15369347237) (lf 8265123215508996046876) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8265123235300205346880) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023)) (lf 1035913683047514123)))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 8043591158634331406380) (lf 11879637157) (lf 11879637157)) (node (lf 120410416439491) (lf 1026937269984591944) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007219) (lf 7010510422517748121612) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 117653516009483) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1026940568922259546) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 999880488116797460) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1008923970718318603) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1116991671688314932) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 7305766428382346068006) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 116555346772026) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7010528434717234380808) (lf 57731273252903) (lf 57731273252903)) (lf 3359091))) (node (node (node (lf 1597587) (lf 98960878764043) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 981879282807029804) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 125351439925320) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 891789699013197836) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 963875882433953856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450157) (lf 963869282075623476) (lf 1450157) (lf 1450157)) (node (lf 1531270608053633044) (lf 134702523547656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 101165136936982) (lf 3195163) (lf 3195163))) (node (node (lf 954862087519248530) (lf 1117012563684425818) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622837) (lf 1026920777310076982) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 7231790284410349322248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260747) (lf 909820590197129258) (lf 3260747) (lf 3260747))) (node (node (lf 10625756967207314882576) (lf 8043645193033766928412) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1026937276964839618) (lf 126450951569466) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1035926879402246196) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1026932872340865100) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 7010456383720266088468) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 119855827861576) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 1008905279020531764) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 134700241584150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211559) (lf 7010510430214329516058) (lf 3211559) (lf 3211559))) (node (node (lf 172041) (lf 126450951569419) (lf 172041) (lf 172041)) (node (lf 35738356244535) (lf 981884781439172662) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973774) (lf 7453160220494521352200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424599) (lf 108864000032838) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 8486421113790339317824) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 909801898499457032) (lf 876645) (lf 876645)) (lf 954848891969896476))) (node (node (node (lf 1630343) (lf 1026920777309929483) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1117009263874359380) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255903944894) (lf 909828289731313684) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14027202705) (lf 1117004867103031372) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1103492972534120516) (lf 16711950549) (lf 16711950549)) (node (lf 3506485) (lf 7674728330355460833316) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 6715425576528734748700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624304824) (lf 112155286896698) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 125906229502117) (lf 8412724189696705167388) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023300) (lf 8412724209487914467392) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911023) (lf 7674512144379207122956) (lf 16040911023) (lf 16040911023)) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 94565113888775) (lf 1138821) (lf 1138821)) (node (lf 11879637129) (lf 810742498040643628) (lf 11879637129) (lf 11879637129)) (node (lf 981896882577490058) (lf 1008923970718318664) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 126452897726522) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1117012562409242714) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 6272631657866327261206) (lf 3326221) (lf 3326221))) (node (node (lf 3556941829) (lf 1035945568885194763) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 981884780365168694) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 7231754255613330292744) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178821) (lf 936839988938145830) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 85766739279900) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1008926169741606970) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 8191120055436793167880) (lf 131407143526599) (lf 131407143526599)) (lf 3539315))) (node (node (node (lf 872488965) (lf 954862086109429812) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 94565114003500) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 8265096220299510841420) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 6124994653782087483412) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 1026926277217255488) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 98963160514612) (lf 12953460881) (lf 12953460881)) (node (lf 14295916693) (lf 1103463281961631756) (lf 14295916693) (lf 14295916693)) (node (lf 3375389) (lf 7674728322658879438870) (lf 3375389) (lf 3375389))) (node (node (lf 3691241495) (lf 1035951066443415563) (lf 3691241495) (lf 3691241495)) (node (lf 1414164371814629418) (lf 8412634131997808754742) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 8191020976244990836744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211601) (lf 7674728336952530599984) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 864776897476165660) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 954868679756546112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598311524) (lf 7305793433487435923464) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 810733703893778460))) (node (node (node (lf 13221601413) (lf 1116991671687872523) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1026915279751938092) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 1117004865827848268) (lf 14027448523) (lf 14027448523)) (node (lf 2007261) (lf 7674539170375017906196) (lf 2007261) (lf 2007261))) (node (node (lf 5435957261) (lf 125353386082376) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1116991671688036404) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 134701181108260) (lf 14430134423) (lf 14430134423)) (node (lf 3326247) (lf 8781415875692177211418) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 136347495776267) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 1026920777712959542) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321437) (lf 8781325793804024987656) (lf 15101321437) (lf 15101321437)) (node (lf 3440987) (lf 122058139566174) (lf 3440987) (lf 3440987))) (node (node (lf 10773132750418740527108) (lf 8265096193911231774748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575865442438) (lf 8265096213702441074752) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 827437) (lf 1071931485487693832) (lf 827437) (lf 827437)) (lf 963856087935844363))) (node (node (node (lf 79174032212100) (lf 100064618692662) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 8043744281021662281772) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 9150566962934502342742) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 855765300040679444) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 1008922873824018516) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 8412697181293080428596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644751572) (lf 1103512763743715396) (lf 16644751572) (lf 16644751572)) (node (lf 3424567) (lf 936838889426518052) (lf 3424567) (lf 3424567))) (node (node (lf 103914386137229) (lf 7527082315773431414812) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 125351037042746) (lf 1597507) (lf 1597507)) (node (lf 6778806309) (lf 6494001586253917896712) (lf 6778806309) (lf 6778806309)) (lf 3178857)) (node (node (lf 10846928735012479320070) (lf 8486529180390187106332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 5682272791614206427148) (lf 15973613744) (lf 15973613744)) (lf 94567328596012))))) (node (node (node (node (node (lf 90117) (lf 918828891312324652) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 1116978477548781596) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 954875276826345544) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 105562444922938) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 8412697176895033917484) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1035945569153761366) (lf 123709085556881) (lf 123709085556881)) (node (lf 3514795) (lf 882786897804951572) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 116557561544788) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1008905279691817012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 134704133898320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 882806693175001126) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651873420) (lf 8486313007608072929308) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624713411) (lf 981896874993221690) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370116) (lf 7453232278088559411208) (lf 134155788370116) (lf 134155788370116)) (lf 3457387))) (node (node (node (lf 1204359) (lf 819754091852234763) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 7896026213243641315372) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1026940568519524424) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 855760901994168332) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 136347495383051) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474381430800) (lf 7896026217641687826484) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 1117015860944126048) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283283) (lf 1008926172627337306) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 864791188845625398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 5682263782215928414216) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 101166479114282) (lf 3260743) (lf 3260743))) (node (node (lf 794653) (lf 1026906483658801180) (lf 794653) (lf 794653)) (node (lf 117111747289283) (lf 1026943867054456890) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 792708308187611144) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 981883683873701940) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 7896071249239915102252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 7674521155976508391444) (lf 2023607) (lf 2023607))) (node (node (lf 1695889) (lf 1116998268757737483) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 8043645206227906461748) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211553) (lf 8191246163922941165590) (lf 3211553) (lf 3211553))) (node (node (lf 100065692762246) (lf 1117015862219309152) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559213) (lf 8486457137089800208438) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 6124994647185017716744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 909823888732012592) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 1008892084880998428) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1035933474257174592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 8781532959386884407304) (lf 7449960523) (lf 7449960523)) (lf 85765799510027))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 7896125292435443646508) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9150566961834990714964) (lf 14966972619) (lf 14966972619)) (node (lf 16577847487) (lf 828753600833699860) (lf 16577847487) (lf 16577847487))) (node (node (lf 663569) (lf 136348770959432) (lf 663569) (lf 663569)) (node (lf 169328347856916) (lf 918833287144243252) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 1103490772168654896) (lf 14430036119) (lf 14430036119)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 981870491076804746) (lf 7527046286976412385308) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 105557948629050) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7305604282303086018568) (lf 6913040483) (lf 6913040483)) (node (lf 3211615) (lf 936856481612562500) (lf 3211615) (lf 3211615))) (node (node (lf 125906229436579) (lf 8043744272225569259548) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 8412679173491640680512) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493358686254) (lf 6272559594774731063308) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1008892087498440732)))) (node (node (node (node (lf 155659) (lf 963864887586111532) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 112157300195400) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 7453178237092054122508) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 112155286781963) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7674755343157132083220) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 981902372551442443) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 9150611980239078457396) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 5534653800828964536328) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309887) (lf 999900283486847014) (lf 3309887) (lf 3309887))) (node (node (lf 253975) (lf 819740898920677404) (lf 253975) (lf 253975)) (node (lf 14161600707) (lf 112157300195386) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 1335435) (lf 864790088797028363) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 9150404810258172526636) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082885) (lf 123152416637000) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 105562444988480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460911) (lf 819754095341912116) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1117019159479009382) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 792716004769005590) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283269) (lf 1035947770391609434) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 6493920521460625080328) (lf 14832804045) (lf 14832804045)) (node (lf 3162443) (lf 7305793452179133595690) (lf 3162443) (lf 3162443))) (node (node (lf 794641) (lf 7527136358968959959068) (lf 794641) (lf 794641)) (node (lf 117111747289221) (lf 1035953265466703930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 936849886690279432) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1008905281906409524) (lf 4630814725) (lf 4630814725)) (node (lf 95668988559498) (lf 8486367059599694495788) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 116557292929096) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 864790091615698996) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 936831192845123606) (lf 3195173) (lf 3195173))) (node (node (lf 188437) (lf 125353654567012) (lf 188437) (lf 188437)) (node (lf 12684992669) (lf 963870382929657910) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 7010438362724686807048) (lf 14967070935) (lf 14967070935)) (node (lf 3539285) (lf 107764488405060) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 1116978477548503068) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8043699256020504772672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 891787499989942280) (lf 61030076604459) (lf 61030076604459)) (lf 85770967253020))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 8486421102795223040044) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 1026937270387376212) (lf 16040845519) (lf 16040845519)) (node (lf 16510730430) (lf 7674611227969055965204) (lf 16510730430) (lf 16510730430))) (node (node (lf 14026940557) (lf 1035940071326973963) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 8486457135990288580660) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255893) (lf 1103489673596534846) (lf 15101255893) (lf 15101255893)) (node (lf 3375413) (lf 792723701350400036) (lf 3375413) (lf 3375413))) (node (node (lf 1946378253) (lf 8412490002516081475612) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389105) (lf 1008911876090232890) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 693629116385280008) (lf 15504023779) (lf 15504023779)) (node (lf 3342687) (lf 999907975907491910) (lf 3342687) (lf 3342687))) (node (node (lf 12148056197) (lf 8412697168098940895260) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095)) (lf 85771235967004)))) (node (node (node (node (lf 548899) (lf 1026915282369413164) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 8264952087519248678956) (lf 12416508069) (lf 12416508069)) (node (lf 8043708269824413548682) (lf 1035944469373550664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7453232280287582666764) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 119852807700491) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 9150612001129799385178) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 1071938082557460500) (lf 3195149) (lf 3195149))) (node (node (lf 3556941843) (lf 1026938371845161046) (lf 3556941843) (lf 3556941843)) (node (lf 105015642841239) (lf 100060390441014) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 6272523563778688778248) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440961) (lf 7453340380972290916390) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1008923970718318650) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7231889363602151653384) (lf 61029808136231) (lf 61029808136231)) (lf 3391859))) (node (node (node (lf 1597603) (lf 98965375221812) (lf 1597603) (lf 1597603)) (node (lf 25841543503907) (lf 1008900880973905964) (lf 25841543503907) (lf 25841543503907)) (node (lf 121510062301381) (lf 1117018059967332424) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 8191264172823892541452) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 981890277923356683) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 1008905279020417076) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 1103489669972656136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 7305766419586253045782) (lf 3244315) (lf 3244315))) (node (node (lf 954862087049461892) (lf 1026943869403299936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711688377) (lf 1035927976699035702) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 101166881767472) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 8265006121918684200988) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1117019159478976570) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498697) (lf 7305766411889671651336) (lf 57731273498697) (lf 57731273498697)) (lf 126452897726475))) (node (node (node (lf 13221568645) (lf 1035926879670681652) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 963864884029227052) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 25233924200) (lf 7231817312605183361044) (lf 25233924200) (lf 25233924200))) (node (node (lf 1140957193) (lf 119856096297032) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1026919677798449204) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248573974) (lf 1103473179177041956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227943) (lf 828755800259641370) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 126453166194790) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 8412724203990356328502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 1071965575314260038) (lf 3490135) (lf 3490135))) (node (node (lf 55528894275619) (lf 918820093004709916) (lf 55528894275619) (lf 55528894275619)) (node (lf 963883583311200390) (lf 918839884214009920) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 876621) (lf 936823496263729160) (lf 876621) (lf 876621)) (lf 954848888546885643))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 8265123247394833252438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 936849887495585812) (lf 3187075) (lf 3187075))) (node (node (lf 936845489248239752) (lf 963886874261880843) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759956) (lf 8412679166894570913844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983060) (lf 1103496271069052996) (lf 136354475983060) (lf 136354475983060)) (node (lf 3522869) (lf 882795693897973796) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 810733698726395932) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304816) (lf 116553870278714) (lf 106115624304816) (lf 106115624304816)) (node (lf 1035953273856082082) (lf 7305649318299359805448) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795)) (node (node (lf 125906229436549) (lf 8486511165991677591580) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532526851584983048) (lf 1008911876761583680) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040730801) (lf 8191020978444014092300) (lf 16040730801) (lf 16040730801)) (lf 810742500255236140)))) (node (node (node (node (lf 1204357) (lf 94567328989228) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 9150395803058917769260) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 1026938369496236104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 765688909446594572) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787525) (lf 126450682773515) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 9150620983040286703660) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 6493992586751244533782) (lf 3162383) (lf 3162383))) (node (node (lf 5704687637) (lf 1035945571368353878) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1008906378532044854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 7305541231908302716936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195205) (lf 828759099868315690) (lf 3195205) (lf 3195205))) (node (node (lf 6375858207) (lf 918820090991296540) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1026940568519524410) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 765686710423339016) (lf 131407143526567) (lf 131407143526567)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 954862082686615563) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 1116987273641410604) (lf 58827831861283) (lf 58827831861283)) (node (lf 936861435992506508) (lf 8412670172889455689804) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130775) (lf 6272568606372032331796) (lf 16712130775) (lf 16712130775))) (node (node (lf 81605370723245044590002182) (lf 1035933476472012864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581233) (lf 864790089333997620) (lf 1581233) (lf 1581233)) (node (lf 117112149942421) (lf 1103490769752735756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 8191237156723686408214) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 1035951068926492768) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629402) (lf 8486421108292781178934) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 666607518621007880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244369) (lf 882802290967740464) (lf 3244369) (lf 3244369))) (node (node (lf 3422871587) (lf 9150449837458353291292) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276964839556) (lf 963875879145504832) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621353597059760200) (lf 7453367386077380771848) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 810733698323546123))) (node (node (node (lf 11074183301) (lf 1116991672963498036) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1035922479140896812) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 9150548947436481200212) (lf 14027448519) (lf 14027448519)) (node (lf 2007229) (lf 8191048004439824875540) (lf 2007229) (lf 2007229))) (node (node (lf 139273) (lf 126452897726536) (lf 139273) (lf 139273)) (node (lf 12282388627) (lf 8043699249423435006004) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 1103512761596231716) (lf 14967038151) (lf 14967038151)) (node (lf 3162411) (lf 891813891624452122) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 136348770959466) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575607) (lf 9150611981338590085174) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 6125012661583527231496) (lf 15101321425) (lf 15101321425)) (node (lf 3473755) (lf 130854232637544) (lf 3473755) (lf 3473755))) (node (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 8412670166292385923136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 630829) (lf 5534689831825006821388) (lf 630829) (lf 630829)) (lf 981870489734168604))) (node (node (node (lf 1138699) (lf 100062672109579) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8412679162496524402732) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 8412724221582542372950) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 981883681927544884) (lf 1499191) (lf 1499191)) (node (lf 16644833494) (lf 1103492972668338246) (lf 16644833494) (lf 16644833494)) (node (lf 3522871) (lf 828755801064947750) (lf 3522871) (lf 3522871))) (node (node (lf 121506572181645) (lf 7822230220953321111580) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 126450682888250) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789)) (lf 3228009)) (node (node (lf 10847144907794593103878) (lf 1026906484061798428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 9150611986836148224064) (lf 50033081294923) (lf 50033081294923)) (node (lf 15973613744) (lf 6051207673089068548108) (lf 15973613744) (lf 15973613744)) (lf 864785695783780396))))) (node (node (node (node (node (lf 155653) (lf 954857688062918700) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 6715425585324827770924) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 963882476215304264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 9060286522) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 9150621006130030886998) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 7674737328758622568468) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 9150593965840568942644) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 134705073422430) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 810733701947621404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1008918473160097850) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370084) (lf 7674593206973476683784) (lf 134155788370084) (lf 134155788370084)) (lf 3162479))) (node (node (node (lf 1335431) (lf 98959939239947) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 8412535047308448284716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 119853881704520) (lf 5167996941) (lf 5167996941)) (node (lf 2007253) (lf 7305793435686459179020) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 136348770959418) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 8264961099116549947444) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1035953265735155812) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 6494019608349008805910) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 1026940568519524363) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 7305766430581369323562) (lf 3293511) (lf 3293511))) (node (node (lf 6509797393) (lf 85769020981276) (lf 6509797393) (lf 6509797393)) (node (lf 125907840311491) (lf 1035951066443415610) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 981883680853491723) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 8043645201829859950636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 8265123241897275113548) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 8191029990041315360788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 8265006135112823734324) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1103490770289606676) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 891795196571336726) (lf 3244321) (lf 3244321))) (node (node (lf 117657878806662) (lf 1035953267681312868) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559197) (lf 954863183674900534) (lf 12953559197) (lf 12953559197)) (node (lf 15101321435) (lf 6272568599774962565128) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 936845486496284720) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 1026906483658915868) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 105560230395968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181459531) (lf 7453376393276635529224) (lf 7181459531) (lf 7181459531)) (lf 85771235573788))) (node (node (node (lf 188423) (lf 100064618414134) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 8043699245025388494892) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 16577716415) (lf 747678908983590932) (lf 16577716415) (lf 16577716415))) (node (node (lf 5436219409) (lf 954875276826345483) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 9150503893848021368884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631495) (lf 134703329247300) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244337) (lf 7010510435711887654948) (lf 3244337) (lf 3244337))) (node (node (lf 119857170497674) (lf 7822194192156302082076) (lf 119857170497674) (lf 119857170497674)) (node (lf 4362592305) (lf 918839882200645690) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 7453178234893030866952) (lf 7181475939) (lf 7181475939)) (node (lf 3244383) (lf 999906876395864132) (lf 3244383) (lf 3244383))) (node (node (lf 12148121765) (lf 8412679153700431380508) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 8486466149786613104704) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 6493920523659648335884) (lf 1958119) (lf 1958119)) (lf 1008892084880637963)))) (node (node (node (node (lf 286731) (lf 981879286095626284) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1117004865827602504) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 738667311682322444) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 116553870163979) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 8486511174787770613804) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1008926170412744794) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 909808495569223700) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 981902375839809622) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1035926877456089140) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 101166210678822) (lf 3350935) (lf 3350935))) (node (node (lf 516127) (lf 8043600157037493141532) (lf 516127) (lf 516127)) (node (lf 15235342531) (lf 1117004865827602490) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 6494019600652427411464) (lf 61029942616135) (lf 61029942616135)) (lf 3342703))) (node (node (node (lf 1597579) (lf 864790093830291508) (lf 1597579) (lf 1597579)) (node (lf 101166882275464) (lf 94562832302124) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510062301387) (lf 1117015860944044104) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147479) (lf 7674737324360576057356) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 954868683179196480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 864790088797077556) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 1103463281693196296) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293463) (lf 882806692101259286) (lf 3293463) (lf 3293463))) (node (node (lf 810733704834072708) (lf 119856096428122) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 954863182198407222) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 8191246174918057443370) (lf 3195211) (lf 3195211))) (node (node (lf 794689) (lf 7822284264148849655836) (lf 794689) (lf 794689)) (node (lf 125907840311429) (lf 125351439925306) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 999900281473581064) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1026919677798285323) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 864785693569187884) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1008918473831350348) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 6493947549655459119124) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695919) (lf 117653516124167) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 918833285130944564) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 1103496267982045206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227941) (lf 6272640667264605274138) (lf 3227941) (lf 3227941))) (node (node (lf 1543675913) (lf 1117018059967332363) (lf 1543675913) (lf 1543675913)) (node (lf 864795044384964764) (lf 8265123229802647207990) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967070927) (lf 7231799291609604079624) (lf 14967070927) (lf 14967070927)) (node (lf 3359063) (lf 909835988728627270) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 8043699236229295472668) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 8265060184905422045248) (lf 127007486173379) (lf 127007486173379)) (node (lf 58830516477995) (lf 8781541966586139164680) (lf 58830516477995) (lf 58830516477995)) (lf 85771235688476))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 918828889097732140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 16510599358) (lf 765693307493105684) (lf 16510599358) (lf 16510599358))) (node (node (lf 11879456905) (lf 112159515033676) (lf 11879456905) (lf 11879456905)) (node (lf 103916265447573) (lf 954862084163272756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 1103490773108179006) (lf 16711868629) (lf 16711868629)) (node (lf 3391797) (lf 101166076461092) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 774704904928591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 105560230330426) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 936859780147445834) (lf 3408225) (lf 3408225))) (node (node (lf 15369412773) (lf 8486484144393913319452) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 981890278997311552) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958063) (lf 7305577262904345001996) (lf 1958063) (lf 1958063)) (lf 1116978478555529244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 8412526040109193527340) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 116555346772040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 123154631229498) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 1035947768177016922) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3244301) (lf 6272586621870053474326) (lf 3244301) (lf 3244301))) (node (node (lf 3557007381) (lf 1026938372113596502) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 918834384642457654) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 6493884492663606050824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522881) (lf 882796793409601574) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 819740901202378780) (lf 6375596059) (lf 6375596059)) (node (lf 42336097181763) (lf 1026938369496236090) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118798918) (lf 7305676339897124077576) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 918833285130780683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1026915279751823404) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 126450951569480) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 909804097522712588) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 981890281211904064) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 1026919677798334516) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 1103490769484300296) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277083) (lf 855766399552307222) (lf 3277083) (lf 3277083))) (node (node (lf 7822230220957683957892) (lf 1026943869671735392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1116998273120780468) (lf 100062672257078) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690034775) (lf 7453151213295266594824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 855780693203468336) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 8412580074508629049372) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 136347495776314) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 7453340364479616499720) (lf 66527500755017) (lf 66527500755017)) (lf 136348770959367))) (node (node (node (lf 10000375941) (lf 98965107064884) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 981879282807144492) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 1035940071595622476) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7305604288900155785236) (lf 16712130745) (lf 16712130745))) (node (node (lf 139277) (lf 123154362794056) (lf 139277) (lf 139277)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 14967038163) (lf 1103490771363348516) (lf 14967038163) (lf 14967038163)) (node (lf 3260711) (lf 7305676349792728727578) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 1008906379203444790) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338129) (lf 8191029983444245594120) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 111063023288394) (lf 3359067) (lf 3359067))) (node (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 9150503900445091135552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876589) (lf 999873891047030792) (lf 876589) (lf 876589)) (lf 954848892238331932))) (node (node (node (lf 4899020805) (lf 1035927979182309430) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 954857686116761644) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 8412697199984778100822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 101165002719252) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 981901276059746388) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 963869283418030132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034138836) (lf 1103503967650562116) (lf 15034138836) (lf 15034138836)) (node (lf 3359031) (lf 7674737337554715590692) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 7084360458003596869660) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624272048) (lf 119852807815226) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876069) (lf 738665112659066888) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 8412526040113556504708) (lf 1008892085552283676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023240) (lf 9150593972437638709312) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1949904) (lf 666609717644263436) (lf 1949904) (lf 1949904)) (lf 819749699509993516)))) (node (node (node (node (lf 1335429) (lf 1116987273641295879) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 819749695013699628) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 1035945568885194824) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 126453166161978) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 1116987273641803820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 738672809240461334) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 117657073172566) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1026920777309962294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 7453115184498247565320) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 792726999885283370) (lf 3162439) (lf 3162439))) (node (node (lf 253981) (lf 954848888547131420) (lf 253981) (lf 253981)) (node (lf 55531042086981) (lf 1035947767908483130) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7010555456314998652936) (lf 127008828350631) (lf 127008828350631)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 954862086377865268) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 864785691287486508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769868) (lf 954875278302806092) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 828744804740546580) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1035933474257109003) (lf 1187979) (lf 1187979)) (node (lf 1450129) (lf 7527136372163099492404) (lf 1450129) (lf 1450129)) (node (lf 14832804037) (lf 1103472078591655956) (lf 14832804037) (lf 14832804037)) (node (lf 3490077) (lf 882787997316579350) (lf 3490077) (lf 3490077))) (node (node (lf 47832446984211) (lf 123154631311456) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814563866) (lf 918834386655871030) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913153249393488019486) (lf 8781316786604770230280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260753) (lf 7674737344151785357360) (lf 3260753) (lf 3260753))) (node (node (lf 6644097059) (lf 954848888547246108) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 981890277923422272) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 7674728314962298044424) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 810733704162213916))) (node (node (node (lf 13221666949) (lf 100064618299446) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 94565114118188) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 693635713455046676) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 126453166161992) (lf 3288473609) (lf 3288473609)) (node (lf 819754100241744018) (lf 8265060178308352278580) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577716439) (lf 134702523793446) (lf 16577716439) (lf 16577716439)) (node (lf 3195179) (lf 909828290133966874) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 6641602571436743295004) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 1035927976967716918) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 6272586614173472079880) (lf 15101305041) (lf 15101305041)) (node (lf 3490139) (lf 7453376426261984362564) (lf 3490139) (lf 3490139))) (node (node (lf 12148056227) (lf 8486457122796149047324) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 954868681233039424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999)) (lf 981870486713761803))) (node (node (node (lf 106507) (lf 100064887128118) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 963864885371519020) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 8486529212276024311894) (lf 14027448525) (lf 14027448525)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 9150566944242804670516) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833492) (lf 1103496271203270726) (lf 16644833492) (lf 16644833492)) (node (lf 3359035) (lf 7010528451209908797478) (lf 3359035) (lf 3359035))) (node (node (lf 846763051944411276) (lf 8043591149838238384156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 7114129466) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 7010510420318724866056) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 10847144912192639614982) (lf 9150611967044938924060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 1035933474525855808) (lf 50032947060803) (lf 50032947060803)) (node (lf 1704112) (lf 6272568601973985820684) (lf 1704112) (lf 1704112)) (lf 94567060275244))))) (node (node (node (node (node (lf 286725) (lf 954857688331354156) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 7084360466799689891884) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 1008918473160097864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 7231817308207136849932) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 4832313355) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 981879283881033772) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 1117010363385987158) (lf 15101206673) (lf 15101206673)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8486529193584326639668) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 134706147213416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875))) (node (node (lf 990895282651824268) (lf 9150395794262824747036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235326147) (lf 1026932871938015290) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 8191102041038283653128) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244399))) (node (node (node (lf 1597575) (lf 98965375107124) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 8486322023603420708908) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 1117012562409111624) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 7674728317161321299980) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 105562176553024) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 8412535051706494795828) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 765694407004733462) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 1035947770123173978) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 6124985639985762959368) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 7453340383171314171946) (lf 3342663) (lf 3342663))) (node (node (lf 6510092317) (lf 1116978477548388380) (lf 6510092317) (lf 6510092317)) (node (lf 125908377182403) (lf 123152416636986) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 891813890416492552) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 981883684142137396) (lf 2483200005) (lf 2483200005)) (node (lf 95669055742090) (lf 8265006130714777223212) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 981896876067078220) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 675621314945531924) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 112159246352456) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 8412580087702768582708) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 134700107366420) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277089) (lf 8781541974282720559126) (lf 3277089) (lf 3277089))) (node (node (lf 963870385950048390) (lf 1035953265466703883) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 8043744286519220420662) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 6493929528659879837704) (lf 15101321431) (lf 15101321431)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 1035913683047874588) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1116998268757803072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181459499) (lf 7674737322161552801800) (lf 7181459499) (lf 7181459499)) (lf 864776894657298443))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 8265060173910305767468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 1008922871877861460) (lf 14966972615) (lf 14966972615)) (node (lf 16040845503) (lf 6494019607249497178132) (lf 16040845503) (lf 16040845503))) (node (node (lf 9731940489) (lf 981896874993221643) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 8265096207105371308084) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976533143) (lf 134703463465030) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260721) (lf 828755800930730020) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 954868679756480570) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 7674539163777948139528) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 7674755370644922777670) (lf 3277151) (lf 3277151))) (node (node (lf 11611185285) (lf 963856089278496796) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 963875880487796800) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055)) (lf 1026906486276390940)))) (node (node (node (node (lf 548875) (lf 1008900883859898412) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 7896017206044386557996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 981901273039798344) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 828753600296828940) (lf 2007251) (lf 2007251))) (node (node (lf 42333143932933) (lf 116557561364538) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 1008900881645305900) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 936830093333495828) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 9150620987438333214772) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 6051162634893771505672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425))) (node (node (lf 778271) (lf 8264961085922410414108) (lf 778271) (lf 778271)) (node (lf 14161633475) (lf 981901273039798330) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 828755799051681800) (lf 61029942616103) (lf 61029942616103)) (lf 3482023))) (node (node (node (lf 1335443) (lf 98965106786356) (lf 1335443) (lf 1335443)) (node (lf 101166882259080) (lf 918828887084318764) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 1035953265466703944) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 8191246158425383026700) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 954868679756480523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 98960878813236) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 1103464381204840456) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162395) (lf 909828289865531414) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 1117012562409111563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 1008906378532159542) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 7010429355525432049672) (lf 14832738461) (lf 14832738461)) (node (lf 3244363) (lf 891806191687614506) (lf 3244363) (lf 3244363))) (node (node (lf 6510092305) (lf 7896071240443822080028) (lf 6510092305) (lf 6510092305)) (node (lf 125908377182341) (lf 1117018059967332410) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 101164197412872) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 1026919680415924276) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 918828887084433452) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 828747003763834900) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 927837190414745734) (lf 117656804573256) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959840803) (lf 954862082686779444) (lf 3959840803) (lf 3959840803)) (node (lf 12618104422856248672278) (lf 1103503964563554326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 188425) (lf 1117018061242564708) (lf 188425) (lf 188425)) (node (lf 1564735) (lf 8412697182392592056374) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 7305586267904576503816) (lf 14967038159) (lf 14967038159)) (node (lf 3408215) (lf 936857586492899398) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 8265060165114212745244) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 8412634137495366893632) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164155175485482) (lf 8191264170624869285896) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 918820095219302428))) (node (node (node (lf 1368199) (lf 1008906381149601846) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 9150503889449974857772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523156041) (lf 9150621005030519259220) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973728446) (lf 891813891221798932) (lf 15973728446) (lf 15973728446))) (node (node (lf 14026940553) (lf 1117004865827602443) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 9150539922645040398388) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 1103490773510832196) (lf 16711950551) (lf 16711950551)) (node (lf 3424565) (lf 7305793448880598712356) (lf 3424565) (lf 3424565))) (node (node (lf 1946329101) (lf 9150359765465805717532) (lf 1946329101) (lf 1946329101)) (node (lf 869299194305118384) (lf 1116998268757737530) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 999910174930747466) (lf 3440993) (lf 3440993))) (node (node (lf 15369281669) (lf 9150566931048665137180) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 9150566950839874437184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 7453151215494289850380) (lf 16040911055) (lf 16040911055)) (lf 1116978477548142603)))) (node (node (node (node (lf 1106053) (lf 1035922481624170540) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 8486313016404165951532) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 1117009263874179144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 7010528436916257636364) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 125351036928011) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9150621008329054142554) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 828747003898052630) (lf 3260685) (lf 3260685))) (node (node (lf 5704491029) (lf 1035945571099918422) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322647) (lf 963870381587251254) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 7010393326728413020168) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 891803992664358950) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 864776894657544220) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 117654858416186) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 7453250292487068925960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547))) (node (node (node (lf 1089541) (lf 918833289358835764) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1035922479140782124) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 136347495776328) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040055) (lf 936825695286984716) (lf 2040055) (lf 2040055))) (node (node (lf 647199) (lf 1008911876090232843) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1035926877187293236) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 134699302060040) (lf 14295916741) (lf 14295916741)) (node (lf 3293467) (lf 7305793441184017317910) (lf 3293467) (lf 3293467))) (node (node (lf 954862087519248516) (lf 1035951068658057312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 7674512142180183867400) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178833) (lf 7305793455477668479024) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 918839882200711232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 855758702970912776) (lf 66527500738633) (lf 66527500738633)) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 98965375500340) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 7453178241490100633620) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473613) (lf 123154631229512) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 98963160629300) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 1103496268921569316) (lf 14430134471) (lf 14430134471)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 8486529194683838267446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556818512) (lf 675614717875765256) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 114361558171728) (lf 3391835) (lf 3391835))) (node (node (lf 55528894275589) (lf 8043735265026314502172) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575395639430) (lf 8043735284817523802176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827469) (lf 8781650052977196253192) (lf 827469) (lf 827469)) (lf 963856091224653852))) (node (node (node (lf 9740205138888510980100) (lf 100062672109575) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 8486484176279750525014) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227907) (lf 7305766418486741418004) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 981901273039798283) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983060) (lf 134703328591940) (lf 136354475983060) (lf 136354475983060)) (node (lf 3408183) (lf 891802893152731172) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230797) (lf 810733699665920028) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054320) (lf 123151745351738) (lf 106115490054320) (lf 106115490054320)) (node (lf 57731139264581) (lf 6272640657369000624136) (lf 57731139264581) (lf 57731139264581)) (lf 3457383)) (node (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 8486529200181396406336) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1949872) (lf 8781316788803793485836) (lf 1949872) (lf 1949872)) (lf 94561892663307)))) (node (node (node (node (lf 1597573) (lf 1116987273641295883) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 7527091331768779194412) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 117654858416200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108019663920054450) (lf 792710507210866700) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479126669) (lf 7114014731) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 7084369478396991160372) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 1117010364661170262) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1035927976698921014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 630578721601978376) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 891813892698193962) (lf 3211591) (lf 3211591))) (node (node (lf 237585) (lf 981870486714007580) (lf 237585) (lf 237585)) (node (lf 97926681079912863791333380) (lf 119853881704506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 7231916385199915925512) (lf 135805726941383) (lf 135805726941383)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 963869285364187188) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 7527136367765052981292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 9150539935839179931724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023655) (lf 7010438369321756573716) (lf 2023655) (lf 2023655))) (node (node (lf 1187975) (lf 1035933476740448320) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 1103478675661520916) (lf 14832803989) (lf 14832803989)) (node (lf 3522845) (lf 7453376400973216923670) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 1117015861950873696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 9150503894947532996662) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 5682272789415183171592) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342673) (lf 8191246178216592326704) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 963856087936204828) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 1008911876090298432) (lf 56629748359235) (lf 56629748359235)) (node (lf 1621361843598311496) (lf 8191237149027105013768) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 819740903148535836))) (node (node (node (lf 13221798021) (lf 100059450884107) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1116987273641525292) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 8412697198885266473044) (lf 16040730831) (lf 16040730831)) (node (lf 16376365244) (lf 6272631656766815633428) (lf 16376365244) (lf 16376365244))) (node (node (lf 5435957257) (lf 9329000520) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 134701315325990) (lf 14967038103) (lf 14967038103)) (node (lf 3309867) (lf 7674728324857902694426) (lf 3309867) (lf 3309867))) (node (node (lf 85772310036618) (lf 7084324429206577840156) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819292335) (lf 9150620988537844842550) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 828747002958528520) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539291) (lf 7674737355146901635140) (lf 3539291) (lf 3539291))) (node (node (lf 15369281699) (lf 954848890023739420) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 9150539929242110165056) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 6051198665889813790732) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981870490002604060))) (node (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 9150548925446248644652) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1026938369899003990) (lf 15101206735) (lf 15101206735)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 10403094675) (lf 1035944469373550603) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8412724202890844700724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103503967784779846) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 828759099599880230) (lf 3391803) (lf 3391803))) (node (node (lf 990878240020267148) (lf 8264952078723155656732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 136347495497786) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 7231871349203642138632) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342697)) (node (node (lf 10847144912193109417990) (lf 1035913683316555804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829040083011) (lf 9150620994035402981440) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931)) (lf 94567328710700))))))
set_option maxRecDepth 524288 in
private def p28521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c41eb43d980e20f621e9c07107a53eb61c48fac9ee701bc7b950c3852e418a36dc6db047d430603f80f702d2055a85fc0fd028542261a1826682ff41cc55c417d82fe19740be503f82d605a46f7470b84ee1c2a0a1c06d02851c2e070870a8dbb40fc36e501d809a039c03c470b86ca0a82384c73708ed0f6e03883da8daf1da438546d38502019c0c990890da6407235bc6b70dad0d5e1408193066e40741ab86d38da61e6c38447358e1a1cd2357c7ab0d5d40d680e8237206942f603e80d704ae010c049505da0ba09027c1c0891f0542ee0298f92a173093c82141fb80ce07ea350c45d0bf502ee35080baa16f03c422d80cea16b03c422e80cea15701c48555045810240ea7ffc71d0d0d0596043904502c91a6e05d8fff0d3542ce15480cea11f0dfc8475037a06e02ea858c27b203942be38f872d8f5a1cb2856c089050a033a20bc08b082d42ae2718144a1530adc06750a78ab617f220dc08b083542960378287019d428e24085fca1430bf481d509f8072025a84ec0dd089a422a84cc44500c60dfc84c509b80c642661f283c4a12f0adc2fe509581ba114c2c8908a8d4b1a9405d509381761a6c3d5868700ed424626084fca11f172c2044f9b8aaa3e6a846c68b0e75422e1f3867980c619e2810c69b01751ebe81081fa8f271ebc3c986089f53016c7d45089866e0d4a843c365054542162aa8478a06f40dc0ff502b802a02ec81586748dbf1da436f5031811240c212dc1c104b5420e03684df02891c9e38687268d6f1da435b469d8d3a02ea816c337017640b40ab4f9b817611e47cd869aa1030a2c2fa507f810e03d40b15077811241da12dc08904b6092211ec337047941f624885350a0941ee040823c8dff1ebc37f50798e7e1c3434c5049810a03a41319048a0ef071c146824aa0eb41cc5768117130941ce08a811b13bd405e80b81b0a0e3123c80746838d061d223abc7af0ead1e863d187a08d471a8c05d47458f5e1d12837c14b05c53ef616282e28db71b6c7de829ca0db4004170506b858a0b82834c2bb06e5419e37987170f523de2832c6f30e2e1ea432846fd86761bf43d8879d0c9d418e22f80cea0c3114c821467d81ce19f282fc06d0616050a82bc2c520ad417605d902b0db9416e0dc8593040141663cd86d28d171e6c345503b80ca02ec81d813ea0af0b8482acfed0675414e3d886fca0a34004327504f8dba40fc14f504d858a400e801864e8d271eb4349504980ae02a281cc7ad0db940de81c86d28e43019c82446cf831205ac05d80950d361eac348467d810a013405446738d9e1b5c339867d0d0e1c9481b469f8d3e02ea33cc0bb0d361a7c33986790d0e1c8481bd03700ed412e3cd8720a09306e40fd504786fe132c1e55045805e092a821c0bb0d3619cc370829ea083024c14e8693207f1eb4371503d8116116406746a98f361aa281dc6a920731e6c34f46e98cfa1ba281bc00907891ad63c486b4a06b3efc14e5027a04e1b3a819c7ab0d9d1ac63d686b0a0630704125471d8f561c72817c0bb205b1ac4815c7ad0d3940a635a87890e61405e05d90170d81058604381608d571aac3c486d4a04f1eac343502585760dda80fc089203d3eae0458faaa04719f436b47818f5e1e02810c6d7017619f4351501f851e091a80dc087203540760dc81f8a03704140b25019853a02ec37090178f561a6a80ac4c102653f0e0f68fc2a027021c0b246fb8bca19aa342c6850df53fb67f686fc9fab07240e5861e9d8f0d142978fd49d473b1c751858f1d89404631b86578c420ccc32b500f895e40363a486510d071a0c3d3500b857617f2804c09f0881401e31585b50c9940163a482c50d061bc41714fdf9fbe1bf2801c2e320031e7c376c7af0dd91c4e3cf86508d031e84340871306cd3ffe339873708e93ff624684ae9ff70d2432f4ff98c620f042664ff782220b8a7fac6210cad3fce30382e29fe33ebc01a4fef8e8e12ba37ac7b10de93fb63d886ea9fd70b0c1714fe98a42197a7f3c13b06011e563ca86089fcb12142fd47478f461d1a7f1c6370cd53f863a187558f621d527efc7b10f393f7628286090eb21e8c3ca4fdb8e861d363d8874c9fb33f5c30f46ef8f461bba155c2bf0556033a7ebc02f006215ca7eac09f03053f4e31a813b099d3e1e3068f869fa30d1432f4243851e090a7e7c28d04893f3629583a908713f2e2ab87a10f461dba2c1c6230b053f2624684ac9f8f006c01883b289cb139c272810e85d30ba4080812c9f330e247cc4fc5811611841c4841a9f87189c197834105e13f0614f8fbf8d9e3ef63d586e09f77119c27385509f730d0c32f4fb780e20f5432283d29f6b1c8c7d9c7890d553ec606380cb00693ebe0e181c50c3d3eb6038846107a53eae231841a9f530bbc0964fa78bea17f41458fa588d6033a7d1c10309513e86293843c9f3f111423b407980d601e23b0c7ab0ec13e7629384409f371eac39b4f99811611842094f978c4e07b42c44f9181160e0c7c84f9580e20e041ea4f9380d603bc03c4f91885611642094f8f88b60f4a7c6c52f1f170d2c32f4f898c1e3e1e1a28f858a5e197a7c1c291048d1dd63d787749f03183c7bfc5270cbd3df620085089ef718b43284f798c5e19427bbc49b093a00d27bac2cb06a20ce27b9c1c7051a083a7b8c5350922140a1f8c3c107e1) (ReplayFast.packedGroup 6 0x168c10746978d6a1a5c04a519189da04ca846d08d08e917862e585e0a31f022414780cea31b042c80946898cea1a228c5cd590b9635428c4c05f0069461e1598343014209aa36ec273053a1b7483d518588aa16341e2518389b6460623383d8a2cb11848b2517f9c8a136c720517d85a60d24179517b851e0d823b7c5570eda1dbc3a287a1096a12bc1ef85ff0c9945e627583b2a2ef03a405651758a5e029c0c35173855a0dda178c1e505e145c6292865ea2df18f47fa516d893e145209bc0ff02bd04c609b801b026145ae08b8170a2d30e4c25651678c42197a8b2c38907a90eee053826e87630ec400f83baa2c703ac05651618e8a12b28afc499098545761d484c2a2b719242745159857617da8abc2bb06e90be61a081ed05f1455630c85850b06017c1c283b2a2a70d0432f42f585a60bd28a8c3a90b0d453e38086ef1f7945362b68582a29715bc01a50a980fe020c89f848f1fdf3fbc3ac4951824e130a4a3c56f0ada00d249cc4990a2523ae30a85128fd3188c32f450b8a161fa449c894711d6226e24085f48eb70a9c854450b92a2142c3ad87830ebe1c1c03f8083010217742e78605067e226a8a4c5ed0bd6033c8a3c4870abd20562f680ce8a171fa449c88150a16251c47589298902157a48cc12905ed142e03f80830a6615142a389291232124428548ff823a05c240ac07f0106147429288fe8fd320540d187e90a5e23ac4a3c5d312a123fe494913f11fd22f615a8372902b251c8a487e90c46451c40a8fb9034e22f28a4d149128f251c2e88950a293188c32f834b102a451e2ea8950a28b0b1419f5143838209121b7c2ad06dd450622e8487019d44fe24785088ce31904338513d80ce1c9482590230d3e00340fd513b8a5e3b1c1a280cf010a060a89cc65d087144de2908518a26b0e041e9513380b202aa898c41708360e0c7ce512f86fe0f9c896c3c51fff3ffc03b512b80ca132c3c78fb5027d3aa675583e71d5144a601f80dd07da01da1a9c27706ca1a8c36b8352a24f14a40c3512581b6035468e5123809a02aa890c1050285447e24f8512a23b04140af511b8b1a177a88cc10b02bd445e0af8161021a144a887c4e3028e443c7c751158b32167c30f50e189c64382889c5730c3d4446296865ea21f0c1c187838b871a0e2c30f502d810209f4816510d825e442e1a482f0a0bb020413e833720b944262938438a20f409c0fd5105870e0eca881c45b07a94406099852d030543fe2a490fd8bd619a287dc0930bb6025287cc6131fe943de16982f0a1eb11243b950f386da197a878c6410a8e19b21b5c36b06c143be3569023216143b603680cea1d7033424450e98a56197a873c34b04d9439614490b4a1c70dec1e150c380da430a870c14500620f4a86fc387076d43760fd801307890c5e18b83130c3d3e9614b8fa4a1b7119c1e950d9858a0ce286bc42701294356132865ea1a70e041d950d180660ed2867c2750b1e3f040fd50cd899604fa865c7070c11432601781f4a12b42541b050c789be052285bcfaf03e9427e34580769f2b11a47ca509d8c4e188419a509b8cfe1baa84ac2970cd11c263b98708a11f1904334508588d2033a82dc297019d1d4e3a98740a09f03ac21a80ac8db7020412781b70db50e1e1c383850c3d411e0ca8772a083112c23a503786c20a5c810c6410a8e19a211fc273049e06dc827823e8647035c021825720410c6e18d8617064540d603390348db709cc36d502180fa41023d7c0670f5d1ec603390368d9f035436747ad809e01e23d5c08321391e8e13a90948ce701a4339435780ce0d5a11ec08104791e6e22490848f3309dc84347978106423a3cac4570a7d1e46034905a8f1f113c823478d80e242da3c5c44721351e2603e909e80ef018c03b415780fe055a0fcc06703f1025e03e8096847f020411f415980fe05620adc07f02b50f1e03483c6878b01a41e2409380fa024a203c083080d0f0e03483c2879701a41e543c980d20f220fec06703f90806033820083ff019c0ff413f80ca04fa202c0830809025603e8094813301f404c424181020902204c08308111e163d187948ea31e8c3a846f98f461be233bc79b0ced1dee3cd877a8d9b1e6c36647738f564082395c7ab0f091c5e3d5872a8e2b1c5c38a47078e2e1c1a379c7170de51afe38b86be8ee31dcc3b8475d8ee61d723a9c7730ea51d263b987488d7b1dcc35e47838f1e1e0a3bbc78f0eed1ca63c787288cff1ec433f470d8e1a1e323bfc70d0efd1dae386876a8e7f1c3439f47698ed21e2a3bec7690ef912563c484948ecf1e243b346c78f121b1a33ac7ad0ce91c6e3d6871a8d971eb436546098f3218223a0c7970c1119fe3c88608892b1d0424a40158cfe005233dc67b002919de33b80148ceb19d400a50c5851e092a858c067216143060c490c09f9f02247e742438112090a174c05b05d13e3e0388f8e8827022c20940b1810a02c2056c08501591616311858485eb189c17a42f78c4e0bda20ac08b082910660458418841f01bc107424b8112092a122c0890489091e04482468493022412443d580e20f520a4c06d029102ae04280aa8153021405440af810a02ba0a3c06d028d051603681448b13188c2c445878c46161a261c62509850bce31382f285f3189c17c42f18c4e0bc20afc08702bd058e043816287af)) (q (ReplayFast.packedGroup 6 0x22ea45cd23b019602fc244807100da22e40a78ec507823a8e48781ad116122e60a783ed07ce16cc038806f00da3b0c7518eb70be6199c1d48ea91d660d9445c523980e201bc2f285aea46f48e491b923b91aa06b4453523980da053c765523780e201b41f39235829e3b02919c3e71d9548c61e08d4ea45f046c693522d86923e1247cc5230cbd22b647c81ad115948ae037806d05a60c82914c07100de489e2b585ac8ea718c43a98ff8a44b046c7fe522384ea1eba339c67303f5488614181faa43f3ec41ea521d88d20f5290dc383082505b607b816d02b11cce321866a880f101c2ef87690e654866280815aa42f064407d813ea42b01940cc86a2a4271284908c3910c3d483e13d8200a41b05cc09b520b8696060c893920981fe404a41cc465072210522bbc6eb0de619fc3d485770c991f463e881150236276a3e8c981022e2ba23dcc8390f72046c3e84839822e045441c4fdd859605547ee52078bca481631f8668a40718ac3265201892e47fe324861ea3c717fc30091e2a3fb14a42af51fb8c860d6c33651f9893e144c8b284e8a3ef15ac2c142d785ae048c17b51f58696029c13551f39af63c0c1f08f04a3df47bc12c41f1810a02240f8826ca3df021404482ad03ca09a2883d10700ed223e7918e2104a23cca12cc259111e1fe28f6c74d099d247608b8ffc84b3096448e91eba3ce208237dc63f0df5479e2ea895aa3a717644a751bf84ae385289dc63b1fe93c8604580870a46145a74bc6391fe924763e0880d8c6e3fd23dbc52723dd1d063a08749095909663db8259101a474a407c52f0879203606380c50042021c89d87f38bb6479a12cc2590f6e176404580850bb617548f3894b120614ac1d4843e84b31edc3e082590baa17644a542598fe61d242558167010a00a400c880d05be047409a84af0bfe19446f382590f3d203631185db238e479c15d83411f2e197c21985fc8fe71e9c7bc91be8f6f1f043fa87b70fe5201e0f685848fe7201c165862f0fe5202e28e91ec8fe7022c04486510f3e3f6c40187f30f26206c2e285c71e411fce04580870916123c89b880c8f6f1fd43e091bb123a476c40680870fe61edc0aa8e970276202c27587b70346203a3f9c085010e0d140c2811102523de43f98e498f3e1bb47de491d8a56241e7ed88028f830ccc48387c11c9247143fa832f23e6247429691ea923b1fcc1658807023624728f9c32f0fe60b2c31791f3100e046c83351f38c4a3f448f5c32f0fe60b2c6fc87b6a39b0474833d06505c53f6e2e9881a9c931f048e287f890c307a413448278586045417147c18666241c3e0882710c138161a28085010e47aa447c5d51141209e19788270586223c3e28df9822a247683382e2911f209c1618085010e0d147bc879f0dda0b8c088811b030a14b444747c1865e1f041a2910091db18948b847c1865e0ccc48391bb11da1f0448e82370fd524763de891d20ce3ef248ec0bd003202240a5815100f23512476c02900320cbc09691bb010a021c8ea8df9065e23b40148019025a475411b8e050116021c8de85190a2e476c48e848b0a66240c7ed887c9c0b00a400c812d23aa08dc8e648ed8052006409691d5046e46ec4768029003204b48ea8085010e37e6702816f029637e2702c085010e377412882531c9a08747244e019bf2380417e8e0491db473429085db11d947c63cf86ed20d547be0458085090210f28f6c08b010e151428b51d5a3aa05ac8ea8085011205a46f151cda39a1faa8f5c5290305479e2ea88eca3bb123c25751db8116021c28f91dc907b476c08b81151079476e3de811b0fa9392e31a8fe6920f229443f8e4b23ce1fc40aa893123d6147c48391db0596047417186f10e923ff48e5891ea3d7229472591e70fe20554498887f0116021c8de85170a32247c299848b0932241c7edc6350276045c2678fdb095d479e43f82cb068a02140148019010e0cbc42d91e7030a04cc8f4c6250cbd479e2968523120e24c48f2c48f0236478e25791e185c6477e379874aa20302140148019010e4402725c085005200640438e4b0fe20d141979101a20205f28eec4990a314766042808904d9392e8ec91dd02ce021401480190112021c197812d10b604546ee8e4904a6392a8eec167010a00a400c8089010e0874197812d10b604546ee8e4d04a2392a8ecc821010a02248ec882106860214044821d04d5476e197885aa3b30ab413451b7868e46da8e2c3432389475e1a1826aa3ab021404480871c0605bc725512f889a44ba8e9c5d50fd5474632e91c5810a02248e251cfa37e1fd28e6c1551259472e04580872393127c2a5851aa38f1fcc2ea8856a38b0ab413551b783ca09b28dad1b5236d470631791c0a3871bfc37b51c18602194434287a8a2a7189c8a951bf8baa21f28dec08b010e127c28c51bb8052050a8b9c34322e546e632e8376a36f39440b78e04a36b05a40b58de8a367190433642598dda096417341cd839a073c30f51b1810209cc35151afa2c60d2c05550af889a0dfc1e590af081146b6228837f0b260f2a8d5c415083614848b651a98106113c3b951a78502066c34f51a59f22145425e855d09f9468e23483d8a343014403c519f80be437a8cec421083e37aa8cdc4690cd10e3626d838d0cd216641ea51998b9608fa8cbc5010809465602d8132a327) (ReplayFast.packedGroup 6 0x156c6e48dd507be21446df4955898249da499c4b90ede01ac4aa8dbd1baa1dbc20384b912aa36f42ac8dd907ba24ca748c0c900d6008c00b802505da22c409684c1069609146c9493380d632dc6e084c1126537663b784b912aa36f40358dd29b7b01ac013801707c60f7c4288dbc92ab12e43b7807100d6009c00b8dc712aa0fa44288db892ab12e403580711b9512e6203807100da12e41f583e1246a01c4036855b029e3b0a25cc76f0972101a49fd0651f7921462608850926722c432f490f804e005c428d277076512e60138023002e12e426083b7076604cc0978623245912e6038806d09720f9493144b98972053c75c44b98ab6053c75d44078ede101c4148955097224dc48783e1127e16d40368850921f101c4aa84b9126e0f044878829127e16d43b7806f00d642446d78dd51b12370426a859307ba13f46ec8dd3097e49fa25cc76f080e25547a48829127e01c4037806b0b56424474284fd09f612e425f89331b820f7493f8dd29d0b36bc1ef8da492ab1dbc7a48407105224fc038806b09f6372c499c5b5126525163cf86ed1fd51dbe3b78071128a3a14038806b1a660fbc7444945880e1dbc0388e871d12156c414893f0b6a170c49b476f880e1dbc1f283e71d1e3a442ad85c3248624da3b7ce930ede13bc414476f80d61dbc69c49338b6e24dc92f89328edf01ac4aa806b128a1dba749c06b1a7248e403589558ab61dbe9268d36837706f40dd867e880f01ac2a9917f080e20a43b78d37128b032c05f848909fa13ec930806b00de349c0388d331a76170c2c8894512a91dbe2a98829080e45fc038806f00d61dbc6e38cb51b4e424427e84fb097212fc47e8e9324f616ac75450ef80de01c40358d8100da353c0648023002e0094176812d066a0d2c0b982fb048a358c6ca90ef242d3a4e03580710aa6371c27e84bf097213ec848806f00e201ac6c08dcb24f6163c6e648fd8046005c32f9153068a04b23b7c40722fe1dbc93788bb1d26164c47e48bb8bba01c4037858d0b5606b48ac88baa4df20a4035909109fa13ec25c84bf24fa49fc937528187be36f293fc82924f549f66ec83df1b8549ee312807100de01b40358023002e00942f9865f05da04b41a592530c9208a427481f50b06186c33383249d2701bc0358d8891fb1774414917f00e201bc2d58e928edf101c0358daf00d6101c8bf806f1af620a4013801707be16446d284c109e60edc92f89550ede23f293cc56b0b0925162da85b7128949de0118017026604bc939c627245949be6de83df1ba5499639686d09e933d24414806d248a0f844284f4980e220a403683ed07ce4992203c4071e9249141f6882900e201b4932524580e201b49224f49880e20a403683e107ce21460a788509d2749a44aa4851a1223af2203cf4922fe032c05f806f24e60f841f3926f1d1e39947418489085610cc20e8e8d089a0dfc2e188511d260a0c2c9840690a320a42f9865f248601bc03589550452194c0e882eb0f3e214493ac6ed05cd49ce038927180da16be0a78e408b5716bc30985aaa4df009c00b86250c460edc6614f4980e23d24936ce6f24d70f9c73a4ead829e3ab27a4c82900e213f42608f48a4d33f2c3294f499e920fb41f08f509e933d241f38f4aa4cf003c1e5525d82f202a2704c16f02d238228bfd17f247320a427d517fa4ba0fac91c882900e201b48bf9265a122498e0a78eb6a2ff48e492e806d02a2053c8bf5261892e14ac8ae525f8c8a48a292ec82900e248e4035806d1a9e372c1f48db92122052c699525b836a488a91cc82900d60f8c1f283dd1b824924848814b1a75170e31f9238880f170c203525986fe101292bc023202549560ba815ea4a70bb41a28334a4a31bb41704e499c92194a431c863248f34240b58d2290c705bc0b48d0c90534044414886309da48ec0118017248e49240a5924d02660cc4927c07100d6369c1f18daea49b01c4035924b9a760f8c699512d865a2032003c013000e44b2431c863202248ea431d011105218dc7fa92471d46492409d832d10c54926038806d00d6355c1f18d4ea48f01c403683ef07ca49160a78ec4a47b12347fc4e7b80e248f41f283eb1cf548f6038806b1a660f746984e3d80da01ac71e5231868a4442917c6870e3a0f0a8c8c63d06563fd28bac11b096938f64568d2d00da01ac45cc14b1a9122c60118017025e0d2409948ad829e054471e46d380da01ac690806f1a4e0324011802506c60d0c1a28369048a057c6978d291a460bf4369486f84021aac09f4849869645d2414c8b9101a0cb431b8657066201c4037806b0046005c4318829035a21244589191026622b4923886f023648f469c86670b5d464631b807100da01ac276890f11aa04ec6a783c1247224da458c06f00da01ac01180171a86052c09d8d272322243a414c637101a195c196886311720cc4037806b0046005c4149245117622c409988ad248e48ba458c07100da01ac27688b1114e04ec918524780e201ac0118017026622b408d8d330b2234ea922c637247121be036806b0046005c09988ad0236348417e8d2e90c721bc0d688629173008c00b880d066222e409986370cae490c91c923ca48701c4037806d029e054471c92419c821644723523fa02605f291bc14f02a2390a45cc6370cae13b491b9239117248f649b8ea9835a))) (q (q (ReplayFast.packedGroup 6 0x32c06480bf00de018401281511a8609846a684c71aa612243c4841d0856342c6a88041089a0dfc40286910e2e101427f92571a7e1b3c13d824b1a89131e3699248837b05e40a881bc897301b425c8cca837b1b342ad806d00d61b4c1768179195e35540c78843098e32b40de8d0a898f114c036806b017e005c3c491af1176353420e842f1a7e0dec6a880f702d21404202902902b106f6036806b0da61b342ad8d55031e154c0bc80d502de06f46ab42cd8a0235420dec06b0da601b40378d4305da164422981bd1a8206d492d87af1a8e0a0c2f98d58837b01ac369806d00de350c176859108a6243c030821d1a8e1ecc13a92230992131c05d87b1059a06f430486c70d0a06c41b283008d9b01b4369806b1cf61a569248d5283b71a5436681da84c30324036806b004a020403e8d4504c2342a73dc2ed0da601b41f29232907f01b441f83e107ca3ae2736c6250c4213f26ecc52b098536f6307860b09d1367e24784ac9a63123c8b046818d02194a68fc55b09fe1542686c51102c509861308244995b01fc03e8081019201ac0118025195a343468982450696057a656c07f010602fc0358017117646bc2178d64926f188c7dc478989721e22489c3e11ec5243e0bc81111c791e2606580bf002e10d424491af0f12197a47ece6d07d60fb47b448f5843a1612404c3ed19dd1f8e40487e29177008c92a42ed85da05440bc48438aba197a404c55522fd20160b780d501291e2601380170a4a3762369c14b02f10bb617681788d5f160c203c61909850e5623b873f00290bb6035807100da06ae0a58d4e82f3032c06480bf00e201bc036806b00c2008c00b8025080e1b4c3c481791012122420e8395100a06ac6dc8d4f1b0234cc0cc88bb098a13d425f865f05da210c754812d1a36059c0b9807d01aa011404a82451ac61a446ca80fb0d5e09ec0ac85370d9d22ee93b84bf0cbe23f487784ed1d4506ae038806f00da01ac22981ab1afe35346e08199099616443d98d9f0be616ac93e88bb126d1ece2c8827501c244f41e5800f0026488a0d5c453100a032c05f8489083a01bc036806b00c2008c00b837b07be34ec6ab84cb033236240d585f31b4649dc13a84bf0cbe0bb4421812d1a3e05cc03e80450d9e35aa0d5c07100de01ac2d5927d00c20a0c2c989370f660f2c82581ab0d3d22c6295849709850e563c486d300e201ac1ca48098da61e24038806b101236e46e383e91b9520264088dc107ba374a0bcc7890da601c40358179072b3a146d341799e921e24369807100d6201440481791b7234cc038806b072a346c32f88439d5236f21cac06b00e201b46a780c900c2009403e80d5008a197c17688b11d5223d4278816702e6494c1228d6305f6365407d827b037207e436886930cea0e5404a41798da61e24404817884cb09d413248098046005c2ae85250a5204bc404483f80da01ac6a683dd1aa520461f1928082f31b4c3c48805080e3d240bc865e901301ac73d8d36900b01ac01180170c4e18940998cac84cb09ec6c6417988a6063c036806b02f209946ab417980d616441ef8d3105da23d44588e9102f20d14278808104f6346419a80d51085099626580c900d6009440282651a76347c458821d1d5213ac6d18245101209446cd426580d609946de8d3a900b132c299806b1a7637046ba858905da22c475484eb100a20fc0ea8912900b202448784eb0b0e20141cd88109e931e24369807100de01ac6c08d7f07be362247ac023002e04b23c4c8f507da1e249224e8f84ae025a736cf5f07de3d8247ac0710da61e24036926290870bec3d8478987ce0f84369806d029e3af2369c40700da009c00b884311ea1e241d984c10da639961f38955829e391a369c06b004e005c1d984c1097a0ed425c80cb017e01bc0368d211a4e493469d84cb1a6e1644244917909e2245c32f92290ad61b4c323858503da0cd23c4c95500d623d4203806d0f12132c69083e71c8d1e267a4840711ea3d341f38f4d083a114c0368e8f1c8e10ac21a81991d1a37d41bf878924860f2a3c4c0d3010601bc73280c900c2009438f904b0d261a7c3c4827b049a09147364f4d80d61074229806f00da018469b8d211a4e10ac69a837f1a7616443c7871f0e5a101427f850124ae348a7a4c8f500d60f941f18d3a9db712f432f4ebb836a07e26d5c2371ee9243e038806d0c32184c27448f591ea130448748f580e201ac47a4d498b5e34ca47ad2711a65210e25c8393080e01c401380171e9236ac75d83b3076e10ac6a48e6f20ca01ac0388f4d0a6601bc76d85170a0223d411581d103da12d44218f4f8e961bcc1734d499b563aec7a4806b080e3d3c696806b004e005c1d9842b1b52107425c8daf06fe01ac0368d4900de35ec22980610b221e3c38f872d080a14046af9065a41a197a7a7c027002e3aec1d9895524d53aee0358071098249b46964dab80d63d3c8328ebb1b5541967a783e5249d3d3e03580711b4e3d3c1f78f509e9301c425e90651e92243c737506580d612f44878d2c9e93009c00b84bd076610cc1f28ebb87ce3d5a754c023002e0d1c1a5812c9d2706e43d7472184f61c826ecc52707651b2e36586e29b7b02fc00b925c926741640fd485186c236ca3b7c62f20a23faa25cc027002e189431183b6880f101c3b7807100d6009c00b84b91266) (ReplayFast.packedGroup 6 0x4bf697e8c98a68f0b0c31782fea6174c2c6385345890a10f218dc14506354d0e5888ae508022bf29a0c417267f118c23292d4a67b12447e9533b8186154299cc087010a0612220c441087d4cde0668550a66b0e0c20a52c184263fd295fd2bf25814cce323820b0ad616a2623ca870bb6311a7fbc48b0c0e3fda998c5d50ba6299a997c5ad0b524cb623483d29fef3fdc261532b8722160a994c11505cd4c9e376874ea64b1d643a88fd2a6470e0c20c53218ea21d62800d00105cd4c7e0a184e8a637175c59e52e38f3e1bb4971931b0bb24c764138a28a637209c5ac53198bba17da98bcc4d0bb62a3a98ac5d914994c4e0888feaa62315bc0ef8584a48719440e8924285930b2433b530f8ba62ce2986c51f0932017c02d84c2a417482c122530b8baa29da984c1d514514c1e2468c78a01314bc80453058ed21c92981c11b095d482e2b7920aa5f3116497c530180be0eda97fc2c30f261c4a97ec5d515114bee08d9256a5f3120420b52f7a3c212d297ac77d0e494bce1e085b50ca21e943bb8594a5e318cc84d52df8ba24b7a977c2c30c6619fa976c5d914314bae15e85fca5d318ac554514b8b1216141d6914a94e729cc97485d918d54ba62ea8a7394e6174453a5081a10217f24b0c9610baa2722973cb110baa286a970c56103a21612929c48d24a63faa95bc56b0c8e4ada4b5c96b0ba24b824b5c96b13f54b962ec8a9ca5c725b42ec89faa0db41b47bc52e18bb225b296fc5d514914b762e8896b8baa25aa96dd1e124494b6696b8a190bb22c22859c2bd21654b5e2e885d514294b5631b8668a5a717542e98a60a5a317742fd52cf80ae02c2966c5d52597174c4b152c983aa4b1e16182e0a4230e3c90852bf8ba617545374c5183a249e254ac5d50ba6282a536d2bf152a17642eb8a6c952b2a542ed8c50a58b176c4e952c38c2a1452960ca9d0bb6316295fc5d30ba2175453452bd9432176c57152bb80ae02aa957c2c3255d30ee2e985d11875480e2d89202a573047492b52b7841616b292bd1e324ad4a561589294a53f4a7c65452b58ba6174462952b384ce09ac2fe81e7256303ac05552af83a20b82956c60904dd4aae92f8414a553116423285faa54f0b0c83352a588b21052951cadf0ba62c22950c2b10bf94a7e2eb8c58a53b174c5e75297a52e2c242eb8ae2a5370e242308414a53317442e989d0a52f174c2e88adea52b07a41335049a0921622949c48f091a31d246ac02511a941b6161906ca5230474854528f8c82187a946c079045146be1a191aea517490c3285289824200d2800d0010ca54a1e0d189b48883106c23e8440a50b00c420d49518a560eac4a8528386520c6a940c34322cd49fe01288e0914f0094453527d82a6451293dc031003e04ca93bcc710ba231b2938c5d1192549be158826ea4db18bc327524589024912935c75b0bf54976232829124b9498e20d925f87220e0c2c141cf839e07042c2525d849600cc20d509b8586426c7f5525b820a058a92bc65124ab1e7c37687451fe5494e8ef84aea49f41b4329524da426106a924c0fd09d145e61569178a48b0ac42fd5243a4ea1e7a91ac63721f93f86247913f1fc212b2919c4a30282456a34dc0e50d3548b62e88bda97e317445f85229822e41c2911c60b0cbd48862e88afea01f1234807500da01a12d290cc2b304dd483e8a28fed20d548362b3867ea41707042c3520187363f228d7c2ad04dd403e316900e928b25147bc51a7856a17ea8c9c1e90b0d20be012882ea2ff07a42c4517983d209ba8b0c0250f9544ae7a784b4a2470094465511b8ba22f72877c0c1049600bc0af50d78c6e19b2848c2af04dd419663285d118cd417657f85d116053fce7f984aea05b2c2c2e88b10a053174456344e18a52482a1c6c4e107193f6e0c9902c9f9f064c82e4f8b88ca46aa7a6c067234d3d260cc912a9d53115488d4ea381de1eb2366c46d0d993a3e0218e8e90230f9c4084e91832a4862742c625240139ee06c90d6847b09f411e479b81c61e6a3ccc0e10f311e5e22687968f2b066c3ca479184fe1e423c7c0690f1d0df6222837c900b01044024d4d820a42aa6a3c2952325350607591ae85f30cbc17c41f1868e07c2685c5db1fb5332e20b841509320e0c2614caf921e225a656c593000d243e03f8081228922ee2358291019d20fe23384db22691a0e3418f7a8fc718e432b478986b61cca38bc6410cd51c2e30e83208ce7093c3854007800e19ca369c1b9241d1b3e2a5916c8d9b0f9447e469595a6304408e89c48d0b192427383208c13039c89144c98a3a12e624c851488670e047c7437d86fa107c202439f838e3f3a025c04b07d215ec1cf42ed820a417a130c5291f1506f60df820e82f3016405440cb80fe03ec0c8902a8193164c9104025804a06f436982ed01920f841f283e70972032c32f806d02f210cc75e417980da3b2a065c3e707ca01b406580bf09123b2a064c025037a1b4c17681790222032c05f806d00d6009c00b82611a1605bc0648489107e354c1d987e3097a061a064c1790da601b403582611a1605bc01281bd05da044426387e31aa6132421980c8899301ac0368caf0cbd131e297818684c301ac369806d05da1a54035806d0f1203260648d4c804b1b4c176806d00d600941f080c987be355a012c1bd00da01ac36982ed02f2)) (q (ReplayFast.packedGroup 6 0xd061a09024824b0d2409243fd81ae3a3a1fac51d27b10d4e291939c85a303f40a242cf831a0d4a160c239206901460288ff0854b0acc15280ce802b0fd42f88b5105822d845908015168a1494275855f169614cc59a82cf0eb21244282850302aa0fe44ca91e9069628a42ec8b591f9a4d2a167c62d0f425084326401596420fd42f88b510aa621ec43b848f095a2d2c8788547069e157c8fe8527132a2cf408b819d02aa2cd425783970e861d2c7f0875520a61afc1fd83fd0a0a0cec0b8853d05a20b3c04780148be31474a0444ad85822d843168b21095a2caca13922923c2265455586271ff512b624684ad095e489408b8aab132a189c1a093a8895b0b043418b6085830fd4310863709e213bc59a8b45169612342f8855f23fa435c28e8527095a2654590834f16a22cf43a1874b022e05540b083970eaa414c35f913f02e20cec21082c11cb23b7c02e91048be317c459583f5166a13c45a284ef16961234a0b874f2729478691282c523c14e562998ff90fc62d722f8d4250be20fd4a13855f0a8a21f443c8549019e4e548b3834b26954e5604f9394a85301747e3812e8be350a42f88b5d2826151c5a5854516a2124429983f509e22cd45a294170e9e3fe2a14d4130a8e2d2c2a28b51092214cc066863707ea3f8c14984f1166a2d14a0b874f1ff22d742d585a90ae20f4aa13c529284b06844ca54138c6e19a414b90d6a61304547de43f590fa21e4243881520422d2c59a847f08da21f443c8487284a2d8431694210ab6157427c866f0cd24814312940b0c2a184c5ae8b2b07823deca09879f0f4a1bb439483f107ea06841c98151132a4c242618129155550962ad92d485e30d1c17854238be619baa10c87d10f216d45ae941fa7021beaa0ec11d1f79506e1a3865ea83301741d954178e8a1d5c256855f0a6615145a88d9f0a060e4c1cb83f908722cf2256c527095a0e5c59e5415822e12ba984c2e7261207442c28b58a8272c8432f834706962aac4ca9411858a503e08a9066902b17ac40a540d881a144aa05c35d019d50262a2855e900f15ac4035219813a4862a03c05900ba05f2a02c34b014e07a49375403810a022c21f5401810e022c28c53ff863e084c19253fd810e02140be53fb8c2a185c08753f98752160a9fbc3ad26914fd607380aca7e715b41d38582a7e316242c2856d07654fbe1d79348a7af46fc9eb53ed842e0c929f5c61b0c260c7a8dec523237916862d0861ea7d30d148934a658f3e299461e53e78c8e16b29d7c3af275d4f962b781e10b094f8e83b85a927c317a412553df830e060c07f9194a7bb017409951bda37a4c1c01a53db84b6092c06080cd052212242fc4f1b84da09bc153824a823f0d240c38183023e3c6a9ecc54122d922e645688b91a594f5e52693d58ba628fa9e9c24f06cd4f461d3849b098546fe2ed85d517a53c6e04380349dcf3c6c8df8ee6a793022c9e4539d82ba4e729e7c285048d47fe24f91fea79b017c2c14e7b808a39ea9e5c1c104914f261c18034a78f10642b683830b0d4f161c78412a787123c3a053c185a647fa9dfd103243a17e2983c523094e057498393a1a6aa1462983c5232742145420a815d1f61316e62d930718c54ed62fe93b50bed4ef661b85d318194eee084861e89bb135426e8faea773161430d856d0ade0bdc08f8034a75f0d241d393aea7670b649d9504f80b2413a9dbc49f27414ed622f8488a7670b6c01a53b188ba12229d7c12905ad4eb60ae851885af0b5c17b82d50069073e0e7824aa757192425182db0c3d4ea6294865e901f029c40753a78a52459a9d2c1010206187a9d1c2db06394e862918512a73f0b141618b1a89c3033c04e84e0a73b129c28a539b813a09aa9ccc34b013a0acc1355397894a1052205c40b1f414e5621e840ba262102c7d5538980524e225ddcbbb02762c8a9c9cb2b02762f9a9c8c0250ff94c2617182e705864c229c7c38107ad4e3611691a1044d409619790248aef15942bb5387873a4e1a9c5c547240d4e2600c8133267111de83c8476a70f0e6c60651498a5245243344c5b891e124462d4483890611ec0674adb8bae2b6a2bbc62f0aed47b61d184c283d747b43ce41dd83ba07ac01a53858baa2fe29c1ca970baa32a29c0c5e5240e17dc87285f4a6ff17642e88a9c8aef0b0c33f87410aee1e74170857b0c994bfe31792fea6fb17642e88a86a6c34d84375532785c64c9c267537b81761d9c29c536fa1ae4dbc2a853798586046c1715377858618d43c2537580b643229b9c39b1b3d4dc61488fe2a6df3f8c23590d6a10b01c484244a9806612a200ac76b00294db6198880ca64b124429a932520f9478608d91e0a6d70b0c8f2536982364bda9b3c7170aa219ba9b2c109028d4c869908f70882f118c20b53639412175456b53618eaa1412092c12503e60bda9afcff50c7613d29aec533069e435a7e9c4910a6a3f4a9adc53309d14d662919166a5b7046c96d53578a5e459a9aac46308294d4e1cb8fc88b2f1e943bb8596a41b1d0c315920ca6a31774334534f823647729a6c5330cd94d2e9a585db0ba628a29a5cb3d257b175450f4fcb9f96194261ecc3d0bb6174c53a4c3d987a17545304a95952a4af2998c01d00660eca698c0530451311e5de8397179529966988c470ba617545325317a6624c5a9a4c1ef0b11) (ReplayFast.packedGroup 6 0x13242af84f1107e07ac4df80391a6e06c43618693012a157c41f80391a6e03541b1855303621b0c34980930b5e05240ab846f065239ca69bc189031645e481a8e411c85055e126841d00c6157c41f80d500fa0d8c2a981b10d861b04358877304e216bc81a908322f200bc07a8157048a056411a8e6909fe39324dfc52520f60a8427584c909e207ac2af8d37107e492a0f5c55f0a6602349f483630aa626fc4e581eb1a6e393c69088b902760ca44c54e4f907e34cc22380d5206a420c69180f5031206c436186c90d621cfc0ac847309fe10742108d351c9b118c90d41eb829e18b42f889c1092207aa264c4eb0ab613240c4818f1c9a40d472d44c981aa41ec150808d27d2393c264803906c6154c0d8909f0d8913262ad84eb1a7213c425b8433137e34cc2658d21206a348c26491a51cca2702727c0d520f613ac15083630aa6393c81a855b1cb239340d88e5d0d82348469c876108a6132c29e4e5d9cb20f9c81a89549cb340d42198d489c9f13ac21980d520f60a841b185531c9e06240d886c30d26397472c8d329cbb0d8c06a82a10aa641ec2758e4f031206c436186930e5a1ac472e855b099234e47c884531a6a0dfc280840902b200142ea80929cbb0d8c06a82a10aa641ec2758e5d1c9d39962808d349cbb06240d886c30d26396601c90fa9c9f10cc7274e4d831e062c7224b7188563962150ce4d098213ac83d82a102d605bc31290cd06d2210a504c25104e60a72150d1570a4a18948798b7109d6154c83d8e4d141213042198e5d206a059c0b7836306e60d0c73b8d49031a035403e80691cca348469c8d2b08a609dc3b9907f0dc20e7c6948251054139de6978e7707ce39e283fc069031a02ec3b3814f1a72349c26582fd0a7240ec27f907e9cbb05ac0b78e4f9a4639541f38e5c96e3156c7264a099c9a149431284eb09e23ee48a9848102de46d47278a0916e206ec5664a09812228b40dd8a08a36b30140488a529cb3116499a4e4f94be02446064e4187ca3902726d07b0a4a13042af883f0c4a197c72681670be205822d7d23707ca16ba726c16f02d60354046807d1caa39646918e4f22f2111c01c836d06d239348da8277031a1f5a8bec15f2127006c84951799caa39641f28d22a1f30b2c19d50cd917240d47274e03810201fc7014e6b8b02232a36ec1b7049e1b7236dcde51bbe1b6c6f14e699cd61084734509380620ed283dc87901de03b42fe506f806600c416e8386a0d3052c6f349b793e606b44db5035820a0512027c04f02653f9e230838907b5380689e83c5001f003c00987ae8bbf17542ef4a6987064d52533c58d07964c142ef4a6380ca019c1814a2f86860ab41334a1f8a3a151428a48038a3e1b3a400d06b145d133e2678a6f149e200c40085b5283e29aa23ac44508e9232e02f81f4899f20341998a3f099e298c27781ad14cd133e40688cb141629a4530848d065a287c08d813b058618d417186eb0c6e1bd43a683010b9a133a534ca6909e2299a534c80d066606b451f48cb919629bc6eb8a6906623fd431c8a6b0b66293a6ebc33103da43e42c24917822e12d2465c917119629aa48bc80714d90f3e2b883cf0b59232e2da8a4e917b04a48be48998c32145428c839126a921e6029807890db0d0c45e486b80be4f22433c54b276d21762c9858f1ea11fb695a929e8d3b0dfc226806901060644352869d0e6a40e4349840520f6055404c47db81ca11d23ebc06321251efe20f804a8f73022414680ce8f4f11341bf83c281ef03dc0c481588ee3066486646f781de156c9d844b98a3e12e217fc3450c4a4442030d22905fe13ec417813b00c220a4299866d069e235429a8635004a0b0c18086f70dfe1d1491288cb11a2147c24c851502a648c444245cd869e4d32266c0dd00ed0bfe17f853324710bfe01280bf23f621920ddc62d127d032e32584fa80c3018405fc8a7035a2352030d1790fda235403086610c5219443d387710aae11b42fa40618fda2354417864122f2182c30a8061017e148c81a40bf80c21854011815f0a2a147c3148643017e47a43df91cd10cd02fe16187b920cd018631486430ca21e7c3ab80bf002e01841a183450152032c435886d10ba1efc0aa907c819718a4328802320261e743a682c320ce032c1a781bb0fb64cf43eb41bb80de01b40b4816f1c01032e16186290ca21e7437a83010f3e1bb483740618c5218fc32186510f4e1dc43ce86f50f3e41a41a786630aae038c7f380610eae1bfc314886b10ba12447b882c521b21e4c2e6887880c31d3437a87570dfe1bb403082c305fe0c046eb8917113212447b8907d1f7a41ac86c84cd03760dfc226804704f6032a6ebc14f00e201ac6e485931bad3f9e484886d05863f9a9cac11d1fd54be6161940ea4630b1419d51798c8245e4914c025119d47a632182c510b945e646a85350fda14cc325864123d245e427b51e9804a23428bcc60b0c2a45e20f5c1eb1ef51fb632087ed0c6e13da3f6c6370c1648c446a81a30fd945e628f90358a2a008c32f834502bd409615a85fc9ff7127c2a584e89dbf01bc036861b0c260c82747c06f00d60aec1164b51858a19fa5a5c51f0cbd1a26344807690f70b2c1a882fe90ef08c413347a1856a17da192c07100de01b432393e70c360c923a7d2f922611afe1488683839a092a256c34322f1)))) (q (q (q (ReplayFast.packedGroup 6 0x100435a808f02b1348e69983510b2235f2409c7631236299c062802b1a4616b410788bf110634cc2c888131af9348e69190d70bfa35143e28085011222842ea87f9069609aa6a2c55b034e2252691c7631236348a699c089010e36546998d628b5b15ac31c85ad258249e2691d0d70c6e031c05e80290056375c16e8d450bfa156c6ad8581091200a400c8089010e500c295852f026620f46948d23066e34ba6adc6230c3e160c25b84d509e93516062802b1a2708a493c820e94cf021404491d704b12186042808910c11d8e48d87629293031412c8360923702f400c8078922b377c2bd8dea91bb085477347638ec644b489b48138112021c6bb83371ab51d8e6898813018a00ac107808b01121d8c46e8d831b62362c2c6895291bb00a42c8895710ea23742628147011602244a9813b2316351246ec591011600b400c8089123613b446e83b707be364c6dd8dc304f611341bf85cb14cd1d8e3b18591129216442e889528ec70314015820f00521d8c4ab8875122a246c0a3813b1a852456016801909da23741db83df1afd1d8e062802b041e1d8c8dd8d428ec70314015820f0116360c22680851a22021c6ad80891aee01a4063807b01f606443b18d870cce35f413e8337122a13146d9855109fe056c35a80bb01ae03646bc85f31b0936ce2ad8d8501b205ac7ed4915811235dc0438d5b1afa0cdc0168019111216cc1ef894f122a35fc27683b68ec7021c6ad81910116360c1bf844d005a006426585010a7e1d943b1904b0e5a0f0c20283df083a0ed46bf4db19aee172c6c54d8f898a05126c6c4c1076d36060448d8e9adf191c6b74d139a261bea6b7c20b0b5a186c18e47c186521f026a7d0532461344e689880d12b6022c0448d8f1b5217942e58db09a2744dc689832b0f81344e68985e50b55344e062830906c121466898d6f04ae3632409d015102617944284d33866e36ca428c0891b2a022c6e28dcd0b96256a409c6391fea1f8c198832d1026162c0438d63011236540628019005636040dc87210da240e46998d7303ea09344284d33811236540dc80871ac6021468d80c504a6214611e8850902700a419681431a9e0cc40448d95010a085c1098da104d235cc12788130af634cc6dc50158052442489b880d22f20cc419681431a9e34ce01480190296405469951798116021468d8dc51b72108c8bc80871ac6500c290852f234a16cc0b587e6a34b021c6b188d30f9a0554444517991d216cc464513792b617444a75111893e146a884c957018a00a4015912d041e21d46c08da70666050c6a782fd10a143ee019803105b943de10582b10452407413485fd0bee03bc9f0801d00f1434629683450fd1101e29583a9080e4542866c031094a057c89b50c1881a150c289509f81d202aa83fc56f03c2454282bc34703ca099a828c54b211d39de65b8e771a05405e1f28cd49e8f471412c4e798c42189427c4e7787ca3402739c77524a218142bf41fd836a07f2734c62f20a24b1a1dcc431077110d621a91329ccb17444e44e5d8a9e43f23e7c5d30f9d396e22e8fa69cb3278408d89869c9f044432c865b0c4a189c99c883c9c9b050c017820e9c87175c62b4e418bda17da703c5d314053806310862702362c3a6e7d4010aa1372690e84e89b5b17d469b85f69b334cfc9554d69813a09ba6b3c625069644426b2c4db1f590e3e1c7850d0835357e0888e4886df0d0c1ad836e9aab00748684d5382aa415a69fc335044d1b2e24f93c4853b285c55b82371619076606e8273036e00f4127829d0d9607620d8c55503610c8e1b2827706452d2e3128b4a9a6f4b548728fe2995b14742948162937f1974135404d809a4fd242dc05722c5040e07f81030a291b1629684c28d870c9c87b46c18902442233bcf470b223c022d7c5911c01132622a8cac88ef034c03b446f8522092a1ecc45b07b10c3e194820b044d0c06a05866c859b0c0430384d0854305a40b78e06846708cc6f642359bca37846ee8ded1bde019c858818901c2113481191b0846705ac72a41eb929e20840ea885a83b7010c12b81db07f903de26080f682db4e940964157868a060a07bc15701aa41ec15080410aa60d8c0a581eb09d601f431280f70ab620fc0b69035029208cc0c481b10d861a4c87d42339ac6357c6b38069088e0c2c1868d611ab60634140901682db03541b185531aa6353c45c844702da06340c48d4b1a7e0da41198d51084211dc40242339efe118c288921a82db010406a81b10d861ac43498095083a10846a88463243613fc288816d1a7d03de25b815701aa41ec150808d27d2154c1b1814b03d613c427585250abe10cc1198d551a9e063c22981b10d861b04358876101ee34fc88b818f1f2213fc29d40f79aaa054c07b91a5059908ce27585250abe10cc25b815701aa41ec15080410aa60d8c0f584f100fa189481a91a5046606240d886c30d821ac434980f721820254049830f08de01a43b982351b5214046d6446f9b9214046e2430f87f6373c2298dc4846b09341388235061e36642808d96861f091401781cd061e051a119c0d520f613ac81a815703d60104150807d06c6154c6b48d631aca063c034837f03621b1436186c10d2646a40498271049a11bc33b81b3046609146ae446f81ea47ec0a341eb82a2055e06a907b09d60a841b185250aa6) (ReplayFast.packedGroup 6 0xf8c3bd85d90b7533262c68279088e1b8439585e2941b379413c80e507ca13246f08a0d14cf084c6f34a0d9bca37d41f28279088e03946ef803d00ee1a1c347872b0e7e3aa42e987da92cb050c08281491bba06544aec4df1be5254e8908ddc92970a8c6f2493d819237b249dc59306f611541e54935a29e48c2496c34b013a061a350c0cf102a1a8487e4903857a17f4077822e91fb125c6e448df8562415a46ec1bd045d235e46b8253049e37fa46bcdfb04a23a6a469c5d714dd2326464896502362572464c115022e2832462cead1b4922fe8ce8e7e883f107c74584231be1107e213841f1bdd21e6070823e90eb138c430c14d19910ee602c86230c4a0e0c1dc4475883e11d22f0c87f04d909fe13f85e0908f277408d89828f6b0f9c3da4503891e3fbc281483d81da21e241bc3e507ba3702419c5d711b103ee2b585e50c7e03ec2d3481b8ba2176440d47f982521fe2403c20b04591fe61a4852d267110962eb85d3129508d62e8892c823f0ac4430408f891e5052010c2351066023c00c8085005600840168235023e14bc43a4235811e08d43fc91c6811f109404791db0c96202c8e584f68fcf3de47ef8f74884b109440387e69067021404491b6900f021404491b710e91f9e21282350052006409687cf908e1ef441b885708022312212c235011e192c3db84250fce1f3c42747e7846a023c2db88328f9b192c27e44258f6e10943f381a30f991f9e04787b7084a192c2db880703461f9a403c7b70f9f22b427e4425811e235c2da85b71276201c49a4235907a006401482df0f9e059c09688c5018e02f4042802d010e045446987b709d60f4c03c8233046a10941f39246884b22fc20088c8846b023c11a85b711bd08d600c80bd107a00a416f87cf02ce04b408a88d300f213ac0a288b9018e00b41e987b7003200a416f8167025a23148ea808f0c96022c0428089010e21d48e2833505f60ac41348861042623a4212823491a71f3c00c802905be059c09688d3034624f2469c11511b923160458085010e40fc469816f1c151f3e41e8085010e231445688fd02fa1f3c3f548fd907a231445682df0052006409687f910e9231641e82df010a021c462817d0a5a1fe4260940310e923163f385d10fd520f604782df010a021c00c8029026605f441e88c5010e0b7c0428019005204cc0be883d11fa495c48148fd85be00640148133010a021c0be883d11bb234c2e491d491a7022c0428087207e395a462d2570fa922fe8ed88d2915b14ac1d49402913b021404490e690ff0064015881690eb1fcc68584ce90a30d2431393a8902f0ac40fa48138116021421e408f811e00b401480190056487c063802d011e0f4c26d92068ec7094c1288e608d130ac42fb40fb818e00b42f2902107a5034e47885d312b5023e344808f225a0c9c16982f123d5023e344808f26da2292047c68923de023c9b688c4811f1d8c062802b041e1a248dd808f06c60d84069936d10fe0d4440980fb0b22053c75948138d1207b4409894e81a70314344836306c21d8c015820f011e01cc4ab887506620d4411580d303ca205c11b89528ec71a243b183311d2d034e042808901a51d8e2c58689011e021404488a50ec621fc2f285ab0ff6214412c8821129223141a8895b046e034e70b803901a6022c0448f27225e3c92428c08501120794178821704d11fee30b861b0b4d1d8e19382d305e2201c3fd4689811e1a243b182b110c2253c2fb85e512ae204e2d988e28ec7023c344876310411fee8e988208f6b00e42e084770eff1dfc3474763811e479c344c029225a050c34487b5018a00641b08813025a1d8c3fd883c8ec7022c042807b010e1d8c6ee8e571ca23954069803904fa06341f3844d0fad204e06287b5225a0d8401480850032021c0be87fb02651a263da80c5010a00a400c80870d1205f4099912d06c21fee33b90d68feb0f9c47e47c5818a0d823dad1911e8d1a260a88019005204b404280870d1208cc3da83e7034222aa344c019005204b43da86890f891ed601491910666050c4564689818a00a4896814306c21d8c19b86888ec702240a78e3a8d13053c71f41b7908617f207dc0630116021403d8089010e3bf47688e111e263a847888ee5036e034c01c80fb07ce0dfc3444677818e476c27884ed0aa1023e047912d0ec61fec43086770112256c4ab88210f6a229411b88bf0bfa1fd411090bb0b111ed63b187fb10c220844ad88a5046e204c3da82131b01204e0428089043623723fdc08f225a0ac48f547f9869644023facefb0b223c7a33bc08f256e1d8a047c763011e19dc93c8211102519de0478763018a0214044802b041e19dc5338f471292343c10e889d10a222fc68882530fea1fe469187fa9a2335cc2c88d6c917f36542c88d76913b2524044889d10ea22fc4a98817046e0d446c84d0f8ec6023c33b80c50056083c40689571af616446d34a678562023a33bc21f04460aec2c286131fea03141b0802b041e21fc46288a512ae0d4433b42339c1208ca428cd1b0b223442047c08f0ec621844a448138c7e489a3dac08501121a76428869d1a1e093c68a469d84a2094c6b8408f8116021403d8089010e299c48d88130f6a21fc4ad88c52376229469983511ac2364468b8db51b3a352c11c82370476035c226837f032203ec34e80bb2056)) (q (ReplayFast.packedGroup 6 0x378403381051bba01fc0838319098a13946f981950a023acc05d472380fe14ee3d882fb218d10260148023047a033c06880b51bd219e46f08067020a377403f8109063200c401786671be606546878def089e46a435186e12046092c6f190b105f60d841b182ab129508f633c8de10a761c8c6f181b9088604146ee807f063208f46f6846708d237cc6fb81951bf61eba11ec78b1be219e46f0853b0e46378c2218067020a377403f8319047a37dc23584651be637bc0ca850106fe1a9439a85c9081108f60dc8443020a377418c801b0192164c36c8d170e4e065411e8df306fe118c6f7478b8a761c8c6f18443018602d46f486791bc204146ee83190052116c861845d1bda37dc6f98593032a345a29dc679020a042407181a51be2117422c851b0a751ad606d8d088a7737740718df108b237bc22e8df30a02116c6fb817d0b5637840718df108b637b42c9819f13d908f6061878b00f2342205ac1051bba03d401780b50a761ad411e846b08ca37346f9423d8a761ad405a81a5020a377433c8de10212041c0178cb9047a162c88a8ded12ca064e0c9831901ea00c419b8d170e63056c22686df89fe106c6f7423d806202d40d281051bba01fc18c81930cf2378403380290046033c39886a30dbe00bc1258de3037208f42ea8fce9b9b37bc748833712c9343e20d84150a421452398c7311be6114c2278ded1bde1dee7c58d0e8e631b9c6f684471be21cc42268dee8e6312149aa46e789ce343a29dc0b5034a04146ee81930cf23784033807f0212041c18c8031197202ec29d8df30dce111c2228ded1bde139c88a8fe68dcf00c40838109016a04146ee819300fe0c6433c8de100ce069405d8029004614ec6f986e71be242d46e6453b9972114c6f6911524390696011802901a2038c067845f1be102d60828ddd032603d40118029005e37dc3bd80d101c6033c6f8845b08ba11646f68df31bde140405a87310f2e259205ac0e31be211746f984591bde140405a86b50ece05640d2853a8ef737dc33c8de10ef637ee2c78df48ef704146ee81930cf2378418c802f0496378c68b8107020a00c422b844b08aa37cc6f88ded09ca3e3a33ccd230cf11cbe2c68df48cf30424083802f1972083c33c8ded0b3b16742d2861e8cf332e40848107005e083c2cd8df7020a377418c877b0cf200bc0718df108b211746f78df31bea140439789658496378a33cc86f0cf234223bdccb90212041c017820f0b3637dc0118029019e2594684877b01de37c24b2c0290046033c0688109020e00bc10781051bba0c6433cccb90b3637dc22a858b00fe37d41f389650cf11c666f886bf81de3a4a18ccead063237dc13c8dfa8b431afc09f43199d5a09c407a802f0b42117c234846b08ca37c46f68df31bde3b4410782fb1ac20c646ed84cb0ee21afe7da87a6863300bc75682711da2083c65c810906320c546f486bf0e313b462f785a184e2008c014802f019e092c6f18273057a37922cdc59b0b413ab66f0827b1bc609c4391c02f04950bb6224853305da0c2c6ee8149098a138c6f683e51d5a37bc28087a70e463ace3b3853e9d5b417c018830b02920bb47568de51f1637dc14182171bc13ab613c8f8b1bed3aa60cd8965061637a2750c73f1a65361e0c78d869b93163c14181fb0db21c346e441b3805e362c2c581b3040a37820d9c18b005606cc04080831bc637bc14284611d373604749c14f1a1106ce141844b01c606cc3d746ab8506132c2c986aa8e3309f46f1404b84ea0384234818b00ce1efc2c583d522ca460c1bc83811bde37cc6f591a9233a1c640258df48f7f09d4070818b036a07ec36886d520461c6c3b387bf1be6112490a8555010637bc7d68fc5098a13fc29c47bf88d2136c6b2883f07a637bc6f583790f7e37d273fc28b20c5398604090b89caf408c3694e5587ba438a728c25b1bc538fe13c82a29c7714942614e1788aa115c2288ded199333246f94e1189960f22704c14f1bff21bc6844dfb9bca375e10b8de69b9b421c6f24dc98506110c2f14d0f88d20f6a48acdeb06f624523bdc2190ef63792437c21b1bcd0a7e1f6820187aa0e046f54011832e019417e800b0d3e40ec82c80110401002e005800d10dd0396072827105260a3c6f08de31a1e377c3908fbf053d370e1388287051237846f481b905fa1aae10086ab242d36d626d8df29b67376c18a8de89b6309cc14f4da5820e4eea6ced02700ed36460a78d8b8286376a2ddc4c5099616ea4a9c199032a254a6c3c4491f3536161b58de69b07342c6ef4d8180d603b40674d7d87ca156c6f84d79831a09dc3b94d77810209f434f4d7387123e3a6b8c387231135b66f3830d1bb5358e26f90349ac30f8c6fa495392a6376a6adc5911be9352e01e80de8b77051c6ed40df81be01da1e2c5bb078935166f282231bcd34ce0728478853f093c14f4d23861a379a48ac58d1bd624541ef91850b774bd42dd472f86fe1e5c397904b230a0f7c1f38deb217634221c7c463071d345e0408e929a1f343c072828307ca132268ac1b3037243146f142478b1e3444040800d1bc6433c147824d048d344613a80670f5e410c0d981b9049a090c6f14d0f9a12342e1108de68007000c0069106999335946f7477b9bea177e13c80e519920a7c2c684470ef61e1c2ef477b84f20394664829f0b1a) (ReplayFast.packedGroup 6 0x34232846b08be37bc6f98df1020b0dfc2658d61078500366f280e1016a376c0c8831900fe01940c986a50ed600346f081391bce0bf46f482fb020a056c6fb86671be6002c6f680b51bb6132c0c88031197214fc29e84ff0a0237bc209836106d2197c2aa842d1be1064e05a8ddb001a378409c82fd1bd2056c6fb800b1bda114c0ca41399bca04140058ded016a376c01180290326379409c8de901c2056c6fb80b51bb6064403f800b1bda0c6407a903b099606563338df282730414070802f032a04e44b24195801637b405a8ddb004600a40c9410581c2056c6fb800d1bc202d46ed8191001637b418c80f50062033414b82911bd2378c17e8337020a1cc409c415b801a378405a8ddb0322002c6f683190b2611540ca815b1bca038416782fd081237a20adc195019a002c6f6800d1bc2164c05a8ddb032203d414282891bc637a40dc8dc3066e0bf435584c50f220b3c6f986d101c61ac46f88d1f02b506560058ded001a37842c980b51bb6065418f80e10176379417e8d851bd10c7e0058ded08aa00346f08593016a376c0c8807f00ca0c6435186a520461c9c16780c9002604ec1e542cf801637b422a80b51bb6064418c807f001a37842c987b0832b002c6f68455001a37842c980b51bb6064403f831905f61ec405dc00b1bda02d46ed80f5004600a406880e3019e37c422e84591be63d246f7400d801637b405a8ddb01ea008c014802f001a02ec06880e301c237c46f28287214a39fc85a820f08b237dc6f982fb1bde37d42c68f488177065405a8ddb032201fc0058ded063202ec6fb8de7043637d4684858d21150a8e22e855b0aa102ee03f80b51bb6064418c806502a600340ca80bb1f661a8c36b93fb001637b407a802f052a083c17d82db0ee237cc3338de9063e0d5410b83651bc906560058ded016a376c0118029088611542238df71be20a5435f80ce801b00346fa4139816a376c03f8065066e0b3a006c153001637b405a8ddb004600a400682950272064e22184470e32033a09cc0b50016054c0068295034a162c05a8ddb032201fc0058ded0632379c10d908b1a1100369fd87fb0b4e1864087400b816a376c0328193197206540058de1001a37740c8831900fe168c6fb82090b4a162c01180290cd2178c233870d019e0344352400d821604342ce400b801602d46ed8139016a376c00582fd1bd20c640ca858b0326102417d8de7001a0dac6f2400d863203840c981950b16345c6f180b51bb6002c17e8de905f600341b1917a801b038468882a3001a24cc372440985120a3c6f28de301c2345a120c86f1bc1064e0c98d09032a162c05a8ddb003641a403c8223043608840778e171bca37846ef8df10f7e37da11ec0b51bb6008c014823c832b00c40ca83d4847b43940788de9214a0bf46f041f986323dcc6f180810fad065605a8ddb0036030c03c8e92801702d46ed831901ea00c4005844308ce118422d8df31bde37c40cc808301c640ec26283d70016119c6f980b51bb6110c0cc845b1be2038c18c84611bde020c03286a30ed211a46fb858b0bc5002e00d800b1be2064c7c98d08832702d40a78dda801700c41e98db501c600c41ea858b07a6128c26280b51bb60c6407a8cb90332112481d807f001637746f0810b0b39000e00187b08213375c6f041058d6641640dc82fd03f102d618c80f5006204146ee807f016a08f40ca8df705160a5c14882951bca37a46f18de101c20cdc0338109032637b43738df30ef637bc748844f205d064e05a81951bee0a546f081930522378c0dc83191ab607ea0c9c0b5032a37dc14a8de100ce04146ee82971bd20a446f1833705163794070823d019a01fc18c80f500621b4482c86b10e621a7a084c0b5032a37dc14a8de10522378c0dc828b1bca038414b8de9019a04146ee8109020e0c6465c858b222a37b40c986b703f5065605a81951bca0a141438de31bc2090436884090b161c82204c2410da202d40ca8de5050e37841428de3037224f405a81951bca041414481070bba033401883db09ca19c2120c1051bba02d40ca8de5051237a41428de3066e0a1c6f081b9047a033418c80f5006240e4358824102b6172c36f4195881237b40ca8de1016a0334018820909c60f6a204c1951bc210246848063020a377405a82931bd2038411e807f0632115435186e906ca038471f4409820a377405a81951bc20a4c6f4828d1bc60cdc6f4836501c21b7410a8dde832b03840ca8df308ae08f403381051bba01fc18c869f20961a8c81184091bda164c06487b100260bec1e584c50291102605a80cd21c106560ca844b08aa11446f88ded1bde139c6b9419581c208f40828ddd00fe0c6405a80cd006206546f685930a7508f608281891bb9065627383d2816b1c8c6f684091bee00c405a8457089637cc6f884e71f1d02d60828ddd031202d40148023047a033c06886791bc20c640178194816b1c8c6f680b51bde162c2718fe68e4702d46f784091bee00a4011823d019e034433c8de1020a377408483190062164c22a81890e46343a05ac4091bee00a4011823d019e034433c8de1020a377418c802f08a202d46f685930312065668b8964816b10246fb8451047a02d46f486791bc20c64018819507b6162c2f1878720b234540fd4195881237dc2288029004608f406780d10cf2))) (q (q (ReplayFast.packedGroup 6 0x2d6825873b0f35014675480378332376a001c0031bc9004e1f280de800737d408480030042163c2c88df71bda0a2c842400380963424001806d00de01c46ed80db1bc237b41f3803700a221cc17e8de91bce08746ef81b5007a01dc343871d2066004c0fd8df70172199c7088df280a3000c0258d0900e237b41f3806f1bc2036c17d80511bbe08746f3405183fa00f46ce4037800600dc038806f0b56199c90340378096342400583251b21000e0288df70042012c684815b006e37842d58283027e42b40678de30d6a0a2404087211bd21b5482c8767032202d46ed819705fa385c0014191809634241f68deb107e385c7a68df2806f056c0288df70042012c68490a5006e37b41088ddf01b6064201bc443050e0084005878d079a0f446f88193006e3ec410681b28327012c684828700421e346f883ef01c6037c346868f0efa1cfc2df84790c96154c27d415b82b604220c8c04b1a120f9c01e8443001644bc03b8def0d0e118c38e8df3079238446b685ba82b701446fb804b1a120a0c09f90ad1bc61ad439090330d0e056c6f684550271056e0258d09053e012c6848077007e080209fcdc90372378c12d81b51bbd04e61f3800680a300840258d0900220a2c6f880cf01c611a42328ded1bde42643929023225e00f46ef82111bc21c84728404b9a8a342c6fa81391bee0084035804b1be203bc028845b019e377c1208df504e203842c781b503f6433c82c824f0dca378c3cc828f1bd104e66fa802100d6012c6f880ef00a2116c06780e10532002c14a8291052e37846f18de906ca342c6ef86db0dba0b0417d82fd1b1501460258df101de37d4010806b1bda014409c8df708be033c14a8291052e37846f18de90e42416437286731b0504e66f6804b1be237d468590bb122901460778df5004201ac2c8858d1bc237dc14a9062809709046fa800b0096376c09c8051215637b2028c275088e0f8c2c88d330e76412c82c90dc809709d40708df50316012c6f6844707c616ba025c18b04ea019c6fa80e100a204fc35186e90f3237a46f38247044237dc0258dde827f11142248cc880a3020c6f78461071237d4010806b001632e46b28fad22ca3edc26b858b00a2377c3df92048273002c2aa90831be504366fb846b1be601a40718443037e071c6ef8de304e63984064895281cb3794070846908c237dc6f780e5037e071c6ef91991bc503962308def08ce37cc2348df701c2002c10780c91bfe02ee1f780ba819306640cd8db28177018c041827908861a6c3eb919d006e0e047d84013a0661c740648013230902d600581450286131427382fb1be61e541ab84ff20263772059c06f0f72378c343872b0042033c14a8df708a209fa008c0f11cfd00360108df4801700c40058ded001a3774008844308a611340d28df28023004405d8df3021a056a007cd5b001d00460c981911bc2002c6f680b51bb60c6409c80b3032a37dc2c980111bd20a241478de51bc603943908df10db21c9c8d6893b1bde3e446f540b3819a064c0c88de1017637cc0058ded016a376c07a80b301c603846f88de5047a0a2c142813f1bee378c35685931cad06560c981911bc202d46ed831901ea0a5c1488de91bc6065c17e90448273064c0c88de1017637cc0068ddd016a376c18c80f50a2237bc0418139032a37dc14b8de9032e42820cac139001a377405d8df30a2237bc27f8193032237840058ded016a376c18c8593002242bc6f485cb051e378a09cc0cd032602ec6f980b51bb603d405980e301c237c46f2823d05160a1409f8df71bc61a9c3968138832706446f080bb1be6002c6f684c502b6038c070810d1be23794066855b047a0a2c14285511bee378c2c986d324ca04e20adc0b51bb6062c0ca81911bc2056c17d81931bd2002c6f68d5b0322378405a8ddb00ca0c640178d170f5e378c0da824322f6377c12d824d06c640646f2415b801637b40c8815b1bc1064e0058ded016a376c0c88de105fa056e0c9815b1ab60c640c887b11bc1065605d8df3001a377401880831bde118c0ca4193817637cc0068ddd006203340c98083034b37bc0cac5110835064e0c88de1016a376c03283190d3e41640c98df7052242c46f14193801637b418c859303fd064605a8e091bb504e60068ddd001637b427f85110f2e37ba086c0230052034407180cf08ba37c205dc00d1bba14cc0c880bb05f600bc09c8de10526083c65c810d0216166c90240bb827237840c88293016a376c0cc800b1bda132c18c80f5017640ec04090771bc502ee0058ded034a02ea0c8c1391bc2002c6f68023005206440c980d101c603846f88de51cfe0a1c05dcdf70e5e02ea0c9cde9001637b407a80b51bb606443b886a9027237840cc84cb00ca0c6481d8d771bc60a340ad41918272378405a8ddb0332002c6f684cb06320bec6eb8de51bce038410d8213032234246ef803d00ee1a3c0fc87d70e4e162c9334191843637d41f38d0882b700bc0408964827304e46f280b51bb6053c83482231a1104e605a8ddb0332002c6f684cb020b1ecc6fa400fa27a003c1e5400d801a056c6fb80b51bb600a414581a51d36056c6fb80b51bb6064403f800b1bda019418c844308ca11ac22f86a51bde37cc6f88727020900360ad8df7016a376c0c8807f001637b403283191bca03840c986a50e4e) (ReplayFast.packedGroup 6 0x16ee20790cc8b5f035c504444b88961f6a233c02f08cd169e1a292188b4b1fe4880446188c21bea2d0c44d24b116761f78d4a82b318340ac459b888e395229fc52b23d914f628e90c086df0ca41b741c5838a39aa23bc03908ed0f3e32283ce8a77147c49c44e78c823972272c07d1c0510d60758434899b0d249dc44c983824f6a257c62d25e512b631c85a888cf006c98344618b864e0222dc6272781115646e822c88a3016c7f842438382090a148c2912285110e30a870a82b3184c30d815886af068c0d689b883670d5c58181b3035a2b2a217c351075510b61d493f30b0618642b786c512a24a2220cc34f1c95102619483708367456442b8855102a06cc58482bf0bfa121407584ad152906ce8088b110832481c58692030f3e158c8fd8aab08122bd431692ed036609ec55c441990aa215c2ec8a19056a21b41ae86670cca10643504409a5da190472e885510ae1024155834306e6502c3338419a34e175c2428ae28813190472e90111622215442b91fb240e19b41808aab161a2ae41a792030bb20b2c3cf8a190bae1bfc57183390462461a0d9c48d03650fc62f2878883672bb424881b315f50f360e0846e8797153487e43c98c7249e41099226878f0d2c8b343ab8596392a1c5c20b25050d5e1ab9207161a0e2c5718ad707562bb427584f115ea2c441e3839307322c242c1862d0ac2184c9a892f2878f0eac57684f1162213ac57a8f7b0f4a1ca41ab9207161a2b5c2da852507e211b42af43ab86ae481c586838b15c62b5c1d58b1109de2bd424693530c620f043a1874d09a204ec8968aaa87570e2c5718ad7072e12ac1ab9207161a215442b864b0c5613e432086510f3e1d1425a8117229226121c5c35706d5066e0ef819a86d7149c49443578ab617d442a885725d620521aac3a923ed0cde050840a864b174498a431fa22e145a18cc6210c761b2c30f42fd820e0b72176c46f04d10b3e02e8d8c848f091c46b8dfc858343ec1c5429f80ba13047e38132851b3a7c0a78d7a850b0a4c107427f8ba2297213dc2cb0f2509c608a811b1359096e08a811b1339094e31f85490bde19a209fc463027d091e04688d71d32095c752424187160f4a11fc01d005e04ba11ec02f00664cc48a583b6841b0bbc8ca4209908e045c08a8aea8403016486f41ffa12a19b20fec29306c107e66948d2b049e34920e3c44f232d004e0098447245d06fe0c18055030106ce1a18b4a834b0154958416381fe058a0acc38b07ad035602280d502d61a5c0ac419b928e161a0cbc391083106560f3926e83270aa4720419187563762084c1910c56322c37d81910c56322c084862f169a4ccc644862f03222d341af89230c5a31cc46a81090c5217642eb8a81188a39743ad8fe50d41064608490210c5a18ac63b862f168e4ccc63a86290cd60d6c5f086690a920d7c48689090bb229e40d084e113c5056e1a381e50d8504262f28108827f0e0c20d413986b643c2086c2371e450426084862b191618ac3168c770a8e2e74878834f09d63184493892b0c0218a42ff914913da194c3cf86ff0e8a0cec0b484ae821318ac01085e50bda17ac6458927192a033c24385d5212e2a12082c031003e04b2072c117023625fa06fc117023625f2007c00f1c3e38341278e1a819301f413982512085031613d8d168177047480284b48173148405bc627283502ce1a4891880a317445d3404b81d602a201ec1e924f100de1a28372801f003c78e82531dd5003e12b82511dd100362179163003e4a92005c0e321e9002621780ae8007000c01b40078aaa14f2001c0070212000c00380f11be20024262804b1a12138c26f8ded1be6111c0c7800d0502379c1768de8800f00240038de50016378400484c512ba09d4229818f001b000c068800e8017002c69181428013002c0a2400789c637b2002c03f07d6037a001c037000637b400590aa8007002c00180b7000d000e0028de11ab6012c684800304ea038409c8df4800f00dc6c7803700da002422684531bde001c6f94009800600140828de0800f001c6f8845d0096342481e800907c235f40064009800600146f082750096342407084c91bee37d414885911bc61c8436c90330e4e1a1c1e38009099900de6ed804b1d2500366f5842b0911001e00180051bc209d40258d0901c20f942238d5b000d001600182990096342400282951bee00dc6f8800d141a37b2006c005000600dc6f8828d1bc603840258d091bea0fbc01e82091bbe4594006403d807a01dc34686e91b6100de002828d1bc60a546fb800301c2012c6848df514ce377c11f8db10b961b946f7868b16e244a46f5400d837e000c0258d09000a0a346f182951bee0334062806f001637bc2e580b3225237ac02f8035070237b41f3858d041230d2002c06f000a37c481e8def001a00dc6f6400d800a37c4037845b001900de0028df100de00dc6f9845d001b00340674037800a37c40378df50006012c6848021019e117c6fb858d04f21eac0288de6800b01bc0018299009634246fa802107de033c01b80e51bda177c6fb810d08d611941078df31bde0bec0648d6d099616843d380050e4e1a3c0094037809634246fa800301c2002c05c8ded0b46119c23083d11bee37cc6f7820b040a051c01b80ba8173162c0258d0907de000c2ef8df708d611946f98def2132)) (q (ReplayFast.packedGroup 6 0x5e233cc61d093612740ee80b282f310f40bc84388b8b171462985db152d17162ec88d289674dfc9c1438d86960e3221fc6430a8a19b21fcc4910a6a1d4a09fce0713a9037e06f834b01ca04fc1c6c2710b8904fe0d0813e84f732642e98c488233175c62440df827e06b41c680df069613b409f811904f627a462e8b9918421acc33c8c8884f713b435381a104f504fe08c80e501be0e341a583430cba04fc5b58be913662fd40aa84ed17b2507408e848f0dd61bc43aa86bd0e9244fc47f84b307f202341c9843f0d7d04fe1c6834306960464072813f17de26c45b484ed17ae1c645f586b317791c6609f838d06860d2c0728bef09da2f5c5b489b1023219e633c917e84e30ac438c85f6827f09c41a1834b01ca068c09f89ba84e30d0c1a58119269e1d2c379811b1f7a09c2391d1df23b91c661a581e90dcf1b9c8bf470d8e021d1c8ee470b9fd63fb436146dd83462b12354c1ad1841171e0d68c888b8b27f42e88a0284f727640d4c11b0db104fe27689ac81cb06a413d8119027e039472485b50b6e0e541a583430dd22fda2a7c6410702153c1ea41a9871a039408c813f0352069c7de86eb20a61d54162893f0bfe18a408481550676173428241a98232039409f8fbd0de61ea413d80df069606b40d48652872b0084230427b84f606b41ca43f7a2362f6a1cac343069609ec0d189a884f7046409f82c501ca0e3413d83f702aa0e521fbc0df0696270a13dc27b0232039409f82c5071a0e56084906684f70464072813f1f7a1bac82982c506760d3c8a2875501be190433685330a0e1724615413f8686037c09f8b6b06961aa209fc343069604fc138c1a3132d04fe1a580df0d51046608c80df068e0d0c09f81a1158904fe0d18119868e0d2c06f897f068609c2072c27b068e0d2c06f8119027e03941a181ad157d09ee08c83470696037c09f80e50686045c138c1ad12e903960728ae6827f19741a1834706960e3406f8111027e046413881b30ba21ab2138c82f092e130c9e89261075e09c43e7839484e32a944b881a7153d046609f8111071a0d2c1a1865d023209ec138849709864f441d783f7114e0e5408a898887ef04543e44395a7663a144a381610db909c61a1834b023209c213dc11906960d0c13d8115136909ee1a1834b0232174408a89b8835316dc2da89f1007a27ca08cc1ad01be0d2c08d81110cba04544ec8497098604644f883a9139e174c4fa41198696037c088827b022a04fc4c7811b13b2270c0d481510cba125c26183930fc21f940898119058a0d0c2db8653249e1e940e881d30e520fdc1f9839521ee26da1cac4470bae0efc1ca427b81be0d2c1a3834304f617142e381151341171e1a58343068e06b413d45c5868e037c55983470696069c4b9413f86860d1c1a5813f04f6037c2e281ad134117161a18347069604fc13d80df022a069c559427b932e0454556413f871a0d0c1a5870d0c5e0d1c09f827b136225d4247906d25fe19440e885790ac21e7c4da874522d2161a13dc11d1586055424782cb0c5e19443cf86ff04f60cfc2e381b2827f037c1c6834306961c3431783470cba19443cf87570e1609ec09f8bd7135a055428485c517b904fe32e8343068e18bc1a5870d071a0b2c24b813f0366503c4dc470b891604fc1ab8bf2827f044432582fb0c5e17442e987190ca21e7c3ab86ff05961c2c0b4834f027d1c664d689b522ba26aa09fc33f0b9204fc5eb86410cda14cc283413f89860cd4320866d027e058476e470d86a21c2e165814b23811ba60f482b10b1217dc373d3e50bfa10d417646df8c1209a236ec61b0c321b6e0a0810e8daf17440d946d382aa4d847de425b823a1b6206fc6d3034213ac277838d06960d1c32e916101be25f44c3897b12ee19042a386690cda0a5c12d90710c56481c4c1425b92f61b5c3de879f0e8a367c1cb89790906157a06fc34709de0d2c8b086d309d60e3432e80df133a27843ea86410a8e19a433682c5052e0d3c12d86db0ca21e7c3d486ed0dfe1c54170833906ce074411882990abe09a422f80eb019d1b6e31586d484b724fc315920713b9037e2a9825b13de267c08480df127d096e36d825b134d1b6e36c92fb0d951b6680291dc8daf401c36ad20704111b4e27584ef071a0d2c1a383430da626b44dd92fb12e91b4e27586d50da64ae45eb8b67022a19042a3866d058a05547de834f20a91b562758ac3157e2ab424786410a8e19b40aa808f069e1d0c3aa90530a120cf42e481b28da713ac2778bef17be1b2c5b791dd0c82151c33681550e860d3c6a746cb9cb2045c08a8aee8d870d4487c46bf979a0e5c5df46b7a2323f640af46b59d2a053c6ae46a38ba230521c6c34b071a1a8a359c39b01751ac62e88b8a8d5b2bfc4c081a7158d19c615890a2871b127c32e865b0a96414436786710a2611941c646ab97e22fca354c1ad0d4f06844d0425b84b6495a1c6d11d071a456a351c3430d37152c32081fe8d2f41dc114468f86ae2fcc0d089f48d1b26a40d689c28d0f20e42894679872602ea339d1df05c919c624f86cf22324a3a322d1f909be44748b6460d893e152c40186410a76447494d84e88c03185c308861d0d05153e2a7919a820f041c0a345ef8c36185c30e81cd27c5178e0af85188bbf49c464c45cb99121744646439187223e2a2dfc3e3106d) (ReplayFast.packedGroup 6 0x33a01ac01700690e4600b8f7686333d3c912425b877618dc32b869504b60eec31b83cb0c421ec429087b3093e152c82890d7240e1f1428d83912536105418c84e900620c4c0a147b18d2a096c3d887b384b60eec27a8545225a1eca3e2c15f094e1ada351c545143e4e5c28b46958776096c29186950a460f1c13f4695878e1b321ddc6a304b60eec29087bd0d2a1ec62a592070c891a5612d83bb0f7a1a5413f80b90f611a5612d83bb0f7a1a5405c86cc8f7b0eec3df87ae8e1f0d14291870f0cbd116e2eb845a8d2b30cc60d8695201d191632086448f7323ac0dd4793802e190c8a4470f802e202c2a2860b22911c2e185814886770d9c118829923e9096e12d86370cae0cea2bbc1d1235d0cee12d83bb0676303c5b98c1117721c3c4de936d159e15dc0aa81150e151c3e3108f8d0f7115de8968b2c8677096c896825b0aee1f2c3de87930f8a0cec5de89c10e1b069c610433b891e1c3c5e08abb17862c8c4d4811d058a158c31981550e1a0cec9ae8fdc8e1f123c3eb870f02aa1f6c36187010dde1f549ca8ad48fab158c3ea47db834e2cba387c977138e1c3c4c547d7938a2b4c34a8b3102aa1c2a3c9c01711122de45ba8999155e507c247811d16f6158c97887928f8b005ca0f87c50df51f56165863321961b0a3e5c57704b618dc31083bb0a4e197c87f87bd069a0dac19bc0170f6e12043ad85fb066e20523ded36d04b51ece31b81fe8aef096c31083bb24e63e342bb86cd0f664d8c2ec8017091e28f43ff941f14b61c3c8968a1c8e1f158c16283510c664bbc3c286eb0e1e174438092c706ce21e419c47978baa06ca3c9d12d162519ce247811b0ce64c0a3b8c5d5186d096e12d87ae8aef1e4c5bc425b8d460eec3cb87bf0ee2096c3de8c2284b715dc4e587cb04b62b623e5c3430c4e3dfc0d18c2c8aef1f2c2bb8e650ba2068c6154577891e0d0c2939153081215dc12d86d68aef27244bb857713151f2e4e287cb0f9f068c61447cb9866123c2408527234e454c61885e515a61a5461782c5241a47723dcc5d914a11e5e3cb86a38d4630423cbc7970f5d1ece2ec8a548f2f1e5c3b883bb0f661ee43d887bf9f1a182c15882f323ea0704147c24b08de0a3c33547b98f721eca3dec5d118491ee693985d1185627240d38bc48f6730cc5e08c290f662b4c95c9257138a0444297834b014e01bc158818504d607440a98231241d1ece93981a713891e5e3cb87af8d9a09fe2ec827e8f2f0eec29380b70f2e1ebc3d8c5d10366272495c8c368f5f1204053880f05624aa489847978776149c05b8c3325f62b4a3cac69524ad1dc65bc85d116f910261ad84088b87029c136454189b616aa254c01721fe450493543bb8776302422dc5d118151036818826a8787174461b43bb8bae174c61843b5802e190c39990e50cd10cbe01784a883ab305c9c38c3283771514334419b89f219048b6912123f102fe00b819a80df005c05382f3054e0adc29781850ee211f4407840d1e3600bc809406b81e24292012cda50289005e00b8025066602fa012c017057606ec93f806f00d608a400b80250652219419783bb105d06ee037806b045902ce09480b30c3a1b1205fce8f002d01c609d82c3264d01b609486c4804f147c8af4023888e0f0a00bc8a70f2e06ec00b83310c4e0d240368027004501b601284fd0a523dfc3f48833118d009e27580be80470d2427c88ed09f5005e2e1802511b620bc011806d00e2044408a87cb0c4a0094470862b0ca21e743cf86ed017e221483582c503a2005c20388c704c2116a00bc52d0c4a18ac0128027002e23642b181d50cfe1ff47fb834b1efe0ed2038c0250b86236c01188e10c5619443cf86ed105e3ef4442406d8b86009446d802311c220bc97d912280c315048fc4023837620bc012807100da008c00b8655225a0184432912302660b0c9bc811b0dd61bc437a874923ba23443d7813b119e13bc24f87948f5f18cc038806d24820c0a3d5c2c325b5116e2ed939088870d449e98f74830306046a0817c8777074483642f386960eea0ddc80d114e110c1c981bb08b60bcc3cbc1a122c1116e27e91231c7a044493f802500e201b427c845b0f3e1bfc3a291dd11a20fd42a0849f02a622148ad86c310c9116e0128f7910ca190c91541bb9c7a0444406927f105e06ec92b9122837720bc406927f004a48ec71e8111004a13ac46781bb11090bce09483490d8a18741794443901a1e5c71e8edf00da01bc22180230f5613049ee845b09f11eae036806b11891e5e036806b1c7a1e5c89184c111891e5e71e8111101a49fc01288650c5e4032030c4f109da01823cad35b1051165e2b185968b7f16fc6e989131ed11b3661885d514b116fe36685bf1b951e4e2ec8a2c8f232e142ed8a328d5f0ea429586ae8f172054a0587168f0f0b14376906b25c21e4a3bdd07704cd1dc604380ce8ed3037c13747679c5a3d9c2118f5e8ec701f40418e0a8ea7143423193c4812f1114210847320f2025a39ac08100fa020c70c45038802140a398cf7709851c6e75a83651d550e8638f871b074111362268ebf089e3b0a226c453089a3b22397c4a7094a00d221bc4372265080e101822480ef01dc23b803b00051cae23284148e4f022445d471980fe411a35fd1f10c991ace31290e88d4f1d8c00141798a4e12042fe843d01d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac9a247f58fea20446dc83e91b8d26ce19a901d045d26b607592ba879f00841e749298ad64fe449449ab8c7e179437d9207271607f42b8404d8576428c31786510f3a1bd401b834f268e07dc83692a703a20444114804d27d126a631792f8933b04c40014947982a17545284929a0da2a522f1c51d0bc5235e11b87e68a07046c28146e783ca0ac446f826f0d2f407434b450585e64a721e8c5e707a216aa18ac1e9062a359c15886e681cb0394325850509f520be3118581128d1a1e30c85450d0e06ea3b6c34b0fd117fe95682288aaf09c494a45058c860084250c98321fe0f3e49480ce876b152406743598ad6489c1c0932e862b00842fa83b50bed077e49c85fc821f08bc184822881cb077c24b8359133a0ebc01083a70f8a3a144078141079e13040878153097a190c18a83a909d6139c3f4854f106e03942fe88d708da14cc98b85571f961db42ff862b0eae141464a85d515090c562a5851f23f1077e1ac83cf0c86188c010899d0f9a43c42a3854f24660c540ef897b105e1284189915a862b48cc49d831522aa456a18ac30b062a20f24cec359079e190c01084e70b12160c9a488370c3615b440785f7277e0504919866727fd260e1af85ed0e650f3e1ac86230ad64eac10583cf130526662a3855e932f152c88f4987a48616224c2c5291fa1260e010927912f74c440f7803492f315b42b7812a92e70da432f493d80360ebc453893c92e30d34476495392a6259662a85db1531257661a85d514b5229e9f986230042160c30c8613114d0c1e183910492a7174c2ea84ce8e271c4c3a284b51879252e4e38c1325722b524a3c4b70c3d24fe07e812d00b624f601085890b0a0ebc40743a5874a160a49dc0210f6716241d287b29273121423e80ce92673f5c9d2435986b2190c87f8395004205b42db85b5194a20dc495d0a311f924a641b88aa922712345a8435986b20e540b685b70b6a32944898d67123317545494913872a05b42db85b50c96244c27948fd8ba6313a1acc8fd072a0d6448c8c9a86b323f41ca8359123227e2493c5dd0e650d660d383589227244c62785d319490d661ac88fd072a248e5fb89198b6a05b248aca930baa3292489c193004224362738909906e033c24285fc91fb16dc0b648eb8bae2b82470cfd7275523762ec85d11531236e22e85f491b31d6c2fe435991b623641ac82bb004217f48ac87cf88be1f3a056c01b0159236e1a0864b072a456446c84fb065245cc15d835909fa17f424b86250c92008422f80cf01de240c11690b7062a007c33388fc91b30ca48ab48d7892e13a2231c4b908c6234a0dfc1bf015a055a46ac02722fa12e2469c4990a3e14662f180ff0a3123469db911d2221233e31284990c3d1b0e1af80ce825704ac3614439819e32b48a342018872080421e48c7a14603a420548ab890e17f2453c4510985222602f8d30910b192c27c486588fe17d23e7c487019d19e610586470b53179490385718b5216ac2b890da864b0c9433c47bda3f611ac3c446c3824600d229ec32905720dd2208c5430a2614f48fe8411254919e69c28a48864303f4190445b98d22c1c95c89f884ff0d0c359425b8ff219e20b6c45b0c6e195c0b6825b08b613c413f886482db116c896825b08b61b0c8ed863707961d6c0b6870d8c6e064c3de85fc82db096c22d86c309e2147c05b84990cee359c31b86250562064c2fe93b50d0603ac0ff86b704d2221444c930d02d91b0e89686c28cef481c33b84608d8713c46b384ed0f9e1a3444486c30e1922260d18bbe8d8705540d386c28f9f26640d18b768d9b15440ff445b8f9e09fc36687cf04b60d0c359845a8f9f096c36682ff138a2de43e786cd04b6189429284eb0cbe454c1a288a68f7b121435043378a920cda366c6cd07870f0c61946cd8f7a1b3412d8889119e23444558b631576045449f862b118d234613f84fb01be1acc2eb81a7180d233e36688649113222413f825b016e14ac22d88898f7a06845e046cd8f7a1b340d08bc68d9b233c36687bd04b613ac2e88b7d0366222460f48cf84b6149405b827f0d99231e2308bc28d9b096c27587bd02ce1b344538b788d9b096c29280b70d9923162178f7514a608dc60f47bd8f7a39944e248bb82aa4c92453cc33138a306c56988898c5a5042442c4990a9a130c8498ccb0bc521e699b83608c8b152c322431181820a54946422586220892439c35b12921fea437d01302ad21ae1ae84e080e318d403846c396ee2cbc60c83510d86470c1d54865978206b461445c38696170a42bc22b10ae089a41ec22b107a089a42bc0ed00f1215687d8240908f47f406780eb224d1e2e273878a8f2b1e54569473183a20ac41794017802e1cc2393c0170e4d1cbe00b872e88a3005c2284679802e19e2216c017085920de00b90b2847b005c11e478b802e1e2a419c017207920be00b8d709053005c4354011802e004240ac01720b51a8600b86a0901f005c4a34803802e396a180c01706011ffe00b8d368ffb005c6d642a5802e0a923fdc01728151f8600b88148fb7005c8de44cd802e13323ebc01727911f5600b91488f97005c9d74483802e120a16bc01705ad1f1600b93b289c3005c27041dd802e07723d9c01722951ec600b918e8eb7005c3ad4695802e450228dc0171f490aae00b82aa8777005c7d340cf802e) (ReplayFast.packedGroup 6 0x19343ce86f503661a144a2480389024b423f3c64b0ec713ec1a388ec8c2326a44e945ef885a1f9a037c34b00dd0cde2a283368a9f153c9c745698c2217ba11ec02b0479001e22480068363038c0d840b38ad21fe405940fb81f6118229fc0c31005119e0188466874b15b41d2449b80fe1d8a083c313020d035e24d853e8193035c064401387ca004a11ec01d047903860708d788017063c0054007831e001a0d8c18f036110b6456842c9007031c4014281809a194c3ce86f50bb226dc5264205840a189432584fb04c20a02089cc5120d9011e02386f50586298c08949b7945229f42178a38919317544644205840a22124c7c68f0ba21aae4c781a1250e1aaa4c7c9b5035a27c24c5c1a3165125d60d6898e8dbb1b744ba46d1835a25fa102c64b09f60b3410285250da2234e1a687e88f97174c55e46d1840a1b44373c395128a04544b546d1859a081496b82cd040a192c19a804d0366194c2d1879f06aa49e49f786ed03a202c412e92c71c4226540488b3c8b470134971865284bb4c744b642058c9613ec1268625059a192c19a804d056217f42fb8f331086156c243820504ba3d648d0938d1e4603840c78daf0b460204139806320c23d42342c1150ceb279c4dc842f134916ae7a58f5107ba3d5a2b4c7f90f95124e050909088c73d947b583e11ba904de4698415026e118a166c2cd068e1b9a166c28105a60c9c323820b0bca481c2d586850ae1089e9e7822685031bec4a4846083e704ec16641e38a524fa407f81568227044c37a813b1c960c0c0da828103f61b4433a8569092619fa059c12901661b140f981e284c7098c8bb433f85960cfa4c3d42306e5259622e845f0cd12576317862b16ad254e83592c71639252e5cd85351729065669f8f7304cd028e1a580a3032917fe158834711be3dcc0f285fe8ef71dec114493b80421d6c3f085f6925706cc5608ab1141e36ac55149238b06186427449158fc21c5a47ecc6b257227ea453c62f25d10bb631582ec91130aec117822d037a21ee14a85f68d0f085c2fc4353893e0d4c98f405180a22e8a1cac395144a174451443958baa17645ac412b80b600d2026c395009a1a1c09582391112013443d812b072a1a1c0f685850c363f0c45385d514ae06b451e48a7985606b45e2487b82da04ae1ca804d0d0e04aa3cac1ed0e4313342c2861b02491a1e0728435868e237c0f282b11ee626dc13742ed8c5a18bc5a4412b872a16d40728687086a0134176812b12451a1e21a804d05da14ac1d486af0b12048c45345b18ba62a6222dcc55122a2cea21ac395086a16d44a9443591121f32026c435009a0e5422d8ad50b622b4c390827111da1a1c3744721886a4d8c22dc435009a1c84296845b06961e52390c45b0dd210d40b6445b886a08e443d845b0c561c8243dc4350f5d116e21a839512b910d6026839501ca16dc2da843503662aa4583845b0a5a1fa486882711592285c46b8ab688b716dc2da8b070dd216d422d44358b6a16dc026839510f614b421a834b0fd232942da85b701ca14b41a587e916ae18bc328879f0dda23f42da85b701ca2d5c15892af05e5248e4e089650ba624565358bd111ae2e2243dc435072a1ba42da85b701ca2d5c4d489f88fcf12041d490a320923e7221ac2ed072a16d421a862f12a61c8602683a90d5e04444c344358b6a1c82176c5b50b6e0e5448a41af86961f9a026c2ed009a06bc43d84348d0f0d2c56a85b10d0e2b4a43dc34b0a521e563f4816c886b0d2c343816c835f01341768395035e304c2d886e918210be628e82f8835f01341768395129616c4158879504e206ba1e7c11d25ed0bb60268395079e0bb41a585290fd216d42db8395194a0ac449543cf809a16d42db8395079e0d2c491843510f62c1a491c34b0b6a16dc634887b856207a43f3c2f304de028c9f84435869610d4343c6231f1a0ac40f48d69276910d61a585b50b6e0e540728b57194a18bc328879f0dda495c96385d3022207440378c4e879f01341ca82ed8dd20bb20d7d17f03d209bc21a85fc809b06bc026888904710be63098686809b01342da839508b501360d782f90fce01341e7887a9113008444d90a30bd620da1e7c19320da07442c2861321fe0f3a43dc5b50b6e0e545498ca51756235c49147e78b6a0e54390c0e5138106be0d79363035e1c8443d906d03a203940b683950b12161498881930726158410792ff11121f9c5288b73182a235c5dc47e78c5e19443cf874520da07440b68d9f091a08e449d87e714aa294c4a3c54b06a51f9e2ea825516fa1f9c5e2487b81ca2cd42ea8a1c8e4306bc390894512c204744a3472181ca2cb495c898a835f16d41ca872110f6116c98880e5072a064c10785b5138241b40e888890c5e19443d487150f3e1bfc4e189c5153228dc0d78a8c938b17542218bb093872ff42ea8a4a911316142c482bb1f0e22249f849c196ba264e2ea8a2690f716d42db89148e4316d41ca82f908b706cc2ea8a1685f30e542da80e505f208244a243918326083a17ccb432572264a176c5b50b6e116a16ac9c12769078e0f18390847308e452785d314b908e62ea85db181504ae0108f9705f23f0c1d382d5025506be7bc87a90e2a1e7437a862f06a21f9c43d836704721c840d78fc0840b26cc19a82ed040a089a4e0c0eb04d526de80e82289023)) (q (ReplayFast.packedGroup 6 0x30f4389811712c514160f689750baa174c0d08962821b133405c808f03da16241c982cd086a18bc086804d0c9a1e7c2ea87451482245c4af410d859a10d40f689750baa4f5205cc4cd017201343258335011e043493c81d11252168a086c08f099a02e4282864b066a011c02685a32622192c19a862f0c9a1e7c37693ef09d6043496381d10721141605c804d0c5e19343cf86ed011e141493c81d1258e1842282c04d011e133405c80472622192c19a862f0c9a1e7c3768193041e14142d1c131119239d2282d3ef09d6215c0e892c70db902e604780470c9607a401e80b8899b023c26681ed016604962c2861b024913363258047011e07c49888249009a0cd479184e70b923d5404592ab24be4fdc20d894700690fce2e48f5483e307a401e81f10173037c0ca408f811e1f9c04780b9053b49cc53640b9809a18bc326879f0dda023c14e937925ad023e2b285d1011e3de43cf86ed053a12ac05c87d11fd60fca05cc29d009a192c19a84ab19d2098427e408f853a013431785d10c9a1e7c3a284cd0a0a26d408b84b5011e2fac5e0839701722f3a282c1e505621412266c04d0c5e19343cf86ed26f22b1a0cac2b103290a762668a73099a0a742d185d10342276a2d1c4cd24590a7614e8347099a189c91685d1035a4ea463244cd853a168c2b284cd008d168e1928565859a10d2268c5d3170d0a7614e8a73053a011c19284cd8ba213ac33a88d708b706b4545429d809a18bc326879f0dda0a742e88ae91fd604443e8884918750fce0d08980853b0134023829d0ba2037c32582ed03a239a40d684eb15fd0f5e75183e11b5d0a76026862f0c9a1e7c376829d008e037c32582ed856226cc137429d83a217444a98ac6808f011c4424281a5f62a9a0f8c1f10e4104961a487e9024a14bc9f8425d822e046c4bb425b824a1332122c091046e386a102c1a10d0901b612d806c821b0684368404784ba14b4026864b008e081459a816d01660cd43b68a1d03264c440868b12840b0134102825d008e192c14e8335048a0a041f982ed08b60f041eb445b9446064c988810d162d0f5e9f983d71ea10fce2f783948503192c023801509f50916023825d040a2d7414082ed13250436122810c85db14b43b6429d84ba192c059876307290a065ab85d116b9011e12e852d040a0bb4026864d0f3a1bd4325894505020a7419a804715762f145e18bbb058641b42b3830303a226dc0fb883c808f192c102825d128a0a0414e83350a5a0bb4026864d008e0fcc2b3816d08b64c440c98aaf20da083c4db81d11079116e3ce86f50f3e1bfc46243f385da0134326879f0dda29740d985d920da3fac61881d10222101c11c4047808e30d214ec0b30f5d0a064a2825d040a0bb4026864d0f3a0a0426883f312c2116c268856705da4bcc1e0804d0c9a1e742ee874d0dea04ec0f9829d09a5116e2ea8a4287e719343ce874d0dea02cc2e88bf717c604ec2b383c125e6134c0f985dd053b14cc1a7866e8503251410282ed009a19343cf86ff0c960a742b2833505024fbc9f9931103260f5c1078f5110ae0f040e8906d12550a062b28281053a159c4a2825d0a5a0814176804d0c9a1e7437a87a50e521e7c376845b078217442d18feb136e0e4c0a883f28b4710bc55a445b8ba2116a2b2c5a304b9116e2ea8a7a853b0a044a2825d040a0bb4026864d0f3e1bb43258919066a116c9f79311032609241078f2310ae4abc14e445b809a19343ce845b0ba2142c2b28b06923302cc2e889188503251412e820505da0134326864b0b460cd40d9906d050207444bc858527de15bc1c8c39110ad25e63ce86f518fe10bc5d645a38c4a192c1a485a2816707b405940478a162b540238c1c92c3142c564856517c91346176804d0c9a1e743a686f527262f9c2688bfc928b09742f7c34b0c4a192c2d1d3a909f5116e2e88c7c808f1e7c376879d258e011c7f542718752162212ec27104ba192c1ca934b0bde13ea12ec27108b60814176804d0c9a1e7c376896104ba168c4d486118baa281a2d1c1a112c109760d9825d0b4641b44a281d10222101c2ed861092c3192c27d827112f225824dbc79f0dda1e747fb92ee8acb41b4023894488b709c42b281ed12ea116c9a549959656174c59248038ba64af222dc64b09f6200c2b281ed12ea09c44ca81a108b6174c5db445b83da25d4102804d0b0a4c440ac85d308b62d941248a3f179208dc4d1c3c11e5d26562b281ed12ea09c44bc8238900715940f6897504e2200c11c4975a2a222b44ba497984e2159440185ef259923b6407858490070814176804d0c9a1e743a686f511da200c5f3939309a1200e10282ed009a19343ce81a1100525d64bc840691db320c5fe842f1761200e3a686f513fe279c09d84d18782134c26881f30a66180c1a784af0bba19ba2b2c271072a09c42b287e7a5be068496e46758baa28d22b2c271040a0c94176804d0c9a06843ce86f50ce909c6102864b0562159413881e904de10d44d945658c96159427d468592ea26222b2c7e705620814176816d0d0a23b44ca85650ba60bb4a08940f163e2c5458b860509024b442574565954e2aa455185650bae12bc4018aa0932b17444c848ed83662654a088b208d0b1f9c10282ed009a19343ce86f50d0a23b44d481a1205123b62e889e5136a10bc4d14685809a) (ReplayFast.packedGroup 6 0x64c988820f05ed0d1e0d989d3104e2cf2198c40f151d0c9e1978fd485e32e342008ba085d7156c241835f0cd90b3622f845d0cdd098e3328667095108ce30489ad0ac907b65ea8c0108022fba0e6cfaf222505ee32088670a9605ea02bc05704c505e661f840118e104be0e6828e802f04440bc8016816f3a740a78d74813703c4244408f859a4db40479273016d023e0478233013612cc0f680b7025e3e5a0f6c08f05e202dc0f693f7072104967fe8c7882473d447a583d70b55023e1938435064e02dc1a0812505d6048c359808f09f9048e09282eb043a07b419380b701360d0431390a30cbe148409185d90bdd0bde83d8228824b0494178c09b0965049605b8975024a13f212dc8a52126178a0eac88503a902de05b825b046708cc17842cf8ba6315a12dc09b26da4afa101c8bb1951079696a88791fc505ee94d8352816f05ec119820302f607941a380b705ed08fe86381fe816f0ac405b423391be064c300420788023afa101c17b064e17fa100c20f050a096a0eec23307ce218a0bdc33103b902de05b817b04dd077604d92be82b73e0c80f866a82472fec0d68c9e8137026c0ad88028137026c7cb88030136048c325812f83da0c9c17a805d05a6081c4ba910b025e00a40ee84e71206033a0eec1ed12ea13e2091c09b1f2e200c169809b0c4e190c1c381ed064e0bd402e83b30c4e017409184bb0c3e1fcc40740a98d4e397a04dc2cd10060b4c4648a6d120e02a404d802b005a15cc742409b8a5622f432482d30c4e260c27388c711c21acc92680cf106e24e421e91390cfa026c1d1803503ba080a054c803120e29b446487af24e61edc293848105a6189c10082cf0afe08fc2dd80a88f5f23243d742018c920b4c31389172426080248bc62705ea23840ee490794da032c40187b70c8643fc474c8372145235e10885f691ab00b41db94028b7716ec2b991fe840f190c1af8207063923160d688c482bb472c0ae48c986820c9c02348c78a3e1912462c1a112d11fe63fc88c5035a27da462c7f913751b7e11186de8d471d6c114414d848e053434e46758d4619d469d43d9a3460f642fa48c1a79e17da45fd1a1043e22aa167c4c1059d0e4698883908faf1f5c7d048bb975e08dc54b48a5a64629a446a47958f2a2a6a44ec5d11955226e2e88c98910b221444d8c6c8fe71fcc483489b872e0e6c629488587320e6c61f487d904208dc452483d808e12ca401c341008d1fe60d181a117e91fd67948f3504a2388a3f3c0ed04dd1ebe27a913b09f91e562ea8caa8eeb29bc2ea8c588ec736bc0a78eb08e532a242ec8c928e433af41ee8ec48e2731941cb8c4a8dbb0e641cd8a608da30e641cd8c388d9f1304a1446c18ace4f0a351c15112a90a86119886307c20a84001816b1ca5107e20f88bf1cf9093e6ba8da3049e366a342c031076d19d60a58d568c231fec4c345ef951228ac51d8a9114fe22ec4b745e18a4a3ee22e4c5c90b1e16447a945c99e0a163478745bf80ba0eda2d1c3e11e2d15fe018801f025d15963fa85be8a0b084c99744cda302468c96a44b58a3a1a8a207c5d115150fce7a98f0f0b223d6a167c05d059e00c409743bb906e17f21a4c5230fd10c9640787c51d0902a63608fab06d5005e20388ad075214ac9e8844100ae005c83f80a9018603ac20d8fcc85db00c40af42d78c8606ea14ec62b0c5a2f920aec9970d9e103c0ae80348503190c336425b852a19aa12ac089010a17841354205913a1d6c6b480ce83e3109447440a381464fc20cacc3b25724a620bcc3a9004d049e46383ba821b174498740b98346291a059c1270242203a036c75b04cd011e03680b31656509405c806d016621f43ca806d016602e43258047021a2c84988824914520134329879f0dda0cd40d98f2304aa41aa086c0df03d200f421a8194817301b40598b59072a01b40598b2b284a0ac403680b301720794179931a817301b405981b325f6359c5a240b38166043405c812500da200a092c4810f6e05e4851889b21020af423280ce81731594325804701be02cc036804d0ca61e7c37680b905d9043603680b30d0a08144c540b983a207a42e8899126522a9a059c06d016602e408681ed0b0a186c8e7825a821b01b41ca80b98aca02ce059806d0172175451092fb140902e6026864b066a011c05c842d27e6064c0e784e7082a0fcc79140b9816601b41ca40b380da011c32581f11ace17441408b4080270dec009406d808e01b4047d03721e101b6047868f064a043416680b9009a18bc047864d0f3e1dd4023806d016607b409240b381720a74086406d809a125c05984eb00da04a60d68c9c80db01b41c987f9025202cc1a48a6d12a20e8c16b81d10afe158c46e4325821a02e4026862f011e19343cf8745149a13344dc832517ba045c25a83930bb23e5c5fc43258172023c526810d064a07b42c483a9237d1336086808f017223043ca8324821b02e4026862f011e19343d487150f3e1bfc376804703660b0c170810d099a14142219379172114169bc8a74899b13ac2668443035a2e9a266c1ad151d04360d98feb022229349bc92c917ba2fe493091be8173159402380df009a18bc047864d0f3e1bb432581b3258e0744176408f8c5e133405c808f03da16241c982cd086a043402385050c9617542e985a309fa120429389988b47))) (q (q (ReplayFast.packedGroup 6 0xa5c24185f08393023c0d9414d89824f7205fc27504ae01f403484472085012e02580bf0e423b2a05fc3df07c63ae2025cec51d820fa475b400f8042084c0258623001e0cb431b82011faa007401781c9017e12dc3d99104801f084c0258021001e16142c486130ade080425084fd07520c5495f404b8042085c025819303bd02de25b83b68097023c94b400f809a192c00782170436084c0fb808f066a0c2418680b7014605340258ac6829b249c0e5808f11d502de047800f0c960cd41868309042e086c10981f7016e053439985dd0396214c0258600839718ac2cb9202816f192c05b414d811e2b1c85181ad15fd02de47083028097240c38d814f1b6d003e10983290096098c11e800e80970ca419982170436084c04780b70396012a054c14d0d4e02a2025ca1b1ee607640fc814f0d3a015402541f9829e052c0fc41d994360764123887b041d091e00e804b8bfa00dc02541d99ee6091c72682950e2e05220e5c3291ee6085c1099088816f0ccc04783291ee6085c1098369016e099c50d40b786520a14017905f1ee60d8c10b821b0426072c05b824f062207620e5c329050a072c1098585011e0ccc587800f0b662b62188c14f049d003e199808f001e2c2a0eccea703b23aaa007c21b009a0ca41318333042e084c0074303a14613f2007cf7303ee023c00788a7060608f605188e10b120eb411e820f06224562181caa7145e2854127814f0c9a1e7437a8302801f2c2c2fe8a2f0b12413c0078a1a86070c0c1658ab490df21bc50d4945868a188c7c245058ad618e428248a58dd20ab40f488a48afb2514529857d18361ba44a28a53183e15f460d86231f1a174c60249458baa307a49fc33322e524ae182833485fb184c30d93ed27d5070e0e182fc9053187c7d7810b105124a69528b7126550bd617a93dc809f061c0c180ff009d08fe31b823e8b4b11842d2834b1035247e90e91030be9215642a83d2923303041b04917865e3eba342c01b0d09241e908841292071c6c1b2814f1b4523f606090ea91db0a247f1468d8d1a068c0d08bbe8fff17cc3ff4321820a04b43e2832088b7116c5244227a796089a470c2710145237e20380a291b30ca421e48d58a4a157a464ce3b09f122f6017801b03e922ee78284531e150f6e063802d07b600840448957123e238c4d1887d90fa256a452c2f3014521e63108f8c89470b6c25144a18c861282323c2eb0be10d6632391f704160d6221ec2bb087921be53b811d12dd218e1a593588d4f000c35382571ccd0c5e26c831690072a440d1896e8f7b1ef42a891fa8f5f17742ca47418762159236dc48d0c621d0217ac2d3221a0bd229ec78906b614f43f0440b890e027c20544a389461b6a175c64305d51c4e4c184e712722362368c01911a916ae13180468a9b12641c8c54d281906fe9429012815b06fc056901284c70d1c17f87cd068e0aec3258529006e098c6b385ab0bed00562e8801484c70aec01b835d1c0a1b4413183908da314a42d5902109f11a5e2ba8a6c868f0d1c02346658ac612ba1a3c3470c1316dc2bec57502d90d1e04785d1068e199413f86530f3e19940d983470dda15f430490731fd515f63a286ed238a0d0c1a389a513be41ac0e8857d09263f243c589e68ccb06cc2ec896d147228a41658df88c130d0c95c86b3168917fe2e88a38868f023c026834688bb016c864812c884b35544654195811e028c332806d15be065403680a30cca03944e88609170d065603680a30cca274456f89a9167101b604780a30cca174c2ff8bad00da03949518c7f13f60b143168115200501b6047845d008e19240ca84970c4a028c212806d14d9065633280a3032a4a8a33ec0df069901b606f84e700d919962eb845d0ba22f4c0d089d28c1304547244601811e118456445ff88ba011a2f1c5e315fd17be04884011c690d1e329879f0dda175c1a345e393e2209c5a943478ba20d1a187c2bb061d16ee2ec85d7141516ae2f58667228e21ca22ec2bb08ba28bc34b91ae817f007405f41f38c6a07ca21cc0870871161e0478d3e895324fc098431185160c420c4c0e31b0d02fe01580be81ab062406a445d814629b221ad209030d10469618668872338141a291fd090e0e421afce050a5210440674195832a23f212dc49906be096c22e43bb8da21c4a1c3c29706e50d4e87d92108117021c045851682430d1447c40d985621dea051c38701b2359c05140d9870e0eec06c85870fe602ca06cc3bb01b20e1c1d783530c9601343f988ed024241ec27d81410ce90eee2c483bb009a0e4c532865287770d4c32180d9070e192c1e592ab10ce13ca06cc38706a6260c294876d0c861fcc87f87d50d2a0eea04bc0d9012d0e1e25484350b5616ec2ea83868b5712a421a85db070f1ba49eb85e3070d12a62548435011e188c2d591708bc7069c98b45bb989a2f4c0d389d28b571ba41a6457f89222d42036c12f00d912a637484a88977006441b44a9811e013461e8a9507460e1c2ea92c48167186405986c4864b0ebc1d38324815b02b40f141bf8a520d140df4435857610d222ec35f004d10d61a98435087b0d6c1ba431ba7460c6a21ac32906a5103e2a591fa83c714a40f1886e80c3147403043d78a5a1fa21d1c11d23c64954326439188fe18421c3d2cb12d90d7e082813686a7011c2c492790576) (ReplayFast.packedGroup 6 0x1c0b381510622398c16980550641001e0008e0f01d23bfc0038f0b01e23c242aa844906a2002c75086c880170004707801301d23bfc07380071e1603c4784800503620d947808313062100060038f0b01e23c242aa844906a2034403e805d08e61ce439b873d0d261b1c08381b1012a0004021803900163b8c6bd821f1dfe0a6c04c401381ce0a32003c02300d200140738e0f0202001c78180f11e12039c707842701da3bfc1a88e7b0d321cfc2258f0f0cce03b477f8069000a004c30d861719ba3c041ba8365135e009418d8e9f02762622034c0071e060d440788f0902ce008c07680e71dfe383c2138e7b20121a6439f844b1e1e199c780837506ca2eda003c005002603fc1a880f11e12034406a8d7b01da039c77f8e0f00fa20fc7828069088e041c04b8e630082001c0498691011a1dcc78082790cce3c3a083c00502ce04060b591191d9d03fe0c6818b1e02041c74f40d580e6008e00980050c36185c66e80250519004e009802309b63c12011c0d51e06039c707804501e23c2421384c50b361c7c39686930045004e26280d51e0603c47848d7b09b63c1401f801281ab001426f8e9f0296398c04bc08f0202053202ec0f108523c22011c0e71c1e201473180d1012a03540b3816b09fe058c7674005800a03b407885fc800b025c70780f11e12017478284471af6008c20e8005012e383c0788f0908423c1c2138a691e0503560688805012a168407f4097800a039c032408d869e0d9407083751151019619d8d7a80bb01740328e0e80bb001441f8f0309b60d440788f0901a2109c02e8eff01da35ec09590411e1e02347f384751e0d023678180f11e12109c0468f0d000a0d440688cdd222a167c04b8f070876111423985532676203433384ff0a1e013418e8ecf18864d9459f80d5027a3a7a095c7390d26090c18a40978a1a1d4c7ce933a80bb00140788cdd0186136c14c91810482167c2fc400581e23c2478585550009008e1a880f11e1203448468476800f030412640059e16001478280651c1e01f403480f11e120d440c4800701e23c242248351004635ec0768eff04e63bec04b873b0e72412c396869300ba3c1c1bf84210f4e071c20284cb1d9e13fc80d8e9e80bb03c4784805d07fa0f34771405d883a109c39583831e05008e0788f0908920d4406880230e7610a4239402380e60d440788f09017a3374825828d02a20c4473180fd05a2131432484d90b36008c781837900ba130422882f4800f3c3c0958eff01da35ec1a880f11e121e6c39b8761000e0a340a884c5066d04ae03e806901e23c241a882790311019607480e7045900160788f091e16112403281991e0e0e240958e0f01ce03a46bd8eff04f2025c787873b0e561a2c218800482573c2c0788f09089204ac34c873f012d04ae785806503323c1c1c480bd04be35ec0768eff04f209cc7878efb0e5610747e283fd100a14847718e6302060704095425f81e23c242248351012e1cec3458476848701cc12f419981e23c2422481990e761ce4345872d0d26090c77f80e901da383c21088051cc6097e14684e305a1090e0788f0919ba09dc13c82731e023c3c77d82431c1e10841fe8ee303820df4781805f04be0c521bec37d1cf613fc280816702c23b3a12fc0c3017a0e0401a83d51f6e16649d242439df603c478480e71af63c342ce8ee304be090a002c0051e0506661a880f11e12034423984211c1e03a46998efe80cb03c47848f0b0892019470780e7012e35ec03180f11e12112406887370e320a346a68ece812f0d440788f0901a211e2032c0f11e123c2c224835101a2030c03e80971d3e01940cc87730d4a1cdc3b58473083a109c2108f031e0e3e6427f8539098a44d204bc07d01e23c24785844906a203041d684c507ae002c03180011af603b477f8fad1e0e025c126c24d04ae094477191431df50f5e1a880f11e120344061873708e6109c89a8f02875b3c2c0c7807d01e23c24224835101a20eb43b9937b0e6e13fc239841d08420f5a1d6c35109c6233207fce6301fe3c1a1a8c0f11e12030c66e83511e1a0fbc1f48d7b1e0603b40738381226a20fc77f8e0f07aa131427184d71e1615540c78e9f00ca0fd413c8f0f075a44521fac0f11e12112403e80d10e124dec20e842109fe0f5e7cc8f06875b09cc2b48efa86a303c47848f0507c63c3207fc16702d63b3c07f8d0c81e303bc078822c86770a340a884df066f0b447314315900a398a188cd7b051a054485f8e62861b18dc1b0866a8613331c32f43039f0623020c2c185046249f2179c72f275a00d2167c1e9014509d617983cd23e9099e12e89bd022a2b3a127c7b10e4e19aa123d4050dd108f6247811d213507e642481111f7a1bac37690530e220cec86c41a98f2a06a45ff81f9035a32820fcc1f9069e06a45ff8bb306a22d7c1408cab066e0b3a0fcc1f9176608f4294826110a21db45878ca7056231bc7008fbd0dd6414c86c823123ea390a11ec1f9047a31ba0fcc62504c207e211eca01011e2c3c5d9811d283a1bac37890530e9248c40a98155192e0fd47fe8c8483532ecc0d481f98f2a1ba411e41a983f21e5411e834303520f5c63741a9847a188c0d48121192d08f644e8ca683f3023c58741f788ca20e420985830066007c40b41d998c631241cb8c268397151430581bb0cda)) (q (ReplayFast.packedGroup 6 0x2c2b7856b00ae13c42b694190cea02442c8858d029635646a180af852a44b410740918016184c047805709e20354311861b220a3f1c2b582092026501a03bc00b09de184c02b84f101aa188c30d910500b23f1c2b694190ad60564991864b00a615d404680770ce90236277814480ef4494046809107ce01dc3bf85c08123053c75f408d9a6a052c6a840578016026431185830c263fd402b855d21ae25cc89681fe80eb0f9c1f68f5c80af002c2778583011e13c406a819723ee0f642c481d100a602642fe91fd0aca015c09882670afa107c56683191805002e06a80d30132002c8fe8075011e157c29286cb011a174c5728c4901e230fa046c6cb036632640578c7080eb0354047800b0bea17f4046809923fa034c2af85250d9604c40298075277902369e3932303ed01d67468e8b07de34d2005c08f00a6026406a80b50042002c29487e9068a1e4c07d81070fd20d2c03a829f0b12160c02d86190c2615b4059880f09f2247c9244075917244840c0817d280e216c2c4400b81a6023c06a80910246002c08a9342801702d4048800b090e0354292893d0156034c09181a103da03fc04c8487016a008423f85830c260c02005c4f90132034c04880d5011e04c4365808d024602d42a984c5033a053c0648c2703b201d41f38e811c8a002c74340c982f203242008ae501e31b6417840c9836602be36c8bb480eb113c03180831892326457e8c2703b2318c29c83ff00ea0f3c3b282c705910236069808f0d9604c406a80910246020c02980991a7206840ce819f089e07b409886cb1a5a121c06a86230aba24dc4b990f3015e0c0c6978d2b011a34a413e8251103a4062048c0d51252034c04780530192024427581310d9634d2048c4f900a6035449480c91b5202d4010848701a6023c311852527e624f47c780ab1b8a347404883df1b7603dc0834091939630340d08091178e178452f40c9816a0354494808f019205440a78e7109523aba064c0b500420354243847f011e041c3fd886d015e02d40108487011e041c3c5809908fe13e418086130b061fec43680d51252032407b8e328193063c07d80b500420354494848708fe02648fd83010f16184430983d906da4c440c985830492083c39a84f901ee387471587a31c2502d606a8929090e034c029809901e204047b78dd1031e018c07e812726221ba415d8249015e02d47a18f311c6a1e2c12880c914fe14dc544412781e20354494810100a6374407e848701a6023c19a86e9015e02d425040fd829e03f2080c0f100a6034c0478623024e0404294876d130a0c0c19a8d9b10fa1282080c053024e0354069808f0c46048c0d081ed025634ec09885e1020104ae08881690cea496c6b5412781aa034c0788487029e03f42ae8123034207b431187e906d243cc1a1812300c6020c0578303024e29bc62c8c49171a08dc3fa8403000e3c72093c0630106049c64c8a9d07f602443fa80071c3d049e1788401048a2a22091ca0313de10044ea410181a6121c06a80af125202d4078808f0202041e25083348203034c24380d5015e24a405a847f01320c043c5861309f2160c07fc6cf01fd03f6069808f0132188c294876d130a0c0c19a828109420c2c43e8ea681e3014c06a892901a6023c6d78f550ec6054473a855d053e03c407e858923ee160c3b69195016613ac1ed40f1820a04c40d28e2109d60a7c7c78f4b0246108c60640d381aa028c0f480d50132040407880470c8619a406984870fe61f82069c099020203c40238281069e023c06a80a303a201342fe91fd05321a0406984a0820317ac43240f180a603540518623130a4b3c080809923f621cc878814901e1040624382bf01e503fe07b800281e3188c029804d130a0354051808f0cea016c096802922b2402c0c987ce81db4f342c240538132035445f85850b1215b402990bb11aa0eca04cc0ed0a8e0262076c55b0bea11ac2fe80d509e2203410e84bb27e102662ad85fd05620af42fa846b201603ec3308667013220dc10e821107b60c6c02340e98a920aaa06ac4810be20dac3db812681a7220c3e488b51aa620b205ac02110421fc44ad88f10bde24c204cc7e10f6e028c06940978b1217f485d822e812b064c484409385760dd42fe85f7052e198c07786a0811b1b2c4ce40699c8e164471c40658cd202b430a835e809f4074027405d930624e42fd4055906e1c32021c52f0696029c0c285c2806700cc00f81f4807f18e48fb92791fea0f2402f90d2807300e45388c6720ca174c1238c38807317546334025837a0a5446b40238a8a06ec14b866c8037000442e83f28027138c996400b89c610ca003c79901c21b82002c4690be900060008e9f0296001c73140019e1a004c81a84c52242021c0028d7b000203946a6800b1ac6006c7828f0311763c241ef90e30e4a46849c6877d1dc600442bd85c90b79006e81a84c5000235340058d631e0a3c0c78583df016a166a009c0051af600040038013003601e2009ce630002002c8d0901d011e05f47868ee321063c0c2bd8145009213142718f0511760dec1ef90e304ba0e82005c05310ae087c9c64007800a35ec00087ac800b01cc0a8828d1cc603f4855807300ca22ec78281511cc60a3407e80db028a1314047814d1e0647cc01f8fff21c5000605e80050c2e000470780e71af6) (ReplayFast.packedGroup 6 0x5040ac93fe8153047c2738837262203f42fe80eb02be09240a680ef225a190c047815d02960c9416d829f105e028c3ba80a90ba62a720aec64309ce047c2308049106e05342fe892902c603f4075815f11b2023c0a0832502ba4f7491f41638a9623447fd415f8c86037c3b487e903c20a3c4df415d811e14c446941598cce248a0a6c11f1306243208fc11f115a052e89684fc823f047c3f9414786b60ca46b74145857200da09eccc10cbd04ee9ba8fa88257297c2d98a96824f1d3c7d041138fc2033c33582890bf5041e14588ec820b18dc36640b9918a02e44af4103873a1b6a080c08f066903fe2ee924481fb139c4c180ce816f03943294041870a02da01dc03b00810026075800881f714842a640f78a420e42078c34b040903b611086de81ab14840ae40d3823a123c0aa86d30b9a24d2064c00b02d902d60e8811111bd02660f48247014502569f2868908de155a048c5670db501ae9f2824700c2431443640658d7e00d2007c03d160a003c03588a520b900f6007893f00d5003e0d99221001e2c0401e806a801f0194007804d1609003e032880d0b1601ac007809915fe16cc568406595a20244035809510f225fc0328af70b1602d457884cd078200d40b081551dc102d604a806b10961b5c57f87130169025604a8add016a175c57f40b5812218dc035858b27ca080404cc1e922fe0ac417b4095a25a02460358b0501222b742eb82cf15fd02464258ac5160a0244315864f0dae2bfc3ce874d007201ac0d980470ace2b443218983012a01742ee84af15e2037c35080a10ed209ac0f0846e812b01ac4258299056e1a041a7891505022bc4299923c812341740358d670dd10166077805880d71e5c50940658c6e212c1e5809480930f542a7914c806b014402480350072023c559811b22560e4c8bf806a809301940e8804900d728cc2ea8ba68093014401a804880cb019401a8039134204740e8806b175200d401c80510b120e4c97b912d273d01ae01a8039011e01341d18ab2806b00d45d4805116ee023c559806b163618bc0488ba50b6a19343cf86ed255e4c4c46f4091811e044c559406b80a201ac1aa8051007a1e42035c03509f601445d2803517520394315864d0f3e1bb447081d1011e2acc17381110d5e2e141708607112a4fcc4bd931127de1d5c2518ba702a63df408a8b990fb6268201ac05109da00d2032c08f156500d65c98b77112a44b49f98b1b027601945d283d90782023c9f79311156600d403586eb104e268421692af170a44b45d3846717324f1c0a4820680d72e4c58d813b0c6a1bd43a681f326ba134a032ce970a0a49e2030c343056a0b548124049856206ba00dc545240e006a011cd1907be346a00dc80b0a8a17c400d80230c6e504c2f984870d41008e047801b0be202440248065101615140358643087e191c008802305f2033c077806109f2189424c84b90a76009c467882912560892030c5f11016190c011864705f210fc2a28091009214743228061108e196c18b406b8be201242a2851d033614ec5b88026803717c404880651016151428e92d505ae40840dd866f011e18542898fe7066a01ac00d8047035101ae0358293106603bc22a40918a8a147422c845f0f7101262a2836b009214742a281030be202640dd845f012212d204cc5f10a8a147430a8513011e041495240918a8a008c21c40498a3a012430a8a1f02e6488a024c5f10a3a151408180230376117c0248439143d023668083e119ed0126307804902e623e2024c5f10376117c2a2836b0969010602080491a31019603284870be1019604c800b011e1c3c12d8065011a21cc2a290d7012102662a2836a812343c427c4065811a151428e80cd018617c422c847b08be019418f408d8a8a1474046870f0122144c04c84590be102be02681a881331c3c40580990a3a072c7dc40998a3a151404680910a260bb420a4091894e057a046c3430a8a147450f8517082212947c0872a80ef4c847e9406d8f7a3d1a034c41d00d900fe31a823c8017002c28e80d500a600fc2898543280220dc8534059a17646842c4403fa4be00fa02bc5890b0615b44bd40538932455201fc00b0a3a03549aa92a50abd002e005803f09e2002c896800b00b2161402b80d5004a01dc99180ed011a0ecc1bc80af012213bc3258053013215d4047829f016a01a42dc87790e3a03241f38d351a721e3c69040c9877a0f14599813b089901a62c88069029e349a05ac57d07ce34d4693859101910096896802480ef002c02b80d500ee02367e3808c80ef002c02b805901da044406a83b300a6188c03b88b8815f016407680d500ae002c0298623015e13c433a8fc709de051c8b7863d060d00fe06a803e8123002c06a8091007f13c401f4091801644b402c80ed01aa188c00584ef07b202bc278809100ae02d432a808f20de0eca05ac05302a2369a057c05701aa023c14f4091801613bc1ec805901da035402b862309e239bc1d98077811e44b432a906e80b3035402b800b09de13c47e38059225a051a02cc07700ae002c27880d50c46186c309910500b215b4a0c856b09de05642b7864b00a6026433a80910006352405a8d391a42132c06485910b1a349c0578d3c8193320c63b8401188102d62ba87b48123014c00584ef0ad605640488151035502460a880d500a6)))) (q (q (q (ReplayFast.packedGroup 6 0x98c04b8f7910e1025e02d80970f3e1bfc04780d90dfe174403c40d9995e213204bc08f0f3e1bfc04b8781010602043c483f10bba01e428580a58ace173a035c00b00d5025e37f86ed00fe02040478097121e0cfc4114097811e00340418081104a217c96381d10b12402c0c9804d0146073c2158f3080f306cc487889e80b701dc02d879e80ef0034026865280b71bfc0478096801b01e4006808300b6023c05280e709da01dc3ee87e50f761f6406c8f7080ef01dc05281a1034622da073c0a5011e003403b80e710561eec0d3800e81cf029402d807701ce044c0d1803882274a4449081ad1165039e02d800d00fe020c3ee87d3227e03663af8707121e1f0a052c07909e201e403f8083014a1ae43aa905301b244fc284849109de23ca06cc08f00b604b442240a5811e016c006807f00fa036405287dd108a23fc47b40d9801a01dc03f807d0f8e20ac47f88ae814b00340d0808f0f7603643e940979056243c440405b80b6006c01a809700b600343e1405b801a016c052801b035a1f92052c097011e006c007814b0036023c08a800e812f069c02dc4ff001a01dc02d81a30f8d01e600687ef00ee230c03c81a71281003600688a3001a023c42c8097103e052c088884911de174c4ac4097814a003603b8097022e01ec31b8141267e053400690d725aa504c0ad80e712322052073c07b019e01fc04084e51da6039c18586b4801b05340a081170c6e188403f808102b200347f18113011e0d4c272807b26aa027c3f04113865a3b4a006c14d022e05040ac84e5267e18dc047862100f600342a59341249a3eac04f86c321f500360a6811702820564272800d0cce4cfc31b807b0aa2148c0ae8899013e044a0aec38f0c4201fc040861f02ba0c14769415d810201fc76c81fd1d9a12b42858fe70b263b520acc63702b5053631b811702b605040a6933f02b214440df415980fa020486b941306c20cb470a4141822e18dc03f8083010205040ad8ed68283045c0a0814d8c4205d40bb865e828318dc041807d0102056c70c4117810601f4040811710c605040a68e190936504c0b2414da67e218c08b8621029a139431b8879231a241a0a6c14110c6497496a414190c6045c43c84170c6e020c03e80811c32126c809802f051d045e1a5862111f2023c05381171ace05340a085d711cd050603f8083028244fa0a6c5d711c905060a085d7106905063af8707121e175c4454117811e01fc0418117112e2494426890f0e0a359c3ae913f11f5045e08b80a727ca18dc03f808301024d041478ed6822f05dc1e34097822e025a095c01b2681045e1a593a6812f01dc04784f109de025c08b883a812f025c00586d71099025e08d814b0fee002c04b4117915e23cc446890f0e021be4217912d10d1025e08d85d90296225a03bc077012e0d042788117107604ac3e981150296223208bc34109de188408b8141130a1eea0a0c4ef0682045c08d814b0f8604ae1a293a6822f045c35d86ef0e8e04ac08e8ff282572474420411780fe01f48b5409780ee01e604b800b129901de03c812b00ee24bc047885901b22414095807900ee0bfc0d187ee80ef023c0a0811700ee020c03f814d0a0e14243018f7102b213d417f81a30fb105662998083010213b4847888d0bba243c38187830b9e24020a6c7590ebe1d44383890f0fc6142c0a6889109da22320a6c4910a6a3fe4443407780fe020c41d84ed108220c4248853520fa01dc3ac88230ea20cac7fc8e970a15045e85480d9022e1eec1a2814d26ae20d20a6c08300fe3f841cb8830828321140a0890b09da23dc08d88930297453c4874141908a050447b81a305fe1f720a0d1e1112504b64878892825701e44a0892102562444248807f0106023c284803d0ebe1c1c487803482570d04276803d0072036608d90a8814b17544ac407980fe01f4047901110b2228c48787050d7a01e43f788ff02e224140888027014a189428f8fb9103d02962ec894d0bb60ea4477407980f2253404bc5d112b101e61a2834880b722cc00d88b6805745cc02d8079014a025c01580191e8e07d418740a5a01642ec8fb4097857617dc02d82bb00f2179c2f485fd01de033a03cc05b0576201c034cf4708c1016e02d843d1111016e8b9807920220aec1b1901d014a016c80e917300f2404415d8363012e01a4026812b1dce080c2d98b7f046e30da034cf331c423c8c44785af0dc61a4c7768069152e0ff485e8a1b14be10740b38115073239d43678f4a814b06a40268f331c423c8c44782730b5e28dc54c86e50dc608ec82c869303f6000410a80699dda0ff485e816700d101e61cf822680c313b4022807900c2011a03ccd6700f2018606f86b309d6190424b8625025e018203cc4eb0ff101166b3804480b7468407785fc808b0dbc02284eb131d01160f480df23b201140a083250b11011602d8e850ade01148628556808b037c02d8e8503d245fc1d7804505fa1dea02dc61b014a464c2768d6700f20b4c16d82d9025a0ba402d81950fd901e605284eb05b2037c24b86c5116203640f38079213e26b42fe40d99e36407406c40a581be189476d4079856201e202dc0df092e02940c8805b1e3501e6264826a808b40743f380788077011401d8002823f30b40d189ca8153190c273811f08c220dc02485f70152160c2c480570c36) (ReplayFast.packedGroup 6 0x1ac2ab82b103d241dc2c3406d8076373c03640d18142015a062cd67004501c61fb80b900e22f7a05cc09900ae011a059c4e701d901c68968bdd22362f6c04a80b325a5014e1618feb00e21bac29986f5083219b201ecc3d011e014c0d6803c80a702e402984f481730b0c05c81d10b120e4c9b440b985860b843788749035a19cc8ba8c45072e01ea059c6370076023c9fb80550052008448d8143016304cc33a40918586046c9b58c4725ed01d602b8047035201d451585d516c101d60478057008e4c44311809100ea0e4c2c48583269207442b080b101664b1c37580c525de123c95f80b9151103161c9858903a24b1c37585830ac24d2404893110baa023c02b80470c464bbc2ed848f18b2326405cc0d50cfa3fa2059c08f25cd02c604880750726160c2b0858903a2023c02b804725ce18cc16192c70dd602c42ea92ef091a29fa058cc87091a19fa048c02300ae011c98540758c66015c0238075058602cc04885d51802321c5da848d01623f22048ca7f01222a72059c075058618cc02b80470d3602cc54e86c1151102ce02b804700ea1a6c31985d518022ed464c848f1b3e02c63c387430e961c4482986f308864b1a03ac08f00ae011c973406d8076033c3f085f7051219aa02bd12d001602a401184f680a7002c054869a8047023c00680530046139c95580571696219c33e4057801a002c01180a9008e014c27684e72556015c05e802111c624c44ad894311e2122420084711ed9015e006802308c2002c054819309da015c15e85fd01de040422a405789ce033a011c023024d00ee2f588db21f9008e011803b0b1213049fe87fd0bd620dc011800b001a00ec2c484c127fa1ff42f585850ade4fcc0298d99075e14b417993b50bfa03bc9b7810f020900ee296803b27e620340298057075e130441793fd043a25ec2fe810b0301015e0058583016602f410e93b48047203433b84cd00a60034005806d22ce2d2c25e84bf0b124f2c0128221259e01d49da80d126764dbc38580570cea1a3405c818f004501d610e880c80db0034047834c8047008c22983e707be35fc6c985910189008e036807504a2008c1f68e2480eb3cdc1f68da080db36541f68f2a80af1a3423180b900ae3cb471782511e7d015e1f383df1b7d014e006808f0d6610b41a6403b8c6e003432180470c264fe495f400d801a190431b8126801b00ec1d482ff075e02c4005808f0c46014c02b80a909da183412c8161019a11843c5854f057e17f407788892622344c2c0861f03860034036804d0ce901b608f867503ba04fa02bc00b02c9014e1d383a90016186424b8053093a1614036897a80770bfc01d851f004e126428c925f026e47dc463800b27f213ec3098656807747dc00580cd22b217ac0ae926302ce02a412c878b057e057c01d85890bfa03bc0b1403b82ce125c261865d09da002c17f80cd22b217ac931920b015209643c5815f057e03440b091f706e646e433393ef0092162402b8221042602c407a8239054200ec0268803134e048c501823700ea365a01dc463031e05a40b5803b1b820544741403b807605620b5ce8902a2372a0acc06707c2114c1bd8d9b04ca06e40ac41699e2a168c6c44167801605740b2c65709f5058e32b800d1111057e49c8fcc82bb184c2c140cd819a0d742f6936680132e041d1899a800f002400340e1801203820acc00920550536004867a8297002434f414189f6011427e412d8a92093a093c00b09f5045e08e872305c902ae74b82170bca481c2a080aa812f4df411a809701da11f495040ed8eb61c32055c6370b51025e95080972022029204bc55b090e18841308575022e0ec431b90d72826481c96a85f3101a13bc1ec8161024a44b4047813100f603b404b82a1046602ac114801d0509025e4f189d7012e25f2092c683065e092a08bc0610c6e404489682a303fd044e24493b1246902962e880a481cf43fc3db88e881b318dc7fa92070bca156c3438570810306844f1407b80f605b400580810d522ef2052cc8d035a2fb2051c5ed054e17da050d3e50c860a3c2ab40978f56478458c408395fa06a44f78c791742318c62d8631023a2d443a1812481034044613407f811e2b6a03dc07b02d901f654185d5192101ee04c8a550baa309200bc64f0f3e1bb403d82e7002e01e203dc64f0f3e1bb4835899f25722e3a03cc04d0c9e1e7c376906b173e174c5c140778182030c2704031841a1894228401389c6004c0188e79221d0196032800e802319bc008855e80b7002c3f64043890e0284093402b8222010a006c1e905de04440e892bf009a400454a4009801a00241b1804700f601fc040808f00ee1e7c3d486ff0f021c54015850b00fa0d3c03c805b0bba174c1b3833d11160a6402e407d8056142c03b879f0f021bfc047800d00120d8c0238079124e016e0418081014900ae03d84608013003404b8009009a016c015926d10e1016e006809700b6098c1f880d880130034026805b2016003404c80a322b201f4040800910b60a4470d400980b64564805845f2622003404c8009010602041d2841b04923cc2051c00d010601f402680a30b1210ac8278e3481b3480c2854009801200ae047805b065200aa004c05b01b2188c090800d010601f4040809920164c4407382491c36002479840e7809a003206cc00d00b6)) (q (ReplayFast.packedGroup 6 0x1894313820b07a220dc00c80290042393c9c481350611000631280010012021a000c001055220dc29f80051b790006033802f0c42088c2718ce919ce00042c880ae800b1e340024067805e0aec3108067010e06a404581d10456427415e80fc81170ac40458091043a334c2c8858f19aa336c234883681231964311865b0c4a189c1158cb1000222f42c8919519ce21d409e406780ce0134045ccd9043a33a2033c2bb005e18840e8822b213a039466f8067196e0bec312808b0be6341c1418ebb20b213f42ad8d0508ae063c06d814a811717d46818cb700d239dc7ca83eb19ed021e15886230c42189c010887f03d63362017c21704320a1c32c865b0c4a189c6588087041e00740178133027a050c4304087842e0af4674802101f902162e881c880d301a4012816c80d3032403440779cd202d43b7406980ee05b402b803b00d101de0b6814101a901a61e18771012a297a032c68f00ca40442ba816d0736023c0d98009140602ec5da40658d1e00248088c7080b3003404786ac8013002401d40558eb601261a5939b0d41010e4c1834b00850026047800900ae4b6497d8a72801300243258140808703f427382b7013a10340784009801200ec0218983002a43fc005801b011e0d2c12a84e08087010c3db87f28087260c00a90ff001600243ea80cf14da00fe00d840a801300240058a73001600244b5803b00160394047800907464b6201bc5270da1002601d808f001600dc3db8008806f00ec4c1801521fe002c00d808f019e010c004d297032a074405b879f0dda039400440158c6e190c01d863f0352016401c80370036190462d80490c52182c02a806500d23dfc1c6811d007e426c00a403f96b6320401f8c9280d318dc321803b00b212ca032c03b011e40b202ac0370c8600ec02a4059801600da02ac63700b5012601b800b0c6e49dc321803b801a011a01cc5630ace32a201bc6370c8213ca008c3270401003e30e911921f64e82006c00f0132003c005800f001a1f32007c00f14da00ec02a8011001e00d40348259019a24e43f085f4806b0d14763809f2412131a007c049002201a41318055007600e401a800f12ca0d7402c80cf00ee169a007c04d08da023c166866d0a6615440309269001d00d602a80690022023c02686290c9a1e743a686f50f3e1904024846d04c60d1401d806503a20ab401a834f006d00d60428b53006a0eac63d40858dfe3f2c4a5808510ee4362032c64d0f3a1d343cf86ed00ca3f2c4a5906b010b2a9c57c8fd315e501de1ae896520624e643fd403980aa14bc053803b00ed003e0078c891896327428180388093012402a82ad006d012602a80590092030c3f091a680ef0d1421a815680b30d14043808523a2060a024c055068a0a943fd8377013a03cc11085a6802301541a2803b1c0a004402491fd0a920a944358372809301540088e050076156c03b804912ca0c02024c0550a520d14911401180aa00ec02c801103c602b407591fd0cce17d2008c5291c0a00dc02485490021016602a803b00b2022c33785490091022e702835d0906078c8fe809f076901661a280591c0a120c8fe85490cce0514067406980aa0d14204405985160e1a02ac0550686023c8128255056a1e84051845f10da1fec0ef8487032a1324959405580aa236412c80590a9203a404885ed0d2a17f202cc09300aa236412c808b00d2192c047836b0abe065423f8487084a0164180813b0c2a2322049c0550cba196415d81b681171e2c15f88aa80b3024c4444055857601a4026803b11b2098c047895d0c9619343cf86ed0bc613f427d8625092e19042fe846d1f9614cc334866d08be0d3c439805901de01540e882291faa0a12034c0690a7a01a4045813904a600b41e9814681230aac2fb408b80d200ec8fd835b07163eec0a34059954e2be44c08ab50596055437e4055a0d641b458e403b8076192c2a5801b09f501261a2803706e21f04155403b8092022c8fd826300760164048815301623c8402a409180b20124045803b23f6098c02680f50c16048404840f580b20124045804d23f6098c01d866d0cd202c42f58f210a460d3c131803b0ff602744968111126a2c7431782c30c9e1e7c376857705c902c60268091832a0744734810d16b1022e2908fb90116024202cc04923f6098c01d808f109e01642908fb90123183c30580f70a2a19b433487fb0566461c13a90ee80b347ec131803b011e4a8a024c03b14da47ec047803b00923e2407b8523068a096402692d9072a488c3b783010222027c0c340558a46145420885170c2a1294232866d082a3b1c3fd4049a3f600ec04786e725b100ee00d803b0f9900f6207817a807702640064025811e002c04a8023202244b401290c70c6e00ec024854b00b2015405880f5007a024408040f581ea06b44ca40f5966e174c5aa40b18c6e00ec896809500460094863805900aa30f202cc0190052008448d80b0804b009400582bd055244b402484ed0c764d7c10e88f524f218642b6891f09d248d40a1802921d9012604a800b01e900962fe8059004a4c442fb912d1a8e08a402483a5240e4efa024c1ef0bfa17dc22f810b23ee0122085c43309da434a080c7cb036503d601184f4804b44b42d680250caa0ccc0ff4025845a009411740ed8c62244a004d06b05ce05fc2e9800881ab) (ReplayFast.packedGroup 6 0x44b44068083129200c4000402da25a18dc2ad92d508be00b40ff8e05060203ac9f4402d803218dc0478657069a0132015ceef04ae389200cc01900560884406402b803207a4278808f003200ac2ae802f00fa006c277863700fe00b404783b10d0a01ec01b82eb05b901f61a593de805b00ac2ad84f100d2023c01687d100fa16cc36a407d811e13c409884ef0c6e156c336880d0e1619d2016c4f1011e04c4277802b0ab600b4034807d1a763a0c1f08e8880fb00ac2ad92d508be121c49d402da40e1332015c4ef005a1334129802a805b00642788069005a00bc29380250e8100b600c801b09de18dc278807f00d200b42b283b100be1a143eb402d83d2006604882af012200642ac801b09e213bc294855d0c6e19b487f808f0cba476408386370d8601f4016808704d900b6034901d086e159200cc019018e15243ff855e803301a427784f101320064016891b07a602741d985650ab617cc96a409d848e00da04cc107019d025604a82231019025627883b10aca01a2048c0910c6e09a42778095025a13c4a09801b010d025604a80ef2541025e79d83e31e6d025627784f10001024e06787b126e1024627784f1203a000600d863701b244b40008228805718dc047912d00f900468358fbd03a200aa000c001002102360008352811700047f4408780020492041c0011265020600082c080ff000448b407d8002215203dc001233d01e6000812e80ef00040e64073800223e2038c00104c101ae00086b680cf0004837406380021372029c0012499013e000928e809b0004421404780023f52017c00121a9007e0008fb88027000430f4007869612ca002c01d003e15ca001c013004a00140018beb012e004a001c003000e004c047802515f1000e0008003005e3e34003807e805f001c2ec808f1421001e0098097005e001c023804d0026025c2e384f10025013600980970c6e013462f84ef023631d49498052809b0d8c00980a5035a00946444047804a004a017d12d0027004c0018009018a00bc6b3807c805f004c00180091ace03142ec8a870ba22a0a010c8d904c5005e24a814c802709ec001889b1926501497e4003800601a2003c025169d000e0108003000e324c08c80130ce2005a009c0210006001c39440038006004c0d08017000a002c5f54013802e154c08480030026045400285b7209a06845b440138006023c00281a11585000e010808f002e154c4be89ef021219443cf8745005e000c00989d72516419c0e8860709620e6c93c89ea8007005c275802113de0134017802113de023c4be800306b227ac2ec8967002e154c08490f7056207448518078805f008401789e313de27b400b800713d617642eb866512ce03fc4e640078016005a001c08f12fa001c001402f805e13ac00b402f804227bc047897d0026495c4eb4021802e13bc01784f1008e06844eb80210f5644b44c64047802e13bc01784f10042001403887ab225a2c9a017c00501022f82010c08f000a2b0c0d0897c802f008400b8025012e171a010c005002e009404b8bea802f00140108bef000a023c56189b1257201c40238bed009a174c2ea85d1179629145f5804506aa238414e81d1002d00860108c8f000a02e42e54021804200bc5cf85d50dd228c2017c021173e17445cd4021811e00840d3897c804300840e8802f034e27ba017d06b0de61ea400280b7008d008601085df011e49e40d48c990ace00bc04185d501520354544402f8dd2008a010c195005e0084004402f834e002400187df13d617644b380450562278c03d867900ba27b4014c5dd0cc9000e0028003068e2d3a010c04d1abe101a009c1150236275a003c0771319001600680052022324c808889a800b0034808806b25f9000e17d80468003008400380050002196432d86210c4a189c110901d009e1b2c009821b05ee000432d826f0cb2188c3108309197a32fc66180030af6095c54b40218c4a0022009c6250c4e04c2003ce6d0c4618843128087090201a467483b119ca01344424005811a001400386210c4a021c26d855b09e5001603480070a66188c310862500260ec4002802107d60f844428cfd0ab649a41dd402180d2188c31283b10041004e0348013005100860038621005e022a009c0070c4218940098021005f156c27e40218c4a188427e80010bf6189431186590da201a4003802119f60e0c1dc85bf260203cc65d8cc500e6146c0b780668043001c2a98cfd000217ec67180dd083a018c2228f9f0e6e03843338cec8027188c312868500d2001c1f28e6d0902053c8418ccc800f189431180070c42021c01083b0800f021c049802f011a001c03483ed07c200042fb8d010026053c66840078c4218940038021890213f2003c6210c4a13f40488007089e4a6c678400788fe121c0008ce100c6025467c8cf70042001c40a8cea812b000498c4091805201a2017c069011a021c31186210c4a053c667802f09fa024467f4093811a021c311862500d239b424083b119ca0fb4674409187c212041d88cf4811b021c31186210c4a39b424083b1196607540268cb6811733bc67983e51965021e00085fc80e7405c66b40678002338c6768323197500be310862509c613e2014c073011a00160028809196900161ef83e71965000673c82bb0c46188400082b11079000600086590cb6))) (q (q (ReplayFast.packedGroup 6 0x251400a85eb090a000c18040218032002403a8012803303540034003804e0054047802b0052494c06980190a96000a004c46100120ac4055800d0baa0082005d1db0da100262f285f680030004005800d000f17440048006805700244374029801225ba013c00914ed00860048820803f002451d401b801228aa00cc00914fd005e0048a1a8023002495f400d80120044651800d0346280a008c00b0012001c0088c01001a12cc3f680170032019200bc009096609fc3f64013801212ca008c009002600440058ca28027002400392e50012004465180090ce2016a008c00d06c60d5a006c009011e06cc4ad8bb5058a0044600801301a20034003834f0bb21bec54e81a90f7e359c021803918b231c40818c8680270024008895b0026035423080748027002400385d9153a1efc3f64011801200440098d6718e100460048011257d004e0048011011e06cc5da82c523ca4b6c001803d190d004600489450f7e12ca006c009011e06cc00681f901421fb2006c00900ae12ca004c009002e004c0ca8271002e0034008801b0d55004e009801b811e006c00b800d12e20022009c03b003e006c00b808f08ba0084047801f0036232c16c81c500be010406586490025008600f8009004222c40654021803629b200fc00d0171006e01d8643002e00840ca81e9003e0ac44c1801b11561a8200dc017004206540f4803b016e1e7c00886ed03a20164835801a804300ec32586710281005e01d8021002e00340138011005204a45fc40298baa009c008800901960184006845a804f03140044021801a02e40048d6714d9007e00881f0803713445d640178f6e00aa008c5d7002e00443584017810a0b1430480110012005c92781d11ace0652008c069010a16ac05b879f0dfe1bb40728017003e174400d8011172e01843988b91073639ca00dc01b0ba2007c04282df0b5602dc3cf86ed002e26944f38fbd008a41d200fc5d1003602142d580b70f3e1bb400b802124ea3ef400f4021803616ac05b879f0e8a01a49008021010a1bb40728017022200a483580268053044400d85ab002e07440378069002e1fac15890f700ba00a44ff40279722007c01383931ce5007e39889a4803700842ba80310ba2007c5b6801b034e014200fc521003e005a010c0850b5602dc3cf86ed0f3a000c010906b005e15e40164031810a16ac05b80310f3d00be2d580b70f3e1bb404280210dfe005c008874500d2000c9b9802f0b5602dc3cf8085004200c63769308805f005c2e889df008a279a010c5d1010a16ac05b879f01ca00bc088927503a2005c3d28021008a01a43bb86ed11422e5c171862d0c0a0ac487b8bb100620172017c0170b56039405b87a500420114034877701ae00bc2e888a1172e18b415890f7176201742b1803187821eba017c0170b56039405b879f010a008429581d11ce60e4c0178440804316ac05b879f0e8a01a400193730ba22e4200bc021002d00b6316857e802f023c00b834d0012175c359802c802f206c2ec85ff0aea16ac34b802b0bb2002403485a50956023c05b87a50eee1e7407280310dda0cc42e888dd25b220643158563058a41ac7de81d703a62d44088848b01f2035c4a887c5006a13fc07d883700ba17742578595077e005a01ac0690c86000c1fc8a7d01fa139c029809f102100c63cf80b70b5500b61a3819503a202dc3cf86ed0bb220042dd40078062001c4fe81a117f5001e0038bae8057190c3c9898321fe00fc0674007805a023c58582c5000e000c8f28c6d005613ea018c4b306de2d6c0478b0b175e007c4a78ca9006a320423081a90ace00c4636801501da00dc37592ae8063147c2928031000500de5178231058a01e424593770e020ce41a7886c806b253c32084e70f16030401b8baf009600d42e28055206203c2025c08f161627f401b8003129e1e2c16281550096151c2ea8a970686018400f8c6d0a62045c0e884928097023c58582c5006e000c8fd920723662d6c0d4834f0c66159c91885d50e022a5c3c28061091e31b201bc4e70c82023c003849f0a96103c903806b239202348d540318062023c58582c5175d00c66408039193e0fe40344007800e01ca016c071270500ae03084b28033149c00f4001805a006401b800100d218dc0158564803300b42a4891b0032041c6c04019803200b431b802ba30644b432b89aa80332034110901d006e00c4000806909e20064015804b009a1b7403d8f451df238dc03e81db043606d478c407d80620004211812b1ed901ee018801900d200dc00084cf07be04ac3b3404d809601a40008037203a2034110802b006213bc00c8f631ebe133c02680250bf2179453d83c1152501362d985f90bca16c2025c4ef09e200640348001006e40744068221005600c402680970096133c1f18e25084204ac7ae404b901a088480e80691c523bcc7b080e3101a44b410d81491e2a012c0c580be809b0fa436e83dd1c623bdc7a0842703b606d410d8f168057013401583e907ba38c477b82571e8100ae04b802b07c638a412b8ef2809b013403d83df1e723bc412b8e2680f73d1477c82571c6d01367168f3d04ae3bd201bc4f1006200941d840318c6e039a016c02509de18dc0009207099a039c04a85fc8003006c01684ef09e2023c93d8fa31d46006431b855b0cda4b542f98025240e) (ReplayFast.packedGroup 3 0x7416e8005009d004e00184ed0006002c000936f001e064c1b0400fa022000a005c003001600940078a6c8023011c100400b80060094290800b002212143f087fd000500462fe80030a42204c31b83cb106d003e950800f0116000c2909281011e1efc33e84850c6e0094004800109ea1264035806d0a29003e9508001001e0044001863707960024089809b11fa02f40758049137e191427a400f800618dc0128009011e359c24c851f00d6226428a800f119d00460018637079641dc0ad828f03824a84044809301de1a8a001c00d011e006400185d5002d000e00c802104b217540098011003e006c01191592016)) (q (ReplayFast.packedGroup 2 0xf52002c4e70006004c0058637004a0004047800501be09543ad9167016614c403c8193009100160018637001e023c11f84e9000a00240088069004a3fd400b8015020e088c2b285f3061900562fe80150451005e031803300ee22f416e401592361c3437b40058006004c31b80250012023c0338685076e) (ReplayFast.packedGroup 1 0x912d001a001c06880018002000c005800f000a07942f58104800b003c00186370012023c2738011000a13540ff40118102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28521 : (runProg 6 (evenMask 217) (s28521,get4 s28521 0) p28521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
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
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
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
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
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
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z758 16)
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
  have good : Claims4 f s28521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4210,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,Z5049,Z943,Z943⟩,⟨Z1879,(R Z5648 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6919,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5285,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),Z5805,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3333,Z7149,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5398,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z6646 u116 116),Z2310,Z2310⟩,⟨Z3593,(R Z7588 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z701 u80 80),Z4946,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5532 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6811,Z2596,Z2596⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),Z5212,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R Z5680 u100 100),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4408 u93 93) u117 117),Z289,Z289⟩,⟨(R Z1206 u56 56),Z5316,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z7218,Z3386,Z3386⟩⟩,⟨⟨Z473,Z4623,Z473,Z473⟩,⟨Z1391,(R (R Z5427 u93 93) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6731,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,(R Z7646 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4972 u93 93),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1736,(R Z5564 u93 93),Z1736,Z1736⟩,⟨Z2657,Z6832,Z2657,Z2657⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4279,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5237,Z1049,Z1049⟩,⟨(R Z1976 u118 118),Z5720,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7046,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4456 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z5343,Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R Z6130 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3469,Z7273,Z3469,Z3469⟩⟩,⟨⟨Z535,Z4667,Z535,Z535⟩,⟨(R u126 Z1539 126),Z5467,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,Z6750,Z2428,Z2428⟩,⟨Z3703,(R Z7716 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u65 Z843 65),(R Z4994 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5592 u100 100),Z1773,Z1773⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6861 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4064⟩⟩,⟨⟨⟨Z88,(R Z4316 u93 93),Z88,Z88⟩,⟨Z1110,Z5258,Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3254 127),Z7084,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4506 u100 100),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5368,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z6502,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3545,(R Z7381 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4925 u100 100),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5504 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2507,Z6770,Z2507,Z2507⟩,⟨Z3750,(R Z7801 u116 116),Z3750,Z3750⟩⟩,⟨⟨Z897,Z5019,Z897,Z897⟩,⟨Z1822,Z5617,Z1822,Z1822⟩,⟨(R (R Z2849 u56 56) u63 63),Z6888,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4218,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R Z5196 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,(R Z5657 u100 100),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6925,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z5817,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3352,(R Z7156 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),Z4590,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z5404 u117 117),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6713,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3609,(R Z7592 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4953,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1698 65),(R Z5537 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6816 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5218 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u54 Z1940 54),(R Z5687 u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3018,(R Z7014 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z294,(R Z4423 u100 100),Z294,Z294⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5322,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2131,(R Z5858 u117 117),Z2131,Z2131⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩,⟨⟨Z485,Z4631,Z485,Z485⟩,⟨(R u84 Z1425 84),Z5436,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z6736,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3656,(R Z7658 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4979 u100 100),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1755,(R Z5570 u93 93),Z1755,Z1755⟩,⟨(R Z2661 u116 116),(R Z6842 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4286,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5241,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5730,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7054,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4472 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z5347,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2206,(R Z6194 u28 28),Z2206,Z2206⟩,⟨Z3475,Z7280,Z3475,Z3475⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4676,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1545 126),Z5476,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2435 127),(R Z6754 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3713,(R Z7741 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4998 u100 100) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5599,Z1790,Z1790⟩,⟨(R u54 Z2729 54),Z6866,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),Z5262,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),Z5774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7112,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4532,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨Z2241,(R (R Z6562 u28 28) u116 116),Z2241,Z2241⟩,⟨Z3550,(R Z7510 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u16 Z653 16),Z4930,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1633,(R Z5513 u93 93),Z1633,Z1633⟩,⟨(R u57 Z2524 57),Z6776,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z7825 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z903 84),Z5029,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5625,Z1830,Z1830⟩,⟨(R u120 Z2858 120),Z6892,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),Z5200,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1908,(R Z5666 u100 100),Z1908,Z1908⟩,⟨(R u121 Z2953 121),Z6962,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,(R Z4387 u93 93),Z267,Z267⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5824 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7170 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z440,Z4595,Z440,Z440⟩,⟨Z1378,(R Z5413 u117 117),Z1378,Z1378⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6820,Z2623,Z2623⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4267 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5227 u93 93),Z1023,Z1023⟩,⟨Z1957,(R (R Z5694 u100 100) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z7020 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,Z4434,Z298,Z298⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5331 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5990 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3443,(R (R Z7255 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z489 u76 76),Z4644,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1435 84),(R Z5448 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2396,Z6740,Z2396,Z2396⟩,⟨Z3666,(R Z7676 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u16 Z782 16),Z4983,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1759 u100 100),(R (R Z5577 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5739 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7059,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4482 u100 100),Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z5356 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2213 u44 44),(R Z6226 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4695 u117 117),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1554,(R Z5484 u117 117),Z1554,Z1554⟩,⟨(R Z2449 u79 79),Z6758,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3719,(R (R Z7752 u28 28) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z864,Z5006,Z864,Z864⟩,⟨Z1808,Z5603,Z1808,Z1808⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6872 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4347,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨Z2041,(R Z5784 u117 117),Z2041,Z2041⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7131 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4548,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1336,Z5383,Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z6606,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3569,Z7541,Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4937,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5521 u93 93) u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨Z908,Z5036,Z908,Z908⟩,⟨(R Z1839 u44 44),Z5632,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 Z2869 127),Z6896,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4237 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R Z5204 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u117 117),(R Z5673 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R Z4402 u93 93),Z271,Z271⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5833 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z7203,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z454 12),Z4603,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1387,(R Z5423 u93 93),Z1387,Z1387⟩,⟨(R Z2346 u125 125),Z6723,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3632,(R Z7625 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4967 u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5559 u93 93),Z1724,Z1724⟩,⟨Z2651,Z6826,Z2651,Z2651⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z5231 u93 93) u117 117),Z1038,Z1038⟩,⟨(R Z1971 u118 118),Z5710,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),Z7040,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4446,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1225 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2166 108),Z6030,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3451,Z7267,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z499 12),Z4655,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5458,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6745,Z2423,Z2423⟩,⟨Z3690,Z7707,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R Z4987 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5588 u100 100),Z1763,Z1763⟩,⟨(R (R Z2688 u20 20) u56 56),Z6856,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1095 54),(R Z5252 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2007 71),(R Z5748 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3205 126),Z7063,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4490 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5361 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),(R Z6394 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3506,Z7342,Z3506,Z3506⟩⟩,⟨⟨Z621,(R Z4715 u117 117),Z621,Z621⟩,⟨Z1584,(R Z5495 u117 117),Z1584,Z1584⟩,⟨(R u108 Z2481 108),Z6763,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3737,(R (R Z7766 u28 28) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z885 u20 20),Z5014,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1816 u100 100),Z5610,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6883 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4087⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4354 u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1139 7),Z5277,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z5794,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,(R Z7143 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z396 1),Z4562,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1340,Z5391,Z1340,Z1340⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6626,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3575,(R Z7559 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z695,Z4941,Z695,Z695⟩,⟨Z1659,(R (R Z5526 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u54 Z2567 54),Z6807,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3793⟩,⟨⟨(R Z938 u20 20),Z5042,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6901,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4212,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),(R Z5052 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1885,(R Z5653 u100 100),Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5286,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z5807 u117 117),Z2071,Z2071⟩,⟨Z3337,(R Z7150 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5399 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6682 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,(R Z7589 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z702 u80 80),Z4947,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5534 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6812,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),Z5213,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z5681 u100 100),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7007 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4415 u93 93),Z290,Z290⟩,⟨(R (R Z1207 u20 20) u56 56),Z5318,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),(R Z5848 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨Z476,Z4624,Z476,Z476⟩,⟨Z1392,(R Z5431 u100 100),Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6732,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,(R (R Z7650 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4973 u93 93),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1743,(R Z5566 u93 93),Z1743,Z1743⟩,⟨Z2658,(R Z6837 u116 116),Z2658,Z2658⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4282,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),Z5238,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7048,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4463,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z5344,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3470,Z7275,Z3470,Z3470⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4668,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1541 126),Z5468,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z6751,Z2429,Z2429⟩,⟨Z3707,(R Z7721 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),(R Z4995 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5593 u100 100),Z1787,Z1787⟩,⟨(R u54 Z2722 54),Z6862,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3255 127),(R Z7097 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4508 u100 100),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5369 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z6506,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z650 u93 93),Z4926,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,(R (R Z5509 u93 93) u100 100),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3752,(R Z7810 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z899,Z5021,Z899,Z899⟩,⟨Z1824,Z5619,Z1824,Z1824⟩,⟨(R (R Z2850 u56 56) u63 63),Z6889,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4220,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,(R (R Z5659 u100 100) u117 117),Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z6926,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4379 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),Z4591,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5406,Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6714,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3611,(R Z7594 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4954 u100 100),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1700 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4263,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5220,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1951,(R (R Z5689 u100 100) u117 117),Z1951,Z1951⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R Z4424 u100 100),Z295,Z295⟩,⟨(R u120 Z1217 120),(R Z5323 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,(R Z5864 u117 117),Z2136,Z2136⟩,⟨Z3427,(R Z7246 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z486,Z4632,Z486,Z486⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2391 126),Z6737,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3661,Z7660,Z3661,Z3661⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4980,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1756,(R Z5572 u93 93),Z1756,Z1756⟩,⟨(R Z2662 u116 116),(R Z6843 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5242,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4474 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5348 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨Z3489,(R Z7285 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4680 u117 117),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u126 Z1546 126),(R Z5477 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2439 127),Z6755,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3715,(R (R Z7746 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z5000 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5600,Z1791,Z1791⟩,⟨Z2735,(R Z6867 u116 116),Z2735,Z2735⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),Z5263,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5775 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7113,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4535,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1325,Z5377,Z1325,Z1325⟩,⟨(R u108 Z2269 108),Z6570,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3563,(R Z7520 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z654 16),Z4931,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1637,(R Z5514 u93 93),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z6777 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3757,(R Z7830 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z904 84),Z5030,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6893,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4232,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),Z5201,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1919,(R Z5667 u100 100),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6965,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4391 u93 93),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7172 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z443 12),Z4598,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1379,(R (R Z5419 u93 93) u100 100),Z1379,Z1379⟩,⟨(R Z2342 u125 125),Z6719,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3616,Z7599,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5552 u93 93),Z1712,Z1712⟩,⟨Z2632,Z6821,Z2632,Z2632⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4268 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1024,(R Z5228 u93 93),Z1024,Z1024⟩,⟨Z1961,(R Z5696 u100 100),Z1961,Z1961⟩,⟨(R u57 Z3033 57),Z7024,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4439,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z5333 u93 93),Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z5998,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z7258,Z3445,Z3445⟩⟩,⟨⟨(R Z490 u76 76),Z4650,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1438 84),(R Z5449 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6741,Z2401,Z2401⟩,⟨Z3668,(R (R Z7695 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z811,Z4984,Z811,Z811⟩,⟨(R Z1760 u100 100),(R Z5579 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2669,Z6849,Z2669,Z2669⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5249 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7060,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4484 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5357 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2214 u44 44),Z6350,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3501,(R Z7333 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4696 u117 117),Z599,Z599⟩,⟨Z1574,Z5488,Z1574,Z1574⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,⟨Z3722,(R Z7753 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z873,(R Z5008 u117 117),Z873,Z873⟩,⟨(R Z1813 u100 100),(R Z5604 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6876 u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4083⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z5789,Z2052,Z2052⟩,⟨Z3318,(R Z7132 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z386 u80 80),Z4555,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1337,Z5384,Z1337,Z1337⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6610,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3570,(R Z7544 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z684,(R Z4938 u93 93),Z684,Z684⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5522 u93 93) u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2556 u117 117),Z6799,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩,⟨⟨Z910,Z5037,Z910,Z910⟩,⟨(R Z1842 u44 44),(R Z5634 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2914 120),Z6898,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),Z5206,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),(R Z5674 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6980 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z286,(R Z4403 u93 93),Z286,Z286⟩,⟨Z1184,Z5305,Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7204,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z456 12),Z4604,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1388,(R Z5424 u93 93),Z1388,Z1388⟩,⟨(R Z2347 u125 125),Z6724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3633,(R Z7633 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z725 7),(R Z4968 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5560 u93 93),Z1726,Z1726⟩,⟨Z2652,(R Z6827 u116 116),Z2652,Z2652⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4275,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R Z5233 u93 93),Z1041,Z1041⟩,⟨(R Z1973 u118 118),Z5711,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3047 121),Z7041,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4450,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5340 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨Z3454,Z7269,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z503 12),Z4656,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5459,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),(R Z6746 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3691,(R Z7710 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z825 1),Z4989,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u100 100),(R Z5589 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6857,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5253 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3206 126),Z7065,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4494 u100 100),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1277 121),Z5365,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),Z6398,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3517,(R Z7355 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z625,(R Z4716 u117 117),Z625,Z625⟩,⟨(R u127 Z1586 127),Z5497,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2485 108),Z6766,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3738,(R (R Z7768 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,Z5611,Z1817,Z1817⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6884,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4090⟩⟩,⟨⟨⟨Z194,(R Z4355 u117 117),Z194,Z194⟩,⟨(R u7 Z1141 7),Z5279,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5796,Z2058,Z2058⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),Z4567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5393 u117 117),Z1341,Z1341⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6630,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3579,(R Z7568 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z696,Z4942,Z696,Z696⟩,⟨(R u1 Z1663 1),(R (R Z5527 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩,Z3795⟩,⟨⟨(R Z940 u20 20),(R Z5043 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,Z5641,Z1873,Z1873⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6903,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4214,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),Z5193,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,(R Z5654 u100 100),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4374 u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2072 120),Z5809,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3339,Z7153,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4583,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6702 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z703,(R Z4948 u117 117),Z703,Z703⟩,⟨(R u65 Z1694 65),(R Z5535 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6813,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4259 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z5216,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1934 54),(R (R Z5683 u100 100) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7009,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,(R Z4416 u93 93),Z292,Z292⟩,⟨Z1210,Z5320,Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z5853 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩,⟨⟨Z483,Z4627,Z483,Z483⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6734,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7653,Z3649,Z3649⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4975 u93 93) u117 117),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1744,(R Z5567 u93 93),Z1744,Z1744⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4283,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),Z5239,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z7050,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5345,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨Z3471,(R Z7276 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4674,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 Z1542 126),(R Z5469 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2430 127),Z6752,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3708,(R Z7725 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),(R Z4996 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R (R Z5594 u100 100) u117 117),Z1788,Z1788⟩,⟨(R u54 Z2725 54),Z6863,(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5260,Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3256 127),(R Z7105 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4515,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5371,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2226,(R Z6538 u28 28),Z2226,Z2226⟩,⟨Z3547,Z7492,Z3547,Z3547⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4927,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u16 Z1614 16),(R Z5510 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2512 57),Z6773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3753,(R Z7815 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u84 Z901 84),Z5023,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6890,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4224,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5198,Z958,Z958⟩,⟨Z1899,(R Z5661 u100 100),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z6957 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R Z4383 u93 93),Z247,Z247⟩,⟨(R u71 Z1167 71),Z5293,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z5819 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,(R Z7161 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5408 u117 117),Z1375,Z1375⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3613,(R (R Z7595 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4958,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1701 65),(R Z5540 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6818,Z2619,Z2619⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4264,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5223 u93 93) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1952,(R Z5691 u100 100),Z1952,Z1952⟩,⟨(R u57 Z3021 57),Z7017,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,Z4430,Z296,Z296⟩,⟨(R u84 Z1219 84),(R Z5327 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5958,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3428,(R Z7249 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z487 u76 76),(R Z4636 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5444 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),(R Z6738 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z7670,Z3663,Z3663⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4981,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1757,(R (R Z5573 u93 93) u117 117),Z1757,Z1757⟩,⟨(R Z2663 u116 116),(R Z6845 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4291,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5243 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5734 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7057,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4477 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),(R Z5352 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),Z6214,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3491,Z7320,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z548 12),Z4687,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1547 u93 93),Z5481,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u127 Z2441 127),Z6756,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3716,(R Z7748 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),Z5004,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z5601,Z1803,Z1803⟩,⟨Z2738,Z6868,Z2738,Z2738⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5264 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7116 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4540 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1326,(R Z5378 u117 117),Z1326,Z1326⟩,⟨(R u108 Z2271 108),Z6574,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3564,(R (R Z7529 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z657,(R Z4933 u117 117),Z657,Z657⟩,⟨Z1643,(R (R Z5517 u93 93) u117 117),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,(R Z7835 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u84 Z905 84),Z5031,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z5628 u117 117),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6894,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),Z5202,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),(R (R Z5668 u100 100) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R Z4396 u93 93),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,(R Z5828 u117 117),Z2105,Z2105⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z452 12),Z4600,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1384,(R Z5420 u93 93),Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z6720,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3619,(R Z7610 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R Z4962 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1713,(R Z5553 u93 93),Z1713,Z1713⟩,⟨Z2634,Z6822,Z2634,Z2634⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4271,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5229 u93 93),Z1025,Z1025⟩,⟨Z1963,(R (R Z5698 u100 100) u117 117),Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R Z7025 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4440,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),(R Z5334 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6002,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3446,(R Z7263 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨(R Z1443 u76 76),(R (R Z5450 u100 100) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2402,Z6742,Z2402,Z2402⟩,⟨Z3670,(R Z7703 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z4985,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R (R Z5582 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2674,Z6850,Z2674,Z2674⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4298 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1083 54),(R Z5250 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1996 7),(R Z5743 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),Z7061,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4486 u100 100),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2216 108),Z6374,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3503,Z7336,Z3503,Z3503⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨(R Z1578 u63 63),(R Z5490 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u16 Z2463 16),Z6761,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3733,(R (R Z7757 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z882,Z5010,Z882,Z882⟩,⟨(R Z1814 u100 100),Z5606,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6881 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4084⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4352,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R Z5273 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z5790,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3319,(R (R Z7135 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z387,Z4558,Z387,Z387⟩,⟨Z1338,(R Z5386 u117 117),Z1338,Z1338⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6618,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3572,Z7547,Z3572,Z3572⟩⟩,⟨⟨Z686,Z4939,Z686,Z686⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5524 u93 93) u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2560,(R Z6804 u116 116),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z915,(R Z5038 u117 117),Z915,Z915⟩,⟨(R Z1843 u44 44),Z5636,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6899 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z5210 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z5675 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R Z4404 u93 93),Z287,Z287⟩,⟨(R Z1203 u20 20),(R Z5308 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7213 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z459,(R Z4608 u117 117),Z459,Z459⟩,⟨Z1389,(R Z5425 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,(R Z7641 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4969 u93 93),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1729,(R Z5561 u93 93),Z1729,Z1729⟩,⟨Z2655,Z6830,Z2655,Z2655⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5235 u100 100),Z1044,Z1044⟩,⟨(R Z1974 u118 118),(R Z5713 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7043 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4451,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5341,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2173 108),Z6114,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3456,(R Z7270 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z509,(R Z4660 u117 117),Z509,Z509⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5460 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),Z6747,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3692,Z7713,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z827 1),(R Z4992 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R Z5590 u100 100),Z1765,Z1765⟩,⟨(R Z2690 u20 20),Z6858,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4314 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5254 u100 100) u117 117),Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R Z7066 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4496 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u93 93),Z5366,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2221 108),(R Z6410 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3519,(R Z7356 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z632,Z4921,Z632,Z632⟩,⟨(R u127 Z1588 127),(R Z5499 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2491 108),Z6767,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3739,Z7797,Z3739,Z3739⟩⟩,⟨⟨(R u84 Z892 84),Z5016,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z5613 u117 117),Z1819,Z1819⟩,⟨Z2825,Z6885,Z2825,Z2825⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5281 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z5802,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),Z4570,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5395,Z1358,Z1358⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6634,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3589,Z7569,Z3589,Z3589⟩⟩,⟨⟨(R Z699 u80 80),Z4944,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),Z6809,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3799⟩,⟨⟨(R Z941 u20 20),Z5045,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1876,(R Z5643 u117 117),Z1876,Z1876⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6905,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4216,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),Z5195,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,(R Z5656 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6924,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4375 u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5288 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2076 120),(R Z5812 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5403,Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6710 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z704 u80 80),Z4950,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5536 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z6815,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4260 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5217,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,(R Z5685 u100 100),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7011,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z293,(R Z4422 u100 100),Z293,Z293⟩,⟨(R u120 Z1212 120),Z5321,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7236 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z484,Z4630,Z484,Z484⟩,⟨(R u84 Z1422 84),Z5435,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),Z6735,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,Z7654,Z3651,Z3651⟩⟩,⟨⟨(R u16 Z774 16),(R Z4977 u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1746,(R (R Z5568 u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z6841 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5240,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R Z5728 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7051 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4470 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z5346,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,(R Z6162 u116 116),Z2200,Z2200⟩,⟨Z3472,Z7277,Z3472,Z3472⟩⟩,⟨⟨(R Z543 u76 76),Z4675,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u126 Z1544 126),Z5473,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2433 127),Z6753,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),(R Z4997 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5596 u100 100),Z1789,Z1789⟩,⟨(R u54 Z2726 54),Z6864,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),Z5261,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5770 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3257 127),Z7107,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R Z6542 u28 28),Z2233,Z2233⟩,⟨Z3548,(R Z7502 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z7818,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z902 84),(R Z5025 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,(R Z5621 u117 117),Z1828,Z1828⟩,⟨(R u120 Z2857 120),(R Z6891 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4228,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z5199,Z969,Z969⟩,⟨Z1902,(R Z5664 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z6961 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z265,(R Z4384 u93 93),Z265,Z265⟩,⟨(R u71 Z1169 71),(R Z5294 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7165 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨Z1377,Z5410,Z1377,Z1377⟩,⟨Z2334,Z6717,Z2334,Z2334⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4959,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1703 65),(R Z5543 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6819 u28 28),Z2620,Z2620⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4266 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5224 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,(R Z5693 u100 100),Z1954,Z1954⟩,⟨(R u57 Z3022 57),Z7019,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,Z4431,Z297,Z297⟩,⟨(R u84 Z1220 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5962,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3441,(R Z7251 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z488 u76 76),Z4643,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5447 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2394 126),Z6739,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3665,(R Z7671 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u16 Z778 16),Z4982,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1758,(R Z5575 u93 93),Z1758,Z1758⟩,⟨(R Z2664 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4292,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5247 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4478 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1253 57),(R Z5353 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u44 44),Z6222,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4688,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1553,Z5482,Z1553,Z1553⟩,⟨(R u127 Z2444 127),Z6757,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3718,(R Z7749 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),Z5005,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5602,Z1805,Z1805⟩,⟨(R Z2745 u61 61),Z6871,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4342,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),Z5266,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2031,Z5781,Z2031,Z2031⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7130 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4547,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1328,Z5380,Z1328,Z1328⟩,⟨(R u108 Z2274 108),Z6602,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3566,Z7539,Z3566,Z3566⟩⟩,⟨⟨(R u16 Z663 16),Z4935,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1654 u128 128),(R Z5519 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,(R Z7840 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u84 Z906 84),Z5034,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z5630,Z1837,Z1837⟩,⟨(R u127 Z2868 127),Z6895,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4236,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),Z5203,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),(R Z5670 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),Z6973,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4399 u93 93),Z270,Z270⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5830,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,(R Z7178 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z453 12),Z4602,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1386,(R Z5422 u93 93),Z1386,Z1386⟩,⟨(R Z2345 u125 125),Z6722,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3620,(R Z7616 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R Z4966 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5555 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2635,Z6823,Z2635,Z2635⟩,Z3840⟩⟩,⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨Z1032,(R Z5230 u93 93),Z1032,Z1032⟩,⟨Z1968,(R (R Z5703 u100 100) u117 117),Z1968,Z1968⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7029 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4443,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R Z5335 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2164 108),(R Z6022 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3447,Z7265,Z3447,Z3447⟩⟩,⟨⟨(R Z492 u76 76),Z4654,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨Z2412,Z6743,Z2412,Z2412⟩,⟨Z3689,Z7705,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R Z5587 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,(R Z6854 u116 116),Z2680,Z2680⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4300 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5251 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7062,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4488 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5359 u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2217 108),Z6382,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨(R Z1579 u63 63),Z5494,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6762 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R (R Z7761 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z884,Z5013,Z884,Z884⟩,⟨(R Z1815 u100 100),Z5609,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6882,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4086⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4353 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z5791,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3321,Z7138,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),Z4559,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6622 u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3574,(R Z7550 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z687,(R Z4940 u100 100),Z687,Z687⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5525 u93 93) u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2563,Z6806,Z2563,Z2563⟩,Z3789⟩,⟨⟨Z917,Z5040,Z917,Z917⟩,⟨(R Z1844 u44 44),Z5638,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6900,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z5211,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R (R Z5676 u100 100) u117 117),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6990 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4407 u93 93) u117 117),Z288,Z288⟩,⟨(R (R Z1205 u20 20) u56 56),Z5314,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z472,Z4616,Z472,Z472⟩,⟨Z1390,(R Z5426 u93 93),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z6729 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,(R Z7645 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4971 u93 93),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1735,(R (R Z5562 u93 93) u117 117),Z1735,Z1735⟩,⟨Z2656,Z6831,Z2656,Z2656⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5236,Z1046,Z1046⟩,⟨(R Z1975 u118 118),Z5715,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7044,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4452,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),Z5342,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),Z6126,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3458,Z7272,Z3458,Z3458⟩⟩,⟨⟨Z519,Z4666,Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z5462,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),Z6748,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3696,Z7715,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R Z4993 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z5591 u100 100),Z1768,Z1768⟩,⟨(R (R Z2691 u20 20) u56 56),Z6860,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4315 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5256 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5762,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7083,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4500 u100 100) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨(R u108 Z2222 108),(R Z6442 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3524,Z7372,Z3524,Z3524⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4924,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u127 Z1597 127),Z5501,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6769 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3741,Z7798,Z3741,Z3741⟩⟩,⟨⟨(R u84 Z894 84),(R Z5017 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨(R Z2848 u56 56),Z6887,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5283,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R Z5803 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z418 65),Z4571,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5397,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,⟨Z3591,(R Z7578 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z700 u80 80),Z4945,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5530 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6810,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3800⟩,⟨⟨(R Z942 u20 20),(R Z5047 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1877,Z5645,Z1877,Z1877⟩,⟨(R u57 Z2940 57),Z6906,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4208 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28521 ok28521)
