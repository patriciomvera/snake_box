import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41200 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 6272568606372032331796) (lf 155653)) (node (lf 12416508069) (lf 864776894657544220) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 1008918473160097850) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1130534358420930582) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 119856096297018) (lf 7305649325995941199894) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 810742498040643628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1008911877701107776) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 1130525564072607792) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 954848888546885656) (lf 882806693443436586) (lf 14161207443)) (node (lf 105015777091735) (lf 918833285130829876) (lf 105015777091735) (lf 105015777091735)) (node (lf 1753300) (lf 981901273845153876) (lf 1753300) (lf 1753300)) (node (lf 3178801) (lf 8781280757807751200776) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 963882476215304216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 100063611666486) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130511267736879112) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 909828288926007304) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 94567060275244) (lf 6272631656766815633428) (lf 1204363)) (node (lf 1515697) (lf 864776898415689756) (lf 1515697) (lf 1515697)) (node (lf 5167996941) (lf 119853613269050) (lf 5167996941) (lf 5167996941)) (node (lf 8523800631) (lf 1130500274499485732) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 123154362794056) (lf 7453367393773962166294) (lf 7527046280383705464964)) (node (lf 1450157) (lf 1144008871808286764) (lf 1450157) (lf 1450157)) (node (lf 6107586579) (lf 1144026463994478664) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 1103490773108179006) (lf 3326217) (lf 3326217))) (node (node (lf 83418980840616371656237074) (lf 94566053412888) (lf 891820490707484740) (lf 83418980840616371656237074)) (node (lf 12953526453) (lf 864790092555223092) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956382669815962) (lf 117654858530902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 6051207670890045292552) (lf 3440955) (lf 3440955))) (node (node (lf 6509797393) (lf 119853881704472) (lf 6509797393) (lf 6509797393)) (node (lf 1613893) (lf 1144014369366540342) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 1130494775330652172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408249) (lf 7674755336560062316552) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 98965375107124) (lf 828759098391920660) (lf 4630683653)) (node (lf 95668988559498) (lf 8043735265026314502172) (lf 95668988559498) (lf 95668988559498)) (node (lf 990904631520952460) (lf 918839882200711232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105589) (lf 138001058676774) (lf 2105589) (lf 2105589))) (node (node (lf 139277) (lf 117657073172566) (lf 7453376403172240179226) (lf 139277)) (node (lf 12282405043) (lf 954857686116761644) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1144034160575987784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277077) (lf 1130534361507938372) (lf 3277077) (lf 3277077))) (node (node (lf 1252047977019793426) (lf 100060390408216) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 35738356244535) (lf 9371864822732938641460) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 123152416669792) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408201) (lf 6125057697579801018376) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 6641602571436743295004) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 981884781439172662) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438324327) (lf 1130494775867523092) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567060045848) (lf 7674512144379207122956) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 8191237155624174780436) (lf 1122313)) (node (lf 103915460010125) (lf 1008892085552283676) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 8265096213702441074752) (lf 16040730831) (lf 16040730831)) (node (lf 140203773386943) (lf 1103496269324222506) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 9060679780) (lf 7305703377987562766374) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1144008871808647212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 8043744298613848326220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178785) (lf 1130525566220091472) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 981890277923356696) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796011694) (lf 98964100382772) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612367) (lf 1130484879457419272) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391829) (lf 8191102041038283653128) (lf 3391829) (lf 3391829))) (node (node (lf 11611185315) (lf 7527082315773431414812) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 981890277923356730) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753461969072) (lf 1130494776001740822) (lf 140753461969072) (lf 140753461969072)) (node (lf 123154631229464) (lf 7305604284502109274124) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 548883) (lf 1008892087498440732) (lf 7305586274501646270484) (lf 548883)) (node (lf 11879637129) (lf 981870486714007580) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 1144026463994478650) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121271134814221) (lf 9329000506) (lf 7305658333195195957270) (lf 9887797121271134814221)) (node (lf 167130062790700) (lf 819749696892747820) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085556881) (lf 105561170149440) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 134703329247300) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 85768752300056) (lf 882806693846089776) (lf 1220629)) (node (lf 105015642742935) (lf 98962892079156) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 116555078467668) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 6124985639985762959368) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 112157300195352) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570617411) (lf 7822284278442500816950) (lf 5570617411) (lf 5570617411)) (node (lf 7181459523) (lf 1130514566271811592) (lf 7181459523) (lf 7181459523)) (node (lf 3408231) (lf 7231979435594699227144) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 963864887317676076) (lf 6272640663966070390804) (lf 1597587)) (node (lf 1400875) (lf 963856087936204828) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 123152416636986) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783959) (lf 1103489671851704356) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187979) (lf 139647037456456) (lf 7674737329858134196246) (lf 1187979)) (node (lf 12953460881) (lf 963864884029227052) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 116555346772040) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 1130517868430622782) (lf 3260685) (lf 3260685))) (node (node (lf 117110136348821) (lf 98960878764056) (lf 936857586492899398) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 963869282075738164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 117655798104150) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 828744803935240200) (lf 3350935) (lf 3350935))) (node (node (lf 6510092313) (lf 123152148201496) (lf 6510092313) (lf 6510092313)) (node (lf 55531042054213) (lf 918834386655871030) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459499) (lf 1130507969470382092) (lf 7181459499) (lf 7181459499)) (node (lf 3506553) (lf 8781650052977196253192) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 963869285364187188) (lf 8781442893991406600212) (lf 11074084997)) (node (lf 3288703019) (lf 954848890963263516) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 105559827742784) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 1130512369261789222) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 119855827959898) (lf 7305658340891777351716) (lf 3288473609)) (node (lf 12282388627) (lf 981879283478380588) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1144037459110920264) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 1130517868967493702) (lf 3277079) (lf 3277079))) (node (node (lf 100065692762246) (lf 1144014369366392856) (lf 100065692762246) (lf 100065692762246)) (node (lf 1432179870104240182) (lf 954862084163272756) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 69825364418639) (lf 7114375268) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162443) (lf 7231862342004387381256) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 100062404050998) (lf 56630687883331) (lf 56630687883331)) (node (lf 1648378493627318350) (lf 138001058529300) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 9060171800) (lf 6051207673089068548108) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 9740205143287027277828) (lf 1008906381149601846) (lf 8191246162823429537812) (lf 9740205143287027277828)) (node (lf 846771849111306380) (lf 85769021325340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 9371900858127027437632) (lf 14966972615) (lf 14966972615)) (node (lf 9445881521099197104318) (lf 134702523875376) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5570207763) (lf 139647037456486) (lf 909828290939273254) (lf 5570207763)) (node (lf 1499191) (lf 819754092120686644) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 981896876067078220) (lf 14967038151) (lf 14967038151)) (node (lf 3178789) (lf 5460866824533992112136) (lf 3178789) (lf 3178789))) (node (node (lf 1270064576834273307) (lf 105561169854488) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 106115691421881) (lf 1144013269855191092) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621479630) (lf 1103472077786349576) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359063) (lf 7305676339897124077576) (lf 3359063) (lf 3359063))) (node (node (lf 12148056197) (lf 810733701544968220) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142154248) (lf 105561169854522) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 811091) (lf 134702523662358) (lf 811091) (lf 811091)) (node (lf 9329000472) (lf 7305658327697637818380) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 1138821) (lf 85770967646236) (lf 8781325800401094754324) (lf 1138821)) (node (lf 1368201) (lf 85769960505372) (lf 1368201) (lf 1368201)) (node (lf 981896882577490058) (lf 1144030862041055290) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 1103490770692259866) (lf 2007221) (lf 2007221))) (node (node (lf 112710479126669) (lf 105562176553024) (lf 7231916392896497319958) (lf 112710479126669)) (node (lf 11879702701) (lf 94562832302124) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1144019866924957760) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 134704134553680) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 810742494416699416) (lf 7453376415266868084784) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 864790089333997620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 116556286476372) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506485) (lf 7010429355525432049672) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873428) (lf 116554944118808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161584323) (lf 864791192066850870) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 1130525561388253192) (lf 6778560549) (lf 6778560549)) (node (lf 3309935) (lf 7305793433487435923464) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 1008900883859898412) (lf 7305658332095684329492) (lf 872488965)) (node (lf 1342104577746755618) (lf 85769021095964) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 121509793849485) (lf 8053882938) (lf 121509793849485) (lf 121509793849485)) (node (lf 25233924214) (lf 1130514568150859812) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 112159515033676) (lf 828753601236353050) (lf 1433739)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 117654455763016) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 954862087519248530) (lf 1008905279020367896) (lf 7674728344649111994430) (lf 954862087519248530)) (node (lf 12953559221) (lf 98964100153396) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 9371954915616207143002) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7674521149379438624776) (lf 3547567) (lf 3547567))) (node (node (lf 1297089473536032784) (lf 6845923352) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 117111747289221) (lf 954863183674900534) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 1103496267310956556) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 6124985642184786214924) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 98965107032116) (lf 909828289731313684) (lf 13221601413)) (node (lf 26941055082509) (lf 963856089278496796) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7896125303430559924288) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 1130525563401519142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 119856096542810) (lf 891813892295540772) (lf 5436219409)) (node (lf 169328347856916) (lf 9371927868729675431980) (lf 169328347856916) (lf 169328347856916)) (node (lf 9003002017000365523092) (lf 139646433263688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 1130534361642156102) (lf 3162395) (lf 3162395))) (node (node (lf 1677910037) (lf 119852807700504) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372719) (lf 963869283418030132) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357382577635406) (lf 139646433312868) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3293515) (lf 8781388844198808289288) (lf 3293515) (lf 3293515))) (node (node (lf 8338730055520019054755) (lf 774704904660156444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511682) (lf 100062672502838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17114718383) (lf 1130512368053829652) (lf 17114718383) (lf 17114718383)) (node (lf 112159246352408) (lf 7231799293808627335180) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 9731907717) (lf 100064618807350) (lf 8191291198819703324692) (lf 9731907717)) (node (lf 12819243183) (lf 85769960898588) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 2105569) (lf 1130511270421233712) (lf 2105569) (lf 2105569))) (node (node (lf 3422773267) (lf 139647305891946) (lf 7305793449980110340134) (lf 3422773267)) (node (lf 65424633159703) (lf 7822239241346715402292) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 112157031956556) (lf 14430036119) (lf 14430036119)) (node (lf 3260711) (lf 6124949611188743929864) (lf 3260711) (lf 3260711))) (node (node (lf 119857237680266) (lf 117653516124184) (lf 119857237680266) (lf 119857237680266)) (node (lf 141300197744817) (lf 918834384642457654) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 1103475376321282056) (lf 6510338129) (lf 6510338129)) (node (lf 3391835) (lf 7231916385199915925512) (lf 3391835) (lf 3391835))) (node (node (lf 161631833481250) (lf 9371756723147742019612) (lf 161631833481250) (lf 161631833481250)) (node (lf 50032947060803) (lf 117653516124218) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 1130511268676403222) (lf 2023669) (lf 2023669)) (node (lf 774704906874748956) (lf 855785093665898508) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 1138823) (lf 810742500255236140) (lf 828747003763834900) (lf 1138823)) (node (lf 12416491657) (lf 7896071240443822080028) (lf 12416491657) (lf 12416491657)) (node (lf 5436448843) (lf 117654858416186) (lf 5436448843) (lf 5436448843)) (node (lf 8121147479) (lf 1130525562596212762) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 105562176946240) (lf 882806692101259286) (lf 112711552835717)) (node (lf 1450159) (lf 94564711350316) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 1008918473160097864) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 134706147819630) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 954857684640038936) (lf 909831590682116158) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8265006135112823734324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 9371927891819419615318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 7674512142180183867400) (lf 3424567) (lf 3424567))) (node (node (lf 1946361873) (lf 1144030862041055256) (lf 1946361873) (lf 1946361873)) (node (lf 15235342531) (lf 981884780365283382) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1130484879725854732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7453376393276635529224) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 94567060668460) (lf 6494019607249497178132) (lf 1409392645)) (node (lf 783720904639398026) (lf 918820092602056732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 139646433280058) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056411) (lf 1130534359360454692) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 1144030862645379156) (lf 7305703371390492999706) (lf 1695919)) (node (lf 3557187603) (lf 918828889097732140) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 1144031961552699464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 1130517868833275972) (lf 3326223) (lf 3326223))) (node (node (lf 30238247673875) (lf 98964099989528) (lf 8191291225207982391364) (lf 30238247673875)) (node (lf 12685058205) (lf 8043699249423435006004) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 119853881802842) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 828747002958528520) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 7114375192) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 963870382661222454) (lf 116561454579844) (lf 116561454579844)) (node (lf 827469) (lf 1130534357749841932) (lf 827469) (lf 827469)) (node (lf 3441023) (lf 7010429357724455305228) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 98965375615028) (lf 7674701299961603538964) (lf 1122439)) (node (lf 103915460059301) (lf 981870488727535644) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 918839884214009920) (lf 7449862223) (lf 7449862223)) (node (lf 141304358887615) (lf 1130507971483648042) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879456905) (lf 123154362843232) (lf 7674737337554715590692) (lf 11879456905)) (node (lf 99517816152213) (lf 94565114347564) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8265096220299510841420) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 1130525565817438282) (lf 3326235) (lf 3326235))) (node (node (lf 1261021641035644936) (lf 8053538840) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565935550638) (lf 1008905279289163828) (lf 105565935550638) (lf 105565935550638)) (node (lf 140202833862871) (lf 139646433427562) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244369) (lf 7231871349203642138632) (lf 3244369) (lf 3244369))) (node (node (lf 29140078338053) (lf 6715425576528734748700) (lf 29140078338053) (lf 29140078338053)) (node (lf 117661570228358) (lf 1144014369366933558) (lf 117661570228358) (lf 117661570228358)) (node (lf 1958065) (lf 1130525562193559572) (lf 1958065) (lf 1958065)) (node (lf 117656804573208) (lf 8781325796003048243212) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 1400971) (lf 112159514787898) (lf 7305604289999667413014) (lf 1400971)) (node (lf 16040452267) (lf 7084360466799689891884) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 981890279936835648) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3187075) (lf 1130514568956166192) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 819740897712504856) (lf 7453376409769309945894) (lf 12013707411)) (node (lf 105015777091763) (lf 819754095341912116) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 112157300408396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 7231754255613330292744) (lf 3195179) (lf 3195179))) (node (node (lf 1946378261) (lf 7114129432) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231151792) (lf 1008906378532044854) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821471) (lf 134702523547656) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 8781442887394336833544) (lf 3318163) (lf 3318163))) (node (node (lf 12282290339) (lf 8264961085922410414108) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500821782594) (lf 7114129466) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2056439) (lf 1103496267982045206) (lf 2056439) (lf 2056439)) (node (lf 819740903416971292) (lf 7305766414088694906892) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 6493929535256949604372) (lf 286725)) (node (lf 11208532105) (lf 85766739279900) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 112156897542202) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 1130493676758532122) (lf 2056403) (lf 2056403))) (node (node (lf 9887652997286160605188) (lf 123154362794042) (lf 7674584207470803320854) (lf 9887652997286160605188)) (node (lf 1450033) (lf 810742498980167724) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 9371954901322555981888) (lf 14027448525) (lf 14027448525)) (node (lf 3260675) (lf 1103512762401538096) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 981870486713761816) (lf 909828291207708714) (lf 12013756563)) (node (lf 101717107859607) (lf 981883680853540916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1835222) (lf 981901275053113428) (lf 1835222) (lf 1835222)) (node (lf 3211569) (lf 5534689829625983565832) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 981896874993221656) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1144014369366425654) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103490769484300296) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 936849886690279432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 918828891312324652) (lf 6493992585651732906004) (lf 1335435)) (node (lf 1450121) (lf 9371810766343270563868) (lf 1450121) (lf 1450121)) (node (lf 5436448837) (lf 119853881704506) (lf 5436448837) (lf 5436448837)) (node (lf 7986798679) (lf 134702523777060) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 9060515912) (lf 7674728322658879438870) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8043645201829859950636) (lf 106114751766673) (lf 106114751766673)) (node (lf 102157552558725185994768402) (lf 981901273039798344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3178765) (lf 1130512370872401982) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 819754091852234776) (lf 909834889216999492) (lf 117108525670547)) (node (lf 105565532897460) (lf 9371810779537410097204) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305051) (lf 117655798054998) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 6124994647185017716744) (lf 3522875) (lf 3522875))) (node (node (lf 6510092317) (lf 119854821228568) (lf 6510092317) (lf 6510092317)) (node (lf 46734143692867) (lf 7896125297933001785398) (lf 46734143692867) (lf 46734143692867)) (node (lf 7449960523) (lf 1130496974353940492) (lf 7449960523) (lf 7449960523)) (node (lf 3424633) (lf 8191264170624869285896) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 98965106786356) (lf 7231916391796985692180) (lf 4630814725)) (node (lf 1417261) (lf 954848889621086236) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 963875879145504832) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105565) (lf 1130507971215212582) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 117656804851798) (lf 7674737332057157451802) (lf 3288473613)) (node (lf 12148170915) (lf 9371900847131911159852) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 123152013983816) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162391) (lf 1103492972668338246) (lf 3162391) (lf 3162391))) (node (node (lf 1252047979033067543) (lf 1008906378532012056) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 69823350956091) (lf 8043735278220454035508) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 123153356193888) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424585) (lf 6272631650169745866760) (lf 3424585) (lf 3424585))) (node (node (lf 12013838499) (lf 774704901707366428) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 9371927874227233570870) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076833871) (lf 1130496974890811412) (lf 61030076833871) (lf 61030076833871)) (node (lf 94567328481304) (lf 8191020978444014092300) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 40133852209157) (lf 954863185621057590) (lf 8781532965983954173972) (lf 40133852209157)) (node (lf 846773498580123812) (lf 1008892086491807772) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 954868680830386240) (lf 13893198023) (lf 13893198023)) (node (lf 9445881521099734106334) (lf 1130517867088445482) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1543675923) (lf 9329115236) (lf 855785095410728998) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 94566053920812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 963882477154910284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211553) (lf 1130534362313244752) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 105559827677208) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1144013269855141940) (lf 1581121) (lf 1581121)) (node (lf 140202699579599) (lf 1103464381204840456) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424597) (lf 6494019600652427411464) (lf 3424597) (lf 3424597))) (node (node (lf 12148056227) (lf 7822230220953321111580) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 1008911876090232890) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 1130496975025029142) (lf 974947) (lf 974947)) (node (lf 9060515864) (lf 7453178237092054122508) (lf 9060515864) (lf 9060515864))))) (node (node (node (node (lf 548899) (lf 85770967482396) (lf 7453160227091591118868) (lf 548899)) (node (lf 1450151) (lf 1008892084880883740) (lf 1450151) (lf 1450151)) (node (lf 8043708269824413548682) (lf 981901273039798330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 138001058578458) (lf 1728691) (lf 1728691))) (node (node (lf 95117487743109) (lf 9060679738) (lf 7674593214670058078230) (lf 95117487743109)) (node (lf 167129056116752) (lf 819749697295401004) (lf 167129056116752) (lf 167129056116752)) (node (lf 14027432081) (lf 1144019866924908608) (lf 14027432081) (lf 14027432081)) (node (lf 3326211) (lf 134703463465030) (lf 3326211) (lf 3326211))) (node (node (lf 29138736029715) (lf 85769020735512) (lf 7305793455477668479024) (lf 29138736029715)) (node (lf 135802505322663) (lf 98963160514612) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 116555346903124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 6272559592575707807752) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 112158239719448) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 8043645207327418089526) (lf 6644359235) (lf 6644359235)) (node (lf 15235301538) (lf 1103496267042521096) (lf 15235301538) (lf 15235301538)) (node (lf 3457383) (lf 7305766411889671651336) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 963864887586111532) (lf 6494001592850987663380) (lf 1597603)) (node (lf 32438613270563) (lf 981870486714122268) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 1144037459110920250) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114783927) (lf 1130511269615927332) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 981896878281670732) (lf 8191246163922941165590) (lf 1187975)) (node (lf 1581233) (lf 94564711465004) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 116556286296136) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 1130525565012131902) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283269) (lf 918833285130780696) (lf 999907981276201030) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 1008905279020531764) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 1008926170010091610) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 7231799291609604079624) (lf 3408193) (lf 3408193))) (node (node (lf 6510092305) (lf 123152416636952) (lf 6510092305) (lf 6510092305)) (node (lf 55531042086981) (lf 918834387595395126) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 1103490769752735756) (lf 7181262891) (lf 7181262891)) (node (lf 3539321) (lf 5534689831825006821388) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221568645) (lf 981883683873701940) (lf 855785094202769428) (lf 13221568645)) (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 105560230395968) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 1130514568285077542) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 119856096395354) (lf 828755800930730020) (lf 5435957257)) (node (lf 819754100241744018) (lf 981879283612598316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804037) (lf 6845923400) (lf 14832804037) (lf 14832804037)) (node (lf 3293463) (lf 1103503967784779846) (lf 3293463) (lf 3293463))) (node (node (lf 117657878806662) (lf 105557411708952) (lf 117657878806662) (lf 117657878806662)) (node (lf 1432213955031851066) (lf 954862085102796852) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 12913153249393756520526) (lf 8053899364) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195211) (lf 7305649318299359805448) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512367419458) (lf 100062672486454) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1648386740300103758) (lf 1130507970007253012) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 9328607256) (lf 6124994649384040972300) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 1188989885118226436) (lf 100064618659894) (lf 8781541973183208931348) (lf 1188989885118226436)) (node (lf 846773498580074636) (lf 85769960849436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 963875880085143616) (lf 16040714439) (lf 16040714439)) (node (lf 2105599) (lf 138001058758704) (lf 2105599) (lf 2105599))) (node (node (lf 1812127763) (lf 9060679786) (lf 936849888703545382) (lf 1812127763)) (node (lf 30239992635415) (lf 7084369478396991160372) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716439) (lf 9371927886321861476428) (lf 16577716439) (lf 16577716439)) (node (lf 3162407) (lf 5534653800828964536328) (lf 3162407) (lf 3162407))) (node (node (lf 1270064576834265106) (lf 1144019866924613656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 106115691421873) (lf 1144013269855305780) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621446862) (lf 1130493675550572552) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3424599) (lf 7674611221371986198536) (lf 3424599) (lf 3424599))) (node (node (lf 810742502000967812) (lf 810733701679185948) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477224663142137864) (lf 1144019866924613690) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 811059) (lf 138001058545686) (lf 811059) (lf 811059)) (node (lf 9060679704) (lf 828755799320117260) (lf 9060679704) (lf 9060679704))))) (node (node (node (node (lf 1204357) (lf 85771236081692) (lf 6051225691885624573972) (lf 1204357)) (node (lf 12416589989) (lf 864776895194464284) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 981902372551442490) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1130512368456482842) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 918839886160166976) (lf 7305703369191469744150) (lf 112711552868493)) (node (lf 106114751783085) (lf 918828887084318764) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1144019866925072448) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 138002669437008) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 864785690750451736) (lf 7674737344151785357360) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 1144030862041235540) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 7231790284410349322248) (lf 3522869) (lf 3522869))) (node (node (lf 990895282651873420) (lf 116555078336536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235326147) (lf 9371810780636921724982) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1103512759717183496) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 94567060504620) (lf 7453232284685629177876) (lf 1409359877)) (node (lf 1342130966025822242) (lf 85769960620060) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 121510062301381) (lf 139646433263674) (lf 121510062301381) (lf 121510062301381)) (node (lf 25233924214) (lf 1103496268921569316) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 7231871359099246788634) (lf 1695883)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 117654589980744) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 1103492972534120516) (lf 3244303) (lf 3244303))) (node (node (lf 954862087049461892) (lf 98962757812248) (lf 7674737351848366751806) (lf 954862087049461892)) (node (lf 12953559213) (lf 1144013269854912564) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 119853881786458) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 8191029983444245594120) (lf 3195205) (lf 3195205))) (node (node (lf 1297089473536000016) (lf 7114358808) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 116561924366530) (lf 9371900852629469298742) (lf 116561924366530) (lf 116561924366530)) (node (lf 876645) (lf 1130517865075179532) (lf 876645) (lf 876645)) (node (lf 3359103) (lf 6272559594774731063308) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 98965107064884) (lf 936849887495585812) (lf 11074183301)) (node (lf 3288703013) (lf 981870487385358364) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 8265060184905422045248) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 1130534359494672422) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9731940489) (lf 1144034161180262490) (lf 936849888569327652) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1008900881242652716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 7114375240) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 1103496271471706186) (lf 3195163) (lf 3195163))) (node (node (lf 13745439023113) (lf 123151745237016) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 981883681524891700) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195735) (lf 139646433427556) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342667) (lf 6494001586253917896712) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 1144014369366786102) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139654017433774) (lf 1130514567077117972) (lf 139654017433774) (lf 139654017433774)) (node (lf 112159514787864) (lf 7305586270103599759372) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 79174032212100) (lf 100064887242806) (lf 8781587009179482718228) (lf 79174032212100)) (node (lf 16040468655) (lf 1144000075715657756) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 981890278594658368) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105537) (lf 1103490772168654896) (lf 2105537) (lf 2105537))) (node (node (lf 5570256915) (lf 139647305891960) (lf 7674728331454972461094) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 7896026217641687826484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 112157300392012) (lf 16577650839) (lf 16577650839)) (node (lf 3309863) (lf 6272523563778688778248) (lf 3309863) (lf 3309863))) (node (node (lf 981870491076804746) (lf 119852807815192) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 869299194305118384) (lf 954863182198292534) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818512) (lf 1130496974085505032) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440987) (lf 7305703361494888349704) (lf 3440987) (lf 3440987))) (node (node (lf 161635054706722) (lf 7084369465202851627036) (lf 161635054706722) (lf 161635054706722)) (node (lf 58829979623499) (lf 119852807815226) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 1103490770423824406) (lf 2056437) (lf 2056437)) (node (lf 774704907143184412) (lf 882806691430170636) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1204359) (lf 819749699509993516) (lf 7010456383720266088468) (lf 1204359)) (node (lf 1515685) (lf 8043645193033766928412) (lf 1515685) (lf 1515685)) (node (lf 44535388921869) (lf 1144031961552699450) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 1130534358689366042) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 1144019867529101376) (lf 891813891356016662) (lf 112711552966797)) (node (lf 12953460911) (lf 94564845568044) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 112156897542216) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 138004682702958) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 981879282806915096) (lf 936853188446388286) (lf 46732801122309)) (node (lf 106115288719541) (lf 864790091213045812) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 1008923970986836054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 8191020976244990836744) (lf 3522871) (lf 3522871))) (node (node (lf 4362313753) (lf 117654858416152) (lf 4362313753) (lf 4362313753)) (node (lf 14161633475) (lf 1008906378532159542) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 1130485979237498892) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506547) (lf 7674737322161552801800) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 94567329103916) (lf 828755799856988180) (lf 2483134469)) (node (lf 783720904639398026) (lf 918820093004709916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769924) (lf 8053932090) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105595) (lf 1130496976098770982) (lf 2105595) (lf 2105595))) (node (node (lf 927837190414745734) (lf 981902375571374166) (lf 891813891624452122) (lf 927837190414745734)) (node (lf 3959873587) (lf 918828890037256236) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647172) (lf 1008926169741606984) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178773) (lf 1103503967650562116) (lf 3178773) (lf 3178773))) (node (node (lf 47830433718291) (lf 1144013269854748696) (lf 8191291226307494019142) (lf 47830433718291)) (node (lf 12684992669) (lf 8265060178308352278580) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 1144034160576086106) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 7231817306008113594376) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 8053932056) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 963870382929657910) (lf 116561924366468) (lf 116561924366468)) (node (lf 827437) (lf 1103464382010146836) (lf 827437) (lf 827437)) (node (lf 3539327) (lf 7231790286609372577804) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 1144013270459334708) (lf 7305793440084505690132) (lf 1237127)) (node (lf 95119232770189) (lf 9371927859933582409756) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 918839885153534016) (lf 14027448523) (lf 14027448523)) (node (lf 141304358756543) (lf 1130511270018580522) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14026940553) (lf 123154362990688) (lf 8191246171619522560036) (lf 14026940553)) (node (lf 103916265447573) (lf 94566053871660) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 954875277900152908) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 1103512764146368586) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 139646432919576) (lf 1269787) (lf 1269787)) (node (lf 139650863194294) (lf 1008905279691817012) (lf 139650863194294) (lf 139650863194294)) (node (lf 140202833862863) (lf 1103458883646619656) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342673) (lf 7305658325498614562824) (lf 3342673) (lf 3342673))) (node (node (lf 55528894341157) (lf 810733698726395932) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 105557948629050) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040730801) (lf 1130534358286712852) (lf 16040730801) (lf 16040730801)) (node (lf 119855827861528) (lf 6272586616372495335436) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 1663115) (lf 116557561364538) (lf 7674539171474529533974) (lf 1663115)) (node (lf 12819226791) (lf 7527082324569524437036) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 9371927879724791709760) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195139) (lf 1103496269726875696) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 85765799510040) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 101717107957927) (lf 9371765743541136310324) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255893) (lf 112158239965260) (lf 15101255893) (lf 15101255893)) (node (lf 3244331) (lf 7305541231908302716936) (lf 3244331) (lf 3244331))) (node (node (lf 1946378253) (lf 8053653528) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231119024) (lf 100062269489206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 138001058430984) (lf 15101305041) (lf 15101305041)) (node (lf 3342687) (lf 855785093397463048) (lf 3342687) (lf 3342687))) (node (node (lf 12282355879) (lf 819740900799725596) (lf 12282355879) (lf 12282355879)) (node (lf 12175328513094859710530) (lf 139646433034298) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 2023651) (lf 1130517865746268182) (lf 2023651) (lf 2023651)) (node (lf 85771235573788) (lf 7305793435686459179020) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 548869) (lf 963856091224653852) (lf 828744804740546580) (lf 548869)) (node (lf 1368229) (lf 918820090991296540) (lf 1368229) (lf 1368229)) (node (lf 120410282221763) (lf 112157031759930) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1130494776270176282) (lf 2056371) (lf 2056371))) (node (node (lf 9887797112474236461060) (lf 9328951354) (lf 828753600967917590) (lf 9887797112474236461060)) (node (lf 35737416605713) (lf 9371756731943835041836) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206735) (lf 105559962189888) (lf 15101206735) (lf 15101206735)) (node (lf 3285391) (lf 1130534360165761072) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 1008892084880637976) (lf 7305766430581369323562) (lf 14161240211)) (node (lf 105015642841255) (lf 1008905279020417076) (lf 105015642841255) (lf 105015642841255)) (node (lf 1835220) (lf 1008922871475208276) (lf 1835220) (lf 1835220)) (node (lf 3244337) (lf 5682263782215928414216) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186389) (lf 1008918473160097816) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570601027) (lf 864791188845625398) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1130512367248523272) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 999900281473581064) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 954857688062918700) (lf 7305649324896429572116) (lf 1597579)) (node (lf 1515657) (lf 918820090991411228) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 1144034160575987770) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 138001058660388) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 9060532296) (lf 8191237156723686408214) (lf 647185)) (node (lf 12953460909) (lf 864785693166534700) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1008922871206674504) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 1130514569895690302) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 98959939239960) (lf 936856486981271620) (lf 117110136283283)) (node (lf 34638576115755) (lf 918833285130944564) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853205) (lf 1144031961552814166) (lf 14832853205) (lf 14832853205)) (node (lf 3277119) (lf 6272568599774962565128) (lf 3277119) (lf 3277119))) (node (node (lf 4362280977) (lf 1144034160575987736) (lf 4362280977) (lf 4362280977)) (node (lf 46734412161093) (lf 8043699250522946633782) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 1130500272888872972) (lf 7449960491) (lf 7449960491)) (node (lf 3449251) (lf 8191291192222633558024) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 7453277320681902964756) (lf 9463472261)) (node (lf 26941055131685) (lf 954848889755303964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 981890277923422272) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 1130511269750145062) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 117657073287254) (lf 828753601907441700) (lf 5435957261)) (node (lf 12148170899) (lf 963864884968865836) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 123152416637000) (lf 14295916741) (lf 14295916741)) (node (lf 3211543) (lf 1130514570432561222) (lf 3211543) (lf 3211543))) (node (node (lf 1252047979033059346) (lf 100062269456408) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 69823350956087) (lf 954862083760619572) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1144037459110953056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457353) (lf 6493992579054663139336) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1008906378800791606) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 1130500273425743892) (lf 69826438324303) (lf 69826438324303)) (node (lf 98965106622488) (lf 8781316788803793485836) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 40133852274697) (lf 981884783385329718) (lf 7453376399873705295892) (lf 40133852274697)) (node (lf 792728653582860428) (lf 9371954881531346681884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 954868681233039424) (lf 14966972619) (lf 14966972619)) (node (lf 9445881521099734106302) (lf 1130525563669954602) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812111379) (lf 139647305891940) (lf 882806693175001126) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1144008871808679980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 963882477557563468) (lf 14430134471) (lf 14430134471)) (node (lf 3244321) (lf 1103512765488545886) (lf 3244321) (lf 3244321))) (node (node (lf 1270046982634954770) (lf 105559961894936) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362592305) (lf 98963160875060) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926708973774) (lf 1130485978969063432) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490133) (lf 828755799051681800) (lf 3490133) (lf 3490133))) (node (node (lf 12148121765) (lf 8043591149838238384156) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142154308) (lf 105559827677242) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 974931) (lf 1103478675795738646) (lf 974931) (lf 974931)) (node (lf 9060532248) (lf 828753600296828940) (lf 9060532248) (lf 9060532248))))) (node (node (node (node (lf 1161964990027153412) (lf 85770967531548) (lf 7674521155976508391444) (lf 1161964990027153412)) (node (lf 12416508041) (lf 85768618328092) (lf 12416508041) (lf 12416508041)) (node (lf 927853687049044106) (lf 116554944118842) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 1130507970409906202) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112709673787525) (lf 9329115194) (lf 7231889371298733047830) (lf 112709673787525)) (node (lf 1369129474381414416) (lf 9371765739143089799212) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206673) (lf 105560230641728) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 138001998348358) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465171) (lf 85769960259608) (lf 7674728336952530599984) (lf 29139004465171)) (node (lf 135802505322647) (lf 98964100038708) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 116556286427220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 6493920521460625080328) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 1144026463994478616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 864791190724673590) (lf 13356277955) (lf 13356277955)) (node (lf 6778806341) (lf 1130517864806744072) (lf 6778806341) (lf 6778806341)) (node (lf 3244399) (lf 7674701293364533772296) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 981879286095626284) (lf 828753600833699860) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1008892084880998428) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 6845923386) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577650871) (lf 1103490771363348516) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 1008918475777507404) (lf 7674755344256643710998) (lf 1433745)) (node (lf 1450129) (lf 94565114118188) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 1144030862041055304) (lf 14698602707) (lf 14698602707)) (node (lf 3326221) (lf 1130534361105285182) (lf 3326221) (lf 3326221))) (node (node (lf 810733704834072708) (lf 954862082686615576) (lf 1071965575314260038) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 98962757976116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 1008926170144309338) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 7305586267904576503816) (lf 3440961) (lf 3440961))) (node (node (lf 1297071878934036496) (lf 123153356161048) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 97926090784102505085681668) (lf 9371864823832450269238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 1130512367516958732) (lf 61030076801067) (lf 61030076801067)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1008905281637974068) (lf 882806691967041556) (lf 10000375941)) (node (lf 3020251173) (lf 8043744272225569259548) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 105561169920064) (lf 7449747535) (lf 7449747535)) (node (lf 1153058959936684220) (lf 1103496269055787046) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 401425) (lf 119856096428122) (lf 7305676355290286866468) (lf 401425)) (node (lf 1482805) (lf 981879283881033772) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 7114358856) (lf 14832803989) (lf 14832803989)) (node (lf 3326231) (lf 1130525565549002822) (lf 3326231) (lf 3326231))) (node (node (lf 963870385950048390) (lf 4832313368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1432213955031851062) (lf 9371900851529957670964) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 12913288357932669026382) (lf 139646433280100) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3244363) (lf 7674584199774221926408) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347394) (lf 100063612010550) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1648386740300070990) (lf 1103489670777962516) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 105562176487448) (lf 6493929530858903093260) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1188989885655097348) (lf 100064618692662) (lf 7674755343157132083220) (lf 1188989885655097348)) (node (lf 11879702699) (lf 1144000075715608604) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 963875880219361344) (lf 16040845519) (lf 16040845519)) (node (lf 17249067233) (lf 1130507971886301232) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422740499) (lf 9329115242) (lf 999900283486847014) (lf 3422740499)) (node (lf 34638307581975) (lf 819754093060210740) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 1008918473428697164) (lf 14967038103) (lf 14967038103)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559))) (node (node (lf 85772310036618) (lf 112155286896664) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691389105) (lf 864791188308705334) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144036915530088654) (lf 1103473177297993736) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3490135) (lf 8191120055436793167880) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 810733701947621404) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 112155286896698) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1130507970141470742) (lf 679987) (lf 679987)) (node (lf 9329115160) (lf 7231916387398939181068) (lf 9329115160) (lf 9329115160))))) (node (node (node (node (lf 1335429) (lf 1144000076319801372) (lf 6272586620770541846548) (lf 1335429)) (node (lf 11879620745) (lf 7527136358968959959068) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 1008923970718318650) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 1130514567479771162) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 1008911878707740736) (lf 7674638250666331865110) (lf 95118293049477)) (node (lf 11879702701) (lf 954857684640153644) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 954875276826345544) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 134705074077790) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 94562832187416) (lf 882809992917844030) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7822284277342989189172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 981902373356781654) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359031) (lf 7305577260705321746440) (lf 3359031) (lf 3359031))) (node (node (lf 8117414155484147122316) (lf 116555346771992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 918834384642572342) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 1130534357481406472) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 8191237149027105013768) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 94567060553772) (lf 7674593213570546450452) (lf 2483101701)) (node (lf 1342130966965354539) (lf 1144000075715379228) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912724033677) (lf 7114375226) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080313) (lf 1130517866685792292) (lf 3080313) (lf 3080313))) (node (node (lf 1433735) (lf 116557561544788) (lf 7305658335394219212826) (lf 1433735)) (node (lf 3959857203) (lf 8043699245025388494892) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 117654858416200) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 1130514570298343492) (lf 3260687) (lf 3260687))) (node (node (lf 954862087519248516) (lf 98962892029976) (lf 7674737355146901635140) (lf 954862087519248516)) (node (lf 12953559197) (lf 7822338320538517733428) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 119854821310554) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 8781325793804024987656) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 8053882904) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 8043744286519220420662) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876621) (lf 1103503963892465676) (lf 876621) (lf 876621)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 98965375500340) (lf 1071957876316946452) (lf 13221666949)) (node (lf 97318390292645) (lf 981870487519576092) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 918839883811356736) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640382) (lf 1130500274902138922) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456909) (lf 1144034161448697946) (lf 7305793448880598712356) (lf 11879456909)) (node (lf 169328347742228) (lf 1008900881645305900) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641470487) (lf 8053932104) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244315) (lf 1130517869235929162) (lf 3244315) (lf 3244315))) (node (node (lf 1677910025) (lf 6711361560) (lf 1677910025) (lf 1677910025)) (node (lf 140200686117039) (lf 981883681927544884) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 8053932134) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 828753600028393480) (lf 3178833) (lf 3178833))) (node (node (lf 29140078338083) (lf 774704905868115996) (lf 29140078338083) (lf 29140078338083)) (node (lf 113263053914246) (lf 100063612059702) (lf 113263053914246) (lf 113263053914246)) (node (lf 2105583) (lf 1103496267847827476) (lf 2105583) (lf 2105583)) (node (lf 116557292929048) (lf 7674521151578461880332) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1155211) (lf 1144014369970962486) (lf 828747003898052630) (lf 1155211)) (node (lf 11745452199) (lf 1144000075715772444) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 981890278728876096) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248821441) (lf 1130512369932877872) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 774704900767711256) (lf 8191237165519779430438) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 819754094939258932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 112158239916108) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326247) (lf 6493884492663606050824) (lf 3326247) (lf 3326247))) (node (node (lf 119857170497674) (lf 123151745351704) (lf 119857170497674) (lf 119857170497674)) (node (lf 9445602264933595545776) (lf 963870381587251254) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321437) (lf 1103478674856214536) (lf 15101321437) (lf 15101321437)) (node (lf 3211615) (lf 7674638242969750470664) (lf 3211615) (lf 3211615))) (node (node (lf 161635054829607) (lf 819740898920677404) (lf 161635054829607) (lf 161635054829607)) (node (lf 58829979639883) (lf 123151745351738) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 1130512368188047382) (lf 2007251) (lf 2007251)) (node (lf 810733703893778460) (lf 891813890684928012) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 1335431) (lf 94567060160556) (lf 7305604288900155785236) (lf 1335431)) (node (lf 1351817) (lf 864776897073512476) (lf 1351817) (lf 1351817)) (node (lf 5167996997) (lf 1008926169741606970) (lf 5167996997) (lf 5167996997)) (node (lf 8523800679) (lf 1130494776941264932) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 116557292929096) (lf 936849887629803542) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 94565114003500) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 112157300195400) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1103489673596534846) (lf 3260681) (lf 3260681))) (node (node (lf 83417800140907063963435012) (lf 94564711235608) (lf 999903583229689918) (lf 83417800140907063963435012)) (node (lf 12416639157) (lf 864790091347263540) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1008923971389489238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 8781316786604770230280) (lf 3359035) (lf 3359035))) (node (node (lf 6509797401) (lf 1008926169741606936) (lf 6509797401) (lf 6509797401)) (node (lf 15235375299) (lf 100062269603894) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 1130488178260787212) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 8191246156226359771144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 1144008872681259052) (lf 7231889370199221420052) (lf 4630618117)) (node (lf 95669055742090) (lf 918820093944234012) (lf 95669055742090) (lf 95669055742090)) (node (lf 936861435992506508) (lf 139646433312826) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 909828290133966874) (lf 1187857)) (node (lf 3959840803) (lf 9371864818334892130348) (lf 3959840803) (lf 3959840803)) (node (lf 186922681647124) (lf 119853479051336) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195157) (lf 1130525565414785092) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 100059450884120) (lf 47832447000599) (lf 47832447000599)) (node (lf 864795044384964764) (lf 918833286741590068) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034767) (lf 119854821359706) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293511) (lf 7305604282303086018568) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 139646433312792) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 9371909859828724056118) (lf 1630279) (lf 1630279)) (node (lf 630829) (lf 1130485979774369812) (lf 630829) (lf 630829)) (node (lf 85770966892568) (lf 7305577262904345001996) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1368199) (lf 100064886734902) (lf 7453367392674450538516) (lf 1368199)) (node (lf 103915460059277) (lf 1008892085149630492) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 9371864829330008408128) (lf 14027448519) (lf 14027448519)) (node (lf 140204310388927) (lf 1130512369530224682) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 828755801064947750) (lf 14027202705)) (node (lf 101716973625493) (lf 1144008871808630828) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 954875279242330188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490077) (lf 1130534361910591562) (lf 3490077) (lf 3490077))) (node (node (lf 32437539397651) (lf 105557948629016) (lf 32437539397651) (lf 32437539397651)) (node (lf 139650863194286) (lf 98962892423220) (lf 139650863194286) (lf 139650863194286)) (node (lf 122610245099727) (lf 1130480481410842632) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277139) (lf 7453232278088559411208) (lf 3277139) (lf 3277139))) (node (node (lf 55528894275589) (lf 7084360458003596869660) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 918839882200645690) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 1130488178931875862) (lf 2105553) (lf 2105553)) (node (lf 119856096296984) (lf 828747003226963980) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1155085) (lf 117656804573242) (lf 6493992586751244533782) (lf 1155085)) (node (lf 16040452263) (lf 7822230229749414133804) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1008911876358930496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3219847) (lf 1130517867491098672) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 864776894657298456) (lf 8781541983078813581350) (lf 10403111059)) (node (lf 101717107957911) (lf 864790088797077556) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034138836) (lf 1144026463994724428) (lf 15034138836) (lf 15034138836)) (node (lf 3309867) (lf 7453115184498247565320) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 139646433034264) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096901296) (lf 100062403706934) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821457) (lf 1130507969201946632) (lf 17248821457) (lf 17248821457)) (node (lf 3408225) (lf 882806691161735176) (lf 3408225) (lf 3408225))) (node (node (lf 819750800901554310) (lf 819740901202378780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063703115) (lf 954875276826345530) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2023635) (lf 1103503964563554326) (lf 2023635) (lf 2023635)) (node (lf 85770967253020) (lf 6051207677487115059220) (lf 85770967253020) (lf 85770967253020)))))) (node (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 7231799298206673846292) (lf 286739)) (node (lf 12416589991) (lf 954848888547131420) (lf 12416589991) (lf 12416589991)) (node (lf 120410416439491) (lf 112157300195386) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 1130496975293464602) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270329483268) (lf 9060532282) (lf 7231871356900223533078) (lf 9887797121270329483268)) (node (lf 1369129474381414416) (lf 819749695013699628) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206733) (lf 105560230625344) (lf 15101206733) (lf 15101206733)) (node (lf 3293443) (lf 138001461477438) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 85768618082328) (lf 855785096081817648) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 98962757861428) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1008922871877861460) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 6051198663690790535176) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186381) (lf 112156897542168) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 7527136373262611120182) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1103492968507588616) (lf 6913024035) (lf 6913024035)) (node (lf 3391845) (lf 1071957875511640072) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 7674584206371291693076) (lf 1335443)) (node (lf 828759099600830600) (lf 954848888547246108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436448781) (lf 123152013983802) (lf 5436448781) (lf 5436448781)) (node (lf 7986667575) (lf 1130507971080994852) (lf 7986667575) (lf 7986667575))) (node (node (lf 18120032272) (lf 9060679752) (lf 8781532967083465801750) (lf 18120032272)) (node (lf 11879686289) (lf 864785693569187884) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 116554944118856) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 1103496270666399806) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 864790088797028376) (lf 1071964475802632260) (lf 117108525670533)) (node (lf 34638576050203) (lf 954862082686779444) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1144031961552830550) (lf 14832853197) (lf 14832853197)) (node (lf 3309887) (lf 6493929528659879837704) (lf 3309887) (lf 3309887))) (node (node (lf 6509764625) (lf 123152013983768) (lf 6509764625) (lf 6509764625)) (node (lf 55530505183301) (lf 918834386253217846) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459531) (lf 134702523580428) (lf 7181459531) (lf 7181459531)) (node (lf 3473785) (lf 8781587002582412951560) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 954862086377865268) (lf 7674638249566820237332) (lf 10000343173)) (node (lf 26941055131661) (lf 954848890023739420) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1008911876090298432) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 1103490771497566246) (lf 2007261) (lf 2007261))) (node (node (lf 139273) (lf 1144031962157006934) (lf 7231871364596804927524) (lf 139273)) (node (lf 12282388643) (lf 963864885371519020) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 123153356161096) (lf 14295916693) (lf 14295916693)) (node (lf 3227927) (lf 1103496271203270726) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 100062672109592) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 954862083894837300) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 123153356243040) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490121) (lf 828752500516749320) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 774704902646890524) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1008906379203444790) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 134702523645972) (lf 69826438291535) (lf 69826438291535)) (node (lf 98965375057944) (lf 5682272791614206427148) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1188963496839159812) (lf 981884783653765174) (lf 7674737328758622568468) (lf 1188963496839159812)) (node (lf 846773498580123788) (lf 85768752889884) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 954868682172563520) (lf 16040714443) (lf 16040714443)) (node (lf 9445881521099733975230) (lf 1130534359763107882) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422724115) (lf 9060679782) (lf 891813892429758502) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 1144008871808794668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 981896875664425036) (lf 14430134423) (lf 14430134423)) (node (lf 3277089) (lf 1130534363252768862) (lf 3277089) (lf 3277089))) (node (node (lf 1270064574820999186) (lf 105560230330392) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 175926223028272) (lf 98964100431924) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479638) (lf 1130488177992351752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3539285) (lf 7231889363602151653384) (lf 3539285) (lf 3539285))) (node (node (lf 11611185285) (lf 8264952078723155656732) (lf 11611185285) (lf 11611185285)) (node (lf 1477220814650114056) (lf 105560230330426) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974899) (lf 1130500273559961622) (lf 974899) (lf 974899)) (node (lf 9060565016) (lf 7231871351402665394188) (lf 9060565016) (lf 9060565016))))) (node (node (node (node (lf 1106053) (lf 85771235967004) (lf 8191029990041315360788) (lf 1106053)) (node (lf 1515687) (lf 85769020981276) (lf 1515687) (lf 1515687)) (node (lf 981897982156300426) (lf 116555346772026) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 1130511268944838682) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 139647037456442) (lf 7305676347593705472022) (lf 95118293082253)) (node (lf 167130062790672) (lf 864785690750566444) (lf 167130062790672) (lf 167130062790672)) (node (lf 1008921229322190992) (lf 105561170198592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 138002266783818) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122323) (lf 1144000075715018776) (lf 8191237171017337569328) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 1144013269854797876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 1144030862041186388) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 828743704423596040) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 981901273039798296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 864791191127326774) (lf 13624713411) (lf 13624713411)) (node (lf 6778806309) (lf 1103503963624030216) (lf 6778806309) (lf 6778806309)) (node (lf 3285391) (lf 8191210127429340741640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 1008900883591462956) (lf 7231871355800711905300) (lf 1089541)) (node (lf 58827831861283) (lf 85768618442780) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 7114358842) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 1130512369127571492) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695889) (lf 112159514984524) (lf 7305649328194964455450) (lf 1695889)) (node (lf 12953460881) (lf 1144008871808401452) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 981902372551442504) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 981883680853491736) (lf 7305793463174249873470) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 98963160629300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 1008926170412744794) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 7453160220494521352200) (lf 3522881) (lf 3522881))) (node (node (lf 1297089471120080912) (lf 1144037459110920216) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 117111747289283) (lf 954863183272247350) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 1130514566540247052) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 98965375451188) (lf 891813891221798932) (lf 11074117765)) (node (lf 3020251149) (lf 963856088875843612) (lf 3020251149) (lf 3020251149)) (node (lf 5302214727) (lf 1144019866924679232) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 1130517866820010022) (lf 2089087) (lf 2089087))) (node (node (lf 663569) (lf 119855828107354) (lf 7305703376888051138596) (lf 663569)) (node (lf 169328347856932) (lf 981879284820557868) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295802005) (lf 8053882952) (lf 14295802005) (lf 14295802005)) (node (lf 3490073) (lf 1103512763877933126) (lf 3490073) (lf 3490073))) (node (node (lf 117659959222406) (lf 116553870163992) (lf 117659959222406) (lf 117659959222406)) (node (lf 1432213954964701238) (lf 963869283015376948) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 12913288357932668993614) (lf 8053932132) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260747) (lf 8191093033839028895752) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 774704904525938716) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854519879) (lf 1144014369366769718) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 17114718415) (lf 1103490770289606676) (lf 17114718415) (lf 17114718415)) (node (lf 9060286488) (lf 828744804203675660) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1188989885655154697) (lf 100064887128118) (lf 8781559987581718446100) (lf 1188989885655154697)) (node (lf 11879702695) (lf 85769021341724) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 963875880487796800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249067201) (lf 1103489672657010736) (lf 17249067201) (lf 17249067201))) (node (node (lf 5570224147) (lf 139647037456490) (lf 1071957877524906022) (lf 5570224147)) (node (lf 65425170161687) (lf 7527091336166825705524) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577650887) (lf 1008918474770874444) (lf 16577650887) (lf 16577650887)) (node (lf 3227943) (lf 6051162634893771505672) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 116553870278680) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197744825) (lf 100060390441014) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 828759097586614280) (lf 3359067) (lf 3359067))) (node (node (lf 56628540137507) (lf 810733702887145500) (lf 56628540137507) (lf 56628540137507)) (node (lf 50033081294923) (lf 116553870278714) (lf 50033081294923) (lf 50033081294923)) (node (lf 1666396739890462770) (lf 1103489670912180246) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 139647037456408) (lf 7305703363693911605260) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1597573) (lf 810742499986800684) (lf 6493947549655459119124) (lf 1597573)) (node (lf 1450149) (lf 7822284264148849655836) (lf 1450149) (lf 1450149)) (node (lf 44535388921925) (lf 117654455763002) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 1130517866014703642) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 105562445217856) (lf 855785094336987158) (lf 112710479093893)) (node (lf 12953460911) (lf 981879282807029804) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 963882476215304264) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 138003608961118) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465157) (lf 918828887084204056) (lf 891817192172601406) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 8043645206227906461748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 981902374564741206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 7453151213295266594824) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651824268) (lf 116556286296088) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161600707) (lf 954863182198407222) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 1103463281961631756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391859) (lf 8781532959386884407304) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 8781397857995132813332) (lf 4630585349)) (node (lf 1342130966965346338) (lf 8043699236229295472668) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 121510062301325) (lf 8053899322) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089211) (lf 1130525563267301412) (lf 2089211) (lf 2089211))) (node (node (lf 1695879) (lf 116557561659476) (lf 7305676349792728727578) (lf 1695879)) (node (lf 3557187619) (lf 918828888695078956) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 117655797940296) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 1103496271069052996) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 98963160465432) (lf 8191246189211708604484) (lf 1237015)) (node (lf 12685058221) (lf 7896125296833490157620) (lf 12685058221) (lf 12685058221)) (node (lf 8265136760400524181660) (lf 1144034160576069722) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211591) (lf 6125012661583527231496) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 139646433263640) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 963870382527004726) (lf 112163408068740) (lf 112163408068740)) (node (lf 876589) (lf 1130525561656688652) (lf 876589) (lf 876589)) (node (lf 3408255) (lf 828743704692031500) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 98965107179572) (lf 7305766418486741418004) (lf 13221798021)) (node (lf 97318390292621) (lf 981870487788011548) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 918839883945574464) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 138001058709546) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940557) (lf 123154362826848) (lf 7674728330355460833316) (lf 14026940557)) (node (lf 101716973740181) (lf 94564845912108) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 139646433312840) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 1103503968053215306) (lf 3277083) (lf 3277083))) (node (node (lf 1677893641) (lf 7114014744) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833775) (lf 981883682867068980) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 139646433427558) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211601) (lf 7010510420318724866056) (lf 3211601) (lf 3211601))) (node (node (lf 55528894275619) (lf 9371720694350722990108) (lf 55528894275619) (lf 55528894275619)) (node (lf 117661100425350) (lf 1144014369366818870) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958097) (lf 1130517865612050452) (lf 1958097) (lf 1958097)) (node (lf 116557561364504) (lf 8191029985643268849676) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1269899) (lf 9060286522) (lf 7231817313704694988822) (lf 1269899)) (node (lf 12819226795) (lf 810742494819418156) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 981890278997311552) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162371) (lf 1103492971191943216) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 810733698323546136) (lf 8781532975879558823974) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 819754095073476660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 1144026463994675276) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 828739306377019400) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 6711476248) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 981884780365168694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 1130500272620437512) (lf 15101321425) (lf 15101321425)) (node (lf 3277151) (lf 8191147077034557440008) (lf 3277151) (lf 3277151))) (node (node (lf 1324114369164140578) (lf 7527091322972686172188) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 58829979607107) (lf 6711476282) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 1130514567211335702) (lf 2007219) (lf 2007219)) (node (lf 810733704162213916) (lf 909828289194442764) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1597575) (lf 94567328596012) (lf 8191048004439824875540) (lf 1597575)) (node (lf 12416589961) (lf 864776897476165660) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 119853479051322) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 1130496975964553252) (lf 8523800663) (lf 8523800663))) (node (node (lf 7526974222789667537028) (lf 117656804573256) (lf 7305793441184017317910) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 94566053527596) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 112158239719496) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 1130511271360757822) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 94565113888792) (lf 1071961177267748926) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 864790091615698996) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 117654590095446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 5682272789415183171592) (lf 3391803) (lf 3391803))) (node (node (lf 4362313745) (lf 119853479051288) (lf 4362313745) (lf 4362313745)) (node (lf 8338874188302428700867) (lf 100062672257078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 1130493675819008012) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 8781541966586139164680) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 98965106671668) (lf 7305676346494193844244) (lf 2483200005)) (node (lf 94569476931722) (lf 9371864809538799108124) (lf 94569476931722) (lf 94569476931722)) (node (lf 990906280989769868) (lf 139646433427514) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056381) (lf 134702523793446) (lf 2056381) (lf 2056381))) (node (node (lf 1140957193) (lf 117656804704342) (lf 7305793443383040573466) (lf 1140957193)) (node (lf 3959840787) (lf 954857685714108460) (lf 3959840787) (lf 3959840787)) (node (lf 1531270608053633044) (lf 119853881704520) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 1103512763743715396) (lf 3227925) (lf 3227925))) (node (node (lf 1252030384833749010) (lf 864791188308672536) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1564735) (lf 918833287144243252) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1144034160576118874) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 7674539163777948139528) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 139646433427480) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 981884781036519478) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 1130493676355878932) (lf 1957999) (lf 1957999)) (node (lf 85771235328024) (lf 7453151215494289850380) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1630343) (lf 100064618414134) (lf 7674728321559367811092) (lf 1630343)) (node (lf 97318390243469) (lf 1008892085283848220) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 8043735284817523802176) (lf 14966989007) (lf 14966989007)) (node (lf 140204310257855) (lf 1130514568553513002) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 936845489248239752) (lf 9329000548) (lf 828759099599880230) (lf 936845489248239752)) (node (lf 9002857885867424759972) (lf 94565114363948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 9371900864724097204300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522845) (lf 1103503968455868496) (lf 3522845) (lf 3522845))) (node (node (lf 50029725442067) (lf 954868679756480536) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287656622) (lf 98963160858676) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612375) (lf 1103463281693196296) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375445) (lf 7674593206973476683784) (lf 3375445) (lf 3375445))) (node (node (lf 10773132750418740527108) (lf 810733699665920028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 954868679756480570) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712305) (lf 1130493676490096662) (lf 1712305) (lf 1712305)) (node (lf 123154362794008) (lf 7010456379322219577356) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 42333143932933) (lf 119855827861562) (lf 7231862349700968775702) (lf 42333143932933)) (node (lf 16040583343) (lf 810742497637990444) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 1008911876761583680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227907) (lf 1103503966308384816) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 85766739034136) (lf 828759099868315690) (lf 12013723795)) (node (lf 105015777091751) (lf 98960878813236) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034138836) (lf 963886876543598676) (lf 15034138836) (lf 15034138836)) (node (lf 3326251) (lf 7674476113383164837896) (lf 3326251) (lf 3326251))) (node (node (lf 1946329101) (lf 954875276826345496) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 100062672142390) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 1103489669972656136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440993) (lf 891813890416492552) (lf 3440993) (lf 3440993))) (node (node (lf 11879637157) (lf 9371765730346996776988) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063694914) (lf 981896874993221690) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603)) (node (lf 918820094950866972) (lf 6124994653782087483412) (lf 918820094950866972) (lf 918820094950866972)))))))
set_option maxRecDepth 524288 in
private def p41200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f635880a68d0b1a1474d523b8dae1e3c3a752398dc206ba8f6c63f0c7618dc8f652378c6e0d7405d8363088a48d60d69233814e480437051fb8c7247d603b81708d2b18142fc805b00ba0c548fa46858c6e1a5400c801b00b202ac05a91dd1b2a0d7470d836d23f61a147424695a41e399c31b86951d0a0db41ad82e906020bfc7008e530376084c10f81f11c7236543758035018e48c60aa92298cf2487e34b80668d2b483c7338695048a38e41238db9009e01d49148639043236543428177013a47cc0b882e906020bfc70d8e011ca603ac0dd921ea45f03ac05386af0d621acc33c867d0d021b8436986c7035e059c29d81408d0b18dc1b0835d06020d8c70081550d0948a634a920f1cce18dc05680b104e23a1412282471c7236e4027809d02ee48a41ad8363245a08646ca522d8d0a055c0aa8ddb1c0248ae07a81488d0b03340d686e70d0a1c1c1475229a41e399c34a82711d0a091471c827b1ca606ec17483011c0208646ca922783e21bac33c86970192487c0aa92218002019a90fc155027e48760f891fd8d921e3c37851e9827e479e03391518d862b9e3d6869695a31b8c567c7af0d791a5631b922106b6479c31b86390d2a2b44910920f1cce0cfc70091e90c3e2b3c32a914d229120f6155837c8d2b483c733863723fa20f434a8363243a487a34ac63706b6479c9078e6723fa18dc1ae827b06b62b9455086950c0a17e4700831523d20c7424c8ae7150a18648a482b522a21e7c3da8794a4370db474d52158c7e18ec1b09211863e0df2907c079241d47f69088363242a486c77391fd06c6016c31b836105d20c2472981bb03e21bac37786790d021c0435992291d0a489c1435229855248a405d844508be029c0678ee2a45318fc31e807500ee36e40c98e1b02f61fca90dd21106c6485402d863723f2486c1b082e90612394c0dd81f10dde1a0435980a7017a03040678db91dc601d490380bb1c36116c2858edca44f02f402d8e85018603246dc8d95244b0114039521ba3f218e405880b904e2481c7428e1b240a142c8ff80c324363b72911c42d081d48469089214a437103c771842d1b71485631c86371c024854773922106ba02e413b856d1cce134c8f4d21b01c203ac8f4522186c6487c8fec0ad016247f290fc637244145ee03d917aa42b380431c86370a8a48542858e1b00ee05d490780e11cce486c1b1921f24430d8418f8e9aa43f01dc90ec0ad23fb02e413891fd1d09486e31b835b06ba0ba413d81451ca6486636581bb03e2485e34486f2a42b151429c86950c72180c2fc8edd231a13e42d98ac6a4271bcc05386890d6d484631b91e706b5481e31c9206a41f09dc11e520d80ee481a905c1bb03e148268f38e00a40f03f40ba5205850e480e053870124031eb435751ff8c72034414387010cf21abc0538447089247da8fec6390c6e033414387010e0e19e434286af0dce029c8fc8ee70ad215bc0d8817723f605c470d51fb82ee05e40bd8ddb1b72013404e51f98c72115422891f79da2463476e51f58c6e02d41b051f38c6e47c60568360a3df133c09951ed815a03648f5c37d06b947a670d91dd8c72453e03b81748f6718548a746958c6e0cfc56e8adb0c2a19543d986950f3e47728f3c3011d35477631b91dc8e3718dc13f835c8d271a4c38d51b385a2072e8d9871c839307240e5860ca3370cd429a919aa3cb12f43b286330d231a443d451e3a3a246da8f0c61523aa47468e887b2a3bf0cac2f6850ea3bb46fc56e51db8122110a8ecc6170c5d475e3b282b50d221c4416851d58c2a195a8d3d1a70e39474e16891c58f421c363d8870c8e5b18448e2468f8f461a3c3968366a3a31a543cf8632a39f19e43aa847aa39b124c25e51cb867219328e4c623078e13728e3c4710bc1471616082e0a387042416851c18bda0b428dfc6150c6546f60d4891ca377070c01651b98ec612f28dbc6210cad1c563da87148efb15cc3b087b10ef946d624c850ea3671ed438551b185660b428d7c5270c9946b609e82f48f331e642f751ab891617823b1c7a50ec51b3e34886cea3531d7c3b7c7b50edd469e3da879ea34b1a3c38c82f4a34717bc3b987a50f3146863af87698f6a1da28cfd19d0c191b6e36d870f8f4a1c3a14dc2af053602ea8cec0270052162a8cdc091032546663139197827a137a8cac3350c9908e613b8238a32709d411d51918ae61e8c3d2877ea31f124c25d44f5802600a41da42598382096411c410789ee13d40835169872a45a28c6c07b08c60e54209518b8c220c8419882dea3130a2c8c3c6eb0f5a1c028c2c6370cde460e199864ca3031cec8bfc78f0d9145f605980b70059070e0e181c50c190f4e02f846307a545ee2328412a2f311b405d51778a5a10fa8bac44708f945ce02c8072a2e314b4221516f8c6e30f28b6c3cb08f21cd48b5c7ad0ea945a603d84630815459e6c4850b1b21457e03d838f22bd459622e916380be0e341ea516180b2036c039515f8852116c205515d88ba0f4a8adc535067619328acc6030bea0cd48abc5350c9945560e382388f0f1ec43c351538a5a193228ac5470a2a114c32951518b0617ba8a7c6310caa45363cf914b8f6a1eca8a4c6190c6505be082816ea28f186c3195145895212ac016514385760d041945141838e09d40fe513f8932143289ec3c707c9) (ReplayFast.packedGroup 6 0x463456589d104b638ec7328e071cbe1164912863723e6029c90286b306c61a041ad86ef05d207d2912c05b017a03240618d73244a368a8f9cacb1cca142c903824323e6029c05e80c9018635cc6d192c1a5824b0a8f9c2430c6e1ac4359867d0d021b4c3a586ef03ea07cc1748007001647cc1b0816707f202c40bb84150102028c6d1425b80f209dc11e825b249a016c95dc04500e54a460dd92a324e308cc3768d498f5e1be24e8c15d23fe48544e8822e99f32b2c31c918d00b6392c76c81bb08b2482405e80c9018636249128dae95c349c437749d19596481c4e884530b5e17243c686810dde2b849518e5095c318e469c92a30a1638124e8cacb0c7246347258ed92546116437786810d66029c06889d11da92b2e234929093a318e48c6845d25223b6422c80cd014d08be90a92bb0492274495d91ff240e057431d822f1c0a06ec95186ed0cfa1be411985af1c2a2a6e91185e0845f18ec2f092bb045e27448ff815d242a488c31f822904c618e410e8a9b0b5e30d469c8d4902c229bc04d85b919f12a6e7258d89254603248c4422f93a24aec8ff921502ba18ec31b8a9b15be2b8411785af0b8a1784911922d1c95274695d91ff240e057490a863f0c7a18e49268193258e4b3c12380c315962a6c56f89d1045e05849048e04a59f368495180cd24254b1e31c8637088a113422c845724d23b24766807b081e121c2b452bba3fe481c0ae92150c724b1c12d8e3b1cba35cc22b80c92576368c01892bd07c20f7c7318e5b22be397c6d18e070c7e18f431c819302f64b3453783f314a94b360bd80a7010a4b2635787ad0d454aee96492c723fe096c6b98e5d00ea4aec1f083df1cc6396c06b84352597014405052c9a58e47fc12d8d731cba481c31f863d249a098c03a92bb009e0f841ef8e631cb6035c21a83bb013e133c0c8425b80f209dc11e825b24994b1e02d92c700f209dc11e8241249a0054039c0d300e54b1e8ff9207242a18fc71d928b01b64b0410e82631c3e06dc0f986eb0cf21c049618da3258b030c128828aa58701d4022809ca583016c03992bf8c7e18f4022804703294af6018868900d607cc34b800b0cf21cd41e6522388b6488a934c45308ae3b12346c73f014e1a3435c46898dd61bcc33c86890d2e1cf493452bba3fe096c0ae92151c7639746b9845701924a2c95d80b92446397c1c383cd0e6a1cf433c86890d2e1bcc035800303e54aee31b92b986c24ade17492b5a42607d212dc0750c6e09dc11e836104b60c0411352b3814e1abc35986790d021a5c39c9269a4d201aa958c79d0e714abe13b8e56a55b480c14752ab8cf21abc05352a984b608f2953c70905154a960da8240a54706ec0f952a19cea4a7e2cc838707a1488e03a86392445485690a929f018e35da94fc2251cd54a6e31f863b0c6e18142fc831506fa0d6a943c38709b20f4290ad1ff1c7a057490a8e55242202d405c928703764a3c31c92071c124a6c0f985991cea463473c80a70b5e1ac433e874b25223a0428583ff253b0dfc1ea52918c7218dc948529ba51e484a94cc681252f1acc05352158c6e09dc90a5295804e0902943d28f1cd6086c1129286a52707c490581b51caa09dc120529189ee15b2947c63908a6115c946ce79231a39d2903c077240d485690a835ca51718ec2f05289814e1abc33c870105154a1e7108d7724be379a942d18d1d994a0e07080eb23ba381a940c067000204fa935d26b089a363293fc083050e49f6352927b8f5e1c0a93cc07b08b602ea93bd273014d49be93780a6a4eb1e7436352738d8e49c63ce86b2a4df1ad4936d17f027d49ae93292048e131a243845269800a0f32933c5af1bed499606880c91b1947fe13d863f0c7618dc8ff52639c4a091472b52618f5a1b0a92fc035018e49760aa925b80ce493e0539201a4021a5a913c4d90289486e1ad8363051d1b5e3c786d69c5718fc31d863723d51a167158d6b07be38ba0aec63f0d0a493c03a815d244e09ec90d826324b3071c12052538c6e0db417f835aa44f1a149138e8504e218dc923c29d06b9489e0ae8e391ca606dc34282430c7e0a0c1319227245b0334904522784ee493c03a8241003a491c22280baa41318dc05392050d660d8c340835b0dde0ba40f8425fa4160d8c174835a82bb493c342825f0c7e18ec31b815d04f647fe1b0835d05fe0df20aed24f0d0a097c74292591b2a032412d8e671ca606ec913817723f6386c027924700ea027c121863724120d6c1b1828723fe1c047718679086a10b433b86f71d823b741188037070605740064ae795ce1baa913d22724b23652913d24f0d0a494c13d8e53016a097c742863724120d6c1b1922ca413493c342825f1d0a096c73381bb05d2489c904525984323a6a92bc287230e07c292ac7ad0dd5494e927868504be484631f863b0c6e0d84908835ca43709c431b921b06b949463d786d2a49f1a1492682710c6e0d74342921b249b18fc133826b00f209dc92452478d0a18fc31b80a9015a0d74151924704ce492e135924983820902923c6850c6e02b41ae82a31d0a0d8c12180d723fe3b8a8b6c4150c7218dc8c6842f085a3b447608ee308920e041ee92431dce11942b4856d0ade134c8b652458f5a1cd2921c449014e1abc35986790d021d5439c84790a760f2a920c7af0d6148fe0b386d30cfa)) (q (ReplayFast.packedGroup 6 0x4c9c03386970d321eb43d786eb0d7a482c72193291b52092c1238e2703fe39b2994c0770c724c946e5811d02ee05c2992c0770c724c92993c0770c7200c40198da91b964c9607b818302e54c8e18f832115f14856990863723d747ac90a835ca64309fc98fc271045d4856155863f0c76485413f868106f947ae31f86370c760a0c117827f0d0247aa98dc2bb068e0caa98ac6bd0f5e1a62985ce070b5e38528b3d1671acd4996075867c8d2b0a0c31b822f04fe0d84907930b262a0a0c117827f0d2a18142fc863705d20c541ae836324ca4c5e23585d2a4cb481c98b80bd014a030c068931b263a02cc233846108da49947278db31c2e3b8476a8ec92416011405083870a161bcc20a87790ea20fe298ec6370ba54c6e6d18e6300ea4c6623080baa62f0a1c382879d0dde4c5c98c920b1c814c6671d81f1036e087470f5317850e1c143ce86ef0d364c5c90581f11ae63974001806b0bae0f8473153179c924c5c2eb8e4ea62f11249445315850608bc38d83630bae08449329314a507399472e9283244d4c5613f9306a6270e1c00651f388aa11448f953118c6e0c041b0530f81a64b0a986c0f723b936fe6df81511bbd4c2e982930984fe1a0631b8680a607016c98153078c6e174c2229204a60b0a0c1175303860205226f8c2b51be149b693686b50de2029c2e381f6a60308cc977c0a724821be296fd2ef25be368a97fc6391cbe463472e520980f209dc11e8241048606d490452fd8c72103c90d84150062021297dc1bb0b3207da97cd20b03ea166472e4ae195c2482a97bc79d0ddd4bd66f18dc31ae64bce0a9813ea5df09441238e1ea5db1b9496bc79d0d354a6e31c8d89231a3612918c5af1c9548b631c845308ae47ce725918d1c9119f605392730289097e31c863709a613642b68e50845f097c8ff867d1c960574117929b0c7247ca33cc6790e020a3a12fc22f23fe4a6c10d825e9be30b3c344c1cb06551a163da871c8d034ba41ae425f8cfa08bc90a8639044a097c8c68df71c62362406480350d0a0a2c38286810d3648b2342c243048a483c72f425f844a19f40ae92150c76097c7188e2f255e115c2cc85e11ad638bc31c922322be367c34292bc84bf057490a822f0cfa1a248ff81b704be362414480c9006a07cc91886ea84bf06dc0ae9215045e19f4344825f0c7637c42cc85e108e2116c90d825125ad37c690a92af036e37c40f952af8192030c93292231ab937c637586790d4601ec90a8639255e4a2c911845b22be35742078d8104a200f46f852af8dd619e434b8035245b05540334df1882a021a344c6391bee377c6b28df5036e032422b859903e61a241f083df1bf6457c6f8425fa3fe17e433e8637245a0d6c302822f062a097c31b92ed255e397a976c63706b60ba40ae8639231a4bac13b8e3b1cba115c2cc81f50f1b1bbc340878d0b914bae31b835ca55f09dc1ae522d845e47fc31b922d255e4bac6f152afa45a19f4117921523fe057431b92ed255e4bac71d52af8c0a17e49798315255e4bba979c639231a01ec18f92ef017209dc2098e5d06fe115c2cc80cd17a226e409e92f18d1a0f42977c63706c14bb631b8e5f25d709dc94d92e9863e0d82916d1ff045e097c94d521b8c7201ec8c6840f1b5a10b4764425f8cfa08bc0ae91ff0c72097c72591f39bc246348f984571c91097e90a80cd043619f40ae863904be0914718918d1c5e115c90d467da42a033433e5225849208ca33ec15d245a4894229921b2429097e0dd863704661bdc37c86790cfa1c04376825f050d486e31b80a70d5e1acc33c86810e021bbc90d920aa5cb0b3c970d1c50c6148b697292e102ba114c916920f25d208946b952e9a4be086c70f522da5c2057422992150c7e090c9168263043235cc973c0c9251148b69268075048648940ae8453242a09dc9168240a5cb4b84912815d08a608bc90a92e51bc601e413b823d0482090c916c1b524594b962d781bb044a086c6b28ddf01920914971c2330df249ec14552e1a3fe08bc94d52df848a367a912d1ff244a390296ec03300cd4b6e15a91d3a3a618c2912c15d23fe08bc6f0845323e7089410d8d6f24be387212dc0cd251108be8ff825b045d0a2672585991d8908be90a91ff0c7618e48f99225045e392c03d82890bc2488c22d915f1b42103c7228247007a105496cc28b24fa021a67cc7af0d490a2606880c31c9e488c6d0422f82ba47fc117922523e6485431c8289231a33e496ac2451c62086c747428982ba16640dd92150c6e3b1496a828925af05742cc92150b864a2c9118dad0186482296ac15d0b32485431d8247153636b2969c2e924154b4631c8e051c2a16648c68e12a44b05748f985af08a648548ff92250492033414587010cf21abc37b823303723874053821d019235ba912c15d23e648541249224a59f3b245658ee0a58f36b45658db6a44b06ec2d78637051308cc37b86f90cf219f438086ed24160ba41ad8363051147ce903822f02ba48548ff86390c6e38ec70385991cba463456592251cbe3994229850b014e1abc35886b30cf219f434087010da61d2c37789d123e607c490dc2e9243547ce12186390b3239748c68e5f08a618ec31b8007001606dc0b383ff07f2387c0bb85c1010223546d185e101ae013c04e49d188a64a22117d20702ba48548ff8639045e) (q (ReplayFast.packedGroup 6 0x15c426c8d1c93a339b472c80cd266218e405c84131d4a274413e8e4303764b8a4e8ce6d019a274475651eb819a18e48c58241013602e413c840f1d5a274475248efa40e18fc31d88ef24e24cc431f86050bf20c6418981fb24b2080418f826325d523be998863f0c0a17e41b192eb0d7a0c6418981fb24b247aa381c71d1c1a23bc99b86bd86c61af4381916ea66f18ec31f83250e3a3834477927186f24cd2477c8ef064a382438e8e0d03fe18142fc863705d207ec702831106320c7c93882791c360d940668c91240a194422b8e191596384a975c637153a2b941a18aa6a4e3381c0dd9271241523be38e832503fe23bc9758e0491df3834998863f0c6e18ec92c88ef266e2a745728343154e0c7c1ba53378c7e4cda477ce0d0c7e23bc99bc2630402382a99ac6bd17cd23be31b88ef15394bae192871d0c7e18ec0f6837925d54cc631f807900ea099c41b5309a41607c49528e06a5d71c7470283251c1238340ff863706ca03345f38c91050e48141a38705088a1e7437781f5263a171c70d471d864a1c72908d321261238aa8f5c20104c50c9615581ff064a1a0699092ea864b0a843408e0d064a18dc572834305562a9a477cae5068e2a2a35ec6370d7a0d041a38c908d7b18dc5eb8343171d1a061109207064a18142fc863706261a0414e8ae50d7a2a2a340c6050bf20c4c19286370d022e3c64886bd868e3a1a340c6050bf20c4c19286371d0e0d0c1a08bd6864b0a8454e41ff8c6e1af40ff93210d0107fe35e81ff064a4cfa381c34516fd0c968b786050bf2481c192831316fe0aac3818be6864b481c141916f0c0a17e4103831916fe0c941558be6864b481c1a283671bda390c39582eb0e1a0c9235ec1ff22de18142fc871d0d7a481c8f588ef1cda4cc49088be6a66318fc31d837891df18fc31d88ef06f22f9a90ad1c5059d23be8f5920722de18142fc88ef24230d1490a8b7e91df0a14121918b240e37b472c88ef048a091c7218e271b5206ec10c9325046e35f46e586fb264e054c34dc79d0d36019a8f5d20722de18fc30285f90c760dd41898be716fe1c0e1a28e868d7b382c70481ff0e3a3834444916f048618e431b86bd015a02e43818e03048a09447038d9d047e09e400a8e1b0142194470c85690c7623c624385e08e0707fc38e8e091112090c10082191ace03244788e051c1a38248b787031c0d1af60ff888922de090c11e8e07048a1af47018d67040203247028703837608dc37d86f90f3a1ebc377870324160d14147471da64248420ffc63703fe4c848f546bba64218dc340c2ab06b917ce30f85410cad0a5e990868083ff0a5c0ff8e6d04420a5c74341ff8d760a5c70692071bda090c8c58e590be61c743da870b048a091c6d493251b96038c0ff932b856a0b3a35dc2970be61c743da870b05760c9435d48ef8402081c71382451cd90c9617483250486462c72c8e8711de09141258e6d1b52087c6be80d5240e37b403b863902ea006c014925f088a02ec209827326533a942298eaca31701dc99548ef9d0e01dc1218e27059e08641098d7d1cda23bc6d482471cb223c60e0823e91df032499392071bda4c946e580e302a64b7498a9328864b18dc19246bb85d20a5c31b8e0d064b4c841b04297848618dc192829705d20aec1a3834111e223bc64886bb1c0e08fc01381c71c0a0bb40a48ddc8d7718dc478833f04861814998918b16d21aec995c23f2647009c8ee46bb8c6e4cd470f4297864a0cfc2f9871d0f6a1e7c121863f0c0a17e431d932b06861aec9918077240e0c4c5c78375052e08f472b53238486381c99b807926454cae192833f048618dc478932b240e381c99b9323836a08fa35dc6370d760c7c64891bf191d1aee31b8bd7237e2f522f9c6050bf21aec19f8325065e0af415d82b5266e481c9958343267a17cc100932306322e3a2f9d20700ee18fc2f986390c0a17e41898af905c203dc0ba533d8c0a17e499e932323160c4c57c533d8c7e17cc3028b1f171e0c7416f5337848618e431d8e0700f208fc11e8015005607040e380ad017209b413c84131c0638147048e1b1c2a09440f884531b3a1bcc0508779082a1d441fd83831c1e10d42f04325864a4cdc99e83432682382c35e82010426359c7028e09019219e690586790dd54d0670182451c124cfe1108e0aa67b0cfc31b8bd72676380c1228e09044218142fc820b06214cde1928637068e0d0464893372677086c70553378c0a18dc701918b16d24cd60ed8d50864b0cfc31b8325068e0d04648933726694ce61558378a66f18fc31d822106f14cd631f863b06ed4cc631f863b265e074c31b83211ab22da4167932d8e261cc43d59146864b481c192833f0c0a17e49958343265a074c998820106322e3c9918bd5059e4cce30a92e0a663481c31f86050bf218ec998532da40e18fc30285f90c764cb4998c313171e4cbe1558374a65b1814996831d23162e3a996d20726564cb457c8bd50c2a4b940ed8bcaa65b18142fc9214a65718142fc863717ae0c4c90ac20f06311aee195832d057e0aec15a81ff83fe485435d46bd843e086470482451c051aee7068d7d240e37b435e8da9264a372c0a892071bda4c946e5813f0d861b243d6878f0d761bc4994920b007e390c1018e268d7b092c1238e27042a39b20ffd2151c1a481c6f680c702aa) (ReplayFast.packedGroup 6 0x174c2858ed50196112c05386b30f3a1ce435887af0df21b4c35787ad0eaa1a5c02d80b3015e11ac76283e1276e08c498b816501c20024a0ac3cb281b134c0a5531782ee18f41219317013a028c028843aa62f3b54225863d0c6e10fc6d78081181214fc23c4e2b8a1638aca0b9313a81a4bfa715ced50896502c98b401982c2058c7159415003202d413f93131d5500666ff86370032506c7554019864e4c4c732801d00320902a0ac161282a508c238942704e609fc13c93b91cb24eac73680bf0062091ca16d35f010550ae00f80baa853118498e5423a82a18f431c942300f6119c2078413082a0dfc1c7844300fa509c13f93b924864fbaa13d421284550961228694a84750542858e2b02c6058431b93f51d4a09fca0dc36106ba0ba41b193bc9c57058c02d8e2b26263aac13f93111d2d4c4e31f83271cca01e413c823d282e090476c81b5038238dc01a93131dc21184a0d53138c6e032c22380a70d62174c3d7846b0cf64c4c7664e2b80b65054a1193ef04fe18dc1ae93110a16507403d846701760abc71554238bae142ca0a863d0c72507403d8467081e104c20a837f071e110c03e942304fe490c9dc54238a165074a10c46726395076752827f2839507e24580baa83b4c4474754158a160c9ca0a93ed04f2505c98b541b8176176ca0cc0d704d5505e03c8279048200ac31c846708254c5e31b93171d895056193940d88aa142c31c940d08e21184a098e5f280201ec20780c700621054966541388c2504631b940f84f2174aa06c4550a1618f431c940b00f6119c2078413082a00ac1bf838f088601f4921940104f20902921c0cb07c2490aa05ce5f1daa031c03c827904820f840e08e3127cf029c01a93e6a813177c73c54079dce13647004d198c0617e41de84f90c7218dc72c8de31cca399c26c86511a3150166db92231dc1500e6dc92231dc54ee67558ea91b52142c9dc54019cca368c731850b2446397a9fece0127fa3ab29ffc6510b4634fa9fec0eb27f70c9c0b553f99bda37dc1fb93d0a7ef494c72b537d8ca24df235cc6b9014d4f0e19385af07ee4f0a9facdff0a1637da9f9c79d0cfd4fc697f84531ccd47de31c91f6a7df18e47518eab231a142c75253eda5fe142c732536988264f341c78e9ea4e318e431b9369184a05ac0759270a6d34da41938de31cca194426c8550a7d719441a753e9814e4f9e35787ad0d2e01aa9f2c4cf0a094f8e20a840ea7c305e46e153df882a11e29eec15302814f6e0aa8140805f00bc03553d98c0614e42fc83bd09f218e431b8c251836142c9ebc4d91bed4f560b8930b1c354f4e6d78db90a164f462d783fe94b718e431b86510a16296a9e7c0a7279b1abc3d68697279700dc1ef806aa2d715c48b553c9a4a63a5a9e3d2d70eb14f160bd8a02a78708d42de83fa87ef0c9c004800b02d60fdc11b53c1a31a3b629dfc4d90cf94ef60aa9346a77705549a95269a4d23b442278edca773488c75253b7800601aa9dac365064e2a3a9d9ce07276306ec9cf53af87c211fa9d6c32718394eae31c845108aa3a948c68ea2a50b4a1476c53a986ca31ea9d3c24305154e962cc92a2a6ef16649bb539d8b5e4e729d1c6370ca20c9c2d28c3ca74316bc611539fa42607ca9cec2330b7a0ff29cdc5af1cb14e663d887978f2e17ba9cbc2a104794e560419341a6821bca9c9c1bb064e090c11853758c7218dc9ba8341068a30925c5c6390c6e2e2c63d834717c14e462e9822ea71f0c9c1a4538da5ae1c129c5c4e91d454e262bb8ea8a70f031c037538589a615bc2b35383806a019a9c0c155018e47a29bfce6704aa38e29bec5af1db14dee01880331b424c946e051f38c7247ca9bcc365051d4dde1ef83cca50315c423f51e9a5021de437981f1000e000c8f452818d3e1b2c94051f988b247e29bac6390c6e2f0c1a18b76a6e71e3c3925229a4521aba9b8c451014d4dbe73682ed1bcd170e8fd863f0c7201dc0ba80f70c7a065c06a80e102ee06ec09f86c30d921eb43c786e10d6a1bc40d780a703ee15bc31c807702ea006c31b84450b8602ec2b4827323f23b9a9b6d2750da9490600680a7248219ea37ec7790df9492603c9248a6d34da470d4255838209529b5c05b09da052a9b4c3271ccd4d9e0e08266a6cb09b471d536381ea4c0a39fc7290e7d4d8603a825704794d7e96480a6a2d7029c23f916b0d5d4c5601980c702f201a498a811ca6bb39541938e6ca6b701e499f425580f2095411f5359a5da06b29abc161133d4d5696b86a6a6a703ac09f5351864e08c29a7c27106b94d368f580a6a6970d0c1b3534984da090238fc7b10e3d4d1e06381ad027e49d43725345a3ba03dc903815502ae36f29a1c75b0e521ab29a0c7790d554cfe0e3827504814cf699b89371692044c4f65337a66e044408a8a46a66f265408c890aa6631de434352719bfe19447005201814e48040345259802601140cb8172a46748cc0d851eb8f1e1ad268ec49523c91a46348876493a31edc3b8c7b10ee11e8e3d287a291df1adc05347619c1a481c6f6471da40e382a381c7b10ec10c960a882d083ff0ad4168417183fe0c9438e8703240e23bc73693310c7e18f431c817502e2009c01480f7032e47ac4e88d1d1d5a096c222845308263a9268ecded0c7a17e431d8603263a1184236846b1d523aac2bf8ea309f2)))) (q (q (ReplayFast.packedGroup 6 0x6431c834b231a022431b83271d36194461c8e2b111e032c756488f8c7638ac2f091f9014e1abc3d68755111d38ae22d8e2a911f194431b8639111e01ec31e93cf081e104c05d8e2b28030e3c06a8442a79f194431b8639231a30e48fc845b280216649e78e4ea803088474653cf87c24a0274dce9b017e032ca014e9b9ca606ec31c918d00f647e405386af0d621eb43d786970df208c474d8e852796091c1c78db9085e104297ec45b01ba50ac20946fb87c21bea74dc2211d351bee03d86390a8a14fc1e5847906fe10542084089869600648fc863701121bec9ad93ed1cb209ec1b0943f05d20c246f1924381d64efa37dc019011230541a5807b23f218e437d9243017209dc136841327de390c736838f0b320324a0e8e9ea4871bec00c8089182a0d2ca1f9242a5330db472052438c7201ec120802b08221054209845b047a090c8c691f90c76029c35787ad0d4650da756ce4f0b323b2260ac15d1d591bee04486390696463400c91f91cb23054a1f92990df530569f6834b00f618e405c840f082610541bf838f24864f3a37dc6c70c6e0d8417492831bc64c4472b4089869601ec00c91f90c721bec05c8413071e02249ad826f27da396c72a803707be03249f44089869601ec31c86fb0172104c01580b5182a09b411f8089185703240658c1ba836488c73e4089848600642fc86390696463403d8413071e00a420791f90c6e180c05386af0d6a1eb43c786970e4a4f2c328928b08e2488c044834f05d2121c615853b1836052427c4089814e1abc3d686a300f618e4207841502c2022497e8da1279b1664a0453cb9da24f2c7604c15869601ec31c86fb0172104c1bf840f082a00649f68e672486305405f94008df70d2c00c91f90c7250fc37d935b27da029ca22915f279a396aa22c63b2887082c2f054418b6a11eaa1fc07b017a032405f80cb2802090400e80bb08b639f49b08db28df7006431c834b231a01ec8fc863b014e1abc3d686a30df6305411e8241048600ac209841108b61054a1bc5e126c250dca1cc031010d50de6d98da11b5a0f849d1c59925653056328801923f2029c35b87790f224fb471d85cd8b32173237dc07b0c72399c11e8241048600ac0e084111c7210548b68035010e36e21a5c50b0df650fc285834b1cbe006460a4eb589a6053a1a5c6fb0032142c76e91f904ee09b47528e790ca2032405386b50f1e1c9475a836506953ad600c91f90df6142c1368e790192029c35887af0cf602c499f8e4b1dba09dc7528651017202d49d1816328120a248b28eb5006e0f641ea84d306fe00340f784f10cfa4fd2a04c0a70d6e1de43c885cc8df7006428593a323f21bec05380c928111bee00c850b0df6397c9d186370d661e7436386ef285e3a941b082e924165104725542f8d6a1e3c3928edd064e19441a585df06ca39e237dc0190a163b748fc942f0df650daa17c0c9017e39e49b08daea7470064285942f2872397c9d1943fa6423a92a1cd1f91daa032c05386b70ef21e4476e827704da3a9473c86510b9616dc944542f8a163b5406580191dba47e431b942f286e397c05386b10d661ebc3ce86f90d8e1bbca1c943f1d4a0d84174944186124eec9fa543f9dba0c9c3288ed50c7a18dc31d943d8afe15c461554398c6e392ca1c8ea528774b4c1b054399c9606ec19393d9a7b208c2a1bc079267e0904725801d005606d49cf83d5051150be2858ed5019600648fc863708de0ef437d8e5f014e1acc3ce86ef27464fbc1b082e92416392c17f8e8ea747142c60ad3a31db91bee05b80b30032142c8fc8637267e09047258027036a029c359879d0dde07c4174814906c24fd41768ea4803318e400c8c15285e01ec8c68467282e104c7668e65071e3af401b83df286e3b849118db7017e5064139827d1d02394412381bb046201ac96b86faa83301ec2338639283150de065844927d150be2eb8c151db23b840658447285e09cc13c8e811cca0924944542fa85e4c72a1ac447070e50ce1f083cca85f305476c942f1dc150c61b68e96a85f30542358ecd07c202bc059844701960064a108e65014e1abc35887ad0f5e1d5437c847b082a0fcc20b841b046a3af46db92cb84864b2aa10c24103824f9c71b4c158bae3052a0dc0c9017e36929e7c50b28024bfc72d80bf00621154a175313849208c260acc1504fa09cc05c80b10a16006431c9313283646342078413082a0dfc1c794211cfa3b2475c80c908aa4f3aa17c3df27d15086065844b2486029c75886af07c6473aa0ec3df2565506e76a8e791c96032c22581bb014e1abc35887ad0f5e1c0437c828b27b316dc11b5313982a09e42859312982b18dca0f8c149c5718e4a0d4c158c6e174c00c8e2b0a1618f42fc863b0c0611ac2338ec5283a13e49fa93d909b214fc2bf8c149c5718dc715941f88c2174aa0dc07b2833104c00f941ea62f01e4120801d283138aea108e2b2836142c00c863727ea3b5407580cb0896029c35786b10f5a1ebc34b87550da61be40b285d31daa032c05980af08d63b141f093b7262e08c2a0dc50b003218fc02d941b08c2176ca0c941f1cbe39e4a1780bb00ea36bc1338247103d50be73c8e5f067e18fc31d80d706f2509e6d782672847091c9da541f8c7201eca0f840ea83318fc03c823d048202ec0e09418a837006471594210c6e) (q (ReplayFast.packedGroup 6 0x398c91194191b46064c139837902f63954954c3651425391631c863708ca15b4269807b08260e3c1bf801f00564634954933f282e090413680a70d5e1acc3d6879d0d2e1ce49e58e4528963922722c3cb07a20f7c2cc8e44a55318e4232807b08260dfc1f692ff0d1a4aa275ac01927be3ad4a1f92689d6b006431c8637014e1abc35987ad0f3a1d5439c8eb526b6397c9e78e2f1cb94f3e9ad86390c6e0e1c954845f1cc60f8423f938507954aa631c86370ada15a426983cb07c24f3a75ad2a9003250f40af8eb500325124a26c6390c6e38bc7245449814e18e431b9449016a02e42b684e928954e9e9d3823ea89701e4359879d0dde1abc3d687011cea0a2c121823f004e06d40f882e905da05246fa544980f218e431b823d048638bc35787ad0e020a2c73a4eb580f2029c359879d0dde1ce41de94491c960a240f981f5036a002c17482ed04820f446fb80b51d69512605386b30f3a1ce431c8637070e511c70e80b90ada15a426983cb07c247be2bb8e4e9c3b01e435887af0cf61abc3d686e90d2e08f41208243002a009c0da81c11c3a00d400681df00d6039416683df1b8247bc7225447870e01e405386b30f3a1ce431c86370b320f44269856d069702e412081b5273d057e03c80a7003209b412a8c39047a090412181b502be50fc1a58ec4a87f18e431b8e2f88d2367e274856c86971ac43d7867b0d5e1eb43518e2f1b5a00d41a5415f814e1ac43d7867b0d5e1eb43518d9f006a4d847258da1070e057a6cfc6b10f5e19ec35787ad0d4638c46cf83870062057e0af8082a87b029c359879d0e7218e431b8e5f1c764ef472e8acb08d250f46f153bd8c7218dc1c3859907a250d42698e6308be15b2954c01927be0cfc30285f91cce3b7403c933f1ca64aa493483f515960c6470086bd01d60bb45bf816127794aa67338079267e394c31c8637014e1abc35987ad0f3a1a5c39c92a91da22b2c2348e01287b15b407582ed286f134c33e52a98c7218dc1c392a907c23b8ca18c45f285715dc2b452a980f218e431b83cb00d6134c01880350ada36e471c80b925514dfe359879d0dde399c03c933f1ca64dfc13681b7048207c400e802705d20bb40a48e00a7bf18dc23693df283b09f42e953df8c7218dc236856d27be13a4a02541b85da47a2a02d3e31d8a397422394131d914f8e22784491cbe504c76a53df88da18dc05386b30f3a1ce49ef93e3281e39729f1c6390c6e11b42b684d31596504471d85cd1bc54f7e31c863708da15b4269856927920e1c1e583e10ba609e49e7c5771cc54f2672f941328154ee631b92b388da484e13985d28b9b03ac044c2ed0cf9006631c8019011217348c68ecd24264acc75e8eab1c573b9c715845726ef06ec9b0c599273d3af695983271d794ace05f80cb28093af67738639231a3b3422b807b014e1abc3d686a31d7a3a048e38ee12446116c4478db69d7b18e48c68ebd1dce3b3422b80a70d661e7439c86ef04163b9c76684571ca206ec2cc81f7110e0f3c17482ed09a6053c6ff52138032022477386390b9a4634766845700f6399499f8e510b32484c0448e650b9a0324a1f826d1d01484e75e8639231a4acc7664ebd8c72463476683df07c23af48af8ee08b9b02242e680c91d02032c2ef8ee09d37166461a4c3984da4d822e6c0891db2173461c8eaa9c5739449e491fe98730064044822f0c6e09c4a18835c98570ba460dd21303e1173600c80891dce114c05386b10f5e1b4c37c874b0b9a4d6c9e18e648b9b00640448ee708a6029c35887af0df239442e68e650b5e0c9c0dd82368b9b022400c8ee708a6029c2e68e810df701e49448243047e07041298e368b9b01e435887af0cf61abc3d686a3011209b49b0823d048236dc12181b500620d2ea1c808307e2057e0af800c8113031c044801906961734615807b23f218e405386af0d661eb43ce86a30eaa1ce437d91ff1cda4fbc7158ea918364ee2447c247111d1bee00c91f901120d2c2e68c2b014e1acc3ce87390d5e1eb43aa826f1d5a30e474d8ead0c7a18dc31d86fb28794c7e1f0807b0c724c7a61cc26f1d5a058461c8e9b9d52494c7494c3984de029c35787ad0dc218e48c68c39014e1abc3d687550d661e7439c8e2b80f618e41f0847f08f614ec20a83cb06fe1042615c3271c5609bc6158e2b04de08a474d86512516488c31b863f04ce2a84102820f25be39aa715c20b1c564a2a8e3c63b238d4c7ea1983cf06fe14ec9ef84109d3747e405386af0f5a1a8c31d8e85238e01ec31c94031dc6306e123845b111f4f8ca1c45cd81120d2c00c85cd111e3a6c06480bf01964ee41388c1a9d3700641a580890b9a223c03d86390172104c1c7837f23f2029c359879d0e724c7c00c8c1527de390c9bb8e9e911f08a419f82990501173606380890032223c31c834b231a173474d91f9182a029c359879d0dde4e941178e429d3708bc75145cd803247e4044888f182a029c359879d0dde1ce435787ad0eaa18e41a5918d0c7a18dc31d8ead1d361beca1e80a702c2173435b46fb8c72463431b86fb25333a8c1ae836d1d193a6e74d8ec88b9b1abc3d686e10b9a30e62b88c388d6f18dc721929906b9173635b87790f22173297ec2e906c13ab603d863925f93a6e31b8e4f1d5206ec2cc836105d207da61cc6371d460d741b181b0911f) (ReplayFast.packedGroup 6 0x471c00c86390c6e057c2b4802f27124a6613f85d2a48f029c35786b30f5a1e7434b873925660f2a8e3c4090c72006431b815f0ad215bc2b684d3005e471c1f08449263a09fc35283cb06fe0e1c6028ea48813082c20451ef86120d82204c15f005e00649098c1508ae1024604c68d0d6f115c1de86390c6e15b426985690d6e0dfc1c38c05051251041e74c058c721cd603d84128d6f115c31c86370ada134c2b483d10b3247ba204c02f02be484c60a84570c72006431b85690ade15b426983e10d6e029c22b83bd0c721abc35987ad0f3a1d5439c847907960f3c20a837f08120a2235bc3e1005e057c9098c1508ae18e400c86370ad215bc2b684d3070e0f2c352c7350f5a1d5423f415f805e0064234846d02be3a8c1178637017200bc00c84692532057e017801908da117c0af8ea9045e18dc05c802f0032117c0af8ea906ba0db4749415f803211b422f863b0bc2082c017801908da30540af8465088a02e431b80a70d661e7439c86ef0d6e06ec2cc943503ee4bf4752415f803211b422f863b0bc200bc0af935b27ee39620afc02f003211b460a846508be111405c80b30d4a3024602815f187238ec34693bc980b18f403e841b087e3012604c6371cbe3a94923823c980b18dc6038c090b823012352c02f0032111405c863702c2513c352815f187239641ae836d1cad057e017801908da3054232844502be368aa27c02f003211b460a8465088a057c72f46a580620e1c20d80850d4e1a943ce87af0e721d5c75a402f818e00baa0ec2ed0b5e2dfa9e2c45f08d23b229e1c05d04de02ea550ced51dc616bc550516d9b6630e47314e458da61be43a593c295433a6c727402f803218fc31c86371c8a08a4193802f07da4634232856928a245b49e2945d1cea4f6490d9455289e01f412391f70b8a099c55053d98c6e1134a0e91f6a78b01ec31c801908ca104c1c7918d1d6218dc2b4822902b618fc31e8e49278a484c73a93d9243601f41238267032605ec4e153d9837600dc1f1806b0d2e1eb437b93d8a80716dc11853c580f618e4232840f231a0fb48fb844d090e3b228b6d451003218dc01784651c8a0c9c22b844922da507475cc07b0c721194209838f06fe00a400f86370ad2103c2438e4f1d7206ec01b83df00d61a5c3d686770dd6003490580eb05d205246fd516d80f618e400c846508260e3c207815b0c7e18f4760916d28060f7c0c993c4a8a318e400c8637005e11942b4856f0ada134c03d8413071e0dfc2078415231a391405386af0d661eb43ce86a30eaa1ce4a288eb1006e516ca26945d1cea517c90d8247010d517e1f18478a8bb01ec31c8413071e007c207826f1d5a02ec06a9170a8b700bc03d863900321194209838f231a18dc2b4840f082a0dfc2b684d3014e1abc3d687550d661e7439c945128b317342768df4a8a33ad41e583df0aee3ae2017c0190c7218dc01784450ada38bca28945789d23b12a28c0191c8a00bc71786390c6e11142b4832708a6111c1f783f5180e5144a2a84871dc5514631c8637088a15b419f86050bf2515c909926928a2394c56582ed06322dfaa2bc4e9289f0cfc31f863b1cea0de49dbc36517cd484e31b92129c5f18e431b84450ad2113c22493b6805f391400c86390c6e029c35887af0da61be43a5802f289e4f0c7178ec4a89f00bc00c86390c6e4b542b684d3275e5154a26944f0b9a3b145658df6a8ab18dca0e544f8c72006431b92d50ad215bc2b684d31c8a029c359879d0dde1ac43d786f90d5e1eb43aa8327067e14e431f863b289a06ec11b83f30b9a5144a27917528a6121c1bc8c0917ba0d149055453a59e37eaa27c273289d51467688acb1c01513e96a931d275f50fc76852d588d211b4768402f9c8a029c359879d0e721ac43d7874b0df21b4c19380190c7218dc01793c325aa15b42b484d328824ebc1e5544187c24ede2bb8ed4a75f1be400585a5046d4b5672280a70d621ebc36986f90e9600bc9e186af0f5a1d5434b83270032117c76a83e1276e510411b52b3800a01aa11ac289276100be00c8637046a00bc76e846d283900be72280a70d661e7439c86b10f5e1be436980190c7218dc1fb802f017209f42b6856909a60f2c1f09384846b08d472280a70d621ebc37c83272566392c73c81bb25aa08c2959ce45014e1acc3ce87390d621ebc37c86d30d5e1eb43aa8701064e006431c863707ee513c96c85690aee4de473e4235814e1abc3d68755003218e431b92b304de00bc76e846d285215a476a856f275d00be72280a70d661e7439c86b10f5e1be436986af0f5a1d5434b8327003218e431b83f728920f8475a83cb082a0fcc20d84d3005e222411a856d048602bc23680a11b714ace00c863728a24acc76e54519c8a029c359879d0e721ac43d786f90da61abc3d68755064e006431c863707ee513c96c94490ad209cc9c2544f8c7218dc1f08eb507960fcc26982370ada06ec2368e52a89318e431b92d90ad2174c9c2c5771dc54b6622f846d1dc53ad631c863707c20f2c9c284789c8b006431c8eb507da01ec8c68465081e104c20a802b071e3914a0c9417048208fc1368243289247dc73a8eb1089a00dc96c921aa89318e48c6845708923b04a0193cb006e4d54043541980f618e42328413071e0fb419f815b0c7e18f431d92ff1cb6115c22483df1cce))) (q (ReplayFast.packedGroup 6 0x37494e516d80be006452dd45b09a60f621fbc17b14b5020605386b10f5e1d2c37c86d3003218e4771937f23ee037419381bb07ee0fe444081690462105404081770486028c6dc46e9803218e431b946b0dd216644648c211a760c9c32894691cc91ba635887af0df2006431c937f064e06eca018c2283bf057c00c86390c6e02cc05c85d9014e1abc3d686a30d2e1ba4908939708ba3b847718651184a0c9c731916d04aa090411e80311c6a005401381b504864e0c0ef8083059a04440bb812d1bad484605386b50f1e1ddc00c86390c6e48447288e5324e31944a2d8d3b078e3302908c0a70d661e7437780b90166006431c8637242216646108d3b064e0d1c3288e65254a07da908c0a7003218e47738ee326fe116ca178dad864e1a962d58c2282bf49c46d68e4302be18e431b92110ada15a490984d30ade4e2c1f086a51d69484600c846908da11947518c151d4a16641c3943524224b5639b92b38f5e1d2a6d6cdad24e31114224844d088e484c8fb4dad82be18e431b8dad0ada13a4938529d80f209b405d52718c7218dc2b684d32426029c359879d0e723ad4a2c8e489d8301ec2074eb587c249c26d6c15f003211a42368465014e1abc35886b30f5a1ebc3ce87550e961ce46d68e491c96394c1c3944f1d6936b605386b10f5e1d2c37c86af0f5a1a8c2328469017202cc00c8ec107c24b54762938907fa0fe42d780051b593b0605386b10f5e1d2c37c86af0f5a1a5c236846908ca02dc00c8ec11d8a4e2495983f89d83029c359879d0e721ac43d786d3003218e4760832702d63084070800901d616641e5940d1c013b0605393a326fd057e00c863902be3b04a2893ff1d46017c8c68ea52426305405386b10f5e1d2c94e9210a8a318e4225844725094ffe760815f0032484ca358639231a029c35887af0e96006431b93ff28a251941938c2528c6006435887af0da60c9c0b580e100be4ff4a33c4f10295519635a878f0eee1ac43d7874b003251949bf545180be4a729ffc639231a1ac43d7874b003218dca2893ff064e30949e49463a7a2519a9ffc639231a1ac43d7874b003218dc9bf946327fd51ae31c86371d9a3b443288c2511a60c9c72e946984da4e72a30c0a70d5e1eb434b806b00064e7a9cec079047a4e4e15380ba9d83057c00c8639016602e42228ec11d4646342358ea5182a029c35786b10f5a1ebc35186f90e964844002800b27264e7472c5393987208f46d482430836021a908d3d107f2396420d8c391b513b06222815f003218e431b9393014e1ac435a87af0f1e1d2c3bb9397231a5184760921128ca0c9c9e88c2528cf194476c546588e218f431c863727fe19442a6847507f233ac97f8c39087d4ffe76c8e6507f230e420d8db6a423057c00c9393088a029c76093970d621ebc36986b50f1e1ddc31c918d27fe02dc1bf800902d60c9c90884d307ad484622280b9016e02cc2e6945b1bfe399412084f124213b0635887af0df21b4c8fb937f07ee3b029ffc6390c6e394472593ff1ca5518631c918d0d621ebc3a580190c6e5144760946128c719446605461888a02e4059801928c13b0635887af0e961b4c22280af016600648fb937f07f20c9c20a8417083605a47608db902ee014404f5461a8423b649e88e64a8b719442a854518d5e1eb434b92b2a72f02e405980190c7218dc7668ed10ca2309419393971cb94e4e22280b90166119c2358ec51c92029c35786b10f5a1ebc35186d30df21d2c9c483f9000a0fdc6d6ce5d187208f46d68243010d4e2605780b3082a105c20d8eb11b5a30e40288e5d272602820afc0190c7218dc22483e102be484c9c48eab1c8630542cc80a71a761abc35987ad0f3a1d5439c847f0a8249c29c4c15f08924e24053544fa7a2106c71d8c391b4150ce1938bf2a7ef194469d538988920f8490986b30f3a1ce493886b10f5e1b4c35787ad0eaa1a5c9c493c8a7c3105423d538988e218ec31e857f07c211249c494330b324a0472853c988e218ec31e857f003218e4773937f275b15c49d65389803218e40028009079201a40b3819d1a5949c61de83cb079e0dfc1c38c0505123b720afc3e10892006431c863702be3aac72185d9182a16640538d3b0d5e1acc3d6879d0eaa1ce423f8541079d49966d48c391cb1057e1f08449077a11c42ec846f014e1ac43d786d324ca134c93880b70032057a938c0a70d6a1e3c3bb86b10f5e1b4c05c80b30032056c93894072842090426c81b526c23782932c6b30f3a1ce435887af0da61abc3d687550d2e02cc1f08449003218e41e5837f000a0024208806902ce10540ce8478a423009c0a5402f8d621acc3d7879d0da61ce401783ca881302dc0afc14b017202cc01380e101ea09040b58167064e4f82017c01900120e1c0b5832727910066063802f081218e400c863702be15a42b6857709d23b22604d211182900be9c4802f23fe3022017c02f02be006431c86370ada10249c49455182a1134269826f18120d84174830909d249946fa53898032057c9c48c09045e18e431b856d0c0a17e4138835d06c20db42768314a77b029c9398140a713057c60491c78c6e4a62604c409003218e431b815f0ada00bc9c54409803218e431b815f0ad200bc20491c7181247fc9c452fd80d200141e54c09a38e057c017801925fa305422b8c08a5fb) (q (ReplayFast.packedGroup 6 0x1ebc36986af0f5a1c0434b80191c7639640358001000605ac0f88341051d05760408e55282e0572017c471010218ec01785e083bf0064908402f88ce11b40ef935b01720f8431b802f06ba0d841b182e905fe0c248b683e10102029c359879d0e721b1c95292531d2e38ac9eb52539d0213646f3516d877a399472f8de3070e4a0c26c86cd0e7e0f2a0efc471010218ec0ef85e091ab39b47498e84883306d4121925683bf11b405c80810c6e00bc1b082e9083239440538ae103bd106620c8637017200bc1b082e906ba0d8c23383e10102029c359879d0e721bbc46a8e2b2416392a715c0a70d661e7439c86b10f5e1d2c35787ad0eaa0f8400c838707fe0f2c2699307045a11fc2b78c1291ab02e473c8387079639ac26c93111bcd1066017808103bf02e4059863706ba0d8c0ef823d0486029c359879d0dde481431b80b906c20ba405992931c79077e9568e54805f11b405c80b307c2006431c802f1d565084a198e64805f119c017815d88e20064a0580a7070e1ac43d7874b07fe16d41fc402f88ce02bc05983e10102029c35787ad0eaa11fc23d802f082a3a94736841b082e4a246d492cb1d3d020600c86390c6e020402e935b04de057422281df1c564c748fc916d182a114c20c80dd017623542e288cca2db47e400c9389287e31d2715c1df088a09bc1de844f08aa106475685db24d1106631c86371dc23b54a2e856883bf1114224844d088e51548fb415d88320204137935b00ba00640ad863f0c7a18e431b81df1c560d741b0836305d20c24929931d02ba4d1c05386b30f3a1b1c8b680dd1d5a02ec03a88cd032616bc403817b1b5d4d1e7318de301ba055407580bb268e01d40bd8da2a4a7029c359879d0d8e45b422e9384a2db4eec6fd4e2b83be1064040826f26b6017400c8dad263a494c9cd916d1c55494e7548c1501ba3ab49d080baa2db18e41938e93110245b2715c6390c6e399c72c8e630ca2037446a80ba9b5b4f143748dad1c563b4474993889da33aa422e8ea29d2718e431b83270ca23092715c6e91dc611747684dad9cc6117472e46e988c211ac76441df88320204137935b0c7218dc374836124a60ba46d681df02ba4da407592431c5650dc2b64dad8dd2020431b826f06c20c24174841926b600646d6815d26d2490c715845f08ca398c7498ed4a6d31ba4040863704de0d84184841926b600646fd8de31d5a37dc749c0a726ca4acc3584dad88c237ac9218dfa8dd31064040826f26b6006431c86370dd24c7405386b10f5e1d2c9b48dad272e3af42b4945d1d2651049b294489b5b020413784190dd24c74053805d003218e431b8dad064e3094440865122db02ec06e8ee28dd3106437480a722da3aa422f8eaaa2db1ac43d7874b083237ac040935b003245b475e845f08ca4b649b28ed49bd711b42308ee08dd31064040826f26b6006437480a70d621ebc3a58deb26d339647548c151d5a4d947524deb814e1ac43d786f90da6006431c8dad064e308c0b58007280536b620c808104de4d6c00c86390c6e4dfc73186511d5a34fc2d18e5e8dd318e423384611daa3aa46d68e6288331064040863704de37aa20cc6e901024da420c945527363aaca1f8ea2a743057c752539ba6b6006431c8637271215b42b493af28ba4e2c1938c230b5e50fc762538b89d239729c4c6391d9a3994773918d064e4e8476c441981024da405386b10f5e1d2c9ad80190c724e249c58418a6d31ba4040935b003218e431b83e126d2176405386b10f5e1d2c9cb8e59182a3aac9b2856928ba3a929cbc6b30f3a1ce435887af0e961b4c040935b003218e431b8ebd0ada15a4269945d07963a4c00493fa9d7b00647738e651d7a4d9476c53698dd202049ad80190c724e2405386b10f5e1d2c9c58e59182a4d94752807b26d14e2e35a878f0eee14e400c93c90ca215c42a648ab883622aa9c4c08104de4c74374c08104de18dc3748deb86c2494c17483091bd54e169dd8df49bd7029c359879d0d8e4eec6f5537d88d63a329b2c38727a14a961e58009070e05146fb4e2b9c563992609c6390c6e309460e854118254a7626c8140883339647518c15231a3a942d7841907f948460b5800100d545b69ad8e6508ca3a4e359879d0e721abc3d6875526b64f3c72f46e98dd211c4a2280808dd302049ad80190c72119c23586e91a733a8c72e8dad1d891ba605386e907c211b4040935b0d5e1eb43aa847f1d2e119c1f08e571d0e00be00c86390c6e00bc193854118491ba6103808083bf176c74940818d7602020afc63900f24e6c466408182be02042ef8ea88103057c00c86390c6e020422281df0ada484c37484e918eb18e422286370ad215dc76446e98c72111431b856908ae4e120efc4450c72077c8fc8ee708ae114c9e0946a83bf1114909408182be02040ef9213014e1acc3ce87390dd21adca26808102be077c90980a70d661e7439c86e90d6e18e431b85690ada134c29c85cd0aee514a374c6390c6e4e142b441df803218e431b80b30172117c23292d9278a393c76a85991a72308469d85af068650f463a82a5047902060af80190c7218dc0ef9213010239447278e530ca2037461288d311aa02ec19393648103057c0ef9213014e1ad43c78777003218e431b86e9077a4634040916d064e308c9be8c24a2db017c8b68ee11cca) (ReplayFast.packedGroup 6 0x3cc31b80a304fe0d84174835d06c619e2079c0a304fe03c400285d70c6e0d84174835d06c6398c03c933f241e090420c8e4e814703c40028081003218e4079935b014e1ac43d786d30df21d2c0ae81df0d4a1ec47548c151d464634752815f0b5e4f441fe8009001610540b3823302ee090c1238da901ae028a3d8cdad0c720c9c611888102d605a4945800701ca03ac0bb82310486091c122921b0f624fe474985af27122b2c76246a583be057400280f1014e1ac43d7874b0d5e1eb435180190c721a947548c1526ca3a9403d922308b6223c6d446a583be0574078808101e64d6c05386b30f3a1ce435887af0e961be436980190c7218dc1938c23184a22040b581690012001c07281770462090c123824525161a943d88e930b823af41e884d30ad91ec66ed8db91c72014c3d846a58c72006419388810c6e3094057845f08b63af49e98651013a376c0298e3883bf057400280f326b6029c35a878f0eee006472c8e5703be36b472e86a500ba0f62352ce670032134c9c5945b2711077e0ef80f326b639640ae8081003218fc31d86a514b74dd41bc8b8a8d4b4d6c31c863705d20c0c68c8de30ada03aca1b41df81e64d6c0028e631cb2057473380a70d621ebc3a580190c7218dc22f845b1d7a397c328838707f216d469f415d800a03c407980a70d621ebc37c86d30c6e09f40ae81df283e3aa20efc27d000a006431c8637064e22040b58169000e03940bb82310486091c122941f1bae36cc71a945500a602bc04e415d84fa4d6c31b941f1cc503ce00280f1003218e407980a70d5e1ac435987ad0f5e1e7438086d30df21d2c37786a502ba077c7548ea3182a463475293d10706459474f41df803200141148dad0c720c9c611816b000e08c4123921b03be23569188e5283bf0064193816b01c218e443f8637184a482c95182e903be05249fe415d8d4a001405386b50f1e1ddc35887af0e96020400c863902ba3aa47518ed11cb2017c8c693171d4a02b48b28e9f07060fe420a83d9091e134c274856f0a963aaa0aec6a5000a03cc05386b50f1e1ddc00c815d1ca63924a268e4f00be117452d8e5082bb1a9405380f10102235403c815d016a02e4a25928904860f54015823e83bf18e42e081df1845235635280f301e2020400c863f0c7218dc31d8e6725fe0fb4a1e93890ca20de49d4415d80f2057407846a581e6029c359879d0dde1ac43d786f90da61abc3d6869701e202041de928b0d4a23541938e43274a305246ac0190c7218dc6118c25110205ac0b48c21000e03940bb85c10462376c9e58243048e01546dc87b181ae0272352c0f301e21a947218e59182a01e42cc939f0f2f06d411f86b784864a22352c01901020014079928b014e1ad43c787770d661e7439c86390c6e1a947298e3b0f2e1adc9388e508f2f02e422d8e1d070e392a352c01901e6029c359879d0dde1abc3d6870101e21a9403c9289051e090c9ba823f05d206d40f846a5877a18e431b8e6725f2166461083471a7503ce35285d7010203c400280190c7e18e430285f90c76393c75481bb064e03cc1228e3504360c441ba937517c11a962eb80f1000a393c7318ea900f209e40aec241047a06d412180f281e30204078822f01e200140408e7d0c6e118494c40f1800a020473e86a5014e1ad43c7877702ba39d422e805f1cda3a1400c80f114b63a020aec0811cda1a9405386b30f3a1ce435887af0e96001473e80190c7218dc0ae935b1caa2354a188ebc82bb3a1473e815d08be1ada352c005010239f423080190c72029c35887af0da61e5c2d894111caa4d7435247978102001473e8019282639549ae916d02d605a41ef80e101ca05dc7388dc500aa133c0974005803218e430285f9000a1114224844d088e51448fb93d9238e1ec48c68acb1d4a392c3cb93de8f631134224844723ee514422280190c723a8c762807b0826505ca0c838f064e3ac41f18bf28f2f0c646fb8789864e0bb45bb45b18c724a32002c471010218ec00285e083bf0d0c14740f3814e1acc3ce86ef003248140f882e926e903c631c86371b3d0016002863701e209fc1b080f328aa0bfc9be40f3810203cc8e3863704fe0d84174846b1c9248240538ae11cb903ce73a846b238d03c600280190c7203c49ad945508ce11ac69c40f1800a03c407980190c7218dc0ef8ea3231a50447528e59014e1ac43d785d30da61d2c05880ad2512090c12382451b52389c02780a1013a10540bb83fd045a05a20efc00501e2006405386b10f5e1b4c37c81df064e05ac003931283bf001407880f328223974715805f07c60f541c68e5a81e7006405980b908d6392475180a70d5e1acc3d6879d0e021bbc944828f04864dd411e82e924163972078c5bf0102006431c86371cea463423594111cf239549ae8c23184a029c2d88c210d6218743d7859d0da61e240b587b101e603c43cb400588e2020431d80050bc1057631c86371cda38f47428e81005f19442cc8d3a800b00bc31b9299005e515401783e10c6e057405386af0d621acc3d687af0f3a1a5c36987390dde077c1938e43241601ac03782e9000a174c1e580b509a604f40a78deca2db020405386b30f3a1ce435887af0da608a400c863926ba21fc0b580e1001203ac1e5940d1bcd05760ae802f07c218dca078e2b814e1acc3ce86ef0d62))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc4478e271a3211c403d840f082650049e140818dd2001431c8081083201ec8c684131c2600a40ba441981021764374800502e218e430285f90c6e170c03b920702ea223c18c80e101ee09b420c856d151a37642d794569bb31cf472f4a8d9c02399c72982ed243238d220cc26d240e00140b886371b5a1cf497f84191c9637dc32882ed170608b414a8a8c8e7b18e403b817501ee0384903800502e2114c2d78e3b1b86378c0a982ed0e7a04fa6d6c63900ee05d407b80e1240e3b9c71a91f90e7b1b243c786b51b59170e0028e131a32017ca3440818bb21ba400286390c6e02042b684d30b860fb403d8413005600a41bf91dd1c363814968845707a21cf43bc86f3269200149518e068b871ba431c8637010215b426985690bb200140b886050bf23764903888f063209b42bb80c7268a170c72d83e1288216bc7314e5b8c6e25044be83471299170e9a29207000a05c47008e671ca60bb42e14dd9877a49a40028e1b1c0a385468c8599070e09541e88e030e7a06dc3bc86f303e502062ec86e9000a18e404083ed00f6104c014837f071e47747078e1b25a20f7c22b83cd0e721e743598dad818e029a040c5f90bb20ef4374800502e2181431b860324d202046d69207111e0c6427c826d1b6637642d782891db237dc3288e5a9bb318e403b817501c2481c70094071ca60bb4063867c9b5b001431b8e171c36381470c8d1901ba19442cc807904da23a405d40818bb20ef493480050dd205c431c86050bf2032c0408077240e05d4447831901c203dc1368db31bb2029c359879d0e721b1c75a8e3509b2499a040c0cb077a49a40028e1b1c0a38542cc8080911f18fc31e8639111d346600293d48dd31ba468c80b9016e17649ad8e27240e18e40598dac9c4f00140b88e171c363ab49854d19800a1ba473680b90166176431c8d191ce2481c0ba802701c203dc1208e27231a3ab47644e719c2e11747094e6d817202cc00281710c72117c96c84651c2e3b540ba85af004e09047314d198bf217641de86e90172001431b86031a323ab47718e171c9e3b842cc92070ca237ec27c8e5b89b2349a68cc5d9017202cc31c8d19240e05d401380e101ee0904713c0c71c3936ce7328e2b1c4d346622280b9016600140b88e1b1c0a4c2c61c82411b3a06d405f93608dd302e405b80b30bb218e43748e5b1b66346272dc6e90bb2032c22280b9016618e468c920702ea009c07080f7048238748c68e491bea3744176815324dd3876222800502e2387405386b30f3a1b1c71a85af1c9637dc7178dd29c6b38046ed8e2f1ca5387622280611c76378c17680a724e64bd268cc0cb088a02e4059800502e218e47098e1b231a4c2c70a8255187208f47018d9d0486029c01a841b2592021a374c5d91c3a481c23780b70c7202cc0ba802701723462237c0b9016618e40ba8027048203dc07092070c0a17e418c846f08ca1ba246ac5af1bc51ba60658445000a05c43748e2b014e1acc3ce86c711aa16647008ddb1c5f0bb497946e98196111405c80b30c6e020476e8e4b0dd237dc7178dd288df0ef4059863902ea00a41f080cb08e211142378411082a028a6ecc6371dce39947288dff1bb21664717c1bb05da054c9368bd29c57399c2cc8e3a9c4f18dc7338e3b1bc619441768bd29c3b00140b88e1b1c3a4d6c2d28e069c3b001470d83e1019611140b886390c6e38142cc8e272616119470c8e1d27ed389e0028c39257a367270ec0051c3638142cc83bd019611c4222846f1c32029c35786b30f5a1e743aa8739263d36ce9038dad82ea009c68c4d3989b24f7268cc6050bf207f41038312911f01dc8fd8175003603dc44780ba98eb13649ee8dd6971700cc0a9806681e700142368467088a02cc31c80f31c2a3b64725920702ea37dc0708ae185da4efa447c0d5032d1d2e922869682bf001431c8e0d1cb201dc0af46e9800a18e470a8e5f02bf4a540ba40f3800a05c41f983e10147029c8e786ae81031a34a1a4005818e001200cc299017500160408005045e00140518445238d00160518081003218fc31c863b01e6057c0ae888f0146057c8fc80050c724ca460a8eab231a115c63a415f8dd2057c13e942882bf028c22286390c6e1d2c0af93ab1d56367c751415f82be03cc04080190c7e18e431d888f864e0de43d8c36517c11d2e374815f01e6028c22286390c6e11543a5942b1d551d2e0518455089e00140408019064e1d2c75c8e2e8e9708a431f86391db2488c1338db7048e2a5a374c0f30146111400280190c7218142fc8ea928aa0c9c72786e91d92463476a845128a64b3c176831916ed1ba6051844528aa001422784551daa3ae4770415f81461114a2a80811cda03cc05180190c7e18142fc863b02be39d42d884511d022b2c1bc83190d4b4dd45c5415f81460014040844f08aa39e475c8e8081e7028c22280050102006431f86390c0a17e431d80f323f205740af81df08ae114c9f88079267e106463a8379231a2b2c18c8ea50cf30d945c544198c724a120efc6390c6e50ac773415f814647e400286391dc63b8422b845318ea463476a415da51e3a12079c0a301e2396407992ff07da11449ef8e6481e711549f194191cc903c6222941081470204051822f0146001431b827f06c203c4a0f82e91c9e0c24a2a8dfb0dd2490c6f540f181e2) (q (ReplayFast.packedGroup 6 0x1e3c3bb86b10f5e1b4c2228e591cbe381c7318e650a1615c42a584d3081102063c786c0800b020407991ff018e03cc2098081000a03ce11a80f30102077c1174235818e020411a863704f60d8417f835d0c7e18ec207837d082701dc8fd8177010209ec02e888f268a02bc91b440f810208d4002c63704f60d8417f80051c1508d606380f3010208bc11a8445238e020211ac081046a4c848fd8177010218dc1ae8363268a48d211ac0f301020cfc0028e091c2a381411a8453181108d600280810c6e029c90486b31a32381c3ce827f0dde50ea079c081000a18142fc863704e20d741b0836d0e3a0c52040c0050c7202047068077240e05d4063802901c203dc0798ea5231a104c20885c31d45057e236945481e7020400287611c1a18e403b817501ee372c0a980c725ba1a5c3d686c30d5e038431b80a70282111422884d30ada3aaa040c08101e6057c02e82350c72463403d80050c7611bc70981750052103c209446f8c7201ec2d8846f02ea031c01480e101ee104c20885c3888a116c2328415014e1abc35987ad0f3a1d5436385c31bf631d477045c387c211ea237c0050c7218dc7048ddd1c36032422b80a70d661e7439c846f180a0dfc1c78e0f07be0f2c26984d90ada38622d8c005240e382470d80c908ae029c359879d0e7211bc602802906fe0e3c70783df282911be31d840f88b6178211ac46728a9057e040863901e6463403d83ed000a057c2d88e131c920324903817501ee170a0afc08101e6077c31c918d00f618142fc86370c06057c9038175063200a4209846f08b611946fd8e4f1dc63b8427c82ed0ca213645de415f83be0fb40028e1b1c123814968845701924ecc0af8c05071e383c1ef946082bf001470d845707da4b440af8e0483bf18e48c6800508ce3014014838f23ba383c7048e13006e0f7c064806b0d2e1eb435780a70892175c70b40f381e6077c9ad8d190c7201dc0ba80f7018e481c11a8637081e3b146fb8dd30066054c91480a7088a47e46cf8ed8881f03cc0ef935b1a3218e403b817501ee031c9038637081e029c222926908a2114c6cf8ee6881f00140b8935b081e1abc3d686970d6e16bc5c58dc28d6f1abc3d686971716376a0efc08101e608d43cb863900ee05d407b80c7240e1ba40798081046a1e5c03b9207018e18e40ba802701c203dc52d873d0d6e1144229844703be3b8a35bd18b0c7201dc0ba80f701c2031c90380a70d661e7436386b71bce37147178e3c8e7b18e403b817501ee0384903873d15191e5e0028e1b1a32382470a8e131c0a114c0648079000a029c35786b30f5a1e7438086ef11aa3774176879703e1235606480790696009c9d3434b80be519a11ac0f3010200140b8823526b6031c12f8d190c7201dc0ba80f7240e0ef49348637069623546fb8dd30066054c05386af0f5a1a5c03483e1288239b42b448d5814e1abc3d686e1000a05c4903840f23f605dc0aa836503590d2e68c863900ee05d407b80e1240e0ef4934800502e20d2c05386b30f3a1b1c20788d50b5e501c9ee8dda91ab370c69c8e64881f2354700434b9bee374c76c815309b24ef212fce791caa16bc7424235810203cc1a5863900ee05d407b80e1004e18142fc92070632031c1de92690c6e296c11a85690aee4d1472d83e128823b8c72794470e7908d60798081069601dc90380c70c7205d401380e101ee296c1de9269014e1acc3ce86c704be03cc040834b240e18e403b817501c218142fc8319018e0ef49348235081e1adc8c5440fa6de379c929867c846b0d2c03b9207018e18e40ba802701c203dc52d83bd24d2103c6d982351b59296e05c82411c390d2e1de9269000a386c7028599000a3824064939f036e4cec701415f80f20d2a079c0f328aa03cc6128077240e031c31c817501ee038431b8dbd0ada134c0af8de11b82392c0a981410d921e3c35a80a70c0a17e418c8081000a05c431f863b07ea296a6dec0f3184a01dc90380c70c7205d407b815f26f637846e08e5102a647cc92d415f81e6057c6128077240e031c31c8175003603dc01483d50b8737d42e18dd0984b001470a80052822305670385ab02e1057e079945501e6057c90380c70c7201dc0ba80f7263a09e420786e99c9637dc6e985c385da054c8f4440f870e113c31c807702ea03dc0709207014e1abc35886b30f5a1ebc3ce86970cf61b1c377840f0b86097e6f08dc104be4f722e1c63900ee05d407b80e1240e06ec00680331b7a1066176920a881f18e403b817501ee481c6e18b8b1bc5057e07980051c2a515404080051c120014702931d04f2381c0dd844f019205c431c8637014e1abc35987ad0f3a1c043aa86ef0bae0a2c14781f11c2e08b41a283e108f60fcc61240f38c7202cc222846b018e057c903817501ee03cc6fa8dd10066054c92d40f3817202cc31c815f02ea009c90380b701e618142fc81fd041e0c4a079c0b30c72057c0ba80f7240e11840638445014e1abc3d6869701e6031c6fd8b8b1bad03ce04080c702be481c30285f9063218fc31d80f314b5057e002846d08c2031c23584451c2e386470983e122d5020600281710c7217640408e0d0ec2305403b8175264e00a407b8dcb02a6057c2d78ea5231a104c751844508b6031c75483e12401057e040815f04da3962040c5d90c7a18e4374808126b6) (ReplayFast.packedGroup 6 0x9ac00e8243000a03c43cb846d0176034c4308d768f2f18ec31f83790f2e218606687b186ca48123cbc0050c7a18e431b863b1aee3a04069850b017611842bf8e7d0ae231c460e83431a611e26a118da08b8718ec31f802f06f21ba42e1440f805e103c3b0c0051b1218fc31d83790e7b1cf40698045000a45cc6c4473d9cbe39e431f9426881f103c374863908c218dca1546c18c7e18f413381930e7a1b043b093b525be01248b04761800a508c6ae46c1864e00146bb8da502f6270c12586c11c411cf631c8e551b4605ec06183650e4b06c450f8a1b0dce0fd49a6471d8d6a029a374c63b0c7e00bc1bc86c90da601148b046d38c7e18f413381930da60c9c374871d0a16508c6db471d8c721ec2374c6391b4a3a040bd850b14111b4e31c8e551b4639940bd83650a16286a364c0050c7235cc6bb9167064e1ec2360c2191cd516c631f86050bf218ec18883750d49103e01785b100b24aec207416981a6170c19381bb0d921ac43d786d30df208c412192c30d8205dc0b4816501d64fd2364c6c31cfa3b8406693708d87111c06780a68d83034c96045c38c7618f42bf86391caa399473183650a1615c4638440f8c7618fc01783790c7a18e430285f90c6e10fc0c9840f08da03ce2b684ed063203ca207c63d0c7218ec2bf85c3064e103c2858a09183a068c5f045c38c7618f42bf8e551b463994731841b06ca15c462945b1800a35bc6c68d731aee034422380a70d6a1e3c3928327000a18e431b828906ca11b42b6938f05da13b46b243f7800a18fc31e8d9522ce36447498d731872064c1fb8d5c8813142c74985c281e718fc31e843f032616c419380f30d820bb472784091b411b066fd84091b3516c67318e3b1b46378c20d817b05da27da207cdb71dc210260bd841b14090a2631d863d0afe001431c91671b2216c46c640f38c722dfc5bb83f316e100be0028409081e03cc03c826d0482007411e82431872095401786c1044600141448d888d83037422e80ba851300146ca8453051100be079807904da090400e8255187208f4121840f044649a40028d89051200bc237c0dd0827117c05d402f800a18e431b8d6f1b2a36148b3802f1b21103e079807904da090461c80050c7a18142fc86030bb610fc237846d08d6104c70c8e131c1a38546b38e051c2e3674207841b0632377427c82ed09b22e8a209c0f308de11ac236863d1872176c21f807904da090411480050c7217e430184131afa3a9475492651d563a8c207841b0a1637b427c84d919c111be03c826d048200749ce44138bb603cc03c826d047a090c1208c3904aa08a49dc94050826103c2378e4b1bee3b1476a8daf1db20bb407584d9018a19f2237d3b90bf2181418c8c390bb601e41368241036a08f4121825508de03ac360850b053a1a92360cee11d9a38dc6db83870076106c0628087001a4fcc353446f8c7a10fc31c863727ea37ec6cd841b17fe33ac1a38ba4882700141448d88881f009c00e86050bf2103a144c0051b1a35ac6ae803b083603140efd35f010d03ce00280f303be4f542098289081218142fc83190c7218dc193846f1c9637dc76e81bb01d60bb45c18b7f0ca2170476c81f708d215b437984d30ef21b2c0a2446f8c0a17e42374289800a10242fc81df08264f5430280f306320c9c3608e4b1bee3b7414482ed16f91b0620981df27aa18142fc80f308df0c641938223000a35bc6b2941d1b29104e0ef93d50c0a17e40798319000a18e431b8d731cb2397c71d8de31cce03ac1768413077a11bc234856d09a60514364878f0de2085470f86b7836e07c2237c6390c6e39949f686511785104e7338e5d1c56168c5e841df83be305470a41df81e6077c237805f077a11aca1f85db04e618142fc83190c7a18e420980d9017601d421f86b71d4a4fbc75488ab1b511ade31c832710ba2204444887927ea0fcc1768e4a88df18142fc83192772104c237821f1d0d11be9dc92130bb60c9c30185f909f2111431e863b0afe1b049fa86b701d6392c7628ed908de2b82360c63916ee304c72882ed1bfd1ade222850b27ea39446f580eb05da033c5bc80a70d621acc3d7879d0da61b1c0b2819d027d104e30285f90632001431c8d6f1aca35f48b3878883bf176c13986050bf20c64002863d0c7235cc72c8e5f1c76378c02c80d905da077c23580bb00ea21bc433843f07e621820efcde30c7217e430193b91cba13e473284d90a162ed2079c1df01e6104c9ea45c39dce18f431d857f0b863b8a209c2230825103e20781488b8718e49d645b18ae23072209c0050c7235bc6be8d891b2a0c9c2d78c2322ce2b2c74d8d84881f087c18840f38bb6103c70b80cf01e6484a207d2130bb6077c23680f3081e11bc20980cf1bd511be0678ed488270c9c31d863d0afe18e42858c1d034e2542207c0cf1d5108d600280cf1b19077e0028d73043e395a079c46d088a176c00280a701e60aac0ef82351ace087c705423588da001411a8409844635f211ac2e9000a1a948b3821f1d1e142c74b41df888a029c359879d0dde02cc13981df261238120efc445014e1acc3ce86ef08da18142fc81df0622482c7218e4b1ca2142c35241df888a029c359879d0dde1ac43d786d308da00140ef8327046a087c0f88d6e846b001c0dd816b1c96142c72841df800a087c6be40f38d6a))) (q (ReplayFast.packedGroup 6 0x36345800c8d0f1a1c00646838d06003233fc67f001919ee33d800c8cef19dc00646c7818e1b1a43cc27704811af635e933490cf01e48c9423980f208e212cc07904b1218602f915c881701ec20540a180ea0282171c61105c50b9630882e4881b01ec206441180f610420fec05d03f9090603c8240847701e411d423d80f208f23cbc07922a908fe03c823e8cd318dc33446658c6e1992331c6370cc5199e31b86668a3718e428d451d8c72147228fc6390a3d146631c851887ab017c1ea414f80b6053a04fc075013d027603a809c829b016c0a6414b80b6052a268c60f09a10b8630882e085cf184417342df8c220b7a0b7c07702dd05b603b816c82e701dc0b945218c7214821ebc05f07ad0f6602f83d885130fb41444789800a4a6a1e9c39507a51d8602e91408ea700146c8473d800a363239cc0051b111c9e0028d848e4b00146c046fb800a35da37cc0051ae51bde0028d6e8de700146b546ef800a3592375c0051ac11ba60028d5c8da700146b346d1800a35f2364c6e503591abe06681bb02ae1abc96e46c7a6b2019a360c05b24551aee072817902c91ad606492dc831f4cdc585414980b605220c6c18f0c960632359c0cd05191ac693d86f8851b0d9414646af8d2e1eb437b92248cf31d5423e43db80be0f6a2d8c5690ad612b428f437b8ef21c9a1b9c37b0c8a0dca207c7290ea50a2635d802e82bb1eb4368402f851200bc74740a78186482c1239394805f0a24743802f02ba0a24104815b0c0a17e4903831302e218ec31f83750d4a0fd4053935b040639ac066836524c64812053c02f05120574104821d014d102606182510076020a144c02f02ba0a240028d89041a392c10c8e31036e3a949038df705da07c437587ad0e0218142fc83191cf2056c0b8863f0c760de4066836516da0a1c11682432316397a144c2250511029e31d863f06f2481c30285f90632056c0b886a507ea029c2044175801a4cc437940a78c7201dc0ba80f723f605dc903840f019a0d9405392050d5e090c3d6918b0dc206b40a88dbf048a370a207ce3d1b8a38849b781b7243a097a204d2071bce377c0668365240a090c122918b1bc50a260ad8171240e01dc002863f0c0a17e431d8d7d1aee0de4066828906ca462c99f8243063248141fa86788513481c0028d77019a35941b282891ac2038c0a88005240e359431c863723f605dc0d686e50dce1e743c786c70d6a050405384d3088a11442b68d90851300146b98d770c7e4c946ae8267048e16ac975425f81c6054409f423580ee11ba104c0051af50576017815d01b245cc02380770c7e18f431c925882bb056c0b88077000a36242ec8d950b5e35cc1369323048100be002802f02ba359c1068e0a82bf0174181814882bb057401780051afa0834743415d8c7618fc0ae8379005e4d6c002815f0e7a36220afc02f02ba18ec31f837904224d6c0028d770d92057c204415d805e0014144802f000a097c0ae802f04124d6c0028d951ae6114c72287af0d62029c2ef823482bb00bc137863702ba0fde23685d282bb00bc002815d051308246be415d805e00140ae825f841236220aec02f02ba08241fb4169a5de08da0aec02f26b6176c10480051ae60c9c144402f805e382c00282251acd03ce0259160805f00bc039ce87000a08946be402f8c7618fc0178379081e00140798d891cf23b741b2876100e63b643618e79019a18fc31e86390c6e36bc0c9825f02f602e45118a1f0ad217142b7923280e700146c480591dba18fc31e86390c6e194463d8beb02c2288c95f8073032503ce31d863f005e0de420780f302ba05a42d880050d661b0c6b746b38d821b0c0668453014e1acc3ce873906ca001431c86370da615b426985cd1aca2b2c94f8d848da701e400280b908be08f4121926a8d8300143618d948b6314e431f863d0c7218dc0c9825f017215a42b6856f09a60d9406686c11b4205ec2d846c18b6205ec6dc84530b9a029c6cd86b3258e1e741c385990e720f422d8c6390e4905a631d863f005e0de420786c10b62394c91681691ca116c631d863f06f216c406684530c7618fc1bc816908a61bea2d8c0cd1dce47e428580a70b6219e435982e90f3a1bbc10c81f1036e38e2360c0050c7218dc6ca91671b220d943288c7a82bb18ec31f8379000a35dc71e815d1d0a05a474086c10d87011406991728d8318e431b8da50182029c359879d0e72097c05c856d09a617346f38acb2541097e03c863f249608f20b4c6390c6e142c3288c7b134a06a40d2854d014e47ac3bb40f38c7618fc0178379081e0a0412f816908120164079807501a602ec2e1c45f0bc103ce017840f0c7618fc1bc825f0c7a099c0c985c30f1205a431d863f005e0de431c863701e6117c2b4856f0d8103ce017840f0c7618fc1bc825f0c7a064c2e181690c7218142fc863701e606ec193844508d21b4c3d786b10d862a8476446d3864e1be47228231048e36e22e1c63f04ce368c1b2817b138a16dc50f4409800a36546b985af064e4eda0b4c02f081e18ec31f83790b861ba436986c902d21024728425f8c0a17e431b825f1c7a39549ae815d1d0a30f45f38651068a391435e8e810f5e0c643768acb25f639d2207c40f04f201e411e8243005e1e5c73c8365019a03c607892048f2f00bc207863f00f209e411e82410382) (q (ReplayFast.packedGroup 6 0x1dc29290148faf204c42387c702321f5a423c1130222211a409c7bf0fee045440147ed8c4e46b2290c88d10e621648dc881302c223443f68525116e459c15d807b00ee0464168870b0e22452c3b291cd118a444425688f30a420d1c8a847ed911a21648dc881302c22344439807b00ee3b9c28e851f118a14e424884a7116e1fb48d0c627027a044c26f91a1097946e619a83211b41469624a8115232712f48bcc2d122db1c4c3b34da180ea008400880771b41216603a8021002201dc42c8813066a0c846d0cda10319457603a807904cd4056253851e90b345748b6817700ea0084008807900ee0c843f6812d10b204447d69013049640528b6c17700ea0084008807900ee084c19087ed025a21640888fad202e091c80a515d907601d403c915d10760ccc03a80790426099a8b3c32110b1457614e8264a2ab19bc33351518a7246da76cc3331db13f6e03a807900ee3f6c0bf9014a283192c76cc07500f23b62466c1611199444603d8077203712b42af85209db30a741334ed59daa3b6277ec61b1df93f7e8d287b88d271a4c17a4efd85ea18cc349c6930f5538ee3088e3a9dcf01ec03b8ee3895a147a770c021029139761998e5c9dbb192c1be4ed9a03605fc7ef4ed582f205ec7dc45e38bc617a426e4ed1839a073c3064e519ca20cec04f4ecd889e0e1c1e892d507fd3b260db86769d8b114c94f4ebd81d64ef275cc40d0e6a149c72a4eb588a24aaa758c61d0ca93ab623583d8879303ac91e92970cfa19ec97b83c903ed3aae02491729d53106c20b8fba9d4b16042c28bca9bbb37741e549d193a2143a751c39907a93a7e018841b01093a6e28583f882cb03ac0b24e97a78e11ea749c69b0d4d3a3e9aa80829d0b479c0a04e8180f209dc05d4e7d81c603ac7d64e798cf61a6273ac057005939c633686629cdb0a8c199809304cd1ac61c18381222108c614386b1046139ae274846907b1394e2318e529ccf403c2749008828749dc0a142e185820ce41704e6584ee0d62731c34723c5397e29a809b032d397614e837c9cb714ac3264e598c2a347272ac4ad0a3504d607b816c826304d400981309ca70e541ea43bb813609aa1d9c3b3002e0eea728c0d70141393e217838f0769392e25384d09c930d0c1964e458c5a13e2721c2ab06e538f6159834505e938ee198864c9c730b041714e378e421c3c0ff4e358a72146a718c6710c991d8e3b187209c5f14fc2884e2ba3721dca41ec6731079389e339864c9c43049c2684e1f8bce18ca70ec4bd0212065a70dc4a70a3138662fe85189c2f0a549c94e158ba2173c05d8e13891a15fa707c5d10175383609482e49c1304640c04e07856a0cba1bac29d06e938163908e038f4618ca700c45f091a02ea6ffc4950a2537ee13b83609bef114c9554df58c9610ea6f6c5270a3d37ae028809e9bcf3b0439a838f22e1378e67c87368e971d2c035478b89b21e2c8c0814486930d94477837b0691378629781969bbf00dc1ef83cd1bbb1d2c0344ddb818e030477e4dd98a4614b40b98013013d375e022809e9ba703f40a44dd180ee156c2ab80bb003605ca2aec55d095a14626e5c0fd02d934660418d19035d3716081816c9b87139c28c46c786ca1b1a6e0c2ed027d36fe25685230aa614626dec0c5007a1094043410582da47d408285189b734a9c3654db78b1618326d9c6110c9936be299864c872f0e641cb860c9b5b04bc6d4c33905bd05a619381689b4b14b421d4da388ba0f526d0c1330a66064a6cfc55b0cda36762e7866295cf06dc9c18ae703e1366e16082de9b2b112c9554d918c5219b42ac86669b1b00c41f1842500d236269aa80849b0b0db41ac4d81a4c248e23c6c78d25452a860dd929725ee2a826bed2f725a535ee02d80ba9aef02fc01880669ae702e42474d6f8cde19926b5c5310c99359e19d82689acb09c42374d61835e1b9c3414d5d87020f2a69cc02907b534c60d780851a3333e43714ceb87260ee2670c30d060e183263ac27f22f131c635f86a698734bb40d74c25856a0ca260ec4250109305622e848e982717743264c098cc20d825e1c2610c992ef606b818b086e027a1b7c36f0c992ed61c683b497474aac91c4b8b804e07aa5bcc14126da059a455c8ab06b12dde276814e8103047c040868295c30e341ed4acb85d219f2550c1f1151b0ba41ac4a5b838607aa4fbd2d700d52696345870a92a319841ae48d586b60d6431488ab84fe198a447d2ab0cf11db6330827f06bd17be3b685ee910303ac35386a924ea1b9c09f81ad05d21ed61b183588f5f4b5c03747ad871a0ee21c9c393072218323d2c06722a24d4a3cec66d0c521564331479b848a06e49714799818600ec128927e862f13c41ec430f861e17fc18b479581824b323c9c04722e51e46065945e8f1f112c940478b88a24a1a3c1c0e526291e0600291668ed71e943cc47498f4a1daa3a1c7a50e851c663d287188cff1e7433f46bf8f3a1afa33bc7ad0ced1cc63d687488e5f1cc439747238e621c8a389c7310e251b7e39886de8ef71e0c3c0476d8f061db23b2c7830ec91d1e3c187468dbb1e0c36e47798f261e2a3a2c7930e891a2e3da868a8e531ca43bd475b8e521d6a3bbc7790f21128e3c784a28ebb1e3c3bb46e78f1e1b9a33dc7af0cf51cce3d787328bdf1e6c2f7468b8f2a17ba251c75d0945) (ReplayFast.packedGroup 6 0x4e7a129c2530a051e3605a82e906be3e3a129c47708ea11cc1f082530ce61754321866b0f1a3db443587cd243921ae283805d00b23d8428b8f5d070e0fe420786b88f9b12b4269850700b6016443585170f9a3cd49118f2e90d702d402f805b00b23ea427c85990c5a0d7c7c7886a8f9b141426787cca4470e1c76292d507f11f3691187cd0fd61fbc31a879f22961f24912c34323a9488e02c81511e3a3c5c2cc83870b46172290ec3dd07c211d423880591f2a145c21d87d10352224a7b6c47708e60f841ee82530c8619ac2ea878d0a0e02dc02d80591eda15ac269921d1e563e8c79d521d89a6141c02d80592412133c90e8f031e3e03940bc923ea43b01647d18f052427038c0a893bc9f4703ac75e923d24a206740b34f6d9f2a146c72a84c509f91e3605b80b500ba016400f801d0ad23d847d485990e6a3e8c3c682411ed9094e1ee83e108e611dc05b80590036094c7be8f950a0a48742b2856909a6484c327805900b63cac02e8f590b9a3e2433093cd1f2d487602c8d7f1f2a016c795805d1eb21fc405a84a70a4a134428184d30abe487479d85cd1f1219341b4835ca43b01646bf801b001e193416d81850259486e1c383f8a427453c79d52118036453a904c01f001e0ee2903c18702d9094e00f800f04a60ee2475c0b511d5094e3f88252a3ff08842f048eb86d20d7a0a1c2ed0285205e16d833506451fc605b80590c6e18e42b4875284a7132c8ff83e10c1e02d402c801d0c9a1fc419d823b0442086c40b883904a609347b14839906616cc41a481d9072215c0ed88e0902f01647a28059003a0cec05a823b1e86205c3d08635111620e411688ea902f016400e833b016a08ec7a183390e1a092440b932b1039480638682ce8fe3133c26587f12402203640585b3101948060d1819d0f991fa63f486348fe3183c32680ab00b2006c0078333066a02740b687f11dda3ba40bd8f049ddb05fc0bc8eec8fe31fc42dd880aa3ff0f741f080591efa133c2398477238e016402d8f291e1e038c28184d3277931c60428c71023d47e68908f7ea3ef149c71d51f380be47cc1f083e320b547ce02f805923df3c541ee8f12a38f016c02c91c6a3d704e4920512187c20f8c89051e98d2e49141e551e3822a130a8e7d24f2705377e1c08ddea38f464c787805b00b246e60a88f28a343006c007812f067204ca8c9c15502ae40127c7c05b00b23ccc1768f8ea3071cbc3dd4e5f8676397a8bec70d05a11f9e2d987e68f9f22843e781a91121455e0aa81572019211619c91568feb1fd442251698a5219328b3c05f00b6016484d81551efd45563f287cf078e1f622f7c6230bde47228a8c05d00b60d4c1875111822a473239dc69d0e760f8497e51038a52065a80cc1b703e527de4fb8758a02b45f41ea501388d60f526cec66b1b393f8e13d91ee9fb70e3c2054fc78c5619923a8c0c3252d17261fd85c90eee1d42773c50b02d53b8607581449cfb12bc6d0c39d0c192de607c8015058604b2476c51722d1233629384030ab92316075817902a22de2460c5990f1b16bc3c648b7830a04d245ac33b03263784458c0f7229d2236233839d081921ee0ad832a90e721cc43d8907022a290a43dc11102322642439c93313d2044c5a248458f7a1f5408c87c48feb21143fa81151001211608981111089217625288598c5a1832420c675230520ee2f285e7232520c6297857e905b18ac1a99154905712b428c8e5309f1209e19d809b04cd208e8938f8707be44b240fcf5521ca0f7c87347d3a1ba43a42d790ee8f871f0c3e9881e8f871f0c41d85b711d9206e1288fea903301ec03b85290a39204e29688cc8ff714d421f47c78b7a21623e1c7c30b6e16ec46f47c38456206c3e188270576186c3e347f9a03205ec7db47f38a4623123e3c07b00f218cc3d087f910461f1c9cc88370b4e16a488147c780f601dc24884951bda20b23e1c81b04563b843e38813105a01dc3e187fb0fe6058483a813d105613ec3f987c3033a20c23fdc07500ee0cd40ca81090252451c40c87e98f421c340ff47c78a6214863fc88228457148411587e91db21f1c40d47dd822a474a3e3c3210f8e0c8440c87c305761f743f947f98b6a20da3f4c22b1db2207a3e5c2b302220b42115c52104561f2c42e47e1866a01d403b88728fa716dc44447cb86421f2c42082b30fa61fec3eec111265a0b423e9c84105661f2c03a8077066a451c3d0870d05a2042408a81950a6621ea115d1b904551f1e19a8da08f7f114ca04422b86421484770822b0ff21efc116880e8f7f1fdc3df932d03fd1efe3df80a9002201e40a8815722e63c92115c02100220c840968ee100ea01dc45b822d04563f6c0bf8fc702a21fa2115c32104560084008812d116e08b43e3807b00ee3b9c28f851d102623042488539116a21bc8d087e88f8f0084008812d116e08b4446422b8042004409688b7045608b477088b10042004409688b700f601d403b8fdb0fae14ac298817f1fc63f1c73e81510fc21f4c3e381a1022e404c40987dca0270fbc1f892409fb701d403b8fad048e092c80b8213202523ce1a387b29163223429385bd116123463d0870d2655233603d8075090e10fa462c07b00ee155c28e48b79fb605ec7ed807500f205e47d9488d919a203a439c52f032521662db88b0908f125425e481380f6)))) (q (q (ReplayFast.packedGroup 6 0x15e478c80cf089248443268f0501d6173433e8f1105d223aa0eac05900ba3c2402d8f031e1e1f7c46d8f511e321124067838911de3c74384921711b20f041108f0d04363c1c0ea81b7112a07c41b282e90eda3c420eac363063e0c841438869109a07540ec91ea837f016478d850300b20174784805b1e0615dc78c844907ba033c1c583c709ae136c9cf805900ba3c240db81bf037a1e143cf85930c5e23820dec1bf037a1a2a1c5c05900ba3c2402d8f0311860e241c582ed252e19f4958800901da03bc1e8859b0b2e3e821c5c0590e863c721c4c599252e4ac41e8800907160e2433e82f105d63e86317868b0f3d1d0e78887b30cc2231a0fac0590ade094c3a181f51e323d4605b80ab091e016402e8f0900be3c5428285030a62134c25284d1085210d478b8ee9089e3cde06085d71e3a1a3476241f58ade1fc43a1825300be01640fa8f9b1b063dfc2828503099a134c4438c131e03017402f80591eb6016c79680b50036003c00e82db025a0c8c19d818505d208ec79e8f6924323b82443c01b001e19cc40ec64d1c760cd409641f5903a1d0c12988871de23c042cc81f49de3016477880590bae086c7a84f0180ba016410d8f4083eb115c44382530e86207402c81f51de3086c7a641f58fe202dc05580590036003c24785df0bba409c307853118260b6c0968189102e0ba410d81f51e8a3bbc97b8750910f094c3a1805d00b23e0c7aa85050a06133c26985d70bbe3df47c38f6f0702115c2cc80cd25e1214602e805927ca3d6240ec0b701561d0c7d0848f082a094c3f885d70bbe141430784cd182640bc02e80590036003c096833b030a0624814881d008618d43d0870d10a20f144438ef10f2a3cda443c0590b323de478080cd04a2077a428c85103fe221a817c1d300ba016416d8226a05304a419d8fe71039409e00d800f026604bc422c61110893f9e31a83eb0e8f1d1c3d44fa180b2094c7d28f8327ca3e4c1c080430f4b1e941108f748f4b016c02c8f3100ba3d7c0db80cd0f4a3cfe91e88ef273e19ec90b859b0b2e03b407781f10d1647ac3cf862f0fd51e9602e80591ebe016c798801b078a113c0f98fa10dda19ec0758f3f0a2e453a3a1c25300ba016c828874327ca141426690270f4a0f7c0638fe721e6428c0db815527061a5c92a925f078a07ca7f3c0350c1e1fc405b80ab00ba006c007848f0bae304c20a82db025a062440b818505d240a487b90b31fce115c3ca5029836e031c02d938103e2429c90b845711dd1e9628284cd0a06134c01a860f0fe202d402f805d00b6006c007801d018e40a42ef8c1305b604b40bb8189102e0cec0c282e9047640ac84490b502aa1e92815c05f00b64e047e99093014e423a814c0c700be016c85481550fd64e0c31a86970f3e49843f187e527b6160430b80ed01de1a2a813c74320a2094c81383df0436409628284cd0c1e1fc402f805d00b6006c007908121b2409486450278e86414428284cd27ca094c813821b20a1409e30787f100ba016c00d800f20fe435c863902598260b6c9c0812d05d2205a808d2b30dd91dfe38682d48e8741441299011204a48ac47085730efe1d0c2c883e4a04b017c8125011a0a2094c3f883df1bb620d480890178436409a808d00b006a41c402d9011202e48ac190881ca02f0d8c0648243050e1c1496b915700cd404602e9035019206dc02d900d22ae4e049c1941b05d21a5c82c92550eda07cc2cc9072a01708848234ddb803e003c30783b91b9920d605b80ab091e175c41a805d205e418c2cc8457082a02d400e8ddb20ba0e1c2e485af048240f26edc05d205e177c82180c9082a02d400e842b085a304c7dd900b047640f412392a3268250e241ac4150bbe10a421a8433182620d4808906f08ae376a808c44f1bb7376c805c01b04860cec0b692e71f6a405c0188794906b017481590331f6203242278031106a090c0ef483580ba40dc81980b5003a08ec81482470b5e20d26edc05b1bb64044824906f1f8a03240aa844f200300c492d4ddb80b6016422b90011bb6402c8228fbf02aa00c482a50018b32115c05a805b003a0e1c2e485af047640047d99039006202fc0aa905580ce4b5c3a8505184a602dc05a80ab00be017400e922d20a6413c816848f07be105482684290bae414482a844f070e16642e485af048240ea916c05b245a459c1ef85052467133c918c155213148b612987eb2457464431a5229a25248761ef91248fa3062404e425380be016412987d11efe448490e93e5209d488e26984fca43b094c02c805f0fa23dfc02d909b02a61f9a812c21b20493a4e0188e93010931c60bf8c70a42705b47f0c17f02f23f827d1c66b0c993e3e00f800f076d3db62f685e709b91f463e885029127186431a864d0f421e7c16d870d0ed21f1416885ed09b91f463e883e304a6017c02d87e711264f94733c155213d224e12987d10fce016c0ab81551ccd1f9e3f387e28fff185432947d180b2094c02f805b1e5a140c269850508e611d423b84710fa2484c78a47d180be01646c187f1099e13347b687d1033a06a43ff88930ce646527b6c05900be016c7968f9d1b061fc405b801b001e10ec2218f5d025a0b6c326866b0ad2141c28b8fa31e793d7602f805900b63cb46c181290312060c3268f3d0ce603ac565832290d7026c22147cd836e) (q (ReplayFast.packedGroup 6 0x3e4409d81f5119e215c24c888b03fe1c2c3b491c911cd07d630c862f0f421e7c386876909ba126442581ff10fd04ee02c805f1f3a02dc269856d019e016c796805d1eb63dfc05a80ab02520b746e88f4b1e7a010c0db80eb0276186431787a70f3e1de43b484dd0936126433f86870fb64a5c90b813d089a07dc2f1859c82771fac408813d033621c418d889881df166c02c805f03b23e742bc8575037e360c39380ef118613ec44140ef81da166c02c805f1efe07647ce80cf037e01747ad805b1e5a02dc07782f105d60bb43178f8b0f421e9c3cf870d0e061d148a583e723aa04ec2b687d90cc23e7c22681f527320e141a782dd1e96010c0db91ea869f21240ff887c83eb165445f413b89f6156445c884711a503be02c805f1efe033c05b80b50036003c0778f8b027615b427d8133063a0c841af413b80b2017c02d8f2d003619847cf844d229e19f40758f3c81df016402f8f7f016a006c00e833f01de156443e914f1e7a0c9c1208f6881df02dc02e805b0036003c2b684fb09d604cc16b831910c621d472c886481db166c02c805f03b23e74067805b1e5a01747ad85570aa604ec46188c70c2a46fc3d0879f2296195c32982ed089a19f494b800701da03bc97b93990b2a07da09dc0590b36017c02d8f2d00ba3d6c7bf81d91f3a033c2ab85530f0a02d409e813b10e207d444c82211ee60d94192c35d1f1507d602c805f063e3dfa09dc0590b36017c02d8f2d00ba3d6c0df81d91f3a033c2ab85530f0a14042678f910c3218bc3d087a70f3e1c343bc914b0ed2178c7b684dd0936016402f805b1e5a04f47ce81d90aae3dfc0df813b0cae21d40fa832510b507d6094831b102a066c44d413b80b2017c02d8f2d027a04ec7ce81d90aae033c0df81f50f8a1f2438e9373069e0d340ff819b10b604a440a47c9889a167447447c5819e194c226805900be01747ad8f7f25564a5c37087c505ba3d2c02181b70cfd1f1600d800f025a05dc0d8834305a220fa3c2c7eb0fb21fbc30c91bf0f3e452c3b486570ca61374176844d093a49ba2cdc1d9037e07d402f805d00b6166c1f183df0f0a183c27d852b0f8a44ec87d90a9018e05543f587d90c3218bc3cf914b0ed2137424c87db0aae1fbca0d86568f8b001402f805b0aee15f489590ab02aa1fac44987d88f0b0f7c1f183a1000a017c3c285770af615f476588828f0b017c02d801b001e48a48548133025e0b740bb80c702aa1fc486c459b83b207d40df859b0af215dc002805f003e003c3c2882f224244923c2c1bf03b207d42cd85790aea1e1400288690c1e13ec3ec87eb0c32193416d87c525b61f22434c0050036003c8d08db30265213606387f121ad20be267884c8b371e1402f801b001e031c2cd91372256133c099812f05ba05dc3f890da8b37031c3c2805d00b60f84417857b0afa21a427d84cf0fb21fac852859b21e92256110910e90d300144348ebb110746843264869800a214600f800f109b409c1da482fa272133c90447f198724e0a3c2c01f001e1e143d2c4cf07711e1602f805b0f0a0f847334785905e15dc0aa90a483b306fc0fa805b0fe2236c0ec88d90c2e18bc3d087870f4a0f841ef87850a0a48cc3ef478580b64f9428287df0c1e13343c2882f82aa428a3c2c01b001e304c16d88d7109a04b42c087850b251e960fa88db11b2185c31787a90d9e1e8438681d90fe206fc02e8059105e4f9428287df0c1e13340ac885107ba1e947af8c1305b621340ff88828f4b0f741e283c100b21664778804310d2175c3d28fa490d306dc02c8fa70bbe3de40668f3e8f4b01642eb87a490a3236c46c86170c5e1e7c8a587a70e8a0f1402c88511f2a0fac2cc80cf1f2e08847b8871d26e621a432988dc90d3193c3308f8905da0d941a6482f83ea236c46c86170c5e1e8438181d9037e017402c8f550b323e1c2eb8f8307ba3df426784c31165173616d864c83b314140ec81bf099a183c0fa88d70fbe459c46d87f10036003c10d822111b2185c2c0862f0f4e1e7c3bc914b0b3a16fc44388950b9a237433585e10c9a11c416d9025109a04b43c2c1db0e870cec41745cd8cae0d0c44141d9837e133430781d903ea1fc402f80591efe3e443ef850309a6235c1d388ad110e3c0444a81a5182619340cd8f9b088617544048f9f089a3d720ecc505099e06fe0ec81bf00be016478a805b201207d41c541d9837e017c02c8f1503b2419c1f180cb00b2017c78a805b201241a40aa805d20621fac2e685010faa15643f791bf0f421c0c26145cd89f61f643f186190c5e1e843cf87870ed2178c26e85930936127401a81b71cf24e0a0ecc05f037e41a42bb81d883ab017c80e818d03aa3ef20ecc1f5037e11c405b80ab091e235c46c88db0c2e18bc3d3879f0e8a1da41f283a1075222cc29884d1092212948e488bc837f06fc1ef81f503b217346ed80590dd620d22e6c3e100b640341c5c1550fbd07660df83df07c2016c0ec838b0aee031c8ab805d206a016c80687d90fd6166e1e384d709b60f0c317879f037b06f49cf438b80b641c480790610af605547c784290716407c9088519098a48221c5c0c7082a10d47e1817b1d25076627d81d9241241820ecc4fb0aee482482f41d582f61ef20dfc1bf00b23c6c0fa84d300b20174784805b1e06357c78786eb03aa15642a985750aee) (ReplayFast.packedGroup 6 0x125e00285390dd50f1603283e300c6001407780ed0a7202d402f805b2252419c85488110442444c0a183c50a0a140c26384f90c5a18a4443835f22660f961769380878b032402d805f215202d42bf8155270219d4336941b05d20d7c899438b82aa07be61c80668287006c00784cd025e14bc282408784a2021a032c06301de03b4032814300be44d4225905b00b6427c29c8155078a134c28084cd03ab19c42bf414380be44d402d909f0ae20e2a032c0ef00c6017c02d909f02aa11c41f287450fd61e9c31a406381de016c1ef81d52462075403283e107be03b422a80ef00ba016c0a190a321e6136410d822100c5050e0f78487028507be0ea83e107be001407780ed0a72016c0f7849702aa428c375c6eb0a0507be02d923083ab0f841ef80ed08aa03bc02f81d509b207bc91485df103a44220f7c0ed01de0f7c1f0814303aa136422a85390fb21fbc24381ef20bd1fbe24b87ef103a2056110910c8fdf1f6400286eb869e017c02d8505098e133427c8887182618b425fc2db0645125e0028ddb106a417a1e2c7d90ade13ec3f587d50c6a1e8438184bf092e12540a082dd8a961ca436641d580b6428c02d805d210e175c85385990fc9050e0a1915501da03bc1ef83e103aa050c16e8501099a0d3c22a800500ba016c03281552146421c2eb88871826429c16d8599256e0c8a031d0d7221a06dc03142dd87be03bc02d909902aa0b720eac05b200e13640ea42dd87c20f7c07780ed00be016c9149099105e177c884414387c20f7c07780ed09a6050c0eac45500b6417c80385df0dd6410a0a1c0ed0a72134c1f083df08aa0014077805f00ba016c0ea90a321e607bc28284c709f218a406381550fd6050c40a87ee83df0f841ef80ef00b6428c892801b001e15bc27d812f026605dc16e81551099018e03183c1273d07561a780b70156123c2bd84fb2342304a077c01f001e0edc00f800f0f4a07540f7805901de121c78c40ef909603b407781d5078a136422a805d0442216c4318435085e40d4823906d070e018a431c6eb1f69216e22a83c50442136405f821b0dd6408c0aa91ce8dd7055440e43c5882a016c80684351f560f141109002878b016c02c8f03017e00c402e8fff078a086c7fe41ef83aa016437580ef02760e84076805b03de13647818835201907be0ea80590dd603b40778455109604ec1d0805d00b6216c41a900d206a218c7e0842f20da0e1c110904700c7032440e929700c64ac479f83d1000e07bc33e486380b21bac09d83a1106a105480580bf0062017481a83c5202d216e02c84551e3210a421a8f171dd2016402e8f371e11075607780ed082a11540ea8857819e223a0eac57101d903be076805f03aa03bc833857100be016478a844b0196007c00786b90eb60edc20a847c81df017c02c8727003e003c26783b501de19c49f24851845a450a0eac05f00b21c9c42588570afa0754267885083ab15ec02f80590e4e04ec2be864d0ade02ac02d801b001e3c548048155090e39440ea816d00b2017c78a805b20120554063805d206202d400e817706760cd419c81af04760c8c3728d7d207d215e076853900be02dc055848f27ca10a483292090866131428c84710742215c46786350e8e0f9242bc05f0a16484480e484b803e003c1dc884b01da017c02d84cf209e401422a84d900b6401402c8f0f02aa20742ef90409097017c02c9209099e2126787904f07c2414a41fc60b0bfe13e2417c45509b2207606492ab277a1a5c910481587121eca408cec707c63aba3e8c01b001e0cdc19d812c8f93166480c47c585da306a3c6c52d07691e160b68f3c878b06dc12883c48cff02ac00787d0878b077c04383c50d4e4bdc0f945cd8076077a144c05905121bea0ecc0b500b20074121823b03b23bbc1228ef28b37186c97091b083b3091c1288f42837f092c7b1413b803e003c30783b881db07640df80590b3603b42bb857b0afa3e1402c813b04423dda09dc0590ea6363c00d800f019a207402c805d1ec2017c7ce87531b1e304c2eb82db1f520c8c22b8599256d03be267902681db166c0ec81bf00ba016400f800f01da03bc3a98fa51f0a3d841ee84491f2a133c1da821b204e3d3c33a866d036e1e340678c1a81df06fc0ec859b01da15d42bc80ef07ba016400f800f0b9a04ec104882f1ef9173602e8059003e003c37b882f1eb104ee22480b7016a016400f801b001e00742e680030cfe133c1da91a10266409c16e8c0505121bcc120802f04c604ec343d4250df119fe1a780590036003c392864d019e0b6c0968c2b102d173605a8059003a19fc12085cd0df119fe1a7864d0b9a178a1a7c01b001e18441a745e3816a016400d800f003a0b6c8d0812d099e0cec11d8f668b9b1734110813a8b9b06ec22480b700b6016400f80d1070a1bbc6028739070e3cfa1c2c3850c2217321c2c1bb00b6016400d800f026604b430784cf0c9a3cac0c288171e760ba41e4434f8c1e04ca144c0b700b2007c60281f585121ce209dc0590df63dc46ba84cf110503be0ec85790aea06fc2cd80b500ba016400d800f003a1cf46c58f5f1f0603bc2678f930c9a0b6c09681770676205c0c4823b05d23bfc7b5803d0442029c7ba40ef80b2362c39e85790aea220a076c59b00be01647cd80ef01da166c02c805f03b206fc2698501099e))) (q (ReplayFast.packedGroup 6 0x31c02f805b06ca0a2c2ea90af210243342ca81648bab02d402f824515ce2a348824595845a1aba239c05f00ba016c87090932216433c07186b11d910bae032806302ae031c019847305d512fe2bd87c088e71a6c37242eb8ade01940318157018e017c00d81af02ee484c0bc81770156006c007809f0a5a10d421680a705d605cc055800f013e10b4296805f00b21c9c23985f50aee1462239c0ab001e027c29687c085d7017c02c87271c221f02053c0ab02ee003c04e817902ae031c019805f00ba016c00d825d04c205b486090af216e42fc85a907907064e0c07185950d31019602f80590e4e018c055800f1b063dfc03282eb08e63e6c2bd80a701823bec3e084871ca1029e2bd856f00b2017c02d8f2d02a2360c39380a70f8111ce2b7805900be016c79680e302a2050493a86e50d9a1ca46c187270156006c06781af014e05dc0bf81791df63cf40b98dd90a0e19342bc8f9d0896152a175c05900be016c796806300ca038c0a8814124ea1b9436587090d8a12fc7cd80cf04a606bc0bb82ea84a715c412942eb819e016402f805b1e5a038c0a8814124ea1b9400d93bd08e60bac0d744bf80b2017c05b80ab091e12fc2ea803900823bec21a8f908bab105467c805900be016c79680e300ba3d6c1e28efb086a3e4421685d51f323da41c185948bab02ac007809d0486017c02c82571ee6033414543c582fe0f1225fc41519f2016402f805b1e5a038c02e8f5b021202d400e81771cbe12fc77d8435085a3e447cc80410706165411d8f688b2b06ec33d44bf80720f160608084871300e40be811e85e31afc36a40ed803e003c295878c80cb016402f806300b63cb40a8806509a61404295867100c6016402f8f7f00ca15bc0768f9b019e029c6c187270c99029e02c805f00b63cb4071805d1eb602d417881af0dca49d412f8dc105d2029a178c05f00b2006c0bb82eb82f21e120a1c17f1a6103be01c80c118e103b6031805900be016c796806508e215bc02e8f5b090e177c2eb8f731f3e03b417582f10aee0fa47ce87410e8a13549cc87a70b2a18bc47340ed80b2017c02d8f2d0156003c0a880cd04be49d437281af02ee05fc04f8efa814f3e2c1b4835880cb134c281406380be0164076853901de018c0328143014e0e2439386eb1e290e261c280b70156123c29c86eb03b314140dfc503034f14c425284d0814f02dc03280ab0286123c03180ef01da017c02e805b00b2003c1048d791e1e3dfc7aa8f291efa115426c83810bae177c4118f6f0b320f4439f80a71dee2ef42168c131f0219fc460825d1ec9050e03180ef00be01640a18f7f1efa0f747c1414381de018c1e2806501da14e402f805b00b2076428285030286131c27c85f90c5a06fc0d38f9f1f223e6c22c80cf0ae2235c1d3888e834f03bc03183c503b2050c076853900be016c03285030a0a131c27c85f90c5a06fc269805d00b2115424b81a707ba15c47ac8f970b3223620d3c05d00b23d7c7d3859911b21f9447381a7071106fe2ea8887097e1932053c0c30d710196032806301de03b402f8059014e08246bc8f0f1efe3df422a83dd07023e0c2bd81bf0bc63bdc30187c08bc7030435c432582da3ce20dfc05900be3dfc02d8f2909b2115439f83d10b32175c7c340a780ca018c07780ed016a017c02c801d03b2178c0df8f911e2a0c9477d803d0f8a0b6c3e88835044205dc40b8f7304760ba40538f688f8b017c02c87270a721f040ea432580b2017c02d8f2d0e4e14e405a86030f8215fc7cd86750cda112c067821b1e9606dc3e283248f8315f432646038fa219fa0dfc0ef00c606fc2f1c01b001e15ec295852f025e0f1224bc05b00b23cac1e4c3dd1e6106fe077806303b203b41c28065037e38c21e2c05923e63c621c2c539016e017c02d8059003e006c30185f90c721bbc60291dd09f213643c088ba83b3016400d800f0c22183c0998d5e837f02d402d8059003a06fc7958f0305b620d410d87d102ee062440b8f21044208ec77582e900863c9c0538f24837f086c26c8455037e08840ec838505b6062441a438580b2096c78641d9816a016400e82430cfe3c1c786823b048a3c2a0dfc1d9044202d402c801d1e1a3dc47a28ef50fa20f1411d81be83b3192c31f864500b203340ec83c91e263be47a485e300760e121e4c05900360e041e2833b066e20d40b68f071e0a06dc02183c923d63af21e2c82909f620941d4883280cb018c07780ed00be017402d80591eb63d547918f091eb213641ee8f5f0af615f403291a10fa2086c27d867f044220a40ec8f5280cb016402e8d6d0dee1932031c0ed0a72017c02e805b000a018c03283e3078a439c818908921f6391c37581430afa0554326805d00be1f4410d867f04421f048648fe904a243821e2c065006e018c002805f00b60f1424b856f0af615f40638811209e426c745864d105e20d419b88b70cfe0e2c85d817b1fe920d600d800f025920be02d805f2136031c0bb838a9023031c2be857b000a02d402f805b1022373c804864d02aa20bc1b483e520ad20be9c0941b05d20d6482b4811800a02d400d800f003a0d3c32682db0fa204b433f822102ee205c11d82e92055125e1e28065006e018c076805f018e125c8b385d700ce44b434b84592555125e063805f00b6125c80481550bae41ac3f7c45924b5) (q (ReplayFast.packedGroup 6 0x1bbc1af8fd7044211542ea8fcc83df055c06380330ade05fc0f7432581ce15dc02d8059000a1bbc03280631ac63ccc25f8597064a3baa2cbc45500b6016437780ab001e0d7c72881651e5610542168f1f07023cbc07281790a160fe491d8166864b016c02c800501ce019400e85771e6611540318039018203b60bf805900b60884793923d19f2020c10d8f2081cf016c002805901ce3cc400e86ef00ca029c09d80ed00c6088479380d100ba3c8c224801b0ce21934192884106760cdc0b687f506463c7c27d82e902f24ad41e38804864b00140738065014e04ec076805b00b21bbc798801d00c60884793805d1e46086c79081b70ce2193401f80d10892007c00784db1dd60944192882909f60ee226dc0ab00b60164007816501423c7c21780e51e5e0e1c9204325878e4e7a073c06500b6018c08483e122ae031c002806500b60f8400e87eb01ce0bae110909481cf001402d806507c2017484580630066007435a86970436495484181b715ce07cc30d83c10b2e18bc33b87a101d2039c9cc40a780b6125c1ef83e12145001600e806505d60f7c1f080a7000a018c0a983251029135e3078504800b018c0538109016e02ac0028503091e069c28243c38a621342002c06305d6054c03283df0066029c071801d0ade15dc0638325000a0f0a175c06302a20baa1f5c5f50be213e2175c0a700c60bac2818505021202ac02c801b001e129426885330a6214943de8173013e3bb2175c7eb00ca4554053806301c6019427d87d50c6a1e8438182eb07ba112412f84d30ade01643ed85531f2a0b7494e42eb8c6a1e9c3a284fb0faa0fac1d487e2814f018c1d080a702a21fac7f3806302a2038c01980c709ae0bac28144d780c6054403284d709f6455226bc0c700c600cc0a880e30a020bae2698e8484bf125425d41bda3a2194a0a1c0390285029e0318151003a1fac12987df019e019422483e101c6007c00783b904be0f1c26d84d70c5e1e7c3d5872f043606f405386b100ba016417540a782a21f3405341bd80ba01640de8f408d9b1bb40f842eb84423d4a053c0e300ba0164053926f03660ba41b1836505d63d5a358c0cf0892029c93781b305da0d9a357c5770a0e15922f1c51702e515f606693bc814f1b943709275014d0f0e07183c324ea1b940d7817f04423fb2002c0c7000a0d7c8f383c3a53a22521afc13b0af90c9606380e30d6a1a5c96b926127b60f0c94b401d80c604248e3801c84bf13ec3ec401d803a01642f18f8300ca1124031805b1e52038c02e8f55016a02ac06782530fbe0c9493a8dc104be05047bd82e909b23e1438e86e7036606bc1b1817702f20d7c6e88f38864b016400d86e5035e05dc0bc83248bc7007435785e322fe0164032805f0bae177c4118f6f08ae033438e45e380b20074031805b1e52038c0a084d30bc6140a357c06300b200746bc820900ca15f477b86af082a10a47c0844f00720f14060935e8d5f02dc055801f001e123c1da84fb0bc7016402d801d1e5201943ec84d90aee3e122bec0b70156003c21a848f1ca219c4076864c803b031c00e438b803e003c21c86ae803b018c01980670716007227fc1eb044d0e2e1c5806300b61a5c930806507c2427407180a7814e05021c5c06300b604ec34c8cf9006602dc05584ff091e105421a838b078a3f3a27fc69d0dce0164104806300b615bc2be857b0c9a0e2c0d7817f02f23f3c0b290748717018c071869724c201949ed80a787864aaa00ec06507be017487283e1224a1a7c384869724aa02d402f8059003a175c2ef88232212166414592a3048608ec880408384a2020a032c0a70bc60e2c032806302ae031c019805f00b61ac4854911301c613fc35a46b180ca018c0ab80c70066094c0f7438b8bc6019406380630066017c02d86b104a608841c5909a84a715bc12946b18bc6029c032806300b6017c85480e302ae031c019806709ff0e2c34b86990ade498456793db023e134c25b84fe8bc7029c031805f003605dc0bc85e302da430a2f1c01b02ee018c03283e302da178a357c4cb0769180e293843e8bc705e40bb8157018e017c055800f1fc242ec85f809f085e430411084472172175692786b48b2b094c40442eb816a0d620b2c01b240d029e032806302ae031c01980b70156017c00d82eb091e105405381650baa180c2ca85310a6a149c21981731fc220042f180b500be016c7fd909f217e0f1407188810d4e44bc93a8dc08d370f1433fd3550d69180e084805f00b6191c09d8df31d5e36ac0cb80e302fe31c42f1c3a91015175605b80ab091e055c02f805b085a10dc2ca860f1be63b0c27e85df0bae134c7398ecf08a620722cac05f00b21c9c6094165816e02ac247806500be0164393806300ba391c0b28fe908e710dc609416580b6017c02e908901c602dc055848f082a055c0638033078a31c435384b724ea488c9ed40a7816e02ac175848f082a019403180a70bbe055c0638033016a017c02d80670d2e1a6434f926119f21c241e28fd31fde097c9bc828f05d21ed47fc40a7816e02ac175848f00ca018c0ab80c70066003c00e8435085a029c03386970d3a1a7c3738709035a0594130809d067207aa0b2c5df02ba029c063803300be01742eb847302ca43e46fb90fc82cb031c05a80ab001e00741458243013a061c11d836302ae) (ReplayFast.packedGroup 6 0x306e60d91469d1f16ec4e94e858b6e2a9273cc5b31ccf16dc4e74e638556071a728c4870afd391e7088e21950238762dd8b5e80330ab400c4e118b6616dc53f4e0588e237fe2df85e09b43076c679c2b3059d0e6e1cd8da0957716d42db8aba956f2adc67985bb157316e455c4cf395b216f46794df78bfa146a6edcae30b7a33ea55bc5b50b6616dc55b404f809e027a6ebc5b51bad376622c92889baf16cc66d4dd18506098a41dc1190fd720ec3f54d319a62353a68ccd1914d137062da85b319e936ce2d98af4873b0e742c54d8d823220ec4414d7d88b6119c2f04d6f88b610326afcb3d0b6a2d7a260d1c10981355e2dc8c589a6316e467d4d198b7228ea683c5b518a930ae6158b3f96be16e459f4c7d872a118c2064c718b6616d451c4c2b8b6a16cc59e4c1d8b66350a450c0051141306e1599214977b09fc2f04ae78c6e18a43064ae18346066c4d3484b8666212a546c161145d220e4418632934b471431a482390462872475c7350906110a474c1a31215239e29883b11c41238630a8e0291bb0c7c18748db800a229a448c005112105c60b0817091b3056c70348d78052005c09948d381360cec45cc8b90c6923064608d10919f0acc16948c78c2a230e08a8d1c918316cc68648bf8b6634d245ec2a104d5195631083450ca922ee084815b032922e629a87a10e063872443c4870ce2221a45bce170bc122d633786628397072c61248b3868646fc8d38c24915b4ccc0ff489b856626948d8489981fa05ca3f5c6330f421c3438187ea912b485431a48939cfa1cd2445c119022a243a443c2a10bc1220e3bf87a0910312546ff91a9097521fe6a3853f1a7921f62d98b8c90eb16cc63148718b6631f2435c1131a3921a62f8864c90cf120c23381c6906b124c41a4865854609aa431ce0703964caa42ec5c10f65216e2c2868a90af0d0c618484d8752463a425c29d04d520d630c91e490670a940e3482f8c2a3812414c3431be120960028842904706744b14817800a227240ac5b318c920460d488f6901702b4120802702d9202614f826a900b34142d98d0690032d642d98b5a8fd7470425e47e596c216cc5b347e38b662c6a3efc0b7110d172622985c88fb714bc45a47d98c42398a3eac0c11a311f262338eb8828703040a1473b81961cea3e2c0db0f250bae03a82ea871303941c440878076021a3e0c60f10b91efe0628c1c8f7b03146c647b5819e1e3a3c6c0cd26f11e1622793648f07055c3c1413b888e04ea1e2c03907891d0e29a886a8e8319cc72e46eb81fa0d2a36dc345236d0e1606b8e50851302fca1c40b7816a006c8ee805b00b21bbc36980eb00be1c9c00f8639016e1cd439c844f051218dc1c287530ada134c01780cd15960d822eac66f0ba91ad6760840d094e0e3c26846b188da09e405d469b88d213a457046918db60b4233fc691229117561a98fc68b2f18a46b745958c160c5226dc46d0cc215a224bc1bb03ed10de2af8e54886719b4333438b8c46186430f8d5686bf18b41eb4325965a329c08c8a2e81cf00c407342eb80b2034c63a425981a6375a129c4a70a3506f630a81bc83df0e3443041c78ce6178209dc383082e0fe2076c1c710cd039e05f8e8f00cd02ae07e9302814f14bc19d8e308107014404e4065809645ca031c5811f4100762cc81f2800b020c073805b000a0074032806301da00cc1ef83e102ae04ec055841504a6029c0f78fd504420f1433f909483df016c02c81ee814f105402d85272422029c219842b1fa241dc12c90a0814f14c490480a684a702ac129838b086e029a129c3df0276016c02c86ef1826055c06383e100b6029c2178221215a425422785d4815702dc055801f001e123c1db80a681db020c073800500ca018c08480b70156016c02c801f001e03b4775817f04a6123c0538f31076a1654265819684a7018c002805b00b203b4775817f0072020c0738065021210540b285951e62094c293842b24223cbc78f8259889e1e52129c05900b6358c0f7c6ef1825059629a819681db0164002805b0106039c03280ed014e3cc422482531f1e105442b40ed80b2016c6b186ef016e02ac239848e8107039c002801d00ca018c05b80ab00ba016c02c808307420f7c02084971e46123c11085d71e4e3cd406684570b3203b40b2842d1e3e3cbc0728179247e142c3df85071e66193c2b440ed80b2016c1108f27019a03b47754083803a039c02d8059000a1bbc0328063016e02ac0418f2b03de3cc4247835f082a10a47758f2f0072113c1c383c50d461cc41fc850724221e5478f41ef80b2001402d805d1e46007403280630892094c067821b1e4200fc0db82211e4e07bc775816509b63c7c19d8179101107be129806302fe09443a185948107016c084803307c207bc10d908322ae031c9c186970d3233e4175925500b6017484581b703e60f040418fd502ca41ec0728ec8810705fc04141ef83de016c02c86ef06be02dc055848f082a088410d85d704b2055c063803300ba016c03386970d32495467c83c51f961f247ec425982ae00cc02d8fc90d3641f20f7c05b016a017484381570442175c84890a70d6a166434b925525464064846825920fd039e002801d00ca018c07381ef064904ee02d813b1bdd07be1ef857700b6031c0ab81ef0b2e429422a82210baa42422cbc05b00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9aa77bcef71bcd3c3e768824082eb06dc0ba86b68e77112439d4e0382a240ba6eec09b1fd12f561988fca977719d441840878186021a436c5231e1d1fc607a814a8ee7031c3f843ef87c600dc034429382aa1cec1f0917f27b600240008ddc80ff0a8c14980ba801b21b44358bc117aa19b45bf800d176214ac27d857f177614e403f87730932143c0b089fd07de0cec33fca8b07e316ec5e543ef8c1e41ba03fc6191c0500365bf886d10d62f044a3866d0c9e15bc24a867f177636442ac833f0afe20c429689fd1752044c0b08b9f097a0e943af876711021dbc34286df07de0fc4287832b0302153c15f82bd00fe0032435c66d0a46418a33fcbd50c322dfc4a3866d0c6e19fc5c7907310d63d944fe8af90c22472a33fc493128e19b431b867f097a44440898af913fa1844198852f0c9919fe33f8bd49ecb444415a8f64a103015427a812ea0e714bc785c19b13f921b62eb89470f3a2eec5cf848508e219b4437886d091a2f5430c85770af6140433486630c1e41942fe8bd1171e0f1c8a490730f421e9c3868745227a0fa40cd83a102ae27f478584d102522be283fc49902c2143a83ec5db0cd141ee08c81fea0f30cdc32650778536178283ac05507693c2e7858bcaa0e719b431b8b7f0c9a0cdc19d8af913fa0ad48e98111128d41c6336906f8c6e1932836c2b520d704448e94e0f8b9e383a5dec271177941a62018518a0cf19b431b8e5aa0cb0d5405d50638aae15fa830c53f236d21960478864a0bf01d403d8440a0bb01dc03d851ea0b7034c0505059866a20f282bc34315fd081e1038318862718242fd8312a0ab0c5418981fb06b9414e9288698a0a30cd46f0493d868624f2827c4a70956453a693c0550265345e68b8c92873f12bc1cf40e781ce3dea1c5c38b1a4d41262e985e0a08f09a4135829504813c3e2a98e548dd3464c8dc8f0e8d2b1bec34a86e8a08b3ff40175043848a0d9a81fc2451849206e87f881b219540ce03d9032a06f18e481b503d86860caa81bcfe110b108f6136823c90b312b442c45b18b62147234ad20f0d2a091c37c47bf807a1efa81ac1c1047d40ce1c7802ca06314e48f0502f81c60502815c673054a098c814c87906f12a0e5868a828d0f483c3435027980a00ba812c14b0629142638f93990a120caa71ec6211c793dd626c8ebc9a2f30fc1a08bd89a073dd488683df222533fe67f8d171a053ff66be8ec08d27185434991be9feb3fd47fe501f86862dba80ec03300d1405e18a900f82021832805c0ad06b92c36586822d16cd0b1616182c500593f86163900a816b017405a8fe0a01b0bf430645d3815a02bc2e94f779eee4722805c2c90059400e22f848e9fff1c6c0174ffd97d20d1c5c84c379876170461b42e782520b9a7fdc62d09620b243064e318a5e38c23fdc09b0ff53fe61a1832892b70d044ad4ff5868a0d0c5c04fef81f203ec3064fed85920c427f4c5350881072e995834303953f9e46891be9fc3016c1ae830e9fb3023c0c947db8176023c3ed4d278c2e349a7ebc08f04cd3f5619d808f0546099a7e9c4b3081910068bb8de7080245ea795d0a31e560f8484f47498c4e12641f985451f4a1d242864fd198862e1409e895c9f9f2e3c4b3813d18dd3c2e16882d505663c2a7e6c38d07ad3e962a28fa49f970c8441e4fc98cea38ea7d4c5831dfd0b7e0f182de9f4f0d141b34fa58932465a64fc3ab193d3e7e9a1847c9f3b02bc2b64c9f8752327a7cdc55b0cd13856336852f1c2a198a67fc495093233fa7ccc489090202ea7cbc5b916713cf67ae8f3c957b16e455e4f958ce60a6c1be4f93875e1342470c0cf01451ee6339932e83d317cc47087b883c7078c0f4802c9f2316dc6434f8595b616dc6a74f818e621a8a7bfc5bb0b662b8a77fc61b1dfd3de62dd85b315993dde3b4879e9edf1c743ae854a93a3187c24c854513a2195a04bc09702c93db6159811505a13bd677a8d509ed70acc313876a9ed3056c0c84f678752097a006c72900193d9608a91789ec702bc2b54f61817209e42cbc66f0b2e15943344f5d88ca3b023beccfb074a11d43be825e9eaf01440ca4f53893214ec8cc4cb38c3a32ca42dc465081912863af861710b5020624f84a101013d468c886329e9f0acc30d82f29e8b122c21f4bd38c2a186c30b8bd29e8712945734f41815e159279fc07700ea065279ed18d029213e279dc33f0ccd23ae475844095a3047c56881ae9bb70e3c2064abb9576376a798c4910bda3cc279cc5450ffd3cde23583da9e6b04248e94f338a8206f2798d1c309a13cbe1c784108e931d243b94f298c2a186c5eb4f27809a0272792c5b917513c8e54587cb123d3c862dd8aa69e3f0a641134f1d8a62025c1d884429e3711d42b946918566044434881809e2f16147774f158b6a2e9a789c05700a61342347c68f0c613c462df82830bc13c368c891be9e17076c5454d178926345a784c53523b53c1e08a84bc910704544414f058b7233a277bc45b1ded3c0e02b83b89e03170430e86529dff0acc7d04efb8b6a339a77cc1150fd53bde2438ec09deb16dc56e4ef3822624ea778c5410ca53bbe1e386330f4e1de42ce4e858b663a12776c2b30c4a1a2a775ceeb1dda16ec6854eed8b6e3bae55f85b315813a3e53885b713a9399e73385b31d1d399e7338a689d9316ec5714e9383b6) (ReplayFast.packedGroup 6 0x4b422a6d2c31f82117c7e1845b1f7e142c05286d70eba059c0d0854ca5ab3f148e18fb125a64a5c95892d509a613c47de85991907320c1e852d5a3863ec401492d50b320f5c7de52d5a3863ec401382411f664ec4969c0ff01fa00a422c844d08ae3f0c7e08fbd020e21828e1d28323854b461208fb28f2f1e5c09f52cf87c24a92966c02704814a5626c859925294b2e1399318a593485c24b52c78eb611e2961c0cb25494b0600b9172a57f0f746ae52bd844a28b295dc45908a23f147df839520254ade2eb8fc4a55b0324952d2111dd1441622b845908a63ef47e191991f7d1e5e0aa92a51dd108067748fb906ca031c1008faf220a090c12287971f654a9e9bc8fb4a54b08347db52a19f6a07de1108fb6800f0bb494b867d25ee001c0fb529f81a209ec13b8fb11f664a047d792a3230e4a1294dc26f04e23ec47dc81bb05da4a560fb91fd1dc1403e07f900e8edb0db43b6528b89a61364945516b889645aa6c2cd851f6d49c69388faea527016406c80baa51f0f842bb8fc08ad7118433085770ad54a361ca88609ceb0e4c73a4ea988920344057846d08ce3f0c7df857125561d5475483dd00ca3eea754c44908f20194754528b829a3eaa209c45508263f0a943c0cb00d54a16122828aa5070c0c7db42ff85fe3eda940d27324ff03441f091548827113c2248fbf1f8201ec209527b88523eea93bc517231949ce774927184323eda100c2011f6d49b67d8926b841e3eda934c4ed1f85499e1478fb4a4cb00747de5211844a3eda8dcc5990702115c1e84e379c6e423a0d8c3650361367619d808f032d170e33580bb1c1e170c6ce4d178b722d0248bc917123a16f44c34abd8b762af248bc5bb0b72245a47acd1711e9410625291b89fbb0a849084d178b7621ca3fccfdd0ff1215e42b8c8892b7318c1a18c0c929324f44ad896a927b24f44a44a7d9fea345a4e5d147179d24666338a2102322c82488cef3133123d647a8911139604544e049118222044c53e48f5923223d408c89109dab3b541b28fdd208127de06589f7217d498e066879a9c9f01443078e4ea17f105c85f5259a04609a292bd34308f5472e02891caa4ab0e3c1dc5253a77a1a3480fc009079524fe4848a45022a27aa49ec93d127d3bce4458ef313e138ae24a8e2b0a1916c62b485b1017530461a2901e97672ecc608834118d12cae59581ff17e932ce30f8cb2a49738ec19a8130a48716ec54348378b6616ec41b4f3f82520ce42998f3e91bf16e42da88dea483125408984bca34f451c8d39142a47701d403b8533221948e629790709acf01d403c8d66a04700440119022a46f19cc71d5023854207aa2d8c639016601ec03b85b08497092c1239022a46b054c82540b181621f0c1ac5233845a206a918c17b035d48b6269814aa4530ccc1ba422b863e08aa911c685211d48860158029059537b601484b302da37b290cc4030aaa1462909c26901aa027a908c33703ca098a144d355051148261f08e2ca403183c28051f78f0e48042f58592a3e7145c2b251eb8196032473d51e78b2617ac167498b8b72262a630c2ab18c132562dc8c94a3cb33e41e251dd843635e28edc4351bd50fbe06583eea3a316cc51845638ac636728e5c60f0f59471e524811513dd470e01381fc992f16e464b51c181a24ab28dcd01309f146a6116832e9ba30d048a18367045237428d0c08f04d536be307833b1b5d466627483d2a32f19bc199835306e9464e09a8deca32303249c1479986ca1e62882d105270541be307863920dd1ffe29f87fe95a3038c56851898a4614bc0b9517d8c96099a82dc04520b545e6813838f005d459e1a382bb0651030e12880c3231103ee07b80fb0a35455e29984d09b370c746cd4da5890e36927eec17f1fb9455622b93a2a27b02fc035513b819e1ae289cc279048144de22e83d8a26b19bc8328666a25b17b42704fdd82f23f720d8c1b122571b9c3835125804e04b2889c0eb028144467f7812ca21f03ac0b3510d866a064a884ced104753f6e23285171fb5376e2148ddaa20b4e341435101a3f61b4a87fc03100d1376e22d8ddaa1fb05b487bc01321ed43e615d832a846306e41228230a1ef00a41db4a2d82a23eda515ca35145a14fc51550f581fa052a870c01322e5320e005939e94cb2994641896b033a288a532d0e114ca066c4d750e18352068c48750db871e216a867c459089a15ca866c333053a098a865c6c3044d432629185570a35431e08a917ca187149421b4a93a6562a4a860d06d152542fe223847aa177015c0f542e182520b82329c6170b82194a85cc46508151dd62a5816724a21dd218dc331063542de2df8832a16b2974859c5b314c10c6e18d8d9aa15f0ccc152867306f142b631c91f69fbf015c8194dc18c423f7c8db4d319b8234c2855c0d108f5414e01980e502f2031c0b3905300d1104e06d80590825429e2278387079542960728166a147036c2bb9002a143035c22d842d013e005c20542538a4a094a84fc66f213b0cd43078daea13719ac33350998c3e3f7c2f950958682423a43dc2bb10f51276071849d09bd1f3e00287cea12704648d85091856641aa847c2b50655423606381ad25da01a2845c15b2635422619a816ca10f046426150838c1217ec18a5073856a1a2a837c5250c99418e3358fc69fd308a41314fcb813e)) (q (ReplayFast.packedGroup 6 0x87c95586e111de0dec94b9275017203841b28327277a4f6c516820d1dd10c9e26985650ada15bc32781b3027a0d3210fc00b1f5a05a47de85070a2e1e147df41fd803a3f0c07e8fab01c2009c0b5821f159607f210fc0fd1f56087c09e801d1f8605ac070871d22fe1e5a10fc0fd1f5600747e1816b01c2009c10f428f88ca47ca10fd26f05d207f20b5c01b004202f496180bb08be3f02083c27b03f90076936816b1f6a05a47de821f1f8a166408380fd1f560a3c23482e90039041e0b48fbd01fa3eac070826d04e23ecc7dc82ed020e489a147c1691f7a087c7e2859901fa3eac26c8100843f05ac7da82730e9e03f47d581691f7a136407093bd02aa28b410f8ee882d705ac95242138b3204020b5d2ad01fa3eac0b48fbd09b203840aa93bc82031a34641400b8202002c7e2926b1f6203f47d581691f7a038400d802104e61d3c0b580bb252603747748fc102aa11247db8f7524de3f0c17482ed0eda3ee20b5c00b1f8a03f47d581691f7a1114233846d08c21ae47df8fc31f821cfc0b5410180163f1407e8fab02d23ef47da92ad04261ae439f810108ce11b42308fbf1f863f040b5c38709b24b3c1e541019f6a4ab407e8fab04261ae4394926b1f6205ac7db82ed1f720ba4080800b1f8a30247e1836102d23ef407e8fab09b2002c7e280291b32365c32786590aa2153c283850b1f7e102c1ac83690c9a15c42158fc0842703f47d5926b1f6205ac1768fb905d23ed4080800b1f8a05a47de845518123f0a0b5cfb5020249ac7d881691f7a03f47d5816b08264e04774416b9f6a05ac7dc92ad00163f1407e8fab02d23ef4070801b004219f426984d91f8631d42b5921101bd05ae08092ad24d63ec4013816b06924b420b5c1691f7a03f47d5801b0042111422480bb1f82036c1f28ee882034ab40058fc524d63ec407e8fab02d23ef40708029017209fc13c8fb91f660bb41938101254e0d22005d26b1f6203f47d581691f7a166422b800b02d63ed4956854d05da0a3c7dc416b801602e40b48fbd24d63ec42cc80fd1f56038413682711f663ee40dd929b064e0bb494a84d325f615347e186ed258649447e086af02d5002e0b48fbd24d63ec42cc80fd1f5611ac00592ad08d23ed400ec2ed1b0a3ee2005c1691f7a115c9358fb10b3203f47d588ef0d72485c39f854d04263ed41ff801d1dd2002c00183d1027a496a109d26b1f623edc0b48fbd08ae23bc90b8599042640647d7454d82d23ef422b926b1f6213de2cc92b488d705a47de845724d63ec42cc82e9256a11a60b48fbd01fa3eac070801b004202f496180bb1f82117c22d8fc30f163efa20cc45f0aee15921fec6611f390d26193834884030554100428f84e209dc7da8fb3255a4ec2118c0fd1f56006c010823082d300a40b483d48463359406e8fb927860bb47d8416981fa3eac0708013015e111422e8fc1258605a49de917302aa3ba20b4c02909a60f5a035c06b000607c2083d1fd092d040636a92f7083103f608081071f8a09e47d982731f6a09fc7dc8fb701fa3eb419392ad04363ebc1b28230820f0a3c3768101020e3ed41378fb104da3ecc0dd816924c90a3e07e8fad0202041c7da82711f7209b47d9832704de3ec40dd80b901c200a46a49251046e05ac2d787c8820f041c0b48fbc820f041c7d8810104f63ee4956845711de1c241b292ad051d041e95681071f8611641fe43ffa55a16643e6927087fb4a5c95888ef242e05a47de8599003a4ad400582e907a2134c0a74169820202e418b4107a5a64ab408080b90052041c7de859908d1041e27b83da820304047de81071f7e13c41e94101820e3efc1ff8fc50042006c1fe80bb017a470c7d880fd020200a42cc845708d23cda083c3ff1f8a008400d83fd017602f48e18fb1004e114c0838fbd0b324ec4968410787fa00a41ed81690c9e0ffc7e284530042006c1fe80bb017a03f47d680ff09a6041c7e1850b0e3a1d742a8416982d23ee4235814706c111ae2358fbd07fa34e2235c3ff1f8a470c7d8859908d50ffe1ff83fd02d24a647dc446b8042006c1fe80bb017a05a47dc91c31f62113c95c4469a56a0ba45bb43ff8042006c1fe80bb017a05a47dc91c31f6203f40808029004e19847e18f371f7e114475a88ef0e02485c1208fb324160ba41ac83630536499a1fec54d259a3ecc22280fd1f5a0ffc7de846908c611ac7e18fbf1f8a142c2d786b9081e0ff21ffd1c31f6215349668fb3088a03f47d687071f8a11b42338fc31f7e142c1c386b9081e16ac1ff4707888a4dda2a6d211018e3ba21fec4450052004c1ff83fd070610541db8fba82d303f47d680e1004e153438386d702d211b42338ee71f854a9e0b5844f0f93141c39a8fbe82d300a42a6874f01fa3eb48e18fb10042006c05d87c911de1bf401382411f6606ec9a885b702d13b9e7df8ee7064e4b4279bc735081a149c28d47c9a54e3f0c22a84511f7a3efc3e48f36a54f4a9c7de84491f824b542278fbea5ab122c42d52a789ee3cda383c54d0e9e00a438e92d51f861c1c22484471f7a3efc27b83d28e0f00a42a6874f0e3a008400d92d51f861c1c7e0846f254d4b5622a90131f791d3e00d8021017a4b0c05d84611f81153607e8fad01c2006c01080271f8a4b5405e92c301763f0422e845f08b63ef47e18fbf0ca2142c2a6874f0f0a) (q (ReplayFast.packedGroup 6 0x2ab217fc33f05fd1cfe15d93988e6b37043db870d0e3e07fc462903c8deb0d0c2f946af853619cc00544db89da43d20d8c1b10f190d3e236827f0cc2136c35786f5066a0d3c03b92e91f291c1e154837c8dfb1d8c847434f89b61bd419a819709b60d3c3ef46f584fe254236ac44905251abe886835c89b714a429784da8d27055c829468da6560b540888115140d19f6137858b233a005409646598c2e4b922f3c66f06ed17968ea87b70e3e1dc48ef427588ca09d22ecc05511ae0ee22e5c015004e04ba2d7cb2d164a0eac593456d927e15b40898119126915b64c98111168d15ae0288cea8aa322ac333454d97ea06a45ed44f786820d1c62744e588a23a6a0b4c169089247a224bc193009a0642237c5b90b6a3542235c33320dd11a609a8ee2888b03dc0b9442b809a027a209c6290cd619921ffcff517b10f96015823e87af19c48a9437b8ce2396a1a6c5b90b6633a21a4c1e711790c9e1d883c285ff08a4194427d86760642138c6170c2a09c469d427b866e07946cd4279888610fc13ac38f0e6909c630b8d2d0c2e186468a85591842364419f84fb1a02232446585e70c26179470a8a550c6a1e8438f8703065605e425e426f8052005c096426d84aa29040888b4284ab044c08a89e484734cdc49b42378232475c26142358c72149c118c61120f1087e19c8e0c842716cc614420d868e0aec09e869284034c6c1a3815b1c6a47820fec2b3218e1e848a441f781ae02720b5c0cd252d040649e8949068a0d1c4a5400b866a0de2003c0cf1b29000e080921103ee000c06f80071f7e05ac1004007800e3eac908845308a2002a0b5c0071f564844224845708aa3f04005cfc500163f0a080c0071f564844774810124be3eba080c21b1f6d001e10681fd000e3ec410684d324d2115400180bd24223ba4080816b1f820f849234007800e4a0c0a4420d800e052a0fec4f11f79000e1068fc103fa4a849088ee9255a000c7dd803707c64fa2001c0031f7a0e340018fbd07aa000c7de83d725424ab40fe80031f7a4a2412180b904263ecc6cc8d9709ca13bc8844213841a3f040fe80031f7a4a849358fb124223ba495681bb11de4a5c37e877725ae084c7dd838d1ca6404c1ea8fbf1f8a02e42d791c1046e172c1b1834315423ee2109c03707c64a1a106d2a1255a484477481fd00063ef48b291371f7600dc278925b02aa3eaa100ce531f7907f60018fbd03fa4aec7e141fda20a3f140018fbd00d713a47564003800e000c916806a82d7166495b406b80d6113c22a8fbf02d63f0a035c06b1f824a849358fb1255a084c95b416b80d63f0422f92111dd205ac1ef928f24f6123a0b5c06b1f824a849358fb124223ba49569155256d000e7d592a124d63ec49088ee9255a05ac7e2859908ae084c9cf92b52556000c09e921e82d701ac2eb8fc080d70ef4950926b1f62484477492ad24fe01ac1f084491f8a05ac7d9807904f202ec02d8fab25564a5c9f492470d2e4bdc001806f027a07c20b5d26b1f6206ec22492111dd20f8495092ad000e4aac94b92470d2e4bdc269806f03e204f40a58faa828b00dc0a2416987c24a1a0a2c3e313ed03f6339907680d73ef47d8806b1f5e03f47e2927f254901ae9618445000e4a047e2846708da3efc7e18387259e23bc9559297242e1a5c95883cb25160ba4035927281fb4b3c96184451d524f9c77440898296052427384f3201900861c69012803b0374965400b9dd2002c00e802104e611ba00ec00700460044012807b1f7e113c80a8fbc8017002c02e801d1f6100867748fb500423ec40448ee900160802044cee900423ec4330800b05fe0d82010c00b003b4e041f282e918123ee2005c27d04fe3ec41f28fb8800f00a40b48fbd00163eb4003844508aa113c1068fc2800f002c7d680fd1f56038400d8021003a3f0c11c800701123f1423680bb028a3f0411a80db1f6a3ba40aa857c828b001c00e8fc302d608e40b48fbd01fa3eac0708293277a4af4774408982d23ef40fe8fb10b3200747e1800702d608e40804007847207f47d881691f7a03f47d5821f028a02247e28599000e3ee413882771f6a3ecc94f92a31f821bd439f8ec523723efc8af8fba828b02e411c81fd1f6200747e181691f7a03f47d580e125864ab47e08fb5046209cc13681451f8a3ecc36585992591022611c81fd1f6203f47d580e10111087e11c81fd1f6203f47d580e1043e09547e2808984fe02247dc4255843e002c7d6801d1f86145c7df8507047207f47d881691f7a03f47d58599000e3b347dc85af04ee3eca10fc0b9047200747e180fd1f56038496192ad1f823ed4118827304da05147e28fb30d8a4acc10f423983fa3ec400e8fc302d23ef4269823925864ab40b58fc11f6a02e42bb823104e609b42b28fc51f66166424b9011043d08e607e8fab04de04f417482751f7205a47de929725ae09ec0fe8fb1004e4ec49cf8fb3036e08e47328faf04aa090c1b192051f6909ee1e3806f254909be13a8fb901fa3eac269801d1f86038400d802104de3f142b58c7524de1764516822501bd09d60b48fbd01fa3eac0fe8fb105da4a5c96b92f704ea0f1c35b806b24e63eba13ac1fd256a3ec2137c1fd1f6205a427b8fbc841b3efc28b873483fb00747e181fd04ea3ecc13e8fc504de3ed495680fd1f5609ec7dc86b9081e) (ReplayFast.packedGroup 6 0x192c72a815b236643e221bc43713e620ec5c444378c3618cc96d87a10f3e1e5c38f914b068e4c6c69c91b68523192c6b2829117d62db43108afd14020acc4a5906b17d10bbe0d4819b14150a461ad832305222ba45b98b81053f04043f542918522276c149c19b12490a4609882b30202401482582ef068a2c3c61f41018202281c08a88fa82030464088894e816b0d0415d87350db5006e23488cd0676192c2568649003602d42af90c3086e372c7518e44816b192c19d8469003618b42568333020202d428f8c211aca16c2080c64b067611a400d8b67095a192431f81011842009c2c58ffa8203040423484ad05420f0c4668645085e10a42f0821b281e0992080c4690676192c5b387851aca13ec00d8337066618fc08085b319d234bc4d2810905a20ac433e87c0820311a4256833b0c961f44084801b0c5a2d9c82e83370c920474415867d0a72216481b82b101320b4422187110e2611c43bd87ab0ae618d46a3401b866e0ccc19183330c8a0b2c1ad8469119a12dc67584ad09a60cec325829f2326146428f8dbf18420f0c2748dcb00360a442a886e9020228f488c9097220e445c7bd8435089e0334149911a8aa31b0c07986028597157c3148550853f0ccc234833b0c96359425b8ceb095a191416583c3064e10bc2148a3d0dd245cc14f904894c3412c0a89096947b0d6c080904b212e3fc407180ee85970cec32582cb1caa03ec0b642cb895a0cec19b86490c7e13ac33e8fef0c1a2de416545b18206415205ac64b067618fc3248b670b6218b4256905d0666316c3048437147a0b2405a8327005928f6324864b067612b43168b6720ba18fc3c287d114c228f40168a81013233bc150822699df082c9ad826498b7192431f839d0c1928f6324863f10b746747fd45b18c5a12b416381c91aca0c52234c4ad0676192c234810909a2365c32584ad08d20424268833b071e216c256810909a20e3c1db801302da3952234c46909d231f459744698c960ccc19b833b19d6345427d85b118b628f46b284ad1c8a33bc268846904de216a677c64b067612b46778d97a1ee3082677c64b06660cdc19d8ceb1aca345427d85b118b628f425690db1c89316e62e8b13115a2f7251eca3d13c2068c59d4a3d947a30040d18a04947b0ad445691d30c362eb22d8ca3d18b6068c677429185220a7c2d84a618c961f143618442935723a463f8a61033626aa414c1d31051223644685189b0b0d0c8f04437895a10dc6e28ae69a7735944154ceb99d60cec19b85b50b7234ea6b2c4ed1b96395269ecd3d1a1d34be6978b589a7b20ec5364d3b94d204746a7883b1a1533ae19d83370666192c6754d3982b638d2675c41509f633ac5328d15895a157c8618629165e372c63e84f899d713ec2dc8ce90c2a340467585391caa056c68a8d2f963606a44994d158b7246fc3d0871f1a2a34b4506819d12a934b61a1908e9a2b16e44114d01984e29745ac906d134d33ae2dc91e1237e1ea43bd8ceb1e360d0c6244ceb8b722fdc78d8c2699d33224641cd43035226d22fbc5ff0bee18143058f0e829b03fc0a64b0fa3a62c3a610c16d0a3d137624c854509b917ce1a385f298130d1c8db4bd98b662eda45fc8bf1a792dde2d98cc48f4b34ac2d98d2e8c3b18743d24b698c3e3bc25b3c4051bd92d9622690aa90cb0cd44324b5f889e486a235c67308d52d6e22492be96ab14c47c94695a49a1a525a8c52324312d2618f9196838b071485d4b47817e43fa5a1c03122792cfe0bc90a4965f149470d45638c52158a593c0d723b52c7e16490169617186477740638c2e018a57cc61f1f492b2e1aa8f6090b318e442c438b8c2a0e2a16ec2dd205d2a0602991ba93db0304918437180a20e3c21783b686d70dac1b8864c8b2b17f42ca493fa3f244a249bc38d076d23a6474819d0352287a474c8e912cd22ae4d985bb123d047608e8b1f115624fc5ad4855868227da429c31f0bcd1b263d0871f21f104764558b5b023a27b40ce8936823b19cc4558b5b066a047429c86c916a2150429d8b6916aa20b45b28af916be1604312906f16ce2d24585849305763e82364c11d0ce622ac5ad86c916d214fc5aa8e1d150211ac28246c990a621543648e20823b388442a8853023a2d443648b6715962ab619f90ae8d930cd43148563215e0d545569064823b05dc339836311562d6c364833f16ce2b2c31b8e211b5e04745a44acba3c22da2556c86524923f52511c13d14451b2619a8673267112760e09138823b124c30c86330f421e7c3d487030ed21dec8e6918f09be12742b9804102a2047406786bf0d912a8631b8fa2945b0cd4339906e94470d1c15d909893ef0aec3f649938c3e0d0c9a591830cad25462969070929304247b4493d87a610ea455c8ab127924fe0d4893686f7183c1bd493d967e232e338852d1ca122ae2bb8671115617841508e2091572d9c29c85bf115606f45b448ab8aae15645aa8b5116ca12645b3853911563ddc59748c98b02167245ec093080106c606681b0915746fc5b4855922922d421bac3330ce60dd23efc3b3077201448bb47cd817e40023e4c5b31e411e962c285c10b3d1e5e634811914450416082851c8f1718ac81245d9899e17623c2c0550f491dde91083968edb18e48b444f580aa133c27a81328ec70ad4169475da10a05547aa474f8b66)))) (q (q (ReplayFast.packedGroup 6 0x286c4ee849518363bfc2c78a1c84eb046458b8161092a0aec30d86330f421c7c39f832f0b52047208dc03b00360ccc19d81210c360cdc32586450c661e843b882750e7e046c62f8a1702c2144c2d38c648237192c19983370c360cec01d81210c8a006c15d84a50236259c08e906b143d09d6248811b11d231fa08dc10905d2186c2d98a1d0c661e843b8871f05760af40bc833f068e0cbc2d582750236317c31486670a72144213ac4d106462994314866704ea47d485e42bd8576186c15e863302f21b2215ecefd02a223f2090c2bb0c36134c1218341057a451c77e87a10f3e1eac0a880e31c061c7c3b887150e5e1b14365914321f20bcc1b38d49159e1c240bc88c5037603342be823307ea143424a92851836048215ec4d3053f0d0415d91471dfa1e843d5815101c6380c38f872f24ea43e41b386e502f22314066857d0a7a06ba136c07504c909565de835c84733bcc4888a4b02222d320f3c5b30239077e08c84bc82c7015c3d6411b98f62c8c63487970979043e0f081e7005904060668287225606ca01dc56f00360cec19b824309f600ec087864f0202077c12a86150c6608e43d087ab1206240447d88ff0c061c7c381872f097a097c08d82b506863f9c9a5816307460334210425594b216c452484bd142108e630a86330f421c343468239053e281a11cc6150c661e8438f870d056a0d0c0ff8d85065209b40d28547037214242d4930083bf27944f789e313b6277c30a8d850c6614e43d0870304be0e9446589e08203043c01d833709f6006c19d82430202066c497892512720d0c0b085e50a8e18541a186330f66067c3d0871f207a0cb415e85a5260104060cd81df0b62046408080b502c2263a0efc1df132e22b44a741df8fd6268c4ac8847056a05843af86852079043e01d84fb00360cec19b864b0c8a043c11c81df02321fac12a86290ab2199c19f819b1346256442381610df909560cd89be83bf077c19f8d91033626620efc19b131e265c4a78161211e1c8438787a303be07fa11cc239033624b211cc5150fea3bcc08987d70c5215643318667125e2494494827f067e058412a8495097622043af8685065a16ac11c4255874a0954495451585261b6c31485590cce0cfc28a819b1271145628a819b125d145642381610ebe1d9434287a91c3e0caa087c4fb00360cec19b864b0c8a203408789e513e227bc4f189df0c521564331866704fe145468e861713d514564f181df0fee1e84381825f074a278412acf990afd043e19b833b101a00ec27d801b0c9619140878a4b140e292440186290ab2198c33382b504fe0cfc12a85150c661e843d5870d0e3e1cbc167832906ce074c11482830afe099423080d70175145630b856c84ab4b6c30b8a44821f15bc0878a5912062824138825525b5043e087829f1421043e25e810f0b6112f68eb8846821f0ad42b787eb1116046c08a810f0c52156433388ff067e077c3d087ab0e1a1c0c39782cf04be0d9c1d180cd0e3e108619481b91ac1077e8ec856c807713ec00d833b066e0ccc01d81df142e28844ee8ef911f9077e27d86450842077c41d8c5f12be31a45ef81110c52156433382b502c207fc19f8688884313ec58b8b23162a2bf449384950c521564333816124820cfc3af876f0d0a144c19685ab0239077e27d864518f2319c2d88c9317d2211c31485590cce05843af833f244500ee199833706761884121803b162e2c5459089270226396201dc621007631e463385b117d225a40b0849524821d7c3b381990ede1b7c38985130a1e38243b184510842173201dc6210c2a1c644b0895f1296058424a8119097a1d7c3b3914b0ede1b7c38985130a2a38243b18421007603040ef471982224b6c3f58bde8c43286c50b8a2113ba231c47e4603921e23dc05a88fa8b6316c48e3811302222d2a2d8c997121a046449c44699b8a467c0b6443792ee16cc4bc43ff8b6632a216ec5b31329006e2d8801a859716cc67e42918b66301a05ac82f1a5902965ac89e903462c6a00dc01b095a0cec3258e551b963914729851880370ccc32282cb00360cec19b8333052210dc23480a506820d0c4ff8bb302321fac1ff40a584860ccc19b833b19d6006c1488469056a10dc1ad864b1aca141c2698645016a15bc4368dbf0aa615fc0ad83230262423c5309097223a412c390891105ba050c3d180a51fe246fc310842d175502d6199833b14ca11a421b8333066e0cec00d8291095a141c269864b0c06068c0d481ab0e32423c0ad851b0a7202d447c471984860ccc19b833b00360a4423482b5086e134c47c86218e3e1cac39087190e1e38f416883671b7240ba301c2b50a0e134c30180b50a7239540ad90950e421c8c38787190f760b4471e865502a2116416e460393f2066c4a14469886e0ccc19b833b00360a441ad860315f60d0c4ec8af102620c8c23489228c0710dc19983370676006c14886030c4227c436dc19b1275180e21b8333066e0cec00d829106820d6c098893913de180c5a5443786660cdc21b8b21066e0ccc21b8aeb16460cec00d82910c4318841a3864b23c218cc29c87a11caa1c7c8454603864611a6089904a886f0ccc19b833b00360a44256864b086e0ccc19b833b00360a442d88c931fea11a22d8c01b0aa614122a8c87118fd11a6199801b06760cdc48c8b91056a) (q (ReplayFast.packedGroup 6 0x16e42ca4325999e32c41928834907318a469d482f9c320b7a412c0050c5638522c6c0050fe6155c2f88e1489271864249862f0f421c0c39f858d231d20861b382290506209a40bc1d31be120562dc8bec9007074c42547d7800a204c243866b1c2e178445e8e0e894316ec4e341df8fee0ffc19887d703821f440ef880d1979077e2508a331006077c5984803866618dc30883d712f6067466344a18942200c8e885b3086e06746624803892a0ccc33586370a5a38ec36f880303be079a401ca3113be3ea44fa44a1945e12843feccc3033a25da250cccf092a19ac31b852d1c763334596832519960ad425088468faf1f5c1ffc3ff194d1f5e3fb87d70fa20cc43fe88030fea0706335863722b617c415083bb104e0704408c241227209dc332480390061ff2406c5b3197d200e31b866b108a16cc6628a310346312a3fecccf1892330c3fe8b2d10761fac51781090a6a0cec04d805f0542065413381d302b608a443147fd8c6e19ac42281a3145d1f5e3eb87f78d921f9e2dd874e8faf0cc4296866b0c6e08c43eb87e70feb16cc08e8a31107633523f3c4870cd6026c3fd82a11afa379a3ebc66b066214b431b8231199e2cb477c89768fa32fdc2d98bf88f9f18dc42246df86a6214a36dc09b04d11a36002866b1b3e380445b43318662326c2cac5b31939100e2d98cd4866316e42da8ccc864332ac64f8cce85bf155c73842a7800a0b7a14ac5010c5239546e9882a80bf001404d83bb052a0a9c29a81950d1a120c3fd8403208e009c8a7405da01e052a02dc3df21e5003e1c083ac800b003c155800480b319bc8ac401f856a1962002c05f003e236c27d852b00b6003c02e8059000a1f9c412889f0642217c18f9151044e22a443b81d31fcd0c868a4879f0e2a1864002800f0cea0acc84887ed0ffa02de19f800a80b7003c33a80b71c75007e02f800f003e001446d831f0642217c28188250c3612941598f35000a003c18f885f0c361f9c190882521221ff48ab805b1f1e0eec4518e931071016e0078005063e217c19086df1049007e36d88db0a060014084805d00b2089c0e9805b10be451c3d0870d119e20942ca801e80bf236c198800f000a205c18f83210fce217c421861b022a4b6c43b405b801e017402d88dd22a2017c19f903111510cc628288db001e017402c87a3000a22743fe82270662074c6c688428663003c33a833106f91e8e33a833506f91e5e08a92da8ecb183c8334595801e017402c829d0b291d8e2928e4a8ebf190c2f0471981d61c6239ac44907951c662838166801f22443f3800f03362032007c00f0672224430887e7016e38c40d488a0801f001445287e7104a1c6439a8111001e1ff200fc8a30b7620e2007c005114e185c319879f0f421c343e7887726560ad4299860f0c2e001405b801f001e228c2c081db0d162084798833b07ae0eda39ac005114a229c30b86330f421c3441281ff10ed1c6600288a7104a1f9c77c88168aa7154c415470f8682410c8a1438583220e140c646fd8676098a36fc1d318350eee19d83ba8b2b0794113405f80be017402d85951c891b6e02d80590dd21f9a365c0551ead05be253816e8bcf41942f346c9999a16dc55545f784ee17da358cc030b7a2a62209ce0f20ca104a346c077017516be2d78b45074a2cf2344c6410c920df21acc359116a0d82310ca1302c23112301c16113a117961f98e2a8b9b451426844b5896a12cc016447f889a11fa2d5c48d0bc108ce0fc8226837706ec11945a9a46a3dea076c0ed241e0c422d3c467081915b65ad8de31b79151e03c86b08a7b234431745158c1e35aa289d147229a1952125c24b00051436286818c8a2306340cb8529229d019e01980c702ae019a286d103241912ee19090588843182c25484ab03c6087a041c43f010610ea1fac09b11d50e8e7bf8f8482370cec08d42ef8c56155c219403b893214ec2f7401b8676006c08d803b00360bbc1d1819b13590e8e0d182ef80360ccc15ecc890b66323a13cd16d108d09d6114832c84bf192c13c411b94d616cc538410d822a12f200dc10d00361fa408d4175902a318a08dc3330076046c5f1833b05de254a090c08724fa4b1208dc33b0666046c500819d1295046e19d803b03460af208bcc1117f50436086803b066e0ccc08b89310346249a08bc10d00760cdc199811703362c6208bc19d021b0cdc19d803b13ce0ccc40889dc80370ccc19b833b0076006c08e85b3014902d62dc8b24810316d459e401b80360cec199808112c6044450e408186660cec00d85b312ce044450f40638a7e361200dc0b503520cec0868121056a006c4818907067618d444a87a1007e16440eb870304be24240408062821b068c05ac121056a046c01d801b0676191413a8943133a24143168161022e043405a89af1352185c8ec88950f421e9c38f87710ef2423c19f86671f8e14e42df850f0bd2127c0ba859e84eb0cdc19d803b0222297c30b90b31a01048601d833b066e0ccc09082750746282c088895287470cec1998337024206a40d188fa84eb0cdc01d8b05066e0cec0d189da82370ccc19b833b0236048401d8275057b282c0d488fa84eb0ccc19b833b0236048401d827503462c1213ac333066e0cec08d8121007604440d189528243280457e81111295046e00d83330676048419b811b04ea) (ReplayFast.packedGroup 6 0x186c1a382f30fb21ecc22c85390ade0a7c0dd85230a36124439f85810b06334a0ddcca30b76124c2d981bb0a961ca437f429f8e1a329c1a090930c72148c7e48b2c840302d408b88f903fa04e48df87a10e061c345fb8bef21262bfc2dd8a910ce62534089924109862fcc1d5823517d904e633981df145e280c1a387d90f6616fc2508139145616e451290ad0a4e13da09cc833090e135208bc0b503be045c17a813904020a7c25d454d82b605841298cba897746fc8f084bb0f421e7c38f88f721f228ac0b08c45034632ea14fc13903be045c8df87a10f3e1c7c14f88f721f20d0431091bf0f421c7c87c879f11ee24640cd816112e508060ef820089ab16e451244bb97b6280c0d18bf485eb02d4282813903be186c08b8201237e47843d987a10f3e1eac22c871f0e061c54397829f05764c6c17a80eb09aa4d2c25d88ff12de15f40bc91cc89ab056c5098fd102c221b462244bb83362494513429f97b6280c0cd894c840328d4627819b12f904e60ef811717422e744fa8b8523c214e40d185b9106a2e6a05ac29f016a04e40fe84bb0fa208045bb8347237e1e7c8a5906111ee203225dcb9d097611ac92144bb973646fc3cf914b0c2a2e6429f87ff0b763d442df84bb150d08061a391bf0f3e452c3d0871f198617cc8308cb1197a14a42568200897711c441941398a0a02d614f80b511f207f443d91bf0f3e1c543d0861b0a5e15bc0bb91e10f6614e422c8bbb1196121427d854d05760bd43a484bb027225e44b889290b06135477f413985761c7c30d820d027232d45948583211e14243ba474992ee0834658454d929a2fe45f68bf10fda1d241598bf315fe2cbc09486b483fb077c4828cd0816b0a7c2a681fd102a23ec3ec8539119612ec64a91bf0f421c7c1a3861b016a1e5c7f38e93184a074c48a8229219923ee653861b12ee1e5c25d8b2c902b2fdc43d881483fb077c5fd8cad12fa21ec15d84bb166607f4086811519723304168886d0e16056c911454d853e077c2a68b6e90f70cfc15586c88a9b15345d0483591962e522a6c61511fa12ec576429f83be045c47c829f10f6153447d8835188e46fc3ec879f0a7e23dc62244219e7e108241ac2bb0a6605dc8a388351dfa1e840a881a90e1a1c7c595903d067204a47b448fb91f215340ef8117053e21ec47d895d041a13ec62148fb82ee23ec48cc7d9106a14e410688cb09f6325a47dc977041a23ea2a6c1df022e23e414f887b17ee20542a6894c902b478429c88cb102921ee0ef8c4f10f633240d4897c90f72fec4be82bb1dfa04f427d8cb8853f23e430d81df022e24643e8829f1246311c3ec863303d214e429f87a11886311438f852910f63952491c177124e248c652492782ee249615d861b228e1f642898efd106a1e8422c81510352083409c871f1a3a1dd481e4923835220d214fc7d103be045c47c891912460a7a41ac2bb228e1f642898efd0f421eac22c871f0e5e40f441a934a92471f6429c88cb0b290a7e6538c490ade25dc30d820d0fb2144c14f8459034a34747b7491983be2fec66891470f421c7c2dd85b921f22abc650815b12230cec487c09b0a6a064a482c5b319ad23e647c8b9c91fb2e5c3cb894091f316cc5cf48f7868e452c34291b70a7243e40ad8252906b033491747fd853a432c42546c98cea002a27bc3470c2a46fc8f087a10f3e14e438f87152636459c0ad851b09221cfc2c08583023a3a4c9488f4e86832a3465e4117822e2e1408b84f717b5045e08b834118222e821cbc39707a90abe15791aa83bf1ff43f386c90ffa18dc0ef866b066614542ca47fd8c6e077c33586c9213a28bc5fb87fd0d92077c30786370a5613ec8389237066a23e23ebc55b0fad1b2621b86c90807100c66746c9906a1b240ef88fd11ee24145ed8b11121304443f449058cd618dc3f38503003614542dc81a3193123f647b87e703be19ac31b82310a62165447bc83503363122364c8350d92066c62646c991fa1b2441a81df09f616cc5fc811d11ee32d247ec1df0a5619ac31b82310fce1b260ef84fb106a05dc36488f917ed1b260ef852b0cd618dc11886c8906b20d48e88a2e91f713ec65848f9999e28bc6588977165a23de30c906c91d30c1411348dd8a66183c8c248db91b6106c20b8ff291b7448c2128ff691a318dc84f40b186a602c444e48cfa29e4432466c3550fb51b6e19d86da918f1b0c6f048c5906202ec06b8de0916f19bc45b8378917b172c17248b7855e19bc45b44138ac6104a45bc29b11223e6a454c1d30b9b0a841dd4005800a17322a3c0050a8d179e00285e6896b001425a48a7800a2a02210c0050841043e002810e8033001400c46af800a1aba209c0050825229600292789147001473a48a1800a3f7a00ec0050039170e00285c2913f001489a407f800a01fa44ec00520c903f600280fc91230014707488b800a40ca440c0051c290b1600282c490ef00147cc4871800a3f823edc0050fb5078e00281e290bf00147404853800a385a422c00518e90a6e002829a8177001405d402d800a00b2421c005228920e610b85e087ff0eac4b643258aae43247e9851c83bf0ffc0ef83310a4e20d419287f58abe20e2192c1df066220d419287e70cd608d43fa432583be0cc441a866b064a08d43644835866207043fb458d866a14a42c690708b2b))) (q (ReplayFast.packedGroup 6 0x18bc3cf87690e2a140c2d98963190a31ac09e8585078e3bbc27186710b1216fc2e08539067e19a4645410b88420a4c2f48585021607b42998177128218bc3cf87150f4e1d143d0870d0d4a0f1c2d9880919e646c43f183a107ce140c2b781570ee520264998855160d1a962d986a488430a4c2f4810b03da1084094833922ae3f3428185b3118e1a941e3872706f51a962db8ac48bd30a4c08585b310190a4e08589410c5e265c3cf87151366348442a8c2e821702d40f6833b128218bc3cf860f021613dc4ee82930b0a17a41e38eef0d4a1704464896a8bd316cc6354293928218bc3cf8b1d12ca0a4c63644f7928218bc3cf87690e2a259c7e78c6f191a0f1c2c484e109c60cfc2f485391dde16fc3288c91115619a2085c1ed06762504317879f0c1e21444ee83230542042c2c2880909ee0f1c58585c10d4a24ec464c6370cd636ba352c7690e2a04f4270858909321a94718850290131e843868cf303a626e4281410b90122504317879f0e2a232442a810b161123262d98d1e915719b4281410b8f421c343cf8cf3021646c2428c1ed0676250431787a10e1a0a844ee8323023a33cc0e9876184c609ac3b090ca901316cc4d847e38f421c343cf8f311dd90a4e60d810b0b3507b60f683f103da0a4c74289410c5e1e8473c871f0b66066c2f5c91d10a225522cfc5b715310a4e0f68341128218bc149819b11550a4e3cf8715143e242c4048a5083db140c4ee82a11282045c0f682930b3e1f8c2da85eb0b6625122f5c671128241b48358b7d16e22dd42f584871bfe2c2a3f1c67115ea2bdc57985830b722c2c4ef8aee8b3f16cc4fd4293823a27f44a3906d16fd07b608b89dd06460a844a0862f0f3e1c5446488eb03da074c2d9895d160e2d3c58d8855126507b631787a10e3e07b42cd89a30b66255449c896283db18bc2da82a10f4e1de449a85850b3e07b411386c304ca08a43f191a70525167e33885a10b3e0f1c2df88f1166d26e6135837b0d86082249acb1d033624d2475c5b3120e293c50e885514192326338862f0f3e1c543d387790f421c3408e89db0b3627644dc88eb078e16e44c488c913bf121c6ff49dd8a0624c60f282a1066e09ac30786710a560dec838835b005e24c454d49db94d226cc3e5811c937329bc08889b893b329444cdc1111335274631c91ae80bf0cec02f47d78aae1f5a2d5c6710b55273e1998fd888ff034423f44dd8c3e13724ccc63f13311b5606386d4938f121c8b849bf83be33420a6c307029912a62548b54935f032492d49a9866640aa0b4c3e102d11b1e01a86c69347186c848499d819a4aaa4ccc6452495265e31a879f0e2a16ec4cb8aa6821700fc159810a932f247c5458ac710aa2a72411c9ab0b6615464cb8ae1104615424cbca1d120e06a452e498f9e46274a475c11114a2287c404c855141d1fb64a2811113f51cfe04988088d17005c04c805511d519560cd8a3a892726f4539819b19210b5e30582d7092504d632a840d026a1cfa255c3a9074e25fa171c60b095612a40f182e285cf0ce4173449396aa0b0c24983270589162609e912d0fd90bde297905101ee4432085c10b0e2a04f417b81b703e61bb433d858909361a2a4bdc2bb235125e632282628a271704289497182121d8a4b6d07d06f1257e22f846106b125764a987130f5618cc4acc61b0c2e2f224a9d32b19e62dea42ec85d16b9253e60f853b182d24a62d98928929b0cec04a8348929700540f08fca9287342c41d8a68916f198445b49418c2e2502109c213184d1abe05680af06c21aba1f8c3f1151216cc54543f18b6e0fc245ec2c31179250630c861b1771181e2918606809f013c13146078bf6181a49cc179212924c61188fdd282e00ba497c5311e8924b625285250a3e37143104929971a2f140d48944924f16dc08e49238a4630821a2c34512464782492c22d234d179608a85e49247451c3d5872f0a26116412d8fa68fbb186c15987dc911b0eec68346078c0e155c44682de9233156c05d491586ae174483147a38a5e19d48ca44b5896a14621b7c31f053a1e8a1b4c36906dd23f619c8e3088db14ac23681d491f70cf41bd404f809e099a245c48b090602ea47cd19d1fdd21ee56e85bd19ed20d651c85bd139d205655f85bd19b520362db8ad68ff716d44c347d18b7616cc56f479b923a16dc4d945a5a37e1eac39787a10e3e0d0c7f3934b184a1ecc0d585a50f351e5e291864c8eeb004c0504749894a13e239fc25308ca195224bc4970142443237fc76321fa094a32ac4a70a4a308407b851e8c43183c31c84a70c1917ce2378cf68ad7013413544938256124a2aac0bb231212340ea454d887615ac21f454b8c2a14fc7a844f78b662d3a26ac5b3133512ee15a81d324290d063e4834089431a048134493824a00b2203c31f05520dca1d5c5550a322d445dd84071add0d067c88aa485eb2c7c81242f38caa3c447d3429f890e0eec3fd874300ae4952106c0f7025d080604a83b683fb0e840849156827305445684117880602d605a88f903fa04e408b41bb8666145209cc1df237e1e843cf871f02721f441a387d921f214e447b816112e6083465784fb033a153209cd1bf0f3e280c3ec813911ee28aa09cc8ff041a13ec514411783fa23e408b80b50272080428291bf0f421c7c8b3931b02c2056c15d879f0e2a) (q (ReplayFast.packedGroup 6 0x1d1660e8d468b5316a484b470f9a0a0e946764707874e0ea466c45e98c7a18e401791790bd11bc61ef90d88d9f25cc4be853f12e9104679e802908211af626790808bef1af42fb83df07c644ca35ed1311f120f8489746658cca0f2233fc845038d199633281510cfd1a961f183e1221519fe8f78f188ccb055c0aa900707be402232cc0290771195644e896c8bef3e2c1ee8f8c8a2717dc7aa43c99e56144c1e48f2c8c3b14c422045f7a1ce0f8487545eb80aa0ee22c9d0d107c2434a02dc05b0b2517a62218ec08b4b00a400b812e8b433d2c7a683dd1e91164e7af8f5907ba3d6a02dc05b07c60f84878405b80b643ea2c4cf7107ba3dca289c3e307be42a227bc73d0e4a0f7439344e39a4634d42a28d5289c319d438341f3927e138490e8f82818706dc06181f2864b148c19244e1a2420f747be436181720d82263c5b315a5130e02a8785005204ba249c4c70c1910866d2917b11950f9e24387d703a90d1631582de85e7186478b42ed9a5a05e40ff42c3858608d2173c07900ea496413342b98c52426a15bcd6710a6468405d42358bfe44e42fb866483fb237c45741e18b0a00ea0d2cdd7107631c20ccc5b31e2905a62d987fa827f16cc49940b586b63a1a039c073027e2f2c1f88073027e2e3c4a38f0b054201cc09f80b503ca0eec79240b5816a006c039813f171e251c08e8169178e00340fe84fb1e52074c4418bb082d33be45d888c917ae16945bf413f827e01cc43e85b3128a066c4fd413f80e602d409f816907e219c427d861103ca029c15081990c720eec1ad904482d301cc494413f80e602d449484fb0b6606945d74113870205a2040d19d15cd01ce04080b5022608d4039813f0c3618bc3d5872f0f3e452c55b8671090e0bcc2498d910ab2235209fc081135601ce0408113027e08d40f083390c222adc0ac83d706b61af403941e1852616ec0f04293936606a46a0423582260d0209fc1130c36020431787ab0e5e1e8438f870d016a047415982cf027e08d4149870f12ae3db46074293923e3db4560423589f607846d0870f185d078656a81a9123d04fe08e8aa71b42321a089c61b010218bc3d5872f0f3e452c3d0871f016a006c08981e1027e18440f28dd1135619c411a83d7090e0bcc8b742359a32087c2dc819b1365087e32a898883e323e409741e1822602d400d82a10c36020431787ab0e5e1e8438f813f03ca0eec6e881e0827f02d400d861b010218bc3d0870d023a33cc0e981fc8227186c040862f0f421c0c4b3813f143e321c0f88c650226130c1d48c4a83e302044b3861b0c5e1e84386813f143e1f2c08e8931135504fe04080b5190e0a8400d8c8d027e07941dd8d56827f04740fe82b303a61962040c081027e16cc10f8340827f020409f81f10b660d042db8ad70a262b720f8cab702b319ac3e7413f8c3618bc3d0870d010207c42d985b71c223db448e4081810207942d98159228e1eac39787a10e3e02d400d82a11ba208d414982b7033604fa15bca670a2629b2149c3bb0b6a33dc2898cf0846b02d400d808103ca0a841358159228e1eac39787a10e3e37447ee86110b6607c425b86370cd6066445e828b08e644e42f041998c6e006c3088e310a0902062d98159228e1e8438681f1096e020443991b1052502062d980b5003607c415084b703fa074c60d8081053e14120acc1f10c3602d426985b312c618bc3d087a70f3e1ea4381877922961b3c15b8c850b0a0ae450e8113098608d46458f010b821874758859d05da11540ac819907be491a11ac1f10c3616cc31787a10e060adc15c8a1d12c6044c261924118e631241d28c550cd608d215cc1e50542223215bc61b0c5e1e8438689631eda2c6a0fec32303d907c60fe8eeb03fa07c415b85b305710b5e31b866b04610ae64c8819b14850ade0fe887483e307c419b81fd0c2221d42d989911a1206a468292390a26343a10fc5b71cce066c48e41fd83e20adc8a387a10e3e087c0fe80b4856f0d0410fc5b3043e24c42a8428b8b6a300a10fc5b30516186c31787ab0e5e1e8438f81e5066e087c30282431b5e3744335834518650a2e2d989310aa2225c0f282e7043e0b5c68341f183e23bac0f880b50682186c31787a10e3e07f62d984fb0bd6167c49281a915a507c630d862f0f421c340f885b3168a46c408488731cbe375a0f8c0b50c3618bc3d0870d064607c40fe85b305160a4e4f4819b12650a2e00d8cf303a607b20fec1f1016a07f42d9801b0646186c31787a10e3e0a840f6882703a608a460d9143160d07f62d987fb016a07c42d98323003607b40e98c1b035213ec5ac41f1816a006c30d862f0f421c3419181ed03a616cc4a98b1a83db0a843b041e1985e16e460340b5816a14020d2caf51df2251209fc5b312a9042e30888fc816b02d40f6810b07ce0a4c0f083f10b0a0c8c4a0862f0c1e36cc0d28bd9027e3bbc5c685c10b722e4c0e08b86834b3f342d98bb7078e3a340538502827f090c2c285330f3e1da43d387790f421c34798939920e60ae415b8bd9078e2c2c8e485a109c207c437892f722fe4dcc382813f27d61a3c0d2828a83c30a4c08583e703da047443789410c5e1e8438687870cfe3a945e585b91752253415083bb03a6078416a8593108607f2149c10b05250f9e4ee83f085272f242d98bd0821702d44a0810b09ee) (ReplayFast.packedGroup 6 0xffe43d82bda37e1e7c8a5838b063616ec2dc83ff08d60aac339802301121d0418f8431092e0af451b44318c2a42d44c2906d18010ffe30a84e087170c6c01180891a2e008c8df879f0b7207b48a5867305562cec23584b086370224282423989560ffa044c0890636131c26184fb0b5e08e4218838b122e1ac483688348b5f0c7c15585ab86a60dca11cc2390112130c27d84c7071616ec270c5b9122e43044e444c38112131c18f831b0262138443983b3209a130c2d744e18112131c18d84c30471131e155831f0cea4334199922909c2252c43c44c391ea1fac40a423981120c7c18d874103db16ec2dc8a7a820313ec4a040898556008c33a856f06c62adc1218ed9219a0ccc42581ed0d8608e431b876503be04c41d984c30bae22dc4d4857f004e00ac0e786470112404c33281010105130e76c88330b56121444e90ae8473172c2df8bd3066618bc55687a10e3e1c3411480230f66130c26385b3184a45bc1bd823923622e0a2e5c333055616ac4a58675205116962e786750cc2384c05841c78b56071c24280b087cf2d148d88bae846b14b41f341cd839a08d22c4c60f1e850abe33982ae8ad7192c4cc4469a3f611a22aac0770aa9154e0118a5a8a9b462c88444c9819e45aa263c0231a2d130e4db8a6d16c61f2c5e744b59162065a1d5cdf711690b6e3f083350cde2eec24682da803f2a7400f8ade85ef1f8429783ab017505a617b8dd71df205a217bc9b31df2342a0d2d1bf0f421c7c25a846b034a28345568c24834b46fc3d0871f0e1a06940ff8e0702224d5a0d2c955033a309a09ac1a5128502762538135013a0bda25ac2cd10e622b4506883b181912c659c84978ffe38142a544398b7e23ca218ca7f0b7a2cf2210c7070e1d0fd613f8378873748841cd407b80ee01ec28e4357866a1db219bc88b09690c8624c9072863b1dd417143118a5e0cd424b42f7826a1d8a17acfed02960c3a172c55f10590b8e29782f7119d0b862918552845f0a7411742db890a195209ac26f02690b5e4d290928587047451d8ba90f96262215ecba51672268c4c14289851235da153d11722360f847bd427b8ce21e5a12ac6750f2d08ce1c981e4845b131c56a42058aee21dc1ab84328407052c18c41f788c2117c33441f18cbe198434641e5838636da0f1c6371da220420acc53507e9023602890468107340c35285888047008c04182bd04f60e8a041c08d02b2020a046c1e3057a09ec04641e38c6e020c308808d03ca0cdc33582d71fba0a8428a826b08e622f4218843922721d7a0c5c203054e45ca095c0a922e5027637f90f71245020e04e87c704f6020a092c3a70641042e42b8d52816708b46a740818962020204ec31d057a027404680b30436088416d82d7031609aa059c08d013a0b6c110821b063a0af431b8611021618a4059856b03e1042e280808d013a02ce18e82bd099a0b5a04ec21b063a0af4335808d066e3f7416182e4811b008c1d140839576008e011827b1019009612590208047203416087e317aa2adc041810b011a008c01280b30b1612843e0408d85c214c431682c10c2208cc0958125011a1f140fb809d00560ebc26484411b3639f42ef82050d2a0c4204ec02d03c607e4441408d84660494095808d0a620b8431682c117aa095401583af0992110c6cd809d040a0a9e805831084ab18b41608bd5005a0a9c0fc864504aa0c42119c4a905c5023629882e10c5a0b043088637122a19ac2b187cf10b6145444980bb0032122c21f8df5261e02341d7802d03c608ca085c80d01062adc3f185050c5a0b045ea8671090e0bd46d4810b10721c6c102831085eb204c29684870582184417a84c30b4a172c30e842085eb18b416086110e5a0b8c31f8e7d0a990b8e308872d1c7218fc42d81e281072adc40687e30a020b8428182f5010604ac261887d138d020e298880d0fc60b8424382f5055a020c3388bd51c720b8c1028839042e10bc2369299061e43d47338ed5068122366a88d4d05e6349217ac53105c20b04308862b20e20bd40fc84c9040a38e2264c6110256049426448838bbe089a156c2ad083921f604e80d508391e2e340802e85030a046bd42f58c5618dc3c5919d05e921ee55e887a90b31914a214851804a0ee482f461d96ce162c42c44c98c9618fc30e858b005a1834264905e8c3b0ebc1cd861d03ee37d2404c6190c2e347a3f1cbd5063a01ca3e7c5250fe91d1624391fe857b2f543f182bd17aa0d6c308880d10a2079419b82a104d61b0c36883d71a610af65ea80730e8a0af45ea807310a2079419b82a104d6202404d81a90f9d202603981a9101121465ea8850857b2f5415e4809834624322e9c80910fa06a4531441d8ba616aa0a1c41d02851d7e3af843a90fb25a44048a20857b01cc15e47fb8ff62432171d05f05c51f8e0398a7c87ff25bc1ff89768987133c26147c797aa1f8c03983370f8d0b8e17184d0845b30c41168ada8dff3cbc86d86fe8fc72f543f1885090eb30dc61f486f8b6635523e3cf7f0f8d205640a85b90b762ac242ad21304c50e9e1d388551a191f1e0398f848a431f1c2904855874a0ea467a43a7874e0ea466e485180e60e8a406cbd500e520260ce819b19011fee4d681a312d11e5e31c87968fc707940f647d781b209aa3e7c98b13691dce36083610ad213e23b0c5b31369))))) (q (q (q (ReplayFast.packedGroup 6 0x13c41e790e6850f1a5c05e92ab08ae114c873927721d107be0f790e708ae037486f80db1eaa035c7f28031017a0a1c3a892d724b6019c3ae82d98fe240b2143c1ef21ce115c06e90df01b63d5406b8fe5006202f40548e3f1c821d4491e92ab25ae33e4380925b00ce1d741b38287205a139c2798147218a133c0e188a305b2349a3cbc3b70f0a10541e2902c83df036c7aa80d71fca00c405e81ef0d3613c4876875d0fdd1dd67aa90eb0a260f8c340d16321c90d9e7aa875d02ae1b048164195832a08a446c4275867646fc1a187a10f561c7c397890f06ce0a0c0ad8275104d12761dd849d104d0a260a98288845f08bc3404765892a046444d472b9cbe04240ff870b0e1a1a14395882118491d7e1a1809b0ebe1cac386871f03fe22ec847475fa6960a0c48783bb02b620a2396c31f1cb91c8e4378d4a8e37031c5d145b190e60c742d847138aae19b42f882df0cce09fc43b886a8e1f008c08e47078a2e42e2205c17d0072039422b871d247a1b5c67c8167010a141c20a840a8dff0e0c20f84e51f020212365c4cf1a4d1ac649985b91255009626283b88007000c012434f802a4492175c2eb069d082e1118f870b32082c7aa46a5908a01d41a743cf9aba0f3c893859921c91a3e81f868e8bdb1c3438185ec85ff1c0c38681a4825704ac17f8cb08bdb0b442f68f0685ff077c65c8cb317e20bfc65b8695868616ec346c7b323c21a3c0668dd885ff2fc415a81df197232cc6218cb7022e18c47f385bb0f42074c554831f0e3e0ccc3dc82ff219904ae0118b2880230044095468785f20c8a176c7130e460bb20e5c9ef14ea28440e58a208627415c58842078bf6182410383128cff18340e18103114119962279296850f0334128840903360a1a32fd2f70d6d131e2638d26811b015c04646598cde0d5a32ac447082e1e42325d261248a136422a901f253901b601b806c8c8b004c32c461d815a35ca20ecaa5237a2b4a203c6431db90756203861d0a060d4418f82ab0cea0df4325841d03a9187618f8e428bab439c22a90ec895f12bc1cf84f908ca15a22e5d35b0ff9075605d84850cfe0752102c20510d516f604980de8497122c433843c8007000c1258251207114363f8850c8b5f139c67045a593aa0444490459180ba46740a5458984de12a22c1c533024e1b2c8ab45618b7e1672270d0d521ae0f842d044c7858236b471c44078baa0d4c20388908987014c0f544b18a8a41fa200c48d01221002102c62b040912ae008885084db01e4136438b804e0b1c0fc902486eb098c9ad8226863b007c039406fa78e01ba161c70d0e3e07c200fc023003d040625380978ac241a200fc17102020b0c00f809b066a19cc152884b0a2a4934188401f863a05c41618101066a025c91d801f0ce61abc28a917305560de434386fa812f049c04b431d858623440b8431184360dd216dc5f910d1007e2d9811d0b76007a161c50502e2040446584870fc20aac73186c9108a02441a741f183fe252484740aba6c602ac0c8416986220c748a74101858605c4468850502e20aac161864f0d92163419f81f1119213ec080862f0f421e7c38a800d05b60acc2dd8ab90b0616e40b4939885b716e4580892b13ee2cda006c5b3001907c615586c906aa1f841c581f105b50e2e29785a50f3a1402161c2c302e219cc1558ab708d636bc7fe802f06c24c849c842c38a0a2adc0b882a50d92416419a82e70d5e0d8410d82a50d92217c86642bb8b762a520b8c17100e5073e2c08b0a82e3008c2d981cf05860aec0b8860f0a62461408e8a730c1e46145eb82b31e5241ac4de41718c6a1e8415d811d0586073c1c5870d095605c499b91b089571c0c3868ed906660b0c5078a472656074c2c8873f231e104c528438b9a2620ec53942bb823a16ec4e98a9d15160aec30d906b123d00360068bd6839f16cc01184ab023a0e2c16181cf237e1e7c8a587a10e3e1c3433982a502e2424c60d81d3219a08a48b38c0f08d630a424b8c2282e319cc199883b176211ac28a8b7f02e22f02255c38b039e0b0c33a811d066646fc3d087030e1a193c24388330b7e1ecc19f837504364334a0784671b4a00bc1d08515210e2ec43e58994871727f40e7811d237e1e8438f8c1b03a643341149167141d073e01181ce843f16cc54e41cfa37e1e8438685b3023a16ec4c741cd80a62e2c0964089804607340448b3d0112073451c8c031212261a044c023039a16d461780891abe348453482b50c32474c08889b2826b1e84386871f05d902260118089026a07342da8a6909f6068c6a04135839a04d46af4089804602240e68b1b143a258c08887e917c907362dc80890b66087c62c41a582320b542c884c082d32ad424c8ab2811302240d2838b156e008c33790cd039a357c0b4846b159609040e785890a050af615e8b5887172adc0d28b490587008c31a87a10e1a16e4161431b94da2f3c30d82b320d626da15ec9a714ba1f2c5e241a5857a17cc18d82bd01120694676838b08d6339c1ffc53f1e1a06f423890b68717069415e8a39011233b40ce8916834b0e2c8df879f22964334114831b08d60aac3398089057a008c3a0831f07fe125c0d28b5287ff269c52e8b5913462f121c5c089057a16f441a8ad3033a2472161c5b305850af61c582bd07fe16e451f898d13462eb4218c31f0e81) (q (ReplayFast.packedGroup 6 0xf6c26984f127b6421205ec243048e094486e90352189021e1c6878480db031492b8084800f00040038f5500da42140a88793205901b60038f5500da021c875800100ca439487a84d30dd6087411190e70d86431486f8fe504a215b2043c06d000e3d5410e87c50d86088c862902d1fca437c060817f08121a8c37584db010d01b60038f55000201b405e40dd800202f687080bc81b3095c11d40bda6d640b400090b102f23aac36190c51fca030411190df08121a8c1a580878baa4aaa036c0071eaa00043c9400780c2055c3ae902d01ea0d2c003405d804604c2003c06105b217548738157205a1d7407a80c70296134c01186cb21ca207c01b874b1ab900061438001000e037487580bd010e0634872805d1eaa111403680370d2e1a6434e815d19f21b9c08190b101b21efc84681af1fca15bc06a8f4121be141c1b2816721c603ac20540d9831a439400380dd00ba11147aa806d0d421d6c34e86e7010e43ac05e80d91fca035486f80f91e8215bc23f81b321de0d941fe90e281f303647f28103216205e4816804d000203e40c690e500ba1114279800701ba3d5403686970e620a3487580a90a0e04ec8748395058a04b2081c18d21ca001c06e805d088a3d5403686970e620a3400090eb020605cc2f1811281b30634872800701ba01742228f5500da1a5c398828d000243ac0bd81ef216243a408181730a0e04ea02ec28d0002034c7f28457031a439406e90eb01a63f9421280d921be0a340008087000e1efc35186ad02ba1d6c5b290ef00ba05346e283fd210a1c64858405d81ba43ac0698fe5031a43943df86a90dce036486f828d0002021c30485ff017a38fc72090e306e60d9450c81ad00ba0bd4842813d13e50a360c690e5000e03748758177051a036406990df1fca10943df8f090d5a1d6c5b290ef05d6438c1b9836518810a3614690b102ee06348728001010e001c06e90eb017a3d54222806d006e1ef434b869d211a3f940ae86e701aa06bc86f856f06ca3d048718507029a059c0759084851b05dc0c690e5000e037487580bd051a3d54222806d0f7a4b5c7f284f3012223b48748447252d0a360bb818d21ca001c06e90eb017a036406990df1fca10943df83cf0d561ab4384875b16ca43bc175828d21c5063600080dd21d602f41b38f5501b2034c86f8fe50d36439c224847b076a0c54816818d00720f3ca1643b586ce3d540698fe508f603640438001000e131c0a69085076a23fa263d0df21c60dcc954447b800205dc22bc17b1b8a42c2205c14d210907be0bf81ee86cf018434d90e706ce035486f80dd21d61124222899d0d2e102a222c087000218242ff8e3f1c8201743ae41138a0e044a1e7c0010bfe182c0568e3f0486091c2224113827643a2043c113010e13a48734087879e43940698fe5007a0374875842509a62d6c39b92b319f2021a089c4d3079e439406e90eb1eaa13a4873803702250f3e06e90eb079e112434d90e6888b153486e440b9eaa001c9c343cf89a613a42769085076a439c00380bd24a50ed60008151205a0c5601180f90d9507be0f7902c810f034c7f283c5205a02f4042808702ee05ec28384452161000626390e709923f9400090e501ba43ac2248425000e037487580bd0145000622b84c91fca037487584c721ce0a1c05e80af0096000420a841b21d20e3c38383b52162133c816840b079e43ba000c4c91fca131c8738287000e0c540ef80dd21d6112400380bd1ec63e742b7850708f21d5c92892b319f2021c5af83c5000243a4816851703de059c858431589d613b418a811688af13247f280dd21d6131c87384491eaa115c20a828709923f9406e90eb083643a421290db21c90d9e7f28f55006203748758449000e02f41b385a705b21a9c372874d0eb211ec872868108f227b420a841b21623f6c874468181ba43ac2b78f410a0e109c043c0bd078a02145af808688f71124212847a89930a1c00380d31eaa0b649c384c70992439a2d3c4d309da1b5484244f381a63d548738007017a00dc03484c9a5ae037487580d521be11240b542d985b23d52263ce6b050d0e5e277839688af001c06e90eb017a3a5c5a14287850e43b21e7c415084a169c1c790e486cf018400380dd21d602a471f8e4125624b5c5a3875d02ae0d9c81680f50fe2134c31684e716b61cd4872837f00aa133c45384c6850f037487580070991021e81681ef21d1001e14380dd21d602bc1e780211d5a13a43ba8e5321da036406988db21be3f9404380070d450f3e14380af21de0f3c340444d82fe360470143cf879e43b406e90eb089a02f41f18f5501b2034c86f8fe5084a021c2b88f9e879f0374875844d050e02f434d919921ca43a41f184171eaa036406990df1fca4d7c043428781ba43ac05e851321ce0364069844907ba437c7f290e526be012c043841b21d20e3c3cb4087810e087486241ef82ee05ec85880f70bc5037606e85d721dd037606d8f5501ae3f9401880bd03de03748768287103e0f3c03482d98eba055c27682d8879f0a1c8738457017a493a143c0dd21da07bc87280db1eaa035c7f2803109d213cc1e990e908a6107c3ca90b1050e35da06ec1ef01ba437c2df80db1eaa035c7f28031017a11643a892b125ae0f3c40f925b09e7036c05783170eb90f3e7aa8b470eba055c81687f109a6) (ReplayFast.packedGroup 6 0x10b48758415001243941ee844911c101be00490e5000e021c87580cf0142118c23290e721da03141ee8571035e05dc12c8f5500de1ed2050c08721d60024872800f205a032c05084d309d213b4873908508920f746ae80dda302380a050c0610196003c0508f5504b2416c06e857504fa145c7ae40dd81423d5482d82590196003c147827d0a523b02050c08721d6112400490e5070202840658539019e003c816804107da001c1f78ddf0d2e49140ae8b5b0c4603742b7828f216203940bc878302ce1aec33b913f09320ad42c391a281bb001c04390eb0892032c007902d01ba42c428b8ec081bb05e438d40cb810e43ac067800921ca001c8768571018a06bc0bb82591eaa0f8c037878e818b1b8404280610dc2021405080070012439437292d707de3d5495890ed001e2d6c01e864b017b037484240a1801243941ee8060810f394c022408589a60024872924524c22d6c03390e680db1b0c7f2406187a6439a004c00f205a0dc47f2800900bb05fc01c400986e23f9400483d300c100e6875800f205a00e4000805d010e0214873806d00ca4392036c44900d90216062800f205a00e400384f1210a019c07186c519f22b3c3df8085023e439420a84b700962ed2043d0eb018a003c816803900fa021c87383d321d2106c22380850d461ab4398875b08fa028434d857121d902861e990e921d6001c872843d027639ac876853b1301021e875800f205a00e4224808721ca01b621283dd00d9021e05e805da1d6003c8168039000e3d5402e84270205017687580071eaa1ef487280c50a2601748748e9f0d4e49d47e68067801e40b400384d309e240bc842400980ba0024875806188520112004c009017a3d52004c0c500c2439c224800f205a00e41c784d3000e01a434b86a1248a1d6c1e5800900ce421427690ed001e40b40bf85710281019e003873b22fe1124889929d216243b49f0870680c311c400080650a2501768cc90ed18fa0f4c2698429085e43ac7f280c508960174278908480bb003c816800701c64ef202ac00f205a10b405f8fe50d4e1aa467c80c10d7e49d4373805d21620154375928d210a134c701405d8182003c816817f010e001c1c484b70a090156007902d00aa145c20c84d309da380c84240558baa48f2022d0e708b6000471f8e4100aa3d54851848f21da01747f280450142029c12c405580aa439c007902d000e018406380670d2e1a7437380cb02ee05fc7f290a1164e145c40f90ed0c96372c8424087800e15bc0d74067801e019c8164055a1ce003c8168007216203940bc80551eaa00cc06380f50dca1b8c96b925100d2059c043881e81eb439c02a8f55018e003c81690b102f2032e22d8007000206bc2b7848e80ab42c422d800f0002428c24790ed0af601547f28045070a027a05fc00f205a105421683c51fc9021e283915e80bb15bc22a800f205a001c060817f17450156007902d08aa15bc003817d01822e8a01ec4d309b243d4842403587de4f1c32a4031804604b2007c055001e021c872400f8002003c3c98f55006a3f9401880bf000e032c875857721da017487484510706107c07a90b1007a03e43a6403d81ee43a401e83f90a0e05ca07cd2d71aed03d60bd86fe80bb003c02a803d07a613ec02e40cb80aa00043c98f5501ea112c22390ed233243a201ac001001e00f43c98f55000e10ac06590c5006a03e48758577085a43b487480c708a2496a07cc00f000200f4215852d00aa11c407c84fb099e24f207cc00f000200f4215852d1e4e1e4c7aa8e4101f2439407a844b21da15e4118813081f301343d680548197003c000803d1e4e01543c98f551c7e3904130812f097e43b4875844b01ea4394267816280ab000400787931eaa15bc873805521d6144c22480cb01ea43942678113082a11e407c8758825f15d42bc8bc2822703d487280cb007a003c2b78007000237ac83a8fe5071e2d1c87486a108364b1a02ac11321ca00f45938fe5099e0154007857721da15ec00386bd041a04bc21490b101f643a40bd850b1205044e007857721da00043c98f55018e1754873800707be00dc0348697248a192c6ae908509a61fc207ac03d001e15bc00380f507de4f1c3c8403d9c8238fc007803d1fca00040268113007a3f9400781891c7e39041eb4113814e028201ec00f02ee15bc01e90e502263d5409e8141010e144a0a0c0bf000e30e45a3413d827a42c40c2800f1c7e390425f413d82263d5401880bf007a439403e800f0a5e05dc2b7800702b627b40c986e3067233e4042841509e9044e01e90e5017b0004032403d801e00043c9803d02ee15bc0038f550f7a43ac3ea85df017a437a081cb47017e3622037c0cf000e01ba07ccf55000e1eba07ac001082a10942158fe4801f141407a90eb01f203d487584cf21ca040c25b800700021e4c7aa803707de1a5c34c92610e66003c1d690e700120e0c87483d309a613c40a09084820700041f187931ea903e6267842321c903d6003800101ea133c07c8c15091e400c8768b2f0f8a207c28185630d9d03e607a800108b6123a07ac531082a12dc26790e50f8a3d540038e3f1c82031c07a881f08ba304c2eb90ef0a06134c274839721da116407c84f121623af484240f9830a371207ac0c7006e001c03486970d324984399800f075a439c1bf800908ba))) (q (ReplayFast.packedGroup 6 0x3be338874481cb02e44af40e388c211b2054c0a90d5d036606c8bf681bb035c45240d981ba26fc66788ad01b228bc088897681b326fc6678615022e18c43d0871f1fce074c0718c490fee19cc8668229184a0cfc06c40e3937e333c30a86310f561cbc3d0871f1fce074c1a188b326961a3c11482830dfa2aaa06ec0231659036618f9228813b14f4109406d8b263d1a003c02301ba21ac06c809d00da1fcc2ab863901c618ac1778205003a001c30380bb01b60394280860f094e094c59787630c4219fc34388e881cb21ac3f9862b000e081430382ef0aae19b406c809d0a4618e43fa82e1118a19242d740e390d602742ab8523052a2cbc6ed876281bb148c2ab82df0bfa14641a2886b01b2027414a88cb0d6903662ab852308b61184417409d8aae232c04e85230aae03ec43580dd05be118406c832481bb21ac2ab85230bfa1464011826f1add03662ab80070aa902763368523013a17f4864818505b5027643585230aae03ec00382df08c202742aa90c8813b19b42fa809d030a1db204ec86b05be11842ab88cb064901b6036848d10d501b607180230b1a027403680d901620372071c557119503766c8850080db03642ab882d0cda148c05c80af10d6116c24081f708c201b408240d98aae20b43f985230b1a0364011809d052903662918713230903560ea8c88819f1f644aa40cb8b66255a062c5bb0b66247a060c5b9130502fe361910c817b189c3b240a19fd605fc81d4087823a17045b54085947e278450288b31429020687a84db1b8501be06a904880db0d640b485fd05ed01a60ad8e4880cf12247844061829203fc04040558c1e0f5c24384fb1b4a271c1e986c309ed011648a866b09161782020c13f023900f677c8d0e807314d419d809b032a1b6a01ac02b002e07aa019c1612635003e1a187b2801314b42978088800f155c16f827f086500060038001007200cc8758045019e15c47f2803521ca002420a8deb02ee06bc372800f006601147f2803521ca002420a8051126d002601c803321d615c4067800921d21144447400f806601147f290e7001e1b0c289400f801243a41c392d7256200cc87580cf001e40b40038735007a40747aa4035806601147f2803921d615c400490e9000e00d4030403380de439400490e9001e40b40198fe5083e0f1467c8086806701bc01990e700d21b0c40f403380aa00cc25b800921d201bc8728383001e40b4020803908a2001c71f8e410142134c2788067210a45fc071871d0d0615f406390df1eaa0a640424069801e40b403790e500820024874800700da199495892d700d2429c01e8f54814321840149207097e13f2043c00921d200e4228806d24790156019800921d201bc87283830072003c81690b10a162cfc36c840f09ca107c1d28fe50d260182019c00f205a01bc8728041007200248748007006642c407281790a16021c08f403380de439400490e9001e40b40038e3f1c8200cc2b781431fca028406380cd1eaa437c02a84be8143001c007902d001243a403790e5006615bc0a18fe501424214361857b0ade003c816806f21ca010400490e90072114429c80071eaa1c6c94b817725ae22640348dbf0a32207c2598860814300cc2b7800f205a01bc8728041001243a401c8451000e038c09c93bd02ee134c26c90e710c200a40b6406d8182031c7f280618d863d5202ac2a1030e4c3a019c00f205a01bc8728041001243a401c8451000e00cc03080a1017a01547aa929725ae49d4034881f08ba019c1ec405580aa01b205ec0cd033e068463090de814300cc003806f00c2240202ac06f21ca0024874803908a2003c81680c1083e0152030d0e5001243a4007902d000e00043b1816f02e60f0c00980e1013e0182019c06f001e00cc050904f22ad028603790e5001243a400380a109061b0c7f2841f12fd028603780090002123c29a86c30881021e1788b3e807b00e4007803d09b202f2042c1b5042a43140dc80d921b901be07980339eaa031c007902d00660024874803908a2001c92d40619fca107c0774055a3ca48f201cd0ed1cd600e402a804500da144a02ec78d133a1c0202ad0ed001243a473590e7070e113c007902d000238fc720845f0aee123c20a85df0bae437c066923d11de4acc67c870907f60f143e98fe508e609743c6920f21c500e68768e6b21ce001c007902d00723d5401980c700d21a5c00490e9089e4aaa022c00f00ba40b201cc00100ca00248748e6b21ce0e1c22790e500aa0f340378039018e033486f85db041500e600490e91cd6439c2278387007243940308045247901be00490e91cd6439c22783870072439403080450eae43ac06790be80c3439400490e91cd6439c227800f205a001c2b7857721d6033c20b803508f23d543ab8cf9078a01b202ac039001243a473590e7070e113c39b92b10eb201142b7857721d6033c20b8478808b4acc00490e900020154875845f091e105402283f880ab4acc09d80458a0e077c2b340399cd6439c00490e9001e40b426984ed214e0374842400980c200247f2800f205a05fc01c8055008901860048fe5001e40b40bf803908b60304003800107a6134c2788067210a1b142268cf90ade02fc247400980de10b4875808721da15c422580cf082a0024042867880130024030408780124664873400980de) (q (ReplayFast.packedGroup 6 0x10c33e8793008e44448f8865d055d010e361804301e6019412f91f10fea012e003850280871b0c4e381d88007206c0018111161900be53889d524662842008c015043a1b0c00880af10960aac1b983610b9e104c0e38502802b0874155806f0026012c023801501721b0c00882ab0496212c41e80f9211202240174015843a1b0c42582ab00de005411f807100220844021808106a202ea040c281061d010e155804306e501be008916122e602bc1b980fd00870d4c94c402f8ff23a3a00dc0430a66006c017819080b700c402d402f809e00c4037802f06b501be037802f805e014a037c4cf09f6006c2998043094a160c037802f0252013c018860f022e01cc53e91151ef602041f183df2236445c07f8c1508ba13bc27487771e6e3772040c179086d01be8b980d3032500be0218533009e00c425284fb099e00bc08b807314fa02d2017c6390c0217e44e780bf00de1dcc017841102b21b04257406f8e4a1b4c31c8177077a13c4274918d0f121bbc3c08ddd221e305436c873d081e04ea021c2a10086060c00d826b024601bc13380830062013c08b81d31cca04a40ad8073045244e453e8087223d010e02180810052020e235914e810312948ab8081076e1294299801b002a025478990468103010c14e8043009e00c441383bb1bf60c42021c0311ba602040188073009e29f472f8031009e0d6c08b84a522ae05dc12183b70086012c7f885a901cd020603984a91a61013e018804f00e618dc00d866f0a2a0204044821b1cb90206018804f11ba01ca027c8c9094a18a4040866f0106183c0f18637003619bc28a808501160a740274085894a0a74132917d1e25020e04080830c6e006c33785150c52129430781e304362152041c741010313ec0a6406fa6ce09aa02dc0731a6100c6026803100b6014e3398dae806300c410d860f094a18b40298031009208cc02687c103860e746ee853303ca0e6400d821d18260212026c04d0131012631b8049041101365ea804d00b718ec396404d8062014c31684a50c1e1f04119867d094a1344321872c808708048ab40318036014c018862d094a183c150826304d61b0c02680430cd6078a026c63d0412134418f8371005e3ffc11740438c5a129430787c11da2162c00b83930952455c268809f0c86035c0374031809a014c31684a50c1e010c3e0805b006207242c5403180b6014c02187c10b160204018862d00a60c6402187c100b6006c252860f1da20f5413180b9099a05742b1835c810300c431680530632010c3e0908300b6006c252860f0e92133432683690cb6162c768808080b7014c02187c10062006c316860f00560e643a484cd0c9a016c841831906d2196c43c8081a69e25e202dc60f0086133400d864d26b60a844bc40438062006c0b184cf05d2134c37987250dde010c02d802b06fe411c99286d31dc203ac362867b036e06e437b935b0df1016e104863900b645ec14b802e80b718e431684a509f241048c6802f260a07d437d4031899e00c402d87430bbe0eea02dc01b0062049c0b180810442051c018812709e213b400d816301024c0c181824300b61c9c3a9802f0da21bec22a92af0f61016e17482431b5e1774198805b09c216841f186f08103006c15083748063020401881390a621a2a018c147006102062928d6480a7020427d84a500a6455c26886430e5a208a029c10905820b1c16480810106014c158808c80a714c482f8053034e00b409683951bb9023669886350f421c341688c2a81070374046831f0442089410d80f680b717dc041805b0d6e461c35940f785fa20fc29c862d094a0be417d80dd010213ec16082b10c0a006c30782631e1e02e430e891502de25c42b440dd81020b2416382c10c1214c482f8053034e00b4096839f122210140b3408d810213ec16482c705821824302862d0036129430782a1011a1b0c1ba86c300360b9c087839f010a187406e408d8542411c133821d1e1e1874042c1f30661020621882c10bb20b04164808500ea0a8427d808d058e00b436183af11161824158862d003605b4292892d026203dc2ae906f011e02040ad8539017607ec0b9821b12f208a469886350f421ea438f877b02f6036419782131e36300a0bdc5b30b72079c7038c06810f1c8c43a8863010d05ce18786e9044e0cfc0208817019505b600d8167013214cc0c8409989f6208a042c2c7011a0b0400d84cf208e0214254887120464572042c60f0c0a006c26584cf032e0b1c16482c102da411c32681d3056219ac33982a104ce08a4042821b0ff10236163801b0119014e00d84a501320c9c029904682df0ba40b9843702de05e662681a9198d05be31a91c502dd05ce02d85f70792020c3c693810e0a197c2d0416f85a22ccc18991e0809b013400d834882cf0b248a741638d861f5c8b94085839618d404287a10b721c3416789e882bb0dac103414d8ba61fea0a5c66f0552002a0a1cdc71b9219320a0c3a523c504fe6928c17068631aa09ec22103e504e60448d308263129c3b183710a3d04be77b9176822f008c19141138b7e221a082c4c10212017c0e991e68207158c48a80ba8197032c4aa41018c3218bc3d4877b1e6615042e388e10ae500961c8802481ff0cec7ec40fb8a4e040204bc527012d0126024818a81f30cd428840f780f60cda07ac33b056d) (ReplayFast.packedGroup 6 0x2074307861102a604cc6e640ff81ba47ac0688d7481fb482471940f98c1e1414280857707d503de06e8e731d421e646d540f38c1e13c428040e790762642072cde902aa35e206ec2230442191c3078d790bbe3a4405083e307c23a2474583b31ca6472c21f40d988a61f3206bcd6d1b0616646c940bd8c3e0d1c8d640a38b661c3a050c40301460364050831c81470364201831d03be008c31a87a10f3e1ea48a5877b0b2a10543f385b3198a335c08e80bd14620bfc6548031025615045b48573219e068405140bd8046047420a86350f421c0c386878701360cec06b8ca90fd602f445c40d783be335c18e80310256040466940d38c2a1a52062c7eb11a602f625c8104816f0d0c0f840a1814210da058c0b103be0ea4011811d003a29c411b8c3a816300746884075834629c200ec01d00e902be429807f86763f5c2e1401d8046007472380719dd63be4062879a803b007404f405990ee20c200ec01d00ea016448a800d1b3e001c011833b05ce1f6a02cc0591026148202cc915001a367c00e888101762adc017c0070801007600e8eeb003a399c011801d1076391a00ec023005e204c00e402f80ea24540068d9f000e008c05d802f003b30ac04481d30c6a1e8438680d2801b18ac03a872300e20164003862919fe01fc30985f10c9e02bc00e80b112a2046c08c80b71136003205bcbcd1a4602f469a40b18c5601d41d1401d80ea0072057c62b00ea34c203fc8c10c5601d6005807280e316042c28d4e80b318a427e401d80461f92005c00b156e0164058801d0016018407987c301ba122c4488e6280c30cd48cd809111620592005c00b003a03cc00f80b100b219bc03f806100e203941aa8075017602bc432407188e2008c0fb86670a72159400d922b00e1018605880f3003a008c309862f0f3e1da438a87a10c5201fc0058471003e0cd402c866f00c2074c14e80b701ae2f144d3821313ee346a06bc71f1ea2253c06b8fe918490186317879f0ed21e8438680611ea2253c99580d795ea2d4c5a78f530d6102be1aa80e524923f5444e407f816214d404d805900ed01c64008d2b19da269c6a085e51009002e03880b10cde0a740054071816201d403880af112220ca03dcb7b160e307c60689550c36230a03bc335096a443203ac33500ee01d48a0819280e302c419a866f00fe22741be808f01be0864432401d81620cd402c866f0fc200740388bbb0ab601fc466837880e302c4079801d0fc20164337857700e201ec33380e5113d01ee058866f0a5e0cd416d401d81620164073801d05c605a406b8bbb0cc2398a00ec52f0fc219bc364807b0ab60072073c0b100b219bc07380f70cd2156c03d40f78fc20d5443b82e31776024448c40e78cde0cd407387e110ee2eec2ad8661029602ea079c0b1066a1b7a073c27307e902c602c802301620c7c10d801f0112256431787a10e3e1c0c0738af516a627a40209241168a183c2989185160e29fc0b0897b0239039e00f89590c5e1e84386808901ce03ae4aa8b7b0f962832073c71f0e1a007c011805903fe16c43078531230a039c0888e6681cf2514483899f123a05844bd89b28163008c15580030b56008c02080cb056a016400f8959120e267c0b0862f0f421c7c195833f06e5016602c855f009501ee19a800b06ee08ac14d405980b201ec416801f016203ac0ad80971032039a075c0b100b201ec416801f01d617c432c809681d702c402c807b105a007c3378667116a025c2e788190a520cfc00f889d011e36740848e3716f6186c15986310f421c3440182d2812f02240e98c1b03322f2a03dc66f0a4e461403d809681630164416801f0cde008c42780b10a4e461404bc5f50be2025c28d8667116a22741518e6d093a202a058c82d003e008c6af4059956e20b401180b100b2025c29483350f8619bc72383f105b6166c44f81090122065a073c5290cde146c1d5851d0bfa12cc2338667081a466c44e40b1956e19bc07580e70b7e19a433182af0bfa025c05840eb804620b41298e4707e2399c16b8eea81cf149c416801f0046056c6e580e70c5220aa073c9590c5e1e8438f8e4707e2306c15980d901ce16dc126832f185d039e56c8ac505e62b5a069d32b05aa063c2da80d281bb02e41aa85d10b2d034e5fe883b1409012630280491c4902fe33d86cc8143008c0f383310142076c01180bf0e9e034c06dc31f0005034e44385b30b7e2fe40078c4a817f077c48240a18046028405ac7a10c69028638681e70b664cac5fc409f8a0600c4282409d919621144784099815e47b42f44093823209e4169408d83be0192045c2b51129021e0f38b52810b2b24041c5b71a65020661185b517fd01c605680af0fb501960328d3680df04542f640658b6634fa030c09d10010076334801d0afd011e6d180db2581010e6a980071a8500d604d9050805f1234049812e802b1d844dd4013821200e2008c3bf0b91000e0018209055619cc344883d1cba0dcc19a8011069e15ac33e84c3044e041c18583050925004610486e900220c24183830d044e164401a84e703c900460a7814900c2009c0098fe309fd000e1558673043a1b0c425801500221a2441e840706e618fc19a833f241e010c044802f008e02843fc80031506056c54f85a51c6d011e33e87930f8a011c88891f10cba1782021c3350c7e)))) (q (q (ReplayFast.packedGroup 6 0x1740148b53162e09d47cb406ba37e1eac397879f229622cc912934b001e033422c930080bb22fc0058065004601745a98c1f00d600e645f80291a6646fc4568fe70f4204240e9871f00723bea035c05d1592020c02ec8bf0b76017400f831f0046000c48d405d814622fc005806500ba074c7f385b31845017614e802907760d32028c4a30d0500de1269166805300a40288014805300a402e8051018100a602e80370c6a01ac2dd87ab005201444b089031236032c176823500c9021e3d5872f0f421c7c9a592631ff101ae0118051008101764cf80518142014401b805d033631e202ec0290ade09c4028805d022200dc96d819b17c101760288023006e066c58b405180a2293452c8a550052294c2dd85b9039e27340898a3680a3014427d802880a3296401189e500a21fac5204029805200dc63b85b318e500a63d28029184616cc60f4029804600a40d189e4805300a40e9808b03462962014c8bf0112068c5298029003a034c0324029805218d43cf914b100e294c2dd89cd00620a8452686f500ca02340228a55008f16fc0e74029806e00a40b88bbe806f01ac02e80370016019460f8a53008e22b2035c05d006e002c03286150b66295c611906d13410176011808680a3044408a8a40806f00dc01180db002900de01b88bf001605c40328bbf14a61854159906b133d011e088899e806f008c5ab817116a500ae23782cb19ed00a617480728043008c5b140178042005c014821d044a48041088e99000213c401585991d1500a6014802101ba190407c85e0805300a430784e90a0100a600b80292402011c1f5402b802e03743618e231cd200040618da68053008406e86410bc100860108225002d008626b85d70c8e19040108e8b1cd615fa010c0dd014239a474880d10ade183c22483dd1d120ecc20a802b08f9005e01080170c1e00a46c180a1006e35fc1ee805d1b1500de30783b3004203743208037086a014472785e11b160ee407f91dd1ad2361c22380dd1aea01ac1f28d7124064a12035c01701ba192439f854704c500de010860f0766105406e8d751ab604848ee8d6880430084014c0170c1e00a4274857709f900a600b80dd0c8201ac2f040218142005c29c860f004200a41f183df074e3b1c2bb922b084100a6050860f076600a2010c0a1002e03743078415004200dc1f183df1d8e39cc2bb85d709fa3b3c2768df3015638b40908dab085a3b0c229925e81570f7c10d8e8a806f02843078029802e01740144021802e183c010803700bb15dc28240378c1e141406e86410bc2183c32384ab0142005c01b8ec3071e393c2f58f0301be36ac6e780fd108a05fc07b40378ade3b1c06e8e73019210542239175005726743aa40218c1e191432384ab0142005c06e864107c2135c24388f100421f7c769802b089e0174719803702aa4dac6fc405d8056037473d80170c2242ec2de805d108a3a9a01bc0dd1cf647ac00b919100ba1a7c7538709108a09fc94285bd04763982010c0dd1cf6005c307838f1c9e17ac7818db101be3754719884502ae05fc3638ea6802f183c010801702020eca010c01701ca035c01080d909ae00dc05083df0c1e121c1d38105090a15bc30885d7020e031c0ab821b011205dc0d880ab01e60f5446b8dba8157191c3248df301563a82063c0a10c1e0e9c2b783df0c22031c76784590e36010411c80e6820f175c09b815501f2031e01b80c708b211447298eda818f031c92d4105818e037473985d701e63a0c6f2845924b9036630780d90203121c28240d98c1e14142b780d90202114463e8eb2820315bc06c80f31bde055406e8e6f0192473c10d8e2881b3037473780c91d5e175c22a8ebf0d721ca407c86470c92183c308850109a6153c3288e9d26c60c0405585b11b99035e0508021002e183c06c8dfd01e6141406b8eca81b3055406e8e7f0bae3b9406480a101b23aec01b83df24b63b2c2298e531dad036630783b3085210d476b80d91b6903960728021002e183c05084d7090e12141d98e8907be0c5c74540e5802e008408080371d2a175c74c845901ca03744d78e68820348041f5802101ba191c32486410c1e37a47348e8923960e341d98f031b4e17ac20a8e230286094414440d787be121c1d98eba8043183c2808021002e11c430783eb077a028426b8487076635fc09286350e8e0fa2010cd8f002e183c6bc850109a613c42828d8308aa03746ba860f090e0ecc6bf83810bae05ac95883d1041e035a00bc0212402005c6b184f11b06362c0808d7f07ba0282080c0211b16363c22580ff0c1e14141d9856f082a223a010d201002e037432085e10c1e47ac082810f01420f841f181070766008420a8ecb0a0a112c2b7810108f9043e2788ec701423b7c22a8e9101ba47ac30783df1d6e19140af81491c9a0ba494b92f70d6e086c719410789e200a2082cdf907d6028401083e31bdd04066ca8754802f005c90040299d5e3adc1f08d7e802f04dc1f58e530202005c06e8e7b1aea051473b40178c1e191c06e813707d6394c32085e1004210ec0808125003a404c1bf80170052134c05081051b16363c6c380ff082e112c94486b9111e103c1fc85bb0a7e33da082c60f0c220f8c76f8ed308a220740a981331ba9040606e86410bc204dc1f59013002e00a401084d31d6e35fc7378ebb0896) (q (ReplayFast.packedGroup 6 0xccc04640178192003406c83631aa630c408582b5002e348c271861f1326195c14187b70f761c3438f82ed26563fe453581d30452091437e8ada802f320c61880d90052005427d810d1a1900360068015002e29ac0cd8c88802f005c618402f8c56209448a8d9f005e02ea00bc0d700462d8415a80d5005200548d28d0d01a2140a006c3a31a9e2d245e6807b00462d8461882b5002e348c33580a1001a013c86682290186124439185851ed617bc39085391e760ca2006c00d0a4a14ac391802903c2350a027c33311c6013c05680b90436179a027c04f000e11ac27e404f91c649240278a6b054a0ccc133807d16922f34618802316c200a40b086911369013e152807e802f238c3148563082602b400b8c31009e018455d80af249203d2027c02316c229ac00b802911c6104c15a8161015615642db8adb0666013c03d8d0d0a6e024c0e9873e8157008c5b082b5002e00a441682b9179a1c8c19f86250b0a423c2db872115b61dac02784951a19005e2b18629004618dc06a84ad0abe0b94055901b002e3ae206cc0d514d6066c4da40d5874602cc6448639014e320a059c6390a520cd4046c67300e5010e4da8a6b011a010c61880290a5604440ff81610e161c440cd876f0d0a1b746448e07030213ec1278d2315b646d403d84e2808702342b789b514d604444718043186207fc38588f7179a066c27d80d4811b26d453581111a1a02cc31c8523186207fc7b2870b0e22348c34286dd10da066c0ad8c891c0e3824046824f15b502ce4da8029186234345358111097900e6644836f191219d419a852f00720b6c059831f0c0a03b472b40d78c6e029c7c240d180360e8a067c1191c6d03260118b6080274cac0ff81d30025005e00b839a818f005c2c840c5802e09ea061c01703c5030600b8950814f005c05340ab802e11a2054c01722b5025e00b8892811b005c420408b802e3b42042c01722a5020600b8bc280f7005c8c24073802e1932037c0170c19019600b8aa080bb06745354033806601ca01bc0171e26154a019c0a117aa01740198037003e002c0328bcf136e1f746874065803e1e6c30a801f001602043d0870d00de1ea43bd879f22961dc4032802911862ebc2cd810900f6022c402407b803e2ebc19a800b01021e8438f852f0322056c98d807a80df21cc3f583e680cb005c005801f01021e840378baf0ce6166c1ab85b0806f007c0058033006e2b7400f800b012d00de04280650052007c019805d237e1e843cf870d0e3e1da41f88cf309f600dc57c8545019d00de5628037182d021601983f10142007c02e803300ca00a4042800b01021ea43bd879f22961e843b8808d01163bd204bc5b71aa1022e29f87d9011502363868cf30e3e351456980370425022e29f87ff0a963c6c867847722761c7420786d70d7638bc28785a3093e0fea042c00b003e02043d0870d03fe166c00f8b7a80cb007c02e800b01021e84386806503fe166c5bd40658016007c04080650f4102068df89ca80cb017400f800b0e1a28b418d80650f3e46fa032c0eb0fda23dc18d4039802e1e8a019c05d014200cc01c80650112074c005801f010202240e9801f237e1e8438680851b1a33cc5e28ba7175e11d4235854b0051021604481d3183627ea032c0390016007c019805d17aa0c6c8df80650f421c3415e406587fe00a4199846b0016007c4398d3d237e1e84386870307ce211c01480170c72149c713403980ba00cc14e80650776074c0428fe7042646fc3cf914b00710216005801f0103306c5e7406580ba00cc005801f01022f3c30d86330f421c0c67b80a1136e05040328d0e8103005c02e8033003e18543398357005218cc3cf914b0ed200e45e289a711862be4402801b1a35019600d8502806700cc03291bf0f4214bc199805d003e0a74364833f0f660b0c61785c1185900d600b8675006a456c986891080cb00cc00f800b002e35443f0867506660a9413d80a70e8242bc01480a906c202747608cf707e6089439c403380ba007c005831b002e0ccc02e806504aa00a404091bf0b361e84088871f0066032a040c01700ba0194199808104aa00a4296884123f6007c5bd8161220208947054081803e025a032c01f13f629a415991bf0f421e7c8a580170e3e18541998255141a00a44798c09068e459c2d6850880bb2f5400f805d124e29fa02ecbd50016007c5b1811d237e1e7c8a5805d1002005c15583330ce6002c5b184970b6a00a44e88b3c80bb2f54339800b003e2d8c57a82a51abe23c421c8b068073005c19a8673054a125c3b68029917e00a401c8065003a0174464808480bb00e445f802900ca00744648f78807302042db808b183e022c02e80390116008c5a9408b8b66020202eca9700ba2a8c45f86350f561cbc9a580cd001e02042e292888103020445f86350f561cbc3cf914b0f421c7c386805d005205dc63b8c23159a4d2c0079225050a1164011808b023a09149954083a6560ad404340819a6600a4040853300ba3c140118c7700520cec611875f023902060418081183e008c45f86350f421c0c386878700522c0c0628c0a81030204041c8bf0c6a1eac397879f22961e8438f870d005205dc046934b001e4894066828308b2022c11486fd03a64cac041408d80ba31da041c0230105022e1a18ff9065a0afc91f4083917e) (ReplayFast.packedGroup 6 0x18d201cc021003a001c01e402b805e008477c802b100900be2828041002e008c003802f00722642023c6150082090c34640458f421c34041404180e20082017c007004621cc3f580218046391c0178023000e00840228b1b0082357a022c0210046001c08e885d0666011419f821b0f710116010802f008a4334019831f0b9501160448023000e2c6c020c041090e00245834041800e008c0524021803a001c010402f8046001c017803b05420a7c6af403b8046391a017c023005e010401cc003063e00ca017c023000e2c1c00e80070042008c0038b1b0c2a008c4008007068607a43198d8500c61e843d585390a8600a40d5871f0e5e14a49a58b4f2512395412480688057001c0ba81a91321007e0038d0f02ea2d1400f8a4280231e7c8a587a10ee200442a2913f0b463ce200fc135181900660038d5f00563f9c1458c2e8027167c617400f902600ba004c671001d001e2dc8039002600240038019003e0cec00d803b18ba314462b91bf0f3e452c022837b18a615043298c58808b18e462c80290a8a194a01dc03500a5007e00385b30012006401c801318b211ac0118c07005205c431a87a10ee2002400c8031000e007c5a08b370962278201cc0130012001c00c802300162c4c464801f17b9004e00980070521007e0038089097618d2009c0a3056a001c0048019112a074c04488c9000e0b2c1b191bf0f561cbc3cf914b000e002400c805b048616cc6728c07244a4d2c2a4825a80130c740118009002618d43d081d30b661c3408e8ef9003d004e00481d3000e16e431a87a10e1a2cd49958bfc8013004c31a87a10e06007400380a1007200a47b38175001220142dc8cdf00c62ff2004c0130c6a1e8438180a1007200a47b38175003a008c00c800701120cec38f870d001216e459a8cdf016e2ff201cc019000e022419d80c5013d007e99580ca802710c400c40078142028c31a87a10e3e1c3400c80070b66007c0098c19003622a460783a923ed007e00f85b3000e028c166831d0c6a1e843868019141e29440ff80312679007e2d9801f0a4e18e4051831d0c6a1e843d58019007200c400e82ff0076344a01cc0a30b66001c31a87a10e1a30644cd81fe800f16cc00380a30c6a1e843868019008a1dfc0ff8038808b001c31a87a10e060284426801f01461c3400c8109008a4cac02740458212012c003831d0032074c02f80a10032203c53982a1008a011c537404b800e18d43d087030142213400f80a30e3e1c3400c8243009604242d9804f00264cac52381d700d611ac50f404f981e00e43b183a123ed012e00386350f42028c38680190efe07fc2d980399152283a003c6350f421c0c050884d003e149c31c80a30f56006400385b3007200ee60782ed009e05d201cc0a30b66007c31a87a10e1a006401c81ff019611ac0cd8be68073028c0038635003e16cc3d580190222032c176846b12cd001e00f803b0b6600e461e8be7000e068c109403b8b66134c00f804b014624244de40398a4e18e40278018803f028c31a87a10e1a1e7c014801f265600ec2c780388077028c18e86350f421c3400f871f0032004c38180a100523d9c028803b01460c7431a87a10e1a07fc088801900621352028c31d0c6a1e8438680a3003e1c7c00c80130e0602840148f6700a218d43d080a3003e00a438681ff02221c0c0508f6705b9014600c803b8b66291c0188a50803f006418e86350f4e007c018802901421de420a85b31112306430c8011054230f461a80450b020f1c2b0401f8c6a1e8438180a100523d9c2d98c0e801f18d43d5872f26963c4400740198032007c2d985bb00460c7c001891e8073186419040198046006402e85bb00a2006401c803b0b72018419e853100ca16ec03b89c501a6275a03bc0190c6a1e84386803b03fe01742dd81110346244a01dc01900ba16ec54781a3138500e600c86350f421c0c38685bb007200ec4e181a514ed00ee00c85bb0c6a1e8400e80390e1a00ec4eb907b150900ee00c805d0b7616cc01c803b00a329e40d189c08077006431a87a10e1a16ec15a932b05fe021c4e24019816a1c3431a80190b76008c3e485b31c8e2b940418a9c803320dc2dd821f063a2adc01785bb003a028425b80230c6a1e9c3bc879f016a1c3411685b30fa2391c30b8581056a4cac0ff81dd03ae41cc084849101d212a447388710076141c07d8019008a16fc585859d0782014201dc0a10c5618dc014803b158e040c2b18097012224ba02ec6350f560174011833d00ee030472385b30b760d047338ae505da2a7203bc0230b72018604481d30c6a1e8438685bb152607b202ec5bb045900463cf876922961e843b88f390a8a126426e91c9002244fa021c443261e07ca01cc175003a2b0c06982ba806b00d419a829d04d602540b18035066a0a74131863b04860d8c37d8379019a03c49824035843a0824188863d0c7218ec121836300ee0db4047809b0df64c1406686a50ea63ff490284510e71005e33a872d006a00cc698400d986200346a9805d002e010c01c8bcd068e3224297833501920ad4161871700c2343400a80bd09f6348a030c017008632240598029019230c408680148087017402180c880bb350c00a805d002e32241d180c9002a350c61882b5001a354c47180b300524694686801b1a46288c0ea8bcc809f))) (q (ReplayFast.packedGroup 5 0x22400f8487014214c4002800b1b4a0f4c021400b80160074000800901120ec42438671000a000c011930f22e6026419e8084801700740008023000a000c0054009800a0004001801d0046002410d821d0017082447d4009806600140008023039a0024011800521760b1c0e28057004a140c3168020801300740df8ab7000b0074019800b0c5618dc0008009011200ac150866b122a001429580810b86123410e80de8017000400c8009803a0004019804d0a06001c40488870b7e232c11a8539037a001c000802314da30cc5b1906d136d001600e80330002013428140018022002419d809b0002209c10b8268800300440048001000a002c2e6400580020074002800f04821314045400f803a00cc008800507620ebc03c88710012026c19d801b000207ec13b850d0631002600480030022007400283af017212841d880ad22e600cc0fd80010a66009401b8f1f004e007427d80090006004400283af0172128401981fb076200b44388001018e0c6413f80ee801300740198011000a0ec41d7802d10e2004c01380010c6a1e84386800f001207fc08484fb0062210c01d803900dd00ee01386710022007400283af000618fc463878b094208241108d7c807300740088005075e162a018c671071603bc1fb80588013004424380030046001c58d800916c500b601880268027001c00940278006001c01385b7000e0074281801b00061072013c293190d00060138011003a00cc3168005075e0d7c31586130bf617fc2fc83b105d202840bb84b71026029c1bd8671090e0ab48b9803901de21642f08839000208f414c806d099e07440db86b7109200b4376803f01c22b3c05f811f1196028431a879f0ed2000c003853906ba0a9c0a8813f0936137a01cc011000e00cc315862d014216fc4658539037a2232013c0330c5a140a002c01d002200140d381090036001c01d87e900250016281801d002200cc0508533006219c424389c71b4a01540338f1d0d8606241e98005027a455c04e802703f20b1c2fe82028063204c008c011003a18e455b802f8036029c28140118052007431a80030046001c55b8d5f003623242f980110b6a321c0228c2e802318d405080070022338a015c00703f90086037800b83a600cc001821b0091000e019800b00460c7c00180070f35007e27d801c8017002c0194019804602240e9801880170074018800b0046001c00f81d3004222144278fe711c9008600e803103a9007e14e826d03a900760178007003e258c00e89b712aa0d0c023401f8072008477c802b005e01040108007003e0cec2978c0d12b618d416187a0803f00bc011801d003e) (q (ReplayFast.packedGroup 4 0xd0c007800d0031003e00a8029000a0024003801700160d0c0098603001e13ec0084015800e005c00f80190336005200fc0130c7200bc001401d8b720002008c0210021004e0018007002e004c008801d0346006200ec01f0052001c00b8005001214a419d801d00161d7c3874013803e00a431c80a700161c3c0028009000e005c1a18019003e00a4009933705da033c3b3815b10da47340074021800e068c00b401f8e1e004c00582b5234a0052006c72b0e1d0006000800c802b000400a401d800234c200dc00119f500660008a70802f0004647401380023442008c0011a8d003e0008d288017000461d400980023562003c0010012001c5384009800200146ac8009001621fc6a38673014200a400180351b5e02a43be8d10800f000400580071a8d002e000800317aa047461d80090052005c538800b02220052005c161155a38da004c0010c72000c199867300e6149c69840078002067400a4005800200340038c8f0cde001431b80b100020e8c0dd8d30800f00040068ec90002001c6a38001046a34c2003c00100ea0016000800d0b762b8c0e08d3080070e8c000c0010006001c2a880010012022400e80050006008c00580ef001e3ffc47d400f803a0004004808900461624001800b01de038c0028c0511f5002e00e80010012) (ReplayFast.packedGroup 0 0xc2d980008007007400d8003000a001c00b80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41200 : (runProg 6 (evenMask 217) (s41200,get4 s41200 0) p41200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h15 h16 h23 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s41200 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,Z7041,(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R Z4966 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,(R Z5535 u93 93),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6232,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R Z4392 u93 93),Z7208,Z267⟩,⟨Z1177,(R Z5204 u117 117),Z1177,Z1177⟩,⟨Z2058,(R Z5636 u124 124),Z2058,Z2058⟩,⟨Z3322,Z6524,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R Z4741 u76 76),(R Z7644 u28 28),(R u65 Z428 65)⟩,⟨Z1373,(R Z5329 u93 93),Z1373,Z1373⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z5763 u115 115),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3545,Z6730,Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4850 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5429 u93 93) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6000,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R Z6842 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4206 u100 100),Z7083,(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4989 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u54 Z1934 54),(R (R Z5561 u93 93) u115 115),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3031 57),Z6360,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z296,(R Z4486 u100 100),Z7266,Z296⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5234 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2102 57),(R Z5662 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,Z6574,Z3359,Z3359⟩⟩,⟨⟨Z463,(R (R Z4782 u76 76) u124 124),(R Z7741 u28 28),Z463⟩,⟨(R u84 Z1431 84),(R Z5350 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2347,(R (R Z5803 u114 114) u117 117),Z2347,Z2347⟩,⟨Z3593,Z6750,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4879 u76 76) u117 117),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1712,(R Z5453 u100 100),Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z6052,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3859,Z6869,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u93 93),(R Z7118 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5013,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),(R Z5587 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3200 126),(R Z6412 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4608 u117 117),Z7377,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1265 121),(R Z5273 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5686 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3417,Z6628,Z3417,Z3417⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4801 u76 76) u100 100),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1554,Z5372,Z1554,Z1554⟩,⟨Z2407,(R (R Z5839 u114 114) u117 117),Z2407,Z2407⟩,⟨Z3653,Z6793,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5484 u117 117),Z1768,Z1768⟩,⟨Z2836,Z6120,Z2836,Z2836⟩,⟨(R Z3982 u76 76),Z6896,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4328,Z7149,Z141⟩,⟨Z1119,(R Z5038 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z5610,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3257,Z6474,Z3257,Z3257⟩⟩,⟨⟨Z387,(R (R Z4686 u114 114) u124 124),Z7581,Z387⟩,⟨Z1337,(R Z5306 u115 115),Z1337,Z1337⟩,⟨(R Z2213 u44 44),Z5717,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3469,Z6680,Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4830 u76 76),Z609,Z609⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5406 u114 114) u124 124),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2441,Z5960,Z2441,Z2441⟩,⟨Z3708,Z6815,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z891 84),Z4941,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R Z5513 u93 93),Z1825,Z1825⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6184,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R Z4024 u76 76),Z6925,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4094,Z7046,(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),(R Z4971 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1918 u117 117),(R Z5541 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z4408 u93 93) u117 117),Z7220,(R Z271 u5 5)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R Z5216 u114 114),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨Z2071,(R (R Z5641 u114 114) u124 124),Z2071,Z2071⟩,⟨Z3326,(R Z6538 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z440,(R (R Z4746 u76 76) u115 115),(R Z7689 u28 28),Z440⟩,⟨Z1384,(R (R Z5335 u93 93) u115 115),Z1384,Z1384⟩,⟨Z2308,(R (R Z5774 u114 114) u115 115),Z2308,Z2308⟩,⟨Z3550,Z6735,Z3550,Z3550⟩⟩,⟨⟨Z695,(R (R Z4855 u76 76) u117 117),Z695,Z695⟩,⟨(R u1 Z1674 1),Z5433,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2524 57),Z6008,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3786,Z6848,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4218,Z7095,(R u65 Z32 65)⟩,⟨Z1023,(R Z4993 u100 100),Z1023,Z1023⟩,⟨Z1951,(R (R Z5568 u93 93) u117 117),Z1951,Z1951⟩,⟨(R u121 Z3056 121),Z6370,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4510 u100 100),Z7273,(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R Z5249 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R (R Z5668 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6584,Z3376,Z3376⟩⟩,⟨⟨Z485,(R (R Z4787 u76 76) u100 100),(R Z7749 u28 28),Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5354 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R (R Z5812 u117 117) u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z6754 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4884 u76 76) u115 115),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1726,(R Z5460 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2726 54),Z6068,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3863,Z6882,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,Z7127,(R u65 Z64 65)⟩,⟨(R u54 Z1080 54),(R Z5019 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1984 7),(R (R Z5592 u100 100) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z6424,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4630 u115 115),Z7494,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5286 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z5692 u100 100),Z2171,Z2171⟩,⟨Z3427,Z6636,Z3427,Z3427⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4812 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5378 u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2418,(R (R (R Z5853 u114 114) u115 115) u117 117),Z2418,Z2418⟩,⟨Z3661,Z6798,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R (R Z5494 u114 114) u115 115),Z1779,Z1779⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6132 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨(R (R Z3994 u76 76) u93 93),Z6903,(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4342,Z7155,(R Z163 u3 3)⟩,⟨(R Z1127 u118 118),(R (R Z5043 u114 114) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z5616,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3261,(R Z6494 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z396 1),(R Z4706 u115 115),(R Z7591 u28 28),(R u1 Z396 1)⟩,⟨Z1341,(R Z5313 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2220 108),(R Z5728 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3488,Z6713,Z3488,Z3488⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z4836 u76 76) u124 124),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1633,(R Z5414 u117 117),Z1633,Z1633⟩,⟨(R Z2451 u79 79),Z5974,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3716,Z6822,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z904 84),(R Z4946 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5519 u93 93) u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2945 57),(R Z6194 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4036 u76 76) u117 117),Z6964,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4114 u124 124),Z7052,(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4977 u93 93) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1922 u117 117),(R Z5550 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6266,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z288,(R Z4422 u100 100),Z7240,Z288⟩,⟨(R u84 Z1209 84),(R (R Z5223 u93 93) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z5649 u117 117),Z2083,Z2083⟩,⟨Z3337,(R Z6550 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z452,(R Z4768 u76 76),Z7712,Z452⟩,⟨Z1389,(R Z5340 u100 100),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5784 u117 117) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3569,Z6739,Z3569,Z3569⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4862 u76 76) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5441 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2579 54),Z6020,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3824,Z6856,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,Z7100,(R u1 Z36 1)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z4998 u100 100) u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1959,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1959,Z1959⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6380,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4540 u117 117),(R Z7322 u28 28),(R u71 Z325 71)⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R (R Z5674 u100 100) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨(R Z489 u76 76),(R Z4792 u76 76),Z7771,(R Z489 u76 76)⟩,⟨(R u126 Z1539 126),(R (R Z5361 u100 100) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2391 126),Z5822,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z6759,Z3620,Z3620⟩⟩,⟨⟨(R u16 (R Z782 u15 15) 16),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u16 (R Z782 u15 15) 16),(R u16 (R Z782 u15 15) 16)⟩,⟨Z1756,(R Z5469 u117 117),Z1756,Z1756⟩,⟨Z2738,Z6082,Z2738,Z2738⟩,⟨Z3875,Z6888,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u115 115),(R Z7131 u28 28),(R u65 Z68 65)⟩,⟨Z1088,(R Z5025 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5599,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,Z6440,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R Z4644 u124 124),(R Z7524 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5291,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R (R Z5697 u100 100) u114 114),Z2187,Z2187⟩,⟨Z3441,Z6652,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4818 u76 76) u93 93),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1584,(R Z5386 u117 117),Z1584,Z1584⟩,⟨(R Z2427 u15 15),(R (R Z5859 u114 114) u117 117),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3668,Z6805,Z3668,Z3668⟩⟩,⟨⟨Z859,(R Z4932 u115 115),Z859,Z859⟩,⟨(R Z1791 u3 3),(R (R Z5499 u115 115) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u120 Z2860 120),Z6144,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4006 u76 76),Z6909,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4362 u124 124),Z7164,(R u84 Z179 84)⟩,⟨(R u71 Z1163 71),(R (R Z5052 u117 117) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6504,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4720 u117 117),Z7605,(R u1 Z404 1)⟩,⟨Z1361,Z5317,Z1361,Z1361⟩,⟨(R u108 Z2224 108),(R (R Z5738 u114 114) u115 115),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3503,Z6718,Z3503,Z3503⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4840 u76 76) u100 100),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1641,(R Z5420 u93 93),Z1641,Z1641⟩,⟨(R u16 Z2463 16),Z5982,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3735,Z6831,Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4951,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1876,(R (R Z5523 u93 93) u100 100),Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6204,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4054,(R Z6992 u28 28),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4192,(R Z7058 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),Z4982,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 Z1927 54),(R (R Z5555 u93 93) u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3021 57),Z6284,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R Z4462 u124 124),(R Z7249 u28 28),Z292⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5229 u93 93) u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),(R Z5656 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z6566 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z4774 u76 76),(R Z7735 u28 28),Z459⟩,⟨Z1393,Z5345,Z1393,Z1393⟩,⟨Z2342,Z5795,Z2342,Z2342⟩,⟨Z3575,Z6743,Z3575,Z3575⟩⟩,⟨⟨(R u16 Z769 16),(R Z4867 u76 76),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R u65 Z1701 65),(R Z5446 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6032,Z2632,Z2632⟩,⟨Z3837,Z6863,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4246 u124 124),Z7107,(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z5006 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,(R (R Z5580 u93 93) u115 115),Z1968,Z1968⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6400,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4586,Z7346,(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R Z5264 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,(R Z5679 u100 100),Z2145,Z2145⟩,⟨Z3390,Z6612,Z3390,Z3390⟩⟩,⟨⟨Z496,(R (R Z4797 u76 76) u124 124),Z7809,Z496⟩,⟨(R u126 Z1545 126),Z5365,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2401,(R (R Z5828 u115 115) u117 117),Z2401,Z2401⟩,⟨Z3645,(R Z6769 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4894 u76 76) u115 115) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5476 u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6100,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3883,Z6892,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u124 124),Z7140,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R Z5034 u124 124),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5604 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3246,Z6460,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z366 71),(R Z4654 u115 115),Z7547,(R u71 Z366 71)⟩,⟨Z1322,(R (R Z5299 u114 114) u117 117),Z1322,Z1322⟩,⟨Z2207,Z5710,Z2207,Z2207⟩,⟨Z3449,Z6664,Z3449,Z3449⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4824 u76 76) u93 93) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5397 u114 114),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2433,(R (R Z5871 u117 117) u124 124),Z2433,Z2433⟩,⟨Z3691,Z6810,Z3691,Z3691⟩⟩,⟨⟨Z881,Z4937,Z881,Z881⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5508 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6160,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4014 u76 76),Z6916,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4380 u93 93),Z7181,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5195,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R Z5630 u124 124),Z2052,Z2052⟩,⟨Z3318,Z6512,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4736 u76 76),Z7612,(R u65 Z421 65)⟩,⟨Z1368,(R Z5323 u117 117),Z1368,Z1368⟩,⟨Z2241,(R (R Z5743 u115 115) u117 117),Z2241,Z2241⟩,⟨Z3519,Z6723,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1656 u80 80),(R Z5424 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2486 108),(R Z5990 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3756,Z6838,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z945 84),Z4959,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1893 u5 5),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u121 Z2954 121),Z6214,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4064,Z7002,Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,Z7042,(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R (R Z4967 u93 93) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,(R (R Z5536 u93 93) u114 114),Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z6240,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z268 u5 5),(R Z4394 u93 93),Z7210,(R Z268 u5 5)⟩,⟨Z1182,(R Z5206 u124 124),Z1182,Z1182⟩,⟨(R u120 Z2059 120),Z5637,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3323,Z6530,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R Z4743 u76 76),(R Z7646 u28 28),(R u65 Z430 65)⟩,⟨Z1375,(R Z5332 u93 93),Z1375,Z1375⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z5766 u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3546,Z6731,Z3546,Z3546⟩⟩,⟨⟨Z683,(R Z4851 u76 76),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5430 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6002,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z6843 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4212,Z7084,(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4990,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u54 Z1936 54),(R (R Z5562 u93 93) u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3032 57),(R Z6362 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R (R Z4490 u100 100) u114 114),Z7267,Z297⟩,⟨Z1222,Z5239,Z1222,Z1222⟩,⟨Z2105,(R Z5664 u100 100),Z2105,Z2105⟩,⟨Z3372,Z6576,Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z4784 u76 76),(R Z7742 u28 28),Z473⟩,⟨(R (R Z1443 u76 76) u124 124),Z5351,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u126 Z2377 126),(R (R Z5805 u114 114) u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,Z6751,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4881 u76 76) u124 124),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1714,Z5455,Z1714,Z1714⟩,⟨(R u54 Z2722 54),Z6056,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3860,Z6871,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u100 100),Z7120,(R u1 Z45 1)⟩,⟨Z1076,(R Z5015 u114 114),Z1076,Z1076⟩,⟨(R Z1976 u118 118),(R Z5589 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4614 u124 124),Z7378,(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5276,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5687 u100 100) u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3422,Z6630,Z3422,Z3422⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4806 u76 76),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1557,Z5374,Z1557,Z1557⟩,⟨Z2409,(R (R Z5841 u114 114) u124 124),Z2409,Z2409⟩,⟨Z3654,Z6794,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z845 65),(R Z4923 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z5487,Z1770,Z1770⟩,⟨Z2837,Z6124,Z2837,Z2837⟩,⟨(R Z3984 u76 76),Z6898,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z156,Z4330,Z7151,Z156⟩,⟨(R Z1124 u118 118),(R Z5040 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R Z5611 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3258,Z6476,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4688 u114 114) u124 124),(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨Z1338,(R (R Z5308 u117 117) u124 124),Z1338,Z1338⟩,⟨(R Z2214 u44 44),(R Z5719 u114 114),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3470,Z6688,Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z4832 u76 76) u114 114),Z618,Z618⟩,⟨Z1606,(R Z5407 u114 114),Z1606,Z1606⟩,⟨Z2444,Z5962,Z2444,Z2444⟩,⟨Z3710,Z6818,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z892 84),Z4942,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,(R Z5514 u93 93),Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z6188,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4026 u76 76) u114 114),Z6926,(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4098 u114 114),Z7047,(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4972 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1919,(R Z5543 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z6256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z285,(R (R Z4414 u93 93) u124 124),Z7222,Z285⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R Z5218 u117 117),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u120 Z2072 120),(R Z5642 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3327,(R Z6542 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z443,(R (R Z4747 u76 76) u117 117),Z7705,Z443⟩,⟨Z1385,(R (R Z5336 u93 93) u117 117),Z1385,Z1385⟩,⟨Z2310,(R (R Z5775 u114 114) u117 117),Z2310,Z2310⟩,⟨Z3563,Z6736,Z3563,Z3563⟩⟩,⟨⟨Z696,(R (R Z4857 u76 76) u124 124),Z696,Z696⟩,⟨(R u1 Z1675 1),Z5435,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6010,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3789,Z6849,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,Z7096,(R u65 Z33 65)⟩,⟨Z1028,(R Z4994 u100 100),Z1028,Z1028⟩,⟨Z1952,(R Z5571 u93 93),Z1952,Z1952⟩,⟨(R u121 Z3057 121),Z6372,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4524,Z7275,(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5252 u100 100) u114 114),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),(R (R Z5670 u100 100) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z6592,Z3378,Z3378⟩⟩,⟨⟨Z486,(R Z4788 u76 76),(R Z7751 u28 28),Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5356 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z5817 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,Z6756,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4885 u76 76) u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1729,(R Z5462 u124 124),Z1729,Z1729⟩,⟨(R u54 Z2729 54),Z6074,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3864,Z6884,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4282,(R Z7128 u28 28),(R u65 Z65 65)⟩,⟨Z1082,Z5020,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),Z6428,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4632 u115 115),(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨(R Z1282 u93 93),(R Z5287 u115 115),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2173 108),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3428,Z6642,Z3428,Z3428⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4813 u76 76) u93 93),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5380 u124 124),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R Z2423 u15 15),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3663,Z6799,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u3 3),(R (R Z5495 u114 114) u117 117),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6136,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨(R (R Z3996 u76 76) u93 93),Z6904,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4350 u115 115),Z7157,(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1128 u118 118),(R (R Z5045 u114 114) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5619 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6496 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4714 u117 117) u124 124),(R Z7592 u28 28),(R u1 Z398 1)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨(R u108 Z2221 108),Z5731,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4837 u76 76),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1634,(R Z5417 u124 124),Z1634,Z1634⟩,⟨(R Z2452 u79 79),Z5976,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3719,Z6824,Z3719,Z3719⟩⟩,⟨⟨(R Z915 u114 114),(R Z4947 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5520 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2946 57),(R Z6196 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4042 u76 76) u124 124),(R Z6972 u28 28),(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u124 124),Z7054,(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z4979 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u117 117),(R Z5551 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6268,Z3018,Z3018⟩⟩,⟨⟨Z289,Z4426,Z7241,Z289⟩,⟨Z1210,(R Z5224 u93 93),Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R Z5652 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,(R Z6552 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z453,(R Z4771 u76 76),Z7713,Z453⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5785 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3570,Z6740,Z3570,Z3570⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4863 u76 76) u115 115),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1695 65),Z5442,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6026,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3830,Z6858,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4230 u114 114),Z7101,(R u1 Z37 1)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5000 u100 100) u124 124),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1961,(R (R Z5576 u93 93) u114 114),Z1961,Z1961⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6382,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,Z7324,(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z5259,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z5675 u100 100) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z6606,Z3385,Z3385⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4793 u76 76) u114 114),Z7777,(R Z490 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5362 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R (R Z5824 u114 114) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z6761,Z3633,Z3633⟩⟩,⟨⟨(R u16 (R Z783 u15 15) 16),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u16 (R Z783 u15 15) 16),(R u16 (R Z783 u15 15) 16)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5472,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6084,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3880,Z6889,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4298 u117 117),(R Z7132 u28 28),(R u65 Z69 65)⟩,⟨(R u54 Z1089 54),(R Z5030 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1993 7),Z5601,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6448,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4646,(R Z7526 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5292 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2189,(R (R (R Z5698 u100 100) u115 115) u117 117),Z2189,Z2189⟩,⟨Z3443,Z6654,Z3443,Z3443⟩⟩,⟨⟨Z548,(R (R Z4819 u76 76) u93 93),Z548,Z548⟩,⟨Z1586,(R Z5391 u114 114),Z1586,Z1586⟩,⟨Z2428,(R (R Z5862 u114 114) u124 124),Z2428,Z2428⟩,⟨Z3670,Z6807,Z3670,Z3670⟩⟩,⟨⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨(R Z1813 u100 100),(R Z5502 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2877 u115 115) u117 117),Z6148,(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩,⟨(R Z4008 u76 76),Z6910,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4364 u124 124),Z7166,(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1165 71),(R Z5053 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R Z5626 u114 114),Z2035,Z2035⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6506,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4732 u124 124),Z7607,(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),Z5318,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2225 108),(R (R Z5739 u114 114) u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3505,Z6719,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4841 u76 76) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1653 u80 80),(R Z5421 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5984,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3737,Z6832,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4953,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1879,(R (R Z5524 u93 93) u100 100),Z1879,Z1879⟩,⟨(R u121 Z2950 121),Z6206,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4056,(R Z6993 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4196,Z7059,(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4983,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1928,(R Z5558 u93 93),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6292,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,Z4466,(R Z7250 u28 28),Z293⟩,⟨(R u120 Z1217 120),(R (R Z5230 u93 93) u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2097 57),(R (R Z5657 u100 100) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R Z6568 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z460,(R Z4776 u76 76),(R Z7736 u28 28),Z460⟩,⟨Z1421,(R Z5346 u114 114),Z1421,Z1421⟩,⟨Z2344,(R Z5796 u114 114),Z2344,Z2344⟩,⟨Z3579,Z6745,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4872 u76 76) u117 117),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u65 Z1703 65),(R Z5447 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z6036,Z2633,Z2633⟩,⟨Z3840,Z6864,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4248 u124 124),(R Z7108 u28 28),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R Z5008 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1971 u118 118),(R (R (R Z5582 u93 93) u117 117) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3195 126),Z6404,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4590,(R Z7355 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),(R Z5266 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5680 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3412,Z6618,Z3412,Z3412⟩⟩,⟨⟨Z497,(R Z4798 u76 76),Z7824,Z497⟩,⟨(R u126 Z1546 126),Z5366,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,(R Z5831 u115 115),Z2402,Z2402⟩,⟨Z3647,Z6771,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5477 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6102,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3886,Z6893,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4310,Z7145,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5606 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3247,Z6464,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z367 71),(R Z4666 u124 124),Z7549,(R u71 Z367 71)⟩,⟨Z1326,(R (R Z5301 u114 114) u124 124),Z1326,Z1326⟩,⟨Z2209,(R Z5711 u114 114),Z2209,Z2209⟩,⟨Z3454,Z6670,Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4825 u76 76) u93 93),Z599,Z599⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5399 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3696,Z6811,Z3696,Z3696⟩⟩,⟨⟨Z882,(R Z4938 u93 93),Z882,Z882⟩,⟨(R Z1817 u115 115),(R (R Z5509 u93 93) u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u120 Z2914 120),Z6168,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4018 u76 76),Z6920,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u93 93),Z7183,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5197,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z5631,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3319,Z6514,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4737 u76 76) u93 93),Z7613,(R u65 Z422 65)⟩,⟨Z1369,Z5326,Z1369,Z1369⟩,⟨(R u108 Z2269 108),(R (R Z5748 u117 117) u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3521,Z6724,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1657 u80 80),(R (R Z5425 u93 93) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2491 108),(R Z5992 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3757,(R Z6839 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z948 84),(R Z4960 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1894 u5 5),(R (R Z5531 u93 93) u100 100),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2955 121),Z6216,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4068 u93 93),Z7009,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R Z7043 u28 28),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4968 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1902,(R (R Z5537 u93 93) u115 115),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6244,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z4400 u93 93) u114 114),(R Z7217 u28 28),(R Z269 u5 5)⟩,⟨Z1196,Z5207,Z1196,Z1196⟩,⟨(R u120 Z2064 120),(R (R Z5638 u114 114) u115 115),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3324,Z6532,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R Z4744 u76 76),Z7653,(R u65 Z431 65)⟩,⟨Z1378,(R Z5333 u93 93),Z1378,Z1378⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z5768 u114 114),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3547,Z6732,Z3547,Z3547⟩⟩,⟨⟨Z684,(R Z4852 u76 76),Z684,Z684⟩,⟨(R u1 Z1668 1),(R Z5431 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6004,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R Z6845 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4214,Z7088,(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4991 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,(R Z5565 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z6364 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4494 u100 100) u115 115),Z7269,(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),(R Z5241 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2112 121),(R Z5665 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z6580,Z3373,Z3373⟩⟩,⟨⟨Z476,(R (R Z4785 u76 76) u93 93),(R Z7743 u28 28),Z476⟩,⟨Z1458,(R Z5352 u100 100),Z1458,Z1458⟩,⟨(R u126 Z2380 126),(R Z5806 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3610,Z6752,Z3610,Z3610⟩⟩,⟨⟨(R u16 Z775 16),(R Z4882 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1723,Z5456,Z1723,Z1723⟩,⟨(R u54 Z2723 54),Z6060,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3861,Z6875,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,Z7122,(R u65 Z62 65)⟩,⟨Z1077,(R Z5016 u115 115),Z1077,Z1077⟩,⟨Z1977,(R Z5590 u100 100),Z1977,Z1977⟩,⟨(R u126 Z3203 126),Z6420,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4616 u124 124),(R Z7491 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5279 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),(R (R Z5689 u100 100) u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3424,Z6632,Z3424,Z3424⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4807 u76 76) u114 114),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1560,(R Z5376 u114 114),Z1560,Z1560⟩,⟨Z2413,(R Z5842 u114 114),Z2413,Z2413⟩,⟨Z3656,Z6795,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z5488 u114 114),Z1771,Z1771⟩,⟨Z2839,Z6128,Z2839,Z2839⟩,⟨(R Z3986 u76 76),Z6900,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨Z159,Z4338,Z7152,Z159⟩,⟨(R Z1125 u118 118),Z5041,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5613 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3259,Z6484,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z392 1),(R Z4692 u114 114),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨Z1339,(R Z5309 u117 117),Z1339,Z1339⟩,⟨(R u108 Z2217 108),(R Z5721 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3471,Z6706,Z3471,Z3471⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4833 u76 76) u115 115),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u16 Z1614 16),(R (R Z5408 u115 115) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2449 u79 79),Z5964,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3713,(R Z6819 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z901 84),Z4944,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5515 u93 93) u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2940 57),Z6190,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4030 u76 76) u115 115),(R Z6961 u28 28),(R (R Z4030 u76 76) u115 115),(R (R Z4030 u76 76) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4106 u117 117),Z7048,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1004 84),(R (R Z4973 u93 93) u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1920 u117 117),(R (R Z5545 u93 93) u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2964 121),Z6260,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z286,(R (R Z4416 u93 93) u124 124),Z7230,Z286⟩,⟨(R (R Z1206 u23 23) u56 56),Z5221,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u120 Z2076 120),(R (R Z5643 u115 115) u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3328,(R Z6544 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z446,(R (R Z4749 u76 76) u124 124),Z7707,Z446⟩,⟨Z1386,(R (R Z5338 u93 93) u124 124),Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5777 u114 114) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z6737,Z3564,Z3564⟩⟩,⟨⟨(R Z699 u80 80),(R Z4858 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5437 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2566 54),Z6012,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3821,Z6851,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R Z7097 u28 28),(R u65 Z34 65)⟩,⟨Z1032,(R Z4995 u100 100),Z1032,Z1032⟩,⟨Z1954,(R (R (R Z5572 u93 93) u114 114) u115 115),Z1954,Z1954⟩,⟨(R u121 Z3060 121),Z6374,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4526,Z7278,(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5254 u100 100) u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2121 121),(R Z5671 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3380,Z6600,Z3380,Z3380⟩⟩,⟨⟨(R Z487 u76 76),(R Z4789 u76 76),(R Z7753 u28 28),(R Z487 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5357 u100 100) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z5818 u115 115),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3616,Z6757,Z3616,Z3616⟩⟩,⟨⟨(R u16 (R Z779 u15 15) 16),(R (R Z4887 u76 76) u124 124),(R u16 (R Z779 u15 15) 16),(R u16 (R Z779 u15 15) 16)⟩,⟨Z1734,Z5463,Z1734,Z1734⟩,⟨Z2732,Z6076,Z2732,Z2732⟩,⟨Z3866,Z6885,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4286,(R Z7129 u28 28),(R u65 Z66 65)⟩,⟨(R u54 Z1083 54),Z5021,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1987 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6430,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4636 u117 117),Z7505,(R u16 (R u7 Z342 7) 16)⟩,⟨Z1288,(R Z5288 u117 117),Z1288,Z1288⟩,⟨(R u108 Z2175 108),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3430,Z6644,Z3430,Z3430⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5381,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R Z2425 u15 15),(R (R Z5856 u114 114) u115 115),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3665,Z6801,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u3 3),(R (R Z5497 u114 114) u124 124),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6138,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨(R Z3998 u76 76),Z6906,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4354 u117 117),Z7158,(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1158 71),(R Z5046 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5620 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3293 126),Z6500,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4716 u117 117) u124 124),(R Z7594 u28 28),(R u1 Z401 1)⟩,⟨Z1358,(R Z5315 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2222 108),(R Z5732 u114 114),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4838 u76 76) u100 100),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1637,(R Z5418 u93 93),Z1637,Z1637⟩,⟨(R Z2453 u79 79),Z5978,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3722,Z6826,Z3722,Z3722⟩⟩,⟨⟨Z917,(R Z4948 u117 117),Z917,Z917⟩,⟨Z1871,(R (R Z5521 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6200,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4044 u76 76) u124 124),Z6984,(R (R Z4044 u76 76) u124 124),(R (R Z4044 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,Z7056,(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),Z4980,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R Z5552 u93 93),Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z6272,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,Z4442,Z7243,Z290⟩,⟨(R u120 Z1212 120),(R Z5225 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5653 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z6558 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z456,(R (R Z4772 u76 76) u100 100),(R Z7733 u28 28),Z456⟩,⟨Z1391,Z5342,Z1391,Z1391⟩,⟨(R Z2321 u61 61),(R Z5791 u115 115),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3572,Z6741,Z3572,Z3572⟩⟩,⟨⟨Z703,(R (R Z4864 u76 76) u117 117),Z703,Z703⟩,⟨(R u65 Z1698 65),(R Z5443 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z6028,Z2626,Z2626⟩,⟨Z3833,Z6860,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4238 u117 117),Z7102,(R u1 Z38 1)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5001 u100 100),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1963,(R (R (R Z5577 u93 93) u115 115) u117 117),Z1963,Z1963⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6384,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4576 u117 117),Z7325,(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5260,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R (R Z5676 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z6608,Z3386,Z3386⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4794 u76 76) u115 115),Z7798,(R Z492 u76 76)⟩,⟨(R u126 Z1542 126),Z5363,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),(R (R Z5826 u114 114) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,Z6763,Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R (R Z4892 u76 76) u114 114) u124 124),Z811,Z811⟩,⟨(R Z1760 u100 100),Z5473,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6090,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3881,Z6890,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4300 u117 117),(R Z7136 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R Z5031 u115 115),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5602 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6452,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4648,Z7539,(R u71 Z363 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5294 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R (R (R Z5703 u100 100) u117 117) u124 124),Z2202,Z2202⟩,⟨Z3445,Z6656,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z551 16),(R (R (R Z4820 u76 76) u93 93) u114 114),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1588,(R Z5393 u117 117),Z1588,Z1588⟩,⟨Z2429,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2429,Z2429⟩,⟨Z3689,(R Z6808 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z869,(R Z4935 u124 124),Z869,Z869⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5504 u117 117) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6150,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R Z4010 u76 76),Z6912,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4366,(R Z7178 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5056 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R Z5627 u115 115),Z2041,Z2041⟩,⟨(R u126 Z3306 126),Z6508,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4734 u76 76),Z7609,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5321 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,(R (R Z5741 u114 114) u124 124),Z2226,Z2226⟩,⟨Z3506,Z6720,Z3506,Z3506⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4842 u76 76) u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1654,(R Z5422 u93 93),Z1654,Z1654⟩,⟨(R u108 Z2481 108),Z5986,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3752,Z6834,Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4954 u100 100),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1885,(R (R Z5525 u93 93) u100 100),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6208,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4058,(R Z6994 u28 28),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4198 u93 93),Z7061,(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4985 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u54 Z1930 54),(R Z5559 u93 93),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3029 57),Z6352,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R Z4474 u100 100),(R Z7252 u28 28),Z294⟩,⟨(R u84 Z1219 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R (R Z5659 u100 100) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z6570,Z3355,Z3355⟩⟩,⟨⟨Z461,(R (R Z4778 u76 76) u114 114),(R Z7738 u28 28),Z461⟩,⟨(R u84 Z1422 84),(R Z5347 u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2345,(R Z5798 u117 117),Z2345,Z2345⟩,⟨Z3589,Z6747,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z771 16),(R Z4876 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u65 Z1704 65),(R (R Z5448 u100 100) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),Z6040,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,Z6866,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4252,Z7110,(R u1 Z42 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5010 u124 124),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1973 u118 118),(R (R Z5583 u93 93) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3198 126),Z6408,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z334,Z4594,(R Z7356 u28 28),Z334⟩,⟨(R u57 Z1253 57),Z5267,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5681 u100 100) u114 114),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3413,Z6620,Z3413,Z3413⟩⟩,⟨⟨Z503,(R (R Z4799 u76 76) u93 93),Z503,Z503⟩,⟨(R Z1547 u93 93),(R Z5367 u114 114),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2403,(R (R Z5833 u117 117) u124 124),Z2403,Z2403⟩,⟨Z3649,Z6772,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4900 u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6104,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z3974 u76 76),Z6894,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u93 93),Z7146,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R Z5036 u114 114),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z5607,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3255,Z6468,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z370 71),Z4670,(R Z7568 u28 28),(R u71 Z370 71)⟩,⟨Z1328,(R Z5302 u114 114),Z1328,Z1328⟩,⟨(R Z2210 u44 44),(R Z5715 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3456,Z6672,Z3456,Z3456⟩⟩,⟨⟨Z605,(R (R Z4826 u76 76) u100 100),Z605,Z605⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R Z5403 u114 114) u115 115),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2438,Z5956,Z2438,Z2438⟩,⟨Z3703,Z6812,Z3703,Z3703⟩⟩,⟨⟨Z884,Z4939,Z884,Z884⟩,⟨Z1819,(R Z5510 u93 93),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6172,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨(R Z4020 u76 76),(R Z6922 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R Z4386 u93 93),Z7204,Z247⟩,⟨(R u71 Z1174 71),Z5198,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z5632 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3320,Z6516,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),(R Z4738 u76 76),Z7617,(R u65 Z424 65)⟩,⟨Z1370,(R Z5327 u93 93),Z1370,Z1370⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z5749 u117 117),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3524,Z6725,Z3524,Z3524⟩⟩,⟨⟨Z657,(R (R Z4848 u76 76) u100 100),Z657,Z657⟩,⟨(R Z1658 u80 80),(R (R Z5426 u93 93) u115 115),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2497 108),Z5996,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3759,(R Z6840 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R Z969 u115 115),(R Z4962 u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1895 u5 5),(R Z5532 u93 93),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z2956 121),Z6222,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4074 u100 100),Z7039,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4092,Z7045,(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z4969 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1908,(R (R Z5538 u93 93) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z6248,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z4402 u93 93) u115 115),Z7219,(R Z270 u5 5)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5210 u100 100),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u120 Z2070 120),(R (R Z5639 u114 114) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3325,(R Z6536 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z436,(R (R Z4745 u76 76) u114 114),(R Z7688 u28 28),Z436⟩,⟨Z1379,(R (R Z5334 u93 93) u114 114),Z1379,Z1379⟩,⟨Z2295,(R Z5770 u117 117),Z2295,Z2295⟩,⟨Z3548,Z6734,Z3548,Z3548⟩⟩,⟨⟨Z686,(R (R Z4853 u76 76) u114 114),Z686,Z686⟩,⟨(R u1 Z1672 1),Z5432,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6006,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3776,(R Z6847 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,Z7090,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z4992 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1940 54),(R (R Z5566 u93 93) u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3034 57),Z6368,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R (R Z4506 u100 100) u124 124),Z7271,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨(R u120 Z1224 120),(R Z5243 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),(R (R Z5666 u100 100) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z6582,Z3375,Z3375⟩⟩,⟨⟨Z484,(R Z4786 u76 76),(R Z7747 u28 28),Z484⟩,⟨Z1461,(R Z5353 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5810 u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3611,Z6753,Z3611,Z3611⟩⟩,⟨⟨(R u16 Z776 16),(R (R Z4883 u76 76) u114 114),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1724,(R Z5458 u114 114),Z1724,Z1724⟩,⟨(R u54 Z2725 54),(R Z6062 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3862,Z6877,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4276,Z7123,(R u65 Z63 65)⟩,⟨Z1079,(R Z5017 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5591 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z6422,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4618,Z7493,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1276 121),(R Z5281 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),(R (R Z5691 u100 100) u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3425,Z6634,Z3425,Z3425⟩⟩,⟨⟨Z535,(R (R Z4809 u76 76) u117 117),Z535,Z535⟩,⟨Z1566,(R Z5377 u115 115),Z1566,Z1566⟩,⟨Z2415,(R (R Z5848 u117 117) u124 124),Z2415,Z2415⟩,⟨Z3658,(R Z6796 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),(R Z4925 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z5490 u117 117),Z1773,Z1773⟩,⟨Z2842,(R Z6130 u28 28),Z2842,Z2842⟩,⟨(R Z3988 u76 76),Z6901,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4340,Z7153,(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1126 u118 118),(R (R Z5042 u114 114) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5615 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3260,Z6492,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4702 u115 115) u124 124),(R Z7590 u28 28),(R u1 Z395 1)⟩,⟨Z1340,(R Z5312 u124 124),Z1340,Z1340⟩,⟨(R u108 Z2219 108),(R Z5726 u114 114),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3472,Z6708,Z3472,Z3472⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4834 u76 76) u117 117),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5413 u117 117) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u79 79),Z5968,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3715,Z6821,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z902 84),Z4945,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5517 u93 93) u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2941 57),Z6192,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4034 u76 76) u117 117),Z6963,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4108 u117 117),Z7050,(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4975 u93 93) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1921 u117 117),(R (R Z5547 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R Z4418 u93 93),Z7231,Z287⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R Z5222 u93 93),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R Z2078 u100 100),(R (R Z5648 u117 117) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3333,(R Z6548 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z450,(R Z4750 u76 76),Z7709,Z450⟩,⟨Z1388,(R Z5339 u93 93),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5778 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,(R Z6738 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z700 u80 80),(R Z4860 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5439 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2567 54),Z6018,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3823,Z6853,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4226,Z7099,Z35⟩,⟨Z1041,(R (R Z4996 u100 100) u114 114),Z1041,Z1041⟩,⟨Z1957,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1957,Z1957⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6376,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4532 u114 114),Z7313,(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R Z5257 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),(R Z5672 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),(R Z4791 u76 76),Z7769,(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5359 u100 100) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z5819 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3619,Z6758,Z3619,Z3619⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z4888 u76 76),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1743,(R Z5467 u114 114),Z1743,Z1743⟩,⟨Z2735,Z6080,Z2735,Z2735⟩,⟨Z3868,Z6887,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4292 u114 114),(R Z7130 u28 28),(R u65 Z67 65)⟩,⟨(R u54 Z1086 54),(R Z5023 u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1990 7),(R Z5597 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,Z6432,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4642 u124 124),Z7515,(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5290 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3437,Z6650,Z3437,Z3437⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4816 u76 76) u93 93),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5384 u114 114),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R Z2426 u15 15),(R (R (R Z5858 u114 114) u117 117) u124 124),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3666,Z6803,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),(R Z4931 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u3 3),(R Z5498 u114 114),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u120 Z2859 120),Z6142,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z6907 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4356 u117 117),Z7162,(R (R Z166 u3 3) u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5047 u115 115) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z5621 u117 117),Z2024,Z2024⟩,⟨(R u126 Z3294 126),Z6502,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4718 u117 117),(R Z7596 u28 28),(R u1 Z402 1)⟩,⟨Z1360,Z5316,Z1360,Z1360⟩,⟨(R u108 Z2223 108),(R Z5736 u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3501,Z6717,Z3501,Z3501⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4839 u76 76) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1639,(R (R Z5419 u93 93) u100 100),Z1639,Z1639⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨Z3733,(R Z6829 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z932,(R Z4950 u124 124),Z932,Z932⟩,⟨Z1873,(R (R Z5522 u93 93) u100 100),Z1873,Z1873⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6202,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4046 u76 76),Z6985,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4190,Z7057,(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4981,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1925,(R (R Z5553 u93 93) u114 114),Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6276,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R Z4448 u114 114),(R Z7248 u28 28),Z291⟩,⟨(R u84 Z1213 84),(R Z5227 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2093 57),(R Z5654 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R Z6560 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z457,(R Z4773 u76 76),(R Z7734 u28 28),Z457⟩,⟨Z1392,Z5344,Z1392,Z1392⟩,⟨Z2336,(R Z5794 u124 124),Z2336,Z2336⟩,⟨Z3574,Z6742,Z3574,Z3574⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4866 u76 76) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5444 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,Z6030,Z2629,Z2629⟩,⟨Z3835,Z6862,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),Z7106,(R u1 Z39 1)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5004,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1965,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1965,Z1965⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6392,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u124 124),Z7336,(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5262 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R (R Z5678 u100 100) u124 124),Z2136,Z2136⟩,⟨Z3388,Z6610,Z3388,Z3388⟩⟩,⟨⟨Z493,(R (R Z4795 u76 76) u117 117),Z7800,Z493⟩,⟨(R u126 Z1544 126),Z5364,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2396,(R Z5827 u114 114),Z2396,Z2396⟩,⟨Z3644,Z6766,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4893 u76 76) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5475 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6092,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3882,(R Z6891 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u124 124),Z7138,(R u65 Z71 65)⟩,⟨Z1105,(R Z5032 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5603 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4650 u114 114),Z7541,(R u71 Z364 71)⟩,⟨Z1317,(R (R Z5298 u114 114) u115 115),Z1317,Z1317⟩,⟨Z2204,(R (R Z5704 u100 100) u117 117),Z2204,Z2204⟩,⟨Z3446,Z6662,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z557 16),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1597,(R Z5395 u124 124),Z1597,Z1597⟩,⟨Z2430,(R (R Z5868 u115 115) u124 124),Z2430,Z2430⟩,⟨Z3690,Z6809,Z3690,Z3690⟩⟩,⟨⟨Z873,Z4936,Z873,Z873⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5505 u117 117),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6152,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4012 u76 76),Z6914,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4374 u93 93) u100 100),Z7180,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5194 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,(R Z5628 u117 117),Z2048,Z2048⟩,⟨Z3317,Z6510,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4735 u76 76),Z7611,(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5322 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,(R Z5742 u114 114),Z2233,Z2233⟩,⟨Z3517,(R Z6721 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R (R Z4843 u76 76) u100 100) u114 114),Z652,Z652⟩,⟨(R Z1655 u80 80),(R Z5423 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2485 108),Z5988,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3754,Z6836,Z3754,Z3754⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4955,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1888,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6212,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4060,(R Z6995 u28 28),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4200 u93 93),Z7065,(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z4987 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R (R Z5560 u93 93) u114 114),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6356,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z295,(R Z4478 u100 100),Z7265,Z295⟩,⟨(R u84 Z1220 84),(R (R Z5233 u93 93) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),(R (R Z5661 u100 100) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩,⟨⟨Z462,(R (R Z4780 u76 76) u117 117),(R Z7740 u28 28),Z462⟩,⟨(R u84 Z1425 84),(R Z5348 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2346,(R (R Z5802 u114 114) u115 115),Z2346,Z2346⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4877 u76 76) u114 114),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1706,(R (R Z5450 u100 100) u117 117),Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z6048,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,Z6868,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4258 u93 93),Z7111,(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5011,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1974 u118 118),(R (R Z5586 u93 93) u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3199 126),(R Z6410 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u115 115),Z7370,(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R Z5271 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5683 u100 100) u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3415,Z6626,Z3415,Z3415⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4800 u76 76),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1553,(R Z5369 u117 117),Z1553,Z1553⟩,⟨Z2404,(R Z5834 u117 117),Z2404,Z2404⟩,⟨Z3651,Z6774,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4903 u76 76) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z5482 u114 114),Z1767,Z1767⟩,⟨Z2825,Z6116,Z2825,Z2825⟩,⟨(R Z3976 u76 76),Z6895,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4322 u100 100),Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5037 u115 115),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5609,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3256,Z6472,Z3256,Z3256⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4680 u114 114) u117 117),(R Z7578 u28 28),(R Z386 u80 80)⟩,⟨Z1336,(R (R Z5303 u115 115) u117 117),Z1336,Z1336⟩,⟨(R Z2212 u44 44),Z5716,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3458,Z6678,Z3458,Z3458⟩⟩,⟨⟨Z606,(R Z4828 u76 76),Z606,Z606⟩,⟨(R Z1604 u79 79),(R (R Z5404 u114 114) u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2439,Z5958,Z2439,Z2439⟩,⟨Z3707,Z6813,Z3707,Z3707⟩⟩,⟨⟨(R Z885 u20 20),(R Z4940 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z5511 u93 93),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6180,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z4022 u76 76),Z6923,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨Z265,(R Z4390 u93 93),Z7207,Z265⟩,⟨(R u71 Z1175 71),(R Z5202 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),(R Z5634 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3321,Z6522,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4739 u76 76) u100 100),(R Z7633 u28 28),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5328 u93 93) u100 100),Z1372,Z1372⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5759 u124 124),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3525,Z6726,Z3525,Z3525⟩⟩,⟨⟨(R u16 Z663 16),(R Z4849 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1659,(R (R Z5427 u93 93) u117 117),Z1659,Z1659⟩,⟨(R Z2504 u80 80),Z5998,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3760,(R Z6841 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u84 Z997 84),Z4965,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u5 5),(R Z5534 u93 93),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4078,Z7040,Z4078,Z4078⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41200 ok41200)
