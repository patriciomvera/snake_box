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
private def s13370 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 108864000327750) (lf 1106053) (lf 1106053)) (lf 119860593516738) (lf 3473785) (lf 98964100431924)) (node (lf 954862087049461892) (lf 1753300) (lf 9060532296) (lf 954868682172563520)) (node (lf 95119232770189) (lf 974931) (lf 117654858416152) (lf 1130512367248523272)) (node (lf 105565532897460) (lf 3178761) (lf 85769960849436) (lf 5534689829625983565832))) (node (node (node (lf 11074183301) (lf 891813891221798932) (lf 11074183301) (lf 11074183301)) (lf 14966972619) (lf 10469212184) (lf 864791192066850870)) (node (lf 86322065875085) (lf 14832803997) (lf 85768618082328) (lf 1144019866925072448)) (node (lf 20401618993) (lf 2007253) (lf 810733699665920028) (lf 138002266505238)) (node (lf 1432213954964701238) (lf 3260711) (lf 918828890037256236) (lf 882790198487318536))) (node (node (node (lf 918828891648401540) (lf 7231871356900223533078) (lf 918828891648401540) (lf 918828891648401540)) (lf 6107619411) (lf 810733703893778460) (lf 1144014369366818870)) (node (lf 11476983971) (lf 193520556818512) (lf 98962892029976) (lf 139646433263688)) (node (lf 12148170915) (lf 3080313) (lf 864776894657544220) (lf 138000521838640)) (node (lf 1153027620096901296) (lf 3350935) (lf 819754094939258932) (lf 882806691161735176))) (node (node (node (lf 10403111059) (lf 111063963222086) (lf 10403111059) (lf 10403111059)) (lf 14832804037) (lf 98965107064884) (lf 1144030862041055290)) (node (lf 819750800901554310) (lf 876645) (lf 139646432919576) (lf 1144034160576086106)) (node (lf 1499191) (lf 9445881521099734106334) (lf 85769960620060) (lf 138002266898502)) (node (lf 116561454579844) (lf 3162463) (lf 9371810779537410097204) (lf 8781650052977196253192)))) (node (node (node (node (lf 1204359) (lf 7674521155976508391444) (lf 1204359) (lf 1204359)) (lf 112713566560397) (lf 3219847) (lf 954863182198292534)) (node (lf 152837887819799) (lf 23220412498) (lf 123154362843232) (lf 981890279936835648)) (node (lf 846773498580123788) (lf 679987) (lf 123153356161048) (lf 1103503963624030216)) (node (lf 21072666674) (lf 3293449) (lf 1144000075715657756) (lf 7305577260705321746440))) (node (node (node (lf 1368199) (lf 7674701299961603538964) (lf 1368199) (lf 1368199)) (lf 53331750395977) (lf 9060286488) (lf 918834386655871030)) (node (lf 121506572181645) (lf 69825498701915) (lf 1144000075715018776) (lf 116554944118856)) (node (lf 11879686289) (lf 8121147479) (lf 8264952078723155656732) (lf 138000521707568)) (node (lf 105565935550638) (lf 3309873) (lf 963864885371519020) (lf 765702105733562376))) (node (node (node (lf 1433735) (lf 891813891356016662) (lf 1433735) (lf 1433735)) (lf 14295916691) (lf 85770967482396) (lf 954868679756480570)) (node (lf 15235113123) (lf 15101305041) (lf 100059450884120) (lf 112157031956556)) (node (lf 819754100241744018) (lf 2056413) (lf 1008892084880883740) (lf 138002669322320)) (node (lf 15235326147) (lf 3547567) (lf 864790088797077556) (lf 999900281473581064))) (node (node (node (lf 29139004497941) (lf 7674737338654227218470) (lf 29139004497941) (lf 29139004497941)) (lf 1761367) (lf 12214681654) (lf 7114358842)) (node (lf 1450149) (lf 827437) (lf 105560230330392) (lf 8053932132)) (node (lf 105015777091751) (lf 2105599) (lf 954848889755303964) (lf 666609719791747080)) (node (lf 117661100425350) (lf 3490145) (lf 8265060178308352278580) (lf 936830095749414932)))) (node (node (node (node (lf 1597587) (lf 7305649324896429572116) (lf 1597587) (lf 1597587)) (lf 121510062301325) (lf 3408255) (lf 100062403706934)) (node (lf 13745439023113) (lf 9224362949183415074970) (lf 868454) (lf 9371954901322555981888)) (node (lf 11745452199) (lf 2056439) (lf 7114375192) (lf 1103489670777962516)) (node (lf 12685058221) (lf 3227927) (lf 94564711350316) (lf 693636815114125320))) (node (node (node (lf 79174032212100) (lf 8191237155624174780436) (lf 79174032212100) (lf 79174032212100)) (lf 15101206733) (lf 119855827861528) (lf 963870382527004726)) (node (lf 6509797401) (lf 140202833862875) (lf 98959939239960) (lf 119853479051336)) (node (lf 11879686289) (lf 7986798647) (lf 810733702887145500) (lf 138001998102598)) (node (lf 139650796011694) (lf 3506485) (lf 94566053871660) (lf 7305658325498614562824))) (node (node (node (lf 9731940489) (lf 8781532967083465801750) (lf 9731940489) (lf 9731940489)) (lf 14698569923) (lf 963864887317676076) (lf 105561169854522)) (node (lf 12148056227) (lf 7181475939) (lf 100062672109592) (lf 112158239965260)) (node (lf 169328347742228) (lf 2007229) (lf 7822284264148849655836) (lf 1130534360165761072)) (node (lf 15235375299) (lf 3178833) (lf 864790089333997620) (lf 8191237149027105013768))) (node (node (node (lf 1243022086335823893) (lf 999903583229689918) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 12618104419007622332438) (lf 868410) (lf 105560230395968)) (node (lf 828759099600830600) (lf 17114718415) (lf 7114129432) (lf 1130485978969063432)) (node (lf 9076653869361651925158) (lf 2105537) (lf 963856089278496796) (lf 747674513084563464)) (node (lf 44535120437257) (lf 3285391) (lf 954862085102796852) (lf 111060741881878)))) (node (node (node (node (lf 10000343173) (lf 891806194640404500) (lf 10000343173) (lf 10000343173)) (lf 990904631520952460) (lf 14362402902) (lf 7822284278442500816950)) (node (lf 14631010459) (lf 15101305045) (lf 819740897712504856) (lf 1144019866924908608)) (node (lf 16040583343) (lf 2056371) (lf 774704904928591900) (lf 138000119021590)) (node (lf 35738356244535) (lf 3244321) (lf 94564711465004) (lf 7305586267904576503816))) (node (node (node (lf 112711552835717) (lf 8191291198819703324692) (lf 112711552835717) (lf 112711552835717)) (lf 1008921229322190992) (lf 9060532248) (lf 100062404050998)) (node (lf 158336117080088) (lf 140202699579599) (lf 954862082686615576) (lf 123153356161096)) (node (lf 3691421747) (lf 16577650871) (lf 8264961085922410414108) (lf 138000119152678)) (node (lf 106115691421881) (lf 3359035) (lf 7084369478396991160372) (lf 792727002032766984))) (node (node (node (lf 14026940553) (lf 882796796765044774) (lf 14026940553) (lf 14026940553)) (lf 1531270608053633044) (lf 98965106786356) (lf 1008918473160097850)) (node (lf 19730448423) (lf 1603336999258325028) (lf 123151745237016) (lf 1144030862041186388)) (node (lf 9002857885867424759956) (lf 1720444884563640414) (lf 864776898415689756) (lf 16845979832)) (node (lf 117111747289283) (lf 3490133) (lf 8265006135112823734324) (lf 8191246156226359771144))) (node (node (node (lf 117110136283269) (lf 7674737351848366751806) (lf 117110136283269) (lf 117110136283269)) (lf 14967038103) (lf 116557292929096) (lf 918839885153534016)) (node (lf 11678343330) (lf 1958097) (lf 116554944118808) (lf 138001058430984)) (node (lf 9076653868811560468630) (lf 3318163) (lf 1008892085552283676) (lf 891789701160681480)) (node (lf 120410282221763) (lf 3375481) (lf 1008905279289163828) (lf 108861987061830))))) (node (node (node (node (node (lf 1204357) (lf 891817189219811390) (lf 1204357) (lf 1204357)) (lf 1679437) (lf 3506553) (lf 1144013269855191092)) (node (lf 954862087519248516) (lf 1835222) (lf 9060679752) (lf 9371900858127027437632)) (node (lf 103915460059277) (lf 974899) (lf 119854821228568) (lf 138002266390536)) (node (lf 172627486793778) (lf 3211529) (lf 1144000075715608604) (lf 693635715602481160))) (node (node (node (lf 13221666949) (lf 111063023648788) (lf 13221666949) (lf 13221666949)) (lf 16040714443) (lf 98965106622488) (lf 9371810780636921724982)) (node (lf 103914386186389) (lf 14832738461) (lf 85768752300056) (lf 1008918473160097864)) (node (lf 11879702701) (lf 2007221) (lf 7527082315773431414812) (lf 1130517865746268182)) (node (lf 140200686117047) (lf 3309863) (lf 954857685714108460) (lf 891797397742075912))) (node (node (node (lf 1187975) (lf 882798995519864854) (lf 1187975) (lf 1187975)) (lf 14430150867) (lf 85770967253020) (lf 1144014369366933558)) (node (lf 12013854883) (lf 15101321437) (lf 98963160465432) (lf 8053932104)) (node (lf 12148170899) (lf 2089211) (lf 918820090991296540) (lf 138001461362750)) (node (lf 13356277955) (lf 3408193) (lf 819754095073476660) (lf 891813890416492552))) (node (node (node (lf 14161207443) (lf 936857584479633478) (lf 14161207443) (lf 14161207443)) (lf 14832803989) (lf 98965107179572) (lf 119853613269050)) (node (lf 1368229) (lf 876621) (lf 954868679756480536) (lf 123152416669792)) (node (lf 34638307581975) (lf 9445881521099734106302) (lf 918820093004709916) (lf 1103496271203270726)) (node (lf 56630687899719) (lf 3318163) (lf 98962757976116) (lf 882786900220870676)))) (node (node (node (node (lf 1335431) (lf 8191029990041315360788) (lf 1335431) (lf 1335431)) (lf 121509793849485) (lf 3416479) (lf 963870381587251254)) (node (lf 152837888065559) (lf 122610245001371) (lf 835684) (lf 9371927879724791709760)) (node (lf 846771849111306380) (lf 1666396739890462770) (lf 1144037459110920216) (lf 1130525561388253192)) (node (lf 12953559221) (lf 3195157) (lf 810742498040643628) (lf 909808497716264968))) (node (node (node (lf 1630343) (lf 7305793440084505690132) (lf 1630343) (lf 1630343)) (lf 184724396580940) (lf 112159246352408) (lf 9371864823832450269238)) (node (lf 8117414155484147122316) (lf 69825498701911) (lf 94564711235608) (lf 116555346772040)) (node (lf 1450157) (lf 8121147447) (lf 810733701544968220) (lf 16845832346)) (node (lf 139650863194294) (lf 3375413) (lf 1008900881645305900) (lf 7674584199774221926408))) (node (node (node (lf 1695879) (lf 7305793441184017317910) (lf 1695879) (lf 1695879)) (lf 14698602707) (lf 85770967531548) (lf 981890277923356730)) (node (lf 1351717) (lf 17248821457) (lf 864791188308672536) (lf 112157300392012)) (node (lf 169328347856932) (lf 2056381) (lf 85768618328092) (lf 138003608846430)) (node (lf 13624729795) (lf 3293511) (lf 98962757861428) (lf 1071957875511640072))) (node (node (node (lf 46731190542357) (lf 891817191233077310) (lf 46731190542357) (lf 46731190542357)) (lf 52232641372183) (lf 9060286522) (lf 139646433312826)) (node (lf 1515685) (lf 630829) (lf 105561169854488) (lf 137998105640968)) (node (lf 105015777091735) (lf 17249067233) (lf 954848890963263516) (lf 675616919046504456)) (node (lf 44535120453701) (lf 3514795) (lf 918833287144243252) (lf 747680010911137814)))) (node (node (node (node (lf 1597603) (lf 7674584206371291693076) (lf 1597603) (lf 1597603)) (lf 121509793800333) (lf 1105944) (lf 100062672142390)) (node (lf 1677910025) (lf 15101305051) (lf 17046683750) (lf 105559962189888)) (node (lf 12819226795) (lf 2023635) (lf 139646433312792) (lf 1103490770289606676)) (node (lf 12685058205) (lf 3277079) (lf 94565114003500) (lf 765694409152053256))) (node (node (node (lf 112709673787525) (lf 909835986312675348) (lf 112709673787525) (lf 112709673787525)) (lf 123709085556881) (lf 123154362794008) (lf 963870382661222454)) (node (lf 6510092317) (lf 140202833862871) (lf 864790088797028376) (lf 119853881704520)) (node (lf 1581233) (lf 7986667575) (lf 9371756723147742019612) (lf 16845979802)) (node (lf 1581121) (lf 3522869) (lf 1144008871808630828) (lf 909818393321062408))) (node (node (node (lf 11879456909) (lf 7674737329858134196246) (lf 11879456909) (lf 11879456909)) (lf 1744981) (lf 94567060504620) (lf 1144019866924613690)) (node (lf 12148121765) (lf 7181492323) (lf 1144014369366392856) (lf 1008922871475208276)) (node (lf 101716973740181) (lf 1810621) (lf 8043645193033766928412) (lf 138001461477438)) (node (lf 1613893) (lf 3375445) (lf 7527136372163099492404) (lf 8781532959386884407304))) (node (node (node (lf 1243039678521868309) (lf 891820490707484740) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 12618104422856248573974) (lf 105562176553024) (lf 105561169920064)) (node (lf 95669055742114) (lf 17114718383) (lf 8053653528) (lf 137999045165064)) (node (lf 9076653869361651925142) (lf 17248821441) (lf 981870488727535644) (lf 93467884716040)) (node (lf 1477224663142154308) (lf 3482023) (lf 963869283015376948) (lf 936831195261042710)))) (node (node (node (node (lf 13221568645) (lf 7674638249566820237332) (lf 13221568645) (lf 13221568645)) (lf 990906280989720716) (lf 15033491552) (lf 8043645207327418089526)) (node (lf 119857237680274) (lf 15101305037) (lf 85765799510040) (lf 105560230641728)) (node (lf 1450033) (lf 1859763) (lf 6715425576528734748700) (lf 1103489670912180246)) (node (lf 69823350956091) (lf 3277089) (lf 94565114118188) (lf 909809597227909128))) (node (node (node (lf 112711552966797) (lf 8781587009179482718228) (lf 112711552966797) (lf 112711552966797)) (lf 1728595) (lf 9060565016) (lf 100062672486454)) (node (lf 11476967587) (lf 1144037465621479630) (lf 981883680853491736) (lf 6845923400)) (node (lf 3959857203) (lf 25233924214) (lf 819740900799725596) (lf 1103490771497566246)) (node (lf 106115691389105) (lf 3391803) (lf 7527091336166825705524) (lf 882798994580340744))) (node (node (node (lf 10403094675) (lf 891803996019802150) (lf 10403094675) (lf 10403094675)) (lf 186922681532436) (lf 954862086109429812) (lf 112156897542202)) (node (lf 19730841639) (lf 61029808136231) (lf 6711361560) (lf 981902373356781654)) (node (lf 9002839869819446395028) (lf 1720444884563640382) (lf 9371810766343270563868) (lf 138004682702958)) (node (lf 117111747289221) (lf 3539285) (lf 864790091213045812) (lf 999910177078231048))) (node (node (node (lf 810733704834072708) (lf 7674737355146901635140) (lf 810733704834072708) (lf 810733704834072708)) (lf 9076798001593970114710) (lf 117656804573256) (lf 9371864829330008408128)) (node (lf 1417261) (lf 2105553) (lf 116555078336536) (lf 1130507969201946632)) (node (lf 12416639157) (lf 3449251) (lf 9371954881531346681884) (lf 936825697434468360)) (node (lf 981897982156300482) (lf 3408249) (lf 1008905279691817012) (lf 891803995080278054))))) (node (node (node (node (node (lf 1335429) (lf 828744804740546580) (lf 1335429) (lf 1335429)) (lf 114912724082885) (lf 3539321) (lf 864791188308705334)) (node (lf 47832447000599) (lf 1835220) (lf 139647037456456) (lf 963875880085143616)) (node (lf 846773498580123812) (lf 811091) (lf 123152013983768) (lf 1103496267042521096)) (node (lf 172627486793778) (lf 3227913) (lf 85769021341724) (lf 828743704423596040))) (node (node (node (lf 1122439) (lf 936849887495585812) (lf 1122439) (lf 1122439)) (lf 16040845519) (lf 9060171800) (lf 100062269603894)) (node (lf 103914386186381) (lf 1826911) (lf 85769020735512) (lf 112156897542216)) (node (lf 1450159) (lf 8523817079) (lf 7822230220953321111580) (lf 137999850618918)) (node (lf 140200686117039) (lf 3178801) (lf 954857686116761644) (lf 111061010284552))) (node (node (node (lf 1433745) (lf 855785094336987158) (lf 1433745) (lf 1433745)) (lf 14698586323) (lf 918820094950866972) (lf 105557948629050)) (node (lf 15235080355) (lf 15101321425) (lf 98964099989528) (lf 139646433312840)) (node (lf 12282388643) (lf 2056411) (lf 954848888547131420) (lf 138001998233670)) (node (lf 13624713411) (lf 3440961) (lf 819754095341912116) (lf 111063023550472))) (node (node (node (lf 12013756563) (lf 891813892429758502) (lf 12013756563) (lf 12013756563)) (lf 14295802005) (lf 100064618414134) (lf 1144034160575987770)) (node (lf 1450151) (lf 876589) (lf 981890277923356696) (lf 123153356193888)) (node (lf 65425170161687) (lf 9445881521099733975230) (lf 918820093944234012) (lf 1130517868967493702)) (node (lf 179227241136199) (lf 3342687) (lf 98963160629300) (lf 891794099475628052)))) (node (node (node (node (lf 1597575) (lf 891797398547382292) (lf 1597575) (lf 1597575)) (lf 121510062301381) (lf 3359103) (lf 981884780365168694)) (node (lf 117657878806662) (lf 9224371956933029675210) (lf 9060679780) (lf 1008911876358930496)) (node (lf 846773498580074636) (lf 2023669) (lf 7114358808) (lf 16845717644)) (node (lf 12953559213) (lf 3227925) (lf 819749696892747820) (lf 7674512142180183867400))) (node (node (node (lf 17716936713) (lf 909834886801031188) (lf 17716936713) (lf 17716936713)) (lf 123709085573325) (lf 116557292929048) (lf 954863183272247350)) (node (lf 990895282651824268) (lf 1576312652513886294) (lf 94565113888792) (lf 117654455763016)) (node (lf 106114751766673) (lf 8523800631) (lf 810733701679185948) (lf 138001461231678)) (node (lf 139650863194286) (lf 3391797) (lf 94564845912108) (lf 828753600028393480))) (node (node (node (lf 1695919) (lf 7674728322658879438870) (lf 1695919) (lf 1695919)) (lf 14430134467) (lf 94567060275244) (lf 1008911876090232890)) (node (lf 55528894341157) (lf 1153045214564942032) (lf 1008906378532012056) (lf 112158239916108)) (node (lf 169328347856916) (lf 2105565) (lf 85769020981276) (lf 138004682588270)) (node (lf 15235342531) (lf 3424585) (lf 98963160514612) (lf 7305766411889671651336))) (node (node (node (lf 46732801155093) (lf 909835988191723568) (lf 46732801155093) (lf 46732801155093)) (lf 12618104422856248672326) (lf 819258) (lf 139646433427514)) (node (lf 1515697) (lf 1957999) (lf 1144019866924613656) (lf 1103463281693196296)) (node (lf 105015642742935) (lf 17249067201) (lf 9371900838335818137628) (lf 84671791693832)) (node (lf 40136939708425) (lf 3391845) (lf 954862083894837300) (lf 882787999732498454)))) (node (node (node (node (lf 873787397950718084) (lf 7305658332095684329492) (lf 873787397950718084) (lf 873787397950718084)) (lf 990906280989769924) (lf 10470088732) (lf 100063611666486)) (node (lf 1677893641) (lf 14832853205) (lf 983146) (lf 105560230625344)) (node (lf 16040452267) (lf 2023603) (lf 139646433427480) (lf 1130512368053829652)) (node (lf 12684992669) (lf 3293463) (lf 864785693166534700) (lf 828744803935240200))) (node (node (node (lf 95118293082253) (lf 7674737328758622568468) (lf 95118293082253) (lf 95118293082253)) (lf 14027432081) (lf 15033171992) (lf 9371927874227233570870)) (node (lf 6510092313) (lf 122610245099727) (lf 98960878764056) (lf 123152013983816)) (node (lf 1450129) (lf 17114783959) (lf 7084369465202851627036) (lf 138003608715358)) (node (lf 4362592305) (lf 3359031) (lf 94566053920812) (lf 7674593206973476683784))) (node (node (node (lf 14026940557) (lf 8191246163922941165590) (lf 14026940557) (lf 14026940557)) (lf 186922681647172) (lf 94567060553772) (lf 6711476282)) (node (lf 11611185285) (lf 15235301538) (lf 105557411708952) (lf 116555078467668)) (node (lf 103916265447573) (lf 1153058959936684220) (lf 864776897073512476) (lf 134703463465030)) (node (lf 46734412161093) (lf 3391829) (lf 7822284277342989189172) (lf 909835985507368968))) (node (node (node (lf 117110136283283) (lf 111063963467846) (lf 117110136283283) (lf 117110136283283)) (lf 14967038151) (lf 918839886160166976) (lf 918839883811356736)) (node (lf 11678351531) (lf 139654017433774) (lf 112157300195352) (lf 138000118906888)) (node (lf 9076626847213796245654) (lf 3187075) (lf 1008892085149630492) (lf 101164466110472)) (node (lf 1477220814650114056) (lf 3359091) (lf 963869283418030132) (lf 1071939184082403350)))) (node (node (node (node (lf 10000375941) (lf 855785094202769428) (lf 10000375941) (lf 10000375941)) (lf 14027448523) (lf 1106022) (lf 864791190724673590)) (node (lf 14631002258) (lf 15101304989) (lf 864776894657298456) (lf 105561170198592)) (node (lf 167130062790700) (lf 1728691) (lf 810733698726395932) (lf 1130511268676403222)) (node (lf 69823350956087) (lf 3162407) (lf 918828888695078956) (lf 7674521149379438624776))) (node (node (node (lf 774704907479523460) (lf 882790199426842646) (lf 774704907479523460) (lf 774704907479523460)) (lf 5839167571) (lf 9060679704) (lf 100062672502838)) (node (lf 12013838499) (lf 1843297) (lf 1008905279020367896) (lf 7114358856)) (node (lf 3959873587) (lf 25233924214) (lf 819740901202378780) (lf 1130512369261789222)) (node (lf 1153027620231151800) (lf 3440955) (lf 7822239241346715402292) (lf 891806193835098120))) (node (node (node (lf 12013707411) (lf 108864000442438) (lf 12013707411) (lf 12013707411)) (lf 14295916741) (lf 12080414772) (lf 112157300195386)) (node (lf 12282290339) (lf 13208400242012121219142) (lf 7114014744) (lf 117654858530902)) (node (lf 9002857884217955877012) (lf 1720444884563509310) (lf 85768618442780) (lf 138002266832958)) (node (lf 954875284410613892) (lf 3359063) (lf 864790091615698996) (lf 8191291192222633558024))) (node (node (node (lf 954848892909928580) (lf 8191291226307494019142) (lf 954848892909928580) (lf 954848892909928580)) (lf 15101255893) (lf 123154362794056) (lf 954868680830386240)) (node (lf 3288703013) (lf 1712305) (lf 116556286296088) (lf 1103489669972656136)) (node (lf 12953526455) (lf 3514795) (lf 85768752889884) (lf 999876092217769992)) (node (lf 113263389532354) (lf 3424633) (lf 98963160858676) (lf 891809492638416944))))) (node (node (node (node (node (lf 1597573) (lf 7305586274501646270484) (lf 1597573) (lf 1597573)) (lf 114912724082829) (lf 3187075) (lf 918834384642457654)) (node (lf 152835740336151) (lf 1794139) (lf 123159664394326) (lf 963875880487796800)) (node (lf 792728653582860428) (lf 811059) (lf 123152416636952) (lf 1130517864806744072)) (node (lf 21072691259) (lf 3260681) (lf 85769960898588) (lf 7231790284410349322248))) (node (node (node (lf 1237127) (lf 7305766418486741418004) (lf 1237127) (lf 1237127)) (lf 1712209) (lf 105562176487448) (lf 100062672257078)) (node (lf 103914386137229) (lf 53332690034775) (lf 85769960259608) (lf 112157300195400)) (node (lf 12953460909) (lf 8121147495) (lf 8043591149838238384156) (lf 16845717658)) (node (lf 140200551833775) (lf 3244337) (lf 963864884968865836) (lf 936833394015862792))) (node (node (node (lf 1695889) (lf 882806692101259286) (lf 1695889) (lf 1695889)) (lf 14295916739) (lf 954848891969896476) (lf 918839882200645690)) (node (lf 12013887651) (lf 17248821471) (lf 1144013269854748696) (lf 1008918474770874444)) (node (lf 12282388627) (lf 2105595) (lf 981870486714007580) (lf 16845979818)) (node (lf 14161584323) (lf 3522881) (lf 9371765743541136310324) (lf 936849886690279432))) (node (node (node (lf 1220629) (lf 909835987520634918) (lf 1220629) (lf 1220629)) (lf 9003002017000365523092) (lf 100064618659894) (lf 123152013983802)) (node (lf 12416508041) (lf 827469) (lf 105559827677208) (lf 123153356243040)) (node (lf 11437512784544503578646) (lf 9445881521099197104318) (lf 954848889621086236) (lf 1103503967784779846)) (node (lf 113263053914246) (lf 3440993) (lf 98964100153396) (lf 111060607664148)))) (node (node (node (node (lf 1335443) (lf 999883789604470804) (lf 1335443) (lf 1335443)) (lf 114912724033677) (lf 3383707) (lf 100062269489206)) (node (lf 1677910037) (lf 9224371956933029675162) (lf 983140) (lf 1008911876761583680)) (node (lf 12819243183) (lf 2007219) (lf 8053882904) (lf 138001997987910)) (node (lf 12953559197) (lf 3162391) (lf 819749697295401004) (lf 8191020976244990836744))) (node (node (node (lf 17717329929) (lf 7674728321559367811092) (lf 17717329929) (lf 17717329929)) (lf 14027448525) (lf 117656804573208) (lf 9371900852629469298742)) (node (lf 4362313753) (lf 123710025195735) (lf 819754091852234776) (lf 117654858416200)) (node (lf 12953460909) (lf 7986798679) (lf 810733701947621404) (lf 138001863884868)) (node (lf 1144019871287656622) (lf 3424565) (lf 94565114347564) (lf 7231871349203642138632))) (node (node (node (lf 113261375783046) (lf 8191237156723686408214) (lf 113261375783046) (lf 113261375783046)) (lf 14430134419) (lf 954857688062918700) (lf 105560230330426)) (node (lf 11611185315) (lf 6913040483) (lf 100062269456408) (lf 1144026463994675276)) (node (lf 1387137825643986964) (lf 2105533) (lf 85769960505372) (lf 138002266718256)) (node (lf 14161633475) (lf 3457353) (lf 1144013269854797876) (lf 8191210127429340741640))) (node (node (node (lf 46732801187861) (lf 111063426596926) (lf 46732801187861) (lf 46732801187861)) (lf 12618104422856248672278) (lf 9060532282) (lf 105559827742784)) (node (lf 1515657) (lf 69826438324327) (lf 6711476248) (lf 1103464381204840456)) (node (lf 7010591510958326464662) (lf 2105569) (lf 963856088875843612) (lf 738667313829806088)) (node (lf 44535120453641) (lf 3457383) (lf 954862084163272756) (lf 891795198987255830)))) (node (node (node (node (lf 9463472261) (lf 7674593213570546450452) (lf 9463472261) (lf 9463472261)) (lf 990906280989769868) (lf 12886007872) (lf 7527136373262611120182)) (node (lf 10470252690) (lf 14832853197) (lf 810733698323546136) (lf 105561170149440)) (node (lf 12819226791) (lf 2056403) (lf 774704904525938716) (lf 138002266488852)) (node (lf 1564735) (lf 3326231) (lf 864785693569187884) (lf 7231799291609604079624))) (node (node (node (lf 95118293049477) (lf 936859783100235796) (lf 95118293049477) (lf 95118293049477)) (lf 15101206673) (lf 9060515864) (lf 1008906378800791606)) (node (lf 158333969596440) (lf 140202699612375) (lf 918833285130780696) (lf 123152416637000)) (node (lf 1466419) (lf 17114783927) (lf 819740898920677404) (lf 138004682457198)) (node (lf 175926223028272) (lf 3424567) (lf 819754092120686644) (lf 8191102041038283653128))) (node (node (node (lf 11879456905) (lf 936859783234453526) (lf 11879456905) (lf 11879456905)) (lf 186922681647124) (lf 94567060668460) (lf 7114129466)) (node (lf 12148056197) (lf 6778560549) (lf 116553870163992) (lf 116555346903124)) (node (lf 9002857885867424759972) (lf 69826438225983) (lf 864776897476165660) (lf 138001998348358)) (node (lf 55531042054213) (lf 3424597) (lf 8043645206227906461748) (lf 7674737322161552801800))) (node (node (node (lf 117110136348821) (lf 999907981276201030) (lf 117110136348821) (lf 117110136348821)) (lf 16577716439) (lf 12885721152) (lf 918839884214009920)) (node (lf 11544125602) (lf 2105583) (lf 112158239719448) (lf 134702523547656)) (node (lf 9076653869361651826838) (lf 3252619) (lf 1008892085283848220) (lf 882782501905924104)) (node (lf 120410416455883) (lf 3252619) (lf 981883681927544884) (lf 12349292684)))) (node (node (node (node (lf 13221601413) (lf 882806691967041556) (lf 13221601413) (lf 13221601413)) (lf 13893198023) (lf 85770966892568) (lf 864791191127326774)) (node (lf 1286173) (lf 14832804045) (lf 981870486713761816) (lf 1144019866924957760)) (node (lf 20401496108) (lf 9224480056518695862450) (lf 7084360458003596869660) (lf 1130512368188047382)) (node (lf 69823216705591) (lf 3227943) (lf 918828889097732140) (lf 8191029983444245594120))) (node (node (node (lf 918820095555379332) (lf 936833394955386902) (lf 918820095555379332) (lf 918820095555379332)) (lf 6107603027) (lf 139647037456408) (lf 1144014369366786102)) (node (lf 15235063971) (lf 6510338129) (lf 98962757812248) (lf 8053882952)) (node (lf 12282405043) (lf 25233924214) (lf 9371765730346996776988) (lf 138002266636326)) (node (lf 1153027620231151792) (lf 3277119) (lf 7896026217641687826484) (lf 7305703361494888349704))) (node (node (node (lf 14161191059) (lf 891820488694218820) (lf 14161191059) (lf 14161191059)) (lf 14295916693) (lf 98965107032116) (lf 116555346772026)) (node (lf 12282355879) (lf 13208400238163494748198) (lf 8053538840) (lf 1008926170144309338)) (node (lf 9002857885867424645268) (lf 140203773386943) (lf 85769021095964) (lf 1103490773510832196)) (node (lf 112163408068740) (lf 3359067) (lf 864790092555223092) (lf 8781587002582412951560))) (node (node (lf 954862087519248530) (lf 15034138836) (lf 9060515912) (lf 954868681233039424)) (node (lf 97318390292621) (lf 140753461969072) (lf 1144030862041055256) (lf 1103490769484300296)) (node (lf 12953526453) (lf 3383707) (lf 85769021325340) (lf 1071933686255829000)) (node (lf 119860593524939) (lf 3449251) (lf 98963160875060) (lf 104465953816638))))))
set_option maxRecDepth 524288 in
private def p13370 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2e1fa830a85231904327415b8646056a0aec32302b90a3e1a18366851b0d0c1b1426786860d820f4c34306c9079e1a2828e83770d1414841b1868a0a320bcc02b03cd0236013808c82db0c841334159864605620afc32302bd055e191815682d700ac0f440e1805203820b4c02f0e15045e0178706822300bc3804101805e1bd207bc02f0de103d601786ea81df00bc37940e7805e1bea028c399016d01363ac804d00a200bc38180e70e7e1d74460872102c603641ce8407074a1d3c0da811d01f603dc3a34099811e021a02bc02f0df10146026805100ae225c00c834b06920d144614051805e1c0a026c72b005e03bc379401b8036224a018c753005e03bc37d4017802e014444b402f806202640178101006303d4026802f0e2a00c204cc099013e00bc1a18117036205b40b081ad0366030408841018686045c0d881690e5503d601787330e520d1404e800f0132027c460802f068606b40d880f903660584088404d805e0c641888343021e06b40d881bb0eca05d2017c345005e1cb404e80110eba0804026840a805f1c3401780c1068a0404393809d00220804110871902d61d2a017c3450e1a0e4c01787310e7a230404e805b0c7d00be3868715068a00bc04e801102f20802017c7150e6e1c9407a84930cca071439781ed005e036a38ac2230c6a236c332470d8e1a03043a3463f8e3e18fc38a470d8e6623041a2809d00b61cfc39087170c7f058c04883a28223044438c417982f20884026870c82f3230418c831102f201341a2809d001e03e43a5863f0e9a0b6c39c463f86861d3439c871906ae058c31f449384421cdc39282db06861cd41ab849288170d14396840b0e851c361a287330e8e102e466809c824b0494027434788160d1a345c11905e919961a282008c97058c1d14635822a03e400983450446080230dc11505e906861ab81a08c1b0994142448781260222088c0930221102e1a28343081606640ce8664868f0d141a1861b0d16067c325431781260e8a0b5c349068a0c441a383170e1a1d1c38e839302d609ac13d82cd0e920afc24343e3836a04821d1c60d07c60e8c06c460d871200b2205c345068618d40cd860c877f0fc41df43bb88160eea088c0b7010e0e441cc40c18182044407c48c38006005c056809a912308fc1be43fd87fe0ff23b2c8c10e550f5620583d48ec304ec0a64641836619043b0866a8c9f193c320c3430c8206640cf869e8c830d0c320819b0c3d1d860ce86128eb722c40a5438587ee0e1401647518276052a07bc0f7001e22fa3a2c133037d1d0619288d68e53046408780308e4704f40cf818486eb01441ba471d868a1d1c1c98744873f0fdc1cf43a987320dde1fb838480630ddc3ad80310e820ea439c437780621d6c1bb87408e1f03140c243b9881e0ee21d4c34302261d940d6437780621ca41a280ef07520e4c39087030e1e047c1d38377070a1c8a387c0fb11861d1a1d4c0ef0ea200c438e875b07521c0c3b0889101b50ea63a880310e3a0d1c1d482db05fe089c10e870e8753036c44883a902d61baa448c8cb07391c8e049802c8e3b0d1439086f10e3e0b6c06d802f03de07b439188910e39236e00888bf0e4d1d960be81b08e1f0d141c981ff0e1e081c3b248d98296235e458833c91a704ec45ac8b5067900c63ad803102011d8639f82db0ec10406460872681eb0d14392873305b60e4c3984031822603d408088d3004e005c01848c782d60bfa080c11301ea0404469403180a200c21bac017007905ae10e88c6805f0e741ba8381005d04061a1811301ea06c4080816b01e1233e1bc811e918f0d14463474186960d1c1a18319062205d40e081aa8e531ca43a088bf0226233600780f887530d1c17f439187ee0e421bcc37907511d6e08b834b068e0d0c46b438f880e0e3a3a8c8cd0eb61d440878343024e06b23adc75b119a0d2c08d8105022603e400788ce91af06c40d6816903811d6e3ad88cd02021d3246ac40707391d6e46688d3021e0d0c0d688cd0eb6234e1a58109021a044c468c0bb01f102661a28098919f22fc39b48cd91861d32465c09306ea0e040164409805a0e3c2038380871710241c548c9826607023adc1bb0eb5231e10381fe918b0de41d148c1868a2302461c11301e92306030809c917f0d1404e48bd868604640d643ab829a03161d583b88187030c062831e86fb095c1ec833f06fa100a206c325116e0dfe1bf840c91770c9c19d48b987b204ec1be83b1029922de192835c914322841dc48b5829a22c61fd83ad88160eb21e2c32311610dee1fe837b078a06da1bfc37f07f20cfa459c23d04ad0cbe19781e304d922c609f8158915f019c0a648ad86120532455c325067d02f605e801491530cb41ae43b5881e0ed21d5c40f0755229e09c814c914b02140b343d787fe0f5a451c3d307bf103c1ef48a1881e0fe21eec40f07b90ebe1ff83ae913f003c00882d4913b063c1aa489b85820ff41ff83e68727087c0e58200817f0fc41c940bd817a02fc18f48998442080244bc02500610f8620383e0912b0a6c10d466b868619aa448c1c51121224e012805900612246102821d03f5223e151819506a92236151835487db102c1f6488b85360d52444c3f9110f103c206488586520cfa441c32b067d22061238249002921fe09e819903050386060811101c1) (q (ReplayFast.packedGroup 6 0xbec1e58321053e0f1c0aa807b014e03ac3b741e58122047401480250f8e1eb4141826905f21f2c16d81e481430474050844b05f20bf4142832104c60f1c20a8029004a0024000807b032a029c22b834107f60eb421d8771004a0b6c3bf443b88be1d842374415819600a4012815501e10f2e0048001010201f416bc32308810286048802508261dec3d380b10142105208ec091004e111408e860d050a098c16b81ed0796102642683e78126104a1e5c3210896012401480090002002c1e3815500f6118c0ca80a302c203cc42c8027062e210a16bc28504c60a0c1348321089600ac014800900020b5c1e3815500f6029c23180a302c2216c1d9c02b004e0c5c3f742d78056009c4298093081107261d68150823b1114048811d03920f2c24682c107ce0ecc16b81f286ef081c3f241c9805610ea08ec445012207b423a811d01d6204a08ec7111072009c0e4811d079605fc22b411d836603ec08e83a706ee1ca401641c98052205c01388090e520c5c016864b02c20e0441488d50392036c16d883a8e2303b440d46fb801a000419081e10e2111d60258043047211d441682070fc511d6102820f0fcd1116048804b008600ac2228825104208e40f6881f040a208a222c027088a1c9c0f6828504ca119e0498846888b024421e83cb91360d02114c02b03da21d4103880083cb0f2c0f240fd814e00f2048c02b004a03f411487c30e6a02443068820812303f4012802b04521f0c013884901220aea21dc0eb102110de04b87f8884b003400081de845308a4141442386520d041aa83fb07f205541d683dd08460534184826c845308a40f880fd0056009c15d84250c1a10ae049884a884b03f411482bb004e025404986fa857710ec21b4229804a03f401580270f320a14114822705761bf43c442bb8056009437f844b04ca098c15d842b016202d4222847506e2227215dc02500561f6437f844b0096002400082150436109403d815506aa0da415d842785161e8a212c02b004a02843d140fd81fa0a0a122c04902c206bc39540fd83de03f41b882f7069a0da4122873f084e10943a14427805200943db828b0f6510961258027004a109c14584250f35109e024802b004e00943f0827b05b60ce40d7872b08cd109614282650e8e109c21e843f06820fe44438425033622da3a3c025011e1e2a3a1c1eb03de08a411380250fa20a2c10a842b016a11d239fc1ef03d600943d08027004a1ce41328791004a1e0c37ec08f082509160258025001a0aec10087da81fb07ac0f78025001203f43e082850e7e00942258245052a05b43d080250dfa0024000835502aa028c03d473f813a1e8239ec00901391ce6006800103c10296052809681fb003400081e1089603f2231c155031e0602225c04b004a0d0c1a282bb02d103f6130873903de0c84024802500160d54225819501e603b4075873d08aa03f43dc445588a60b8422a445788ae118c066848c8e7b00940058195009203cc3d4444b84c21cf439f844988920b84225473f816602c4213470d8e1a0d0239ec32106aa010c0128009000206340c7803d012e1db239cc1eb03de00943e082650e671ccc209473780561cdc0f781f110551cde01580250f1207ac3c34733804e0094399473583de07c443947338e5a1e1401380250e63023c3ca472f8012000403e819301011cb6049809510091cae01380250f3e058c3e7443b85c210ea214c47d085202d423947298126025440444418326223220fc441083d1c9e0158027004a212404987c2887310e421481e3085d1c960148027034605ba178c36905e107ee10481c503f51c8619b828c849b093438fc1d1063d116e02e8005028201ea15ac29703ee0ad2223c0a30105107e20f842d00de108a220c45b088201b4223445b80d601a422d471d84860f6e19c831e86030c0418183da8e030cdc0d187008e33092c0d886f104f51c5e0ca803b02111c5615182168e1b0fec1d687608e1704e4034814c8e0f0fec1d687508e0708fc12b4333866622921edc257029a0e6c1ed470186da07a2327c3230c9d032612581ba818f031c064831e808301040ca803e839b0b3c169863a82f307340bc440988120222378c21f0de11bee4058275100d056609f819302b11be614c83548deb0c9444846f38496079a041c05b012d01fe041800300fd1bc60e581788dd700ec086404180aa0102332c33904f5059e09c819d02cd193e0c583548c8304fc0ad463f86de0d521ebc3d70779124e1b888c889230c0c19f448b848a06c2207c07702b9102e24582e10921062609d8188880f08fc14443cb8796231406d43ff86a608521fbc29703750fd60ff8201038a2252056c29d01590a4e149829b0136000c01f42b5856a092c0d843f380c2025a1f8c065012d021e0b1808687df233c1ca43eb85420d521f4c19302ad0f9614d821485e30bc413343d9827e055a1e7c33506d60acc0f443cd853e0d520bbc17703c10ea61d480b8879304ec0c143c785f60d521afc35f03510f060b081a8876f06ac0d4833506bf046413341c986be04640d741c7836606a20bbc1c9038e0c7a0b7c16f062a05da00cc019112d0ece1ff83cc874b0ffc1db438d87ee0e321cec3c9078d0e6e1e483b287270fac1f4436787d60f621b2c3f307dd0d8e1f983ce8617103c185436187820f921a4c3f10735) (ReplayFast.packedGroup 6 0x9c0498283050a097c13d8311067203f40148025023a07ac15f87af0fa60b6c244411d805200943da87df05b6107207ec2f703ca0a2c1aa4093805e02fc01580250126015c37b87850f861f040f587c705921dd407e8162812700bc05f808b00560094040811d01261e243bc802500560444152804901fa058c166837306d603b43df824506b9058e165835481fb0b0c07e4093817e00bc049811d801200041648299053a01f40774117804e00943cb81eb0f39024e05f802f0102022c05380930c7d03be01287370f19029e0128009117e03ba040c02500120004191832101021bb2049c027004a024c3c0815502c6029c3b5409384d60a941a9834f059a010c00080930082081c08b8155014e058a08bc0250f15024e01281170eee009404981950322058c3b4409388a209f422781d708a500be04582a5005600a4017811d03e607c40498865102a21a439d82fb04560b2c1aa802900560b0c07e87fa81270474017802b035e08a416482cb012620843aa8355088e21720b1c009000201ea049c2cb059200bc024802b004e0964389880706aa024c18b81b902c6209a18bc3170c9605840d4882684b300bc004800108460d540aa82c300f603f42318161076508a602581af008608e40f9811d011608a40258043047200ac12c83771065096601782a505f506be0f981f1023a00bc05f808b054a01240158027106a214c1e5822b04b20a14141825f04f60ce419a81e5035e21e40b1c163062d0966013802b10a601241668093062e0dcc1b5864b02c206bc43c422b80120004131807d053a0a120f9c11d017e022c0f9822b005620ac013884b054a024c12c82690502098c12ec36f059908ae015887b004e212c15f843283e702fc08e802b004e212c049822703e60d8c21e84010681047612e81ef03da022c05f8027023a2134417826b0456106208ec25d0462047212ec41303de07b401780bf01160a9401383d104ba024c42682fb85f60a0a1e8c02708cd0bee211802b004e0a1412f826304f607941e38339051705540c0425d88ea20ba12cc42f057a09f421e842d06820fec1ea8259047e07ee04482ad06c20e5a08ec1fb087202fc0f681ef04ba07ec1408263084600bc0138093109a0bec08e87ec83f707bc0f680bf03f6097601786fb105e11d417d82c9023a1f8a0fdc1ef03da00bc05f802703f61022115c1ef03da02fc013884d0012000415e827d08dd07ee211804b008608e4164827d0e5e0f1a05fc00d0002077c0068001088202fc115820f03f508ae3f482050fcd07ee1048836817f02fc0f780250116009c3c0826b04060974012804b04560f441f082ad0f160a1c0fd876884bb0afc04540bf811600ac14580bf106a0f9c21d802b054a0a5c3f2820904b90f9e025802b0fca07ec41940bf80560094088800d000209940ee80bf06de1832145c02b004a04441f382cb05160994225428b859200ac012811101420b2c1aa80090516025c015804900160654079881887cf00ac025804304721834102883287971d8c0f8875e858700240008191032a01ea136c2db01b509160da841683c30a6c0ee4169812e1e8a08ec043000201041aa40fd8086000407e41178092009400580fb01e61dca080c32b11ae229a050c00d00020c840f0408b87ce047401280a101160b1416482cb0f9200940b48709001200041aa815500f6029c3be40bf84ca0f2a045c0a107ce04740148027004a0034000826d020205a43ee87b70f3e07ac3e8826503ba0a041e5826906e60dac12280d9074202fc0454101823a0f9c050826d05860b1c08b81eb004a0034000810100ae11143e0410180920094005842701f20402213c423084e0d52211c00900020c8c211442780920094004800100160554397807b04ca065407987ba88470c84040411787ce0b1c161811d014200940048001022e1c143e3835502aa01ec053877a84db09b405080250056002404e87a284db0284012802b04da1f621aec1ad0f9909b60158025084e1f52050c3e7023a02840158029004e10ac0f881ed08ae0c8413e8299084621f44348853012610f4217832906760fe444383dd04da090421882b1087e192c1ae4423805e00ac01382c5059621dc42a8093087a108c217445783da07c4017802b091a0b1416482cb0ece115a246c02b004e0024000885308df01f404f845f81260ea2215c11d08560f9a222c265088910ae215841288af1cbc1aa444b801a0004222c3cb03b90ea61d4802c88570034000842b088309940f0442b8056009c22081ef0855110622082c50126213a220c09310990f9e050841a823b0474012802b0f12009c1f388068877109439b428b8056203208ec11d03da0284145847503de009c4048433812610ca145c11d03da07bc013828b058a10563948412851720e441882c9084a0814407873d04bb06c412e8738823b0474012878f0142009420d82af0e7a1e0a08ec0250f1e0a0c012804b058a1e3439b87690f161e0c14581fa81470cec18583f88143009415e8091023a02843c6804b008608e4012828505060a7c121816d040a1e2a050c2bd08960474048802b004a02843eb86ff0f860a1413183c700560094004800102aa01ec05187a283cb0024000837106aa193c0c7807a81430794048811d0142009420a80eb0f551056225804b0086009400480010472))) (q (ReplayFast.packedGroup 6 0xc0638388aa825b009c0d6816e8213065401a812d0211070e30f84e9010a1a1a0b5c1c302d50bee0bf8492858f0b44163415781a2055a119c19d036d08b6119822d009d035e0ec816c81a3034406b801485f30b9434a42f78b620b9437442db85d20b842da42c786560b1a114c3dd07f1088609c806d029907f611081fc816f0f4c19380b6844708a4111423b84760c2416d42eb80ce22d216dc8af02d90b2e174859685930dec19e411b85da046c17f42c78272028a15fc06d010d0ab603584c68527078c19f840106ca0b72135c2e104d50a2e09c8331061509b6136828b05d21b5a145c2e504db168c17085a484bf097c170826c84bf097c2bf427f819a07960f2888284db0ba428c426b85ca1652130c2e104bf0b9428b425984620b3212ac58b048b0ba42fe4125826a049211cc2ed05fd08ae066814b8272052a0e7c1cf0e3d08a617182e50b41087e10f822905d20b9c2cf42298b5e0bac36542238b6a0bac368421f85c60b84172859c843b01bc043c301010d080610086e883e707cc2bf421185c60b84366420f85c217020e8c1d105a903fe037830101fd083610e822305fd081e173867684030b9c36841f385ce158a0f8c2e30ce907be2fe82e70bd5072e0e5821f03f907b617086e483d7002423e41e582721d6a0f0c11905fd07761a18335063d072605980af0a0903fe07f833e838f22c41a04099813215520dcc0b3094906d60be816e835f002424141a9801211ca0a7c139029d05a6192806d1121058e095810c82c30cb40ce835a8243066c45588a1079104763a08760810f0cfc1fd83ad07aa021a08bc24d0401040e037806d095103fe0e483fa81fb08fc20388a304a903de170861c81e70b8433e40db85c21a32052c23d01490316096810c817306240628750816f0b4c18540a586520df2050c00908b1026605884e68123002423c408b816a125a043c8ad04ad016617085da8033016400c408186421c72039c19d1151012e0c4846c80870c740ba4041856e1bca01fc5e30d5201bc2ae402f864a02da016c29d032a18fa005c01f007900260058009004e029401f802d03da07bc04580410086012c3f98027004a00ba025c027009608343f6404b853e1ce407940438082010c039821101e5010e0f6808b004e009407b83c703de009c079820910ad01060258043001a000411c81df01e500b60528027004a00b43b5402f81ee0f1a016c025014a009c0058009005a1e74048841a805b009401386ef01ee012c02180930471002e052803f005a07b4005402d814a00fc017800b03de00b401387f3013220fa016c041004e009407b808105f202540148027005a0e0446a87eb04da1fd2020c0270052210404a82f910a200b416d838111aa036a004c0a5007e021c00481ed0082022c16482cb004e009407b83548117009c050871a808307b4013804101161fb404c883c8117009c01280f7010208143f840418086009c0008041084a1fb2004c087004e009405280f70dde002405c4087804e029401280fd01ee00fc07980a101160dbc1aa800b8092009c012800b0f26021c3b540fd807e009c017806703de1052079c027022e07b40f7884c81df0a7c0b640bf847e095205bc37f06b1029637e802e810f040c079400980920094004800b010e1db43b980f3032a025a043c043004a000404c8041040e1e92040c0a10096010c000820f047201041b7808b06a901ce00680010426029201fc087007e020401780950056009c05b807310a502de040802f012a0ea4048c2bd012101ce016845f07020e0c15e838f0716121c039826904a609fa01fc0870056002404f803f012e218a01fc009013e02040f88097007d029613081dc81370a5c10b403f813e00ac02180010ff2217c01f820910c1026600480a4812708441e34087810200bc04382fd012a01240158027005a0e041c4838f06f21fbc3fe809907c604840b081c71005021e0258043012608e4040802f012a081c043802d070e0e241a48379016e0bf40158029017e219c024800b023e03ec079809a817f00ac436409b836602540da804900560e8c1e0886a8127020401780950136024a05cc2c902c5026e1c2839881270af4040802f012a00ac00480b9013e10dc04f8043000200fc1038087813e00ac004809710c102060158025005e1f0c0408093057a009401580270f32023c044839107320e5c1b086ff0222010c00480b9010e027c3bc87a301360a4c1438355058e0ab43ec4093804a00ac0138799005e0204047808907220e6404987d7012202e404f80bf0ef1024615f8090817f009401580270f32023c044839506f202fc3de40938096010c0498238817f010c000803d01f600ac01280ff023e1efa049c02500561de410387d481170034000829903c10206012802b005e009c3cc808f010209a4140829906de00bc012802b0f86020415e80870dfe04441aa4087804a00ac013879900521ec4024809301720e641c88099010e0584045409380560094004809f02d1022e3e681b9035102061348282805f022c05f8093010200bc053804b008608e415282fb050a0a0c14f824302d900be02580930086020411c802f004a1dd410387c4810300bc05f802b004a02043e187c103d61f1a040c02f0126022c015802501021f5c15f841a810302fc01780ef010208ac04582a50056) (q (ReplayFast.packedGroup 6 0xb0c033801b067204240c88351005e1c6400282a5014604b409b8039029a086c1d8839b044e0e4c20282c106821b9a00dc191031a06040c6834f00ca06ac001824b032a0d4c02d81e7037603bc1f9801b06c2067c437401b802e006c04d4065856e0cd41af405b831a000c0ca8353048a092c1a7805b01de076c104820500ca0d8444b812906ed020e40e808f108901960d5819f0ffd016e0ca835300ca1bcc02d809680cb092c0ca819106a20d2c13b800500ba0c7c22d81488093019406f402186a606541a583510212020c19c824b031a032418d80410042051c02481db002900861a8819504960ce4084834b082e0b0c12880c3002a008401c80c1025603c2060c0e50182041a064c3510696074418f40c386a20d2c046c89f049d020e19c824b028a030c12281748007092c0ca83530106019c0b6808d06a6092c041806702da06540e281fd0496019c0b681c503be000c04b86f28107020c13a81cb0191020e1a9818d032206540f7823d04fa09541378259048a092c332827902da020c20381fc84f30d4c0ca824b04f2023604681a484f30d4c0c68191032a07bc122823d04fa0954137825904960e64332426f8cf6174c08e864684b3096429180b30bd1096612c86590166150a12cc13b023a22d4195862a84ab159433c80b30d8d09461a98019002e086a038c0710d1e15e4057850683bb066c2064041849601041f881dc8407091438c41ef83de06540c882e305ce080a122c27907e61bca0fcc1f90bf1080e2bf802f0dd2087436b41ef832a06440c6820304fa07bc1d1823d84960adc1ca833501920fcc0e5827a83df09f417381b9064a06f40f781f98bb602d425f41ef85ce22ac1fd83bb03de07e42a580b109b507e60cd83c883df0b9c04c41bd8cce15d42fc81e10a0906e634b86e5016a143a063c315061e0c6418e80c6836722d42e741a5812e06ea097c2e10c6104260fc825081af0a7c06b40c9852a122a062c3350571018e0a38062817b0ca414940a3868a0d72010c0210179010e189804280e301c405880b50aad01c60dc84e8806b143417484ac805f00d42ee802f04b217ea02fc19903dd01460be81bc806b00bc2fd80350a5e02c4261403586e200bc2fd818f00a20a9401a85f505560a9c30185f70e0217fc2e285fd059e0cc402f86010bde173411e813d014500d60288371005e17ec01a8603055217dc122858b01920a1201ac461006a0952028c25508c201442fa80350c0204240cb812e806b063c19a82b9025e069401a80c480a3027c1b881b300e2065c3008109068609541aa80510bdd04262068602806b00d4468810880e3063c1b8874480a308f4194833f07f60fe41ea83dd116609bc0478071071a01420f7c13d066500be01781ee84b302d426141638642058a0f7c1ef04530dbc14d8258805f0b141b7802f05fe04ac12a402f8c020a941768229005e180a114c2b1056617dc2fa85ff04821804152841d0452179216ec2cf05b910764558603056622142fa42cb85c20b2a20dc68300de156a20cc33706b1105e011844088230b842cd43d788220eec0c1407b87ae0f22002c40705aa227c002807a86db0c9c46c41bd86da06f21bcc005001e01f20bbc37902ee01ac03784c082ef13ec03485ec803f007c0bb435f86be07a2064c18d00bd020e04180c8882b0bd4321441386de222a0b1c36f0df1035606a816283b7076c0774303864e0c9418186e0881f064406983c086070c9c36f832706521b6c33183cf032e0c0c1a0840987f60eec0c244078022001c03d43f780d601b4293437d868a0a5c18bc32306f90ab60c9840e80ab015401e419f855a0c5c0ce819f09a906fe0c781be87b304ac1ec4317855a0c5c27642ad855a134a188c2f506210fae340855900de177a1bcc4a30ad201b429642ad86f2132a081c103055a14ca1f3c62f0cc2066434143e5847e01ac12b43e39106228443f429d853a0dea1f0c3710c9d0f6e1dc83c884a30044128809707ed0f660c880d302090f4617384f685e30b842af42b985720bc21e5c56b00da14c21aac321032a0faa0f3c08307ed017e190834506a9016e02d805f03cd0f1e150816c878305ec1ec43b384620f9208ac11501f10c261848270811b000c00881de80c3018404643a387461a4427680b10ab50e8e1d1857b015e142a1d1c0b5016612a21ccc1c503f90e5e00b80f0872b0a54020415980ee0562108c2e10af104be0c6812f06e206fa100c21104010e460c7832107d50e3e0cc83c8871704f40c24389801210a21c3c13902e50e1609d830a86ab0a541aa438386d21c82063c0c701f10bee0c582fa8703163c1bfc2e90c750df60c8835486f70dac1a1835483c304ec0b9c0691169043e08781e0818b06940274035806a031206fc17502e6037c0d6437983361322188c3110d410dde02382fe8217042c086812301f10d8639687310f0907fe0ff804c825b0d14096835d84960f6a1adc2a508190d66046817482cf0cb40b343118cda066432141ff841a07fa17ac31106b1018e0ba8063063d011602281ac828705040a18014825b05141ad4049805201240964047808a011c17a422984520cba1adc14700290d66328819f0c41057e03b815e849f0ce41278147063d0d2614e863e867b00ec38a41838336060a18bc19909c10c460ce819b0c29017602e805f063d) (ReplayFast.packedGroup 6 0x3040008009012205f40bf82bb08ca1164195806d11a611aa013c0010052009c0da87250056065c1ad848481830a140d7800100520094060800908f2110c07880c3019603fc22c40c380020dcc0c581c081830dcc0c781c0808700040148025024e010a05fc34d05fd00060d482bb000202bc22440018002064c0d483230576029c1a480b503d5000600484810576028405f80c100d20004221400d88fe0ba422a40018012120c193833f07f20fec1d6838908d61d4409d82a106420c9c00480a7001a000423f82cf019a0c2c226823b032a104c0ef40c1801212042418327067e0fec1d680a10ec211aa05fc0090906028415d82bf0121026e06581e4811f0654375404381a603c2015c02b0052009c021866481171af417285988113044c0634083846e0bfa040c0dd01e101fe19083cc80f7220c444816080930c74123824901a20ab2005c21700160852002c2db05ed000e0ca80050092000c002807b00fe02bc284407f816601ee002818d00e71a5c170869c809316041708586800b01ec002870d031a000c039864d032a012426c4073832a0634039854101621352039c195000602cc039407b80f6000c0c8818d00fe12f405984b280ff01ec0018191031a01fc05785d880ff02c403dc191032a000c294818d0116147a002c18d03220654001807b005e0b84002407b80f606540c6807f09ce01a42aa407f831a065403d82e109d201a42ab407b80f602d403f8195084101fe059807b800610d40c88195000601a42bb8327042206f2039c549016a126a037c10f03590106170802e803701bc0444003800606540c8827d00fe01ec00d8081008215cc039856b0112153a020c12100821512040c5270a62149428e8521064a077419f82a507f60f5405f81d50452148a00dc07b00fe064413e8003032a006c05784b1098a0c940cd833f07f60eec0c3401b815e020403981210035020604084fd023a135a040c0870a06137c381813b07a60ee40c1407b80fe09f4001819503220d4c1a78083011e0204037808701360cd415981e9032e02bc28184df00f61c0a04dc0af0a2902060408197079e02bc27f4081815e13f426b83c9077a0ebc1fe80810ec1023e04780af0971023e04d841f020601ac19a82b304ce07a425d84b5023203f40ea808f096d026e01c80c3066a0acc0f48197013602bc262409b813602bc25d409b8e060f4c1b383b9080612440c2408384fa000c0ca819106a60d3c22480830a4e14cc29885250a420cd4159826703d2046404d8891064e14b204dc52501020fec1ea80bf03aa148c047c22d0599020e0c8819504fa000c1a780830ada15142b58335056607a409d8197011e026c204833e81370c9c0bb408f91a60c9c2b44083857a020c2b9849f0a8e0c0c1fb88d28107020c020854e810702240418072811322e43814083810e01b42104081917605da03fc27d000606540c8818d00fe02042a885590a3e0afc24e408184fa0d3c0418081043a138c341864900d20cd415981e902761d840cb870e810709f42eb85d5010612ca040c27d069e1a2434080730d4219443818335056607a41e9819707b501fe0c68191032a01fc04085d70baa177c259806b0de9020603f80810d121a042758083847e020c1f2408180fe0c9404084e509c608fc037825701070f4c1ef8288810301a446980870c9101fe2a985510ab2147c0b4849c80e701cc1e5806b00d217c2039c4fd094e01bc262406589de0b84278402185c21aaa001c09b000500162fc852b0166176a001c003049606541a986f307e6199437881b0800706341a78065000606540c8818d004201cc04080050332066c29f83e700de021c20a4005831a06440ca800303560d4c122828704d2001415e82af030201fc041884503f621c2002c18d032a0e8c0408073031a06440ca80030042001405980b5079203ec0ca808100e609a424c83bb07860ef41d28167036e0fbc044400582760a1c13480c1000a0e3c1de83af074a05340b3808f03f5030629c80af09990206039818d032206540018021035603042e3819b0a3616f403f8181010212ba060c073031a06440ca80030042030402d8533018702bc26340c180e606340c88195000600840cc81ab00fe131429880c10be101ce0c6819100e6177c0c8818d00e616e42f081950006008402dc32d067e016c1fd40c183020206035881c80e706340c8819500060084039818d0322065400180210d420bd4040409b80060abc142409781b61a3a040c18d000606540c883eb0c4204ec1d5838a80e701cc29a821d0c3101ce195833f11a60fec20d805b87761c8a010c353048a00843298605065a17242a0813909aa05cc3284049816a02bc2a440218356060401085b70c121854020c01b010d0086010851d007302bc258402180fe04e400d8805103a05940ce81b30cd9006e00d854500da126a00dc06f00d2135a002c13d07ae01ca001c003056a06541a9824b06a2006c00282b7072a01041f981790cc900161a981950006006c19c824b031a001401081bb034a0914024400586a60654001801b0212092c1a8834b000a069400782d5049d00160028003049604ac07782b5069e082410282ff01d6186c0834005800606541a98109082e091413e801b032206341a5803905c206e40fc81c700ce053409b8005010100e6001819506a6)))) (q (q (ReplayFast.packedGroup 6 0xa940cb828f0d310006000806900ce0b4c02b80250542027c053833b07f20ed4200836307f60eb403b81e305c2017c453803503a607d414182bd012a0ea202fc4bf00be172a03bc2e101310006034806700ae0094000807703260f1c0b5828305c2024404c81e30222058a04cc2e50b4d019e034805705c2019a034c057014e0cec04c83f9076a143436e805f0cd1015e02b800880cb029c19d83f907ba0ed427481c30d0e1a6c0f180b104e209cc0cb8305054a0a4c17683570d3e03041474057804a0654053833b07f20c8403480a5030204ac20582d300ae01940f180bd05de030c263834306d20d52061c3dd076a021413880b104820d1c1a4828280af0fec1d6814b0196015c14140c186d60a0a034c025032a029c19d83fb075a04ac0528181005e052c0658059820a04340708396806b0fec1d683f904760a2a012c0250156009401a826b014e0cec1fd826107760b84057887f09b500e61728590806b009402d80a7067600e4057803480730fe41da8557094a03042b840258506029409580a7004a00e402c806901860b8c06382e1099d031e1b780a703c205cc30886070c160c1c11882390179030e1b785c10b8616fc16882e7017a035c2dd406985c214ea02cc02f0a7a13440f0861280730094052812b014e0cec1fc83b500d2030c19d83fb077600e406382e109b60e3c273403980b20f8c01c4057821a058c00b805681870b84250856f0aaa017c2a5406986de0cec1fc83b508020d941fd83ad005e035408080d100d2030c0f182e709ea0b7406bc23104710296141804d81a604ac0c8810d06420dbc14c816306f606ac02680a5118d03562bf850d0e1600ba034c58500d21442068c57100d21402041c36f0105033611888948193091c06b40c786560e1a04cc34107f20ed41748597095a163c2d4805f0b25025e06381c90132025a063c555094202d42ba40c380d215c42ab80c180be153205dc0af0ac502e62898589015e1a7a027c31d02a6013a05bc31d0492091c020815a80c7064c0af404f81ae050403181db009d02c60428309066501ee177807a815b1d440a5860e813b0b8404e4037832a00dc06a40a7864e029a055c0ab0b1a0b842c740ab85ca0dfa024c1410091029e194832b0c65029618b83d90c6a013204ec61d0c6e02d4267409b834e0bcc1c1408b83260d22043c299044a0972036c235045e00a202ec89f00b9019e17285ac803b0074086406380f2018a00fc215003e085a032c2e10be5016e165805a80c701d400a405b85f21652021c06306b100fe0b0811b0465009e0e98067078d00960128009804e002402d80428013002436082e10d89009e31282e10c4d0026032806d007e01941a1800906d2063403f802680cb0d0c0048369007e0e442ae8655010e00fc004832106860a6413e837b07c2063c04e403f80ca00fc012c0250d7d00fe01f808b0012029404d80a70c8a1744034870c814f0da41a1806d0506000c03f82e701661a8a052c09b00da00241b48343062e0a7c013809b807e02bc337408b807e022c057867281170294045803f001209f41708657005e026c35740a580120a641b48343062e01b4045c00904fa00fc04f808b013a1952045c00905320da41a18317011500fe01f82f10ab9027635f855d0d5a13bc2f1809b86520782048c017015901261bc815c80030004024405180020492027c0010285010600080d080530004027401580020052010c0011101003e07482fe80130084004800f052e00fc014801b856e006a014c009001e00fc014806d06d20df404840298012003c01f836900520df4045403f801e028404d402785ce009a014c6bf0d5a00fc052401b866a080a004c09b0042003c00480a10086006c04e86b0803700a42b080410036179a020c18d06860c8c20984f301621ae2014c05100520bc4170806501621ada014c23f031a0da41a1829b0c9e00a4053801b0081029e2af8521058e14da028c55d00a2021e35a80b109dd014635f823f06d20d0c14d864f0d7a178c01f86bb027602dc38140098012008601086a88013026c0288043001e0024043809101430da41a1888f061a04ac0478717017603e408a81130519021e0438008813b0b84359408786860da416b82e10d6e157c059867080131afc33786b5013a178c10e80870aba019c0ca8009019602e204ec34306d20b5c059855c80a3014404dc08b00db0ba42084051801e0a6c1b48343062e0144036809185c200bc2af821d0d8501b6118836900760cf4095820d07e901461b4800f05360d0c18b86bf0bc60afc27740438caa0b8432b402b86860b5a014c1a300a1003e00786a5004f0b84353402585c21b0a007c2e705c61af2006c00102ad0026000803b011e048c09882a30156013c117833d03ee042c007809c80030004099802b001a06bc13e8299004e0004014802500120aec050847b008611940be872501e2121423580cb0601010e44283f9076a0ca4004800106e604e41c383330886065c0df402780020dcc053864e801b00ac000800d001206bc0be817f08ca0a0c050832b048604e41758009000205f4232832b057605fc050838708860f1c0138425011e11fc13f8454804f0004004817d08ca05fc04d80a0801b1ccc0d782830012019c014802501e2032c013846511060fec1d6814f0142010c006402b835e) (q (ReplayFast.packedGroup 5 0x27413e82e1004a18b2001c0210002000c01c802700620cac19d8405073a0fe4443821f06de08c401f80b9079e0acc1db4031804201c4013c0210006009c01c803703260c8c10f802b082606ac1488030806f013c1748036809f143405a86e28073000c02d402780060cac010833b07f60eec1d68001005e009c01c887f09ba088432f403984fa00dc115887f0cd100de2d580b50959009e017859704561a52001c32b00420cec202839d07f2221c1fd83bb0002000c01b802700720c8c43f807106de013c2098231007e19aa027c1f3009e0b9c057850c809f02ec27a404d80ba01f2013c03702560cac010833b07f60eec01c80d3011e21fc01340398002000c195802106760fec1d6802f0296032c02f40378656008419d83fb07aa13a401b85570d2a00e433f806b04b6075c3384039804213a4195833b07f60eb401b85570e1600bc0268070806f008400086950256000c34d803701a6023c1034037805e017c09c80cb06d90086010803705c2013c02d40378042015c01b82e100b60b942d6807b0b6500de10f802b86d200aa010c03701a60b84031888307f60eec095887f0072016403480af004101a62be807b0b05016604782e30d9e01ec36440398002000c01b80d302560434031888307f60eec43f83d906460b8401c825306860da4032804900b2024c08a82fe80cb0d0c001832306920a12031c2e108ed017e0c08034807300e4136803900be018c170806480cf0d0c1b4831680cb13e4057856680c700e4079405f80ae064401c832301e60b8427c86d5016a1b4c14e807b0db1013e172825f015e12aa01cc05700be013c01c405f809e016a02cc2e30cb5013e170804f06560cec1fd83bb10fe11b2027c2e1009a025c0698063055a013c0f84057806e016c01cc2e107c600e201bc03700020b84001818106560cec1fd83bb006a032c0f2887f0b9500de000800306560cec1fd83ad030200d406582e1015a176a01ac12b00b1009e33482e70cb900060008280804b170415f84ce80430b8426d40098646022a000c009004a000402b8035004202ac1698181014e0cec190820f006e04bc01382930c3a0bbc17386230142185a01bc16b05c218c40f18757005a0a0a013c0fb05a60a841fc83dd08020d941fd83ad04760e1409781e3017a0cbc16f80d907420e7c1df83a70342047c1644021806a000402b8025005e029c19d83fb075a0fb41c081cd0c760b9c31480370256023c06580cf02a20b640108026806b000401a4057814a02aa01ac63905c218f2000c009014e0004032833b07f20f741da828305c2139c3498685010a0b4c0f1829304e60dbc05882ed05de) (ReplayFast.packedGroup 4 0xc8c00f8023000e0de40128020803f0ce409f8323078a009c1a5824d003d009e19183c50c820d2c04680408017087c0188001050205641418027001601e401180350199002e14f8031000205641188027006e002c1b786410072038c0078209010e1a2c0b780610fed009e14f8159027e0c8c19b837b004e037400880e30c810046191807900ea004201dc2fd01e100de09a8046806b00f40298046804f0cdc1a18419113e010a012c10905aa028a008c34b002a07640e7801100aa0ffa000c2fb02f6000200dc2950035005e17d8037004a0bec0d58323006200d406981910256043400b80e708260802012c2fb0002009401f82fb000200d406981910256043402b803b016a009a02bc001016a015a01ac2fb006900fe17d803e80af02cc2534047808e020a027c0bf042900fe0008072806f0004188402384ca008a016c2fb005a00040c88036807302dc0b6402d85f600b401a403785b6000417b403580020012018c2fb000100b60698034804f0f44287402583da1b9a008c29f0431001e008800700f9008e0118417002201f2010c3b3113208a2001c141062a0454044828c8003000c2348001000603dc17084cf015e14ea000c0030002008401280ab06de09f419180d3005a04ac0328345011e06ac0ff402580060272010c0030002))) (q (ReplayFast.packedGroup 3 0x98c033400381d605ec00b8369001206441ec800302b900260008004800f088c000c001081e00c2000c0310002087c005800702b20a7c19c813f0646003c03c80750012006402a800d03b2086407a824c801b005402080dd00750026007807500f2002414f8159067204fc17d800d00260764008821b078200f4071804502e1003619c813f05f6005400680dd069e01bc0b8400f8192009a004c29f02b20ce409f83230686026c1b480c50036023403f811700520144036821707fe0dd401981d9002a010404040078062002c10f8001050a0ce409f82fb06de08c400383e90012003c45e80e302e1001e14d8231027e) (q (ReplayFast.packedGroup 2 0xa003c007002e103c00440078686000c191800901a606441b4806707b204ac03f810d012601241058213022a013a001c003005a103c003400382f6005c0018009001603ac076815500ce02a4086400b8012000c0aa80ed01d605ec00b83430646003419a800b003a0132006c2810012000c005c17b002e) (ReplayFast.packedGroup 1 0xc00088bb081500061fd83bb0002001c1dd82e10009001e025845c800b00bc0c484708007123c1708494800300040018017081e0012001c0070056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13370 : (runProg 6 (evenMask 217) (s13370,get4 s13370 0) p13370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h15 h16 h23 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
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
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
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
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s13370 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6994 u6 6) u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1923 u69 69) u117 117),Z3862,(R (R Z5413 u117 117) u124 124)⟩,⟨(R Z490 u76 76),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z4494 u100 100) u115 115),(R Z5615 u124 124)⟩,⟨Z1108,(R u57 Z2940 57),(R (R Z4872 u76 76) u117 117),Z6004⟩,⟨(R (R Z1443 u76 76) u124 124),Z3351,(R (R Z5045 u114 114) u124 124),Z6731⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7130 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z2018 71),(R (R u5 Z3975 5) u76 76),(R Z5441 u124 124)⟩,⟨Z683,(R u126 Z2393 126),(R (R Z4745 u76 76) u114 114),(R Z5652 u124 124)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R u126 (R u121 Z2997 121) 126),(R Z4940 u100 100),(R Z6212 u37 37)⟩,⟨(R (R Z1579 u15 15) u23 23),Z3503,(R Z5266 u124 124),(R Z6771 u13 13)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7219,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z2095 57),Z4058,(R Z5505 u117 117)⟩,⟨(R u65 Z849 65),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4794 u76 76) u115 115),(R (R Z5697 u100 100) u114 114)⟩,⟨(R u121 Z1270 121),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4966 u93 93),(R Z6452 u21 21)⟩,⟨(R Z1658 u80 80),Z3613,(R Z5321 u114 114),(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z7377 u13 13) u37 37),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u108 Z2173 108),(R Z4298 u117 117),(R Z5550 u93 93)⟩,⟨(R Z969 u115 115),(R u62 (R u54 Z2777 54) 62),(R (R Z4825 u76 76) u93 93),(R Z5831 u115 115)⟩,⟨Z1341,Z3258,(R (R Z5000 u100 100) u124 124),(R Z6632 u37 37)⟩,⟨(R (R Z1762 u100 100) u114 114),Z3750,Z5351,Z6882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1957,Z3868,(R Z5421 u93 93)⟩,⟨(R (R (R Z515 u3 3) u9 9) u15 15),(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R Z4654 u115 115),(R Z5630 u124 124)⟩,⟨(R Z1126 u118 118),(R u57 Z2947 57),(R (R Z4887 u76 76) u124 124),Z6018⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),Z3357,(R Z5053 u117 117),Z6741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z2041,(R (R Z4002 u76 76) u100 100),(R Z5460 u117 117)⟩,⟨Z696,Z2404,(R Z4750 u76 76),(R (R Z5666 u100 100) u114 114)⟩,⟨(R u84 Z1220 84),(R u57 Z3021 57),Z4945,(R Z6252 u13 13)⟩,⟨(R (R Z1600 u79 79) u93 93),Z3550,(R Z5281 u117 117),(R Z6794 u21 21)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z7250 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z2119 121),(R Z4098 u114 114),(R Z5511 u93 93)⟩,⟨(R u65 Z856 65),(R u108 Z2491 108),(R (R Z4799 u76 76) u93 93),(R (R Z5738 u114 114) u115 115)⟩,⟨(R Z1282 u93 93),(R u126 Z3198 126),(R Z4972 u93 93),(R Z6476 u21 21)⟩,⟨(R u65 Z1695 65),Z3620,(R Z5327 u93 93),(R Z6845 u28 28)⟩⟩,⟨⟨⟨Z452,Z7613,Z452,Z452⟩,Z2189,(R (R u5 Z4355 5) u117 117),(R (R (R Z5573 u93 93) u114 114) u117 117)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u62 (R u54 Z2790 54) 62),(R (R Z4834 u76 76) u117 117),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨Z1372,(R u126 (R u120 Z3292 120) 126),(R Z5016 u115 115),(R Z6713 u6 6)⟩,⟨(R (R Z1815 u100 100) u115 115),Z3762,Z5366,(R Z6896 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7088,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1965,Z3882,(R (R Z5426 u93 93) u115 115)⟩,⟨Z548,Z2346,(R (R (R u5 Z4695 5) u115 115) u117 117),Z5637⟩,⟨(R u71 Z1167 71),(R u121 Z2954 121),(R (R (R Z4894 u76 76) u115 115) u117 117),Z6138⟩,⟨(R u126 Z1544 126),Z3425,(R (R Z5229 u93 93) u114 114),(R Z6748 u13 13)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7149,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u120 Z2070 120),(R Z4018 u76 76),(R Z5475 u114 114)⟩,⟨(R u16 Z771 16),Z2430,(R (R Z4785 u76 76) u93 93),(R (R Z5681 u100 100) u114 114)⟩,⟨(R u120 Z1224 120),(R u57 Z3033 57),(R Z4950 u124 124),(R Z6268 u13 13)⟩,⟨(R (R Z1605 u79 79) u93 93),Z3569,(R (R Z5301 u114 114) u124 124),Z6811⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7271,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z2126 121),Z4218,(R (R Z5519 u93 93) u124 124)⟩,⟨(R u84 Z892 84),(R u57 Z2512 57),(R (R Z4809 u76 76) u117 117),(R (R Z5748 u117 117) u124 124)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u126 Z3206 126),Z4981,Z6532⟩,⟨(R u65 Z1704 65),Z3689,(R Z5340 u100 100),Z6860⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u9 9),(R Z7738 u28 28),(R (R Z461 u2 2) u9 9),(R (R Z461 u2 2) u9 9)⟩,(R Z2213 u44 44),(R (R (R u5 Z4407 5) u93 93) u117 117),(R (R Z5594 u100 100) u117 117)⟩,⟨(R u84 Z1017 84),(R u120 Z2859 120),(R (R (R Z4845 u76 76) u100 100) u117 117),Z5964⟩,⟨Z1389,(R u126 (R u120 Z3305 120) 126),(R Z5025 u117 117),(R Z6718 u6 6)⟩,⟨Z1831,Z3823,(R Z5380 u124 124),(R (R Z6911 u6 6) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7111 u21 21),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1975 u118 118),(R u5 Z3939 5),Z5433⟩,⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R u126 Z2386 126),(R Z4736 u76 76),(R Z5642 u114 114)⟩,⟨(R u71 Z1175 71),(R u121 Z2960 121),(R Z4933 u117 117),(R Z6188 u21 21)⟩,⟨Z1554,Z3471,(R (R Z5252 u100 100) u114 114),Z6757⟩⟩,⟨⟨⟨Z292,Z7164,Z292,Z292⟩,(R Z2078 u100 100),(R (R Z4030 u76 76) u115 115),(R (R Z5494 u114 114) u115 115)⟩,⟨(R u16 (R (R Z780 u8 8) u15 15) 16),Z2444,(R Z4789 u76 76),(R (R Z5691 u100 100) u124 124)⟩,⟨(R u57 Z1239 57),(R u121 Z3060 121),Z4959,(R Z6404 u21 21)⟩,⟨Z1633,Z3589,Z5314,(R Z6818 u21 21)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z7324 u13 13),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z2160 u44 44) u58 58),(R Z4266 u100 100),(R Z5535 u93 93)⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R Z2584 u52 52) u58 58),(R (R Z4819 u76 76) u93 93),(R Z5778 u114 114)⟩,⟨Z1337,(R (R Z3232 u61 61) u64 64),(R Z4989 u124 124),(R (R Z6548 u28 28) u37 37)⟩,⟨Z1743,Z3713,Z5345,Z6866⟩⟩,⟨⟨⟨Z486,Z7777,Z486,Z486⟩,(R u108 Z2222 108),(R Z4474 u100 100),(R Z5606 u124 124)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u120 (R u116 Z2910 116) 120),(R (R Z4862 u76 76) u114 114),(R Z5992 u28 28)⟩,⟨Z1393,Z3326,(R Z5038 u117 117),(R Z6724 u6 6)⟩,⟨Z1902,Z3858,(R Z5397 u114 114),(R (R Z6925 u6 6) u13 13)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7002 u6 6),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1924,Z3863,(R Z5414 u117 117)⟩,⟨(R Z492 u76 76),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R Z4506 u100 100) u124 124),Z5616⟩,⟨Z1110,(R u57 Z2941 57),(R (R Z4881 u76 76) u124 124),(R Z6008 u37 37)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z3352,(R Z5046 u114 114),(R Z6732 u13 13)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7131 u28 28) u37 37),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z2019 71),(R Z3986 u76 76),Z5442⟩,⟨Z684,(R u126 Z2394 126),(R (R Z4746 u76 76) u115 115),(R Z5656 u100 100)⟩,⟨(R u120 Z1212 120),(R u126 (R u121 Z2998 121) 126),Z4941,Z6216⟩,⟨Z1586,Z3505,(R Z5271 u114 114),(R Z6772 u13 13)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7230 u21 21),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z2112 121),(R Z4074 u100 100),(R Z5508 u124 124)⟩,⟨(R u65 Z851 65),(R u108 Z2481 108),(R (R Z4795 u76 76) u117 117),(R (R (R Z5703 u100 100) u117 117) u124 124)⟩,⟨(R u121 Z1271 121),(R u126 (R u121 Z3151 121) 126),(R Z4968 u93 93),(R Z6460 u21 21)⟩,⟨(R u65 Z1689 65),Z3615,(R Z5322 u115 115),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7378 u13 13),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u108 Z2175 108),(R Z4306 u124 124),(R (R Z5561 u93 93) u115 115)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u62 (R u54 Z2780 54) 62),(R Z4828 u76 76),(R (R Z5839 u114 114) u117 117)⟩,⟨Z1358,Z3259,(R Z5008 u117 117),Z6634⟩,⟨Z1773,Z3756,(R (R Z5357 u100 100) u114 114),(R Z6893 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7050,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1959,Z3875,(R Z5422 u93 93)⟩,⟨(R (R (R Z519 u3 3) u9 9) u15 15),Z2336,(R (R (R u5 Z4675 5) u114 114) u115 115),Z5631⟩,⟨(R Z1127 u118 118),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4888 u76 76),Z6020⟩,⟨(R u126 Z1539 126),Z3413,(R Z5204 u117 117),(R Z6742 u37 37)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7145,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z4006 u76 76),Z5463⟩,⟨Z703,Z2407,(R (R Z4778 u76 76) u114 114),(R (R Z5668 u100 100) u117 117)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u57 Z3022 57),(R Z4946 u114 114),(R (R Z6256 u13 13) u28 28)⟩,⟨(R (R Z1602 u79 79) u93 93),Z3563,(R Z5294 u117 117),Z6801⟩⟩,⟨⟨⟨(R u71 Z329 71),Z7265,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z2121 121),(R Z4106 u117 117),(R Z5513 u93 93)⟩,⟨Z864,(R u108 Z2497 108),(R Z4800 u76 76),(R (R Z5739 u114 114) u117 117)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 Z3199 126),(R (R Z4973 u93 93) u114 114),(R Z6484 u21 21)⟩,⟨(R u65 Z1698 65),Z3649,(R (R Z5334 u93 93) u114 114),(R Z6847 u28 28)⟩⟩,⟨⟨⟨Z453,(R Z7653 u21 21),Z453,Z453⟩,Z2207,(R (R Z4374 u93 93) u100 100),(R (R Z5583 u93 93) u117 117)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u62 (R u54 Z2792 54) 62),(R (R Z4836 u76 76) u124 124),(R Z5956 u6 6)⟩,⟨Z1373,(R u126 Z3293 126),(R Z5019 u124 124),(R Z6714 u6 6)⟩,⟨Z1819,Z3763,(R Z5369 u117 117),(R Z6904 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7090,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1968,(R (R u5 Z3895 5) u76 76),(R (R Z5427 u93 93) u117 117)⟩,⟨(R u16 Z551 16),(R u126 Z2377 126),(R (R u5 Z4707 5) u115 115),(R (R Z5638 u114 114) u115 115)⟩,⟨(R u71 Z1169 71),(R u121 Z2956 121),(R (R Z4900 u76 76) u117 117),Z6142⟩,⟨(R u126 Z1545 126),Z3427,(R (R Z5231 u93 93) u117 117),(R Z6752 u21 21)⟩⟩,⟨⟨⟨Z286,(R Z7152 u37 37),Z286,Z286⟩,Z2071,(R Z4022 u76 76),(R Z5476 u115 115)⟩,⟨(R u16 Z774 16),Z2433,(R Z4786 u76 76),(R (R Z5683 u100 100) u117 117)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u57 Z3034 57),Z4951,(R (R Z6272 u13 13) u37 37)⟩,⟨Z1606,Z3570,(R Z5302 u114 114),(R Z6812 u37 37)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7273,(R u71 Z363 71),(R u71 Z363 71)⟩,Z2136,(R Z4230 u114 114),(R Z5520 u93 93)⟩,⟨(R u84 Z901 84),(R u57 Z2518 57),(R Z4812 u76 76),(R Z5768 u114 114)⟩,⟨Z1317,(R u126 Z3209 126),Z4983,(R Z6536 u28 28)⟩,⟨Z1712,Z3707,Z5341,Z6862⟩⟩,⟨⟨⟨(R (R Z462 u2 2) u9 9),(R Z7741 u28 28),(R (R Z462 u2 2) u9 9),(R (R Z462 u2 2) u9 9)⟩,(R Z2214 u44 44),(R Z4422 u100 100),(R (R Z5596 u100 100) u124 124)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u120 Z2860 120),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z5968 u13 13)⟩,⟨Z1390,(R u126 Z3306 126),(R Z5034 u124 124),(R (R Z6719 u6 6) u21 21)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3830,(R Z5384 u114 114),(R Z6912 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7123,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1976 u118 118),(R u5 Z3947 5),Z5435⟩,⟨(R (R Z650 u69 69) u93 93),(R u126 Z2388 126),(R (R Z4737 u76 76) u93 93),(R (R Z5643 u115 115) u117 117)⟩,⟨Z1182,(R u121 Z2962 121),Z4937,Z6202⟩,⟨Z1557,Z3472,(R (R Z5254 u100 100) u117 117),(R Z6758 u37 37)⟩⟩,⟨⟨⟨Z293,Z7166,Z293,Z293⟩,Z2083,(R (R Z4034 u76 76) u117 117),(R (R Z5495 u114 114) u117 117)⟩,⟨(R u65 Z843 65),(R Z2451 u79 79),(R Z4791 u76 76),(R (R (R Z5693 u100 100) u114 114) u115 115)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4960 u114 114),Z6422⟩,⟨Z1637,Z3591,Z5316,(R Z6821 u21 21)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7325 u13 13),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z4274,(R (R Z5536 u93 93) u114 114)⟩,⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),Z2632,(R (R (R Z4820 u76 76) u93 93) u114 114),(R Z5791 u115 115)⟩,⟨Z1338,(R (R Z3233 u61 61) u64 64),Z4990,(R Z6568 u28 28)⟩,⟨Z1756,Z3715,(R Z5346 u114 114),(R Z6871 u37 37)⟩⟩,⟨⟨⟨(R Z487 u76 76),Z7798,(R Z487 u76 76),(R Z487 u76 76)⟩,Z2241,(R Z4478 u100 100),Z5607⟩,⟨Z1076,(R u120 (R u116 Z2921 116) 120),(R (R Z4863 u76 76) u115 115),Z5996⟩,⟨(R u84 Z1422 84),Z3333,Z5041,(R Z6726 u6 6)⟩,⟨(R Z1919 u69 69),Z3859,(R Z5399 u117 117),(R Z6964 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7043 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1951,Z3864,(R Z5418 u93 93)⟩,⟨Z503,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z4510 u100 100),(R Z5619 u114 114)⟩,⟨(R Z1124 u118 118),(R u57 Z2945 57),(R (R Z4883 u76 76) u114 114),Z6010⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z3353,(R (R Z5047 u115 115) u117 117),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7132 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z2023 71),(R (R Z3994 u76 76) u93 93),(R (R Z5448 u100 100) u114 114)⟩,⟨Z686,Z2401,(R (R Z4747 u76 76) u117 117),(R (R Z5657 u100 100) u114 114)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u57 Z3019 57),Z4942,(R Z6244 u13 13)⟩,⟨Z1588,Z3545,(R Z5273 u117 117),(R (R Z6773 u13 13) u37 37)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7248 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z2115 121),Z4078,(R (R Z5509 u93 93) u100 100)⟩,⟨(R u65 Z853 65),(R u108 Z2485 108),(R (R Z4797 u76 76) u124 124),(R (R Z5704 u100 100) u117 117)⟩,⟨(R u121 Z1276 121),(R u126 (R u121 Z3156 121) 126),(R Z4969 u93 93),(R Z6468 u21 21)⟩,⟨(R u65 Z1692 65),Z3616,(R Z5323 u117 117),(R (R Z6842 u28 28) u37 37)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7590 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u108 Z2177 108),(R Z4322 u100 100),(R Z5565 u93 93)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u62 (R u54 Z2781 54) 62),(R Z4830 u76 76),(R (R Z5841 u114 114) u124 124)⟩,⟨Z1360,Z3260,(R Z5010 u124 124),Z6636⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z3757,(R (R Z5359 u100 100) u117 117),(R Z6894 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7061 u13 13),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1961,Z3880,(R Z5423 u93 93)⟩,⟨(R (R Z541 u76 76) u79 79),Z2342,(R (R Z4686 u114 114) u124 124),(R Z5632 u114 114)⟩,⟨(R Z1128 u118 118),(R u121 Z2949 121),(R (R (R Z4890 u76 76) u114 114) u117 117),(R (R Z6056 u6 6) u21 21)⟩,⟨(R u126 Z1541 126),Z3415,(R Z5216 u114 114),Z6743⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z7146 u37 37),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,Z2058,(R Z4010 u76 76),(R Z5467 u114 114)⟩,⟨(R Z704 u80 80),(R (R Z2423 u15 15) u39 39),(R (R Z4780 u76 76) u117 117),(R (R Z5674 u100 100) u114 114)⟩,⟨Z1222,(R u57 Z3031 57),(R Z4947 u115 115),(R Z6260 u13 13)⟩,⟨(R (R Z1603 u79 79) u93 93),Z3564,(R (R Z5298 u114 114) u115 115),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7267,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z2123 121),(R Z4206 u100 100),(R Z5514 u93 93)⟩,⟨Z882,(R Z2504 u80 80),(R Z4806 u76 76),(R (R Z5741 u114 114) u124 124)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 Z3202 126),(R (R Z4975 u93 93) u117 117),(R Z6492 u21 21)⟩,⟨(R u65 Z1701 65),Z3654,(R (R Z5336 u93 93) u117 117),Z6849⟩⟩,⟨⟨⟨Z456,(R Z7712 u37 37),Z456,Z456⟩,(R Z2210 u44 44),(R (R (R u5 Z4399 5) u93 93) u114 114),(R (R Z5586 u93 93) u124 124)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2825,(R Z4837 u76 76),Z5958⟩,⟨Z1384,(R u126 Z3294 126),Z5020,(R (R Z6715 u6 6) u13 13)⟩,⟨Z1822,Z3776,(R Z5377 u115 115),(R Z6909 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1971 u118 118),(R u5 Z3899 5),(R (R Z5429 u93 93) u124 124)⟩,⟨(R u16 Z557 16),(R u126 Z2380 126),(R (R (R u5 Z4715 5) u117 117) u124 124),(R (R Z5639 u114 114) u117 117)⟩,⟨(R u71 Z1171 71),(R u121 Z2957 121),(R (R Z4903 u76 76) u124 124),Z6144⟩,⟨(R u126 Z1546 126),Z3428,(R Z5241 u114 114),(R Z6754 u28 28)⟩⟩,⟨⟨⟨Z287,Z7153,Z287,Z287⟩,(R u120 Z2072 120),(R (R u5 Z4023 5) u76 76),Z5487⟩,⟨(R u16 Z777 16),Z2438,(R (R Z4787 u76 76) u100 100),(R (R Z5687 u100 100) u114 114)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u121 Z3056 121),Z4953,(R Z6284 u13 13)⟩,⟨(R u16 Z1614 16),Z3572,(R (R Z5308 u117 117) u124 124),Z6813⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7275,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4238 u117 117),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨(R u84 Z902 84),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z4813 u76 76) u93 93),(R (R Z5774 u114 114) u115 115)⟩,⟨Z1326,(R u126 (R Z3210 u118 118) 126),(R Z4985 u114 114),(R Z6542 u28 28)⟩,⟨Z1723,Z3708,Z5342,(R Z6863 u37 37)⟩⟩,⟨⟨⟨Z476,(R (R Z7748 u28 28) u37 37),Z476,Z476⟩,(R u108 Z2220 108),Z4426,(R Z5602 u114 114)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2877 u115 115) u117 117),(R (R Z4855 u76 76) u117 117),(R Z5984 u21 21)⟩,⟨Z1391,Z3318,(R Z5036 u114 114),(R (R Z6721 u6 6) u28 28)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3833,(R Z5386 u117 117),(R Z6916 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7128 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z2007 71),(R (R u5 Z3955 5) u115 115),(R Z5437 u114 114)⟩,⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R u126 Z2390 126),(R Z4738 u76 76),(R (R Z5648 u117 117) u124 124)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R u121 Z2963 121),(R Z4938 u93 93),Z6204⟩,⟨Z1560,Z3498,(R Z5262 u114 114),Z6759⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7180 u13 13),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z2086 57),(R (R Z4042 u76 76) u124 124),(R (R Z5499 u115 115) u117 117)⟩,⟨(R u65 Z845 65),Z2454,(R Z4792 u76 76),(R (R (R Z5694 u100 100) u114 114) u117 117)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4962 u117 117),Z6424⟩,⟨(R Z1655 u80 80),Z3593,Z5317,(R Z6822 u21 21)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z7355 u13 13) u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u108 Z2164 108),(R (R u5 Z4291 5) u114 114),(R (R Z5538 u93 93) u117 117)⟩,⟨(R u84 Z945 84),(R Z2634 u52 52),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z5803 u114 114) u117 117)⟩,⟨Z1339,(R (R Z3234 u61 61) u64 64),(R (R Z4996 u100 100) u114 114),(R Z6580 u37 37)⟩,⟨(R Z1760 u100 100),Z3716,(R Z5348 u117 117),Z6875⟩⟩,⟨⟨⟨(R Z488 u76 76),Z7824,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u108 Z2269 108),(R Z4486 u100 100),(R Z5611 u114 114)⟩,⟨(R u54 Z1089 54),(R u120 (R u116 Z2923 116) 120),(R (R Z4866 u76 76) u124 124),Z5998⟩,⟨(R u84 Z1425 84),Z3337,(R (R Z5042 u114 114) u115 115),(R Z6728 u6 6)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3860,(R (R Z5404 u114 114) u117 117),(R Z6985 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7046,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1954,Z3866,(R Z5420 u93 93)⟩,⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z2295,(R u5 Z4595 5),(R Z5621 u117 117)⟩,⟨(R Z1125 u118 118),(R u57 Z2946 57),(R (R Z4885 u76 76) u117 117),Z6012⟩,⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),Z3355,(R (R Z5052 u117 117) u124 124),Z6740⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z2030,(R Z3998 u76 76),(R (R Z5450 u100 100) u117 117)⟩,⟨Z695,Z2402,(R (R Z4749 u76 76) u124 124),(R (R Z5659 u100 100) u117 117)⟩,⟨(R u84 Z1219 84),(R u57 Z3020 57),Z4944,(R (R Z6248 u13 13) u21 21)⟩,⟨Z1597,Z3547,(R Z5279 u114 114),(R Z6774 u13 13)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7249 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z2117 121),Z4082,(R Z5510 u93 93)⟩,⟨(R u65 Z854 65),(R u108 Z2486 108),(R Z4798 u76 76),(R Z5736 u124 124)⟩,⟨(R u121 Z1277 121),(R u126 Z3195 126),(R Z4971 u93 93),(R (R Z6472 u21 21) u37 37)⟩,⟨(R u65 Z1694 65),Z3619,Z5326,(R Z6843 u28 28)⟩⟩,⟨⟨⟨Z440,(R Z7612 u37 37),Z440,Z440⟩,Z2187,(R Z4350 u115 115),(R (R Z5566 u93 93) u114 114)⟩,⟨(R u84 Z1004 84),(R u62 (R u54 Z2789 54) 62),(R (R Z4832 u76 76) u114 114),(R (R Z5848 u117 117) u124 124)⟩,⟨(R Z1364 u28 28),Z3261,(R Z5015 u114 114),Z6642⟩,⟨(R (R Z1814 u100 100) u115 115),Z3760,(R (R Z5361 u100 100) u124 124),(R (R Z6895 u6 6) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7065 u13 13),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1963,Z3881,(R (R Z5425 u93 93) u114 114)⟩,⟨(R u16 Z547 16),Z2344,(R (R (R u5 Z4687 5) u114 114) u124 124),(R Z5634 u117 117)⟩,⟨(R u71 Z1163 71),(R u121 Z2953 121),(R (R (R Z4892 u76 76) u114 114) u124 124),(R Z6076 u6 6)⟩,⟨(R u126 Z1542 126),Z3422,(R Z5218 u117 117),Z6745⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z7147,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u120 Z2059 120),(R Z4014 u76 76),Z5472⟩,⟨(R u16 Z770 16),Z2428,(R Z4784 u76 76),(R (R Z5676 u100 100) u117 117)⟩,⟨(R u120 Z1223 120),(R u57 Z3032 57),(R Z4948 u117 117),(R Z6264 u13 13)⟩,⟨(R Z1604 u79 79),Z3566,(R (R Z5299 u114 114) u117 117),Z6810⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z7269,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,(R u121 Z2125 121),Z4214,(R (R Z5517 u93 93) u117 117)⟩,⟨(R u84 Z891 84),(R u57 Z2509 57),(R (R Z4807 u76 76) u114 114),(R Z5742 u114 114)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u126 Z3203 126),(R (R Z4977 u93 93) u124 124),(R Z6512 u37 37)⟩,⟨(R u65 Z1703 65),Z3656,(R Z5339 u93 93),Z6853⟩⟩,⟨⟨⟨Z459,(R (R Z7735 u28 28) u37 37),Z459,Z459⟩,(R Z2212 u44 44),(R (R Z4402 u93 93) u115 115),(R (R Z5592 u100 100) u114 114)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2836,(R (R (R Z4843 u76 76) u100 100) u114 114),Z5962⟩,⟨Z1388,(R u126 (R u120 Z3304 120) 126),(R Z5023 u114 114),(R Z6717 u6 6)⟩,⟨Z1825,Z3789,(R Z5378 u117 117),(R Z6910 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1974 u118 118),(R u5 Z3923 5),Z5432⟩,⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R u126 Z2382 126),(R Z4735 u76 76),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u71 Z1172 71),(R u121 Z2959 121),(R Z4931 u114 114),(R Z6148 u37 37)⟩,⟨Z1553,Z3430,(R Z5243 u117 117),Z6756⟩⟩,⟨⟨⟨Z290,(R Z7158 u37 37),Z290,Z290⟩,(R u120 Z2076 120),(R (R Z4026 u76 76) u114 114),(R Z5488 u114 114)⟩,⟨(R u16 (R (R Z779 u8 8) u15 15) 16),Z2439,(R Z4788 u76 76),(R (R Z5689 u100 100) u117 117)⟩,⟨Z1235,(R u121 Z3057 121),(R Z4954 u100 100),(R Z6292 u13 13)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3575,(R Z5313 u93 93),Z6815⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7278 u37 37),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4246 u124 124),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩,⟨(R u84 Z904 84),(R u54 Z2579 54),(R (R Z4816 u76 76) u93 93),(R (R Z5775 u114 114) u117 117)⟩,⟨Z1336,Z3231,(R Z4987 u117 117),(R Z6544 u28 28)⟩,⟨Z1726,Z3710,Z5344,Z6864⟩⟩,⟨⟨⟨Z485,(R Z7751 u28 28),Z485,Z485⟩,(R u108 Z2221 108),(R (R u5 Z4447 5) u114 114),(R Z5604 u117 117)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u120 (R u116 Z2909 116) 120),(R (R Z4857 u76 76) u124 124),(R Z5990 u28 28)⟩,⟨Z1392,Z3322,(R Z5037 u115 115),(R Z6723 u6 6)⟩,⟨Z1899,Z3854,(R Z5393 u117 117),(R (R (R Z6922 u6 6) u13 13) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7129 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z2016 71),(R Z3974 u76 76),(R Z5439 u117 117)⟩,⟨Z652,(R u126 Z2391 126),(R Z4743 u76 76),(R Z5649 u117 117)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R u121 Z2964 121),Z4939,Z6208⟩,⟨Z1566,Z3501,(R Z5264 u117 117),Z6761⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7183 u13 13),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z2089 57),(R Z4046 u76 76),(R Z5502 u115 115)⟩,⟨(R u65 Z847 65),(R u16 Z2463 16),(R (R Z4793 u76 76) u114 114),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4965,(R Z6428 u37 37)⟩,⟨(R Z1656 u80 80),Z3610,Z5318,Z6832⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7370 u13 13),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u108 Z2166 108),(R Z4294 u115 115),(R (R Z5547 u93 93) u117 117)⟩,⟨(R u84 Z948 84),(R Z2637 u52 52),(R (R (R Z4824 u76 76) u93 93) u124 124),(R Z5818 u115 115)⟩,⟨Z1340,Z3257,(R (R Z4998 u100 100) u117 117),Z6602⟩,⟨(R (R Z1761 u100 100) u114 114),Z3733,(R Z5350 u124 124),Z6877⟩⟩,⟨⟨(R Z489 u76 76),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z4490 u100 100) u114 114),(R Z5613 u117 117)⟩,⟨Z1105,(R u120 (R Z2928 u118 118) 120),(R Z4867 u76 76),Z6002⟩,⟨(R u84 Z1431 84),Z3341,(R (R Z5043 u114 114) u117 117),(R Z6730 u6 6)⟩,⟨(R (R Z1921 u69 69) u117 117),Z3861,(R (R Z5408 u115 115) u117 117),(R (R Z6992 u6 6) u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13370 ok13370)
