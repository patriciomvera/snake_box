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
private def s16844 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7114129466) (lf 548869) (lf 548869)) (node (lf 135802505322663) (lf 101166211055654) (lf 135802505322663) (lf 135802505322663)) (lf 2007251) (lf 85769020735512)) (node (node (lf 1433745) (lf 8053932104) (lf 1433745) (lf 1433745)) (lf 954875284410613892) (lf 3219847) (lf 7822194192156302082076)) (node (node (lf 237593) (lf 138000119021610) (lf 237593) (lf 237593)) (lf 123709085556881) (lf 3359067) (lf 85769021341724)) (node (node (lf 103915460059301) (lf 7674638242969750470664) (lf 103915460059301) (lf 103915460059301)) (lf 14832804045) (lf 810742499986800684) (lf 1144013269854912564))) (node (node (node (lf 1597603) (lf 139646433263674) (lf 1597603) (lf 1597603)) (node (lf 172627285393450) (lf 14899724438) (lf 172627285393450) (lf 172627285393450)) (lf 8121147495) (lf 98962757812248)) (node (node (lf 10134659219) (lf 1008922871475208276) (lf 10134659219) (lf 10134659219)) (lf 44535120437257) (lf 3293453) (lf 810733702887145500)) (node (node (lf 12013887651) (lf 134703463219270) (lf 12013887651) (lf 12013887651)) (lf 14430134419) (lf 3424627) (lf 94564711465004)) (node (node (lf 1450033) (lf 84672462815244) (lf 1450033) (lf 1450033)) (lf 23623114832) (lf 98965375107124) (lf 981883682867068980))) (node (node (node (lf 13221798021) (lf 963875880085143616) (lf 13221798021) (lf 13221798021)) (node (lf 1581121) (lf 882806693846089776) (lf 1581121) (lf 1581121)) (lf 2089211) (lf 105561169854488)) (node (node (lf 117110136283283) (lf 1008926170010091610) (lf 117110136283283) (lf 117110136283283)) (lf 981897982089117834) (lf 3424565) (lf 864776898415689756)) (node (node (lf 12282355879) (lf 1103490773510832196) (lf 12282355879) (lf 12282355879)) (lf 188024407908434) (lf 3441023) (lf 1008900881376870444)) (node (node (lf 12953460881) (lf 936831195797913620) (lf 12953460881) (lf 12953460881)) (lf 56631493189671) (lf 116557561364538) (lf 864791190724673590))) (node (node (node (lf 1207006483456303108) (lf 1008918473160097864) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 14161584323) (lf 141304358756543) (lf 119853479051288)) (node (node (lf 119857237680266) (lf 139646433427558) (lf 119857237680266) (lf 119857237680266)) (lf 14027448519) (lf 3211591) (lf 8043744272225569259548)) (node (node (lf 58827831877675) (lf 792716006916489224) (lf 58827831877675) (lf 58827831877675)) (lf 190221619183690) (lf 9329115160) (lf 98962757861428)) (node (node (lf 101716973740181) (lf 7231916391796985692180) (lf 101716973740181) (lf 101716973740181)) (lf 69826438324327) (lf 123154362826848) (lf 100062672486454)))) (node (node (node (node (lf 1138821) (lf 112156897542202) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 122056931983398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2023635) (lf 918828887084204056)) (node (node (lf 1695879) (lf 954875279242330188) (lf 1695879) (lf 1695879)) (lf 47833655337027) (lf 3449251) (lf 774704904928591900)) (node (node (lf 6509797401) (lf 138001863852100) (lf 6509797401) (lf 6509797401)) (lf 1728595) (lf 3408225) (lf 7822230229749414133804)) (node (node (lf 792728653582860428) (lf 936849886690279432) (lf 792728653582860428) (lf 792728653582860428)) (lf 123710025195735) (lf 94567328596012) (lf 918833286741590068))) (node (node (node (lf 2483101701) (lf 139646433312826) (lf 2483101701) (lf 2483101701)) (node (lf 12685058221) (lf 1071964473520930884) (lf 12685058221) (lf 12685058221)) (lf 8523800663) (lf 1144013269854748696)) (node (node (lf 10403111059) (lf 116556286427220) (lf 10403111059) (lf 10403111059)) (lf 1663051) (lf 3440925) (lf 819740901202378780)) (node (node (lf 55528894341157) (lf 1130496975964553252) (lf 55528894341157) (lf 55528894341157)) (lf 186922681647124) (lf 3408249) (lf 8043699245025388494892)) (node (node (lf 11879702701) (lf 891795198987255820) (lf 11879702701) (lf 11879702701)) (lf 17248821471) (lf 1008905281637974068) (lf 98964100382772))) (node (node (node (lf 1630343) (lf 981890279936835648) (lf 1630343) (lf 1630343)) (node (lf 141300197744825) (lf 130854635896942) (lf 141300197744825) (lf 141300197744825)) (lf 2056381) (lf 8053653528)) (node (node (lf 810733704834072708) (lf 1144034160576069722) (lf 810733704834072708) (lf 810733704834072708)) (lf 114912724082829) (lf 3408183) (lf 85769960620060)) (node (node (lf 1450151) (lf 1103496271203270726) (lf 1450151) (lf 1450151)) (lf 14967038151) (lf 94567328481304) (lf 94566053871660)) (node (node (lf 3959873587) (lf 765696608980779028) (lf 3959873587) (lf 3959873587)) (lf 13208400238163494748198) (lf 9060679738) (lf 918834386253217846))) (node (node (node (lf 95118293082253) (lf 116555346772040) (lf 95118293082253) (lf 95118293082253)) (lf 15235342531) (lf 9445881521099734106302) (lf 123152148201496)) (node (node (lf 1946329101) (lf 134702523547656) (lf 1946329101) (lf 1946329101)) (lf 14966972619) (lf 3162443) (lf 981870487519576092)) (node (node (lf 95669055742090) (lf 909809597228335112) (lf 95669055742090) (lf 95669055742090)) (lf 9224371956933029675210) (lf 810733704162213916) (lf 7527136372163099492404)) (node (node (lf 9002839869819446395028) (lf 936849887495585812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139654017433774) (lf 9329000548) (lf 1144014369366786102)))) (node (node (node (node (lf 1204359) (lf 117654858416186) (lf 1204359) (lf 1204359)) (node (lf 106115288719541) (lf 936845489583292464) (lf 106115288719541) (lf 106115288719541)) (lf 1859795) (lf 94566053412888)) (node (node (lf 11879456909) (lf 112157031956556) (lf 11879456909) (lf 11879456909)) (lf 1468229559387742274) (lf 3178761) (lf 810733699665920028)) (node (node (lf 2885984291) (lf 134704134275152) (lf 2885984291) (lf 2885984291)) (lf 6107586627) (lf 3391845) (lf 819749696892747820)) (node (node (lf 12819243183) (lf 936853185225162760) (lf 12819243183) (lf 12819243183)) (lf 140202833862863) (lf 1008900883591462956) (lf 954862083894837300))) (node (node (node (lf 9463472261) (lf 105561169920064) (lf 9463472261) (lf 9463472261)) (node (lf 106115691372719) (lf 122059750555728) (lf 106115691372719) (lf 106115691372719)) (lf 7986667575) (lf 116553870163992)) (node (node (lf 14161240211) (lf 981902374564741206) (lf 14161240211) (lf 14161240211)) (lf 113813212455107) (lf 3227943) (lf 981870486714007580)) (node (node (lf 11611185285) (lf 134702523875376) (lf 11611185285) (lf 11611185285)) (lf 14295916693) (lf 3506553) (lf 9371864818334892130348)) (node (node (lf 11879686289) (lf 101165405667340) (lf 11879686289) (lf 11879686289)) (lf 1153045214564942032) (lf 98965375500340) (lf 1144013269855191092))) (node (node (node (lf 9731907717) (lf 9371954901322555981888) (lf 9731907717) (lf 9731907717)) (node (lf 1153027620231151800) (lf 936857586492899398) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2007261) (lf 112158239719448)) (node (node (lf 954862087519248516) (lf 123153356193888) (lf 954862087519248516) (lf 954862087519248516)) (lf 121510062301325) (lf 3391803) (lf 918820093944234012)) (node (node (lf 12416491657) (lf 693631317555904520) (lf 12416491657) (lf 12416491657)) (lf 16577650839) (lf 105562176487448) (lf 7527091336166825705524)) (node (node (lf 12282388643) (lf 6272631656766815633428) (lf 12282388643) (lf 12282388643)) (lf 61030076604459) (lf 117656804573256) (lf 954863183674900534))) (node (node (node (lf 112710479093893) (lf 119853881704520) (lf 112710479093893) (lf 112710479093893)) (lf 1613893) (lf 17249067233) (lf 7114358808)) (node (node (lf 103914386186381) (lf 134705073684488) (lf 103914386186381) (lf 103914386186381)) (lf 16040845519) (lf 3342673) (lf 1008892085283848220)) (node (node (lf 26941055131685) (lf 747682209665957896) (lf 26941055131685) (lf 26941055131685)) (lf 9224371956382669815962) (lf 954848891969896476) (lf 864790091213045812)) (node (node (lf 170432221601842) (lf 12349292694) (lf 170432221601842) (lf 170432221601842)) (lf 1712305) (lf 9060679786) (lf 918839882200645690)))) (node (node (node (node (lf 1335435) (lf 123152013983802) (lf 1335435) (lf 1335435)) (node (lf 105565532897460) (lf 114361558548560) (lf 105565532897460) (lf 105565532897460)) (lf 2007253) (lf 918833285130780696)) (node (node (lf 14027202705) (lf 112158239965260) (lf 14027202705) (lf 14027202705)) (lf 117661570228358) (lf 3326217) (lf 8264952078723155656732)) (node (node (lf 15235063971) (lf 137999850618918) (lf 15235063971) (lf 15235063971)) (lf 14295916739) (lf 3309935) (lf 94565114003500)) (node (node (lf 16040452267) (lf 675621317361434636) (lf 16040452267) (lf 16040452267)) (lf 140202699579599) (lf 94567328989228) (lf 963869283015376948))) (node (node (node (lf 11074117765) (lf 9371864829330008408128) (lf 11074117765) (lf 11074117765)) (node (lf 105565935550638) (lf 882806693175001126) (lf 105565935550638) (lf 105565935550638)) (lf 25233924214) (lf 8053538840)) (node (node (lf 46732801155093) (lf 117655798054998) (lf 46732801155093) (lf 46732801155093)) (lf 8043708269824413548682) (lf 3211569) (lf 85769960505372)) (node (node (lf 161631833481250) (lf 138001998348358) (lf 161631833481250) (lf 161631833481250)) (lf 14295802005) (lf 3416479) (lf 963864885371519020)) (node (node (lf 11879686289) (lf 765694409957523476) (lf 11879686289) (lf 11879686289)) (lf 15235301538) (lf 100064618414134) (lf 100062269489206))) (node (node (node (lf 1400971) (lf 1144019866924908608) (lf 1400971) (lf 1400971)) (node (lf 1597507) (lf 936857586895552582) (lf 1597507) (lf 1597507)) (lf 2089087) (lf 116555346771992)) (node (node (lf 117659959222406) (lf 8053932132) (lf 117659959222406) (lf 117659959222406)) (lf 990906280989769868) (lf 3408193) (lf 954848889755303964)) (node (node (lf 1450121) (lf 84672462782472) (lf 1450121) (lf 1450121)) (lf 1753300) (lf 123154362794008) (lf 819754095341912116)) (node (node (lf 169328347856932) (lf 7231871355800711905300) (lf 169328347856932) (lf 169328347856932)) (lf 827469) (lf 9060679752) (lf 981884781036519478))) (node (node (node (lf 7526974222789667537028) (lf 6845923400) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 55531042086981) (lf 17248821441) (lf 8053932056)) (node (node (lf 990895282651873428) (lf 1103489670777962516) (lf 990895282651873428) (lf 990895282651873428)) (lf 123709085573325) (lf 3490133) (lf 85768752889884)) (node (node (lf 3020251173) (lf 999890385868472328) (lf 3020251173) (lf 3020251173)) (lf 14832853149) (lf 85770967482396) (lf 954862082686779444)) (node (node (lf 105015777091735) (lf 882795696984981540) (lf 105015777091735) (lf 105015777091735)) (lf 811059) (lf 864776894657298456) (lf 105559827677242))))) (node (node (node (node (node (lf 286739) (lf 139646433034298) (lf 286739) (lf 286739)) (node (lf 135802505322647) (lf 882796796496609318) (lf 135802505322647) (lf 135802505322647)) (lf 2007219) (lf 85769960259608)) (node (node (lf 1695889) (lf 139646433312840) (lf 1695889) (lf 1695889)) (lf 112163408068740) (lf 3252619) (lf 8043555121041219354652)) (node (node (lf 794653) (lf 138000521674800) (lf 794653) (lf 794653)) (lf 14027432081) (lf 3391835) (lf 85769960898588)) (node (node (lf 95119232770189) (lf 104465953783816) (lf 95119232770189) (lf 95119232770189)) (lf 14832803997) (lf 810742500255236140) (lf 7822338320538517733428))) (node (node (node (lf 7158066364012550996100) (lf 7114375226) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953559221) (lf 891820488425783364) (lf 12953559221) (lf 12953559221)) (lf 8121147479) (lf 98962892029976)) (node (node (lf 10403094675) (lf 1008922871877861460) (lf 10403094675) (lf 10403094675)) (lf 1477224663142154308) (lf 3195157) (lf 9371756723147742019612)) (node (node (lf 15235113123) (lf 138001998102598) (lf 15235113123) (lf 15235113123)) (lf 14698569923) (lf 3506547) (lf 94565114118188)) (node (node (lf 20401496108) (lf 738672811656380428) (lf 20401496108) (lf 20401496108)) (lf 15101321437) (lf 98965106786356) (lf 1008905279289163828))) (node (node (node (lf 1122439) (lf 963875880487796800) (lf 1122439) (lf 1122439)) (node (lf 21475369008) (lf 107764891713604) (lf 21475369008) (lf 21475369008)) (lf 2056411) (lf 1144019866924613656)) (node (node (lf 117108525670533) (lf 1008926170412744794) (lf 117108525670533) (lf 117108525670533)) (lf 1679437) (lf 3506485) (lf 9371810766343270563868)) (node (node (lf 819750800901554310) (lf 1103496271069052996) (lf 819750800901554310) (lf 819750800901554310)) (lf 1540295949585891398) (lf 3539327) (lf 1008900881645305900)) (node (node (lf 1466419) (lf 122055858225172) (lf 1466419) (lf 1466419)) (lf 61029808136231) (lf 9328951354) (lf 864791191127326774))) (node (node (node (lf 1207006484530044932) (lf 112156897542216) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 15235326147) (lf 140204310388927) (lf 119853881704472)) (node (node (lf 981870491076804746) (lf 139646433427562) (lf 981870491076804746) (lf 981870491076804746)) (lf 14966989007) (lf 3293511) (lf 963856088875843612)) (node (node (lf 1342130966025822242) (lf 101165137199112) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 23220412498) (lf 774704906874748956) (lf 98963160514612)) (node (node (lf 103916265447573) (lf 882806691967041556) (lf 103916265447573) (lf 103916265447573)) (lf 201218077835366) (lf 123154362843232) (lf 100063612010550)))) (node (node (node (node (lf 1204357) (lf 112157300195386) (lf 1204357) (lf 1204357)) (node (lf 9076626847213796245654) (lf 882798995519864874) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023603) (lf 954857684640038936)) (node (node (lf 1695919) (lf 963882477154910284) (lf 1695919) (lf 1695919)) (lf 56629748359235) (lf 3514795) (lf 774704905868115996)) (node (node (lf 6510092317) (lf 134703463186502) (lf 6510092317) (lf 6510092317)) (lf 5839167571) (lf 3440993) (lf 810742497637990444)) (node (node (lf 846773498580123788) (lf 1071957875511640072) (lf 846773498580123788) (lf 846773498580123788)) (lf 123710025195727) (lf 94567060275244) (lf 918833287144243252))) (node (node (node (lf 1409392645) (lf 139646433427514) (lf 1409392645) (lf 1409392645)) (node (lf 12685058205) (lf 936857584211198022) (lf 12685058205) (lf 12685058205)) (lf 8523800631) (lf 100062269456408)) (node (node (lf 12013723795) (lf 1144030862041186388) (lf 12013723795) (lf 12013723795)) (lf 58829979623499) (lf 3490077) (lf 864776894657544220)) (node (node (lf 11611185315) (lf 134702523777060) (lf 11611185315) (lf 11611185315)) (lf 1531270608053633044) (lf 3424633) (lf 918828888695078956)) (node (node (lf 1450159) (lf 936831195261042700) (lf 1450159) (lf 1450159)) (lf 141302345490641) (lf 98965375451188) (lf 1144013269855141940))) (node (node (node (lf 1122313) (lf 1008911876358930496) (lf 1122313) (lf 1122313)) (node (lf 141300197744817) (lf 891820490707484740) (lf 141300197744817) (lf 141300197744817)) (lf 2105589) (lf 1008918473160097816)) (node (node (lf 954848892909928580) (lf 119854821359706) (lf 954848892909928580) (lf 954848892909928580)) (lf 112713566560397) (lf 3424567) (lf 8043699236229295472668)) (node (node (lf 1368201) (lf 134705074192454) (lf 1368201) (lf 1368201)) (lf 14967038103) (lf 98965106622488) (lf 1144008871808630828)) (node (node (lf 12282405043) (lf 792718206745051156) (lf 12282405043) (lf 12282405043)) (lf 7449960523) (lf 105562176553024) (lf 918834386655871030))) (node (node (node (lf 112710479126669) (lf 117654455763016) (lf 112710479126669) (lf 112710479126669)) (lf 14161633475) (lf 9445881521099733975230) (lf 123152416636952)) (node (node (lf 156132597465100) (lf 1103489669972656136) (lf 156132597465100) (lf 156132597465100)) (lf 16040714443) (lf 3195211) (lf 981870487788011548)) (node (node (lf 94569476931722) (lf 936831194992607240) (lf 94569476931722) (lf 94569476931722)) (lf 9224371956933029675162) (lf 819740903416971292) (lf 7822284277342989189172)) (node (node (lf 9002857884217955877012) (lf 1071957876316946452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2105583) (lf 9060679780) (lf 100063612059702)))) (node (node (node (node (lf 1335431) (lf 119853479051322) (lf 1335431) (lf 1335431)) (node (lf 12416639157) (lf 12752191638) (lf 12416639157) (lf 12416639157)) (lf 1859763) (lf 98959939239960)) (node (node (lf 14026940557) (lf 112157300392012) (lf 14026940557) (lf 14026940557)) (lf 963883583311200390) (lf 3211529) (lf 7527082315773431414812)) (node (node (lf 2886000675) (lf 138002669158480) (lf 2886000675) (lf 2886000675)) (lf 6107586579) (lf 3457383) (lf 819749697295401004)) (node (node (lf 16040468655) (lf 7674728314962298044424) (lf 16040468655) (lf 16040468655)) (lf 122610245099727) (lf 94567060504620) (lf 954862084163272756))) (node (node (node (lf 10000343173) (lf 918839883811356736) (lf 10000343173) (lf 10000343173)) (node (lf 140200686117047) (lf 101166211088422) (lf 140200686117047) (lf 140200686117047)) (lf 17114783959) (lf 123151745237016)) (node (node (lf 1220629) (lf 1008923970986836054) (lf 1220629) (lf 1220629)) (lf 120410416455883) (lf 3309863) (lf 1008892084880883740)) (node (node (lf 12148056197) (lf 16443228344) (lf 12148056197) (lf 12148056197)) (lf 117112149942421) (lf 3539321) (lf 954857685714108460)) (node (node (lf 1450157) (lf 104463940550668) (lf 1450157) (lf 1450157)) (lf 6913040483) (lf 98965107179572) (lf 1144013269855305780))) (node (node (node (lf 79174032212100) (lf 105559962189888) (lf 79174032212100) (lf 79174032212100)) (node (lf 1153027620231151792) (lf 1071965575314260038) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2007229) (lf 1144026463994478616)) (node (node (lf 118209782145171) (lf 123153356243040) (lf 118209782145171) (lf 118209782145171)) (lf 121509793800333) (lf 3440955) (lf 9371864809538799108124)) (node (node (lf 1515685) (lf 7674476113383164837896) (lf 1515685) (lf 1515685)) (lf 9076798001593970114710) (lf 9060286488) (lf 7896026217641687826484)) (node (node (lf 12282388627) (lf 6493992585651732906004) (lf 12282388627) (lf 12282388627)) (lf 876645) (lf 123154362794056) (lf 963870382527004726))) (node (node (node (lf 112711552835717) (lf 123152013983816) (lf 112711552835717) (lf 112711552835717)) (lf 46734412161093) (lf 17249067201) (lf 8053882904)) (node (node (lf 103914386137229) (lf 137999045197836) (lf 103914386137229) (lf 103914386137229)) (lf 1712209) (lf 3375445) (lf 1008892085552283676)) (node (node (lf 26941055131661) (lf 6272631650169745866760) (lf 26941055131661) (lf 26941055131661)) (lf 15101305051) (lf 954848892238331932) (lf 864790091347263540)) (node (node (lf 105015777091763) (lf 107762475515972) (lf 105015777091763) (lf 105015777091763)) (lf 140753461969072) (lf 774704900767711256) (lf 954868679756480570)))) (node (node (node (node (lf 1597579) (lf 123152416636986) (lf 1597579) (lf 1597579)) (node (lf 172627285393450) (lf 14899675286) (lf 172627285393450) (lf 172627285393450)) (lf 2007221) (lf 954862082686615576)) (node (node (lf 936845489248239752) (lf 1144026463994724428) (lf 936845489248239752) (lf 936845489248239752)) (lf 44535120453701) (lf 3178765) (lf 810733701544968220)) (node (node (lf 11476983971) (lf 138000119054378) (lf 11476983971) (lf 11476983971)) (lf 14295916691) (lf 3482023) (lf 94566053527596)) (node (node (lf 12819226791) (lf 693635715870916620) (lf 12819226791) (lf 12819226791)) (lf 1008928926708973774) (lf 94567060668460) (lf 963869283418030132))) (node (node (node (lf 13221601413) (lf 954868680830386240) (lf 13221601413) (lf 13221601413)) (node (lf 139650863194294) (lf 122058140074022) (lf 139650863194294) (lf 139650863194294)) (lf 25233924214) (lf 954868679756480536)) (node (node (lf 46732801187861) (lf 1144031961552814166) (lf 46732801187861) (lf 46732801187861)) (lf 927853687049044106) (lf 3309873) (lf 7822284264148849655836)) (node (node (lf 161635054706722) (lf 134704134553680) (lf 161635054706722) (lf 161635054706722)) (lf 9003002017000365523092) (lf 3359103) (lf 981879283478380588)) (node (node (lf 12953460881) (lf 101165137297428) (lf 12953460881) (lf 12953460881)) (lf 6778806309) (lf 100064618692662) (lf 100062403706934))) (node (node (node (lf 1663115) (lf 105560230641728) (lf 1663115) (lf 1663115)) (lf 5033746499) (lf 210015244697710) (lf 116556286296088)) (node (node (lf 1677893641) (lf 139646433312868) (lf 1677893641) (lf 1677893641)) (lf 990904631520952460) (lf 3440961) (lf 954848890023739420)) (node (node (lf 1515657) (lf 738672811387944968) (lf 1515657) (lf 1515657)) (lf 1835222) (lf 9060515864) (lf 864790088797077556)) (node (node (lf 169328347856916) (lf 6494019607249497178132) (lf 169328347856916) (lf 169328347856916)) (lf 827437) (lf 139647037456456) (lf 981884781439172662))) (node (node (node (lf 7527046280383705464964) (lf 7114358856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 117111747289283) (lf 3162371) (lf 139646433312792)) (node (node (lf 990895282651873420) (lf 16845586582) (lf 990895282651873420) (lf 990895282651873420)) (lf 14027448525) (lf 3539285) (lf 85769021325340)) (node (node (lf 3020251149) (lf 6494019600652427411464) (lf 3020251149) (lf 3020251149)) (lf 15101305045) (lf 85770967531548) (lf 98962757976116)) (node (node (lf 105015642841255) (lf 891802896239738916) (lf 105015642841255) (lf 105015642841255)) (lf 679987) (lf 981870486713761816) (lf 105560230330426))))) (node (node (node (node (node (lf 1161964990027153412) (lf 954875276826345530) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7010591510958326464662) (lf 891803995751366694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056439) (lf 1144000075715018776)) (node (node (lf 1433739) (lf 8265096220299510841420) (lf 1433739) (lf 1433739)) (lf 116561454579844) (lf 3260675) (lf 774704904525938716)) (node (node (lf 794649) (lf 16845881494) (lf 794649) (lf 794649)) (lf 15101206673) (lf 3440987) (lf 1144000075715657756)) (node (node (lf 103915460010125) (lf 882806691161735176) (lf 103915460010125) (lf 103915460010125)) (lf 14832738461) (lf 819749699509993516) (lf 7896125296833490157620))) (node (node (node (lf 872488965) (lf 8053899322) (lf 872488965) (lf 872488965)) (node (lf 12953559213) (lf 936856484699570244) (lf 12953559213) (lf 12953559213)) (lf 8121147447) (lf 98963160465432)) (node (node (lf 12013707411) (lf 116555078467668) (lf 12013707411) (lf 12013707411)) (lf 1477220814650114056) (lf 3277077) (lf 819740898920677404)) (node (node (lf 1351717) (lf 138002266538058) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3252619) (lf 7822338316140471222316)) (node (node (lf 20401618993) (lf 747680010911137804) (lf 20401618993) (lf 20401618993)) (lf 123710025212113) (lf 954862086109429812) (lf 1008905279691817012))) (node (node (node (lf 1237127) (lf 981890278594658368) (lf 1237127) (lf 1237127)) (node (lf 106115691421881) (lf 108864403341382) (lf 106115691421881) (lf 106115691421881)) (lf 2105595) (lf 6711476248)) (node (node (lf 117110136348821) (lf 119853881786458) (lf 117110136348821) (lf 117110136348821)) (lf 114912724082885) (lf 3522869) (lf 85768618442780)) (node (node (lf 1368229) (lf 134705074176068) (lf 1368229) (lf 1368229)) (lf 188024407908422) (lf 85770966892568) (lf 94564845912108)) (node (node (lf 3691421747) (lf 1071939184619274260) (lf 3691421747) (lf 3691421747)) (lf 13208400242012121219142) (lf 9060532282) (lf 100062269603894))) (node (node (node (lf 95117487743109) (lf 112157300195400) (lf 95117487743109) (lf 95117487743109)) (lf 13624729795) (lf 140203773386943) (lf 119854821228568)) (node (node (lf 119857170497674) (lf 134700241846280) (lf 119857170497674) (lf 119857170497674)) (lf 16040730831) (lf 3424585) (lf 963856089278496796)) (node (node (lf 783720904639398026) (lf 882787999464062984) (lf 783720904639398026) (lf 783720904639398026)) (lf 190221619183690) (lf 774704907143184412) (lf 98964100038708)) (node (node (lf 9002857885867424759972) (lf 891813891221798932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114718415) (lf 123154362990688) (lf 1144014369366769718)))) (node (node (node (node (lf 1335429) (lf 116554944118842) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651826838) (lf 891806194774622250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056403) (lf 94564711235608)) (node (node (lf 927837190414745734) (lf 1008918473428697164) (lf 927837190414745734) (lf 927837190414745734)) (lf 56630687899719) (lf 3547567) (lf 810733698726395932)) (node (node (lf 6510092313) (lf 138001998069830) (lf 6510092313) (lf 6510092313)) (lf 6107603027) (lf 3490145) (lf 810742498040643628)) (node (node (lf 846771849111306380) (lf 882809989696618504) (lf 846771849111306380) (lf 846771849111306380)) (lf 140202833862875) (lf 918828891312324652) (lf 9371864822732938641460))) (node (node (node (lf 4630618117) (lf 105559827742784) (lf 4630618117) (lf 4630618117)) (node (lf 12684992669) (lf 122059079467078) (lf 12684992669) (lf 12684992669)) (lf 7986798679) (lf 100062672109592)) (node (node (lf 14161207443) (lf 116556286476372) (lf 14161207443) (lf 14161207443)) (lf 1486237360156401730) (lf 3162407) (lf 918820090991296540)) (node (node (lf 12148056227) (lf 1130496976098770982) (lf 12148056227) (lf 12148056227)) (lf 186922681532436) (lf 3449251) (lf 918828889097732140)) (node (node (lf 12953460911) (lf 1071939184082403340) (lf 12953460911) (lf 12953460911)) (lf 15101305041) (lf 98965107032116) (lf 98963160875060))) (node (node (node (lf 145137145552900) (lf 1008911876761583680) (lf 145137145552900) (lf 145137145552900)) (node (lf 869299194305118384) (lf 936856486981271620) (lf 869299194305118384) (lf 869299194305118384)) (lf 2105565) (lf 112156897542168)) (node (node (lf 954862087519248530) (lf 1144034160576118874) (lf 954862087519248530) (lf 954862087519248530)) (lf 121510062301381) (lf 3522871) (lf 918820092602056732)) (node (node (lf 12416589989) (lf 134705074274384) (lf 12416589989) (lf 12416589989)) (lf 16577650887) (lf 98965375057944) (lf 94565114363948)) (node (node (lf 12148170915) (lf 101165405732884) (lf 12148170915) (lf 12148170915)) (lf 7449960491) (lf 105562445217856) (lf 9371864823832450269238))) (node (node (node (lf 112711552868493) (lf 117654858416200) (lf 112711552868493) (lf 112711552868493)) (lf 15235375299) (lf 9445881521099197104318) (lf 123153356161048)) (node (node (lf 86322065875085) (lf 1103490769484300296) (lf 86322065875085) (lf 86322065875085)) (lf 14966972615) (lf 3293515) (lf 981870488727535644)) (node (node (lf 95668988559498) (lf 122055858126856) (lf 95668988559498) (lf 95668988559498)) (lf 9224371956933029609626) (lf 85771235573788) (lf 8043645206227906461748)) (node (node (lf 9002857885867424645268) (lf 7453367392674450538516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1958097) (lf 9329115236) (lf 1144014369366818870)))) (node (node (node (node (lf 1597575) (lf 119853613269050) (lf 1597575) (lf 1597575)) (node (lf 12953526455) (lf 107764488781892) (lf 12953526455) (lf 12953526455)) (lf 1728691) (lf 864790088797028376)) (node (node (lf 11879456905) (lf 112158239916108) (lf 11879456905) (lf 11879456905)) (lf 113263053914246) (lf 3227913) (lf 7822230220953321111580)) (node (node (lf 11476967587) (lf 16443490454) (lf 11476967587) (lf 11476967587)) (lf 14430150867) (lf 3244399) (lf 918828887084318764)) (node (node (lf 11745452199) (lf 999910177078067208) (lf 11745452199) (lf 11745452199)) (lf 140202699612375) (lf 94567328956460) (lf 954862085102796852))) (node (node (node (lf 13221568645) (lf 918839884214009920) (lf 13221568645) (lf 13221568645)) (node (lf 140200686117039) (lf 882796796765044774) (lf 140200686117039) (lf 140200686117039)) (lf 17114783927) (lf 6711361560)) (node (node (lf 29139004497941) (lf 117654590095446) (lf 29139004497941) (lf 29139004497941)) (lf 120410282221763) (lf 3195179) (lf 85768618328092)) (node (node (lf 810742502000967812) (lf 134703329247300) (lf 810742502000967812) (lf 810742502000967812)) (lf 14832804037) (lf 3187075) (lf 954857686116761644)) (node (node (lf 106114751766673) (lf 828755799320117260) (lf 106114751766673) (lf 106114751766673)) (lf 7181475939) (lf 98965375615028) (lf 918834384642457654))) (node (node (node (lf 1155211) (lf 105560230625344) (lf 1155211) (lf 1155211)) (node (lf 1153027620231119024) (lf 891820491110137924) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1810621) (lf 116554944118808)) (node (node (lf 100065692762246) (lf 8053899364) (lf 100065692762246) (lf 100065692762246)) (lf 990906280989769924) (lf 3522875) (lf 8043735265026314502172)) (node (node (lf 1351817) (lf 675621317092999176) (lf 1351817) (lf 1351817)) (lf 15101255893) (lf 116557292929048) (lf 819754094939258932)) (node (node (lf 819754100241744018) (lf 7305649324896429572116) (lf 819754100241744018) (lf 819754100241744018)) (lf 876621) (lf 9060515912) (lf 963870382661222454))) (node (node (node (lf 112711552966797) (lf 123152416637000) (lf 112711552966797) (lf 112711552966797)) (lf 55530505183301) (lf 2105569) (lf 139646433263640)) (node (node (lf 846763051944411276) (lf 1130496974353940492) (lf 846763051944411276) (lf 846763051944411276)) (lf 53331750395977) (lf 3391829) (lf 1008892086491807772)) (node (node (lf 3288703019) (lf 6493992579054663139336) (lf 3288703019) (lf 3288703019)) (lf 14832853205) (lf 981870490002604060) (lf 864790091615698996)) (node (node (lf 101717107957911) (lf 108861987143750) (lf 101717107957911) (lf 101717107957911)) (lf 974931) (lf 810733698323546136) (lf 981890277923356730)))) (node (node (node (node (lf 1335443) (lf 7114358842) (lf 1335443) (lf 1335443)) (node (lf 21072666674) (lf 108864403062854) (lf 21072666674) (lf 21072666674)) (lf 2023543) (lf 981883680853491736)) (node (node (lf 3422724115) (lf 963886876543598676) (lf 3422724115) (lf 3422724115)) (lf 40136939708425) (lf 3195149) (lf 810733701679185948)) (node (node (lf 12013854883) (lf 138000521707568) (lf 12013854883) (lf 12013854883)) (lf 14698602707) (lf 3359091) (lf 864785693166534700)) (node (node (lf 16040583343) (lf 7231790286609372577804) (lf 16040583343) (lf 16040583343)) (lf 1144037465621479630) (lf 94567329103916) (lf 981883681524891700))) (node (node (node (lf 11074183301) (lf 954868681233039424) (lf 11074183301) (lf 11074183301)) (node (lf 139650863194286) (lf 828759099868315690) (lf 139650863194286) (lf 139650863194286)) (lf 25233924214) (lf 105559827677208)) (node (node (lf 83418980732527781374738436) (lf 1144031961552830550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 981897982156300426) (lf 3375413) (lf 864776897073512476)) (node (node (lf 161635054829607) (lf 134706147819630) (lf 161635054829607) (lf 161635054829607)) (lf 1761367) (lf 3383707) (lf 981879283881033772)) (node (node (lf 1581233) (lf 891795199524126740) (lf 1581233) (lf 1581233)) (lf 6778560549) (lf 100064887128118) (lf 100062672142390))) (node (node (node (lf 1155085) (lf 105561170198592) (lf 1155085) (lf 1155085)) (lf 13356277955) (lf 210015244697710) (lf 1144030862041055256)) (node (node (lf 153933305774088) (lf 139646433427556) (lf 153933305774088) (lf 153933305774088)) (lf 990906280989720716) (lf 3522881) (lf 954848890963263516)) (node (node (lf 828759099600830600) (lf 747680010642702344) (lf 828759099600830600) (lf 828759099600830600)) (lf 1835220) (lf 9060565016) (lf 918833285130829876)) (node (node (lf 1387137825643986964) (lf 828755799856988180) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 630829) (lf 112159514984524) (lf 1008906378800791606))) (node (node (node (lf 1187979) (lf 8053882952) (lf 1187979) (lf 1187979)) (lf 117111747289221) (lf 3187075) (lf 6641602571436743295004)) (node (node (lf 8117414155484147122316) (lf 137999716368420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15101206735) (lf 3359063) (lf 85769960849436)) (node (node (lf 26941055082509) (lf 7674611221371986198536) (lf 26941055082509) (lf 26941055082509)) (lf 15101305037) (lf 85771235967004) (lf 98963160629300)) (node (node (lf 105015642841239) (lf 936838892513525796) (lf 105015642841239) (lf 105015642841239)) (lf 1666396739890462770) (lf 85768618082328) (lf 105561169854522))))) (node (node (node (node (node (lf 1106053) (lf 1008918473160097850) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925158) (lf 936839992025153574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023651) (lf 810742494416699416)) (node (node (lf 1433735) (lf 954875277900152908) (lf 1433735) (lf 1433735)) (lf 116561924366468) (lf 3318163) (lf 774704904660156444)) (node (node (lf 4362313753) (lf 134703328968772) (lf 4362313753) (lf 4362313753)) (lf 1008921229322190992) (lf 3318163) (lf 7527082324569524437036)) (node (node (lf 846773498580123812) (lf 891813890416492552) (lf 846773498580123812) (lf 846773498580123812)) (lf 8265136760400524181660) (lf 94567060160556) (lf 8265060178308352278580))) (node (node (node (lf 1409359877) (lf 8053932090) (lf 1409359877) (lf 1409359877)) (node (lf 12953559197) (lf 122058945249348) (lf 12953559197) (lf 12953559197)) (lf 8523800679) (lf 98964099989528)) (node (node (lf 14161191059) (lf 116555346903124) (lf 14161191059) (lf 14161191059)) (lf 1477224663142154248) (lf 3490073) (lf 819740900799725596)) (node (node (lf 55528894275619) (lf 138004682457198) (lf 55528894275619) (lf 55528894275619)) (lf 186922681647172) (lf 3375481) (lf 7896125292435443646508)) (node (node (lf 106114751783085) (lf 101165137231884) (lf 106114751783085) (lf 106114751783085)) (lf 15101321425) (lf 954862086377865268) (lf 98963160858676))) (node (node (node (lf 1368199) (lf 981890278997311552) (lf 1368199) (lf 1368199)) (node (lf 106115691421873) (lf 114361961480272) (lf 106115691421873) (lf 106115691421873)) (lf 2056413) (lf 7114129432)) (node (node (lf 117110136283269) (lf 119854821310554) (lf 117110136283269) (lf 117110136283269)) (lf 121510062301387) (lf 3359031) (lf 85769021095964)) (node (node (lf 12416589991) (lf 1103492972668338246) (lf 12416589991) (lf 12416589991)) (lf 14430134423) (lf 85771235328024) (lf 94565114347564)) (node (node (lf 3959857203) (lf 738675011216506900) (lf 3959857203) (lf 3959857203)) (lf 13208400242012121219110) (lf 9329000506) (lf 100062672257078))) (node (node (node (lf 112709673787525) (lf 116554944118856) (lf 112709673787525) (lf 112709673787525)) (lf 14161600707) (lf 9445881521099734106334) (lf 123152013983768)) (node (node (lf 1286173) (lf 137998776729608) (lf 1286173) (lf 1286173)) (lf 13893198023) (lf 3457353) (lf 981870487385358364)) (node (node (lf 783720904639398026) (lf 891795198718820360) (lf 783720904639398026) (lf 783720904639398026)) (lf 122610245001371) (lf 810733703893778460) (lf 864790089333997620)) (node (node (lf 9002857885867424759956) (lf 909828289731313684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17114718383) (lf 1144037459715145824) (lf 100062672502838)))) (node (node (node (node (lf 1597573) (lf 116555346772026) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 891809493309505584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056371) (lf 94565113888792)) (node (node (lf 9731940489) (lf 1008918474770874444) (lf 9731940489) (lf 9731940489)) (lf 1468229558448218178) (lf 3383707) (lf 7084360458003596869660)) (node (node (lf 2617548835) (lf 138002266505290) (lf 2617548835) (lf 2617548835)) (lf 6107619411) (lf 3514795) (lf 810742498980167724)) (node (node (lf 846773498580074636) (lf 891817188951375880) (lf 846773498580074636) (lf 846773498580074636)) (lf 140202833862871) (lf 963864887317676076) (lf 954862083760619572))) (node (node (node (lf 2483200005) (lf 105560230395968) (lf 2483200005) (lf 2483200005)) (node (lf 864795044384964764) (lf 936859783234453578) (lf 864795044384964764) (lf 864795044384964764)) (lf 7986798647) (lf 105557411708952)) (node (node (lf 12013756563) (lf 1144030862041235540) (lf 12013756563) (lf 12013756563)) (lf 1486246156249423938) (lf 3211559) (lf 954848888547131420)) (node (node (lf 12148121765) (lf 138001058709546) (lf 12148121765) (lf 12148121765)) (lf 14295916741) (lf 3473785) (lf 918828890037256236)) (node (node (lf 12953460909) (lf 765696608443908108) (lf 12953460909) (lf 12953460909)) (lf 17248821457) (lf 98965107064884) (lf 98964100431924))) (node (node (node (lf 145140366778372) (lf 1008911877701107776) (lf 145140366778372) (lf 145140366778372)) (node (lf 9445602264933595545776) (lf 1071964475802632260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2105533) (lf 112157300195352)) (node (node (lf 954862087049461892) (lf 123152416669792) (lf 954862087049461892) (lf 954862087049461892)) (lf 114912724033677) (lf 3359035) (lf 918820093004709916)) (node (node (lf 1450149) (lf 675616919046422536) (lf 1450149) (lf 1450149)) (lf 14430036119) (lf 9328607256) (lf 94566053920812)) (node (node (lf 12148170899) (lf 104463940616212) (lf 12148170899) (lf 12148170899)) (lf 7181262891) (lf 116557292929096) (lf 954863183272247350))) (node (node (node (lf 95118293049477) (lf 119853479051336) (lf 95118293049477) (lf 95118293049477)) (lf 8338874188302428700867) (lf 2105599) (lf 1144037459110920216)) (node (node (lf 103914386186389) (lf 1103496267042521096) (lf 103914386186389) (lf 103914386186389)) (lf 16040714439) (lf 3211601) (lf 1008892085149630492)) (node (node (lf 1417261) (lf 1071939183813967880) (lf 1417261) (lf 1417261)) (lf 9224362949183415074970) (lf 85770967253020) (lf 8265006135112823734324)) (node (node (lf 1499191) (lf 8781532965983954173972) (lf 1499191) (lf 1499191)) (lf 2105553) (lf 139647305891940) (lf 105557948629050)))) (node (node (node (node (lf 1204363) (lf 119853881704506) (lf 1204363) (lf 1204363)) (node (lf 12953526453) (lf 108864000409670) (lf 12953526453) (lf 12953526453)) (lf 9224480056518695862450) (lf 98960878764056)) (node (node (lf 14026940553) (lf 1144026463994675276) (lf 14026940553) (lf 14026940553)) (lf 117661100425350) (lf 3293449) (lf 8043591149838238384156)) (node (node (lf 12013838499) (lf 138004682424430) (lf 12013838499) (lf 12013838499)) (lf 14698586323) (lf 3285391) (lf 94564711350316)) (node (node (lf 12819226795) (lf 1071978766232567816) (lf 12819226795) (lf 12819226795)) (lf 140202699612367) (lf 94567060553772) (lf 9371900851529957670964))) (node (node (node (lf 10000375941) (lf 918839885153534016) (lf 10000375941) (lf 10000375941)) (node (lf 140200551833775) (lf 828755800930730020) (lf 140200551833775) (lf 140200551833775)) (lf 16577650871) (lf 7114014744)) (node (node (lf 46731190542357) (lf 117654858530902) (lf 46731190542357) (lf 46731190542357)) (lf 120410416439491) (lf 3178801) (lf 85769020981276)) (node (node (lf 1368103) (lf 134703463465030) (lf 1368103) (lf 1368103)) (lf 14832803989) (lf 3219847) (lf 963864884968865836)) (node (node (lf 12953460909) (lf 747680011448008724) (lf 12953460909) (lf 12953460909)) (lf 7181492323) (lf 100064886734902) (lf 963870381587251254))) (node (node (node (lf 1269899) (lf 105561170149440) (lf 1269899) (lf 1269899)) (node (lf 1153027620096901296) (lf 936856487383924804) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1153058959936684220) (lf 116555078336536)) (node (node (lf 117657878806662) (lf 139646433280100) (lf 117657878806662) (lf 117657878806662)) (lf 936861435992506508) (lf 3350935) (lf 954848889621086236)) (node (node (lf 1515697) (lf 693635715602481160) (lf 1515697) (lf 1515697)) (lf 15034138836) (lf 116557561364504) (lf 819754095073476660)) (node (node (lf 1482805) (lf 828753600833699860) (lf 1482805) (lf 1482805)) (lf 876589) (lf 9060532296) (lf 963870382929657910))) (node (node (node (lf 6346382602072256233604) (lf 123153356161096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 55531042054213) (lf 2105537) (lf 7114375192)) (node (node (lf 990878240020267148) (lf 134702523580428) (lf 990878240020267148) (lf 990878240020267148)) (lf 184724396580940) (lf 3424597) (lf 9371954881531346681884)) (node (node (lf 24741897609229) (lf 7674593206973476683784) (lf 24741897609229) (lf 24741897609229)) (lf 14832853197) (lf 1008892087498440732) (lf 918833285130944564)) (node (node (lf 105015777091751) (lf 114359545282640) (lf 105015777091751) (lf 105015777091751)) (lf 974899) (lf 85765799510040) (lf 1008911876090232890)))) (node (node (node (node (lf 1597587) (lf 8053882938) (lf 1597587) (lf 1597587)) (node (lf 21072666666) (lf 114361961201744) (lf 21072666666) (lf 21072666666)) (lf 8523817079) (lf 1008905279020367896)) (node (node (lf 5570207763) (lf 981901275053113428) (lf 5570207763) (lf 5570207763)) (lf 44535120453641) (lf 3244301) (lf 810733701947621404)) (node (node (lf 15235080355) (lf 16845881498) (lf 15235080355) (lf 15235080355)) (lf 14430134467) (lf 3391859) (lf 864785693569187884)) (node (node (lf 8781505959783715651750) (lf 999880490532110348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843297) (lf 1144008872681259052) (lf 981883681927544884))) (node (node (node (lf 13221666949) (lf 954868682172563520) (lf 13221666949) (lf 13221666949)) (node (lf 139650796011694) (lf 882806693443436586) (lf 139650796011694) (lf 139650796011694)) (lf 3080313) (lf 105560230330392)) (node (node (lf 117108525670547) (lf 117655798104150) (lf 117108525670547) (lf 117108525670547)) (lf 981896882577490058) (lf 3391797) (lf 864776897476165660)) (node (node (lf 12282290339) (lf 134703463514182) (lf 12282290339) (lf 12282290339)) (lf 1540295949585891398) (lf 3408255) (lf 1008900881242652716)) (node (node (lf 1450129) (lf 909809598033641492) (lf 1450129) (lf 1450129)) (lf 1603336999258325028) (lf 9060286522) (lf 1144014369366425654))) (node (node (node (lf 1206988891270258692) (lf 1144019866924957760) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 13624713411) (lf 25636626550) (lf 117654858416152)) (node (node (lf 85772310036618) (lf 8053932134) (lf 85772310036618) (lf 85772310036618)) (lf 14027448523) (lf 3547567) (lf 9371900838335818137628)) (node (node (lf 1400875) (lf 765694409152217096) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 9060679704) (lf 1008905279020417076)) (node (node (lf 169328347742228) (lf 7231889370199221420052) (lf 169328347742228) (lf 169328347742228)) (lf 1957999) (lf 112159515033676) (lf 100062404050998))) (node (node (node (lf 1187975) (lf 139646433263688) (lf 1187975) (lf 1187975)) (lf 116561924366530) (lf 3195139) (lf 7527046286976412385308)) (node (node (lf 990895282651824268) (lf 137999850586150) (lf 990895282651824268) (lf 990895282651824268)) (lf 15101206733) (lf 3490135) (lf 1144000075715608604)) (node (node (lf 3288703013) (lf 999892584891760648) (lf 3288703013) (lf 3288703013)) (lf 15101304989) (lf 85771236081692) (lf 98964100153396)) (node (node (lf 105015642742935) (lf 122056797765668) (lf 105015642742935) (lf 105015642742935)) (lf 2023669) (lf 85768752300056) (lf 6711476282))))))
set_option maxRecDepth 524288 in
private def p16844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135c27845078a0e146223fc53708fd0ff629183fc890b14741fe4005890a001223fc47f000911ee23d800491fb065c0b6476380b22a220b2c05902c901ee02a807a83d3106c0f441eb883607aa15dc05b05750afe02d82be8287011c0a1416d80b205b20b3c05902cd05ae02c816a88db11042364469888211a2233c44108cd11ae220846a86d7110c1b5436d88860db21b7c44306dd0da62218368852b012414a40d9808a036203cc05500f101de02a807681af011406b433b88320cea0f3c41b03cd07b620d81ec83cb106c0f240df80ae037a071c05701c50dc62218370852f012414b429980920a62149c265052509560238a5e81ef14543b140d5808a035207ac0f708aa03d2126c255089e0932259cac902e612ca47dc2f107d123d601a8a74806300c40478a788a2f0b8c1f944a58a2e1292479c1ab0119138627084eb8a6e13aa15ec05b0579239e0dc808c8e9b06741f442c183fe08fa031c05b0581009601280628e8306641f4453986720d7228fc5390a3e0ff2259c05f094312842594687805201322cfc05915a91656022834b01ad127e08a818a832b01640ca404f809e127a295c1910479134629c84d08943141c2504195823606540b645258a2a18943c980b70d3d145628a80b501721b6a28ac65901761802281c30d1581122e24584f889eb14fc271c5390a05133e296852a896f14e427a44b5838e076a258caad03b112b617f83f2893b10a422f4495838e0762089c4c509be14cc53240e5883e0692000c001123e03944824001800211040898495047900060ce8191000112560de8902822711242208445034200040ce81131589121e0e4821c89070b940464241811e09020fcc0a31585044e220811283ef01140fc80d48207071c241404f8a4a1252000c103009e07dc48e81530001120e0ec811f04390ae629e84ce822711f411e40018226013c2218001150a243a000c15b122e013c0898443121e23f4473890d021e0f0c09d8001053e0a7448982b91211120625884830a2a0f8a23ec215047d111e0ec81a5955a10ea089c1a50206245c02789030226240402c819702da007456188fa82270f44089815311fa05c40b1c163096a2b6c0d141a583ee013c48e4183804e01320b4c1c7027b2ad421d410383ee013c47f40538a6e1272027c0e5009e07dc48b844512320f0c49183f3008a0b8456e404f9206013c0ba8053009e07dc0728917088a24640898adf095e120425a816307a224940c183f280a7013c0fb80e5122e240c2248447088a2b5c07d88f302e604f4343808b07e6014c081874080a7110c2ca874d07a20bfc15e8924809f07dc0728053123601640cb8169009e2b5a029c045034a01640cb816902da2b5c006808f00a506960fb80e512061124496859f012e06940aa81871252043c09d84ad08fa12dc12088f502fa068a120c055006201da0d2c04500a611242238031006603f20c1c2df1599000625684b308fa121c24884e30001013e02a8441032e05a411f818303f20572000c001009d04f60728441047a08fc12081ef034a12dc23e84ad027a246256fc11302750a461e1825b05212b761a78298959b01542218acc923b11242228441081e101410582570475240e481891d01cb015c072459f888a0fca2cac4410b3e16641f0859495b714dc25c44bb80b60b7c046428f890e12ea000c001051d07de0cd8449088a110411f823d03ee095a568cad109592b6629a84ac95af11240c5818f00b2065c56ac11502d92b4e22180e180ae0382568c5350921128e29b84a2959f06f412b492780b2249a566c2c9057929fe02d8a7e81cb110c0724927832e05a248bc443124e245c565c05701c92b26089813881cb02a40724ac7810208fa562c25704792b0e2218a9b80ae0392536c41f14d91336220819d0479123624684cc823f2a6c267411d823a047c20b4a8d844e0e145464ac1865213e421e848b891614c2247c48f153d14ee20f8ab7091f123c29d4abf843a0fec1b14abd80d60b7255dc42108712ae627c81c70916130c0ed4ab7883e117a549ca93099d2ad60ed8aad8a5212fe29c84be89b7106c55644898a56122426d8242891f123c293843c95670c2c1944ab18456115a557c42d051a0cfa556c1cb03cd2aae05981da95530fec0ed4aa7883e10f2552c10d0c192a8e08b8022954313dc1944a9f8856117a263c53d098d14261d084f50a72142254ec30f06c52a6e29e84bc953307140ed45218a420ff254bc30307e513de29684f6894f122c2534a9589e6140629e8500952714f429344cb8912132c0f844fd8a7a13f2548ca8f082d12a625484c18a5a13020d6c1c1035a0232547c01d003e0ee2546c06b01f52a2e1138456951306540b34a87874214ac296850a83030c2c1934165822a06040b24a8580b60b9c13282c09507068c2568535096d2a0622084730233089422b4117822e046420b429380920b9c1494a7f85d20b0253ec2f1011929ee1be82d894f3010c0294a7786fa0b721d5c44110510e961d583a508ad0ae602d825f057129d6021809700a50ae616282df057129ce1c2822d08ad10362068401044e29c61c284568a2314e42884a6f86fa115a536c43b08ba29ae2938a698a7a14ea533c42308792996212843c94c70c6418d802294c3072410d4a5f823606540a14a5d861e0d8252dc28d0545) (ReplayFast.packedGroup 6 0x21c0238043002a004c1ce8979132e0f0c0318995090205b44bf417585360a7c0ba8043008a25922cbc0111535164e00a80070509161e07880de82eb00540038285000205d22a8c15707e505fe0f18227043105d619a8b13053e106404380430026115c2a8822d02ce055c0a981750b0205fc0bc897a8b03164c1e985968af7166c2d981290bd505d602189750086004c116808702ce25cc0ba8529087e17242cd81610be105d60218013045a021c0b38973045612fc0ba8581092a161a2b1c4bf03b1154619c83350ac615442bcc57907a615ea2a8c10b021215420a6c14d087d158e20c845700fe010c0088007044a089c03b80df0ac6255c07489508ac7158c1ed857896270a7c53849879496261a559c0451565292e14f82a114952c0605c832c956726ec538c0450086258a529c011000e032c11580ce9377036c4dd4a4f808a010c4b649f1845a2c022aec3d30ab9154e2e98553021a172a4e3c0db1381159e1158a708a8b159c2a249af86f2115a4d0c049008a285a1fec42d07fa2aba4c5c047008a08cc102495f81722aca489c37901fd141e087813a85df0bbc14a44ed88de244a160c19b05810f8e21a8468855f0abc1f1850709d9246618f85df84da105a2e0c37705660e4a240c3d10901169611680fb14fa15c60518a9a8aab0bac13682ba8a97152c2aa85fd01721b5a2aac0b5017619522a5c6210d3602dc3c745458a8a155405d854a8acf16942b380b90ae1169605b80b50b4916de18a85a7886e105a08cc47902310fd61fa83f7123116861bf83b08b3310d41198b188b1b0c741b48af906a51626116807503151616527898b053a294a2c1c17d136915fe02d805706f20db22b6c37d164115ae1c282d88acb0f742d3456186e62c7a2a4c0171626015c4f8414d8a5212fc25a41138ada163200bc561002e15ac2a08585042e053410b85830a92072408985648adb0f542cc456b802e15042c44547838a02d40ed40178ac2005c2a385b68a9f089c02a80570bbd151e10b854f0b4207142a3856d022702d408981da8a8f16840e2854f00aa015c1138a650a5212fc0ed80b3017203f41c185c0802f2c6c00b414d844e15fa00bc2170ac22c4c00b856b029a05842be414d8ad2053408984b4829b151c03e800900b2036c53c895e802f005c004821701922c4c02a8057135e053407489a0829b015402b899b02e605dc4e5814d138d2c8e29484bf09292c8602d805505fe0b6258fc05b00ae0e341b645df86fe03ea2d3c3d70bbd155e18683288a9b2c7c2d3854d0176155a2d3c0b7016a169a58fc5470ad202e42b94b1d886207c258dc227042e15fa4e4c30d0172246619485b583b613ee26284fa8aff015400b800900ae16d22b0c055002e002402b85610afe089c10b85b5923203d22cec05500b2062a2b0c59d1636039c02a80170012016402b82170ac203242da80b51336271c0bb89c89637039c02a80170012016402b814d042e158406485b5016a266c4e58173139116762ce805500b22c6c2ce822500aa01640a6818a963706bc0c44b1988e611aa2a0c2250a8126be02a805900ae26bc07489c8962f11542a0c05500b215021b8c31d072a0dc22a0c1af03151236212848c8997132c2a0448d83e210f4246853295db106c5764b15863a0dba589c01701a92bfe1128afe939f115412b49b3939e03a44d94b118242048c20b4af795ee08b403c4b0f8576018c1bb8afa85330bbc14c44f587660edc3f0436389ea0d8a586c26905292c2e02c819701192c262388466960f06d4112806d03150bb61a482ed05312be61738af8960b270c1a489bc83cf072c11581e69607065c11c4b01870a01d407f4aff835e095a57ec37b08ad2bee18e836a81a3028c06f40cd81a2002c0664af984ca0a52143c075031d09fe13f800f050d2bde049807a95eb0b2c12f828095e70c5c19d4af1886e0d4a577c1bd04992bb6111845695d7072c0f44ae989a6130425a4ae788ea115a27bc4f709a52a865508504959f11dc5674ae587ee10f2571c31706d12b86204836891cf06a44734add87ce0f940468adb860a0ec256bc3e701192b5606281ea95a302ec075424f835e093a566c4d31593133c21e4ac5861a0d92561c197047d2ad622a82d495130ddc1b74a85857a018c12f8a7694fb0dfc07f4a5f815203521c9c393063a0da2496c0a901bd24a605780de81c30d1c1b440b181be03840588368924b0ee420b49238706115a133c26904ce105a48fc22b03c924761be82d492370b8414a4919819e0e0c07d4917872211c4489c3e508cd243e087868715a204e2486c1cb03c924262198471071e11aa240c48115bd2416022808c9207022c183490188e611a247fc38108ad14f6116818c8a6f08341424535840607f420b452d833a29f2291c1c704351486170830689ff0fbc22b4185830a115a124c24908ad129627f8238800b02f425280048a3b045c09a451b890a12f228cc4650479144e11d8239086613fe0ce846687fb13fc1fe426384ba0a12106c26304c2105a0b1c47108660e3c233411182e204440b14205840a102c106450f806629e2274c52d0a41139629684e488f714d423d44df8a6a13a226ec4df09b9135626f84d4898b137c262450d8a1e143227fc50f09fd13e628784f88957143c25544f18a36144a273c51b09cd121629e848489af)) (q (ReplayFast.packedGroup 6 0xe9c0438047008a036c5108a0902a6091411c89ff03de243a016c02d00230114021809d0002000c1478029034a004423a8457013e08b406f8958813f0274001828f0052069402280430002004c012815712c2011c4ae815312b6043c23a8457005e005400382d3129e05f42cd809f0b1e0d5414242d3808a010c167c3a512b1027e1468289084604ec21c84af0a4e11fc27e809f068102760018045004a02cc14f89c7013a157a145c157142102760228003053e011c5038025004e004c0c1849102a62b644fe810f121e04ec212828b078210e423d8529013e027428f428f808a14e414e829f1449068e20c835c82df0e0419d416788020ffc1a94139861a0c9a078c02901e1004e01280b31566010c022801312c503c6044807f000e0b3c1838af708ea069422b4049802a001c169857680270094013804d0092004a05ec13502b90126024804500060a7c50c4049804a01142498053004e022403f8049060e0b0c1678061134d012602283a71435004e001829d008e28e414f8a4d092e0a3c2488ad9010e0124021801307da0fc42c28a410786068c56f816f02ce28fa02fc17d00bd000e012833d004e0124023804501b603c42b38a0514560a840ba818314461244249849915b2128c26b84b3064a02f4001809d027212342af44b3802a001c259828082eb0e7c0ba45678022039c06f85668aef0cd41404567809201144fa455b82ea15da1d2c0110b0d03c619e80250112021c03f8049008a004450b89f5143a28b41d28597048a08f406f838d01e20c1c1618566874b01140248a2d13ea242c00083a5008a01244858001011201fc183855b09fd013e030804f030515ee16884fe8acf036c0138049008a01342498053135201860748060834b0054003837b034915761ae835b0ab30e0418a833a8a73011402189650a170a6c4b544b988ea0ec2259c2c305ed12860b08a60875310542058352874700440038229045a03220f1c3c30a0d06961be828081bb10940d28a988053005400384190509009601480dd004a00b61d38a4e804b0374022804312da009401480dd0a720e8c1d4802d0536010c00a800703c60004250898482ff0044003841b02fd078e00081e30836142a0f1c0450086004400380cf067225920bfc419019d00b601483a90746009406e8087008e010c0088007002600044778977131212e419c899308ae078c06480e7045a05fc079816703de254c4be802d02ae12cc4c044b9808623bc00083a9074612e229cc33d01bb00a4024804501ba0a8414e8a2b009201141d38a2c81bb009406e802889430ce425044b994a6115a250c4a10501037600a800701ba129e19c828481bb012402280dd05930a7c51140dd944a0e9c5134029804a00a402280010bca12e42f18421087214a428880dd053e0a742f880450a720d7420c8337144a004400384ff03c617842d480c907660b241df40dd805217942f18421087214c425380dd0ab1142e0f1845689730d740128337083200a42f089a10bca0004008800702a6178c21084390a4e29a422f85e708de115c0f184b90b520324164c129058f08b42c84025804a012402289bc804b142c14e855d05920b1c000802485930a7c164455d8a160a7c2ae83a70591157602289c2820b10e4242852680530e7c01481050a17010c0228954820b0e7c0148105067b0124021833c89cb0044003847708ae2bb411380c8820b13940148105008a010c0a9895a89cb00a453841058052041400083ed07e20d7420c833709fe139402380430022001c064822d01de15ec21f8529097e142c4b8804500860f0c4b7450b8b5a12d42e244e5824a011c02181e302b912860088007019e032c151c41b0acd04160ba8045008625aa014c175008a2544151853906ba0cdc2508029053a289420c8001008e004400384ff03c603240bf80ef03de28d4082890e80530d7419b8029083200040438049008e01140088007002613941f884ff03c6032407380f302fe08b40f78167140a012402289a9141e12cc50644e58092011451544a192a2128414e81530973012402289fa89430a8c29c84a102a62542250c04513f10f4625f81de854725440ba83d1094217242f583a10a1613941de82a2894301242ae43d182ea000414e82c7004a0b2602289c0858f00540038419050a23e2012c08900fe0c1c1f68957008e27644f783c30586021c009802513da096c15783d102da277a012c04713b20fc44f082c3010e004c16382c909fe267425c816713be05cc56f84a10049255e16183f1058a0b3c16684ff12e6255c25cc01102de08b406f89cb008a068c25c8053004a26624b9c047008a26da4abc045138a01144df83c3010e0114009825b055e0f440b389b892a305d4044808700fe0124023801312a227a44f289d7060e0a7416189e3058a0fb44f389eb04b60f0c15783d102da27724a8c04513420a742f8c35d067228522e4ca87087d16ce14e8a4c8abb054c4ea43eb802a001c141417586b60fac1508175009201142ae8539144515760ba83eb09c2011406d8b048ab70ddc2cb44e18aba156a240c41f08b50fae021817500920cf60228966852301d416e417586b60bd414f817507d611bc24085b30522011c022804312b90a4619e835f008a010c527836712de25a412d829109c20ab22d9c29f008a010c4ac44818112) (ReplayFast.packedGroup 6 0x29ec54282b114fd0b2651282c912c9256e0ed81df038a256a14bc25d052d26ae10b8ace820b0ed408241e5825a07924d4c30f0681269e1c8846c934b11c41bf8add08cd2276186830f1139268e18082f901191cc61ec8730934311dc0d68256826709ec19d412d825a04cc011499d87ae21524cbc74907ae23624cac3db07a61d3a082c42502091cf61ed83d30e79264e27e852686c710a4187836308bd26060e280b903b5255e4ab88da92ff09dc09c45b5817216d2284c08b03320276239809d073611b217ac89904e60bd4284813888ff00ec07e431385d20aea188c4f3084211fa002c311062600124beca8708791fa620f842508421fa24bdc3150b25161e2c382da8e57097c15d46878e561a1a4bbc30907f625da4bcc0b3027925de555833a857f097c15f4975883e10943f6497387b21f2a4b8c7130a8e183a4b7c3db0e3d25b60d5815c80e30e04038827d05b9046e17a83a081d7071405a811b01d525ae1db89548f930f543e44969808200f419d4489891210ea4b0c3df03420fca4aeca87154d256e094871291630c2c458445b870a2af215ec2df0579109e1f0842708b504160e2810492b302e416342bd85fe0af24abc3d70e9518a605b862892ab0a3421e852f09e20f1247cc3d311f1254e0e2842f090925464a8895307b6229a4a9c3d712a31ccc1e9873492031c0c1eb868a91c323841e9890091c3238437d494f87b61d3a487c129096312c4532490187b61a2247cc3d70e3923ce1e988e187ae1a12451c1bd0055224e17f83b08f4f20ec386c70d07b61e9a425c1bf11e520ee1e983d70e151e2e179876387be0fca397c1290bbf07140ec426b84d6177a395c3d507ae1cba300c6010e560f6c396c3d90e591cae3a383dd11251a1e3a783dd113118061ea83d307ae1caa01cc03900f117d61ea83d3110d17c60d0818687eb02ec163c3f5058d174e2e988d88b97172c37d45eb87aa0f4c44a45e787a61d52136c26d0771128e05d83f509450bae16f82eb07e5179616f82ba8bc71e241ea87a686572aa419545e187b220d22e9c3d91131172e1ec86ce8b8b0f5441945a98b5216de3d383d90f150b9e13282e7057516b61e983d50d9916a61ea83d30f1116961e988d08b37000c2e944b1838a12c22cbc19d07e5164e2208433082d164608581070ccd10b6112842c8947128c21e458f955a10fa19ec33d0d79161e03182fb05b9161608586008aef000c2ec45678006172a067c01f001e033a29cc5391159157e0e281dc8ab702e4281453987a622a228dc3d3118d11760d9818e885710ac22e44a985fe11d4254450788e6119a272caa71526148a072c0e50969137e0e2851b15310b1e21e8529097e12dc16344d7896210fa259c91900c512be05d80b90c0912a60d983f289470f44294449b861a2b1454a832689330f4c3e0449787a620ea249c3d31095124605b8502891f0ffc22b448d85f60bac01543c186160f02245c1b5031d047e291811f092911fe1db848488f709dc0c0442d835e063a1e0c42315810ebe0db802a874b107c56643678006168a19ec1090c790c1e00185ce85a704342fa42d1810205b400e80de836306c40c742cf91420f4c45142cd8f460f4c3d242c795520ca2148c7a907a61eba147c3d30ee10a2e00084e485030dfc2d2425b8856123a0f1c0970a1d013602a804c834b10642db4183870a0a420bac47715fd027e239809e82cb0af415d831704be0cea08dc4a903b503c62458a66813f08cc1f1409d88662402044c2f108ca0e7203fc39515f50186238846a80bf10b4211842911c1014e21b8296809f1dec43380bb0d890136021808f0a59012618b836a805711dc1f9402982361d8a013c37f045a2b9a012c03b00ed004e01a8a7880230ecc0824003802600440228003004a00ac013829d053e036c01480530586012402f804d009e26aa02fc04506ee165c02f82cd13e5017e1c08593051d0126029805f00920b44147405f853a00a400084ff05860a7401480db053e01140008089051e0b2c22b8a2f04b6060c24884df055a0d7c50f8a3108c20e72029c08900fe0054003830705060a3a015c0130022000c01280b3011201fc0228043002a001c015894f01d2014c183828f12d60a042ad833501fd014e0128045008600ac4a780e900260044059802d0ab625ac02f837700a5017e021804511ca013600084fe805b0e1407f402b80860114472801300220004001802b051e25ac02481750bca115c237853b0bcd00ae021804511ca0004044807f0af60c1a009c0110006022403f80450086004c138829d0a720c1c1678043008a115416d89590b2e0d9c4b640138026004402280430002000c012808900fe00b44b2804d12d60c1c07882c3058a253c4b4802b04b6018424d84df055a0d7c029c59712b1013602180450026054c4ad815712c20134169894e809b05d401280e902fa0b1c2ad402d808a02cc013829f005a054c4fe89c70d0e124c029828b008a01344d583a513ed0136074805e805b00b400080f1011201fc18382c302a60fb404e80db004e011c022804d0922124c56c805300c226940f189ac813b036c0138045009e268a016c045010e011c50180db07da28a40c183c309222b6456f8507141605944fc40118026000c0128011005a0a7404e8029075a0ebc0008456805301140148906813b))) (q (q (ReplayFast.packedGroup 6 0xdf4449477d874e11d43be83f303661c323bec7af07be1df453687b08efb0e341c7879f0f361eb418787af135e264c3be4aa987660f12550c06d056126be55387b1071e299c3cd424f844a11dc12749a184fe0a1401d8a7a92df0f4c4b740b181620db23c8c435113d033e19c80ce894f00fc253426783aa099a391c443135d14661e9872288fb06b423b848282ff0d2c321408985e2067423280890f221464113817f00ae11f44d044f78376095a145c4f712bd05fe0448519044e03fc044817f051514660ce85188f231cac11e408986f20dfc044477994a60ee4547800d0191111e21084468eef11cc128453f956e14fc26884e3157d033e01f80cf0509195e006801d019509e63bd877704f21de2314c6290cae02dc05d86228caf195c05a87908a6f00ec29b44a5894a11aa01bc0fb006e03e254ac3d907aa236a549c2250fad2a260688b14950f10cc237846894df11d45374a8388ea2bf222ec13108b929c613e816e902b08a4097890c80c70b7416c825f00c50fde210881507ee10fc52dc52909a20872529c01f001e0322516c0b701721a5a501c5150c4927fe05d8ab90659273622183771397106c501499b84562b524ccc3d310351e3604980768907089c12940a993321e3405480d685330d2414c435188ee27fa12ec0d701aa0d1c1a889ca8337097417740998132120a0a1c19b028502a64cc80a9133526c603182bb06ee0daa241c1930905267e0078a78815b02ac056478d8696267a398cae912bd145e116806901fd13b6237808d0b2e145c276470987b21e32304c6090c1a0f74326467d87b61cc2304c3db07b218222f9c67d0be51a060d98a2c8cfb0f6c2a5465d93622732305ca650fc9181e257865c8be717cc3038681017219f2303c0b5016e1c222f9c60b0be602ec3034a4f8076106457a4a4d82ee0632131c03b04c5290612f82848c5317fc36c80b90d3912be25786290d450d861868aa106c128fe5768227019917a61ec83d50bd10ca618680b7065128f65328a9314c128e61bf89fa8a7b015402c853c82ef002400c817693a711dc5764177836604d20b9c17702e6274a042c0850a9208e251bc1610b0528d6112824e802f085400b41d58042007c0ea4323803e0c8c06f8a8894630acc1c58368945f06340488078945b08a40978186945310641ac45638a22158c1fc83be8ca30f643284a2787a61b1a1ccc39909d9098e20c8262944b1b7405c86a08be32984121815f0be1288e034818e924710641168922944311cc1128233049d1f5e20c84430fad287e1b9837f01c5287622a818a943705f454140a78146029c1b54a1987060cea486c2131219247617f891c936303a44d84199833205b21fdc47313de11aa1a1c3fb0685214600e80c8814b0294064472b844e03ea37bc2c505be1caa361c0df0cdf002c00f82828c8702a406b46058c0a214432181090d85181630286f7020e19ba302c10d0216181250bc25f0625285611281af030d2846018815c941f0dcc1c6836a941b0dd403f471593f21c520f3c0c503cd0846111821094170f7c1d74a098dde281e1e986f2842308444864a05844a06dc23b82528bd701044ec45d38bd6174a024c375009127f623989ed844e106449144cb8852132c24e45538006154a4e0c0bb153126ae0e289f692bf071c10e495b844e037a3f5c413080e082a3edc1c709091f5e1ba845687c711bc1f1475980f2063a15ec2bd150916ee588816c8a0b01d44e041a7844626aa080c4790b41028605080d681e306d40d3808c81b7036c1d687db0fd603c43e883550fae04042828a9c8b6b1c4c248c3db0fc104062118ac881e3036c1d687db0c5a11c407887d7071e168408086a8875b11c41b989ec81e31fac21187bd0c5a11c422080f10f860eb424885b50d521d6420d8ab081e30c2c3168471088203c4194895f016e1d64354841b04460dfc22b40f181e21faa2dac95f038e16d21d6c37f054f041c35440db87da18b40b187d70f8e0bf417984710b7a16ec18287eb08460e9c1d6835908da119c20c89ef08121f9c3e1828d14ce27f4294852f097e139c52d82a7020e09c406d86a912b60cec0628758940708a422b49ff835a0fca4adc95b0fc127f623884410f7a115c114822d0eb21aa40e3813d016a18b24fdc4710882115a4fcc1c713ef02d409e459787ca2b5a0c8c1910b2d27d6159836893e711c42208afc93df08d404649ed871a0ec2245c069091527ae02a805b05b527a602b805b06dd279e1138ace828f051c10742098826101c10448bd841608240a0823c863f089c53e426f863e09ba02fc05f117927961f483f2937706340c781a902d9258e4dd896282e305c412149e182e2148a2c1ca3d0b0628da4ecc05b13b1277e22189bd0b4f0c742d349d984be008a4ebc477036e061c458c8fd04a51c3e3b2870e913f035c105489d913a22c444f49d5841602b60568416938f020411e47658eca05843d741cf839a073c01149bd83a2271a043c047010e26f24e5c1f5082d0fa6040808307d1264e4c98aae938f074c0114825904e0f8441241ed818a07b24e2c4370642074c20b49c386fe2b9a2b5c0750ad5029605280a7082d27061c282da937f2c8c55349bd808a08f410249b980d203ea140c08d00d20a0245ec421117926de034818a935b08b403481b50315259619182ba8563) (ReplayFast.packedGroup 6 0x8a41168087000a0c2c1e983a280230f543c44005800a08b411280110c7a02d435e4011844a08b400283d30c7e02d435f40058936043411684cf06ca071c03f85fb0bfa08b421f84d70a5200bc1de8127096e04e42ff80050021133e085849b86ca021c24d86691576130629484af89a2257a24dc229045a021c05a86f10842281c4c34365810e08b4114822506ca126c25786b3016a18ca257c22d044a08a41b2810d021617da24dc229010e1d7c114822d02161a321e7c6b3021a17da1b2c6ab0eb602d4317432780aa06220c8c1910479087e25786070dbe02d43cb421d87a60c2a0b7c0bb051504c609581310045021e03f822d04520d5410e8087043e05bc37686250dba0a2c35c416f874a05bc357421f8a761a82043c21d06ca08a41aa807f045a021c083861d0c2614fc3134087820e087c31283a5010d087e10f865b01ca18c210fc2c7064d08761b2835500fe08b41148455089e140c10e821f01760b1c08383278cca0a2c31c421f820e196c318895f09a6130426785f90969087610e81070c35087610e8545095e02dc2a68433071e119c235861d0c26185c0ce84f9061a0c9c24d84f30572087c1e78a0289f309cc3148618843b052410e81070c4d087610e81070c3908762ab84f309f20ae42988ae50439140e1aa807f045a08a422a844f0af215cc34b86a30d421a543488433071e119c235819d0ad2140c210869c8ad31a542fc85690a5212dc09c82730d2618a64d183b08ae708a4116857906ca0d5403f8455089e18ec36f86af0dba15cc219838f08ce11ac0e3819d0c8e18a421e85290a6612fc26884dd03b2086c121812502be06841d8818905ca024c0464629884218a2323c16908421b6231dc63b0dda17ec35883f7145a05a231dc63b02de1ae231dc28b0c4a071c1638a5b0bf32aec314436586aa01fc1168229044a0d9435d86c10d1e25642fc436586aa0d9432383f50c761fcc05a873086cb0d543b6876b0eb61854186832909e6140415c8365043e0f3c185464786aa212441f86250ffa0a2e14585568c4b189451280b7016a1e52312c65b0c0602ec313460592522a4406f45c18c8a0f4c32344a587a621a2105c3d30cb101fe03f820a89270f4c44d448787a6202a1d2c3a512bd0e8e3d1869b02161dc2105c20b063a08b422a8afb125a2bc457c836880ff01fc1c4835c8743124c42642e7884a121c21e42c5821a041c359416f810e0b1a0a4c1070c25021e04386af017217da043c0bb016a18c203fc2e70b8208b422a831d08a6082c0438395141a01fc4968b0d15e1021e22a822d05ce082c21b831d044a05bc043836f118628840a4416f88aa08b4173820b06460c74229844902de230c00e83b9138905be1d082e7063a06cc0b785c1089e0b2c16283f302a61d040c443a185ce08b419184a706aa082c114822508920e841e989551352163c05981db03861de40d243a185ce0c741168455074602cc105832313d208a4229830b0ef2169c4ef81c300e6076c16e84c3098a0bcc2868533074210fc469420b8452089410c8225089e082c1ca84330949082e112822d08aa288411d8a12829302bc45e408788aa08b422484530646082c21b831d13d20894368841300fe05240e9808714e2008a0a4c45308aa08b418e8437064627a422484a7074619ac30280230c4a01cc0a481b302b905260a4819503111b46229844904da105a302c45308920c4e54789c4841710dc18e81d1023a288410542e7863a08b422a82e701660cec41b8455063a0b9c059833b045a097c189831d01660cec12f82830016037c57d42e78c0a0d2417387928c0b11541128229045a18144ea83550da21da43798a21063a2bc43f8833b1512294c18947f188aa08b418e87f1106f19bc46147f188aa0894114822d0c0a28844ea83550da21da4379831d142e2bc23b4c8390ed203943f846f38de61a4c08587868de71bcc403810b0d591bce0e380e5027a10943e646d18da220dc085888e8cd711540f1803105b916162c2884d0de6041c3354103824a040a2aac55506d101fe18e807f1252164a4d7ca210b191816302822d04520f541ec89ae94430d2c4968afa935326a43d149af8df60c2c46c83f5114d1816116822505860d544d7860513ab0c741ca8a0d08661e4c49682e706a526be1aa83d90a7625524d4c771021a18824c3c8190dde1e8c4fc866692ab215c465c8d1021a19ca201c40b0806103c20a85ba9187037c1b7433f861e0cfa449c3d30fa5146e28d88ca8f6323041e988c286470ad4191448b844e122a3d7c477152504ce1c081328f4b0dcc518479b842a28823c9c37515c50e6621983988eeb074c4ea470d88462552008c42100211a7e21489a88a1308d428445a78886169a02fc41f00bd189601e8aa2849700ec12f82cb0505091e123824b08ad16de4c38a508b0b1614084810d0d7d16162c2863e8b6319c41ed860e86170c2c3ba85b711261e922d7c2150eed121e29484d1090d0c2e2db87a506161a7c084862486171c342d885af06161e6c3c987b10f5d1e4e11384330732281411a89af13dd0c2e23b87af0f621104386892306161e4a3d8c53b0f6126be245859f13590d0608a819886170c2c211843d0a4e13f41a044cb8392132a4c9c1c916391df61be89fa8b6f1df42db4893821a18923d6c419150516de2db879f88ea)) (q (ReplayFast.packedGroup 6 0x96e183825b009e0b9c40143c1845a01d41c280fa860f1f141e987c6838329a454f41b988f2120a073c1c1152d013e1e0830701ce0f04220804f08de08941e781b887831104027846f01ce27b436287ff081a039c027841908820dec1aa89fb13a6089c2e7416f872205ba073c5c101ce06a60d4887c81cf0f04073804f0b7e14fc2e887ef0ece175605a814c8ba311bc220830706b600141e783d9021621822dfc53f060e013c237844113960e040dc853f8782041c41640e78782039c083883081cf14fc07383c1009e0d541e98801061616fc436453f809e0dec237844113960c1c073c04f06aa0f04073853f0b9e1ffa29fc04f06f611bc22089cb0a7d0f061e08a270d89173e43e86c510d619143bd85bf884627e22dcc1fb02b916be1c184191501168e22089fc810b08cc042856e8b372a6c3954597846a0a020f2c22d03c9162e2d0808d012629f22c0c4730b02094a0f5c65703d516060e084730b0113ee1cc84fa8b0306b42b489a689e704940d982868007000c279454580061512098c003026115e6001884a88fb000c23e44fb800613ea25dc003097515de00185ea8133000c04c44ed800613b21fdc00307f503c600180f08adf000c4f7435180060d422b4c0030b2d159e00189d88abf000c4d241cf8006073a2abc003134514b600189bc8503000c140412d800604b228cc003161513e600188e689c3000c29641ad800606b2046c0030119008e0018022894b000c53142eb829e0fca082c38d141e25941b6404f85d6041407e83770782013c1b3c3950949013e08280fd0782013c183846f139a0d9a027c10501fa0f04237804f139a14fa1e0c0fd022a0faa159c22706f20acc4fd41b987b206e2027c87d10d6013c1e044a5886626ba242cae101590c46001843513490ace0018561071a0ffc4d242a3824a10b20b7c0030ada0bfc23788e707e62a842cb410587d60bac07e82a3022a0acc082848510dd041608286c9062205bc3bf4311844a110420d8a6f0c92042443b41058622041451383d30b82042443a4105861a0894237844106fa2bb410b810502de0872082c6c70d22041435243118d8a0c44206c87302121912188c87d061a11bc220837d15da21ec3bd804f10f2071c188855685470a8c175c4a510cd0a8e1f582eb056603f420682a306ce0456237844114e60ffc0d982870b120454251c16d0332065c23442a385461032242c3d310e10a8e220846f05460f4c43a86c7021620ba206c87d105a21cc206877b07ea0b1c36280b3045a01d402181b3031604940af811e881b110423782a302161b12175c2eb07d714fc183c3db0a310bae07e837d08de11044e5830705d60d9e1e9830b0d8e0fd444042eb85fe11bc03a856b03660bac542430788de03f41be8441139621f43bd89590c890ace3ff83d31001088e22082a2842f08cc2d741e580ea063207ec0fd10c606e61e9886483530f4c44040fd87b20f5443d40ad871a2c22023c00303c901161ac843315f6297c2c64043800601d414381a903720e1407e84f905f615ac15989bb003a2a6a003c0ad01ad000e00381bd00050056239840c8007088c00a857706aa0dec0228007008e010c00183670ba2085c2dc8215131605742ed85bf024a26fa10bca670a4e131c0e28b1c808b001c23c800115d900561118007002a000c2bb8215042e16e41ad8367084a0c540e289790006001c10a85b9084a138410b8367135615bc50c804507d60a1c2ea890f0b0101160038003042a16e410b856906cd00560228577000602cc023804302ba049425185b914ca14a425f855f06ce121400a42238aee088c0038003060e085410b84e10b72168c21280b902d216fa251c007131614ec2ed422386ba15dc00380470086154c00185cf0ade057411181250946168a111c00708f2088c12b455388f2089c12b454d883227ca242c007008e010c0d7854c82530dd457940078ace138400381070af1001e003822b0ace106c2708001138604342cd40078006175c27083670bee17e405a80070add00562ea83db0b01001e00185d9084210f42938529097e154c2df8495038e0e0c20c84210006000400a80070baa0ecc09484850b1625dc1168a6f050517e600185d70bb2108421e8529097e0d9c25a85be8bef000c2ec836709c225641834389871216320b8c17114c115ce11681868ad304942584287845a0a1a2a6c12f02b90116022804312c6138223fc03f08fd15164f787768a7f21ec1eb87208807065c201450390120f7438b44fb8b2e27bc54344f980ae023213cc2790f1e09cc3c443618896114c12b42398472141c11f42ab85560d82279ca630675133e18283f2893704fc0ae40298052249c10343cf883223fa1b2ca6514d610aa0b9c173015103d61b280f4874703d407f837915350d964898aca804b0b6401282d485a726544cb407f845a01fa162c435071a0182043c30f07f90016116800500fe021c00282c505a6041c33642d382160b1600282250273215c1e9885c824f13ec2ab406388aa018a03fc6fd07a61c0a017c0b9051500160178005029a0894043807f0fee08b4162863280ff08b4112807f0d560424317407f845a021c08583ce805f00bc0438229044a01fc30f810b0c2901fe01780870452089403f81070edd01fe084802f845208b40438699044a0b4c3474005844a) (ReplayFast.packedGroup 6 0x1a0420d83d3039a0c94220846f060607ac0e7857b03320fca181c441000a106c4e1835c80230f4c1528a650a5212fc0e683250022152c54c830280230f4c0258005039a06cc192828f024a12c4008853f06b90a9621283d30872149c5348853054a109c42c42a5839a10941e984390a5212dc15283070d7a18f405b832d065221144168273106611bc4e64307825e06cc2aa42a5884a10e429484bf0c7a26043b8428f843209520e6c1cd12a2073414782a507a6195408386d6854b073424b428f851e08a40e6841b092e0f4c32a88a5021a228451c836511550a5e1eb88e1020e18320e6c28f054a299429484d1039a0a5c02542a58b7e07361e981cd0cee0cf20e7c3d5101107361e981cd084a10e429984dd0a52134409782291336103c49185f108de14ec41041cd87a619dc19e85cd025e073c4cd81cd0b890a3e1478951051e012c2df8425087214a4268829787a60d5418382e90c32043439f428f884a10e429484bf051e0f4c3c78a990166152c4f885f4851f012c21284390a5212fc10c828f052e0f4c15283038d36041c31042a5800a177c0928254852f012c14b83d3000a086421284390a5213440d982550b1204940af84b114c21d8214bc3d30bf6012c14783d30432001412a8125096204341aa87a2851f012c0028425087214a425f821904aa04941e986390ee109560d9825484b720741ec880a8097012c1ac41498eaa2564315413787a618d2095c41b0605012e12d814900960a3c09b812b0922086431484390832179c152829707a61f4c1468939004e0d6a152c3830a4e13f429484bf12ee2abc449412b826e012c1478149061616f431484390a5212fc28885b509ea1f841ec87cb08ba06cc14381250256077c1df84a5081904de0258136851f1a1424841378fbe0f4c3f3404b84b618a402583430872149c27e83d310a62104146834480970c6c10c84c50b0e0edc1fc8149070618a421c853309ba149c263852f09e2139c29484bf0b620a341e4813707a617fc2ef828f024a09c4152804b02ba068412145ff93261d822d8c3d30b610c6e0a4822b063516c61eb87368b0f13141fc83d30bfd13161fc86290872161c29384c7116e264c40e43438c5210e429384fd098e210c42d828d06850fe60a4822d06350f1e220846f12450c6e335835a84ab061c0c7825514210a3e29484bf0a4e25dc4a94149829212440a4828f11f218a421c852911e613441e98107060f1834250863485d30f5c38b428f829216fc3148439051e041c2d8428f8a4e131c174414986b61a140d98629060e0524147831b078e0f541fc83d30c550fe623a862913f227dc3dd87b50f6e0fe417f87630e190f1e23a87550eae1d4c1da83d90e1a1a343a8431b87a61a9a147c30b0d5218b44fc87bc82930c1c3428219036618a421c8527098e0c6c32f8149024a0f4c262876113261e620a4c4390a5213440a485cf07a6257c31a414988720f540d9852f09e2188c1db83c7026e0574018818902be0a3c51e8148878f11d41e483c7051a0f7c25687848c471dcc08386228cbf0f4c37189930d690c6e23a84390a4e131c29784f10a5212fc185866901ba197c332831b051a0f643278aa90d1b0bfc3b1468586b619de114866b80021eb2334c6fb0ce2151c18546658e0202d433b465f8dca196e05a865e808708b4021416f871a05ba267c475099d0cfe214833e8b2311242c845fd85fe29da18cc04f10fd04ce18c81328bb708944eb45cf884a26aa2c8c44f147d161e21f8527098e0f6c389873913261c621d0c58507a60cf62c38591067a0e822c3c6bd0bfa0434377441592e21a2218dc0b505d31b944c986b6836301b40d842bb801e01cc01f858683db041c36741e18cf61c14083885e839b10540f081cc81a3176c15d80d105d107a620a831b063204b40f441cf845607b20e6c133039a173c53881ce86870d0c58e40a386fe0c7c051872a8cb3113c0c3436587c20d92324c0b30251191e17182e50471131631c84c50a6610f431dc42508421f7a31cc4950bbe1ee230fc3d30c3d1176116806f08b918ce006812b0eb118c645383f50df5160623285808c531084314462f9332206223ec081010608fc23e449189221c441e9871289230f5c24841eb839a07aa314c423084a1f52208c373082100e601c81868823101c2084627862a0dd41b789290bb1187e3e087dd021a18aa30ec3d70615186e1b988c28c33058451e42ab81720aaa2aac2870b891046208838d0aaa02b230bc39101190f8e11b83e707c5154e1bf84791515092610a81af0aa509161228248860708ac4e142f186f60bc425c422f845e1eb201cc03903150bee18182fb011918563a583dd112d184e36683dd0d09181e39983dd110d17fe1eb87448bf70f5432645f98c1a0f5c33843cd954e14cc26e852909a226fc121852314da0f3408845f786e6115a03dc00b00f50d4e18a835285d3012417485da806f00dc03d872a8bd704a436180488bb70c5c1ba88c301460dba2ecc41908860c5c20b45d7952a225a2e7c0c70b9d14de0468a1f060a12e216ac2d50a6e0b622e8c3d30cbd16fe4b785be8b9f0304011438b842a06ec12642b787160da43d28101056e17922dfc99d0e3915ae3ba889e885710ac4b082428a7f0bfc143856b03060104520440d84e202cc50c430784b606a2173c225079d)))) (q (q (q (ReplayFast.packedGroup 6 0x119456d80848057133c01582fd010905be1be816e8243048411542dd883225ea073c47701cd0b6e22a859085ab2b4c30242cb80ae14da15fc0190a390ade00c8708854f19d437f87ab0a8e1f920f3c57101fd07362a7837f056e023209bc1cd0bea256409b41cd8ce2256445340d1839a18c2023c31701a2011c0f3426b89021e2c4ae424187be29b211bc70b07ba1e22114c3430689084e0ce825283ab0754135405b80ae016c1b64207844e1c8a0f4c30f0fb501ee03d80a2806f0dfc113803683cf03440944191872a1662051c37f0146166a0b0c3730711034652980d0828b163c4e0412f86161b3c3e585470c9d04b65228a47053e260a095c4750799032e106807c818f0e9c2ab823700c1030606b820e816f0b94171846c80fb045c492407788822c44251403b807626ea00cc12f102a0062033c07d14f1011e15f866f0c3500fe0b088d8804b0c8405b401985a6006440a840a803705cc4e840198816072c1098601004a00fc023801900360ee400081a4808f079c1c084370396106c06580c70182011c0f1878d00ce09ec16d80011231019e011812d027e11a2023c0cb0182031c033838103ce10dc0e581a7008e008413d832505ba243403b8145138e081a023c4370396069c0118047027e113c0c88206819704cc0f440678702079c21b81cb083611041f1846f073208a418983cf096602342bc82fb05b22ad4120806704f6008c096849a807f102c012860104260d7421b81cb034e11d417f803f123e04ac17584cd028a081a01fc56d06fa0bfc0e5841b059600fc065865706460a9a165c4370396106c26d81e90892246416a41e98836136c5758449062604b2012c6010816084c1ac81e706b6103401280c7007e10842fe40258702102c10981e705fe10340df802508ea2bac0f4814505d60b2c178874d040a190c4d988e0892f236c46b8297117510361c081e70396106c21a89fb081a04fc192814515d50c9620d80c701820c92234c3f102b906fe0df83e8884301dc04883e8833f067c482440d886a11043c88a8f0ad50f2633e86148667006c14289ea86470c8c1dc85a6864b115422483250772008c20b833313d50c9613d826b064a1e3455a43658846108445a4213834e084c008422986ea0d9a09cc2ff0aa104be097841b08161034114800114de174a097c1a700220d9409c81a70022103409782290366063c2348075021a0f22234c011021a11a2206c1a7081904e60d3813888d3042c3014403880611a408686f487d30fa426744698c82100c3604139802204e21fcc3f90c0507a64f581e8807f0ce401f41e983d20cea0b0c81f02c21d2215fc2bf142e17aa22ec8251055111e1e988de8857181c1ec83db0e49109e517818684eb09d421388a882271594089442784e609dc44a427584ea09dc444440d80220b4a205c1a70021100e0848107109d0fe6336810b0c810f3622185f6812b02540c743c98ca219ca1dfc3d30ce50d962d288d2868b2284139888c868709d413b888486370d0c18d829d054229621a1ca57131a0a7c52a433189c200aa196c01f05090c6e4c7829b13210b26164831b0a16259a192c38105b5032e00f800f01950c6e150829d14550c1e23c84f6827716dc18385b31311043e0878a1b027504161b98104860f292c14d8984847f022c11f403f807e129c00f80ca86070cc420b42a7923a29fc3cf416f85fe05bc25c42a5886a02b214bc42312d50a3e02c8055149a062a12dc53d09f2288c046422b88160664201846883c317a42ee4087876e021a0e6c5f507ea16b20b8c3d30f9104de1e985fa80970f4c31040118022012c3f084910022012c3e1862d054e06cc008804b026e04bc1438972826f004402587c30c5a0c2c4ac87d1078e1fb41e687bc8097012c008849907a618ac08386a68097004402581370922106c0a4c001004d04de008861e80970044025861f06aa0f4c0a487ce816f2a3c2c940118022012c05b8171026e073421284390a6613742938a690c0211d417f842b03c224241c78512839b00442c28137802202dc09b8171039a08ac20d86010447000453741cd83da0f6c0e641ed8ce204344674171816e16fa09bc0b7084a004421c853309ba14a426884bf00960c2c0e281d9026e07b411181710c6e260440742238c1e260439a41ed86aa07343978171103907363a1810d0c1d04de185871f0e5e215205bc425002210e429984dd0a4e29a429484d10096001405b81cd026e106c09785f10b0a11d40f68a6f05fe10ac1d541ed8b9607ac1ec81070ce107ae0f6864e839b02dc02580050366109400884390a66137429484d1026e04bc14385f104b504de0258005084a004421c8529097e0c2c2ef8125051d02de2128011087214a425b863f026e1afc42a81cd107a02dc1968277105d0736008863f084a10e429484bf026e1afc2a3830b0cee161209bc011009621540d9800510b604dc09782870bc104de185828f038a04942234011802204dc1e982970b7d04de0088137039a0f4c1eb874506ca1d2a0e6c60108de088a09bc425087214a425f8011039a0f4c1eb883b13021832008c011025e0f4c1528a650a66137429484d1009600140d985f103d60c0c1838107026d0c1e37c83650dfd0c0e14383d5112e0d9444841eb80960014008812f0366063c1528a650a66137429484d10be2) (ReplayFast.packedGroup 6 0x26fc09284e5048604840af81a10ae61c82022c0190ef5010600c80ad075a02c405380470ac20e342218045086a0b14063809900c21044046809701de0d6420c831700921e4c09485d900820b5c2dc40ef875a158421a8061018e1044162838d08e202c4053837308860d9c0b0858b08a60a9a022c3ad014e0e341b980450f261bdc09440ad86e60e34056840906d20a941d680b1014e01143cf816481630e341b982df05ca1212053c38d0f3e02c41b9838d014e0eb40e680ad05ca03bc08241cd875a0e341b9840906d2006452985e481df0e3403082ca816311c41b980b10812283c077808881630eb41b9838d014e018405682e501620b2c50740b188e2100405880ef0e4502c61d680ad05ca0e343cf8104808f011c18283ac808f0bac00c82b3008e02c404281cc85d70e343cf41cd92120d62058c2eb071a166423883730116020c1d682df05f202dc17281cd01610bae1c685990ac20dcc15982eb0032011c02242eb86e60bac5404331813e215a196c3d30c6d0c4e1ed83d30c1d0c06218831281d326d407489dc84730c2c1f087b282ff1b4c34984e50d590386321817f01c1024604889e4839b08e401b8409039902ae180845a804b0354055802484471064111432b87c611bc17d83f28097012c18541e58646079209ac021001e04d2030c38d015a0674030432780320322192ca3b146605fc500432382be148a190c28706821622189c30d0176137a183c307095e1362183c2430342040c14342fd842a2bfa178c44711a90bbe2a581370c490bae1c6847107fe02b4235819d0aae0eb2171c019061502a61978284803702a400d42dd801a2142090c9e10911019e25b84bf02410026004806685af07cc10c420989aa257a0a3c6a1023e1ae2057c4070826051c1044041882e045c05785768077010401d42c988e6081a15bc00b06590ac6040890282fb1c74552873e82e711344e7409f813e05f41ad8231042a06f423c825708aa0fa40b9417d842a2bba0b9c08d05fa0cc425c40c7818e0eb207ac2fb091a0b5a054c0a902e605f44ed40a1814203d2153c3470a69035e34580b50c21001e0038a8f01ad09561c180c308fe2862127c3df0789027e04f8233071615a2115c03d026907ae182806b0561031e21a80c683930024199418180b20c9a0b1c01d03a204fc44f413d830e06540ae4137802201ee00c807a819b0e5c4fa407b81a201ec066822708ee04f2097c153049d0226202848e80f70d7406880cd0f3e0bfc2a781bd114606e4270806b011100de01b807b1535033609780d10b460d74068812f08b20acc09b83c706aa095421c85290a4e131c06d8163038a0f6c39683b507b2033428f416387b21d744c9878481b70f4c06d4137837a06e41bf822b02c60d62097c12f01a211dc3008001124504be1ae860101a206dc0dc89e7044e0a3c23e823f02a606dc0dc851914290346068801082470ecc38640d180320f4c068812f024604dc20c838115020c2c382841915021fb40e2897513ee19ea09bc43f0a52048c185812f01a204dc25f818103d6145454c4181896e12fc2a08225025e1adc36d8495024a0ef40d8818109f61b9209bc8af07ea1c12091c30b07b61a2438c8713039210944fb860e81b7036c3f640d187a6006409b830b024604bc0688aa70a4e29a429484d108ee06dc0f584b1024a28540af8a6104d6206a0f5c477044a0fd43e8813d80020f3a09bc0d1025e0bfc12083ae82471aa4068830b154e14a426884b1024a28540af8a610d6d034600c8aa70a5212fc1e9830b07b6105202fc0190246017c3c4805f02461b3440485d50c99017e00c812307aa207402f85e3116e1bec0e38423027a02d4338405f8032017c068812307aa1bec1aa810b119d034609180d10bc5017e00c805f02461dc435e863d016a05343fc412387b2017c1e981eb1069048605d81df077a0caa066c729061e1c9a02fc05f019a0a9c300801908e6285409085e3026e1ebc284816d02460b741ad421184221e8a153c601019a1e6c097c019087e14a425f83d9025d087e37f87e5084a07144fb86748423199c37785470fb9033606685d7019a017c108888d043e09764ae8a6d05e6282a10fc211019a1b3402f888d02121822108c211154e149c53481bd08ee017c066801902ea085413586670dde1e8c2e787dc8423017c06683dd0c261cfc084860c825f0f4c09740cd819a084410f83d90da6194c2e787cd046f08540ba421f87920846553852714d203341ec81bd08ee017c135841f1412192c4fc8806819b006402f870900322a9c29383d914d211dc0de826b0f0d017e10f8211056e03341aa82a704ba08dc02f86090a0627e430942a7842a06f413cc2330499097612e821f019a0d5415b805f07b60f6430487150cfd033610f82b7042a084406682c90a9609fc4f182a704f10b2610f82b704220a9c12e42b7837a085423c8a15044a28d4183863311f90a9e2f982c70855097610f8215042205d41ed83d90e0d09561aa8628843f06f423c86010a822854112842d04aa00c410f84410a9a013c13f82a707da16042ed83b1003a0084091845104ba0bbc16442a78a820ebc26782fd0ade281210fc2e307be1fa411284390a52134425f815f003229b415382b707a6148c1d587ad043e2a643df42e3844a06f4267863308f222c2115c3e508f2)) (q (ReplayFast.packedGroup 6 0x11cc024808f07be11b423380e70812031c04240498032166402487a7092223840a28950811f0ddc2cc807b003224b404784330b19023e31d84390a5213443d3849109620714022808f07ae05e4110881c811f1d1c39b82970e8901e624a81df01ee0f5403c407d811608d41f3809c80f320141fa86ac80e70854004406f86b6003c1ae406d8f3e138425640658176049c0ee4063809e00ca028c1c709ad011e10e879c807b1cec1eb88c4807702040418280806723241e988cc804b11b404c83b08047246c04b899e803f237402088d0803701d418f4013860a01b409c400d877e19e2005c289055d00260048001037a11dc1b08acf15fe0934113800b05ba0b6c3bc822b02ba050c10081fb0605002e0008963001607fc0fe820302ba001c09a834700f9002e06c80d5004a007400582c1017900260de847702aa00c4216800d00120d845678173049a112411389270026017c00f802301d2006c387871b01ae1cc2011c7790a1e078c01980a5158e118c1f94013844e112400987790a1e00cc0528ac708c6039a009c031004623d40098063158e0d9c015c04106b5008e01885fd0ab9006e2c1801b016a1d9200fc7030d1628dc35c4009801a002404181bd049a08fc1f284fb00560d6a006c155037a00ec0058035006600340458031001206f407a842d159e02c44ad805f003d00360aa8031085a06f401d800d02d60144004814b004600f4118808c807b067c1024023837a008c126403b801229d453c8083049a0d44011c2330e99007e32e8900800b007c1c1800501f200e4007803b004608ea01dc03b00470004011403b86720d540028383003e0c5412a803b000203140078419024200445218983007a0a8414e8a47148a033429082e1069a0d2413389b10a0900f608685c0807729e404780fa803f06cc00f80ed000a063c05f803b0316019400780390242049458180c50022057c0cc811f1491007e01e8047003e01963d78a9a808f0c5450c804705060c541c18005001a01bc4b489ba808f00f40d7803d0072003c2c48287158604ba01ec00f14be003c01c823b0242284a01cc00f00720044220800508e60f3c01e805f02a62bfa01ec00f007216bc0084039878e0c54219803d08e6011c20c80770882001423983cf00e601940d7803880e70c540d78189143a25a2023c03d008e11040028473079e10cc18a841900ee054c213404782ea00f61aa82188077127c0c7402388ee248a007c00f02a6106418a84370046003c00080cb0042069408b826d0a0a0e0c03e8269000a055427f80728043037c0d38021088a0bf2010c00f004610dc18a8419034a032c3bc83150676113417e400f800a008c0108437062a10640d98187031e0004007846f00ed003e21b83150832069458883b9001e08340998a19067601e42268093012100860118437062a106400081a5004200ec08e83b8807700840118001034a0ee401e803b086e008c1078001034a0084002831508322c4414a818701160cdc0578399047900f601d84370046083c00081a50fd60084002831508320d4c19b8457048a11841dc8b11008d00860118001034a00ec0028437083200841348353066e115c01e87eb041e091423088fd008f14ac32c403d8832000419b800508ae06540d9865880770ce401d803d03060fc4143403d81a600ec061834f000a025401e81f70002248c1f7831b01f900f600281b3027900ee01d803d02ca0e0415d403d81a60c9a01dc3751441008e01d8355062a008c50c833b089a0bf41d040238166072c0e881d30076011c01181c3019d008e1c089eb007a156401180c904ca1412067c5d3087e14a425f81db0b51011e0678047042a055c0ad815303ea0ea421b831503e6033c01d83550396070c20780050832061c2dd808b05620f8c0ec86490739033e01d81d303a2072c209838113d600f42ac8023019209bc1e082b502fd011e01d835503a607440e58413081e10dc0028315083206cc0678031027a00c4002828f026209bc03982b1008d033e0d989bb031605542dd82b100e704ec07e403b846e072c06781cb03a601cc02a81b306aa00ec0e88023006209ec2b38413038610dc002814706ea189c0b083930fae01a4070808d0282040c0a9865902be174c21f85290a6213442868177008a0884317811b101105de1e983d9043a148c405411f85e2117408f82388207258c0ae804b020603ba0a3c00502fe037c1c180f881bf0d541d0407383a200ec0e58005067226ec03981330a5a05dc2ce40738832103c0028335067203fc0e881d30396037c4dd8457024a070c23781b30316057c0a381530cb900ee0e88005007500f6002831500e629c401e89ba83b30c6c2e081d9021b20c4086887683b310fc55681db0a761e020bfc1d315350256018809514f1051e0a3843f02fe14a41ec84bf03b21a6a057c247015d086620183f8837711cc0dd8482839b09cc58041a182ae04ea0b2c05f0ba5058618b812904960dba09cc2bd14f5048600c8218820b0f7c25440ef865a18d2054c2610151033611689b8818f0ddc06640b1844e0e8a056c22d04b5029e23a813880c3022c3234045808a1ffa023c09309750116022831910fa039402386c5016a1912023c31910fa107c21d852909a226fc0928047105a0fac1918a14808f0c6443e841f087614cc26e852909a2) (ReplayFast.packedGroup 6 0x4c03083c700790186025851b008e00cc00983c70e79013624a81c70099012e29d851a808f012c023800c809710fc0258533008e014610480ee809b14cc26e852909a2090c088821a809700640258047808a01340238051020e2122028c3f7009a014405a804702d2041c3fa4051809a006402381070ed9013602886e10dda1ba402686e707b60f640918683020a1b2a028c05106aa0132028c6ed00321a5c03482c70da901360268047108e0f4c422404d8f62013440b83d31025013600c804d02161a5a026c04d024a014408586ec809b146c02f810b009a004c29d8032809b013421f852714d215d437383db0d06003c0d986e1093a00cc031832b0dd2016e1ef8122809b011c02680d10fb1011e035804700b6005401988130dce0184072406b808e016c00a8033083e0f4c375881713f2198a023c019008d01a605a80b90da9016e02d801900e6003202dc05b0a36005406880330fb21b9c20f81c513ee1982030c0b50cc1016e00c87a101a21e7202bca950926225a026c1ef002100d600c87aa804700d402d802302aa056c514814b127a0c941a78069078624da011c023006a015c225806107e5008e011841906920d62011c05b009a28a4011816680d3016c02b8031125624c4192810f11ed013601a805708960fca01ac03502b6016a01ac1a307da11442258035126e0bb41d8403580b6011449d845108320a6c49a827f006a0a1425c825f05b20134499405b80d2016c20c806b11da011403c88eb053601f4477407980d2016c20c82b70b2a2392034c06900d7016c20c806b06920e9c1ab406b80b6015c225829907e501a6022805b083201ac03482a1053a09d44a483a70b9208a2034c045083209fc034406b808a016c20c806b00f20a8414e8949074e0d5c1a5890a80f3011420c806980b601f4034406b80b61064035807900fb0e9c1ae407988320d7402b844b07e6106422881c900b601e44a38a4f0136138449f407980b60e7c4a4805708960fcc20c82b708a2072416182a905ee2684277825909d60ab449f835f09c207ac071892080d7106415b804500b60a7c0d182ff0b2a244202dc04511e201ac20c891500b60d744a5829d05fe09fc4a2406b91e228a402b844b07e601ac4a68045053e0a8403c819b129501e61a7806880d724440b3804503360a8448340699282250c14f88ea80c310641ae8359074e059a02dc419069e0d6202bc15902ae114420c88e907e224ec02282a1053e24d449b827f15f2098c16c4055885207c2027c3d305c5011602281a907a6013c29d888280930124027827700320c2c009870313fe209a024c013115900de08587028027004c01b404189f200ee11689b709d9004e00c80130f4e25444ac83130bf1004e009806e8057155c2d04013802600dc01583e3002e245c0208019045a0a3c140402b805615b4089402b87c6005c48b80130abe02343008025808207aa009c01312a2004c470801900260fd43d340138032004c2b68024802700dc1f18017122e010400c808d002600962d4805f024a10fc29484bf00f1005e21a803705e200ac01280410866227401d841d07fe1164024801700aa1df403f80bb00ae137c06d40578fc622e418088c680ab10d401b82d2802f00dc00b4049886a00dc2e9403b8a7210d401bc015002100ae1d983b711b100962198356802f00641484015804a180400a802b002e00b402d854900fa0bec2b488a2805b089c546806b0ae200b2012c025002e016c03d802b002a11cc01d80570092018411a8037011a0154245404985e6006405b846b073600142e4804880af016c00b841d0872149c2638433004a0bcc03d897d0fba18bc4c988b280ab08d4030859f135a15ba01dc02b070a01d400a803a80930b34460888d0cce233c15582ce804b00940158473035e120a012c02b006e00940418569075d00ee11381e70e5500de113805700aa2c5c07d40258056089c23980f10ade095c034809b02a2122a00bc02b044e0054239854f002e0094080839101e2165c12940258056016c00b854f002a11cc1d3803b004a11ac03083fa804b00ac239837f044e022200bc02b002a012400b80a3006e024c08084651145005e1bf854f08e606e400b839100490126015801508e60124047846d0722005a047c54f046a155c051810100d6185a024c473044e01242a7855702020e4423281bb0119016e0158227042d01260c982128057005400c802b042a054c03d805f0c7610e429484d1096e01243aa879d0d36012c194878f08320e0454087610e161284185404980f618ec21c8529097e017c02486350f72151c35a404989a212fc03d8019096a0bbc20c83811502012405a88e0809318ac30684a10ce100ae00c81bd001209e400c804b01de071c03d863b14b610e200ac015072a00aa00bc2270906094400b81ac802b012400a805b0b3201ec04783ff05920212047c049002a016c2cc807b08e611ac283808507ca15fc1bc807b0ade01a428b80b30e621ee421281c5087614a425f82a303b9021602f8125096205c43f0405b88e60ddc540805b0109012600a859900f611cc00c85ab00920ddc540808588020ffc063836b08d6141c2b781b5160e0c8416840498b3201ec00c85e2802b18042cc8019009200540638379044e152423987a70922022406e83fb016601ac07f40498c02))) (q (q (ReplayFast.packedGroup 6 0x4fc0e88409018100b62b6800b8016004c221860100530014013835a801700cc009843f0012006400f86010bc600141e385d700160f5442a80391039002e21f8045003e002c445400f803e0782004c011001e006410a8009003e17e2007c00f0021005600c805f024a00a2007c013001e005400c801f005a049401785c30b5626fc2f7402f8026003c04f402d835e060404f4013803e00b4009853b0ce900b60178959003200b421f40398a5212fc026403580321e9a017c013003e14ec01a402d803e00b43c7400b8a4e29a429484e3001629741e58480805b13044064029803e178c02b89bf039e2072012c2e91039008e2b68024803f0f6400f8023090d007e02781c7004600a400f84d7024a017c1e380230a76124a014c137003200b4017843f0a5204941e984bf06162564014402f805a049401183d9087e14a425f8783092a2012016c43f0a5212dc022802d006625fc00c802309a20f643c1895f100900b600f802300be08b403f806e805312540774023808a013c21f852909a212fc00f802307a600a40418811000a13cc40782770ac500a601483d30046013c0eb8137087e14a425f801f0d6e1b9425a800f0a4900a61e9804f026e10fc2948533003e00a40078067005900a602783d3004610fc29484bf1022196c25a402387a600a4027843f0a5212fc00f802307a212d40174023805210fc29484b7008a11ec011804f097e007c0598039092a00ea01cc0b3007200a409b801f024a010c022801f0afa1c140d9832b00b61c0201cc029087e14a425b804508f6008c027801f007202cc1e983a50077203c017812904e2158a01cc029087e14a402784bf003e0f4425a83d3005f13cc35b4029887e14a425b804508f6013c29983d3005200b6104880e8053013c1e98023087e14a425f801f005212d407787af020e1fea014c04f087e14cc05a80508047013c21f8529097e149c0198029092a00b41dd8022805b013c09b843f0a5212fc01484d1003e020c25b8045006625fc017802d009e04dc21f8529097e12d405a801f001e1742017c137087e14a425f804f0052134400f8083096e0114019897f005e10fc294804f005200cc25f84b5016a12dc022897f041500be00f802d87a61b6c00786e48053007c09b843f0a5e00a40078033008a13c416183d30b8e2044211800b036620a4411832b07660a341274029887e14a425b8045006625fc1e9880e8047108c0f4401f887e14cc00c87a707a60f6c10487188017149c27e8a690a52138c240830f067e2abc0058a5c803711e417e801b0022174a00bc81f002e23740168023003e00a43f18085038e12bc264802f115201541aa88b8805f008c00f8857007e00cc042881f005e003200fc02d003e0212016c8d1001a00f4011885705a60214006881f038e005c46e85ed007e00cc4e488a9000a22e4265809f0fc5008e042801711ba207c01188b90852117c10485428047232c40f8079006600341aa802f1151005e00b800d00461bf408388568047008c40f4025886a0c441f18917004a0232011c09300321ea40e38047006600344e488a901220d6a00bc2d311b201a400c87a9103e071c01188b908de011400b802d142a01dc18482f1076e0ff200bc01706ea0bc40438032805b08942f6802d0102022c0a98544805b17b42cf802d0dfa06dc112818b00ba1e6c3f180190f5203ac339402d836e00ea011c5ed08660e6427d80810046207c01c802d0d0e01042cf80ac807300643d486fd004600cc2f684fb038e01f41c783d70e92089401c806911520e1c0328125036101f600c87a9038e008c01985990fc60bc421783b712be0f5c269874909d200e418688a880470e6421980190882011c18e8395032201f41b88023161d01e602386fd020e19ca023c2d3007e215c2218027119500fe2218379044e11dc031401f8ce61bf401f801f103e00cc05a84b5097a14041aa8a9d1171007e01f839f0ce61bf405a85ed003e207c25a84bd03821f8c0838355066100fe33986fd016a22a401f844306e6207c25a84bd09860ae4255810710ae148c568807902f61d2201fc6730066207c45486fd016a0a2a014c8570492215c23c822706fe011c044803f042a103c014892e81271104013899681230014169408f81761cc2042c0190f51020e24a812503c9008e01181d4800f008c003407f804604aa03bc02300ed009e011802680fb008c16a407b804629ca03cc023023101ce0118b1080d7008c0c2406980462a02031c02308ad01860118416807b042437e4011807a0042025c02312d20afa01ec03d092201ec01e80150096149c5348a9f12ad012e553860a808f008c2a9403d807a005403d804b008e069c10f8aa704ba14a425f8210807b011c02581af007a0a1c0928061137e09743174061802a01ec25887e4807b011c025801500f600f43f28425087a14a425b8897008a19d40e68061115500f60118047009601ec20f8477040e00cc21e852714d213f401e86670ab61a7c167800511650186002835a8037008c23c801b14e607e41e0404b8096008c0a4404b8046011c025837d00020462025c07b0109011e0d3807b008e18743854047834e005403d87ab154e149c5348047059a06f423b801504d61eaa023c1a708ee005403d87ab036e178c12084ac807b11dc0db826a8067146c023804b0066) (ReplayFast.packedGroup 4 0x260018037000f000c00b83db0e9e04542e9400585a6000e0018009003e0cf40098003003200140048001045d00160098011001610d42208003000e017c00781b308de0f8c002837b00d613b418281550135002e0018015000f004c001801100420d6c00f836509520f7c0b78a6d003e000c00c86ff10421eac4fc8674800b004c008800300420d6a001c00b000e08b403a80030b12053c0c64003800200740098003000a05b41978072800b004c008800b000609f413d80590a5a001c03a822d000a00740a081970142083a003c0230016004c001800104fa020453c8011028200741c180a9009625b4012801306aa008c005800304f60004008814104fa00b4296801d000e083c0ce80a68047004c008800b000609f413d802d0a5a009400e802306aa00ac252800100c2004c005800304f60ee2015c47502c6029c47d802a805b00b4012c009003e00941eb801f00260d6c002800902f900960f68854803b007400580130022000c13d8053086a09f423a82ff037e29e401280a707e606ac0228009047a04b2012c01f002210d421b804507be29b424b401d802210dc1ad40038026002c00185590166001400f8035029a0092001c35b0026002c0088045070600b423a82ff0bfa247411180ab00e200c407982930006068450c806d003a)) (q (ReplayFast.packedGroup 3 0x4e00f80330886009c00582e30032023c00940218002042c00a401f85c6004c00581c71392003200bc30705c5000e0018016801b000c006401d8006174a00dc003113100660018702802b000c42e4013800622b2008c00311a5003e00188be8017000c41340098006238a000c0030002002438140018006002c00788d308ee011401980050002248c03d82f511590026001800f0012234a007c003000a069c185882700361c0c39880b50019002e0018443000a089423b806306ee174a004c00302120032003c003002e002442e8473000e1104024800305a60b9c2e940098006005c4a780030012234c001816f0ba5) (ReplayFast.packedGroup 2 0x41e980028003007400d8005000200540058007002e0062003c00d0066001c004801306c6003c1aa8010801b000400a801f0032041c006401f8026110c0148004803b0f64001401180420042009c005000200540098011003a042c00c401d8002005400e80170015)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16844 : (runProg 6 (evenMask 217) (s16844,get4 s16844 0) p16844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h3 h15 h16 h23 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u13 := (R u16 (R u15 (R u7 Z707 7) 15) 16)
  have u11 := (R u16 (R u15 (R u7 Z710 7) 15) 16)
  have u31 := (R u16 (R u15 (R u7 Z713 7) 15) 16)
  have u47 := (R u16 (R u15 (R u7 Z714 7) 15) 16)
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
  have good : Claims4 f s16844 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1385,(R (R Z7217 u11 11) u28 28),Z1385,Z1385⟩,(R u121 Z2952 121),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1760 u100 100),Z3320,Z4927⟩,⟨⟨(R u16 (R u15 Z759 15) 16),(R Z6188 u11 11),(R u16 (R u15 Z759 15) 16),(R u16 (R u15 Z759 15) 16)⟩,Z2071,Z3733,(R (R Z5047 u115 115) u117 117)⟩,⟨⟨Z1107,Z6834,Z1107,Z1107⟩,(R u126 Z2391 126),Z4190,(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5576 u93 93) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z7262 u11 11) u31 31) u47 47),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,(R u57 Z3020 57),(R (R Z4793 u76 76) u114 114)⟩,⟨⟨(R u65 Z415 65),(R Z5768 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1831,Z3378,(R Z4950 u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6266 u13 13),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2125 121),Z3837,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨Z1182,(R (R Z6901 u11 11) u13 13),Z1182,Z1182⟩,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z4260 u93 93),(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5619 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1606,(R Z7689 u28 28),Z1606,Z1606⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4836 u76 76) u124 124)⟩,⟨⟨Z476,(R Z5817 u114 114),Z476,Z476⟩,(R Z1923 u117 117),Z3566,(R Z4989 u124 124)⟩,⟨⟨(R u84 Z948 84),Z6602,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R Z2212 u11 11) u44 44) u47 47),Z3883,(R Z5293 u115 115)⟩,⟨⟨(R u120 Z1228 120),(R Z7048 u11 11),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2629,(R Z4384 u93 93),(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5656 u100 100),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,(R u65 Z1694 65),Z3247,(R (R Z4877 u76 76) u114 114)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5868 u115 115) u124 124),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R u71 Z2010 71),Z3644,Z5021⟩,⟨⟨Z1032,(R Z6753 u11 11),Z1032,Z1032⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z4044 u76 76) u124 124),(R (R Z5334 u93 93) u114 114)⟩,⟨⟨Z1317,Z7120,Z1317,Z1317⟩,Z2836,(R Z4650 u114 114),(R (R Z5495 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5536 u93 93) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1390,(R (R Z7224 u11 11) u47 47),Z1390,Z1390⟩,(R u121 Z2956 121),(R Z4773 u76 76)⟩,⟨⟨(R u71 Z329 71),(R Z5715 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1767,Z3333,(R Z4933 u117 117)⟩,⟨⟨(R u16 Z771 16),(R Z6204 u11 11),(R u16 Z771 16),(R u16 Z771 16)⟩,Z2083,Z3759,Z5198⟩,⟨⟨(R Z1125 u118 118),(R Z6843 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2428,(R Z4200 u93 93),(R Z5367 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5583 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1544 126),(R Z7271 u11 11),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z3030 57),(R Z4798 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5777 u114 114) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1871,Z3454,(R Z4962 u117 117)⟩,⟨⟨Z882,Z6356,Z882,Z882⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3859,Z5260⟩,⟨⟨(R u120 Z1212 120),(R Z6910 u11 11),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u108 Z2486 108),Z4286,(R (R Z5406 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5630 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1639,(R (R Z7740 u28 28) u31 31),Z1639,Z1639⟩,(R u126 Z3199 126),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R Z487 u76 76),(R Z5827 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1954,Z3574,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6634,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 Z2220 108),(R Z3984 u76 76),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u57 Z1248 57),(R Z7056 u13 13),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2637 u52 52),(R (R Z4414 u93 93) u124 124),(R Z5458 u114 114)⟩⟩,⟨⟨⟨Z287,(R (R Z5668 u100 100) u117 117),Z287,Z287⟩,(R u65 Z1701 65),Z3259,(R (R Z4884 u76 76) u115 115)⟩,⟨⟨(R u16 Z663 16),(R Z5990 u28 28),(R u16 Z663 16),(R u16 Z663 16)⟩,(R u71 Z2018 71),Z3661,(R Z5031 u115 115)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6758 u11 11),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2342,Z4060,Z5341⟩,⟨⟨Z1338,(R Z7132 u28 28),Z1338,Z1338⟩,(R (R Z2877 u115 115) u117 117),(R (R Z4680 u114 114) u117 117),(R Z5502 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5555 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1421,(R Z7243 u11 11),Z1421,Z1421⟩,(R u121 Z2961 121),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z5738 u114 114) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1791 u3 3) u39 39),Z3351,(R Z4940 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6214 u11 11),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2100 57),Z3776,(R Z5216 u114 114)⟩,⟨⟨(R u71 Z1163 71),(R Z6851 u31 31),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2435,Z4226,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5596 u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1584,(R (R Z7284 u11 11) u47 47),Z1584,Z1584⟩,(R u57 Z3034 57),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u65 Z431 65),(R Z5794 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1898,Z3501,(R Z4971 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z6494 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u108 Z2166 108),Z3863,Z5267⟩,⟨⟨(R u84 Z1220 84),(R (R Z6922 u13 13) u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2504 u80 80),(R Z4300 u117 117),(R Z5414 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5637,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1655 u80 80),(R Z7749 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u126 Z3205 126),(R (R Z4857 u76 76) u124 124)⟩,⟨⟨(R Z492 u76 76),(R (R Z5841 u114 114) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1965,Z3591,(R Z5010 u124 124)⟩,⟨⟨(R u84 Z1010 84),(R Z6715 u13 13),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u108 Z2225 108),(R Z3998 u76 76),Z5316⟩,⟨⟨(R u121 Z1276 121),Z7083,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2735,(R Z4478 u100 100),(R Z5469 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5683 u100 100) u117 117),Z291,Z291⟩,Z1712,(R u126 Z3293 126),(R (R (R Z4890 u76 76) u114 114) u117 117)⟩,⟨⟨Z686,(R Z6018 u47 47),Z686,Z686⟩,(R u71 Z2023 71),Z3696,(R Z5037 u115 115)⟩,⟨⟨Z1077,(R Z6766 u13 13),Z1077,Z1077⟩,Z2347,Z4082,(R Z5346 u114 114)⟩,⟨⟨(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z7178 u11 11) u13 13) u28 28),(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4714 u117 117) u124 124),(R Z5510 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5566 u93 93) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z7252 u11 11) u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4788 u76 76)⟩,⟨⟨(R u71 Z370 71),(R (R Z5748 u117 117) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1816 u100 100) u115 115),Z3359,Z4945⟩,⟨⟨(R u65 Z847 65),(R Z6244 u13 13),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2117 121),Z3824,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z6884 u11 11),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2444,(R Z4240 u117 117),(R Z5384 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5607,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z7589 u28 28),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨Z456,(R (R Z5805 u114 114) u124 124),Z456,Z456⟩,Z1919,Z3546,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6544 u28 28),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,(R u108 Z2177 108),Z3875,(R Z5281 u117 117)⟩,⟨⟨(R u120 Z1224 120),(R Z7041 u11 11),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z4322 u100 100),(R (R Z5425 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5642 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1659,(R Z7777 u31 31),Z1659,Z1659⟩,Z3211,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z5858 u114 114) u117 117) u124 124),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,(R Z1974 u118 118),Z3615,(R Z5016 u115 115)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z6748 u11 11) u13 13),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z4022 u76 76),(R Z5323 u117 117)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7099,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4506 u100 100) u124 124),(R Z5482 u114 114)⟩⟩,⟨⟨⟨Z295,(R (R (R Z5693 u100 100) u114 114) u115 115),Z295,Z295⟩,Z1729,(R u126 Z3306 126),(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R Z701 u80 80),Z6138,(R Z701 u80 80),(R Z701 u80 80)⟩,Z2058,Z3713,(R (R Z5042 u114 114) u115 115)⟩,⟨⟨(R u54 Z1083 54),(R Z6815 u47 47),(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R u126 Z2384 126),(R Z4098 u114 114),(R Z5353 u100 100)⟩,⟨⟨Z1373,(R Z7207 u11 11),Z1373,Z1373⟩,(R u57 Z2946 57),(R Z4738 u76 76),(R (R Z5515 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5531 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1386,(R Z7219 u11 11),Z1386,Z1386⟩,(R u121 Z2953 121),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R Z5704 u100 100) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1761 u100 100) u114 114),Z3322,Z4929⟩,⟨⟨(R u16 (R u15 Z762 15) 16),(R Z6192 u11 11),(R u16 (R u15 Z762 15) 16),(R u16 (R u15 Z762 15) 16)⟩,(R u120 Z2072 120),Z3735,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨Z1108,(R (R Z6839 u28 28) u31 31),Z1108,Z1108⟩,(R u126 Z2393 126),Z4192,Z5363⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u126 Z1539 126),(R Z7265 u11 11),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z3021 57),(R (R Z4794 u76 76) u115 115)⟩,⟨⟨(R u65 Z418 65),(R Z5770 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1839 u44 44) u52 52),Z3413,Z4951⟩,⟨⟨(R u65 Z856 65),(R Z6268 u13 13),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2126 121),Z3840,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R Z6903 u11 11),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,(R u108 Z2481 108),(R Z4266 u100 100),(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5621 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z7733 u28 28) u31 31),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4837 u76 76)⟩,⟨⟨Z484,(R Z5819 u117 117),Z484,Z484⟩,Z1924,Z3569,Z4990⟩,⟨⟨(R Z969 u115 115),Z6610,(R Z969 u115 115),(R Z969 u115 115)⟩,(R (R Z2213 u11 11) u44 44),Z3886,(R Z5294 u117 117)⟩,⟨⟨Z1235,(R (R Z7050 u11 11) u47 47),Z1235,Z1235⟩,Z2632,(R (R Z4400 u93 93) u114 114),(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5657 u100 100) u114 114),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,(R u65 Z1695 65),Z3255,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R Z650 u93 93),(R (R Z5871 u117 117) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u71 Z2012 71),Z3649,(R Z5023 u114 114)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z6754 u11 11) u28 28),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),Z4054,(R (R Z5336 u93 93) u117 117)⟩,⟨⟨Z1326,(R Z7129 u28 28),Z1326,Z1326⟩,(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z4654 u115 115),(R (R Z5497 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5538 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1391,(R Z7230 u11 11),Z1391,Z1391⟩,(R u121 Z2957 121),(R Z4774 u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z5719 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1768,Z3337,(R Z4935 u124 124)⟩,⟨⟨(R u16 Z774 16),(R Z6206 u11 11),(R u16 Z774 16),(R u16 Z774 16)⟩,(R u57 Z2086 57),Z3760,(R Z5202 u114 114)⟩,⟨⟨(R Z1126 u118 118),(R Z6847 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2429,(R Z4206 u100 100),(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5586 u93 93) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1545 126),(R Z7273 u11 11),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z3031 57),(R (R Z4807 u76 76) u114 114)⟩,⟨⟨(R u65 Z427 65),(R Z5778 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1879,Z3456,(R Z4966 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z6362 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z2161 u46 46) u58 58),Z3860,(R Z5262 u114 114)⟩,⟨⟨(R u120 (R u84 Z1215 84) 120),(R Z6912 u11 11),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2488,(R Z4292 u114 114),(R Z5407 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5632 u114 114),Z141,Z141⟩,⟨Z1641,(R Z7741 u28 28),Z1641,Z1641⟩,(R u126 Z3200 126),(R Z4852 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5833 u117 117) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1957,Z3575,Z5004⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z6642 u47 47),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 Z2222 108),(R Z3986 u76 76),(R Z5302 u114 114)⟩,⟨⟨(R u121 Z1265 121),(R Z7057 u13 13),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u54 Z2722 54),(R Z4422 u100 100),(R Z5460 u117 117)⟩⟩,⟨⟨⟨Z288,(R (R Z5674 u100 100) u114 114),Z288,Z288⟩,(R u65 Z1703 65),Z3260,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),Z5998,(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,(R u71 Z2019 71),Z3663,(R Z5032 u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6759 u11 11),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2344,Z4064,Z5342⟩,⟨⟨Z1339,(R Z7136 u28 28),Z1339,Z1339⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4686 u114 114) u124 124),(R (R Z5504 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5560 u93 93) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1422 84),(R (R (R Z7248 u11 11) u28 28) u31 31),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2962 121),(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u71 Z364 71),(R (R Z5739 u114 114) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1813 u100 100),Z3352,Z4941⟩,⟨⟨(R u1 Z823 1),(R Z6216 u11 11),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2102 57),Z3789,(R Z5218 u117 117)⟩,⟨⟨(R u71 Z1165 71),Z6858,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2438,(R Z4230 u114 114),(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5602 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1586,(R (R Z7322 u13 13) u28 28),Z1586,Z1586⟩,(R u121 Z3056 121),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z440,(R Z5796 u114 114),Z440,Z440⟩,Z1899,Z3505,(R Z4972 u93 93)⟩,⟨⟨(R u84 Z904 84),(R (R Z6534 u28 28) u31 31),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2171,Z3864,(R Z5271 u114 114)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),(R (R Z6923 u13 13) u31 31),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R u57 Z2509 57),(R Z4306 u124 124),(R Z5417 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5638 u114 114) u115 115),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1656 u80 80),(R Z7753 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u126 Z3206 126),(R Z4858 u76 76)⟩,⟨⟨Z535,(R (R Z5848 u117 117) u124 124),Z535,Z535⟩,Z1968,Z3593,Z5011⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6726,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2241,(R (R Z4002 u76 76) u100 100),Z5318⟩,⟨⟨(R u121 Z1277 121),Z7084,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4486 u100 100),(R Z5475 u114 114)⟩⟩,⟨⟨⟨Z292,(R (R Z5687 u100 100) u114 114),Z292,Z292⟩,Z1723,(R u126 Z3294 126),(R (R (R Z4892 u76 76) u114 114) u124 124)⟩,⟨⟨Z695,(R Z6040 u13 13),Z695,Z695⟩,Z2030,Z3707,(R Z5038 u117 117)⟩,⟨⟨Z1079,Z6794,Z1079,Z1079⟩,(R u126 Z2377 126),Z4084,(R Z5347 u115 115)⟩,⟨⟨Z1368,(R (R Z7180 u11 11) u13 13),Z1368,Z1368⟩,(R u120 (R Z2928 u118 118) 120),(R Z4734 u76 76),(R Z5511 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5568 u93 93) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z7254 u11 11) u28 28) u47 47),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4789 u76 76)⟩,⟨⟨(R Z386 u80 80),(R Z5749 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,Z1819,Z3372,(R Z4946 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z6248 u13 13),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2119 121),Z3830,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u71 Z1172 71),(R Z6885 u13 13),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2449 u79 79),(R Z4246 u124 124),(R Z5386 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5611 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z7594 u28 28) u47 47),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4828 u76 76)⟩,⟨⟨Z459,(R Z5806 u114 114),Z459,Z459⟩,(R Z1920 u117 117),Z3550,Z4981⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z6550 u28 28),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z2187,Z3880,(R Z5286 u114 114)⟩,⟨⟨(R u84 Z1225 84),(R (R Z7043 u11 11) u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u54 Z2567 54),(R Z4354 u117 117),(R (R Z5426 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5643 u115 115) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1672 1),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z4866 u76 76) u124 124)⟩,⟨⟨(R u16 Z557 16),(R (R Z5859 u114 114) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,(R Z1975 u118 118),Z3616,(R Z5017 u117 117)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z6750 u11 11),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R Z4026 u76 76) u114 114),(R Z5327 u93 93)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7107,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4510 u100 100),(R Z5484 u117 117)⟩⟩,⟨⟨⟨Z296,(R (R (R Z5694 u100 100) u114 114) u117 117),Z296,Z296⟩,Z1743,Z3317,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R Z702 u80 80),(R (R Z6172 u11 11) u13 13),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u120 Z2059 120),Z3715,(R (R Z5043 u114 114) u117 117)⟩,⟨⟨(R u54 Z1086 54),Z6818,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R u126 Z2386 126),(R Z4106 u117 117),(R (R Z5357 u100 100) u114 114)⟩,⟨⟨Z1378,(R Z7208 u11 11),Z1378,Z1378⟩,(R u57 Z2947 57),(R Z4743 u76 76),(R (R Z5517 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5532 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1388,(R Z7220 u11 11),Z1388,Z1388⟩,(R u121 Z2954 121),(R Z4750 u76 76)⟩,⟨⟨(R u71 Z325 71),Z5710,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1762 u100 100) u114 114),Z3323,(R Z4931 u114 114)⟩,⟨⟨(R u16 (R u15 Z765 15) 16),(R (R Z6200 u11 11) u31 31),(R u16 (R u15 Z765 15) 16),(R u16 (R u15 Z765 15) 16)⟩,(R u120 Z2076 120),Z3737,(R Z5053 u117 117)⟩,⟨⟨Z1119,(R Z6840 u28 28),Z1119,Z1119⟩,(R u126 Z2394 126),Z4196,Z5364⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1541 126),(R Z7267 u11 11),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z3022 57),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z5774 u114 114) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1842 u44 44) u52 52),Z3417,(R Z4954 u100 100)⟩,⟨⟨Z864,(R Z6272 u13 13),Z864,Z864⟩,Z2136,Z3854,Z5258⟩,⟨⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R Z6904 u11 11),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,Z2482,Z4274,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5626 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1633,(R (R Z7734 u28 28) u31 31),Z1633,Z1633⟩,(R u126 Z3195 126),(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨⟨Z485,(R (R Z5824 u114 114) u117 117),Z485,Z485⟩,Z1951,Z3570,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6618 u47 47),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R (R Z2214 u11 11) u44 44) u47 47),(R Z3974 u76 76),(R (R Z5298 u114 114) u115 115)⟩,⟨⟨(R u57 Z1239 57),(R Z7052 u11 11),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2634 u52 52),(R (R Z4402 u93 93) u115 115),(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨Z285,(R (R Z5659 u100 100) u117 117),Z285,Z285⟩,(R u65 Z1698 65),Z3257,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5962 u11 11),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u71 Z2013 71),Z3654,(R Z5025 u117 117)⟩,⟨⟨(R Z1070 u93 93),(R Z6756 u11 11),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2320 u13 13) u46 46) u61 61),Z4056,(R (R Z5338 u93 93) u124 124)⟩,⟨⟨Z1336,(R Z7130 u28 28),Z1336,Z1336⟩,(R u120 Z2859 120),(R Z4666 u124 124),(R Z5498 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5545 u93 93) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1392,(R Z7231 u11 11),Z1392,Z1392⟩,(R u121 Z2959 121),(R (R Z4778 u76 76) u114 114)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5732 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1773,Z3339,(R Z4938 u93 93)⟩,⟨⟨(R u16 Z777 16),(R Z6208 u11 11),(R u16 Z777 16),(R u16 Z777 16)⟩,(R u57 Z2089 57),Z3762,(R Z5204 u117 117)⟩,⟨⟨(R Z1127 u118 118),(R Z6848 u31 31),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2430,Z4212,Z5372⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5592 u100 100) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1546 126),(R (R Z7275 u11 11) u47 47),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z3032 57),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z5784 u117 117) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1893 u5 5) u39 39),Z3498,(R Z4968 u93 93)⟩,⟨⟨(R u84 Z892 84),Z6404,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3861,(R Z5264 u117 117)⟩,⟨⟨(R u120 Z1217 120),(R Z6916 u11 11),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u108 Z2491 108),(R Z4294 u115 115),(R (R Z5408 u115 115) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5634 u117 117),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R Z1653 u80 80),(R Z7743 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u126 Z3202 126),(R (R Z4853 u76 76) u114 114)⟩,⟨⟨(R Z489 u76 76),(R Z5834 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1961,Z3579,(R Z5006 u114 114)⟩,⟨⟨(R u84 Z1007 84),(R Z6678 u47 47),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 Z2223 108),(R Z3988 u76 76),(R (R Z5303 u115 115) u117 117)⟩,⟨⟨(R u121 Z1270 121),(R (R Z7058 u13 13) u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u54 Z2723 54),(R Z4448 u114 114),Z5463⟩⟩,⟨⟨⟨Z289,(R (R Z5676 u100 100) u117 117),Z289,Z289⟩,(R u65 Z1704 65),Z3261,(R (R Z4887 u76 76) u124 124)⟩,⟨⟨Z683,Z6002,Z683,Z683⟩,(R u71 Z2021 71),Z3668,(R Z5034 u124 124)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z6761 u11 11) u47 47),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2345,(R Z4068 u93 93),Z5344⟩,⟨⟨Z1340,Z7146,Z1340,Z1340⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4688 u114 114) u124 124),(R Z5505 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5561 u93 93) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1425 84),(R (R Z7249 u11 11) u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2963 121),(R Z4786 u76 76)⟩,⟨⟨(R u71 Z366 71),(R (R Z5741 u114 114) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1814 u100 100) u115 115),Z3353,Z4942⟩,⟨⟨(R u65 Z843 65),(R (R Z6222 u11 11) u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2112 121),Z3821,(R Z5224 u93 93)⟩,⟨⟨(R u71 Z1167 71),(R Z6871 u47 47),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2439,(R Z4236 u115 115),(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5604 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1588,(R Z7324 u13 13),Z1588,Z1588⟩,(R u121 Z3057 121),(R (R (R Z4820 u76 76) u93 93) u114 114)⟩,⟨⟨Z452,(R (R Z5802 u114 114) u115 115),Z452,Z452⟩,Z1902,Z3519,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z6538 u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,(R u108 Z2173 108),Z3866,(R Z5273 u117 117)⟩,⟨⟨Z1222,(R Z6972 u28 28),Z1222,Z1222⟩,(R u57 Z2512 57),(R Z4308 u124 124),(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5639 u114 114) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1657 u80 80),(R Z7769 u31 31),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u126 Z3209 126),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R Z1971 u118 118),Z3596,Z5013⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6731 u11 11),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u108 Z2269 108),(R Z4010 u76 76),(R Z5321 u114 114)⟩,⟨⟨(R Z1282 u93 93),Z7088,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4490 u100 100) u114 114),(R Z5476 u115 115)⟩⟩,⟨⟨⟨Z293,(R (R Z5689 u100 100) u117 117),Z293,Z293⟩,Z1724,(R u126 (R u120 Z3304 120) 126),(R (R Z4893 u76 76) u114 114)⟩,⟨⟨(R Z699 u80 80),Z6056,(R Z699 u80 80),(R Z699 u80 80)⟩,Z2041,Z3708,(R Z5040 u124 124)⟩,⟨⟨(R u54 Z1080 54),Z6795,(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u126 Z2380 126),Z4092,(R Z5348 u117 117)⟩,⟨⟨Z1370,(R (R Z7181 u11 11) u13 13),Z1370,Z1370⟩,(R u57 Z2940 57),(R Z4735 u76 76),(R Z5513 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61),(R (R Z7258 u11 11) u31 31),(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61),(R (R (R (R Z1470 u13 13) u30 30) u31 31) u61 61)⟩,Z3018,(R Z4791 u76 76)⟩,⟨⟨(R u1 Z395 1),(R Z5759 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1822,Z3373,(R Z4947 u115 115)⟩,⟨⟨(R u65 Z851 65),(R Z6252 u13 13),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2121 121),Z3833,(R Z5241 u114 114)⟩,⟨⟨(R u71 Z1175 71),Z6893,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2451 u79 79),(R Z4248 u124 124),(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5613 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z7633 u28 28),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4832 u76 76) u114 114)⟩,⟨⟨Z462,(R Z5810 u115 115),Z462,Z462⟩,(R Z1921 u117 117),Z3563,(R Z4985 u114 114)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z6566 u28 28),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,Z2189,Z3881,(R Z5288 u117 117)⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),(R Z7046 u11 11),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R u54 Z2579 54),(R Z4356 u117 117),(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5648 u117 117) u124 124),Z247,Z247⟩,(R u65 Z1689 65),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4867 u76 76)⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R (R Z5862 u114 114) u124 124),(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R Z1976 u118 118),Z3619,(R Z5019 u124 124)⟩,⟨⟨(R u84 Z1017 84),(R Z6751 u11 11),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R Z4034 u76 76) u117 117),(R Z5329 u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z7108 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4532 u114 114),(R Z5488 u114 114)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1756,Z3318,Z4921⟩,⟨⟨Z703,(R Z6180 u11 11),Z703,Z703⟩,(R u120 Z2064 120),Z3716,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z1088,Z6824,Z1088,Z1088⟩,(R u126 Z2388 126),(R Z4108 u117 117),(R (R Z5359 u100 100) u117 117)⟩,⟨⟨Z1379,(R Z7210 u11 11),Z1379,Z1379⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4745 u76 76) u114 114),(R (R Z5519 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5535 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1389,(R Z7222 u11 11),Z1389,Z1389⟩,(R u121 Z2955 121),(R Z4768 u76 76)⟩,⟨⟨(R u71 Z328 71),(R Z5711 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1764 u100 100) u114 114),Z3326,(R Z4932 u115 115)⟩,⟨⟨(R u16 Z770 16),(R Z6202 u11 11),(R u16 Z770 16),(R u16 Z770 16)⟩,(R Z2078 u100 100),Z3756,Z5197⟩,⟨⟨(R Z1124 u118 118),(R Z6841 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2396,(R Z4198 u93 93),Z5366⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1542 126),(R (R Z7269 u11 11) u47 47),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z3029 57),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z5775 u114 114) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1843 u44 44) u52 52),Z3437,(R Z4960 u114 114)⟩,⟨⟨Z873,(R Z6292 u13 13),Z873,Z873⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3858,Z5259⟩,⟨⟨Z1210,(R (R Z6907 u11 11) u28 28),Z1210,Z1210⟩,(R u108 Z2485 108),Z4276,(R (R Z5404 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5628 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1634,(R (R Z7736 u28 28) u31 31),Z1634,Z1634⟩,(R u126 Z3198 126),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨Z486,(R (R Z5826 u114 114) u124 124),Z486,Z486⟩,Z1952,Z3572,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u84 Z1001 84),Z6630,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z2219 108),(R Z3976 u76 76),(R (R Z5299 u114 114) u117 117)⟩,⟨⟨(R u57 Z1242 57),(R Z7054 u13 13),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2635 u52 52),(R (R Z4408 u93 93) u117 117),(R (R Z5450 u100 100) u117 117)⟩⟩,⟨⟨⟨Z286,(R (R Z5666 u100 100) u114 114),Z286,Z286⟩,(R u65 Z1700 65),Z3258,(R (R Z4883 u76 76) u114 114)⟩,⟨⟨Z652,(R Z5964 u11 11),Z652,Z652⟩,(R u71 Z2016 71),Z3656,(R Z5030 u114 114)⟩,⟨⟨(R Z1072 u117 117),(R Z6757 u11 11),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2336,Z4058,(R Z5340 u100 100)⟩,⟨⟨Z1337,(R Z7131 u28 28),Z1337,Z1337⟩,(R u120 Z2860 120),Z4670,(R (R Z5499 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5547 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,(R Z7241 u11 11),Z1393,Z1393⟩,(R u121 Z2960 121),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z5736 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1788 u3 3) u39 39),Z3341,Z4939⟩,⟨⟨(R u1 Z814 1),(R Z6212 u11 11),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2095 57),Z3763,(R Z5206 u124 124)⟩,⟨⟨(R Z1128 u118 118),(R Z6849 u31 31),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2433,Z4218,(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5594 u100 100) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1547 u93 93),(R Z7278 u11 11),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u57 Z3033 57),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u65 Z430 65),(R Z5785 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1894 u5 5) u39 39),Z3500,(R Z4969 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z6456 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u108 Z2164 108),Z3862,(R Z5266 u124 124)⟩,⟨⟨(R u84 Z1219 84),(R Z6920 u13 13),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 Z2497 108),(R Z4298 u117 117),(R (R Z5413 u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5636 u124 124),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1654,(R Z7747 u28 28),Z1654,Z1654⟩,(R u126 Z3203 126),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R Z490 u76 76),(R (R Z5839 u114 114) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1963,Z3589,(R Z5008 u117 117)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6714 u11 11),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u108 Z2224 108),(R (R Z3996 u76 76) u93 93),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7059 u13 13) u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u54 Z2729 54),(R Z4474 u100 100),(R Z5467 u114 114)⟩⟩,⟨⟨⟨Z290,(R (R Z5681 u100 100) u114 114),Z290,Z290⟩,Z1706,(R u126 (R u120 Z3292 120) 126),(R Z4888 u76 76)⟩,⟨⟨Z684,Z6010,Z684,Z684⟩,(R u71 Z2022 71),Z3690,(R Z5036 u114 114)⟩,⟨⟨Z1076,(R Z6763 u11 11),Z1076,Z1076⟩,Z2346,(R Z4074 u100 100),Z5345⟩,⟨⟨Z1341,Z7151,Z1341,Z1341⟩,(R u120 (R u116 Z2921 116) 120),(R Z4692 u114 114),(R (R Z5509 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5562 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1431 84),(R (R Z7250 u11 11) u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2964 121),(R (R Z4787 u76 76) u100 100)⟩,⟨⟨(R u71 Z367 71),(R Z5742 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1815 u100 100) u115 115),Z3357,Z4944⟩,⟨⟨(R u65 Z845 65),(R Z6232 u11 11),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2115 121),Z3823,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨(R u71 Z1169 71),(R Z6882 u47 47),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2441,(R Z4238 u117 117),Z5381⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5606 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1597,(R Z7502 u28 28),Z1597,Z1597⟩,(R u121 Z3060 121),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z453,(R (R Z5803 u114 114) u117 117),Z453,Z453⟩,Z1908,Z3545,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z917,(R Z6542 u28 28),Z917,Z917⟩,(R u108 Z2175 108),Z3868,(R Z5279 u114 114)⟩,⟨⟨(R u120 Z1223 120),(R Z7040 u11 11),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u57 Z2518 57),(R Z4316 u93 93),(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5641 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1658 u80 80),(R Z7771 u31 31),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4863 u76 76) u115 115)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5856 u114 114) u115 115),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,(R Z1973 u118 118),Z3613,(R Z5015 u114 114)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z6732 u13 13),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z4012 u76 76),(R Z5322 u115 115)⟩,⟨⟨Z1288,(R Z7097 u28 28),Z1288,Z1288⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4494 u100 100) u115 115),(R Z5477 u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5691 u100 100) u124 124),Z294,Z294⟩,Z1726,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4894 u76 76) u115 115) u117 117)⟩,⟨⟨(R Z700 u80 80),(R Z6062 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,(R (R (R Z2054 u8 8) u39 39) u56 56),Z3710,Z5041⟩,⟨⟨Z1082,Z6813,Z1082,Z1082⟩,(R u126 Z2382 126),Z4094,(R Z5352 u100 100)⟩,⟨⟨Z1372,(R (R Z7183 u11 11) u13 13),Z1372,Z1372⟩,(R u57 Z2941 57),(R (R Z4737 u76 76) u93 93),(R Z5514 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61),(R (R Z7260 u11 11) u31 31),(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61),(R (R (R (R Z1471 u13 13) u30 30) u31 31) u61 61)⟩,(R u57 Z3019 57),(R Z4792 u76 76)⟩,⟨⟨(R u1 Z396 1),(R Z5766 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1825,Z3375,(R Z4948 u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z6260 u13 13) u31 31),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2123 121),Z3835,(R Z5243 u117 117)⟩,⟨⟨Z1177,(R Z6898 u47 47),Z1177,Z1177⟩,Z2454,Z4252,(R Z5393 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5615 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z7644 u28 28),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z473,(R (R Z5812 u117 117) u124 124),Z473,Z473⟩,(R Z1922 u117 117),Z3564,(R Z4987 u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z6574 u31 31),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z2210 u44 44) u47 47),Z3882,(R Z5292 u114 114)⟩,⟨⟨(R u120 (R u84 Z1227 84) 120),(R Z7047 u11 11),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4374 u93 93) u100 100),(R Z5430 u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5649 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,(R u65 Z1692 65),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5864 u115 115) u117 117) u124 124),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u71 Z2007 71),Z3620,Z5020⟩,⟨⟨Z1023,(R Z6752 u11 11),Z1023,Z1023⟩,Z2295,(R (R Z4042 u76 76) u124 124),(R Z5333 u93 93)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7110,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2825,(R Z4540 u117 117),(R (R Z5494 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5697 u100 100) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1759 u100 100) u114 114),Z3319,Z4926⟩,⟨⟨(R Z704 u80 80),(R Z6184 u11 11),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u120 Z2070 120),Z3722,(R Z5046 u114 114)⟩,⟨⟨(R u54 Z1089 54),(R Z6826 u47 47),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u126 Z2390 126),(R Z4116 u124 124),(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z1384,(R (R Z7212 u11 11) u47 47),Z1384,Z1384⟩,(R u121 Z2949 121),(R (R Z4746 u76 76) u115 115),(R (R (R Z5526 u93 93) u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16844 ok16844)
