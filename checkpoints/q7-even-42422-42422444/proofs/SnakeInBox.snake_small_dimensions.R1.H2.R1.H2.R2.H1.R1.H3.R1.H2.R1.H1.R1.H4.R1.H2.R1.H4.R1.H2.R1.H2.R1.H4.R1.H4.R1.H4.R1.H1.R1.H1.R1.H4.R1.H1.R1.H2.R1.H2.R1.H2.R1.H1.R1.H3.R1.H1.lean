import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s30237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116559775957003) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 128653330301014) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1117024657037197388) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543))) (node (node (lf 106507) (lf 119855827861590) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1035944474071318612) (lf 16040468655) (lf 16040468655)) (node (lf 52232909938719) (lf 8855446081551400173658) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293455) (lf 8191246162823429537812) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 131951865233432) (lf 1543675923) (lf 1543675923)) (node (lf 1432213954964602910) (lf 8855392018564662329398) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 61029808365639) (lf 134703329247300) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 828759099197227040) (lf 3342673) (lf 3342673))) (node (node (lf 88521223397517) (lf 1080987063388209176) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 1053962172457893978) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 972867688592605192) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506553) (lf 972885283463266352) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335429) (lf 1008906381149601846) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 1080989265364385892) (lf 12416508041) (lf 12416508041)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371723958) (lf 7231799298206673846292) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 702640716170477700) (lf 1117012562409111563) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174686381) (lf 1053962171115716698) (lf 16174686381) (lf 16174686381)) (node (lf 1144037465621381278) (lf 8855464099248444571744) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 1677893651) (lf 100061329932312) (lf 1677893651) (lf 1677893651)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 972854494452875272) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 8781532972581023940640) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 116559776546900) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 1080990367291932774) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994799) (lf 891813890416492552) (lf 131407411994799) (lf 131407411994799)) (node (lf 9060401163) (lf 118760410644548) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 4630585349) (lf 125357211287563) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1008906383632629814) (lf 11745468587) (lf 11745468587)) (node (lf 103367511432038389123694614) (lf 9371999948313946046548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563509310) (lf 7674566191972782178324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302667) (lf 1080989262411497483) (lf 1302667) (lf 1302667)) (node (lf 417813) (lf 1117019162968784998) (lf 417813) (lf 417813)) (node (lf 1013431976446263456) (lf 9150639028225121796196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 7674728322658879438870) (lf 3178801) (lf 3178801))) (node (node (lf 47830836387863) (lf 136352327729176) (lf 47830836387863) (lf 47830836387863)) (node (lf 6778691653) (lf 9372026953419035902006) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 5903633718300100444168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 8191291207615796346916) (lf 3359079) (lf 3359079))) (node (node (lf 106113677910173) (lf 1053942378832674870) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449862223) (lf 119852807929932) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7453376393276635529224) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 125351036649479) (lf 118760409694270) (lf 125351036649479) (lf 125351036649479)))) (node (node (node (lf 13221798021) (lf 139646433067015) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 136352328155256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287405265141786) (lf 1053967664244621398) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685277846) (lf 1080969475899916342) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15504007331) (lf 134702523547656) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685128) (lf 1144030862041055256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 113263053914246) (lf 1035944475413495892) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071986469458493610) (lf 7305604282303086018568) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3441009) (lf 7674737338654227218470) (lf 3441009) (lf 3441009))) (node (node (lf 6644097059) (lf 125354795368524) (lf 6644097059) (lf 6644097059)) (node (lf 62128917192781) (lf 1053965465221333068) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987)) (node (lf 119857237147655) (lf 972888583474593862) (lf 119857237147655) (lf 119857237147655))))) (node (node (node (node (lf 548869) (lf 126455380754443) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 1053962170041974874) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698586323) (lf 1008922871206690900) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 126450683002891) (lf 1155211) (lf 1155211)) (node (lf 1071953480082866342) (lf 1144030865128407124) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 105785658228184424395685918) (lf 8634103167064992415834) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162391) (lf 972891878654083092) (lf 3162391) (lf 3162391))) (node (node (lf 3422740499) (lf 11543347224) (lf 3422740499) (lf 3422740499)) (node (lf 106115221553312) (lf 1026920777310191670) (lf 106115221553312) (lf 106115221553312)) (node (lf 65427854647335) (lf 1103490773510832196) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 101165807681568) (lf 3473749) (lf 3473749))) (node (node (lf 87971467575444) (lf 1080989262411497496) (lf 87971467575444) (lf 87971467575444)) (node (lf 129206509461699) (lf 1026943873228505184) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324303) (lf 7453232278088559411208) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 972888581998198832) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 1053942375476805643) (lf 1597575) (lf 1597575)) (node (lf 1450149) (lf 1117019161895043174) (lf 1450149) (lf 1450149)) (node (lf 1098997070630109380) (lf 9371954912317672259668) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 25233924214) (lf 8191029990041315360788) (lf 25233924214) (lf 25233924214))) (node (node (lf 139271) (lf 1035951066443415563) (lf 139271) (lf 139271)) (node (lf 12953460881) (lf 1026943871886327904) (lf 12953460881) (lf 12953460881)) (node (lf 193520556818512) (lf 9150621011627589025888) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227941) (lf 828759098526138390) (lf 3227941) (lf 3227941))) (node (node (lf 5704425477) (lf 1080963973643681816) (lf 5704425477) (lf 5704425477)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 6051198663690790535176) (lf 16711999717) (lf 16711999717)) (node (lf 3342687) (lf 972891879459389472) (lf 3342687) (lf 3342687))) (node (node (lf 10805829783) (lf 125355869569124) (lf 10805829783) (lf 10805829783)) (node (lf 1495237412451287052) (lf 1117021363334217834) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452463) (lf 999900281473581064) (lf 140203773452463) (lf 140203773452463)) (node (lf 126452897726475) (lf 936857586492899398) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2483200005) (lf 136352327852152) (lf 2483200005) (lf 2483200005)) (node (lf 11745452195) (lf 1080963977670688822) (lf 11745452195) (lf 11745452195)) (node (lf 136354476007636) (lf 1008926169741606998) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114775774) (lf 7674584206371291693076) (lf 17114775774) (lf 17114775774))) (node (node (lf 1433735) (lf 1144039658134208523) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1144042959756312682) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 9372063007504822370404) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 972886381230080022) (lf 3309873) (lf 3309873))) (node (node (lf 84023517438318590189256710) (lf 123151745384472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125358554259650) (lf 119859653066828) (lf 125358554259650) (lf 125358554259650)) (node (lf 1630363545428901930) (lf 828744803935240200) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 101166210334758) (lf 3359083) (lf 3359083))) (node (node (lf 123705863938193) (lf 116561118724180) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040730831) (lf 128649974693964) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 8781541966586139164680) (lf 16175194321) (lf 16175194321)) (node (lf 131950455947288) (lf 1071971067906097214) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 319495) (lf 981901273039798279) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 119858310889548) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244874) (lf 1053968763756265558) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 909808493555859476) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1144050653250650123) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 981884780365316150) (lf 12953526455) (lf 12953526455)) (node (lf 55531981545509) (lf 1103503963624030216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 936849887898239002) (lf 3342663) (lf 3342663))) (node (node (lf 1270064574955216906) (lf 126450683002904) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1035941177349128326) (lf 1144030866470584404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 6125039683181291503624) (lf 15906726117) (lf 15906726117)) (node (lf 3359091) (lf 8781587019075087368230) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 136349911810124) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 1035953265466703948) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251)) (node (lf 125354795368459) (lf 8781587036667273412678) (lf 125354795368459) (lf 125354795368459))))) (node (node (node (node (lf 548875) (lf 136350985707640) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 1026943870812586080) (lf 12282290339) (lf 12282290339)) (node (lf 14698569875) (lf 1080980466318360660) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 136348502523990) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497424) (lf 126455380754518) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 140202833862863) (lf 9150621008329054142554) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 123156845821976) (lf 12013707411) (lf 12013707411)) (node (lf 106115221553312) (lf 1116992771199778870) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012120989734) (lf 134704671621200) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408215) (lf 118759605141536) (lf 3408215) (lf 3408215))) (node (node (lf 1302559) (lf 1117019159478976536) (lf 1302559) (lf 1302559)) (node (lf 1053955576127045770) (lf 1117015865776078944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090855) (lf 7305676339897124077576) (lf 132507192090855) (lf 132507192090855)) (node (lf 3441023) (lf 108863999754302) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 1144014369366392839) (lf 1335443) (lf 1335443)) (node (lf 1515697) (lf 1117024659453182064) (lf 1515697) (lf 1515697)) (node (lf 1098997070629994644) (lf 9150611997831264501844) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16711884985) (lf 7305604288900155785236) (lf 16711884985) (lf 16711884985))) (node (node (lf 385055) (lf 1080987065200279648) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1117015864433901664) (lf 1466419) (lf 1466419)) (node (lf 193520556703776) (lf 9371999954911015813216) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227943) (lf 882806692101259286) (lf 3227943) (lf 3227943))) (node (node (lf 85771907383428) (lf 116561118134296) (lf 85771907383428) (lf 85771907383428)) (node (lf 5167947843) (lf 9371972910223507357750) (lf 5167947843) (lf 5167947843)) (node (lf 2040039) (lf 666607515802435592) (lf 2040039) (lf 2040039)) (node (lf 3473761) (lf 936849888569327652) (lf 3473761) (lf 3473761))) (node (node (lf 14966579351) (lf 136350985846904) (lf 14966579351) (lf 14966579351)) (node (lf 5436465223) (lf 981901273039798348) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 936823494652968968) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 100064618266648) (lf 936859785516154954) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 10000343173) (lf 123154362794060) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 116561118855252) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 1117012562409111638) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 972868788909555732) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 105565330702390) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181459523) (lf 9372063008604333998182) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 972891878788300822) (lf 3522869) (lf 3522869))) (node (node (lf 100066162565254) (lf 131948912148504) (lf 100066162565254) (lf 100066162565254)) (node (lf 1026937276495052932) (lf 128655746220108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407546245323) (lf 7453160220494521352200) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506539) (lf 936849888703545382) (lf 3506539) (lf 3506539))) (node (node (lf 1008894837821505680) (lf 125357211746404) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 1008926169741606988) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 8781587002582412951560) (lf 132507057660081) (lf 132507057660081)) (node (lf 11544002567) (lf 8191246189211708604484) (lf 11544002567) (lf 11544002567)))) (node (node (node (lf 1368199) (lf 1026937269984591883) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 128654404042828) (lf 3154468903) (lf 3154468903)) (node (lf 999919527894007962) (lf 1080992560946430038) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 12886179864) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 1053942375476985910) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1103489670912180246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 1071975468905644058) (lf 3195211) (lf 3195211))) (node (node (lf 10537361555) (lf 1008926169741606936) (lf 10537361555) (lf 10537361555)) (node (lf 5436383241) (lf 126456722931798) (lf 5436383241) (lf 5436383241)) (node (lf 15906676909) (lf 7305631303900850290696) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 7674737340853250474026) (lf 3506547) (lf 3506547))) (node (node (lf 8338730055520019054755) (lf 1035944472997576788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131955422773392) (lf 1144039658134208588) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023603) (lf 972858892767887372) (lf 2023603) (lf 2023603)) (node (lf 136349911965816) (lf 8191291228506517274698) (lf 136349911965816) (lf 136349911965816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565330522123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1117015863360159840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 186922681647172) (lf 8855419056655101018196) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130743) (lf 999917873928060940) (lf 16712130743) (lf 16712130743))) (node (node (lf 95117487743109) (lf 1026940568519524363) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460911) (lf 139649520484438) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621479630) (lf 9372026973210245202010) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195163) (lf 972865490508840982) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 131952938975256) (lf 14161207443) (lf 14161207443)) (node (lf 5570617411) (lf 8486484158687564480566) (lf 5570617411) (lf 5570617411)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 7305793446681575456800) (lf 3359067) (lf 3359067))) (node (node (lf 6375612447) (lf 1144050653250650136) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 1080989267780304996) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 7674638242969750470664) (lf 140203907735759) (lf 140203907735759)) (node (lf 10470088715) (lf 130854232637502) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 1089541) (lf 12885606411) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 100067101474870) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672326) (lf 9150621005030519259220) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 6493974571253223391252) (lf 2089087) (lf 2089087))) (node (node (lf 1187975) (lf 1035953265466703883) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1117018063457157220) (lf 12282388627) (lf 12282388627)) (node (lf 123709622460577) (lf 8855473108646722584676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 999900282413105174) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 125357211287576) (lf 1237015) (lf 1237015)) (node (lf 55531042021443) (lf 8855491097756464660534) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040049) (lf 7674512142180183867400) (lf 2040049) (lf 2040049)) (node (lf 3391845) (lf 972885282657959972) (lf 3391845) (lf 3391845))) (node (node (lf 10625756950164884619280) (lf 100066027814966) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6375989323) (lf 1053958868151468108) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849)) (node (lf 116553869885451) (lf 1071971072872398928) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 11074117765) (lf 126450682920971) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 125357211877476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1558297154224275530) (lf 1053965465221333078) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 972874286467776532) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 1144040757645852683) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 1008911881861857334) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789635) (lf 9372063014101892137072) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 972867689800564762) (lf 3244351) (lf 3244351))) (node (node (lf 18143619768329) (lf 1026937269984591896) (lf 18143619768329) (lf 18143619768329)) (node (lf 5839118407) (lf 116561118150740) (lf 5839118407) (lf 5839118407)) (node (lf 131407411765419) (lf 6125012661583527231496) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309935) (lf 7305793449980110340134) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 136352328024184) (lf 2617548835) (lf 2617548835)) (node (lf 6510223439) (lf 1117012562409111628) (lf 6510223439) (lf 6510223439)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931)) (node (lf 10469605383) (lf 8781587035567761784900) (lf 10469605383) (lf 10469605383)))) (node (node (node (lf 1677860873) (lf 1117009263874179083) (lf 1677860873) (lf 1677860873)) (node (lf 7449468967) (lf 116559775973460) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701911) (lf 1144046255204073558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 8191237155624174780436) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 119857237147672) (lf 11879587985) (lf 11879587985)) (node (lf 11946770586) (lf 954863182332723254) (lf 11946770586) (lf 11946770586)) (node (lf 15906676901) (lf 134702523793446) (lf 15906676901) (lf 15906676901)) (node (lf 3440973) (lf 828753601639006240) (lf 3440973) (lf 3440973))) (node (node (lf 14698143899) (lf 1144034160575987736) (lf 14698143899) (lf 14698143899)) (node (lf 180325276221448) (lf 139650862661718) (lf 180325276221448) (lf 180325276221448)) (node (lf 69826572574827) (lf 828752500516749320) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 118759605272624) (lf 3408249) (lf 3408249))) (node (node (lf 1315106069256880132) (lf 1144030864054665300) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1144040757645852748) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 6272586616372495335436) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 12886310919) (lf 8781650092559614853200) (lf 12886310919) (lf 12886310919)))))) (node (node (node (node (node (lf 90117) (lf 119858310889483) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 131951865233494) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 1144046255204073548) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 123154362794070) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1053958872580833364) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451407) (lf 9150593986731289870426) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 7674755343157132083220) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 136349911810072) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719070564040734) (lf 9150539923744552026166) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808365607) (lf 134703463465030) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 7231916398394055458848) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 1117015860944044056) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 1080983770222166106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 828753600028393480) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539321) (lf 8191237171017337569328) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 1117018062383415396) (lf 1515687) (lf 1515687)) (node (lf 119311307530389) (lf 8634085149367948017748) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 774698310208405636) (lf 1026943869403299936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 1080983768879988826) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144036915530023070) (lf 9150612004428334268512) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553))) (node (node (lf 5704425491) (lf 1008906378532012056) (lf 5704425491) (lf 5704425491)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 5534689829625983565832) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 7674737335355692335136) (lf 3162463) (lf 3162463))) (node (node (lf 6375596055) (lf 11544002646) (lf 6375596055) (lf 6375596055)) (node (lf 12248998395249496195084) (lf 1117019164310962278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485263) (lf 909828288926007304) (lf 140203773485263) (lf 140203773485263)) (node (lf 123154362793995) (lf 999906881764573252) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1409392645) (lf 128655746220039) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 1026920782142144566) (lf 11611234467) (lf 11611234467)) (node (lf 136904298930389) (lf 9150666041026793046100) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388959) (lf 972865490374623252) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 3422855189) (lf 1144040760733057126) (lf 3422855189) (lf 3422855189)) (node (lf 123709555343520) (lf 9371999957110039068772) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211569) (lf 972885281718435862) (lf 3211569) (lf 3211569))) (node (node (lf 47832447000599) (lf 139650862661656) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 9372062982216054931510) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 6051207670890045292552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408231) (lf 999917875538673700) (lf 3408231) (lf 3408231))) (node (node (lf 123705863954589) (lf 1116992773615976502) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448523) (lf 123151745466444) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 7674737322161552801800) (lf 202317723467824) (lf 202317723467824)) (node (lf 125353386082328) (lf 118760543928382) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1105927) (lf 139646433067019) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 139650863038590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066907) (lf 1080989262411497558) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 118759605043220) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 1117024657037197323) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1116998272918945846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 1103490769484300296) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 972874286870429722) (lf 3211591) (lf 3211591))) (node (node (lf 1261025489527668744) (lf 119852807929880) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1035941177349128326) (lf 1053958873923010644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 7674539163777948139528) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457393) (lf 972886382303821862) (lf 3457393) (lf 3457393))) (node (node (lf 11476967587) (lf 126454307012684) (lf 11476967587) (lf 11476967587)) (node (lf 7584096337) (lf 1080987063388209228) (lf 7584096337) (lf 7584096337)) (node (lf 1666396739890462770) (lf 6493920523659648335884) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123155772080135) (lf 8191264204709729747014) (lf 123155772080135) (lf 123155772080135))))) (node (node (node (node (lf 548871) (lf 128654404042763) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 1080983767806247002) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 1026937269984608340) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 909828289194442764) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 126453166162006) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 119858310889558) (lf 1450033) (lf 1450033)) (node (lf 123710025195727) (lf 8855464095949909688410) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 8191291198819703324692) (lf 3211543) (lf 3211543))) (node (node (lf 5570224147) (lf 116559775957016) (lf 5570224147) (lf 5570224147)) (node (lf 12953518256) (lf 1035927976699150390) (lf 12953518256) (lf 12953518256)) (node (lf 13208400242012121219142) (lf 134704671522884) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 882806692772347936) (lf 3490133) (lf 3490133))) (node (node (lf 87971467575436) (lf 1117018059967332376) (lf 87971467575436) (lf 87971467575436)) (node (lf 129207314800843) (lf 1035951072483262560) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324271) (lf 7674593206973476683784) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 972891880533131312) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204363) (lf 1053942377691824182) (lf 1204363) (lf 1204363)) (node (lf 12416491657) (lf 1080992563899269226) (lf 12416491657) (lf 12416491657)) (node (lf 1098997070630109332) (lf 8486529211176512684116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3080313) (lf 8781325800401094754324) (lf 3080313) (lf 3080313))) (node (node (lf 253969) (lf 1053965465221332999) (lf 253969) (lf 253969)) (node (lf 16174817457) (lf 1035951071141085280) (lf 16174817457) (lf 16174817457)) (node (lf 193520556818464) (lf 9371981940512506298464) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309861) (lf 7305703369191469744150) (lf 3309861) (lf 3309861))) (node (node (lf 10182981044251920580612) (lf 1116992771199516696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 6124985639985762959368) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 828753601907441700) (lf 3375457) (lf 3375457))) (node (node (lf 14966595743) (lf 126455381196902) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920055308) (lf 1144042961098489962) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762366017742) (lf 1071957875511640072) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 10469179399) (lf 118760544862278) (lf 10469179399) (lf 10469179399)))) (node (node (node (lf 4630683653) (lf 136352327729163) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1116992774689718326) (lf 15772016811) (lf 15772016811)) (node (lf 16644776148) (lf 1026940568519524438) (lf 16644776148) (lf 16644776148)) (node (lf 17114710238) (lf 828753600833699860) (lf 17114710238) (lf 17114710238))) (node (node (lf 1695879) (lf 1144039659006836836) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 1117024660526923888) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806339) (lf 9150639029324633423974) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 8191246163922941165590) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279781031942) (lf 125351037075480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 116561454579844) (lf 123158187999308) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 675614715057192968) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454621) (lf 12886179926) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198023) (lf 131948912230476) (lf 13893198023) (lf 13893198023)) (node (lf 132507191877809) (lf 7674755336560062316552) (lf 132507191877809) (lf 132507191877809)) (node (lf 136348502523928) (lf 122060286967870) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 581639) (lf 1008922871206674439) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 123156845822028) (lf 3288719399) (lf 3288719399)) (node (lf 122060489244826) (lf 1080990361923141718) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 936830091722735636) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 1144050654123114616) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 1008906378532192310) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848542276) (lf 134704671064076) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408201) (lf 118759605092378) (lf 3408201) (lf 3408201))) (node (node (lf 10404368998033136959498) (lf 131948912230424) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5436399685) (lf 119859653066838) (lf 5436399685) (lf 5436399685)) (node (lf 15906726061) (lf 6493974564656153624584) (lf 15906726061) (lf 15906726061)) (node (lf 3391859) (lf 999917875672891430) (lf 3391859) (lf 3391859))) (node (node (lf 12013854883) (lf 139648446742604) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353681) (lf 1053967664244621388) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219)) (node (lf 126454307012619) (lf 999917877820375110) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 286739) (lf 139649520484359) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1035951070067343456) (lf 15503515811) (lf 15503515811)) (node (lf 981901281160872082) (lf 1117009263874195540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 972886380558991372) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206973497100812292) (lf 139647037456470) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702701) (lf 128654404042838) (lf 11879702701) (lf 11879702701)) (node (lf 140202833862815) (lf 9371981937213971415130) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 7231844335302459260950) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 125355869110296) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1144014369366655030) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 5460866824533992112136) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 999900283084193824) (lf 3424599) (lf 3424599))) (node (node (lf 2214846491) (lf 1144040757645852696) (lf 2214846491) (lf 2214846491)) (node (lf 1053962173398212746) (lf 1144037463540351072) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735787) (lf 7231916385199915925512) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473791) (lf 114361557975102) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 12885524487) (lf 1597587) (lf 1597587)) (node (lf 1450121) (lf 1144046257217454192) (lf 1450121) (lf 1450121)) (node (lf 47834326425623) (lf 9371972926716181774420) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521802424) (lf 7674539170375017906196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 1117015861950873696) (lf 647199) (lf 647199)) (node (lf 450611) (lf 1144037462198173792) (lf 450611) (lf 450611)) (node (lf 123710025179345) (lf 9150666047623862812768) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 891813891356016662) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747794) (lf 12885606424) (lf 116558702747794) (lf 116558702747794)) (node (lf 5704818755) (lf 8634112154473037873206) (lf 5704818755) (lf 5704818755)) (node (lf 16712081637) (lf 7231790284410349322248) (lf 16712081637) (lf 16712081637)) (node (lf 3490145) (lf 118759605174308) (lf 3490145) (lf 3490145))) (node (node (lf 1318945) (lf 139649520730238) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 1008922871206674508) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 118756383113224) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 12886007832) (lf 118760813297738) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 11074084997) (lf 123151745384459) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 12886310998) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232909905995) (lf 1144034160575987798) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907))) (node (node (lf 7600842271574581133446) (lf 1117019159478976523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 954868686333313078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181459491) (lf 9150666053121420951658) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 8191291199919214952470) (lf 3359031) (lf 3359031))) (node (node (lf 819742003734659206) (lf 136347495530520) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125358554259588) (lf 131954281152588) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407546245291) (lf 7674521149379438624776) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539307) (lf 118759605190694) (lf 3539307) (lf 3539307))) (node (node (lf 1008911880453079196) (lf 126456723374182) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040714439) (lf 1026940568519524428) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 999917873659625480) (lf 16174948529) (lf 16174948529)) (node (lf 11544002571) (lf 8781541999571487998020) (lf 11544002571) (lf 11544002571)))) (node (node (node (lf 1630343) (lf 1035944469373550603) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 131952938975308) (lf 4228243499) (lf 4228243499)) (node (lf 1826911) (lf 1117021358502264918) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 10469605400) (lf 10805715081) (lf 10805715081)) (node (lf 1458346) (lf 1080963973643862070) (lf 1458346) (lf 1458346)) (node (lf 195719848296484) (lf 1103490770423824406) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 828752502127362080) (lf 3342667) (lf 3342667))) (node (node (lf 120407060603027) (lf 1026940568519524376) (lf 120407060603027) (lf 120407060603027)) (node (lf 180325276237892) (lf 128655746220118) (lf 180325276237892) (lf 180325276237892)) (node (lf 1080994218402152620) (lf 7674566185375712411656) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539315) (lf 882806693846089776) (lf 3539315) (lf 3539315))) (node (node (lf 1351717) (lf 1053958871507091540) (lf 1351717) (lf 1351717)) (node (lf 1080987069898670224) (lf 1053968763756265548) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795)) (node (lf 139648446742535) (lf 999917878088810570) (lf 139648446742535) (lf 139648446742535))))) (node (node (node (node (lf 1106053) (lf 100064618446902) (lf 1106053) (lf 1106053)) (node (lf 1368229) (lf 1144037461124431968) (lf 1368229) (lf 1368229)) (node (lf 186922681647124) (lf 9150566961834990714964) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114783975) (lf 6493929535256949604372) (lf 17114783975) (lf 17114783975))) (node (node (lf 95118293082253) (lf 1026940571136852058) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 1008926174841929818) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008928926708908190) (lf 9372063002007264231514) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 8781370837496880168982) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 136350985551896) (lf 12013756563) (lf 12013756563)) (node (lf 6644359235) (lf 8634058111277509328950) (lf 6644359235) (lf 6644359235)) (node (lf 16040911015) (lf 7305541231908302716936) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7674728328156437577760) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 100067102130230) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 1117018064799334500) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 972874285662470152) (lf 140203907735727) (lf 140203907735727)) (node (lf 100064618266635) (lf 891820490707484740) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 872488965) (lf 119859653066763) (lf 872488965) (lf 872488965)) (node (lf 1342097980609806346) (lf 954863188104085558) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12618104422856248672278) (lf 9371981933915436531796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 828750302298767380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 1035953267949748324) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1144039661221429348) (lf 1466531) (lf 1466531)) (node (lf 123709958062288) (lf 9150621013826612281444) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195179) (lf 1071957876451164182) (lf 3195179) (lf 3195179))) (node (node (lf 30238247673875) (lf 126456722931736) (lf 30238247673875) (lf 30238247673875)) (node (lf 5704884293) (lf 9150639002936354357302) (lf 5704884293) (lf 5704884293)) (node (lf 136355549855972) (lf 972858892499451912) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424613) (lf 7674737337554715590692) (lf 3424613) (lf 3424613))) (node (node (lf 1297089471455674384) (lf 981884784794615862) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 7449731147) (lf 1080980466318344268) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713616) (lf 972885280778911752) (lf 202317723713616) (lf 202317723713616)) (node (lf 9060401176) (lf 122060287705182) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 13221601413) (lf 128649974611979) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 126456723505254) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558297154224275482) (lf 1117015860944044118) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 101165002375188) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 1080992560946429963) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1026926280371372086) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 1103463281693196296) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119))) (node (node (lf 18143619751945) (lf 1035944469373550616) (lf 18143619751945) (lf 18143619751945)) (node (lf 6912860231) (lf 981901279884951636) (lf 6912860231) (lf 6912860231)) (node (lf 129207851638955) (lf 828747002958528520) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342703) (lf 7674728331454972461094) (lf 3342703) (lf 3342703))) (node (node (lf 2885984291) (lf 139650862907518) (lf 2885984291) (lf 2885984291)) (node (lf 7583965263) (lf 1144034160575987788) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899)) (node (lf 10470088780) (lf 999917877686157380) (lf 10470088780) (lf 10470088780)))) (node (node (node (lf 9739988966106397196292) (lf 1117009265149542484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 981901278542774356) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701903) (lf 1144050653250650198) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 7453376399873705295892) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 125354795368472) (lf 14027071633) (lf 14027071633)) (node (lf 69823216672815) (lf 8265096208204882935862) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369543845) (lf 1103490771497566246) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 7231871362397781671968) (lf 3457357) (lf 3457357))) (node (node (lf 14698111123) (lf 1026943867054456856) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 1008926176184107098) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 7231862342004387381256) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424633) (lf 891809487940730928) (lf 3424633) (lf 3424633))) (node (node (lf 11611185315) (lf 123155772080214) (lf 11611185315) (lf 11611185315)) (node (lf 5839167571) (lf 1080992560946430028) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7453178237092054122508) (lf 2040053) (lf 2040053)) (lf 12886310923))))) (node (node (node (node (node (lf 155653) (lf 123156845821963) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 136349911810134) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 1144050653250650188) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 125351037157387) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1080980470345105492) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451359) (lf 9371954915616207143002) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 972888580119150612) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 139648446742552) (lf 3422724115) (lf 3422724115)) (node (lf 11732696719070564040734) (lf 9371900852629469298742) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 56631493189671) (lf 134704134553680) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 7305703374689027883040) (lf 3391829) (lf 3391829))) (node (node (lf 88521223348365) (lf 1144037459110920216) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 1117012567241195610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574767) (lf 7231871349203642138632) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 1053942375476805639) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 1144039660147687524) (lf 1368201) (lf 1368201)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 774704907479523466) (lf 1026943867054456843) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132504104607917) (lf 1117012565899018330) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843297) (lf 9371972933313251541088) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7674593214670058078230) (lf 3244321) (lf 3244321))) (node (node (lf 1677893637) (lf 1035927976698888216) (lf 1677893637) (lf 1677893637)) (node (lf 13624729795) (lf 8634085132875273601078) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 5682263782215928414216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 972886381901168672) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 119858311430234) (lf 6375858207) (lf 6375858207)) (node (lf 12248998395249496195084) (lf 1144040762075234406) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485231) (lf 936849886690279432) (lf 140203773485231) (lf 140203773485231)) (node (lf 125353654517767) (lf 1071964475802632260) (lf 125353654517767) (lf 125353654517767)))) (node (node (node (lf 2483134469) (lf 128655746220043) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1035927981396901942) (lf 129204227498147) (lf 129204227498147)) (node (lf 136354476007636) (lf 9372026969911710318676) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204243271902) (lf 8191075026037589147668) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695883) (lf 1117018059967332363) (lf 1695883) (lf 1695883)) (node (lf 303125) (lf 1080992564973011050) (lf 303125) (lf 303125)) (node (lf 1859683) (lf 9150666049822886068324) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 8191237156723686408214) (lf 3244337) (lf 3244337))) (node (node (lf 47832447049751) (lf 116553870311448) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042021381) (lf 116561118134348) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 6124994647185017716744) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 828755801064947750) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454623) (lf 1144014371380248630) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027448519) (lf 125351037157452) (lf 14027448519) (lf 14027448519)) (node (lf 16175194349) (lf 972886380290555912) (lf 16175194349) (lf 16175194349)) (node (lf 125353654517784) (lf 118760812396606) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 73735) (lf 139647305891916) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 116559775957068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610245001371) (lf 1117018059967332438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 999900282278887444) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 1144046255808168048) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685179542) (lf 1144019870683217974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772442787) (lf 1103496267042521096) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 882806692369694746) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 123151745466392) (lf 1269787) (lf 1269787)) (node (lf 126457193447558) (lf 1080980471687282772) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071985919098699946) (lf 8191047997842755108872) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3482023) (lf 972888581327110182) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 128653330301004) (lf 12013838499) (lf 12013838499)) (node (lf 7583965201) (lf 1117015860944044108) (lf 7583965201) (lf 7583965201)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669)) (node (lf 123155772080139) (lf 972891882009526342) (lf 123155772080139) (lf 123155772080139))))) (node (node (node (node (lf 155659) (lf 131952938975243) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 1117012564825276506) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916691) (lf 1035944469373567060) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 936849886958714892) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 128649974693899) (lf 1400971) (lf 1400971)) (node (lf 167129056133136) (lf 123156845822038) (lf 167129056133136) (lf 167129056133136)) (node (lf 140202833862875) (lf 9150612001129799385178) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 999917874464931860) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 11543429144) (lf 10134659219) (lf 10134659219)) (node (lf 12953518240) (lf 1053942375477067830) (lf 12953518240) (lf 12953518240)) (node (lf 13208400242012121219110) (lf 1103503967650562116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 891813892027105312) (lf 3539285) (lf 3539285))) (node (node (lf 86321998758028) (lf 1144039658134208536) (lf 86321998758028) (lf 86321998758028)) (node (lf 129207314768067) (lf 1053965470992777312) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 972868788104249352) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3383707) (lf 999917876343980080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 1080963975187660854) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 1117021360918298730) (lf 1515685) (lf 1515685)) (node (lf 9002984002601856041108) (lf 8634103163766457532500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130777) (lf 6493947549655459119124) (lf 16712130777) (lf 16712130777))) (node (node (lf 385041) (lf 1053965465221333003) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 1053965469650600032) (lf 132504104607889) (lf 132504104607889)) (node (lf 1585320401457250336) (lf 8855491120846208843872) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 972874286601994262) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 1144014369366392856) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 8855464076158700388406) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 6493920521460625080328) (lf 16712081639) (lf 16712081639)) (node (lf 3408225) (lf 882806693040783396) (lf 3408225) (lf 3408225))) (node (node (lf 10671579287) (lf 128654404452458) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 1117024661869101168) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 891787497708175368) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 10470088728) (lf 999907981276201030) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 4630814725) (lf 9060401228) (lf 4630814725) (lf 4630814725)) (node (lf 15771984035) (lf 1144014372453990454) (lf 15771984035) (lf 15771984035)) (node (lf 16644833497) (lf 1035947767908483158) (lf 16644833497) (lf 16644833497)) (node (lf 140204243271902) (lf 7231871355800711905300) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1433759) (lf 1053968763756265483) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1144046258291196016) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806307) (lf 9371999958209550696550) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7674755344256643710998) (lf 3473717) (lf 3473717))) (node (node (lf 86871553228934) (lf 126450682920984) (lf 86871553228934) (lf 86871553228934)) (node (lf 125357547602052) (lf 125357211287628) (lf 125357547602052) (lf 125357547602052)) (node (lf 13355938164155175485482) (lf 7231799291609604079624) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003))) (node (node (lf 123708011454609) (lf 119859653607514) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972619) (lf 136347495612492) (lf 14966972619) (lf 14966972619)) (node (lf 16175177937) (lf 972891877848776712) (lf 16175177937) (lf 16175177937)) (node (lf 136347495104523) (lf 7674737355146901635140) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 1122439) (lf 1008922871206674443) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 125355869110348) (lf 4228259887) (lf 4228259887)) (node (lf 122060489179290) (lf 1117019159478976598) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 118757188419604) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 11544002584) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1026920777310109750) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542244) (lf 1103489670777962516) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 972886381498515482) (lf 3457353) (lf 3457353))) (node (node (lf 10671595675) (lf 136347495612440) (lf 10671595675) (lf 10671595675)) (node (lf 4765294601) (lf 123158187999318) (lf 4765294601) (lf 4765294601)) (node (lf 16175177957) (lf 828750301493461000) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 7305793452179133595690) (lf 3424627) (lf 3424627))) (node (node (lf 12013887651) (lf 1008922875233304660) (lf 12013887651) (lf 12013887651)) (node (lf 131956429430990) (lf 1080989262411497548) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651)) (node (lf 128653330300939) (lf 1071975471858434118) (lf 128653330300939) (lf 128653330300939))))) (node (node (node (node (lf 548883) (lf 139649520484363) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 1053965468576858208) (lf 12282355879) (lf 12282355879)) (node (lf 1744981) (lf 1144030862041071700) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 972888579582279692) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797105876965343236) (lf 1026940568519524359) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751783085) (lf 131952938975318) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202699612367) (lf 9150639022727563657306) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490073) (lf 7305631311597431685142) (lf 3490073) (lf 3490073))) (node (node (lf 10403111059) (lf 126455380754456) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 8265123229802647207990) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 5534653800828964536328) (lf 15504007367) (lf 15504007367)) (node (lf 3473751) (lf 1071957877122252832) (lf 3473751) (lf 3473751))) (node (node (lf 2214846487) (lf 1117021358502264856) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173196812426) (lf 1035953271506518116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090831) (lf 7305703361494888349704) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506559) (lf 14497022014) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 12885524491) (lf 1597603) (lf 1597603)) (node (lf 1515657) (lf 1144050655263965304) (lf 1515657) (lf 1515657)) (node (lf 52232641372183) (lf 8634112170965712289876) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 972862191839690772) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 1117015860944044043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 1035953270164340836) (lf 1499315) (lf 1499315)) (node (lf 123710025179297) (lf 9372063005305799114848) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 119859653066776) (lf 116558232961156) (lf 116558232961156)) (node (lf 6778560579) (lf 9150620988537844842550) (lf 6778560579) (lf 6778560579)) (node (lf 1974501) (lf 7305577260705321746440) (lf 1974501) (lf 1974501)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 53328528744465) (lf 100066027733046) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449747535) (lf 1026937269984591948) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 7305793433487435923464) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 5100470279) (lf 118761215950928) (lf 5100470279) (lf 5100470279)))) (node (node (node (lf 13221568645) (lf 125351037075463) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 119859653738586) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909840411) (lf 1026943867054456918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7231916391796985692180) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 1117019160754192486) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 105565330784310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 9372026982006338224234) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 8781587010278994346006) (lf 3522871) (lf 3522871))) (node (node (lf 18143619768341) (lf 139646433067032) (lf 18143619768341) (lf 18143619768341)) (node (lf 5839052867) (lf 136352327729228) (lf 5839052867) (lf 5839052867)) (node (lf 130307900137643) (lf 972859992011096072) (lf 130307900137643) (lf 130307900137643)) (node (lf 3162479) (lf 999900283486847014) (lf 3162479) (lf 3162479))) (node (node (lf 1008911880453079184) (lf 128655746629738) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040845519) (lf 1053962166686400588) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 1071975467697684488) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 11544002699) (lf 972891881875308612) (lf 11544002699) (lf 11544002699)))) (node (node (node (lf 1122313) (lf 1053958868151468039) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 136350985551948) (lf 7449468971) (lf 7449468971)) (node (lf 53332690034775) (lf 1144042956669141078) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 7674728321559367811092) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 116558702215192) (lf 11879456905) (lf 11879456905)) (node (lf 1458330) (lf 1116992771199696950) (lf 1458330) (lf 1458330)) (node (lf 15369789637) (lf 1103492969715548186) (lf 15369789637) (lf 15369789637)) (node (lf 3375437) (lf 7305649331493499338784) (lf 3375437) (lf 3375437))) (node (node (lf 14698127515) (lf 1035947767908483096) (lf 14698127515) (lf 14698127515)) (node (lf 180324605132808) (lf 131954281152598) (lf 180324605132808) (lf 180324605132808)) (node (lf 1957999) (lf 972865489569316872) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 891813893100847152) (lf 3252619) (lf 3252619))) (node (node (lf 6778298403) (lf 1080980469271363668) (lf 6778298403) (lf 6778298403)) (node (lf 1080987069898670224) (lf 1080990361923141708) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763)) (node (lf 139648446742539) (lf 999917878491463760) (lf 139648446742539) (lf 139648446742539))))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 1035953269090599012) (lf 12416589991) (lf 12416589991)) (node (lf 1531270608053633044) (lf 9371927890719907987540) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783927) (lf 828744804740546580) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293049477) (lf 1035947767908483083) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 1026940573351444570) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621479582) (lf 8486529217773582450784) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277083) (lf 828752501456273430) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 139649520484376) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 7453115184498247565320) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 972885282389524512) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 12886311068) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 1144039662563606628) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 101164197068808) (lf 140203773485287) (lf 140203773485287)) (node (lf 9060319243) (lf 909834889216999492) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 1409359877) (lf 119859653468250) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 100067101556790) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104419007622332438) (lf 8855491114249139077204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563640414) (lf 7231844334202947633172) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433745) (lf 1053967664244621319) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 1053968768185483366) (lf 1466515) (lf 1466515)) (node (lf 123709958062240) (lf 9371981942711529554020) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 118757322637334) (lf 3244331) (lf 3244331))) (node (node (lf 47830433718291) (lf 128655746220056) (lf 47830433718291) (lf 47830433718291)) (node (lf 6778626117) (lf 9371999931821271629878) (lf 6778626117) (lf 6778626117)) (node (lf 1925227) (lf 8191020976244990836744) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 972886382169604132) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164884619280) (lf 1008906382558887990) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6375989319) (lf 1117009263874179148) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 8191237149027105013768) (lf 202317723713584) (lf 202317723713584)) (node (lf 119855827861528) (lf 130856380727406) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 11074183301) (lf 131950455947340) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 128655746760810) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224209946) (lf 1144037459110920278) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 882806691967041556) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1117021358502264843) (lf 5435957261) (lf 5435957261)) (node (lf 828762948696850582) (lf 1035933479626129462) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772475619) (lf 1103464381204840456) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 972868789312208922) (lf 3309887) (lf 3309887))) (node (node (lf 1261025489527685140) (lf 1080980466318344216) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 6912925767) (lf 1008922877649223764) (lf 6912925767) (lf 6912925767)) (node (lf 1071986469458690250) (lf 693629113566707720) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375473) (lf 972885282792177702) (lf 3375473) (lf 3375473))) (node (node (lf 2886000675) (lf 116558702215244) (lf 2886000675) (lf 2886000675)) (node (lf 6510223437) (lf 1026943867054456908) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091)) (node (lf 10469605387) (lf 1071975471724216388) (lf 10469605387) (lf 10469605387)))) (node (node (node (lf 79174032212100) (lf 1144030862041055239) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 1008922876307046484) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701855) (lf 8412724223781565628506) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 7674737328758622568468) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 126454307012632) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672799) (lf 8486457137089800208438) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 134704671277094) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 7305658338692754096160) (lf 3490125) (lf 3490125))) (node (node (lf 8043492070650799079562) (lf 1035951066443415576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 50033081294923) (lf 1026940574693621850) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929839) (lf 7453223270889304653832) (lf 62129856929839) (lf 62129856929839)) (node (lf 3449251) (lf 7305793455477668479024) (lf 3449251) (lf 3449251))) (node (node (lf 11611185285) (lf 125354795368534) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 1117021358502264908) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 972862191302819852) (lf 2007269) (lf 2007269)) (lf 11543347211))))) (node (node (node (node (node (lf 286725) (lf 125355869110283) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 1026940572277702746) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107586579) (lf 981901273039814740) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 882806691430170636) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 125353654517846) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1117009267364134996) (lf 16040452263) (lf 16040452263)) (node (lf 105785658228184424664121374) (lf 8486529214475047567450) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293461) (lf 8191264177221939052564) (lf 3293461) (lf 3293461))) (node (node (lf 1812127763) (lf 100067101294616) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 981884780365398070) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 16443441336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 972874287273082912) (lf 3424597) (lf 3424597))) (node (node (lf 720662262378037388) (lf 1035953265466703896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416439491) (lf 1144034165005467738) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 972886382974910512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 1053942377423388726) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 1053968767111741542) (lf 12416589989) (lf 12416589989)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 972859992816402452) (lf 25233924214) (lf 25233924214))) (node (node (lf 774704907278172292) (lf 1035951068658057312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030833297) (lf 1144034163663290458) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332689952801) (lf 8634112177562782056544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 972868789043773462) (lf 3277089) (lf 3277089))) (node (node (lf 5704458261) (lf 1053942375476805656) (lf 5704458261) (lf 5704458261)) (node (lf 14161600707) (lf 8855446061760190873654) (lf 14161600707) (lf 14161600707)) (node (lf 16175128805) (lf 5903624711100845686792) (lf 16175128805) (lf 16175128805)) (node (lf 3318163) (lf 8191246169420499304480) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 123156846313568) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920104460) (lf 1080992566315188330) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452495) (lf 118759604944904) (lf 140203773452495) (lf 140203773452495)) (node (lf 125353386082315) (lf 909835988728627270) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 4630618117) (lf 131954281152523) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 1053942379906416694) (lf 15772000427) (lf 15772000427)) (node (lf 15034163412) (lf 9372062998708729348180) (lf 15034163412) (lf 15034163412)) (node (lf 17114775790) (lf 828752501322055700) (lf 17114775790) (lf 17114775790))) (node (node (lf 1302663) (lf 1117018061242564708) (lf 1302663) (lf 1302663)) (node (lf 169328146415636) (lf 1117021361992040554) (lf 169328146415636) (lf 169328146415636)) (node (lf 6913040483) (lf 9372026978707803340900) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721))) (node (node (lf 84022336846697872777953286) (lf 119852807847960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182341) (lf 12885606476) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 6493929528659879837704) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 828759099599880230) (lf 3457383) (lf 3457383))) (node (node (lf 106113677893777) (lf 12886179916) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966989007) (lf 126450683002956) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107185) (lf 8191246156226359771144) (lf 132507192107185) (lf 132507192107185)) (node (lf 126452897726488) (lf 118761215098942) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 188423) (lf 116557292945492) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 11543429196) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 1144039658134208598) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 1071957876316946452) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 1144046256076603504) (lf 5436088337) (lf 5436088337)) (node (lf 1107986125593821334) (lf 954863182198439990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 134704671031304) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 891813891624452122) (lf 3293511) (lf 3293511))) (node (node (lf 1270031589404983306) (lf 125351037157400) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 126457663250566) (lf 1117009268706312276) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177963) (lf 6051252706886319079432) (lf 16175177963) (lf 16175177963)) (node (lf 3506545) (lf 972891879862042662) (lf 3506545) (lf 3506545))) (node (node (lf 15235063971) (lf 131951865233484) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298487312) (lf 1144037459110920268) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 666609714825691148) (lf 2007267) (lf 2007267)) (node (lf 125354795368455) (lf 8191291226307494019142) (lf 125354795368455) (lf 125354795368455))))) (node (node (node (node (lf 286731) (lf 136350985551883) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1144034162589548634) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569923) (lf 1053958868151484500) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 118759604977676) (lf 8523800631) (lf 8523800631))) (node (node (lf 1663115) (lf 131950455947350) (lf 1663115) (lf 1663115)) (node (lf 1369155862660497424) (lf 125355869110358) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123710025195679) (lf 9371972930014716657754) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 119858310889496) (lf 10403094675) (lf 10403094675)) (node (lf 12953452704) (lf 1080963973643943990) (lf 12953452704) (lf 12953452704)) (node (lf 13208400238163494748198) (lf 134704671539270) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 936849888300892192) (lf 3359063) (lf 3359063))) (node (node (lf 87971467526284) (lf 1080990361923141656) (lf 87971467526284) (lf 87971467526284)) (node (lf 981897982089117834) (lf 1080987068757049440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361574202983892762670) (lf 7231889363602151653384) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408255) (lf 107764488110142) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 1116992772206690358) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 1144042958682570858) (lf 1351817) (lf 1351817)) (node (lf 1098995421161226388) (lf 8855464092651374805076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130745) (lf 693635710636474388) (lf 16712130745) (lf 16712130745))) (node (node (lf 647179) (lf 1080987064931844192) (lf 647179) (lf 647179)) (node (lf 8855301943827497320592) (lf 1080987067414872160) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1585320401457250336) (lf 9150639026026098540640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 101165136592918) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 12885524504) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 828743704423596040) (lf 1974503) (lf 1974503)) (node (lf 3440993) (lf 891813892295540772) (lf 3440993) (lf 3440993))) (node (node (lf 14966579355) (lf 131952939335792) (lf 14966579355) (lf 14966579355)) (node (lf 5436465227) (lf 1144050657679884408) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 909801896486092808) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 11543830552) (lf 1071965575314260038) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 9463472261) (lf 123151745384455) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 12886310988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136354476007636) (lf 1080983764853276758) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 7674593213570546450452) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 1080990361923141643) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 1144050656337707128) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 972888580253368342) (lf 3506485) (lf 3506485))) (node (node (lf 100065692762246) (lf 128649974611992) (lf 100065692762246) (lf 100065692762246)) (node (lf 1026937276495052932) (lf 126456722931788) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407546245347) (lf 7305586267904576503816) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))) (node (node (lf 864779649745649808) (lf 123158188490848) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16040714443) (lf 139646433149004) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 8191291192222633558024) (lf 16175177905) (lf 16175177905)) (node (lf 139647037456408) (lf 972886384317087812) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 1237127) (lf 1008922874092453972) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 126455380754508) (lf 7449485359) (lf 7449485359)) (node (lf 120410617757850) (lf 1144040757645852758) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 999880487445446676) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 100066027552792) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 1035927976699068470) (lf 16711688377) (lf 16711688377)) (node (lf 1603336999258325028) (lf 1103490770289606676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 972891879056736282) (lf 3490121) (lf 3490121))) (node (node (lf 120407194837147) (lf 139646433148952) (lf 120407194837147) (lf 120407194837147)) (node (lf 5436399625) (lf 125357211287638) (lf 5436399625) (lf 5436399625)) (node (lf 16175177901) (lf 7231844327605877866504) (lf 16175177901) (lf 16175177901)) (node (lf 3473779) (lf 972885283060613162) (lf 3473779) (lf 3473779))) (node (node (lf 15235113123) (lf 1026937273742819412) (lf 15235113123) (lf 15235113123)) (node (lf 123159329751184) (lf 1117018059967332428) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635)) (node (lf 136349911810059) (lf 972891882277961802) (lf 136349911810059) (lf 136349911810059))))) (node (node (node (node (lf 548899) (lf 105565331185718) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 1080987066341130336) (lf 15503646887) (lf 15503646887)) (node (lf 46734814781461) (lf 8265123246295321624660) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 972891878117212172) (lf 17114800375) (lf 17114800375))) (node (node (lf 1207006482650996746) (lf 1026940570868416602) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 132503030849709) (lf 136350985551958) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202699612319) (lf 9150666044325327929434) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522841) (lf 7674566193072293806102) (lf 3522841) (lf 3522841))) (node (node (lf 12013723795) (lf 128654404042776) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 828739306377019400) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 118757993725984) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 1117024657037197336) (lf 4228128799) (lf 4228128799)) (node (lf 8634058124478159274122) (lf 1053967670016032868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735783) (lf 7453277314084833198088) (lf 140203907735783) (lf 140203907735783)) (node (lf 9059893259) (lf 122058139484222) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 7158066364012550996100) (lf 116561118134283) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 105565331488822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 65426780905495) (lf 8855473099850629562452) (lf 65426780905495) (lf 65426780905495)) (node (lf 1999084) (lf 8191048004439824875540) (lf 1999084) (lf 1999084))) (node (node (lf 1187979) (lf 1144037459983581280) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1053967668673855588) (lf 12282388643) (lf 12282388643)) (node (lf 123710025113761) (lf 8634112179761805312100) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 118759605059606) (lf 3326247) (lf 3326247))) (node (node (lf 116558702747780) (lf 123158187999256) (lf 116558702747780) (lf 116558702747780)) (node (lf 55530505150531) (lf 9371981917422762115126) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040037) (lf 7453151213295266594824) (lf 2040037) (lf 2040037)) (node (lf 3375461) (lf 7674728330355460833316) (lf 3375461) (lf 3375461))) (node (node (lf 1297054836638023696) (lf 954863187030343734) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5302214727) (lf 1035944469373550668) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385)) (node (lf 9060319256) (lf 999913478834339920) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 10000375941) (lf 125351037075467) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 123158188621920) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033349713947) (lf 1035951066443415638) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 1144040758250029158) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 981890284097585206) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772459235) (lf 9372063010803357253738) (lf 15772459235) (lf 15772459235)) (node (lf 3162431) (lf 999917874599149590) (lf 3162431) (lf 3162431))) (node (node (lf 13745439023113) (lf 1008922871206674456) (lf 13745439023113) (lf 13745439023113)) (node (lf 6912794691) (lf 139650862661708) (lf 6912794691) (lf 6912794691)) (node (lf 131407411962027) (lf 8191029983444245594120) (lf 131407411962027) (lf 131407411962027)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453062800) (lf 131954281513072) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947)) (node (lf 12886179851) (lf 8191291225207982391364) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 1677795333) (lf 1053958868151468043) (lf 1677795333) (lf 1677795333)) (node (lf 4228243495) (lf 139649520484428) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701915) (lf 1117024657037197398) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 972885281584218132) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 10469687320) (lf 14026940553) (lf 14026940553)) (node (lf 1392794) (lf 1144014369366573110) (lf 1392794) (lf 1392794)) (node (lf 15906676933) (lf 134704671260708) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 972867690203217952) (lf 3391821) (lf 3391821))) (node (node (lf 10671579283) (lf 1117012562409111576) (lf 10671579283) (lf 10671579283)) (node (lf 180325276237832) (lf 136352327729238) (lf 180325276237832) (lf 180325276237832)) (node (lf 62129856929895) (lf 8191075019440519381000) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375481) (lf 936849889374634032) (lf 3375481) (lf 3375481))) (node (node (lf 6778298373) (lf 1117009266290393172) (lf 6778298373) (lf 6778298373)) (node (lf 131956429430928) (lf 1117019159478976588) (lf 131956429430928) (lf 131956429430928)) (node (lf 1728691) (lf 828744804203675660) (lf 1728691) (lf 1728691)) (node (lf 100067101990966) (lf 1071975472529522768) (lf 100067101990966) (lf 100067101990966))))) (node (node (node (node (lf 1204357) (lf 981884783385329718) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 1053967667600113764) (lf 1450151) (lf 1450151)) (node (lf 186922681532436) (lf 8412724220483030745172) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577781943) (lf 675621312126959636) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 1053962166686400523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 1035947772606201946) (lf 11879686289) (lf 11879686289)) (node (lf 9371954918371161129118) (lf 8634103170363527299168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 972867689532129302) (lf 3326235) (lf 3326235))) (node (node (lf 1220629) (lf 100060658843672) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 9371927874227233570870) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 8191237162221244547104) (lf 3473755) (lf 3473755))) (node (node (lf 6375596059) (lf 11544002636) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 1053968769527660646) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 882806691161735176) (lf 131407411994831) (lf 131407411994831)) (node (lf 116557561364487) (lf 936856486981271620) (lf 116557561364487) (lf 116557561364487)))) (node (node (node (lf 2483101701) (lf 125357211287559) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 981884785868357686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 9150639019429028773972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1720444884563640382) (lf 7305631310497920057364) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695889) (lf 1053967664244621323) (lf 1695889) (lf 1695889)) (node (lf 417829) (lf 1080990365949755494) (lf 417829) (lf 417829)) (node (lf 123709957996704) (lf 8855491123045232099428) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309867) (lf 7305793441184017317910) (lf 3309867) (lf 3309867))) (node (node (lf 30238650343447) (lf 131954281152536) (lf 30238650343447) (lf 30238650343447)) (node (lf 5167947781) (lf 9150666024534118629430) (lf 5167947781) (lf 5167947781)) (node (lf 61030076801099) (lf 5682272789415183171592) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 972891879727824932) (lf 3506533) (lf 3506533))) (node (node (lf 1297089471455625232) (lf 1026920781068402742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7449731143) (lf 1144030862041055308) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 8781532959386884407304) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 123154362794008) (lf 891820483057057854) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 13221666949) (lf 136347495530507) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 131954281644144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1558295504352788506) (lf 1035953265466703958) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 891813891221798932) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 1117021359777448042) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685277862) (lf 1053947878135644214) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007363) (lf 1103473177297993736) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 1261021641035644936) (lf 1117009263874179096) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98531217821735768159698950) (lf 1026937276158738516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690218) (lf 7231817306008113594376) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3408241) (lf 8191237165519779430438) (lf 3408241) (lf 3408241))) (node (node (lf 3422871587) (lf 123155772080204) (lf 3422871587) (lf 3422871587)) (node (lf 7583965261) (lf 1035951066443415628) (lf 7583965261) (lf 7583965261)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059)) (node (lf 116558702633044) (lf 7674755370644922777670) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 1138699) (lf 1144030862041055243) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1026937274816561236) (lf 11879702695) (lf 11879702695)) (node (lf 69825364451415) (lf 8486511200076538052698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 972886381095862292) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 128653330300952) (lf 1204243) (lf 1204243)) (node (lf 1432179319744348190) (lf 8634031089679745056822) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1892455) (lf 134704671359024) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 972868789714862112) (lf 3244369) (lf 3244369))) (node (node (lf 88521223397525) (lf 1053965465221333016) (lf 88521223397525) (lf 88521223397525)) (node (lf 50032947060803) (lf 1035947773948379226) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 7674584199774221926408) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473785) (lf 7674728336952530599984) (lf 3473785) (lf 3473785))) (node (node (lf 15369347237) (lf 126454307012694) (lf 15369347237) (lf 15369347237)) (node (lf 5704933395) (lf 1144042956669141068) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 828750301761896460) (lf 2007253) (lf 2007253)) (lf 116559775956999))))))
set_option maxRecDepth 524288 in
private def p30237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62329c6530031194632880188c9f193c00c50db81be019486d507b80d241ea84fc10700ce427a893c193224d4136046904ca08f0234823501980e64062811c0fb20450e3e047838e814f022405340a38112028a1c8c08f07210e560478394843301c410c424f811a093a215c5ff0855054e0378152814b0224052414d80de053227ec5fd09f910c62ff8430885b17fc21644298bfe10a2217c5ff085d18ce2fd8632823b022c08e417d811605f21b2c07306c90d9e0398366a0670c94819512980aa409a802c0712009436e86d807aa24f020c0818166a24b138c01b5123821a053e037814e8513169414450c381c2430a890c1a902a301bc0a8511f81da028604480a0a15309b4072828c8d731ae411f46bba1521aea816c4b7205901f6027806d00f9438e27d834c860b438c182511d8b92446e25c83f4a23306ac25a81d086d301cc1b446d98d1a1b6288bc6310899445625a911383561282888c56b04c1443e2c9864aa21b03ec1f846dd8e4e1b72358c3050d621dd436c510b8bde1922847c1a1211d434e23c8a8a8de71b7c37946b58032434c35a5109820205540a35105811606bc88251078066007c1a7501d80aa407233fc0db20f1082e034820a816b19fc05a510581fa440e1e380d2a2030a6406950ff810a4312371c6990dc51d0e285876b0e8543be18b90eea147428c05a507b84e241ea87ec6e30de31e1c3784393811e0e4a153c2a701a543ee07c81d0a14b02d48528148872f023c1cb50f980e209fc06950f5833a020c87a50f7859a423a87ac107059a4312341c683016943ce31d8304a1e301940ac8148a1df15041c246798cf202d2876c2ab061d41f683e820aa1c7438c05a476b8f121dac2f150eb81c241e2873c06521cd43a633386c4a1cf00fc03d50e582b2037c135908ea15f0194845508f80ca42bc39386b50412004c003908ea15f01943358691215d428e851820ca1c719fc36dc7570db5425e00c80b5212e194235fc7270d7d438608690dca1bf03441fa50dd80de06c40a646e98dbe1ba285dd0bb016919ee33d80b4a13302d484c8166a1b7431c0db50d98cce19c286bc40108ea116a380c475194908ee042823a8cef1c0436f8676a1ab180c23b86d4a1a71c9c32b5091a12206ea838c3fd20e1197632e870aa0731e3c38dc7890e351dee3be877a8d031a0405a47058f121c1235cc6b920720a32868c2e9061541ae0e5830e8ec703b43b1478b8f1a1e2c83546858d0a1e1c33250cf8792034a04fc0eb013d43363c286b8a1970774283820ea1931dd435850c78d4a199e3ba8666a18701a486150c580ce02d4852814aa18700f403d466f8f0e19ba83bd077051d42de8068736a10b178c8428736847b021403481dd216e08f435787870d75428e85186b0a183072c18850bf80d242da85ec0b5012a42ee33c87850cd942e606d828e813f0224027809e8cfb19f405a46e58eea1b9285bc1dd041542d618b843506bd42ce069802b029942c60289026a15f01ec0028146a15b024c14690ab8cde42a63c386c2a14f023c1e180d28d931b2405a468d8eea1a32852c68d21471dd433e46c98cfe14740a346598cb21b223b1c089030a1d8a344c7850d114286033803f01be0564845c07b20eb02d483a86628d3b1d5c34e503ba0760a32356d08b0d59427e0cd8146a13b1e1435646998f0e1a6284dc3cd0945426634c90978f0e19ea84ac6a10371424e07281b7212302d483a86a08d1f1a3c3ab86b2a11f051c03d908d8d12422e3c28662a1131a8c843c7870d0942163c68768a107039483c50818cb21ad283fc78f0e971e243a5507d8d6a02d432c8680a0f707741045079851a41de05a86c120eb1e1433c476380ae027a32dc65b0ec501f6075807ca01f180c80750738b2e191a36ac3e32085197e32f86d4a0e3106c837c70b0c52197632e87808cc319843c5506d8c0a1892835c6030c8141a63bc86cb8f121b2a330c6610eee18a2833c61106ba10e2832c6190bf60bac31950638c0618a2830c7070835417e30786408da71e34369505d89521c143c4872ca0b7100422d505982860b4a3b6c76d0bc51c1e3be8706a0af185c32346958cba1a5282ac7030e331e3438c50538bc61c743be876ca0a310e4827c7030e1f1e3438742ad85ea0bdc15d824e85370ab414d80d2a09b07bc142824ea0971854824c1430875411e141824ea08b18f42dd878b0f1a1d72821c62507ef12a43bd877d0e5d0fb61f680bf07ed41061fd8418a07f007c019834aa07b023c1e58325072d40ee35690398f0a1b0281bc0bb017e126a36bc7850dad40d605f80cf03a10d8603983608a3b1d5c34745158a2a14742fc41e7818a032c01b41e583ca079c2fc503380e60f2c1b050318c62113a817c0f30352073a816c3c7205706ac24d5029875e0f9a813c0f30e4701b403e41d78f0a1c8a0e9c1d70176074a812c5fb0c2e18ca811c4b720430f1c1fa501f8c2e186c29d501b850216ca24ec08f063e406a1b1c073063a0d8a24cc49d019e126280ec06d01ee01f280dc3c3071d40661e28360a02f0e042a450158c4e13b4809c7790e731e2439c50118702117a807c6270c7e1ddc806c78d0f15402e3038628823b04740be50098c1218a2803c40b081a00da802c1e905060862801c4752003100422c4fff87ba3fea7fec3df07c62f927fdc35d06e5) (ReplayFast.packedGroup 6 0x4540a94809879620228eec54723b708e417951d98e421e5438f874f0af215148ebc5d70c79475612c80ef0145162615a82f28907120c2c4863ca39f0f8482251c3898e13b28e0c3fb083546ee3a08736a3571ccc3ca4137853a0c42099c137003e04ca8c1c5790c7d4186093906091a71d4437e91ba919f102421448cd88861faa45cc5670c6d20261928368874b0f7c7ea435390120e9446985fb06a622e442cc5710c6d0d4e1d288d30bf6021c04086370ade15ac42c88cf119a0cf41a9489d89d61cd43a643a381f607521a9c3df07450d261a4802306a50e8e1d191c1232d21ce38f86fb07511fae204842a874b0e943bc91c2874b1d2c1d291830e36020c04386370bfe1fac8d544618e0a1ce41f5c4eb0bba10621d2c3eb1172233c37b889d010e020442c83a510e60d0c1d443a58e361bdc043808108c210bc19783df07492366204842e87d7470c3bc874b23a60fac46c8087010a15b42b491cf119d474e2fe8636a34b05d40c65199a382473244ed199234a227408f86370bfe418443951a58fd646668cc91a48fd747243f551d1848e0be28ccc3eb11b2180c0438085233223348ca91cca39f23348e6c5790a91472e26b855ca39305d417a91c78bd618da8e2c1cb0619470e1f5906311b147063a486f4a36f1c1423c91b38e5a12a28d7c17508d5467e23b845c88c3020c04383f9081211828cdd1850e5d4186041808722fe0ff4830871ca30f15ac31b48a98ef218a226cc4db09b200da444c40908d10fae1f5871f0e9e22248d78637119a17f48cf488987d61c7c3a7919a854f021c0428548852f0a5c15347a98bca18da230c45f11390fae8c388a908c2442c0418087236e21cc8bf889d0fd646cc8c388a908c21ea403f846b02de0fac32285e511110fae2cd859901a6468c1f584bea37f166c06951b78bfe22228d1c1c90386034a444d1b3234618da230c083010e11cc246889d1112100423051b3a36646dc44e51b98ea21bf48dc51bd8ad218da8dbc8cf236e180430b88d30c4e1de437b88592377021c04091b987be0e9a8dbd187115246d62468648a367020c043845f080222228d5c89d22fe21ca8c7c2470abd461e8c387510dfa021c04091ab10b1461e8c788cd230e021c04291b18a9215d4323518fa31e46be31b85eb101246b612382f2a3570f741d351a98df61c7a8d3c2a50ba9463e8c791a5919e468e2b78808a343078c127518fa31e466a8cfd1971171467604380812319466e8cd88b90ae220228cdd197119a46662b58808a32f021c0429180a31f021c04087510dfa463a8cac62523271dec3a65191853a0c2a8c7c859231b0f841d351879112185c46986010be2020c8c3889d2317435c8c4d1850e39461e17a81750fd546163bd8628a307021c042856d0ace22e446691818992152a8bfc3fd08bd1b9e03486e70dca42048bec67d001e082a8bdc08901da034a0dbc1b7228f451c049517980b60282881c1ab01f6440a8bbc4dd0ab90bfe34086dd05fd45d67c3917386da3e028b8c463023945be0d082cd028d450e2b49142a2db03441f8512589ca44928b5c451093545a61e384a09fc73f8c1d983bd1fbd3f8e7f883b11fc5459e27f8366a2cb171c15750998bfe18da742ce8502ae3b3a194c329064e17e2139c08504e64262817c18d205d458e3a2871d08b145862cc86448d5b076487386ad0411457e18e9018a2bb164c2b0515b8ba218da8acc0d7007601ea8abc10702cd40c625c9030a2ab06740b351538ade098a8a8c0f50e45453e2d985b1229b13742b1514b80660d828a4c1b9012a451e33786a2a28b0f441b3514389ae158a8a0c10d0299431e86381b8a27f0c7489ec3d106c144ee1cf8094a27344dc07683f0a26f173431b5135863a0d82899c035069944c62fd8636a25f10d40a550958cf24252896c03104051ae60708269010a1ae2895c25b0c6d07960f2820280a7014c391511f821a054a884c4fb069d1c5e38b876ea1eb1c6422c50f18cce01ea877c193007a436a872c0f10145432e27d831d069d42f6846807a86470c8c19085f8a16b1ccc25450ad84d6428e06d804520f9428607d83ee85cb015c0c2911e85bb0b742f882e4a0fb0204856467f810219fa3c6c08121791e26034907c8f0f01a4851478580a21c8a3bec19521411dd613682908ee7021c877477184ee43d23b6c06b21951d961dc90b48eb706548844759832a43c23abc19521c908f6138823c80f7019403d41678106059a104c069041105ae041816a81270204049435f80d60d7a0b4c08302d1083e034820e841b01a4106414b80ce052a0a4c0670291051e03381468707021c1c140958102025204bc081012d1d561f083a0847f021411f4385810e0e123a2c77d0ed91cee3be87448e271df438946938efa1a4a39ac77d0e751bde3c486f68ca71dd432946a98eea1aa233cc7850cf1193e3c2864e8dc31e143aa46d18dc21b4234bc6e10d2d1cce39a87328e431cd439047178e6a1c5a385c7350e151bf639a86fc8ddf1cd4377474f8eca1d3a3a3c7650e8d1bee3b286fa8ddb1d94376473d8eca1cf232bc78d0cad1d263c687488e831e343a046df8dbe1d6a394c6df0e511c9e39387588d571c9c35547258eae1c92353c7570d4d19463c386508bc71dcc2f1476f8ee2178a3b4c76f0bc5195e3b485e28033195c00c46558caa)) (q (ReplayFast.packedGroup 6 0x4bbe96d92ef25b6032c05c92f0a5df1f1c039844f084e4bba979ceb102b23c2a978c3ef1f694bbe95992a0a21300a400d9108a5c718ac32e9040a5b74b8c1b892db07ba0f8c3e38073089a3f3c014801b10ba14d41a652ed82b23c62975c4f70c6d4ba6039806f1d2a055c71f52e78992499c31552e58c0618f2971c07325b601b496c8dc4a5b70f8c96d83dd10b9364e29d8231045a13fc6c98d7b25c3076494952df8052006c2b6834ca5bb109c22752db86d60dbc0368ef71b764b663e3844ca5af18dc96ac0cb00524a8a968c31707053bde014801b25a214d41a7437f80e201b46c680631baa3bdc13c837ea58b01c40368d8d00de355430e86430c363bdc9628db2a5a34b4484c52d38c6e4b46014801b259f13dc1a652a38ace0e4240bd2cd1b411f1e40b92a30f8d4b2e26384eaa57b0dc475f52a38a724a8a447c06d1b3d20b6039882d06de0dc4738482d80e601b469a836b1a65208e037806d2579205e03788170c6201c416e88170c621f1c965882306de0dc4039806f1d663e6c0ab84271cbd208e40b86310f8e01cc03692cf07c6223c968882d0a5a208c1ae8da0a5a3050c968488f8a72223a968c8170c6201bc0368d48a59f2084441806f00da050c6a4413b827e04ec84b52cd86de0dc47cd52cb888e205a962c2cd10454b06093841e902f1f1c96292c105de0bb440b52c580e601b4753cdd306de3faa40bc0c701720754037806d0a724a8c75392c51aaa205c964c2cd1b654b16039806f06de3b240ac8f24a5471efc1f187c89def01cc0368dd50a0e37123e3d2a325924b1406580c7017201cc038806f00da0754118822d0a6214e41fa8dcd1da23d9c7f28f3f1e523e2c0ac826b0f2e1f1c1ad877c9d3f3a7c6c081591ded3a9e038806f00da363475381591dfd4b2617792c4a58f01b46e952c5a5464b047dd52c3819602e41fa8ff4a583032c06386330c2e128295ece91257a34bc037806d257f05546a452bd80de3a440368d6c9d233a440ac815b1c393a4671d81571d214aee107868f02954ae66a981551a714ade0ab8eb4a56b056478952b38172032c1f74e4582ae056472252b185de0752957cda91d72055c73252ad8afe3fe285ad0b50f294a8e31892a2a55705d40c45299a532412a954c15902b63892342c12b0d0a01ea3efc7df0f594a9e038806f056a0b9a951d2a3019602e4039806f00da14c429c83f51d6a3ea46d292a502ae3984213929e8f630b343d852a58f8e0d743dd52a3819602e4014801b0a720fd49518537069d4a8e0368da500e64a867d4929f86da3e7a94ed25723654a6e308871720cd4a66387872aa52f032c05c923ea09f0fec94a904f20954a5609391c0a52709ac3c452918be617dc0f8528f856a0bd2946c1ad02994a2e0ec928984f2082a943c42902694a160f38368a5070f4c1b45281863e0e3a93fc10302d549f630e8646a4f711540b550f3834a09ec87952798336041c0a5527780ce068c3405275817202dc18f805f006d49ce138820ea4e3017c1a650178232054a6d8c639060236c211ec5070a8208f22ecc6070c0217648da8c4e8bb3181c2ec86010c1218146358b0f0c8e15d42ce82b518e20bcc17a823902ca2f2c808901724df1d3c38f526d85d20c32935c14d05cd49a647d812713dd1f7e09387dea16701bc85952678ef21ce427552658c361912931c61905da18ca386c341083e1c24386873d0da213c4930c5df058d497e1a0925d899213aa92dc61d0c9141a619e84ea8bb7176c39e84ed0bae177c3139069058d176e366877f058e176c313525988ee49642ee85d90a8a41fc31e525988ee476492652578682118220bc5dd082e13c292ac18b0312015c0515253898e13ac1d092518dfa1cfa927c4c9113a1512926c47708b1492e2bb84cf0a894536047808d229949267d28dab06da3eba923cd831e960db47a647618e6a1d82839c61b20e5491608f841aa4870f7c2dd5241811e022c236523f8b920fd291ed00d0c7d48ee23985750c9545762b3915ca4730d0c91bc76f246b1c2c20c521f81120234152921ea4630224045923086ff1634393868086fb0df41bf9096a467132427652318396062a917c3810a8948b61c08458a4570ff420d5229811e022c91150598c2a4162913c3810a954896044808b0315488e204846ea443100480845138a2617e290fc56f04c14876046808924394576047808d22b9487614e82608cbf182490e42d38cbe0b4a90ec2d30f0718a432fc65f0f05486e23b845a8b830a2c2e052198b261752846d08d028d485e02d80a2a42b175c2ee843883db07b40f785f884d302141348680a427128405d83f2a1fb0edc18b835f21fa0e12327c06903b2193a908c057241f03bc12880a2a41b182c31f520b81f248260d580d2a40f3e841b88fb4a40b39841b88e5ca4070f4c1b352018ba60f141f84f7b860e3dea3c5c78b0eed47fe2649014a3fb13cc8098626a3f7132427851f987360e646f451f78b7a47d632d877ea3e740e422d42d781f603b46f742d185a2176c16b51f1807647be1cd80949d870dc476151ed80ba04d28abc19b22ad478e02291e28ce343c433850d9a1b2024a8f5c0e100f547a6051856f07e5429603390a4a3cf137c8f2c61f0bf11aee134828d0d7608ea11fc26903b608fa8f1c39b012a4786855828e852316e414851df835a) (ReplayFast.packedGroup 6 0x361c6d081631b8e12d46b8819501ce18c424685bf02860c14417884900da01cc1748da0860b01b4167807300de353c0388d871b42058c6e384b51ae206540738631091a16fc30386250efe1ddc3a3900d0e1e4854036807300e2361c6d0830504d61ebe1188d94860b01b4039806f1a9e371c3d88163091a039c0ca80af00c60c1432087c321210c16036807300de353c0a18dc70f62058c24680e7032a02bc03187af060a1f0e1da83db0a16239429788d68f5f01b40398dc70f62039c31e83b50f5d1ec6039806d010e020c6e084651ac11ebe036807300de353c0ca80630cf21a84036807300de353c0ca81ba8b7f018c3cb87cb0f761f3c30390630eee403438786410c7a10e413b82cd076a101436442cf82c60054039807100de0b3c1b8836d118617fc22183f71fce3d8476384b51e46037c0ac81950f961eec30386250eee4034387843908021ef424687cf21ee1902277c0cb017210ce2e683f0859f00540b180af0f6212cc25a88b309de230c2ff8443084e1eec31b87cb0c0e1e5c06f807300e201bc3d78fcd1d823d6c1ae8359086618943bf87770cb6077c167827904d63f642df85c50f911ebe303836f0c4a1de43bb87390e1e485427587af0f85230e012801b02691ebe2b887ae916701cc014801b0a12214678c836f1e351ec6014801b0f6221441b7850911473f5c25c8f1e90a301cc014801b0a123f423d8c073004a006c3d88fd1084e04d23d8c0df09de01c4037836f0f62214422184270f761e5c3e58ec51f463d7c1ae83590c0e10cc312877703be0b3c135888384623e0a428c0cb01722084686831a904300a400d834a8f63037c0378fd71da6109c0ca91091e82431c87344ef8052006c2778509884e0d2a277c07300de13bc1b78fd11d7e12d497644ef89de3f5c76084b502b23c6a277c4b309723b140ac8f1e86333e7c2598fa282c74b6418c80af0f8e22cc06580c700e601c4284836f09de208445388830c0e18943bc877f0e72196c0b187b10942186c29285750b2e16ec45747b18a5e4b0a284c319015e1f1c45980cb018e01bc0368dd31aaa1ec441088a71106128421b92c50c4a0cbc03980710ef21dfc39c86ed02c60de429285970a1120861ae88828f63032c05c806d1b760dac96e44ef86da0dbc06580b900e23f547ae92f909de0fd2284c8af07be214218cd2d900e601b46e28319019602e40398fcf06e2395a18cc0af06320052282c0c7017201cc0e88185215a384a18cc0cb01720fbc014801b0696109c1a6831910a113ee03980711ec50c660398535115e0f7c7f24015815e01cc014801b002a0c6473e882d09f621441a683df0a6a22ba27dc01500e601b469a83191cfa39fc740806f1c4612d471f8159105a00a400d834d0f6e0f7c29a87c8863301cc00a8cef07ed078625983ee802b005405781e125660c62277c5070a5e229a18cc36f018e02e4038806f1c4a398472787bf02b239040ea82e91cd60b3441041e1802a0db41b7806f03c20c647308e890c6212d472080df255201c4727806f1c4a1eec3cb87cb06ba10cc21b83590c4a1ddc0ef82cf04ee39aa18cc07100de12cc25b8e771ca2389c7218159254a0c6421585ef0bee39b417387b087ef032c05c831ba26e0fc218cc029003614ac1a741e180de3a347458e291cf212e472280cb017200a400d83f1069a149c952401580da34f400a87c7089a34ea00ac06d00e234ac0378d231a5e032c1fb8d27032a34ec2598d39105a0ec41b580e70c6200541ae8433086e078418c82cf010e020c69b8d2508ca4a0218cc06d00e234ac13582311a5907860368d3b1a5e18c40388d2b03b207840ef8d290e6e1ddc27d84ef0c4a230a167c1950f11077e0f081df0cad005603680711a5601bc69180630f4222441678277059a19f486286e5002a0424085835f0a12141434942cf80da34c2165c50704f219f4372835f002a0c6c18c90c5059e0b2c349c6250cae1dda1fbc4b51a75058e19784c509ea13ac45140af819602e403684a525b60fdc05783ef1a7102be25283f725b601cc03680af2566370a057c16325b60fdc057806d256608b46bf41638f8e0fdc036844d1b4d02be1fb87c725b602bc257872f0d26058c3bd862b0f954b761f78dcc815f032c05c83f707de02ba6d8c3790f331bbc3c040afa5b601b46e6806d25b6373c6d287c725ba36e418a804d0f3202bc1188d98815f01bc0368d53032a01c46c581d901ca02bc354479980da02040418d1f1ac6060c3cc46a984d6018c33d86812526194484085090a0a042408582090cae04ec3bb86250f9502be038806d1b1609ac0378d53032a032c0638063015e0d6c1db820b1b961abc35986510db6041c6b184651b62127a1fbd2d925b60fdc35452ef8de21aba87bc27721ed23461188f8a8d531aa497792db0f8e032c05c88d107ea08b479f82311f161f2c97bc0711ece09ac0378ed1018e02e40ac8f2903a206148518e1691a34bdc3e3852f11a20d7444852f99faa4a5c7ee52f7a5b6032c05c80731caf0fbc7f246a9a5b6032c05c80730d520fbc73e46a9a5de4b6c014801b06da4acc73a86a90699392606380b903a91aa60388e4f09ce13ec724803f03b207e435486c50462395c070826b05190fde1fb862aa5eb00a400d85ff0bfa0d3c67652f18076422a977d2db019602e497783ef1cc1))) (q (q (ReplayFast.packedGroup 6 0x1dc27780730b7e33bc31b4757859a1d5a372c1590a83431c03d44ef8d720dc403b80730dca15040ec84ef045a3cea372c6b906e2081c06580b900e610cc95045518cc601ea2a0c2710c62005406580b9046215042198473097e11322a0c6b906e201dc1388073103a3e1435c837100de01dc0398271103a3b1c00a8473019600a4070826b0a821b9427f852b041642043d3927707720f047f18fe90aa20e4240ec4b925651e9e3d3833d0f3915060648073004e17342b3856f0b8a4b542a046e58196032405c80730052009c29d85690ae20fc41c885af0a83093c7ef8fe90a823dc235cc077040e09c400a807300e201bc7cd8e711a123afc7ac81a30dca3f3407183b3222e207478c8637105e08c47be826b0d7208241668fbe905f01cc0388f5903b208b479a46b980e601c47ac826b00c64324840867d04d202047b68e1104ae1d8a2a0c5410d71207623981b3097d1b9606580b907de081c03b807300de3afc13884b91e3205641eb8f9b06e618c437687cb0efe18aa182c4350f750b2e1188f7e80ef0dbc1b68207002a032c05c806f00ee1eec95284351d8214bc1f84077802a09c4103836d06de1b9418280cb017201bc03b831b1d8101de03c8271103a18c4226836f06da00541de820700e2068c21a81590f422244116823105963d6c79b8f7f03b201da165c0cb017201c403183f10b9212e477d82cb1e4120761b7836d040e09c406580b900e601bc9508eb1103a0fbc0ac84b91e151b960378e21086a1b9240ec36f06da081c00a80cb017201cc038806f25423ac47a583f119ca174c7b946e5877a032c05c807100de018c97a8e751c42393495983f1034612e42e987b11c7a39546f481590102001203bc07706ae4a4a354c26b20ed081e00d8029069a13dc472407784d6038403180050cfa01dc37286a906be004c10390c48f470764104479983020282282c57f0a1513ee3cc837284e30054038806f00da20bc424881d118613ec13883bd1b3637346aa8d8d01d209ac21a87a1045a49dc6c0908103b24b2410444fb903a33a403984fb08e601bc7f28f871d920ecc135822d1e7a12ec2828f25094e1e8c3be4ce9903a11cc038806f06de3d9c7688f8b045a339479f84bb25ed2126674884906da207c1fb4ce980e6343c1fb4ce5877a018c0d184350f420016070826b0cf24294331800500f5225e0368ce70c6d2126424889691cb042431b484990920c1489b48d7845a011469448c380e6225c459ce7f06de3a2244bc06d1a7520be03682311b4e01cc7d5881d06da207c40d8fa0903b01cc40e8fab059f0dbc7da427180e601b46e240af84623e8200ac2cf015e00541b6881f07ee09c240fc1091a1509c61b6836f0052006c688881f1fa902be00a82cf015e01cc014801b1fca343c1b8881f1f9d058e13890be815f0b3c00a806f00e63b240b1882f096e3c940ac80df015e225c7e7804100f601bc0398ec9096e3c940ca815901be431a44bc01500e6343c40d4893819602e496f83f0909302e406583f0905f01cc7f542cf802a01cc03682cf1b8a01b4014801b19ce37341b5881f1b751e2e3c59062903f4b3c31b481d80da369a167c0150172032c16783f0903702e406583f125be18da3edc0b901963bdc1f842cf859e44da3d8c01b21ca14262b78636859f01b4673425b8b3a191a084c029003617fc2fe834e802b058c1678015096601b467483f6802b0b3c00a806d0052006c084825b1b9e0dac2848dbc84b700540b182cf021212d412d836b00da00a400d87db0f6214246cf47db80e201b4014801b0a1236123d8c7db0b7e000c1d880b900de01b400d87b11a9a35bc318819501ce1ef46c7823d1b2615c427c80a31af6011468c423d80da08f23edc06f00da16fc3d88d4d1ade065407386310f870ec403680630f7a363c04282710cf219b43e187db1b2608f62e292d51b7e08f46db47db819602e40368029003615c405183911a3247bc6db47c38ace15a46c947bd819201b401387bd049e159c2b485551b26021c6db47bd8ae215bc12b8d93010234623d8c42710410c16012801b060916fe012801b213204d2182c5ff0269096e167806d19ca18dc167806d002a058c6d28305084e36e421184b504b601bc0368d53004a006c09885bf0f6211940c18dcb073a347a3d8c0cb017200a423792550ad60e422dfc7b7109a050c40d837d82ea4a3a12dc2cf00da00540b18da5060a109c6dc84b51ae601bc6a980cb018e00a4251838f1b9616fc12d87b7109a1ec40a1861d1035096e03680cb00520e3c6e5808700de354c0ca80711b1602e4031801b067a0cfc1ce8d1f030647540518d631b32096c2b8810704d603946bf889703b20df23d8c7b7109a050c953881a8b7f02e4036801b0142347c1ce87da860b18c42254109859e01cc0368dc3060a0424167806d00e636843188dc700de353c06580c709461ec43e581430b7e20ba3d8c6070c4a1ddc387843908021ef40a185bf103d0c1608482cf00da01cc6e380711b0e01bc6a783050c830b346d64305860a20742dfc61d254d0c1606580c709450426167806d00e6368431881631b8e12d46b880e700de353c0ca80711b0e018c24687b1060a2244449860320c61de43bb900d0c8218f413b82cd076a431433e80130212042c864876b0a06083a182c06d059e01cc0378d4f00e2) (ReplayFast.packedGroup 6 0x31c05c81551aea07e46dd836b1b9a0a3c0ea84b70862374c21a86b8851f047c95984310a8107e6014801b259e225a058c01500da02c40fc828f02ae369a147c1f900de3ada0fcc015023e02c4411806d00ee01bc0fc8d4906de207495b41f9802a02c40ab81f900da005408f80b1104601dc447836b103a36920fcc02900360d3427b806d016200540ab8ce10c6d02c603680b103f2369403b836b1b3e338496941f9819602e41f7806d00de02c46a480770f76369c21a84b31b5102c605880df01c2035c03b836f06da07e47bb8f731c0a10cc78041f9819602e40fc85d307e107e6039807706de4a8400a806f1d6a04040388f51007a08a479881d90052006c1a6864f09ce1a1c35581f88163005401e807b040e02c2064c1a3086a0522058c6630d1201dc1b7836d002a01bc7d08f9f1d62040405884b906323c2c21a8758816301dc1b6836f1f3e19ac32c80cb017201cc03683f5252e16dc2e992491ee609bc1474077819602e40398077016203243ce8685259a0ccc7d44685819201dc00a806f00e63acc0ab810101621e7440e8fa901c61a1425a8fad03460ecc3cd4685819201dc00a806f00e63acc0ab8101007a02c43ce881d1f52038c3d384150d091e9e014801b069e14dc222479b80de01cc75980711e9a018c16e8f9104ee0b343cd86c88f3b01cc0648faa8dcb421c327c02900361e9c1a544338212032c89c40c9840e0322082c3db051d0326058807700e604140648631089a0054058811f0866072c3ef80c7004a10bc2fb84090c8305f417a4433816201dc00a81050866055c3d9443380e601bc95e8ec6820b032c05c8433020915060e587de820b01cc0828636866712e41f741058bfe40c468740c99f9e0dc47f240b180e602c478680c904623c12064c01500e602c4786807700e601bc74a8101023e4ba40388efd2186198c3329087007a04ac20a88211e320cec199822d1dea1e7432740b1802a01dc01e807300e201bc0ad80c90c8215040588195032e3acc7518ec71d560dc48618ebf1d92198c3328631213a421c41084150256004c08282090cbe1f2a2a0c077002a056c06f803d00e601c403785411ec23b1c7c28101218619943729087094a04ac20a84471fc9150603b801502b6037c01e83af0a811e9e20a812a8c8301dc06f8015007a01cc03787a7075e08c43208eb2875f12941d747a7819201cc1188fa88f43430c13590748c83065437243d9832a037c37240c981920654037807319e601dc00a815b023e1ec40c787ac8193032c05c83ef00ee00540ad80df007a0324138d0f10d4903262528077002a056c06f81b880ef01cc036801500de338c6d08d4f020203241388d7102aa06540a4868d0d4a01dc1ec8dc30c8203644614641894a01b4039806f1a9e06540aa81b887b31294036807300de353c0ca810102aa052434686a501ce06e21d7c4a725b509c6039806d1b8a01bc6a78101019602e4320827107de370a138ce4900da01cc0378d4f1b5a06840388d87060e365413582cd04e203a41d790c50ee202046b081811a350ebe036807319c60f641d783db1b824b5c457464180da01cc0378d4f0202371425c84b51b86371c3d087af00da01cc0378d4f03460ecc0388d8704d603a432090c484e301c4039806d1b0e01bc6a780c7017244640e781d11b8e0c1c25c81a31b2a36b46e1826b01d20b341d987a12189032603680731b8a01b403982711b8601dc00a806f1a9e01c46c38da119c6032c014801b0f6e050c0aa81411ae212d46e383b30c6218dc06485710ade15ac1a683911b6a37043d38399046214ec42e8d9509fe0f94135878681930ecc038807300da361c06480b90f7a1f0c135827704f236547bd91651b911f0e3e1807100e601b46c380c900c6009c05a867d0db6432483d8d91049e154c6e490f31b591f0e064807300da009c04280871b2237042aa824e8f7b02e4039806d003603740518d1a8f6f01b403982711b86338c31b87b707be1f2496f92d51b6a0e646e04271819602e41f8806d00e6338c89b407780da01cc00a8da100da01cc0378d4f018e02e46e2844d0f8e4acc6e18077256235c203bc155094e1efa00ac0cb017200541f78077040e01cc03682711b42367c1b58da48e5301cc0368d6f1ae613e61b58d7084e309c400a911689df0dac6c5423d9a3e0dac68c401580ee081c138801500e601bc036806309de224466d823d1b6a35c46a78d350972068c6e182e50766346c02380dd073e08c46ca826b0f1908f6424806f00da0ef43948d331a9a35bc0d184b90c6e36e417286311a32020406e87c30f7a01146c78d7b047a13e46c947298e5212e442488e48e530c541b583bd1092129406580c900da018c41688671ae6068c21a863705ca347c1188d9919be1ba4394835f091213fc28386391ba217142d94cdf810209ac06d868299b7224403b820704e201cc0368da11b3e35b41b584b91b49239623983f7097d230e68d87b1819602e43d883f09123005423981b300ee12fc42483f690cf01bc0368d4d06d6354a416c06d105a34e2424c06d004a006c2ff813519b520be8fa85ba8d73219c19d884c8b7f032c05c806f00da33746a6836b0636354a277c077040e01cc038806d1b0e36141b58d8b00da01c466f83f680ef032c05c807300e201dc35c837109de3d8467d831a89df)) (q (ReplayFast.packedGroup 6 0x1e6c05786f50e321174401817507d62004204846f0ec7155417b43eb8a920fac3cc46bf87c212a2057c5490f3215ac330808701020ea40578343100102be04380810cc20e9c1eb83a9065e15248ce86850ad6020c04286bf098610c421481ab0ec610240578dfb0aaa37e22e0c5c10dc91ca62a486610d7e1e7443b46e58dca15ac3fd46e58a9221122e0c5490cc21e5c342919d0df21bd43bd87070e321ebc2e087290f6e1ec437286488f6f05d423587b38bee0bd2394c083010e15ac3948877068645fc44f817508d60fe420c45c18a9219848ce86fb0f5e1bf43b387310dea1c641f08083010e170435587b10ad623848cf889e8f63020c0438815233e200a2e0c5c1036612c23d7c5490f351eb62f882f28b83192c18785750b811e9e145830e8f2f15243cb84bd0f43072c3cdc7ed0ad61f4a3cbc5490cc21afc3cb83eb0f3615a43ce465da52a1974805479d810e02041ef833b074e1be4383904111191e6e043808107be0cec1d386f90e0e410444247998e52201c2b4880a87d71984043808106860ea437c87350e0e0faa3cbc8770ad6200235fc5490cc2021c04084430f3215a43cb856b07be0cf41d386f90ef61cd427585d70d7d1e5e0438081118a22141ef8607074e1e5c3124799810e020446e83df074e18ac3cbc77b0df11ca62b8856b117d1a16456856b1009152633085490d0a15c43948087010a465c8e688c88e53234c3304685810e02040428815237247322a4c661010e021434285710a921ca43c087510dca46c2394c4730106021c37e8721233a1174402848d10051b9630086170d7f189c4074549810e021432586490aea180430b8549232a203a342c661010e020404286852372152a35cc1cb097d1aae0ba81468d1717c417a4687853a41aa342c083010e02142ee84cf09920d4c30d86470c9215d42a487510dfa1c848ce845f0d0a2292330c6610ae21ff2330c66110ad1a1624688988cd70ad416f46618cc215ac3fe46618ffa216c8cb874d0ef620d414e85bf0c56217a2dfc2ef061516b622186328b57465c3a886fd067a0ea22cbc61b0c8d15062e191f50c5512be0d984ae89df03c40524437879e0a142ac85ae87ef07749394305868647ea165c6110c0e1834668423d931225441a1895c816300ec058420783b209dc10441f9933e26a41a189a0828f1024235410989c200da064c60309dd031e28c9282817307a482340b181ae436403d40af82fe047203bc3cd08ca127a039c03d23d501c62d580d10b5901be123825e80c7020c083819b212d006e02a8722802b181426392670c4d001628392888007000c03b8005002a0db41fb806f021233c200ac00500de01b4001807719ba18dc44985be800b01dc001820700de219c1b6836f1d81000e03b80730006081c00d836d06de0014063801510a212d405c88a2802b02c403b801b06da0dbc103800500e23d6c00a815700c602bc16540c7800601dc00d801502ae07e2002c003103a005400d815700ee000c0fc80150036055c3cb807706da00f41038003020202c403880630966001405c8f5f015e032205cc0150036055c1828076800b01c40318f1f1df6068c1de843504620014781401b802a047c03b80b10006081c0a38155222e18c4036844b0bfe10bc20484370e5212d4063836b1b7a10d4440836b019602e40368029003621341c78db70736115411e87991abd031e25a80cb018e01b401480251b9e36e421a8881109a0e3c6e58455073a358c11e818102f910de03684b9096623946bb4147800601dc0a381f98a8211320a3c0030162051c31887ca828f12943cb8207000601dc00a811f00e601c403686230f764a942258435086e10bc31285ef0be61dfc3bb85250cb640342ba863d0f9e165c3e485bb0b7a0f5c1b581471b7a07e425a8d6e8c9f0ff420c4541860a1f1a277c6610c7907e60aa826b03f110ce021914883f3039c0ca810100c607e40de43afa102082a1bfc4b322d50cce232817c863312941f7428f832a0394852426984761afc13441f98d4a1a84346867906b205220dbc0d9036d051e038806d09de3612064c0df0fb642f40648882815f065406f8101218609ac33186670d1242743ac835d06b245f2001c07700060dbc0578015016223440388f6702ae040486186630d1245bc7e340af802a000c0ab87bb002a000c0ab8077028e1e5c1b6807100c60d640fc8f5d015e3c748b980df032a1e820a3c1f9028e12dc00a800302ae01dc1b680711eba3f6c0578ce522e507e603b800306da207c40d4147802a000c0ab8077060a051c001801502ae1f1c3e54147819602e41f7807700060dbc1b68fd5002a047c06580c70052006c0a3835d086a10dc7fa862509361e043f58733069e12a429588a6828f005400181570f75000e03b81f900060d643dd400383f201b400a80030f2e35d40588077028e01b46ba8dcd075e130c3df4147832a01c40368d8d0202032c06380b900c608c46cd826b01ca02d485286a7086a4b1c0a383f5252e12842db863906fd051e25281bc800707e40588077002a01b41478dcd06d60ec46dd831908660ccc00181a11b65000e0808063028e1b2434580030dc910ce03680712592363218cc07100da36341358318866701b407483198462366a147c1f900ee032c05c83ef00da12dc1828dd283f301b403b8015023e) (ReplayFast.packedGroup 6 0x1cd43a79181047236d45aa43059a122dec1fe8b89060a2d2a684c6031a122df42648dbd16913a8e233837b173a2e1c5ab83fd060b0d0c20c87090e7a1bec3a78305075246040f980910472098a746c0d11d1700d41274db9847236e273eca4d1532050c48e4e7182ca0bda6e7caa511b62ac26dcc1651b330ac417c489d9b9e0e4a2dac17d05ed119e2da856f0dca119c2b789a088cf16d42338e4f0b551cc639883cf0c9516ae96a856f011e192c3d683cf0b3616ac069472984724602233c5b50ade1b944d685b50ade1b94394889d08ce26ca694cdb90e7d119e2da856f0c6a4b5469484671336183c15984c924be1cdc32b83fb1345105e1a18416913b16d42b786e50ada26a2394c56f06f61ca42648d99068626ac4d9889d1b9139ae15a85890c320bac05c82de9b3315bc4cf47298ada15bc4d444678c3e023c947858908ce1ca40f68d99006d395e23c863c8dcb1b942e04e558c320bac16f4e4986ba3922727c179221611aa724ce490c5139363a087769c931dfc3a3850a9c8b131c30290149c7f0acc30986569c430aac1854e118e9637226fdc28505e5208e30b86448b6b208c2da485187ae15d42ea45b590a217042da89ad23a616d442885c11bf644c44d84dfb8b8226a44d981f90c063746454873924b9373e15588929b93133c2c385449b871be46dfc73509d51b96372872907d636fa428c5b50a6a08e41bd8851135a21444d491810e9a1cd40fc925c9b83187c3354dbf82ea04d40c646e5806200cc372481d80b202822dac539104636fc428881d0b6a27226dfc82310a220742da8dc11b7d16d6152889304be098402c80a1017a03c42da4dc18542364a6dfc85113aa21444ec885113a2276c4e384c91b7b0d0c275901320c536e6385841e9b6b0c1415081f304bd207629a881c91270f0c4494d29882205ec235481d90a234a440e89f3047221441bd84c923021d344ee873520d134a629c8d288fb70f743ed4d29903a34a441182a5047221441bd8db513ca0d0c5168a2f0c0618a43bc8705083e105e16286290ef21ce43828417083136d68c0874d0ea21cd437e8db50ef627a483189ea903b214450f885113de44c4411823910a20dec4f08a23103a28926dbc3c3072136d61a18305075207cc0488264903b180c19d881c9a5321444e4823910a20dec4ea89d1138e46041a1874d0ea21cd437e8305075207cc0488d289b5b0d0c8204d99856a479a6cac32507960e42428c17510a1364e0ff825e8f5b1eb43244d91a0a6236a2dac5b5234d363e0479007085210ac18f812d006d363623f8458938b18244e24797811e00dc09887969b17466c2554d8788f2312a6c2c2e905b935fe3a68d7b8e6a49726afc10f026134ce38d91b29a6300cc011813481970acc16340298052032a693c3fd1a4d34ae09390709a530a841324d278c521de4382871b083645fc08f81650319175e2eb86248197032c1cb4d1f899e18143494d1b8e161cfa686c61b0a4934268c488da99f706b408a817c99e7178420d4cf182ca4a3a677c3cf0b6133a63bd862a99cb1de43154ce382ca0bd266fc74b19bb1d7c2dd481b853a206a66dc60b0afe18f25c6cb8d1879301e9028d2e971b15fc61a49058af2161c61b48f188ee11e460348e5824e2412470cb8d17522d8c5d588d31701236e1fe924c91a70ff49268603231123161fe88c522fd234692688c5a0aa1062461c7a922c122be23f8c56914f161c06448a588c21de2451c12711e1227e65784771929225e9038da68e571c643954893879e1752448c0cd03a9223e2bb8c3a911b0d74285454d899e161c2a648838af20322440c7450e9a152a43bc1e309f9219e1a0904090bb0a74132485188d617a431b484d8af2403a100c20109f9212622584ba906b15fc906482d834e034a411c7a90c912086499881f86ba24ea40ec8a90e0a1d2c20c85dd0a95206e0ff82649017192c324861b086d201630b8648900706cc18747fd8006034a2dac52f0b6909ce03090e2833b067413947ed81b641f23efc0e5012510ce06c84328a0b182c28247db867a494a3e7c0e905211f2e1e392128f9303dc3c2406f8ad601ba022c04501291f1e2bc92588f87067c93d47bf81ba44ea3dec0fd24011eee02180928f6f056c877477581ca1dd23b9c3b70ee51db613a876c8ecb01ac3b24077835e01da199c1af06651ec60d4814c8f5f0454946475b80ce1d6a3d0c56923951e760d79170814f155c82640a58ade159c1f580a7017e029405185c100460e52053c56f0ace0fac1c983910b82008c05343eb8b561ca405140af815e0fac2b3856b10191e6e1c9839108121e5e18f842e8e630e4c1c8832b235d1ca601080230dcb093c06883908d0b020c04380850e321d248cb854b1132177422f466182ea11b22e0c17508d617dc17c45ab817a02fc127803507210fae05783ea8a930f54256c28501a50fae1f58661010e0204256880d0ada16ac40344ad8cc2021c04085710ade16ac46043eb91b615bc40540af8cc2020c04380850a92170423986e5015e1ca422e889f07d61bec398879b101605d43cb868507c212b40d9818b04ae026c04e8edf1dc20f348f447978396062c12c906a87d7152404386e50cc202041f547298a92198404380810e3e1bec1f5d19d074e1a141eb87290f42130a057c5c10ad611cc2a48083010e)))) (q (q (q (ReplayFast.packedGroup 6 0xf845508ac7148e0ff423b88db0a520acc3078fe71ff21c7455e85010e8916ae0b38aad06f62a0c55088d31591059e2d58166913b0d7428241678052059c44e857322622b1a522c71d0e26412a48bc14305de3ae244ecaad07260f0c1e7879715422b145388ac7159214a41f08477255a2af241fc43910171c4c38e479790161eb239ac6030c122cf232ac26f20f1059e556837b07260e540688035049e16245508a470c1218a43bc871b20062a4a052cac521aa2b22014c6550726059c0148655014a1e5c4d683950726034418f832b011e1cd421747978052297232ac0a5005217fc31b856f0b571aac4d6458b88ee434a160c4771b0d00a629c8028821711e43424029814a17fc04785ab0052042c32a84bf07260e5406880350066008c195831f113a1e5a085c5ab072a008c01a8029014a0b042d58393079e0f0c08587db0b15042e2d580a502160e5401a802900460b0239ac2ad02fe43b2085c10b1361162e08589d88a4f11fc23b8c5a858311346c7416381720bca085c5ab014a149c1c983c3079e1f6c1608395006a0e4c06883c3079e1f6c1278589063e0cac18985350bfe0dec2178637023e02bc3ed883f09921f6c48b86030e6a18a43bc87770d961d2c36991810a8a162c52282b30ed60b1c0fa81f704761af4864816305aa019c0858652948b14bc52249178fb6293453b90090ef2230e39c9068907f2aec30186290ef21d2c6e4852f1569149e2d580a507260e5406883c3006a0cac18f852722c217c448b84bf107e10bc0bf82f9118615bc1274917a2c218041bd88c30ade18a43bc871b14ae29548018a528a4f16ac1ca831f06560e4c1e180d1014a17fc0478527097e20fc44ec42f02fe18dc2b782ac8a4f16ac1ca832d065602942ff837b0a4e132444e86030e6a22a4264852f0e7241a45a7489d913a180430485f9056a2b9244ec6290ef21ce448b45278b560dec44e837b1b72180c31487790f021d2c3998dc90a4e14bc5ca45278a4e2d3c5bf84771b7b0f742544db98a6a2e7244ecb931712149c44e483f819e20fa6c8c47f18a9349e2fa82f28b5716ac05285ff0c6e15bc35589b08b5702942ff86370ada15bc35585ab0c0626a4684899e8b57102423581790bfe18dc2d5856f0d5626ca684c33d1ba1318620484290fd62fae18f9270922f41a45ab487786ba050c759483f817e0f0c0e784be8e93039497044178bfe1422182c06100ba10ba052c0a5060a105c54143058a720c1226dc5fb056a18642fc446789b6093a182c749060a0294233839307860f3c41f87db150d20fe1e183cf06f614bc41f4849880229e241fc7db15121cd454047db8ade469a3a4c467014a0e4c0b38a508e6b37243a6877b20d91a166e4907f1d810296052830588ce0c1432545b58682153692f92350e7d14b61fe848587f6314220bc46702ce0e4a182c3cf07250b0632587ad079e166c745839682cf15bc6dc40a588ce40f40b3856f0ada0e540198023063e105c2968135014a2b2416083411542245c549812708fe39e2160cc8917d6318465b833b08fe0d747e840a586f6119c0b3856f014a15b41c980d1019e0f0c1ca8033004600d416084170a5a1214127883f0a9a0c141a186b924ba1cdc3a48dc91355153639a8a9c882f119c160839307862122182c5b5026a06340b28a55118a0d0c52742c182ce15bc2b6837b058214b41828ab714e22ab43ed8abc860b119c0b3839507260f3c160852d0ade034401a824f0ada0c7c1e1837b082e0c14264854d1cd620fc43b83fd0d0a291455582b30c1e364243bca9b0fb62a7a2a6ca550d0a296a182c3050a9a1cd63428ab4882f15bc2b6852d06f61cd455d42c188ce059c2b7837b1c220dec23381670ade02942b68393072a00d4068824f058221dc2c48ebf0c06349c1fe8d09099229ac52083430566195c20b87030839349e3018a6911c30d0c31484170ef21c1420f48779b7a2ae2160c37b072603441ca8035049e16245538acf136629343048d2682cf14e40b3887708ce195447082c115423b14563441b824e106a762c6550c0634ac49e86b91359238651786b9175521de0b3846711c23b1226dc4db10ed3b161bd8e1195922a8455688d3158d2386233816707260f0c1e791a706f623820b3c53902cd20fe534868514dd1cd65598ac30fb629da342c3fd099e182c6e4874d0e6a1d122a6cc7d1c22321a182cbd317ba2fa423b860b0a9a1e3c76041678a6a119c18286550582059a32ac3c30725059e1bd8393072a224c189848502ce298435c89b082cf195415581668cab295435c89a4890b26cc25f81cb14c50b062338ec482cf0ff43019063230a1de43bb871d0e0a1a1422c917f0836121409481230582059c3b5869d09a6132441f86549d8b0e4c6dcc2a11125153626783fd0e361d2c3b5917f1b721532760c5870c1618f2708c58706760f747ec489da0c61de47088b8a860b14d418246f9a30a1be41d0430588ce22741824ebf954a0ff46e784c90e3e1c843a791810472162452582b30c1e1dba755c2b30d253a8e1a184609b7b2a744698aa89b6b085c6e04d0987fa132430188db0e3a1c7c3a2874f0562476c8c04b7ba0062a62182c30508ce0dec5318a5514ae234c530430588ce0c14152889307250c1623383051d451cd615882f2860b0dec1828b9117362e1446d871d0e3e) (ReplayFast.packedGroup 6 0xe82829c1890316413e02b8134a09b18441fd9236a08f45d46cd503d9e8211ba818c60723153fc606783ee9fd315d423988229fcf03441428fd89fc705b41ea849a9fb3126c3254fbfa53212a27c1c0cf07e53cd640590029cfb15e43424dc9a36e41026ccc391004604d47b04d3386760f7482e864e8ecf1ccc3b34ac59ec2063602d818c8e57100423a904a8d7b0e0492541b78e821d7203bc53700ee06dc0858175251e3b8435e84730e562ac45638a75159e2b2c52583e1216a29c62bc860f0c791cae03b81b702ea3b8435e8473251e042c6998a710e562b1430486290eee1e0480687331cd612a41f08a76958b28e473e8a4c8e57292453986090e5529c639a8ac514e20f848214d3380ee06dc0ba8ee10d7a11cc0858ab3155a220c5574a47879a0e42468c33b20811b9605e92548d7b05d4372846c8ca711cc254423b824e48aa0edc1db0ca61af411d46f984723662233c4591e6a117a0dbc4670df223447c181b7154a2b1c53a841f87fa3efa0dbca4714d228fc304833b07ba18a43bc87810dee1c1439983ab083e12a42588043024e06640db4a4787fa372469983fd148e3efe19d83dd070210641d08f858df61c226e4ca3914e20acc30486290ef21dac2678a6f0c3641cc32484731b913e0e5588a6b14822a6c699c33b0c123efa468c07714fa2a0c53d8a6507020f746998a788df301dc7c28fd90df22a945638a75159e0ff41c0833b11a11be637c8a3f14d22a9c304833b07ba18a43bc87810dee1c1439983ab083e12a42588043024e11f40db46f99fc63e0c5268ac90c120cec1ee83810df13f8e1fe8a3914ee29c4159860911a611dc8c286290f221de431e853f0ed53f6603b8f85156229ac5598a9b0c060cec7dfd06f0c9d3e1653e8a7b151229945438f838c0611dc395c3dd208515b6174856c88cf119c0b1928f02ca2ac45678aa5158e1cac53a4f618312063407680a288cf3e1403b928f02da05c47df81650b12119c7c1456d8b1202e494781711ec1119e233856d1fb1119e23380bd01a209f414283ef0baa3f6631587790efe1c6c32d8fd9159229dc5538fdf87fa40427eccf7f15422a8c5348fd787c23f462bc85ba88cf119c1278fcd804200d41a54f83a51e05945358a9b1f062ab27c2d28f02da05c47c28fbf8b1202e430e8d8e9f0b01dc947816514fa2a0c53d8a8914ca1cae23b872a9f070e0419d88c489ab17f426a91e49eff0ff490d44db8182136a7becef505e5092601381f10492034a7bdc479209d3dc613b82cd02ae03848474f6d8c0618243028b369ec74a3c7b0c16d1ebf053416e4f5d879a39e2395c38107ba1caa79ac1651e693d6e26785770a8d1cae254872b08b93d061e684a0905f0f7c41744838702120a79dc44d08613cde17a82f7011a3bd279ac4731e0901de03b8f238bfa4baa790c08b011a0bda78fc3d520553c6e0b882f482c74a3c0b8928f02c605b40a64f19954a435c54b4ef585760af401b4ed3811602240c6407780ee3bd47694f038c12181c56a43eb855a0bdc05e83eb03aa062a769c5371da63a2a770c2f705ea02347704ed39e063b4c03b4f0380ee20147814f058d161922781ce8b221601da77dc189031a03b40ea4ef784fa093a77ad22902ea0bd4770c5f1055a0bdc76fc2850c8d058e15a861d02c60b9a769c5f70bde0bd40d78ec589363afe1ea86469d1b034424d40a785e6029c2fc412b825642240dc4e8b889a10a203bc077081248a4355817508de0f3426d84a09cfb15e41f08e8a9cf30c7c1c84e6b8af24b9203bc49900ed134e1c087c680ef01dc2698aa7159229dc1c083dd153234ce23a8d332005372636a8a729b73133c2c391dc80ef37242698077154229545528e6b1b7228fc5458aa30c1e29a423c8579239d2af611484fc80ef3724269807708ee042c55e8e790af21f1c1c08a75149e39ac5338a390c1a100431e87910e26412c4844abd958a2b1c53883e10a5201c455e857f07da3fe2738c2391ce1372603b84d3021639f46e48aa09d1742d49724e7d8c0611dc05286d51cf329cc1c08a7308ee0fb41ee8ff09c23071c18744d389a62aca6dcc56d2261134e2698a9a9b1f0ad493544d3955a042c5578a6b0702134a6c3c16520212dee1fc84288d0b47dc831410b8ada474a03bc08f02160f3403b849f09b70334156432b87c6059e41790628217059c014837b0d56363c5bd8393072a033c1e1832b065a0c7c294842f09b6447c0858acd154e2a6473e8a7708ea0f84769410b8d0a2a2c0858a9e8d0b11dc3e38685157d2dee6c786ab06f636e45678aa71b0e293430486290ef21c6c5bd4db99b1e1aac0b380291b722a946e4caa30c0615e453483e1105e18a26dcc37b0f8e2b2c30186290ef21c6c8018a949b1f1aac0b3802906f62a6c5578ab309a72a34241c40108fe476422c42698af2183c831900f0ef21dfc3bb82fb05fa1d2c32d900d239a15142de85bb0906134c07482689b1b11fc31e4d878b120e4c7468394956b10046c648db8c320ad42d5c2f305ea02e40b6817124d5059e4d680290f2e059a280c2390b11059e014850102ce2ab454185ab06560c7c8d78393158a0f0c55b8a7115922a841f0834308ee3f5a2d5c6e5072914064d680290f2e059c372802902ce0dec81e8aad0b560e4c1ca80d107860f3c01a824f0b122b145648a8314e2)) (q (ReplayFast.packedGroup 6 0x17dc03b8175235e11bc2458d988cef15dc44643e78cee0f9a386c1270e191ca611c8d7e8e3f1ce466e4543a1862952052c077014a45942a181cb0e3e48043948c7317fa335c64a83fb068611fc20c87030e32116c0b2928f1676220c4ca472990160bd40b288db0e522a9246dcbd9179a0fac23f845b0e3a1c1c94a8952901747dc64d471f814a45946098c47187e2ef417a816502ea306c1f5847f0702404438f874f230208e42c48b031016257a2a1ca872402150c5c2488387f618540a1880b0876059438881890e0a4912424c60d0c1e2c42401c60d08fe10048f9863c8e6302fc251466182da0bd22a5c4c9234d029603b8f1b014a072c187853f85e609f41278021241e04d40c740a58a7e02922a1d1ef158d14fe52e8a510e52293a052c0a5170a029446d8aa1147e29ec5458a6909920acc30a83fb2471114e1fe884887d70ff42008c1282c73b7c17940a580ee1234398866080ef029403b8aa900ee029455b807707d617c415885f702c602942a58d8f153a2aec5478603058218a420087790eee1c6c3a5876b201a400c2a1853f222d0fae03b920102c6029454e8b07151d058e03b80a522de2ae2052c0a5155a0fac26480a502c60ad452086090c521de439c906914d509a62648eab1106114c13443eba2de2ac4052c16307d6373c7f182b520961cd452e8aa1159211dc31488030149412e0b18fe30be2363a7f1c5f70a95373e1f5916f158d2a668348a76947b15f4841458b8552034a1f5cdcf02c60ad42f882b10bee0fac2a58d8f0b16132454c860308ee220c7f18a3d080228e43a283810e3a400a7f1c4770c063aac314840110062a5254cca99080247aa2c5c58b154d136e9068a8887d70fac6e784c902c60ad486b8a5487d7058c8fd85f702ea136c8d7846f092e48a41f54f638a8a49bc22e4dcf8992058c15a82b10bee45bc2a58a4b152e2a9430a847508021dac388904b1235363e77086491fc6191a2a5c1751dc2136a0b1c54b155a373c264854b24023c6c7b18589251e058c11c80b902da363c300861f151a2a6c5598aab08fe161c83f863c9ec713245468a9b14823c662008eaa9b9f152c8dc410989be04225bdc47f21392a4e1978b7a8b6b11cc325454b8a9616d46e78b071525152e2da8dcf0a96475c23b88831e363c648d88401152a3d8c51e51d788ee294c20091b1a13a418a2a5c4c90b6a373c2a58a99080247ac8c5ccf12061152e0b18b0705e628f411c90090ef21d2c2a5838114cd435e52984011d5628da84ec7790e36338e671845a960f181c5834f6390064022583cb0705e93c662c480b905d23d8a583c16523152a7e13680e920f116d678c8dcf2402162c2da48a785d238822c5caa10c06162c4418aa30c52200e15587810e66200c25545b5a4022a9c6e78f190b6a480417a816302da0bcc5838fe7049e2a8411c85ff099228fc755862907f21de40f6874b0c363d0454f8577002a2a8c19782ab085e05fc18745b59b9e3c6c2da9201213a162494780b902da363c30f8aa10b16229c54f509d9542132453d8a3f15163dfe1fd8eaa9e33480452a4dcf9b9e11448b78f1b1efe058c2c4928f017205940b68d8f0c3e2b3c23b909d0e423c6284ec795158e3b045604f7f9b9e45bc17a8165152e114420091b09b9f45bc9008aa4960f181c3048b068b6b373c86b8f7f23ae16d4909928f02da05942c480b91e362a9c1fe8d851b1e2a6409c86012139484e56484c9241b2a9c1fe91ea8b6b435c8eb8ac921ae136c1fc85b4a3d73aac52651d7a1ae2a227bfd0d714c5373e8eb916f156245bc8f590d7159e2b1c2648f7f0bee0ad452584db154a0ff4903871d1b9e0e0453a4f7fa2de2b3c9008aa505ea05947bf871d0e0e08ec48d52078566183c3a2520182ea0bd28fdd0d70bee136a8fbc729180947be3948a74a3d745bc54351e98af229c483fd07f0a8d47761fc91aea1af01dc86b8aa923ba435c03b8ee102ca05d40b18a9d148618248c58a8ea3cb181c3048b08a3bb435c8ebd16f00ee2ae28e7ca5d14aa28dc26483fd1d5535fe6bf8f40a027404c31551cb88e615d432651b381d216e41379076a1af435c546816321ae46cc8dc83fb14823aac2648aaca37345bc55851b394fa435e0b18ee102ea435c8d991b91526132454583fd147a3aae3048eaaa3733b840ba81650c0e462c55083fb0c0e13247558a3ea36f08e42ba8546a367435c0b18ee102ea05948b78a9707f646c68d884c9158d46c678c91a71495435e0b18ee102ea059453c8a83099229ec51d840121ae469e8b9871ca0eb0fec83a5013a02648ca405c6151015466e5a28b61067a0052405c1431015465630a82b30edd462670880d29017202c22d517da3520e8287ad0f50e6d1d7691e875ca2eb2f0c23f8be6a2e70acc30a8744a2e31bbc39f516f80ee459629c91498bf644ee2b98636a273477c0a782bd05e9445e8eb8546a2130d045df50ef865e13c2871c47708f2258a7a0c4c90a8d136e0ba91af08de136c7a050d985de0c32869c7610b85431e1f1929ca1870d041fe854ca17f415c1ea8804a17b00840188134a13b11d486b880b901610ea847c3cd0935422620e8d1b24b9421e0ba9222918b0e041d0472987020d0c32788c50e1205943a7872905f129162008475148a435a83ecd1b09e541d61a1854ca0e30a14127506f87be) (ReplayFast.packedGroup 6 0x1f7e3ef85bc8c7f273c91a8a17143248543bb900d0efe196c3bc8739053a18fc91e9222a48b1ddc806877f0cb616ec97292130b7948f62bc88288c7f180c3f287e303e613b491984c5142a091c38a85890aea26f42dd92e50c7e48e62de81a505f6484a91ad2150ef21ce42978a13098e41a44ef522380de285290dc535142d48564d3829d20c616fc50c521381d20ecc83c482989921cf43a7882909d94836152830e99bf337c2a2507f80c241fa3aac7551f0a41028fdc24b048201da8fac103032605aa277c3c309de0284011805900de0e42897c1a3225d47ce07b91eb89663b7a70dc15b02b2386a8ebc5930abd463e38286eaa30b3d4c1668f949f33188c2264efd89ba1c523d9c1750f65341e2f8920099c73ae495a8da896673e642838f9096370dec2ae4b0d8b7a2bfe8fa862685c717d42f682e2924f0acc3c182d490533d040f9823904bd20962c987a08fbf0a2c18547bb8e2a091c69347158ad6463a35ac1d90d6a081a364c0430fbd11660aa8458808b036c02246b381b21eea2c5c10d0f6104ee033813a8b03019c3644459832a052221cc6b30cd201ec003820a85470a8c14a80d2866347ac19891d7163612fc586840108e610e459d84590e3a116c0b28adf0b160bd222cc607230910e6198843908862bfc58683fb23e61c448f584bf08e6419c22c4439866247ac2614377861e0a8c770433186622bc219fc5ff0896341a198c3310b920cfa198c33f161a0cc41eb83f1017a16bc59c857506ee14c459d43778b7647d4805433f867e0ddc259864a86ef47ac1bb849309790dde8f5892706622c3429c8b3b0c0e0f5c0a8864b20e611cc2468b3306ce2c6c1ae84011e4a3b2421c81590e2a1bb41bb433f867e249c411849302a212cc19891eb08b213fc58683f106ce0d7407b8f251b8a056476444598a622cca19fcb39161a0cc41eb89270c7220a44128b3b0c0e18943bc877f0eee1c6c32d870f0b76170c137833f0c8a11cc2468b1b080210e421d8459076e05042c0858f0dbe1a0c06a83f08b031c3c833433f96762c3430386250ef21c6c2f8864b08e6123458d840119c50cc61eb892723d620a441283ad09220f241f483c3078a1914411926516722c342f7860116762ccc1ae86250efe1ddc376865b0e1e3fec1bb85bb08d20cfc19880790b022c6c200843d028204f40ac867b1e1a194411181df1df947de30d85a90c8d47ce382841906762bc28f7c24105ed47b6323828502c60bdc08d817ca3d72b7c0e589c0a37f16648df482b8616209e140920a8b1717c4415882723d6270424884930c8e162c83551eb8be219228ebc48d097d473e7318da702ae3ada82fc47720bd46e606680cf0b6146c607580a29a8f056c0aa8d46a34f1a64332516f81821282291c5230bf145960e5818ea2930ff420e513b817a224288bc18f0316043c8f64c8380be04d2604c5271812320a54cc03702e23cda165c2cb15313a467488d6d257e34ba872c08b011a0be2871cf8f1f4618ec7d2507f811e41fa55bc173156d435e250846ca18709f4140855e9fe302ec7f847bf808e1efa0f7cc5103de31ca83fc31f006d390e83f8e431a76056471341498202052284ec2a504c941fe83f8d5502b63a6283fc15502ae35d2398c0bb0e61412e7ca8fbb0c763ef2242c41102e61214824ca4708dd1216234846b072205cc0f343eb87d6121460d4fe382de11aa169c60305a6418a6cccd991cd93c6630f85f9056e3c6278dc05b21c93c6615c80369dbf0f1c1f74dcf87ba12c2604c47918a123c64788c08982b11d460a4d999b323af2604cc0908fe305a6ccc1571b65363e871897108fe25926bfc97919d311d44b741118222044c2fc48498c06212266ec0bf019e07525a0c6311f3d1cd61ee8734960f026c0c54ab7882211aa54cc60518dd1cd619d8fd48dcb15ac8e945ab82da0bda156c09b05460982052c077014a17fc1568637039643b42b9458b8502162a156c0a50e6a16ac2fb82b5055a10ac214812f069a0c7c4468b06855b16ac15a8735014a2c1c03b817524521aac25a86e505592a0e56f893d02862dca2d5c735156e48045838a5d0c561de43a5873909922a646dc8a830c3e16aa55bc735156e4804583c62b0ef21ce452e84c920d229a45338f1914712a9e26490689543180c3048b40950741a4537488d82ea11ba39aca610a7245245304543863a0d9229fc4c90a8907be1c08bcc814b150c2b681ef014a14fc54187350c4a495c3bc453f814a07bc54185431dc205940ba853f0be219242398aa107fa116c674871c8a7f01dc0e5830f1dc205c429f45c788fe171a26dcf6d0c4907be03b854304d2223403b8543039643b40f74269839643b20f7c543240201dc0e580a503de15b413490c3154d09a62648a7b150a1ffc51d826909b509260e5926c83df01dc2a192310396029433082f3061e08e405c827d049e18ac0f781e30ef21d2c7a085750c9612441548248954f2a8c553880b8f4e39f22a1ca510a860ad4052880b239d2b260a18eb68a87297452892010a852ade30e85aa955b132446148dba3b63d022e3c4012091029603b80a5056217ac2f882bd056a459446d863714c2072c2e38a87155a2b1c2648aa507fa0d0491b8acf0c1e292a556c1cb147f05d482945c7861e171c32348db814a22362f5913a91070d0491b480b857a))) (q (q (ReplayFast.packedGroup 6 0x3cc02950d38bf617fc225508586de343a828c73909e541161d5925109e53d8e3ed80769d0f0a8c8c443a5874a25f2740c0f11cf70f0c1f84e6f858a3912734c1cb097938de12385889437421427545bf8b7e286a71ac1d91c6309ac1054e2d81e20fc2714c4c71c7d38962f590e49c4717f42ff83489c3f049c4fb4d8f824e26426bfcd8f1afe261270dc3811ec5358e26e855e9abb06ac0d38f04905742fc402882b20ad2d061779190905720ac18649118aee48d492543a58c362d042988983074a24da414c09b04c90e961748d5d0efe2444323865b0a5e26041d2852b12f615d42ce85bd12fe0a2c4144b419222464449b43a58a5e14ac6b185310749255e5a08fd4874b25ec4a48957068626041f68349089e0e926b1c9491ac60fe42048e1b12fe15ac4884e1b92e22594295897b09920e042cb85750a7e1d343a891730e42248c57f847324b536c612182f89ac714c44c18d63065e14ac4bd89110ad64b9c4bf4d65804244ca6b1c4290a5e14ac4bd8e8b129226041f6833d07be2d026b0c0e121cd35768048922904f0f544134d59a1a613ca6a9c1af05e9352e032806700d6353a69fc26d2145009e01a802d004e00847be4d3da1d2439a69cc47725c934de02791b09a6b0ff4264834309d60e0487a4d2580be10a2691d04107f6414257fc40124590cce2bc8546823715ac12382f705e617d408d83330ac5280e087811308d5235e2bf860b208916462c891768bc301c42d783d50c910d661e2836685b7178421e4271897603ec25e41bf95fe170a0ddc1bb0d4e1b1a0b4cda702b23ada09ecd9b02b23ab204bc1b3012e109c26184bd078e17fc8ad830e807700ec0494097a52606cc0b48097098612f4095ce351c85025e04b80d92526010c20a84a5025604f40408271096644fc1ac87af1a8e0b6c0c981be85b735846ad8d6300d60ec416d8d5d1ab2065c13b909086b312946a98359032e352a1acc04301b206ec35186990cde02541cd8d51079a4a04228846524fe34fa138c09701b24a4c0218415094a04ac09e835904e2355a1acc09701b212941ac8193037612263518699224d0d6606c92930f5e025c09e8043094a3594138c199037f451c0dd416981b2025c02184a5228e06fa09ec4a501b2025c021815b027309c40df4097a52605a404b81b3097e44fc09c8193032a386c3d792971c4904e601d81b3097e44fc86d81392539025e2ff80d9252606cc0b484bf012245942528d390272348c0ca8097037623dc94c835907360f7c69b813d140504e63d7928f1a8d025e2ff80d9252606cc0b484bf094a06540dd86a30cde04e404b809122ca34e425f839b07be34dc480813d863e22e4523413981b206540dd86a30d3204e469c913f027a4a641ac839b1a6e0f34940845108ca05ac70d43598d4619bc46b809483af0f34940416987ae06cc06c92930122459419784a502d21ebc95684430966349495981bb06b21a846918d3d03ae0ef421a8489140a180c6d8862886b3349403587af01b202040dd86a106b223dc0ac8e29077a34d433c435980d61ebc06c808106b219e469a84351c5a39ba69ace2d1c3d34963d7915f1a6a388c01d83d882d3457c06c9293094a34940c981bb0d461a647188e37028e3a0424e81691cf538de71a91571c4538c606c84a5252634940c981bb0d461a6471b8e310966455c7134e37a52634947188e35896606c4215840d029938c603580d9094a064c0dd86a10102051c24e8e311cde3a1c1db8e2d0cf138c603580d9032606ec3508081077a19e424e80d9032606ec35186991c5a39a40b4c45502d138b60d982771c5a38be118830e9c5b06cc184821f1c9534968af80d9010206cc2528d251c62019471a84b31c6e06641de81bb0d4219e47178e2d06194ace0cc81951c514ac6228817ca1d343a414652ad897a1e742154e2d84da08c471652a7869a00cc098515ba2b603f41f852a584ee19e2950c0bb019e0fc273cc3c31cf14a760ac92a9252f0dbc7114e33803e4a5a70dce311c660dbc6924d4783620542696ce1b1a8e34b294cc1b31d2137e604280831bf14a4e11a929282570404095529780660d32949c1b3003603d4188412b832a0554021812aa51b05546f252899e9a0b347c852838ad644c293dc0f30352075277dcefb24ef06a40c4527380a204d2937c0f303a949ae0a8814f0176007c39140118022005c3c4526787820ed425452598782163a929c06700d20b52922c07d046d488e2b7825e88f7160c23d863c93bf1c1494a49cf8516170a4dec0610405230e1e6838e8fc70f7c19e863f8b761d8427545bf939e18fc92987e3143214e42df8a168fcb03cc0e845bf93be284c2df828b0afe1f9450a85691422131c2de88c30ebd1f962df829d0b6e14f429b85728fc7494c50989cf0c7e496450b857f0fca1f8c91182e9201e41b44de82fd05f6491292cc56f134d494e297863f142e14c450c86030a56284483187790efe269c3a5865b0ad628544ef92498af2374429f9235873216ea911d191134d486e0d283b305fd224e80384288b2b224c2ca855c953f0ecc0d28a9ea42b1d1c3c944fb89f6189231fc9cf242a1dfc32d863f0a620bbc5098539142e15fc3ef463f8c7e284490d89cf242a488c91a523d853a01ba91ac77f0cb616ec1ef89dea44714d450b857f0a56284a31fc63f134d) (ReplayFast.packedGroup 6 0x37cc1bf80171bb204546eb821d0066009401581911bde440c1e38ddb01a6065407b8d1302b237c4259849b08ca37b404390af008200fc6f482731bb90dfe012802b0322035480c80d3078e37ba0eec1dd044f4afc6ef41dd83ba37d48a58deb022a375c07f8de7059a43cc36c912e83bb089c6f181151bae068c8a58deb086a087407f82810a46077417fc0171bb200cc17f435f8a0e0042113d09f022a375c0d1914b1bd610d400b8dd9043a00cc00885071bea089c17fc085010e37846f683cf0ab205ec1cb4227822a375c10e81a3229637ac21a80ff03bb4b1c86240118dce00441af40179bce005c6f192bf1bbe04546eb82cd03b9005e00b8df5257e377c08a8dd70336020c8a58deb043a03fc012802b03220a04291822701a601b407c80fd1a26376c6f7815907624b1c2c04227802e37d48a58deb0792121a0eec1dd213e4afc6ef82ff229637ac08a8dd7004a00ac0c883ad0762034c6f780f705ae344c3ab8dda83bb427c00b8df5257e377c08a8dd70336452c6f5821d01fe00cc0c880d1050a379c6f0869b22aa05ac1de83b708a237cc6f683970b4a128a00bd2bf1bbe04546eb80171bc6427c96392ba802f005c068914b1bd64afc6ef81151bae066c07f819104fa37846f381dd059a1a3c3b692bb1be637c435790190d3237bc1bf816a802f452c6f592bf1bbe141c08a8dd701fe00940158191002e035480c80d31bde0f1c1e18df30dc637b200bd14b1bd60efc95f8ddf0a0e04546eb819b0106019c10e86810d06420437492bb044e378c93c80051a26005c003835f0286422a113c1151bae4afc6ef8de5229637ac1df819b043a020c03386812102141c113928b1bb94aee8a58deb077e04546eb819b043a020c95f8ddf0a0e1e1a17fc1151bae020c0cd821d00ce0bfa8aac1151bae020c0cd80ff043a019c33d869922a9452e95d914b0a3e377a8a5c1151bae452c963c2cd1bcd43e608a8dd70056064407e8de721f20b346ef52bb80660d928a5c03306ca452c1e88df3022a375c1d681a3078a37bc80c821d079637b404380670d02420427f851f041a377a34dc69b2192077494ec2cd041149e684f850725c24b1a291c0250056064406a901901a60f246f74115822a045c17a421da4f208746f1826d1bcd14862908522a4f3377c13b8de6a4b306946f3468f84f210d4283868ea23b0ed413d867ca19f0a048674727a1020fda0c8c1911a261c9c6f580cf017644720c8c1911bde1c9c6f580cf22cf0dc493c511d86c242460118722a033038c80c4775846a4a32393c191090f37bc21cc36f2031081e1668206832340646f38013090e1c9c6eb81a91bb6037c0d68dd9010606c46f98191019e02ec21c81bd094a0fd495f8ddf04ee01a40c885b70b921dd46fa929d0d8110e624387271bae06a46ed80df035a376404181b11be64afc6ef827700d2064435086a70cf210e41de84ff22ce37aa243c7271bae06a46ed80df035a376404181b11be64afc6ef827700d2064406780bb090e37c46fa8de50b920fd431884a525ae37ac1de90908e4f033c05d8727090e37c40ac8df5223a376a393d2bf1bbe0b3413b92bb0e4e376c06f87570d5a496295dc69121024afc6ef82cd032243dc10380e124b337741148de2a2cf0ee44048deca13f038480cc5171a251c9e0d481a71bae427c6ec44879be20eec03284871bb606a40d381ab1bae37646f98de7257e37946ef92d304624aec80c44879bca121c392c2231bbd121e06783bb02b2375c6f2863101be06440328de704f606b46ec8083016a1c943408727036237cc31d916724b214f46f98dd90322033c226844b094a051c2438455072637b296bd13506c2112c96ac327085d459e27f850706ce37aa80cc27b0c76020c0c880cf0d061dc436f84350b1a459c6f543bb877e0eec80c52d3819e02ec2db82311bc616e488d8dee841f083c68952bb81c2378a10ec21d1bc949e689a8de8841f08846f240139bc6003e1188de4801b068403382cd001a19f486290c90026083a006c00d001e4aea347c20f0d1e49e2967c36f1bdd4b1e9638ddc80db01b407a80d2a587065c1368678a0334b0c6f54437865240620a9c1531bad0e461b7836b1a2644a46f4424f850a0f3c2ac8437072200d4284824ea593065c6f3507784d601a483b52c784563792962d0331bd54b0e8198deca57f088c6f250a98322054228bc2351bc906ee85481970375144e28b8512a57b026c0c752b7a56e36ec1b78fd4a56f0dac1b68dcca56b402459852b391da049c4d051f9a5e6367a73ad1f91ce94ab69568e83073a37ba956c39f073237b28b0c49122c142168428d10a53b0f0433c5235a46a098a94cc8fd024e27c294bc1f300dd435e24f90d701a54a4e6a984a0a4ff0f84258481b8ae2206a8a9c089011a454a91ac01d005a48d2928c089011a444291ac2a10405435e06280c1011e022c86b514d8ad645328a7d14f0ac148b678481591d5d46c60ab8e5aa313100471f5177818a03049148443093545be05b801d0e45455e15a90e48f8700bc00e834c8ecb03148b746e38eca1b8c3e150ef87f21774877842ea28f15bc898514388020e048b9874d0a8944ce3038dd0a24f15c48e94347811a023c8a142018ae20d1c10050f5848e01bc13180ef014143a61a1925c8bcf17f42f385e50bf614ec10f8524a1cf)) (q (ReplayFast.packedGroup 6 0x3640dc46c5826204cc02f88ce84f3076400290c90d8a09e445287cf1ef127d602d831f069922961b782331b4d024e06d91e1012506f695b81bd1f9d205e40b8fa88f0f110c25d45d79b7a1cb439787390ef6175c8344775914a18aa3b9d1711ffd1db626386e08ebb17dc2f7864908c60bd23acc2e909411d5e0a1828e8e630aa40e383108e4f495c67247258c623c3a257c7db241a0f5c25746df8dbe219a38fd017223e10aa10ac215042e16ba379c3d50b61187e30f82170dd30ad417386e78f5e0bd231fc57f0c1618fa371c3491ced1b861a18dad0dbf346c27546dd898e142a0dec1bd1fc91b662b8829d1b251ade13883f109751a863508ccf0b0e334a350c5790afe332a34fccd119b215dc66b469da45a367234dcf151d7605646d546918102019406b92f08d1f036c81d46838332065c3c54681898e336c90a85048cfb15e438f925c8cf30a142d9463f8eba16ea2c6c57f02a51606213849a8ab712e485040f981f207522a8c24d03e1148e02f8427207e04d228bcef91d4205646c144a189421922008c56900210586033806502c114460ca81b889fb049c4e444ed8c3612442d3864489430c3418588270c8d126e02f8d31069d0ca61948360890f15e47a0445d8c36192221cc18b00ae06221fbc06504d6422a1e5c10f02f90eee1f183dd17ad0e5e6048cb4872305d4955921103150e0e2478fe286ff15ac123826286bf0f842dd43038e721b2c93084ec85ff164c32342d7868613aa147c62b02ba1a543c042878066008c0984283824e27d213fcacb15620f8453a4273811e0f3490442279d6a39840ab8da48443313423c8c7e843b06bc847420f86ba1442106c26f21450776152830a837b4adc1b88dc48323137426b853a82e7395410f830a82d30e048ec845c82a7131c31f414b870245f457f411582d23c42069c5770b7502ce2b884fc815710045bd40958ad6091c2b1401382020b3435a4009876603741cd845502d61a7c34e86f30ce60e0c0048094801b01c42d983cf0ac5001e11380ab1bae379c0d0800701aa145c68990f70156375c00380bf0a2e344c0ac8ddb05ae0dc46f49135090d001e0038deb002600341e892591be500360068def000e37ac28b91671a25004e0068def0a2e344c00983711bd1004e0038deb063a001c6f58361001a37bc05980071bd6004c95f8ddf213e0f4c1e58df51bda16e40439076801b001c6f5811501a637b4043814b001a379a0a5c0071bd613fc1ac400d8166004c95f8ddf04d6427c00681910f0e0b241668152822b379c1e28191034a065c6f98ddb228a408c25b811481a7001c96240b3877637d40038deb001f14649014007801a064400780b3000d003e0b9800f01a6379a007d2bf1bbe10e46f7814b002609ac10686b70dbe05cc0078df51be200340c892c91bb605346eb81a31be60f1c81191150b6e18e42c64173801a0644003c14d000d052e283814a800f10e46f780070297003c6fa4007800e004c95f8ddf1bae10e46f7826b213e06441df835f086a37c46f984b3078e408408ad0730941001e6eb8013257e377c13585171a26427c03281151bea141c1df835f06a61e243c38679000e050c2a841158872003c6f740d38342375c16490a880831b84360401189ae13f2007cde50e4a003c6f18de5046a344c0208ddb015600446eb40ab801a06440a640419be203ec2e483c92235009618e80c6802f03f486740118eae379a006c033229637ac00b8dd9001a0eb41de83b7008237ca006c0171bb204546eb821d01fe0094015819103ba37cc0b9800d002237d417f83d501a602ac6f782d7220a03dc6ed8de31a26056414740ab801a07746f980111bea0bfc1bf8173229637ac08a8dd7043a03fc0558ddb032a0dbc85287751a2502ae8a583911bd501061398dec8023452c6f580411bbe141c0ee8df3001a0dfc0b981151bae0874012802b002206546ed851722064b3c689400d82e601046ef914b1bd604546eb821d015606f40068df4815703440b980411bbe452c6f581151bae03fc0559019213e37bc6f190f9050209f40a58df51bc21a442838726837b05cc0208ddf022a375c10e80ff050a379c6f081a1059a43fa006c507001a379a0b9c0411bbe07746f9914b1bd606446f881732032427c1bf8def1bc6034425990f9050209f424d8df51bc2141c1fb92ef041d05ce08a8dd702e606846f341739bce452c6f581151bae01046ef82cd02e637d417f835d043a01043c38dde82e705cc0208ddf229637ac10e85070f0e452c6f580411bbe141c2ba81dd1be6005c6ec8033004a00ac0c88085010e0d4c6f08ded079a11941cb80d30e62156c68641738082377c0ee8df3002e37648a58deb006606440688173010a021c6f08ded050a11941cb8df50946156c2838d0d06a505ce0208ddf022a375c033821d0cfa43240b98df5050a41ec6f04173a29637ac10e8507041901060ee8df300820a0c6f082871bea021410e827f1bc6427c08a8dd700ce379c0d086830de6083c33c86a10d021b7433e868d01a203fc0c881731bb606f48528759251a088468941bd8342126c25184a50c7206f40a18302841f005c6ec914b1bd6114423287731bd905ce02080d1017a07746f980171bb206446f89119096a05cc24d4041841e452c6f5836f0081121e1b78dea84e711941c7404183ba) (q (ReplayFast.packedGroup 6 0x3cdc12081770ff900a6014846c903b181440e48af824e24b2110c22108ee22ba348c1a307821a4296ac0a514b13e1677a92009617071497444f18bba13c240ec6070c122c2a2cacf8507510a96152859484bf207412f4aa19cd6473423992d48bb3176455040a78c363b8412786490c8e06bc05352f38c521de436580cb15b53a360668e8ca5e302fc15752ed80b201740c7459b8b3649f2975c29d218133ce03b89aa858f18a43bc87050d9633cc16341138226320a86fc0bd21bd4ba624784bea5cf043c17a481d903a0982972cda71cc6056c78852df88ea32aa94dc61d25354b76150806e9b23364463e416f838205bc92a52db91e24b9296cceb502b23692170c2b505c13496692842aa5af180c23b9042a5ab0dec4444db786f6223235cd25b07aa49f21c3c48b08d21ae41c3838b1b6d16a61ea8e868b4f16a42d387fca43704b401b516785d236d2887c47901913c5e09f90828b5716ec13680e92435167e2b582471dfa0ab42cf45a19dfa167e2cf85a10b561ff275ed1670d55395e2cf85a10ff9379e75e8db302b23c5a67dce57148d0b9e67d82e6843b164c2b382ff221e17c42f6821d05e9047608e817d0796379a8c9c4170bfe464a969c61705de12822f0c5e10c8d4b4630d84a0a59f10047144a03a00e10aa362ca030d8945b605e916c85270a4c14f87fca59302fc06781cea58f063c02d91d4a58b072c0e381c1258a05fc78282f505ee17c42a48646a58b10ac2f78ec4a57f0c3c790825903164aee0b682a2a56f071c0e0902b0a9205d417b508b8c3a422a94ec29d061d096612c8257061e060417b4e0ba53a382c1cd83991c0d382e7ce839f1c154a767068fb1073a3e7a94dc4930c913c7e3248f1f0c8d318663090868f3705d484390ff220a1e6a783c1b520f104f609e8f06a51b0f241f8528b98c2222277dc7af1df520ae177882a9ec70aac2cacf21061e38442ca81c11a0e46fc32345959e420c3c70881c1237e3b147ec864b0bda0f1c2ca8f629d8b3b1432452798eba1e5c23452659e4244061549100814f1e740be82bd014d12360e687fc849f1234127512f80ee2672001c003225d42e600190b88a93000c2a4482d800620b2208c0030821128600184a0904f000c4134deb800637aa256c003095920ae001882a84e7000c139410980060422853c003214d41fe001907e802f000c00b4e8780063a1a78cc0031e31136600184d8a1af000c86b510180064402449c00311253df60018f7c8547000c15151bf800646fa54cc00315313bd60018ef49e6f000c79b520b8006482a14bc003052d45ee001917aa347000c8d151038006440a14dc003053500de0018036a00f000c80352618732410a92cc509249f22e405242e1a51e1ebc170522da24a1c52911c8b90bca0bfa3acc61d0eb13fa61a184610e5a1d7c35f8fe906bd16461bd85908eb3000c3ac4d3586860e0469a8fe9249d33967518ce484b7186c12d5215898e286a904c5ff117147d61238d2701291d8e2ff8175210e1d8c31b47b38f6622328f1c5f71119459e8b387eaa3c3415c2a982f6a3b317e4892c0032249475e2ce8efc843b08742ae424f8c9217942f7845d0c961eb412784688ecf1d9c1af51bb800617048d78243082146de2ce9264a367069c0bf81ce905f20bc3124677899e19da8d8cfab1ea63ef62838fbca34f1afc8e5835e9adb35b46d484a71b4904fe09f81a50cbd464e45c8076a31f0d0436fc4c70dbd4616228838ea2fb15c484c51798c0a15dc5864ead886a3ab28b3c4b5255545568c28eb6a297131c1ae84eb23761412349c3fb0d2542a68548ebc960f071c583512f8bee104488dc24d05f1063602f818ca20b15ac8e391d089433c8425050ff892a051a87ccd47100943de2bd83db0b7543ce2a285ba905b022c4164e05a1e638340748e04a1e7036c06e8f76a19f3f942dc8f86a19732fc6458c2f1fbe2fb2864c5791809378e3038de2a173401c21750ab868647f2854cfcb086a3f0a84fcca31992331466087c719191046208840f006d427632384a2a11f130c0d584baa11716248db8646a10302541e78714802326740ff806f06fe00440779178a0f71c546f78094a0ef0cf4837503f9942318c23c8cc6a03347d48d386a0a02f46c46ce4fff848e44427f3c1570d21152604685489f9f2edc1a08be89f0702ec7c14d919b2232922a2c3990a89240683691931eb50a0e1418900904f191c41386488d4300f406f815b00f509e67de8f331f6a3eac13c8f528d3f1a8434f42d7868634a416b4e57850e1e6a72ad041231e0dca059c1ff0165387e26792369bf3131c8344df5880211d494d4883898e220a6f9c3e10b8537c602290ab217137be1e7838e9bdb022412e48e591ca27e2030c061219537ae0fd81fd006d37a670f89029bcf38cc2174de584d607643478dda9bc718243018b129bc3212430a8b429bbf100441f8afe829711d41ee814a9bbb302464d47cf83261f3a6edc277253937663068e5689df03c427745958ace1652242c0310909029627380a49baf03347f34d93876e4b4268dc2e92321344e15292229a1b159c8eb42cb8c460b2a63fc56f213916462b38590989b02046fc4bd7876a46ca031c06700c52dee06d91e2890b007c24245c78c1a171a165c6030595229618e92d4895b15742b183d309590876232821c8f9f) (ReplayFast.packedGroup 6 0x1c7a0f3c4e503cd31e681e8fc0971b0d747d541e7a24a079c0468e30920b05d4207838d08dd223e66e91148aaf223c4828b8c8a9f02f405f85b283cf01c489285570a9e030c0f342af85020aba604cc79172e31d2447cc45111e3102110c221181143be8778c3106760d045f750ef867a0d045de4fc3a28a205a6d9cfc71b660dbc7e1509b81a24bc281ecdb306da3f0a6eec3ed102d32f62d1864a8e031c04647439789320e5a0f3c4e31c62079c2d94cab8aee32f2637d03d08d50e5e1cb8fba84430884649847518dd30261108caa872f30241cb8ddd08ea31ea849c475179d3abe80b8eaea0b30cf41a08a649ceb0cf41a08bb29c27384c70b44ad89ae15a42564e73a55a39d47394ec39da23b0c6aa50498682372216ec7af05b9146e28d82369c270dbc7094e559caa26041ef89489f2f155417c4f85a066480c3d04e4d9c9a360a7bec1571d653c664b6897708fe266272ac3dd07c6254239acffd1802310c39a8cb2859f3eac1678da69c9b3d341b78f50801b00342af4e499c62406c00684e303cd38c62af8561011e44926c0cd811e7e0dbc79e4de1839a46fa69ec349037934a67cb8eb9059a3d5268fc0bd019a07425e9c3c709792a7e6328c8d08fe332240bc817153e4a7c6d24bab83b20bac7184b978af215dc6374adfa28a480c4114a9395263e8256dc3411a52497a568c3dd18012b261f68fb4953f4b341b58d9e9527369c1b68faa90cf0d0483e8866950734a49654a3f87be24f24e7c4c705ad24f619d835d1ca924c6726862690671024419831f08dd04268f381091e31249e5a5834316b90e961d2898491471c1446845c387c20d7c93f86bf0b86499c1378199212520a62b7808d011248d41304297a2a60a5c41487fc909b101c0edd1970a7e460413a81da908715e49214657899213ac549865688cb11940d7909a9067102482481468f3725f41f0894c8f1315d42cb46b5874e28fa27ec8a309fa24c2347c14f1d211366097812d09b1142e2bc8e7d109a39ac54f85ba887f09bc7834265986a37e45dc4125a5f2287a090c3e314d5034e1f18bdc8033034c315877900320492069cf03003218943bc870501a62b4c56a88d115a1034e00c86231e0618943bc844b0e72034c178852b024209945ac925f16dd0486498925f1271034e00c812116b22dc478186250ef21ce492f8b6f0c460bc429a80d314a5048600c8f030c4a1ddc311844b05e20994498893b07f60482132c26524d62b2216dc15123be448c93b42659592054489181a925c904862678e3e8033048400c881d0c4a1dfc3a3826505b610fc56a815f0a6a2b8221fc81d0c4a1de439c878885b7048456f42658242006456e412182421a3c00c881d05b6296c52992d5021618943bf874702be297a090c4170c46006440e86250d1e0b6c17887770e1e1dfc3a382b30242347c1fc80d302be0d74200893f1706050c21f847308d23f8c55b9033029a3aca069c0d316e9048600c881d0c4a1dfc16d862305660bc43bb86d30cb624ec5b88ba102860b541028121172a07fc2b88b4f07be170c145924504c90b6e40e86250eee1c3c369893d15062dcc5cf835d05b610f421f85dd08e639242ba863b0c962eaa069c4cf0c4a1dfc32d87470aee034c35a850b105e07cc0ff836b23fa2f12347c68f13391e2656d8aa715a11a3e20b868e8d97252c5e2872b17a51a3e31182f10d1e006440e89d513ae07fc312877f0e8e274c35ac4cf120215dc8bc82390a1a0a2c12e820524891a3e00c86778c4614ea242c365064e10a20bbc02b02ed0fde7908f84875f49048dd40d78c0e378201dc0d70075044e2128112874f00cc24242eb84d61a3a0b9c2eb02e5004e0348012866b01a435a42bf81c20fda09cc0df02710a3e06691ec83770394961419f81ca06ea004c19f0011082e2b590f483bf038469e41979e423df20afc6110ced04965b1893d13be2dca00cc52f0a56006431587770da61dfc32d87790dee4bf427f8f030242296449c8b6f15b62e640a190f702be0494159905905aa047c13b8b4d07be20bc2e185790fda2e741d3879b07022df20afc143108218ac3c086950eee1b4c97982bf0eae4164493815f032e09dc0ec80790f11048678187790e961ce43bb84c924662a9c8cb81f7057e1dac568892f168e20cc10540198a5618ac3bb86d30ef21ce431182f109fe3c0c5d38a83172e24f456f8845066a0acc16a8121023e0b1409290ef03be0062090c2b30cbe09dc102862b0f021a543bf865b0ef21b2c065828f02be07cc0fa819700ea01e43c4823707b6273a00cc62b0eee1b4c7818a83127a2b7c42288430cbe0b54090801904ee0eba19ac335099613aa97ec52b13aa18ac3bc873913a22a9c4e34a3d87c643dc36a85bb0b8612c40cc8a3ca5f71de439c8aa7168d4be64f288e113e51abe19e8bb889a3017c1a8440586820cf44a2420b880a082a16dc14305b64162109cd5308b907c610981f0880715e46ec420b8da6050c82c82d503b209dc10586af0ca21344201865682df02ec0b752f7829e448c206842aa5eb05440d4830c83e3090c0f84ddf88ea377a974c9ef238227f26c8c34325c52c3e3038609161d32f62bc8cbc8b630f242d8409384d6024a160c2c11b212cae30486051655406622a9018925b05e4496846d0bee354a496c17908dd05de019801f1efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x420a277d0630f021ccc3bb900d0efe196c30189af0fa21f4c4cf847b0b8649fc6f9835f036a1a0c32a44e18536138420b899e89c304942df848da0c61e04399877f0dda1de421dc6f70e720dca1f4c44f1cc50a6e053862b0ef21c1414d81250c561de42df83e913d63a8c4fc43e98c561e04399877f0dda1de437b87390e4e0dcc4ee4265898e22720b0c94b06762562092c16109de459c0924161914e049609284e104ca029c0b089a91442479414e88ad0c4e1dfc3bb865b201a1fa43f38a1f0a1612345124161814e1384092826507d20a7424680a709c204946f1862704ca0fa4456843b0bfe18dc05785d902c227aa2eccde30c4e1de439c85d9154e28ba2ecc6270eee40343bf865b0bb21eac28588fe8bb3189c3bb86d30efe196c3bc86f70e72210c834833d07be270450085df23fa06fc1d58143215a0b521f4c43b0bfe23b44cd899f134618dc30482b30286402c2b9865f0ef21ddc39c870f04b626cc834882f0bba0fa221dc5d9135e279c31388ad0ef22ab451541618f021a543bb900d0efe196c3bc874b13ca202c8cb850b036605843da43e98c7610ea092c4e1014e190409289ef11f619744fe412583f20a7424681250c062712092c6270ef21ce41f48124891b13b48fb848c8c83029c91e81f889df029c33b41f9934226a40fc877489c3029c311853b04cb14bc132448d9e421234187426589c2099463f856f241a07140e680a10c6e007c2f5864084cb40dc13282ab1e4233cc1874265a06e029c2708265241213ba2a8c42b1a4a4a9c21444ef8c96124c08e8ee084cb207431287790e0a099414dd26925d1099639c829b24ae09941f4c4c921910a6e155915d21ea0fa432584930535138629784e10ade18dc2f291b509dd1386297824f206d12b62728550868f0d1c25641f189c207c21c4c4e3071133b61ea92b680930f3467d40138092004a0f8c2bb03e12c2e15e92e6925b187437444efa06e15bc05384170c6e04cc1a484ef144a239467685e9867a4422277d0370ade18dc2f48d1318fe13bc2ba82850b920324585847308d212fc1e7917a89df40dc2b786370bd20aac63f921f0fb613bc1f48469125a0a6e25b829a8d8b1b143f5529f8e722b0c6fc8a76a06f40dc05390990ace4a7a954d25d2596333294fcf6d0c4a1de439c89a9135a49de553899ea06f029c93b9037135149de5448a24a19313ac19e90c913b9148629086e8a4ab327465c835f17d11666123811b0f5915f6120920d1aba45ec2cc8c210fb515ee1f0862b0a821dfc3c0865b0e66170c1af86bf24fe15f42bd81991e0d47066728c40a0f701bc1bf8089248940f691883872079349e4a48d2b17a1082e123820b2432015c01188d91a4e41ea456c5ff230d216e456919d10b52f2e5dd91c117952c3e5878b011832171c6085245848e47d417b87bb079e4aea428cd3910a24b5a920c5750f7543f62bc90f2a1a328445108fd7143d0dce6fc83729e3b15fc92143739b7a0f7419e8aa708ee11e41d090fd06e52a265268a771e3a2a22837cd7906da3cba81bd0630ef2495c4d0429b85360c3a6c2cf6d0c4a1de439c87051b0a4b2c2308a809b0b2a743278a7e814f14ac0534bf38af22fca44bd0370a910b2e1198231112d029e16591bd0216434405342cba24e029c8de8d850596189c15a8a630ef21d2c52e8db914b52f4e5e984c29637490c83785751635434630e82b51bf749f46fd85e09ebf2f845fd90d517a913662f984d9085d3bde0e592549b0b434414e8d8485bb0ad42c480b905b9361686891bd014e16249478ef7017200c41748d85035a3d7a91dcf5d119d434686880a6a46b0dbc6d3448d838a12328d3c3df1471029e89391a7014e46f403b51a7a37a029c00c8e2f839638ba6f0caaf14e62a8c1ee92d7159933ce0e28de08e8f0c3c81a8d5d22f5029e89380a689b701541a540a78a6a26bc05384db237a267c315877f0cb616fc4d68fd71365136e4d7899f0c56029c3bf87810cb61ccc26d861b234e269a26dc77f0cb6029c8de8cf3248615dc4d640a7935e14ac05391bd0e8e136a053d1bd0bfa029c8de881d0c4a1d1e3bf8747134626ac0af89ac9c5f38bc18651bd8bfa46f290cc20b00b60dfa8f6c4970ff900160ec82eb0009479e1ae8a6685cf0b9c17a43a3829a0e8c08a4aff98ca32346608aff17dd46ee19d8d22a3030d1c2d2517992ee0e044a94c2187920f1c325428997de32341c08cc08497092c1444bdf96aa2ea41c08b848b4b16942d187fc8e2f185438b495d982225743958c18852f15bc14b4945928a2c82575cc2111c22f7a4a2cafb11c22baa3dcc7b90b8625128a9ca6914ce1cac48451158aee0e0466f50f786be48ec35f50f58ace4862587cb0f12a2257447089888e2f1c5c39545b5836616d42554fe39a3e0c3a3b3c76724fd14b6296841c81a70f7c0694e8f98260d7461c4735869211141f687349c73110c8124d6ba5524ae2696c4971fc50e261c485a30ab9015e105805706fd32f66968e391ad6055c74748c38c86230c2ae41d7871e075c65e4c358c4a1de4382873923fe470c6348bf31b5a30d216ec2dd05e9432619d834113c13c7630488e09aeb35d4792836d1e3925564aa8ce512c140f61c187fc9f83034410c4e13a1922ff239ac73521de3f52690ce131a4122264448d7e9c630d0c4f4471f8352) (ReplayFast.packedGroup 6 0x2efc57b84610c120ce41a281f5099a13248ff8eab07f20ff41ff8bdb1b6e076a0facbbf20f607cc181812712a902a631587810e661dfc32d8ce5188a21f443f8c29160a1afc93f8df306be170c15983c1027e1762000c04b055615f416590630ef20b4c0fa87810e661ddc806877f0cb61bdc301843b08f6000405486410c463d7c005c175081220cc74540018d7e49fc6f9919d1fae0d7c23b847d01ca09bc14690790d86000400586f10fda0e148c6443b80960aac2be82cb20c61de40fa87770e72180c21d8af3056619045fd8f990cad10ee831877905a61e04399877f0dda10ea169c57d055607d48318777201a1dfc32d82cb0096177c1698853109e142c3208be085a70aac2be82cb03ea177c83187790dee012c24f8641164a216c45582b30caa1e2c80782d30b0a068c3284655893e012c83187790c8222ac37b885b164a0bf417d8651a0c61dfc32d86ed0c060cf41ef9243037e0de42c190ea8c830a7492881828bbf418c3bc873900962f8c45881830b7f2a9c6564183853a41ec1238fff235a47d40fe81fb05ee0af483f81832171127e831877f0cb61de43a58603249107d6165829d0afa0aac02585bf0bbe127c05490630eee40341c581f517622ee49208d3883eb418c3bc87050c821942054d0630eee40343bf865b0ef21d2c3018e7d23fe465c24381f50a1602a435d4651929e08ec5ea438b82ea1ecc900838b05ee2c1c2fb91fb04e646ba320d0630ef241ec12391f503e60bdc1bd830302ea234c0938946893f418c3bb900d0c0611ec3c087330efe196c3bc86f71d460f847eb86bf24fe127c96b847303661e7c43a800310d1177e15590630ef21c142ef8bbb12a2049c5e545dfa0c61e043998777201a1de43a5860300963a8c58085df187a13246e88eab07f219043c5905f08e646bc60c464189920c3c0d984ab096218ec2a245df848e1eec17b857502ea34e460c45bfa0c61ddc36987790c06012c27389450566494c2df864124a2177a320d0630eee40343bf865b0c06190447088530a162f82320c86d0a16308a2efd0630ef21ce4301856b20f6091c3dd81f3055a0bdc8e1816d1cae2baa2dfcbe31d4630922cec7810e661dfc32d87790dee46742e1449f99ca37cc8ce835f0d7e49fc3dc826f08fa3c1a001c175235e10e400142cb855615f41658a4d0c12189c3bf87810cb61ccc55982b310262b3440a8a77123a0d7c1f08df304de499c2548f1709610b2e16582ab0afa167402580770ec60aac83187810e661dfc37687790dee1ce46f08373093d09361268a988b3b29ac55790630ef21bdc301882f067a0f7c2c291fd0756428c0df449fa1aa29a21c5c1750b390b2e02580a50c460aac2be862b0eee1c3c806877909ce0d241f6844f1512127c1c582cb061d0e2e790804b0382071c3fe838b24ae12643018623089e139c1a48b0f11e21b5473a8fda87170e2c3d9459d85ea0af4829449f8096139c06680d123f60a6417b8175093e495c4788b0f25b63e342dc8ff48afb012c2bd8231238915ee835804a8adf3af40ba8905210e04bc77a8f9689df102481e42ab80960aac7b1826900950aae155841700960aac2ff924e899b47045ff42ab80960aac2b791c70ade388490682f5045a060442e42ab8556029402542ab80960aac2978f6d099a41ac8318777201a159c27391c91b0a39d41a0833d10a22ec2266d29f1151093612681968997117430d84730c8e362c2ba81b30f4e16f214dcaab14822a349678a9a824711e435f404b853615f42bd829b09de26d430482b301da07cc3c1925309ba405431384cb099a1de43bf87dd133e279c18190510cb622b438a91d7009627742ba89eb0246403c06486850b7619440d282fb076603a433d457d936a182407681f3202a13244f2457b8a5e13be14d80ed03e639144f144ad885e01748968130883b35944de429b883a12b407681f309de182414d862689df07cc4dc860709de47fc4e044ef915a266a256c0ed03e613bc25686090c4e40543bc84c91d4627ca277c0ed03e612b43048e4509de189c3bc8ea304b627c2277d0ab13f112b64db834309e61cfc3858dad1371107607681f320c60a6e3bc8739067a13ca10ec37b2499082e15d84ac81db03b405389d1041603b44e3420b81da272c076899d067a44cc97189d5041627220fcc3430839049630e82fe81db0494053829b03f208744d48a11053a14bc8eb830f1aba0744076885d015e28844f087e70af6287a10ec125014e07e414d89a9142213bc14e8b2b0c521e04399806f061e347c81a85b50e8e31fc2d741f98536087405381f9053a47dc30d812523ae11743a38647061e11cc12e8575036618ac11c87790f021d2c3998f41095628520fcc61b20e6191c2ce8573213207e2277cd1b0faa1d6210ec21d053a0a6c09284ef00de0c3c68f90350c561d1c2d7878104ba1ccc11c85b51426285c4808a1489df087414d848d9a2615f463f421d8536049405386230c561de439c9277135a087429d429b814e1234512848d014e278424680a713520a6c09290630efe196c277820b21a113be24680a71352105c14d44e18af21f8a246c29b024a123427085bf146627ac3f987f51366082c2bd8a2e89c3123414d84171365123614d812520c61dfc3bb865b201a16fc27084ef091a279c3ee87d90a16082c4f245d984de)) (q (ReplayFast.packedGroup 6 0x36fc38e44ef867a490c3b084f2881b0b0438043a3835620121cbccdd0a9e22442d94329865210dc27742ab99ba4282110d2c92219085e0ab8ec8825b39046b981571d2d024e1b38365017e4242039c073055601cc6e0812d0c4611340398f53072e0b7c16e80930442085a1cbc2c900fa08cc1178e0f05c33de4799828d84d616a2110c53b089a0b7c1d1844d1ea63a2c2a1837d1f5612641678fbb0b923ef411042178c461134731842b06fa163a108c99306ba25ba049c6230a7616dc2268f5300d2074c4ed8f110d06024c14383651f56084403e87c90466383c7da8e051ef202041d886a884230a1c1b28623089a49c454940939cc6084403e82331c1e3de402180928423398c78882c91b4e1a8433186890eb63adc3d787b71dd504b603982ab025a0b741cb812d0c3218ca096c073089a18643354073842e0a34311844d0a7608946d380730c3a177c7d5836f1f6a172493e4073851a188c2268225043e085c10882dd05c201cc09683a3893634c41b28a92825b04bc09688930a86318424c83a280e73de403987eb086210ac24c8543081a0e8e7dd82cf1afe3fc41d142e1843603b2146c28d05c1177e8a292030c890b8617082dd0a7211341cbc39706fa27620cdc15b1e2501ce7318efb0b1e3adc039819b02ea3baa090c12107ba0f7c5574121824229ca2ecd06f1e59170e1e4882285c3085c29d861905c116fe1e485b28b6b0a6456442dd85d215ec89382dc8b530bac3d1458f89323eec6bf812711e2307460a8c288afb3a4447642df8bde0b7a039ceb71b4e0b248e78e6300e60404846457b82e60ba48b385459c4214ea2a0c26b0cfd142e7308e5d06d6397a27dc28311ca15fc94c44ef87a212fa271c289213d08062f98201200d136611c8f5a899b0d748dd44cb8c3216b2255cc6d187223445fb449f899e1d0a16ec5fd0c6e15a416e443f88e636f221dc3ed1fc90ffe23c84a92356336a1e0c4f509b10efe2bf8cc2874b430c724438b89c605c48928deb013a0dfa1c2c44f21de1b8a0b9c2b502e50636097818d085d0d7e4b78961231e264a16fc5f705bd0d16200916286730cf43b98df886070f7c6ac42d5856a38dc6fd42d388f21a02168c60b06ba11e469142cba16e4b2a15bc3dd1b910abe6028343188d0aae30e866a8553153c157429b89ce0cf47e742999ffa2b44659420387c6163202ec05d04050a3630e82e082130ad4084423b86820cf45a241f7811a37b20fac2b704220b7a0efc17105f1077680391d8827f19840b186490b52191a054c3d107a6192a03cc22d03b901069228ffe80030004155862b0eee1c3c3bc87390096188c020829d00f21a1c05490990ad60c3c12c81b3027e182415981df03ea113432b41f5929e2f24395875717aa047c8d241df92922f845e19233058a1d5a09fc74b0e722bcc578923303e6097411c8f41120215d42cb8aee8153012c0008041053a188c31587790eee1b4c03c86870f021ccc382830f1e420e2c70881b3038205440c180a90c120acc929813f096212ac239845d0c923c143d68c35200a1794224817f058a18dc7368e591ca2389c05781a104d6484a09fcd27176502a6573891f04762ba203cc041053a0004155862b0f021ccc3bf865b0ef21d2c39c804b00f202a484c856b061e09640d981c1027e077c87b863903ea1324919925d122243cc1d28575058a191c3ab861b18ad07d64bf8c590eae047c8d28ec51cde186c65341df8c561de439c87810e6601e484c856b053a0c3c0d98dcf0b7d04fe09f90f7164a132492e891121e61e24591413f83662c9c59c85b50962132492e85750a8902a615580010c561de439c877f0cb61ddc36980411d4601e414e87810e661c3c3a5804b061e3c841c58e11038202a430482b324a604fc87b8c170306308c264923324ba0e0475581f7066e21320c1c5a50f7504fe4ae8c2481532c0487b8afa80f30a742bd404180020aac31587770e1e1dfc32d804b09ce010451c8a730c120acc03c8a6b015242642b9876322a502a65358a65099629bc263869314cd01e651c82b30c1229cc31587770e1e1b4c03c8a65213215cc4848a6702860b54835825b05160aa414c8a6f161a13bc2838a69080210f203cca670cba2422020c2ab09ce000431587810e661ddc387877f0cb6012c09f90990ae6010403c8763015243dc12d829a815324645578aa30e562a5203cca4914821fdc05440418556139c000813f213215cc0c186090a7a18ac3bc877f0cb61bb439c8639067a37e48fe81f507be490c27d81bf06f20efc13781df00f2163c020828c83eb096c55f41838096072c1558a49061e0a2c8d38540827f18ac3bc8ea30f021ccc3bf865b0eee012c5428a3b0ffe2004159818314fa1afc6f9835f24fe04fc2e141839d46093c052825b14f62a042298e28815337cc14580a8827f0f0409f843e8153384418781c10b4a16d2000c2ab00020b2c2be804b015207d44308be710ca300c57b88630c12060c5ff862b0f021ccc3bf865b147907d605482ab0afa18ac3c087330eee1b4c3bf865b0ef21bdc00082cb03ea0b4c35f927f1be646741af83c1033209bc072828d20f21b04033806910621b5c18082d085a7012c31587790e7222dc0c18aa7196107d631587790e72012c4738183154e3352054c2ab0afa18ac3bc874b00020b2c02580a910c2) (ReplayFast.packedGroup 6 0xf9c030449d84663d1a0b5c49d1c0601847a9903302d5127602d803b242e0c7c1a5917d13e91226951863688cf457c7a640619ea2037418d8e4b008600240308d8306323d3c33891f08633119c030c0611ea206e618d8e4b1e960dc46c1822f058a3caa0b5c3c3008a156c77c41498786156a06cc31b1c96116428e8672808b3d341e1803b19f203640a48d8323e60fc41f78f55008a380c02785090145052606f81490cd21a9c1e1803b07de002425284b3037206647aa414986361a8472540d983660c6c7258edb0206064c0a483190d461a640b580d9248d0c660d981491b06037c76d81930786002401d83190371052676d83c3063600ec1f784891c06013c0c480a081b3114424e4045894a03640228ef881b302041de806b0636392c004803b0332036484a81b904ce1a94853868d035a3a8421a814889130c6c72584a500123d4c25c8ef909121f3a1a3c517063a136c7a88517063a40cc7a785551b06038c18d8e4b007a12940048347205243c437f43478a2e3d4418e90331e9e15540638f570a860d8427680cf00760d241a380a70a52384a2aac39b0696016c70145179ea63d2c7a883711b06112c2988092895740746c1431b86363d2c67c8f53084e18dc27b834888cf40cc726444f9eae09bc7a3431b865e00ec67c87851b060dc47a89247078a0c6a21cc3d50ff90fce1b88d8287cf12e41f38f3b089d0f9e25c819d8a720fb2004c19d00123d441ccccf904fb44dc1f6419d87323be400480451ea103fe03e8d82808b12e47a94009801201141f9400980fa0022022c00900fa360c02283711e95011600483991df233e41728e4b02ae3a840d481bb02a20b7c28a8542801301147a58009019e44d41f980451e96018601d801a80133d4c0228f4b00c203fc7508e0307323be401d801b1b06055c725805f033a03e48d984b51db63d5408380091e9e0c7c79b419d807601147a580ff1d42006c6c181571c96109c0ce91c50265067603083991df203fc7508cf9007601147a5801b1b06055c7258f490342019c70180dd03a205fc31b8edb020e09f47aa83b3001206747a78f450aaa094c03b427d81ba020401d913f1e9a0ec40ce8f4504fa15241398f571e9e09ec85d91f081ff0f9c07f83f387ae39321f3c3991df206a40a887af0b160b7481740ff87323be470187af1db606a40a680ff008a3d2c89f90331eaa00247a74291821a19fa030c0451e960f5c1cc8ef9007633e400d8d831c9a08dc18e80611ea610842138e4b02ae3a840dd83e6808b380c06e803b073e0dac1b88f4d1b0608bc39182331e56008c7a38045018e19d47ab865904de0a421f3c51506c90e661cc8d83076b00ec029807d1e56380c1198f471a7e3d221ccc39905ea01d40d987af0a2d0e6603a81b302b6392c28b82b5224506ee08b87b081eb1144940403b9ea606ec00781bb017e3d5c01d91351e9500ee1cc8f5500763d441da80d506e2360c07a80eb01e63d1c7018ef90b720e7c1f984a707cd0e6601d8f51076a06ec06a80bf017644fc8198f4b1e9e0d841b88087073200cc0118d83204e03d4075814d1df23d1c7018ea107e609bc0338195217506ee01d8f511c9a3d341b58f4b01ea3d1c035803b1ea20ec40798ef901d6380c04084390cda06ec7a4443980aa0fcc1cd8f4f063e1b241a584271c950fce022822f1e5500ee07880f71c06360c01d80f71b0603ec77c80bb07e500ee01d915887e7145c0ad83f28077199433780f71b0603c401d8e0287e745047254393a5de364a14ac1752209097e3188f868457152484e41b1916634ea0c1c231043e09e2006cba3030615d4560800d082e30e429a899119760d0438681f325ba344c3948cca83072b040068417187214d45fb8cbb1b1e0b5c56d84c50e2a332a006c00d145105de0bb87fd02fa47ba08dc56b048e1eec8fa811b0f2e0f3c2a780efa036097a006cccf15820b7400680bd01a2090414a82f720d605d45fb83f3195232441f080ef02fe06044c891df22220974665839306160e04766822b1d06055c6e540ef9582003414a830e801b333c560800d019e05b417a80ef05ee17c46548f83048e0f8c2d78647158205b417b824705ba40140778ca905ea17dc59a8cd10d3e3da47e482cd1daa06c48d78ff908ee3242006cac1030610e4665856b235a091c2fa800c8873060c21c846719a2333c65487c7192248040ba85f718dd119e3438ac0830710e416e8b3505662b0446a8e87017e060c66585e10be2180468382f3192231b411c84011102119c264871d19761c1c8be84aa88732b041bd91f50f66332c648838117ed03be83581cb0872062c077868701451a2630685791b191a1624e8e7b07da35941a48e3324ea23321d5c0df2129083610683aa8d07184c3058b428d0311e485a8dd88ce719cc359467f884e320a335c2c9028618c433d866b046a44848918dc51e4a056c73f467b8126150c1b283590066053c761466b8c623b220f5c1eb05e51986210834e8cbf3a6c0ad8e2a8cbb2cfc0008b2c8caf114424c465597ee300466d8c048ca304bc8034645880211fc8b1450180321404480464185da36d22f9c26b0f45084e10991b88b67063c0c5810f24e504268ab81088b33000400c440d9b4636a422a8d5a858310341608c66808301042cc42cb8596336a2d4d1d10bea02522c7c4c92022))) (q (q (ReplayFast.packedGroup 6 0x7340a182cf096e39ec2358fbb1f661154629415f8a6e015c81290651662131c030832f09d61cdc3a086330c022c4c1ae850f040a1b742ba815f167a1cfc377831105a20f5c7fd431180ae40948328b1306ba01d41ba42d1a04a419416881f3046e0a7452642d18a62150c31985ed1b021c5420e429b8a9e4a320b7cfed1fba0db46ea406180c201ec31985ef0a622a4c1b283590066008c9438c0682d70d941b380351f810186119807b062242c473140578a72464402b85311556015c31985ef0a6240944d58abf15222b0c030847907c60fb424c8ff480af18cc2f791c500ae05ac893855082d7471429889aa80af14dc8e2807b0a62015c39f870b02d605bc4ff83fb03f2278a0b5d1c50a6227c202bd1c50a6227c48e2807b0a6205bc8e289ff07f626ac4f1834321d205ac51381f300ae486472e416f8a6228720b5c34320fa07e203dc45700f614c40b58bb7024e25320b5c45700f614c494c91c502d640940b782d11326263c4be879b05350b460938c3b186e00ec1f0829b88f23ed43e58fba82df4094299834902de049c615829b1f4105be4ad899302de25f211ec4011f7d05ae03d8633023e17bc298816b085630320b5c53100f6049c4b4407b82d601ec319811f0bde10ac8c88a7882d7047c29c90250a6218cc2f7807b0a6e05ac11e842d0a862e3211ec03b047a0d1c6198339177d08f65dd8339185d05ae29b85390c66047c2f79025238a10ac1419269073a452c472407b882a049c0b58531204a14dc03d42038682452a0b5c23d07f6080c8e28415086618cc3008531204a0acc09385390a6e23ec27d816b098e1d0a11ec203238a049c47b4203847a049c29c853712ca259c4b58341040508f62278127082a14e429b8981047a0b42227c1270a6e463c1a3897a88674194219844f137211642338537137d119e3b689b4889f10cc22b9065136d10ce22c84570a72113c83291c508662be45808347007510ce8e2853908b2113c8328127124210cc491445988ae14c48328afd024e249222bc6330bde047c215444fa04a18cc08f90650bde10ac4578b048867049c832834712510ffe6aa8dd3086a37121f9c27703420b343588dda87df1874947858924b606bc44b864683c329140f084570e2d0a06140905687cf05fc09943d19d4a141c76343c39d2635bc0ab8e3c8773290c0008a4a81bf05d406f43b59fc210d476743ab85da01ca181c33d06050e76934833d068227721ccc05f050e04c493884f502210d7e1ae8fe4868f0f8c1ff431b8e16465215bc409210e46bc0ba831f148e441456241fb864219820b7c33b056d045e08b816e815b03ec05641f183f607c20ebc1d707290c662f688c285cf072c67641e789ba079a16fcfff04520dfa16cc4cf245d0b5e453800085ab15ac150c65b0df61cf4834833d098a2c6a13ec61705a909ee708830f0356169a13ace610c623a22137c12705ad099e96587390ebe1cdc806857f106a163491c8cda84cb0bbc22542618af21a02109c5a52459078679a872a824725ec4b3894b1312048c4c641b78afe09940db85ba83770b7400041b9a0ba36b20d6c35d18e505be16c814e82d74a641ae88f682cf0d743354163a2f226520a4c2b3209903fe15a82e681cf14242f5920081c705d42bc84870a7e08e41bd80dfa3c60be206cc1cd038a47dc27687fc818f395c77e407b86be2632032c07d0b6501860ba816f18dd013e2bc8166808b1814498850c807b0274130403b807629f45a08b5c8077309c01d803d183e00045ae403d814e309a01dcb5d184e29f471b88a718460b24435886d184a00ec61490631cfa15e43bf80c9201e196c2d5403b94fa21bc93e86b90c3a27b415a81630bc2084c74340258c0a1a0a004c061037200ec18e8361018e150c0128ef919f200240dd912105be1452004c03b22be3d4401d83d11eaa3a840d183b51b06038c7ab8065008a3d3c04380090cce44747a44009876a360c071831b1c9600f4004807a807733e40128ef90076013a056c4b71dbd01867a880251df233e401dcf53097209f2012c03b00c2380c012806501fd00960a4803b1ea2129c07380451e9e0ee40cc8087001242540568f4b01be00947ab826f01b23d1a06fc03b009d036601d80611c0602b47a5805b04ea0782056c03b00c2380c7a8837101fd00ee004831b1c9601147a78149033200ec7a58399094a0364701807d015903661ce8432815b129405680451e9e05241dc8199010e00246c18065075502b601d80ad248e0f141b38f490a3209ec7ab40ad893a09b47a4403b82d63a8418d8e4b029206b422c868d0d4a002406f80ad0a22129401d80d91c063c6c1f683ef05420f2422740df829205ac75081ad0636392c08080451e9e0ee40cc80870012429406f84aa835b10d4233416b808a3d3c0a483b90332021c18d8e4b001240746c1803d01be05ac76d81ad215e022c01d82670ffa0f247ab827b1e9105ae6c1831b1c9601147a7901902933d4c7aa814902d6013e030804f1c9905ae0b58f5483c3483c7a2416b807647aa0a4c03b0636052489f83d106c20c9c0b5842f068d05ae8a28531089905261e881e0808b40cc0b58e0302923be403080451ea505ae18c81491df23d4c67c83c3008a0c942448e8082933d4c0a48f5102d63d2c1f983e7009f380c01d804f0e450f9e18d8f5302d6) (ReplayFast.packedGroup 6 0x496c374927d0922085208dc5f105e6375c30d85af0c96354c7ec40418082475c08d4325941e0c9464d8353064a326c5c38373039649b40004373970e0c9464d80a7191e15ec00a4353814e323a192c97918a60c9460e83fb170e14c464989df0c220d74388843d02860b7458f4325970e0c946428c5312f20bbc7108c9907c60b7458f8143141e0b6c196c3ed1d690c96221853124c6314c649835d12f22c7c0a1842c85af0c941968524854f450c53a42678c8615720f3c6171a0e26c20d7c64b002e12fa0bbc16d061e06240c5921105ed058e7908176815f28c451685791469020e0578083035e058c20489030d562234226923a82c702bc4ca895303ce265c041898312ee134c4cc81631236449c1f7896d131624ac200854b2005079e0d780832326240a0d7c91b224e262c0d7873f0e16257c4a98dad12d906be4af80af132a43a44a94139867a370c83b4083920606bc4a9898b067a020c0ba8941027242640f3812f0396062c100d1d520d5020e05789410396254c4bb81630106062c04883a90dea1c644b684332001020e057898b132a05940418d7b0e39020e057897712a6265404190108273079c08f898b1282072c4a980af132a257c1a181390122062c0b2820112ee452482a8fde840325040e58139012205d40c5413983ce34c4268898b12a6257c1a1811f1282072c25280af04020e9c8279273026a380468c8039027108064a980af12ee058c2ca914883cf262c10081e684b346a480842019282072c0c4816522ca02444a980af132a4aac4bb81630402257c12c909884030d0c4398fde83cf02bc052898a835f449c48d40418082042e12387ad0f76026c17b81af0b4902be02c891a810f00a41334085848e1682041c40112d901fe68f9102805300a40418085005201fc1008001010614ac8058884810b41b41a9408380fe0a9c1b983770106042c3f480af2391020e3bc871b0052020c0438085114e00040f38898810b1de438d874b0052482416b8083010a226445f8857202217749134377805206ec46043738a6a449c40642a780fe08043bc8373054e00a4000837700b222fa1bbc0a700510a9e01480010e96021c04291cd1eb60a9c1a985750b2e449c46443738ef20dcc3a582a70aea02147ad8353010e47342cb881486e700a400088070f32474a100c2dd00fd042e0dd802880ff1fec3eb83770ef21d2c38d83730216211c014807f0106021c15a8e370b120df44228501048620ec8cb835322fe210441b820109a90dde01486270c0e20e21b9c7fb005200641b986e510810dce01488190c12006404180870096189c3bc871b052a20ec22f84011071042e08585670ff6471c8d6410b908a0dcc3bc874b232e042c42043738c5600a2122c47520061004308835d107d00a601483731095079e8bf88708103026c04e829502da05c4123806f018e09140f383a480530dcc3f7802920d60a744074059a30e17ac8d6402980b21f340148059114202bc830909910f1016605780572132111a014c37300b223743f788b506ee020c043807702ea47bc583808111c6142401485eb19ea354c1e690d6810323a4040885e80b31fbc03f890502ea203c123907b23a2313402c8ef48103021c0408085233246321bbc3730eba1fbc0ba888d1a0e46bc69682f70c8e1524173855906ed0dce2fd80af0c6d00562cc82a10bfe461c0008a570742000451b86090bae11cc2cc8001002a189c3bc877f0f021ce437b86ed0e660dcc5314015867a00548db8a5a8743012c15083a114d6110423986ab14d211d453344418b320e8451c8a6b054218242ff9043117204821d0c2a10bfe461c2cc42a18b320004220844f168a2944569833d0ad618241ee80150c522d843bc877f0dee0a841d0859116c9113e000823b0ee9110600089270eea00ea15bc2b711b110e62dd91cb095110ce2398f051e3110b622192f70cf63b22046c08d011e030c062914e81d742c439180eb031504b66b5812c882b44a4113439d93b2012c4e84245806a15ac2728245062100de01b8ef51b610dd6905818a8623157c6f7856285a310c421492910ca10b3e0d5843881af212406b8c7a85972a5c0008a8e841f1e746928d5f085508160d587e480af0bbc02b415f86764b0203dc069254901867f583591fe9015e030853902be01ec02b85310a6e150c5c68c6282bf01ec832815f0a724644524415f865e0acc02b84c70c66180450d807b0c6617c4185815f080214e48c889af24022a8a0afc539053a2a5203dc05700c20cbc03d857f05a201842db902502be11cc29b8205041e0b048e289fc841f14c42a185370c6617bc2348685063e0b3c02a801b069e1cc4362420580c214c42a18b8d00ad057e0af805700f6336c3c9865b0afe14dc9218bc482bf015c03d8cdb0f221cec389815f0afe018431986010a62150c107835d040a14142ee92890881057e03d8061065e015c0af83110596163423983d709750c4629880610a86015c8328537171a2c220afc53700f60184197805720ca15fc0af82d1a5961ce43af87de82bf2c241a38b2080f7018402b8531204a150c03d815f171a31720afc5b700f60f8c56441319fca3fdc2838f6680f701ec0988e630f9242c42614131a38a14c4030854302be16dc03d86330bde40948328e6300be448c098810f1f56084408a8eb71dd6)) (q (ReplayFast.packedGroup 6 0x186c006860100762f9408e84c7099e328c6578535088a3e141f6829906bd0476159833b246d046e2bb9142816b131c2678cc081530acc6fa407f86ba17b423a824506f6099c7f54049962231941598882803f3c84024824f0396073400f86490c8e0a3c167401f8092072c9698079049e02a40e68d5d0bde17c417982f5079605f400f803301420e5403f8de90546058c40d8c2106a239cc4f4407f849e05f401883cb213210ac88c811d0c9615c48384049a5a601fc02481af0c920b9c323404980fe4b4c02480b50c8e171484c40b58bde14d42268550809340d4054807f25a602d43ae9279009211bc226820e820b0ad429040b582363c7a03fd2d300f202a403f8077054a449c39a407f80fe192c3d6828508ba4b4c0548079206a04cc6f485af0a6a0e1203fc2dd25a601e4054807f00ee0a9417386470be20bd40c0881b0e6901fe8908079010611247908d5d0c7243ec10281d100fe04cc6f480d51b32389c72c8e8900ce068413683010db61b1c08280b48153096c03c817705de3c8491180a900822a5a054c1b302ee0bbc1748079010607140e581c71e4207042d28647244602a459f8b2915ea49fc3968705252a2c0c0d7cd07089a4b12054c079038a071c79081c10b4a191c054835303cd02a60bb82ef00f2020c0a182e9001a07140e581c71e4207042d286470c96488c2f691212056143c746902d015215ac0d7900504fe0f4476a41c5838e05dc17781d7038a0d4c151c0791361075e0e38d5d03a1071e0bb830701f643d40e382ef00f23c8402089b082ef05dc1bb854482ef14dc29a807902ee073415141778a6e01e429a82a3049e07148c081770f420c7c0eb417789ae05dc18542a3889a16d20d7c64b04e6159203cc0a700f105de2b48abc80f3123403c81c102ed01e615183890be206bc250800100f20bd40b28aa900022a74311903105950a8e15182d9071306bc03c8ec485b30b640d7848d00f20a94610811a85b306bc03c929d1e3e01e40d785151fb215d424684a105464a740e381b30002188c300861b0c4a1de43bf87770f023c843a5865b0e1e1ccc2869255071231f45ee82d9193d145624684a1035e0a8c94e81c70366000403c8623018a0c64286861b0c561de43bb87810e961c3c399838918fa32845ee8c9f0d7a32721c4c3890cba2624645872b18c5144663e8bdd18aa488464f4389a4fe1b2c57643199d7e1922151c48d00f215ac2889225061e0a8c2d183890c8e0c643254511891a15ac0d78079038e3c842d2850f8c8e192c7ec8389063114368df87da835f12340e58177091a072c918906b04f612440d744a18c3a0ba4250450787924432246c48d01da08b4968448d8c4614ec28382e9045a000424689a88a0f188c2a243538ad648743d485a50c8d09ee932830e80f3093c03c827b00ee0d4c3d6864b050a4684076435380f209ec127807706a6029c790875900024794239849522020c3c0d9850684f701e479087590002029c13d80a71e421d6400080790b460d4c88085a51c2226a21a9c4971c9d09ee3238d07135101e614e830f03663c843ac8001049e029c8f280790c8e192c683850c80f33c8403c8593008101e614e830f06a63c843ac875d014e093c13d850f235e3f8c81a917b0b5e01e463f450f800247940d9847305ce141a13dc0a71e421d64000824f23ca0a7418781b308ba09ec286c4730a0f362c50845059b8e3b2c0ac8f2689f719fc34744db89b62dc2276c2ed099601ca26dca9109da17ec14e84db18d201bc8958ffe89b713b429c8c6b05de04dc0d984db09f6315c5cb8767178d13ee27682ef0a0a2a42276c00d09f6317c00084ed18ae2a441748505a5d627fa27dc0a7001913b600684ed014e317a276c00d094a2a4468d801489b7222c41542d585de388211dcc3f001a133c5de8c3f244e306a022c04516c214ac5af8b4500f62d9c5ac8607047634245b1423b847638dc528407b808a14c45b0404580f62d9c022853716bd01ee02280a716bd011611d82c900f62d9426382d516ce18ac722877f0cb6136c02285bd0b7603a42f9826b2075136e03d8b65047629442bb8e3716c50b5616a8b6900f613fc11d827d14a10b56263807b16ca15fc26d423b89f60b545b084ed16be131c569807b16ca2d1411d83df1bf2163439b8b69049e2d648c48b5a89f72d6401d84ed16be0b545b08339168913b6272853716cd139600c8a5109ca1b945af44e585aa2d8456986130c4e1de439c823b25950b56528807b16ca14ac5af853116ce2b4c3048b450c4e1dfc16a801889b71f8c5a2407b8a722d9c29a8b5f0a5e466a014c02900f513560148748857f00a415f40138052004a255c029215d0cd60148334893b00a484b44898052484a233c02917ad116601492e0827700a409d40b5805202d222bc0292189113e014877c888300a483c443d9d22020a219c491045510b66b1800c874b18c440b43a18c720dce1b983a114a90dce1b983a107490e9e320827c874b2d6c49a812715b64a0c5c04373864a0e941b983a68753110c02b43a78c2e24d447c80572132192485f844320564afa1d2c373121d0e86969832486e70c941b98e39074220f41d290f90a622b7c5b58ad710ee2dfa1d2c4e700e50e861b9832506ef185c250437385de0bb42988b6b15ae059c5bf43539aba0c3a10ac61d1c6e) (ReplayFast.packedGroup 6 0x29c048c091035e32340da8b8517b2325c1ef833d03e62a940bb81c5064a19f483d8c94838b2a940e0c29d015106d600b8509154902465c28bd9035e323419e8aa5036a325c1ef830309de411414580911ffe32542bc80a9064906d60d78c8d154a105c60d870d010506be00b8859154906b62ba857f0859060e101837282fb0d0c27881f882ef26944e68177168228320bbc177134a012c503817d0dca28220bec1770096281c29a8a0b139a01e419289bb0c121f8473e85790192403c31381a505f61dfc32d84891fa105de16e89cc81030064123856b05ee0dfc04080ec81d303a40da84b0802f005c11a817682c703dc1e4923e802f17f42ff818321a605f400b81630a5e0d6200bc163002e18d42ea85fb0bfe003c0c1844b2109058e0b18183a1a6339a0b1c1630306434c688418386e217ec2ff8e230896342a0b1d0d319ce058c8698cf721a617f42fd853b09fe060c28f83c5002e33fc67e8bab1c5a33aa0c1c5fd0bfe05f6687836d0692342a0b1c22d02ed005e0b185fd0bfe0d241188d01002e1ef411883711a09005e1188d0304620dbc6828e250ba6179c950801682ef17ec19f4163846208cc6704125824a161c2bb8cc6829332dc6558cb8824b0efc65f411d83e603b2073c57901cd042e17483e881cf1d3446d40b58a561b6426c800c8023012400880b501ce18ac3bc873900f2497c4ea40e7809201e44e440b5809201e44e880790a6a01244eb801101ce012403c89d50a02274a008c62300f2012400880b481ff08a40c1401180f2012400840e78a56012403c89d1009201e439389c8816b0e7471b899c80ff0aec88d404980fe012415080b500f2029c52c40b582ee022688282470ad6022413181fd1ffe0a7c04580b48113022408540b582e205b4109407f80fe38dc053807914a202cc52c407f814e18ac3c087330efe196c3bc871b009201e402080b5251e0df40b2807f21962e2421c83e1169901fe03c80450c561de438280791d4601fc5a8922b058a404a05ac0b50092039c1f740b580f20124897407fa4ae2df2024c0b5009201fc0bb91d7224e19da05ac07f0092085203fc11d00fe01e4059ca531b22293a03fc07f02ee46f403c8a5880ff4a3c92d8473049e18ac3bc87050e36059403f8a7b15162344534407f88a6116a024c049008202cc03f859b253601048b08535052e20a48d187fd25da4af4585813481670bfc0bb407f8a6a012403c812525a901260248041049e03b410d80fe8093012c053807913a1010605981630092010403c807f0c3a186c30080b500f22964470877514ce28e42748f7e816b0b1c52c8e6f14b5012602480b2808302cc02080498ad21ea2020c6170082093c30d80b3203e159c2f685930aba202430e8d0d200a01241f5800d00fe43bc1a4835d1eb241047e985030e0638fc0a4876d15e9012630b8041049e0fac30d800d00fe18743008048816718740bb80b30c2e186c00680b50082093c1f5807f0c0243bc0a4817d14360acc161886716210526597814918c905f61278177068214b484487031c7e0cc20bbc079003102ce020853500fe093c30b861d0c3600341f580b319a62cfc63b84cf1c7e1c0c4688c008167185c0599127158d02ce30b8041049e0fac30d800d0c3a18040bb8577099e093c0be82b30ed21d3c7ad924b047207bc36c82a7016505f68938a4a82ef093c57184cf05661da43a78bdf249502ce64a835d093d01fe30b807f01662a1a08ec07914a102ce8938041049e185c30e861b0c0201fc00683eb160630c426382b30ede1da4390874f0166058c61f8c1b177a08ec73890108167185c543807f8c3a01e427240418082187403c84e5008201e430e82a101662e24020861d054202cc03c86010c521de438d8705023a01fc327411d8082187415080b3023a312c68389fc823b010430e82a1016618043148779114601e45a640b3814e010203fcb4d16de11d49309002808301fc30b861b001a18740208b0316222bd40598a3f167d010630b8041023a32cc5f28c5b0076186c51f800c823b02cc03f404180fe0104059c5e50a12079a054c01f061d010605482b300fe185c30d800d016601040f38d0702c602d48268e311445010630b807f177a079c30b861b001a310c08e8041187d058e2f891ac808321ec0208b66823b15dc3b38a8716ce06cc94e40b38c36185c08e8bbd18860f842f680b303ce01fa059c0b30a861114747843a823b02a4159807f0c2e186c30085ed07f604740f380b30dca003422283ed0532150c7f28e1f0359047603f85ed065e02cc0f340a980fe185c6838a0480ff185c30d800d0c3a18042f683eb00fe316c6098c51179a0cec024841f083231cc38485690a6a1bec32d8b1b18ed01fe30b861b001a1874300807f16062ca458e8af508ea133203fc6170c36003408e807f01520ce45ec40a98c2e186c006807f098e02a408e407f823a185c1f5807f183630c45de84750c2e186c00686011d1e09148338ddf06f61c4c61f88250e5e1afc621407f823a185c30d800d00fe2f641ee893c80ff0474159861707d6186c00686010bda11d403f816302ee164c2b3855d06f609120bbc8c71736010455c4163851202d48b1407f8c2e047423a82b30c360034300807f1bea133c5fe81ad237501fe08e85690c2e186c00684451f0a01fa08ec61707d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd241d240bd8c2e053c12e80bd0c92093c249843283ef110c02241f1888607b629b834883cf12cc402419391fe23ec47a8d3511e502f605e86170a7214c402c85e0829f14e40a784430a6e064c03e834903cb0e940eec53115bd06c6011913d0749064e25980f10b860fc20a7c1f7100a124c248814f017a024402f90250c2e14c411a83f10bbe06f202fd02505da017a0a7d17b0ffa03c426141398326135202fc6170c92185c09c913100be07241d19025044608b411885390a6e093c248822b029e0974179834905ca17dc215414f8f8615cc12587fc8273185c0eb8138827b23dc20081e48273017c02b90250a62150c1d181cf01f608b411a8d81058a06c202fd0250a6e130c29882350c2e14e41278049094a2f4c1f880bd01e2079c82b85af2506063c29b8617204a38cc0a787c31aca0d242988543046a08c4197805f03ba0ac40f6813d121a244c48a8907080204e209ecde7027a067c79241ed80ae409411a8223045a08c429886391042379c74f813d033e3bfc0ec83f31d31079e719814f06920cbc0eb85511c860fe40f2c8ef11ee23ec47e82b30273185490a40e381c6024452940e39396079c5b98a5303da038c56a81e5074e2de2071c1f116de079c5b984c916ea2d1c0718b6d03ca2de41278049070204e20f2c1f116de13245ba84e1168d038e0f88b6f03ce2dcc2648b7514a62d1c0f681f903ca01140fe823904062de407191e90e9a11cc8ee92068407294c0f88b6f168e07b45ba81e51fd201120fec5c108e6431a0fccb4716ea0f840f88b6f16e613240f68049222a14c426d41f194a615c489881ed83da2dda0f7c74b0e72132487e925c83db029c5b781e716e64bec31541e780b2294a0f2c4090b6e0adc44682950d563d74467842708860fb419e83df12ad04161278048802f005c08241dd802e07720ebc0170731042600b810883a3005c21b41cd802e0ca20e3c01724b106fe00b88b8836b005c28941af802e456a088c0170221060e00b81ec82bf005c89540e9802e0c8a072c0170bf101ee053800080f3005c31b404ba45215bc84c4001800201e400b8f03009600648c386250ef21ce437b8a4f067a13cc92c8a5f105e0f7c10681be80f3000452c80170002461c00c4003802e0c140f24001800601ec000807901a61de4382891314fe4a54547407b8002000c03c862300f6012455d83b9122640243bb870f0b8e2a3a03dc001000601e403d80d30f021ccc4d48aa90d5610fc53640d3a0c64ad203dc409000601ec076841d095901ee20483870706072c13d400380f6000c03c8001144a000483187810e6628444f08dbd08f227f2001c07b0c4601e40008003166232945f8860907ba18a482187790e0a11cc5f8898d02be30cc226928b0581000e048807b000201e483187810e66000c6508bed207e36f2001c07b20c60004069817700062f7442a80e48007013c83187810e661dfc32d86031e3a490c0df85750b0616140c190d50d7e49fc074804908e606cc3d280031179060e64f8efd193903a635f927f01d2066422041778f82252c2ce897a80f71a1c0008079144a016400b8001143e418c3bf865b13c2210c2848a20809306d403d80491706024452a404980f601241ef8b48809301ec5be80491706005c92c8176809301ec5be807b0092060c2988b7e830701241d0832500f606dc5b5407b80924b4c03d4171a3260fb203dc17700f606bc024817105b6060c0e38b151892050c0e683df05aa32020e6c17100920bbc16a832c838f0c940b88499030601241ee81c7039a11e417782d507da3eda0e6c0490a6e312a0e3c18307ba0c94024833d038e14c416a84db0b1a313a0e3c18300920c940b8849900f611e419c81c70a622c620e3c17700f606bc02482db122d06be4b1818302e225c4024853112ea0ce429b897282e305c4024817705de4bac487417182ee012417792eb03061cc477b81cb00f605c402b82db0886019427d91f9067629ea0c1c04902ee060c0e590d8830701240c1844700ad060e024817700f60b6c8c98ae917a2251c5e083ed02860eec1778eb480f701240b98049035e2dfc29c8b8316d6071c03d853703062df20e3c049107a14dc27641c587f60c6c94a41b58a6e01220d7c5310091024600b850881033ebc6988364809306d4048817701020c940248417035d06d600b8091036a071400c88b90101071615a80910c561de43a581c51b7206d45bf852f0101071600b8081036a22e45c040818122029c04881b5010218ac3bc873916fa2e045538b48835f06d452a4081836a06bc0e28a55038e06d441e8639010202420e3c1b51c6e29520e2c177064a06d40448a54835f07cc0e28091035e06d441e8b7d0bb6391408f8b7f14aa13740f880950ad607f412390b9063e0c420e2c09100220c9430181af036a2df402291fd06862d220dac1af02ee02440da92311136455c00a41b5812207140da8d1b000106d60488079064a071c8318777201a06d40e2829d035e05dc6438c891d8241ac16041c7802e461c0e2c1af012206ec54e41b58122459c00081af036a322458b889500f20c940e2852f191507168318777201a1dfc32d8603230639f47e88a7105fa0bec24441b582ee167c0489167000206bc54e40e58c06418c3bb900d08f61e0439983e306561b540df84b10b0a11f40728440835f) (ReplayFast.packedGroup 6 0x2ef20f2c00114e907760008bcc83b700045aa41bb800230020d2c00117c9067e00089e88327000450c417b800228c20bbc001175105ce0008ae282df0004543416780022b2a0afc0011561053e0008a6082930004567414780022042097c001196504960008bae8247000466c411d80023012088c00118f5042e0008cb4821300045a140df8002311a069c001149502e60008a348167000454b40ab80022812053c001138501ee00089f6809f000462140158002013c024807b002a335c0538687195e227c5fe83dd1a6630fc8c983ed093211347fa404f800228b4000807b002a335c343837d195e2cec027809d234a04bc0418c3f1ef631ca027c00100f6237c02780df111a090c208404f800201ec0ba91ef012200541d786f308e62c1c6698687195e335c13982f5009e0fdc2f88bfd06120f8446b800d04460b5a053c001145901ee0008ac6802b0004516801500022b1c3438ba8807747bc3fe4015800201dc0e08ba88003000405c8015014e274200ccab70091005e0928148802310240244001800201ec71b8110800301ec1be80110a6a004400080b9002a105c52c4011814e012403d8cf100f618ac3bc80b9002a0ad452c8b6f0156100438d903108be2e2410a8bf10702330a000c0a7002a005c49c8011002e00544e88603007634ac024801700020a540ba928f003100ee00b801516bd004600b8011002a2e7200bc01501660474315801702ee262200bc03b0c5604743bc874b0216005400080111c6e0df415a9167021230b400b8db9185500ee08e810b002a00440698779007626240848c2e8077005400880b301a61e043998779023a042c01d8109024500ee00a80110166034c3c08733186600ec5da86bf08f2302a084c7050002049c20d922b07f20424024411d914e01ea085c015016604cc9348623021601ea059c0010d0e02cc00a89ee816702cc301801524d2047416340b3802a00445124001800246f40a38603000214d4831877f0eee196c80680b914be29743fc80b2828f004408881471366298c2b68a4c828f0b2403d4111a37a000205cc2dd00f50006000801505ba296200bc0150d0e01246638cc30c561de438d928f002e05946198fdf17e102ce73591831cfa057c7e8401589ce02e42bd80151c6e18ac3bc873901662a9c6fc861f173d02ce0dd80b281cf236402440b3822202cc00c862b056a1de43bd874b028e1324073908b16ad051e5a880b3802a15ac84c80b2822302cc00a841703762d4a059c0b30173139c00040b3829e044431580b3028e33943bd82b516a22d4c07380b8828f346c00a40b9802202e4059c0b30222051c5dd415f84da0694244414780222efc315877b002a0ad40738e37177102ce08880110c56051c15a80b3188a0df402480ab182102ce0a3815f029e0ad4008862b0ef21d2c38d87390166059c43e8c41099249741c09227009a0cdc11c81db05f2101c6c34167856a18ac3bf865b0ef207bc0558c0e816702cc0a7ce370029051e0dd89c88223024400a40b999ca2d5a059c62b0ef241441a0873924661abc82840a588d2012200ac1bb0029012e0a38048802b00540598a50802b00542738001133a02940258049022201e42c4892d0172154c93e4015802a2674529814f02bf0df4024414f94ae462c00a411194c6418c2738a5301560ad400040ed967e2cec2698af4817b2ae405e811101da2a7c632814f19462e6c66484e315fe1c8438d87950e5a37642ba84ae829f053c5cd411198ca2e6c16e8b2f056602f4088814f8d0e288a088c0490ad6091c0768cc90c1a328c08885750ac20dec38a84c50c8904462008dd910061e3c0b2871b043a16a2076cb9b03822ae205eca2317362ae43438ca3012203b43ae80bc81db03b4084c175235e223414a91ef160e09cc35a40ed8d0e328c463841702ea46bc8f780bd160e43fc8f640c9a556012204ac38b012902f66628bef07c2332414a8cc104c23192027c17507220bda00bc017009e05cc5ce8173017a01242698b4c817b05cc1be89d0802f005c05e81731711005e30e928f02ca0324651827d20ae20141f78463002d032631587790e3614441be8a10817b0ad40278ca3194a18ac2bc80c90ef21ddc160874b201a476c550404f809e33246338bf10c56181c1f0877f2086196c16085bb251e0df42048cab02f603b41828108809f15e40278bef18ca0f84340404f8af2443c5e283e1009d01b621284d080cb3e8c7ce84551dc9017e02f815f00ca053c0f24065900a1244249916f00ca0a04036406583ba017c318807d02be2014248814f088602f412786170a6e14c4112806502ce142c87081331a6249cc860838f022207dc70584c505c6299c0e28a3882cf244c485890d122a416436f406580be201425a8443017a0194959415f83e2017a0a7c1e700bf017c81280bd029e14e429882ed157e292454a81671231053e0a7857520ad053e2db814f204a129411881dd037a411c0b7850718f2067c6ba414f846a409205ec0bd029e08b4812414f817a08bc05e81ff088602f40a784b902be445c099824f0966208c1e480490c6217241f880fd24b63ffc87c8e910325053e0ee8443029e07fc05ec0bd053e02f40fc8231204907e605e81f9092220120fcc44303f20074017916f06c20d2c1d284b307e2172c41141f985021ff42498804829f)) (q (ReplayFast.packedGroup 6 0x96042803d08ee05b40b2856b048e47d43dd837b0aea467c39087950c7a0094307800d02e60ab40634085816a021416e871b0e5a00f404884770d7e07c2042c0b502ca022c01e919f010a0dec04a8014816b00f423b809102ca07740ef903920b502161c0919f156a07e201ec091024a036405a811d007a07fc89380bd160e021400a81110212004483a80de821347bc583808504fa01246ca8cef148e09cc1e684df03164a4c17b85f104a21494111830881b302d408e9127017a036400a84c907024a3c08482b3051e044406b834481b3441405ac03d03fe05b405a824709ba031c840809b0526444205ac17502ca04740859127017a005405a800b022102d608e80df04520a2201ec11d022e05d40069127017a024409180b5007a005410a80d902a60dec14c8228822f045c00a8091007b449c05e811d0ad60034263810b03fe048c05a803d0ebe1ce42759099045100f6123814b0ad616ec6f98575051600f49164117823a449c1c0809101b314f405e800d098e048c05a821519bd032e70d81da816b048c1f0810a8153450c07140a7853e3ec203dc57703e101ae0ba827e809f38bc035821d00d61a1c0cf806b0d0e045c06c804f00f6346c05380cb00d602a489380bc815301ac04880d90d0e02a405780151a36029c26480b5228602aa05ac06b002a024406c86870106045c05480af0172346c053817b009e02d434b830f036602ac0a1815c816b13243a984870a7e08e41bd811a80f71a1c05480b9012205ec36686d10e9e01ec00a80af016a02f426484870a7e08e41bd83810237162405380a50566183c1fc85e280f71b3c38586cd0e7a1a1c02788ad00de1b9403d81f302fa02f208bc06b02361a1c0cf806b01b2045c174811b025a1a1c048847300b202a489380bd002a093405c8a710f1e1e4c32d81ee81974a5c065412d8d0e029a08dc06b1c5e087208bc06b01b243048c8821c81b308c414e806b238a087204fc40502c101ae29b82ef238a01aa04bc36d1e1a0f64759406b80ae0ea429882ef009e04cc04b8e5d014609d425984b906b2399409b8e3b1cbe0ef40cc806b06da34bc04f8233044a001c72985410011028e1b583711cbe024c697409787520d22027c04f012e086c17791912565013e0278e69012e09948e2404f849209a408f81cb03121a1c8b2809723be028c0418d371c8612cc096812703ce0f7c02740a38d0e459417780570e6212cc03e80a3242e06c204bc3a9012e14d405e81c7012e14bc08d4097823e025c06c83a9040604dc10e40e98966408c09540d9875245940e5807d03121ebc11d40978406025c08b86e6812f025c25f83a9023e020c06c842f0bde17dc00881d1221603a40a08235027103a6118906a81b30ba404b84bf023e08c4116822301d203648b286871e3503a61d48083097e047c0958421065e0f5c07485f10c4214ac0da80bd0322005473c925d014a1cfc37786fd06f223140ab865f039b06ec2bc811c8323047c1d484bf00b20642074c4bf0752020c08f915f025603a479185f522da047c29d85250b6201bc0c8cf1b22ca0872074c3a908420cbc08f80e501d2064427a80151cf202f41a6925d014a016c39b9165201a05ec055868901710506055847f017104e628281391aae05546bb4139823e0db40ad83c2812f025c1748d46812f047c1d48083025612cc04b842f0bde17dc0e68235025a04e41e1837109f104e60ad81551a9a0dac6a74097846a047c89f83a9010604ac259812d012e459402d82012131025e1d4811f010605ec05583db07ca025c09c8157028235c41ae822d0446359c1188d6908b232f209ccd4106de3a5204bc3a9010602ac0ad81551a9e0d74006852b0752047c04180ab06ba05540ad80971a2a05ec1ef83db045a088c4fa8d4301b208c46a28d51017232f409c8e350b72200c1c9412b8862130c25e901d0255080e11583a90396080c10e422b83960362101c1cb075205ec08f80ab0172067c1d488ad002a120c1ef8011224e10bc05e832f0cf9046e1d4822b0752046c29d40d98752036405e811ba24e087206cc3a905ba029c00f817b015608741d48203020a0a74456830f033e005406c84c902360032150ceb502aa3c3a14fcfb708aa3ba2066c805217e0914066916a849b09340f84299802209f214bc01108550936343817a804f009c1268295848615ca0d5c1ab22d50a3e106810b08ea0442144c3fd0b1d0a1622884a285031144209404988d6012213fc46d009109f6237804884f711c4024417982f20122133c38d0091098e245804884c3123c024425d892e0122127c495009105d60ba80488497103c02441eb8c1a191205ac537016907a60f481ea848b007c2f040c7a29a031a036c32100d904fe872813e8457024429a821d038e02f20efc1bb023a11e46ec8403045615d477e8014803f14e400f8091029d007e00f90ec82ef173c03c414b857a077a005c015067a052c005804881db1aac0244015802a05da000c00101d902f600080bc835b00040d640b5800202d211dc001087902be00080ae8107000404140d78002035a006c001001908ae000865484530004157421d800226c210dc0011bd10856000869e8427000413f420d8002149a102c00113b1080e00087f083ff000447541fd800231da0fcc00118b507de0008b9083e300045d641e78002) (ReplayFast.packedGroup 6 0xcec1a08bf081b3150c1ac9204813b0d0454140578c16183426d404f8a6e0002006c00d033636a2001c00300ae013c22340999a5e0dbc72f409186f21184375403388fe11dc4fd400380020bbc8c8800100060ea404840038066000400182d5135d00ce16e800311da000402b8033084e000c1d489a700020f8c13a80992242351c935872502b635b204cc00104ea105415040338002015c01982330c620c2a019c001075214e41f68001013214c402b863100060ea440b836706ca033c81a8033029a04dc2be40998002015c318853100060a1c29c836507523772001c00100ae18c40018233061502167d28fb906d63eba001c0010a720ea41f6800280cb0214032400380020ea402b80030c6214c429c8731013203b440b8365114a0c3440b903302fe02540504099a0423f0a043c17504f9000e0009131000214e400084f70a62150c02b862d0c62109c769832f07521cc416e801b25ea352c001830b053a4b1c4138907010e25ec4c4898712ce0d1c4c6408792322454043891c8007000402b8631084e0b7497a873100360ea407784f70a62150c316842101be3a4406c82270132345c6978da101ba0ec4082809d2322000a082c0010202015c318830b043e405c0048013034209dc166835508ad03be2e683ec81bf00046a480df1d620db41b88eb31d6a14c41ac40df9a9203660008057084e14c42a1809b0122089a06bc365102d034e0ba82f48197150c1ac8f8f06e23e4a05ac0b519d2261205ac47f0169031e26d8b2308f22cda05ecd9f1f463ac470386911f4902e60bf81d2810b10341b68084816b11dc4b240b38a620002057c539000102460ce800080f714c41b2402580020ea42218025085206f40089147044201da012d127004a00041d4805f0886451c0eb829700ee4b2488686b7211e0a1203bc00100be130c9508018804b000422185ef0aa100561ae847f0a090036732914119c5002e00880a480030054012800d00ee002c0578001048e16dc14e807b2221002e0068091001502be02780148123024410e400b802a002c0bd4015802a0812055c36f06e239fc89f8e7680ef00940e08076815345ac18c86568143108c0bf80a7014902766bc8e9d02ae391a04dc36f1efa397a04cc9f500b60604969827d069a195c18e808c812b01941b8840c811b029c044c40d06de02167d68ee708aa3e9a041c4db08fe4b7a000c001012202bc05c819301560f8c340407b848e1eec8fa83cf05ee15ac046807b010605e405080232309020e12387bb23ea0f3c2b580c701dd01ee12382f3057a0bdc8fa80bb01324ac41338ef480ef000410240419f1e0db47c8403d9b3a00f41b8836f019e3e3c1b18f90807b3c246ce869d02b6447c72d403ba4e210a201bcf9f1b4a0db47d44025801a087200cc4bd17a60a12006c001029e002e7178079001a002c00080770ace15a40f28213017a05bc0af80b308ea06e2006c00b000205bc0af807700f206fc2b4816703ca084c05e8343016636b43aa870506f61cb4329806a8017000403b800b237a02f2005c001028e01dc005808300320094006400b82ea00440c6800a804b131c000801505ba034c159815f03c202ca00cc00100ee005416e808302be464c10980d3028e096c0a48019001611dc11e80b2801705d4005807f24363d8200cc01902ea00440c640198002005403b825b02920b74041815f2326084c0698477003206341fc8fbf016500660af80d30106059452280b2802b00040a7400b8496099c13e40018002002c947817502ca187415a813f224e02f400a84c90032496a005c00103823c8401282410016094401e803708e600540009127017a00ec0ba824f06e900f6012800b04a6000484c8040806f1924000400b802a00048938037001600f40ba82f50be2191a01ec01f007a193430d807b001900f605e8473007713240b981db01c60acc1c086150689002e89380bd002a132401282390a8e1d3429e800102e6076c071914322e604141fd81f70016011201bd127017a00542648575007600dc0ba403ba24e02f400a80250aea0904790853d00020bd42f88649048a00ec12e80790b4e095c12a818b01e60bc428d403b899200de0b980a903b5009689380bd002a132400082f705e605940ba85f10c92006632384730aea032a00ac00101120052000c01902ea0004343803700021a1c00c817502ca449c05e802505e60ac415a80d70076016400a403b89921d1438e901103b5009600c817502ca024489380bd0472091c00a84c9004a1d443a787210f2640440ee811d0d1206ea00cc0010d0e024489380bd00320bdc94782f50472091c1588015099200943a680d70e8a00de20080e2804b151c91381cc80330004790801903160bdc17a82410bee468c131804880330004790809d0136006413182610075006600c8049049600da000c00102ea01e417b82f504ae17dc0c5827d00920f348894001800244140488015004a000401e9127017a132404a82b105e9009601e8001004a005404281a5090607e2042c015224e02f426484d303ba134c2db84010c1a077c3c7874b0ed61be41994025a20a000601e81650122000409781a5004a00542b58247035a200c0fc4025841a05a2000c09102ca00f489380bd010a009400a84c9002a0004159809509a615e440181dc812b06ec1c081eb03f9))) (q (q (ReplayFast.packedGroup 6 0x2cc057811900fe0fc41e38d28814b01dc1128055004603dc0598359015e0fc41e491b080ff11cc25e407781c601dc02a8027009e02cc0c68115024604e40db812c80ef015401180b3015e046c1ac8b8d01c501ae1f6802280c3046c1f1816680ab02cc030854307ae02bc0c68fab246a0154117822504f2153c391406187ae009c059818d1f423c441b58fab06ce45141e98fbb0982412c253810a804f05cc013402d9f36006c6d04027805a034405981a5004e086400480cf02a204342f883ad1f2a3adc8aa827703420bd403081811cc6383c7f38da7046608bc1704061817e068c17a405380c21154776402d816602bc0c6836700ee01fc05281b90376444c02981a902e600b410c91551f7646c40634053837604fc02780b3031a051c07c819100a606f405081730432441c24d9121046e473c83f80b500d5029603b818d021a17c406480a509760a1406940c9834e0bd2052c0b306ce01fc03b804f028203cc69e407f80ee02cc1b3804f015e063403f8f21014a01cc889912101da008c72a80c905ea17dc214842b01ea42c404640c9834e05fc0c891ce814b06340ce8105211e0a142f880d280ff01dc09f819d020a083c3454077815e443201dcb33001100d68199145014900c61da8ff2805b3f340de822f044a082c0de8235044a02bc03882788043014c05f80bb006a00c401080b306d2032401680af00f215a403f803b069a4ac403b8171037900b6057804f006a00b401081110ae601e2064c035004200b477a80c903c60bca064c035005a008408880fb00a600c40f48197046e05bc0c18135050203240bd40fb82ee03f405f803501660da405d802d04620a4c0c681b101fd02867538ff480a703ec07980bf006a00841b081bd009e0d32013c04f015e00d40168021004e01e201fc023045a013c05780a1037a15d401f805300c7044c05984bb0986423c2a783d5050a068c13e4053804637347b38fef1da23cfc7f283b7046202cc7c581b904d6113c794403f837a008c197805f016608c40318dcd1ece3fbc7c58ed11e7e3f9413583b701c200fc02982bf02a60514356415389b6054c4b34063804608c402f80ef1b9a3d9c7f78f8b1da23cfc7f283b701c200fc02982bf125205144b54053807e3d9c0ec826b01423fbc7688fe502b20c5c1db8f2900c6014c77741cb9b9a02c470b41c7808a0d0419d814c82630da41b1840b085103367fa813101050006066800080bf017c00041c189da0002001c003055506fe12f80008377000c89d41b980060e5a0dac003168d06ce26580008363000c15440f9800603e20d6cadf000106ae00184fc834b000c96441a3800646ca0cfd1e1000106763c380008337255c0004193a2ee00020c8c00324dd063681280008313000c66e4187800629620c2c00314c505f6411800082f7000c4ce4179900a00020b9d263000105be317800082d31864000416780062e2a0b0c00313a5057e0018b9e81c7000c071415d80062d2a0adc003169d053e0018b52829b000c5a6414b80062e620a4c0031711051e00181d48283000c0e7413f8006074a09dc003125d04e60018938826f000c49f412f800624da096c003128504960018ba68247000c49d411d80062e5208dc003174104660018adc822f000c570410f8c620002086c6330001041e0018a5a8207000c52f410180062b62075c003171d03960018ae481ab000c5ce40b980062e92053c4430001028613a800080f7000c84d404580060112033c003111d014e00180b880a33f1c7c58f671d1237347b88ed080873e2c79f8f671b9a3b44103815705d63a240c28e168077004401d8296806f005c1a0855680473ed4000803703da000401b802300863e7a024c1ed0001010e29b809e806f000c05980371f52008c40f8003004624ca01bc0012066110c011914515be22247db4023804601241138fb5008640cc2918036808700040218f0f0092008c1138fb500a2110c25a83e7014e09fa028c00300863c3c0248023044e3ed422381d319ba108c050817f035609f2024c0030002010c78781a90f5e0534890802b02320ae430c80e51f6a012422181d307820eaa024c0010c320ae407280431e1e008c22384b50092029c819803709ea441a021c0231b4a056c96c8fb51cc20a44086881721ba40cc3d79141014e033c0258d3106c1008e000802300860a8473080511f6a014c22192730266043c07540538002008c02182a11cc201448a88f7700fa38343c280d51d6a3ed422384271f3e011c2988225045e024c0048f311f5207645d5826b05d60c541ad813b0411010e00080671f6a014c73087af1dd2040c011807d088e49ac706818700be0b2429c804311ca0a0c2988225045e024c94c80091e623ea41ab83350c7d019e0008fb5088645bc93585370755014e8a080bb0f09008e01182c921ce01f411282331e623834004828d1eed008e00080f300a64484873878500fa1c8c00d8eb51e62398401180391f3e019c0808fb5096a3edc0d1810700f63ea2083c315077a089411980091eee38140ec826b0939014e079805300721c8a029c053044a0022029c00324f63ad47c98cdd01e644ec4168ee9020e44a47cf811700a63cc208bc2cd066a0c4c18a83611f51044677a824305e5042e0018b928213150c24241058b5a0002077c2ed0001000e001800081bf) (ReplayFast.packedGroup 6 0x8c11685cd221a141c1d6801b0009009e6cb8d7d1b5e362468e8de51aa100160138029000a11547678f891eca38547e2803101b61dc2002cedd1de23b8c76c80051bf900a67a18ed71f1a3f2c70c8de51ed5009e0298fe0804717440d7807b04a60bda00bc003003608c400b401b8446000a00bc0af000642c4212855117d60b94116858b002e36cc00d8d2100460dbc0df8fed1e7a3f8413690cf16f5008e6d98d4b003b35546cd8dd50342119a00dc0430395005e5f582e52162047c059803f002e06ec0c485af06fe048200bc05f00c500567c38ead1f19004e23b90928013017c004400d81de000a005c003021e06f2001c04f0005002605481788007002c1a480090382000a004c00b001a017c00f802701160074017808f016e03141fa804f03f60d3c0c9801506c20022005c0170026009c045802f011e03140c9916f00160d840324017801a017c001804f00e5004e006805f006900360578003001a06cc059804f0026005c1a48023003634c41b2802900560d047cd91e714dd00ae014804f029900a602780170046004c0598187139e041a011c0170006003402781b3002602cc0118029030a040c0c3810707be1632014c0171212049c0094023824e027a00dc00d0006013c0d98349002602cc72e834106763f3c06f80a317da15fc011829b1ccd005e00680b300b201c400d8013009e037c014801725521cfc385802b1b5a3022015cbf9180615dc5ff401b8026003402780b300b201c400d8341005200ac01984c70b0e15fc3708c708067136c1fd854d02bd00ae02a857f17e500a600181b306923e9200dc00d000602cc02c80710026013c0d9801706923e9404f833b024e2fa45e28e6706ba0202009c003001a06cc022400d81660032007c3410121003605783ed00460034273800302d207d400780730026022c00e802b005e023c8b7928501110056001916f00e50036027800d0f8a01cc001400d800600344658072801b0034001816903ea003c0098073003a00ac01780b70182030c062916f110e4a1485981470029004e01384470006012c0458072801f000c3b28072801b000c45d80728013023413d4003a272000a003c3e307ba053a001c04f01c6003c00980af000602cc02b8009000e0184824811c800f11e41a3835d000e052a004c167231e0522003c3411a45000e02280af0006004c059800f000e038c0918137025e0d7416940078272000e01380130166003c003818906ce000c00485812162205a004c023004e06241b3863900ce026c05781b9001201f4894807f0052438a004d2af1d5e18ec6d54003801e000a003c0130c72003c00680090f9240740738657000e3c4c23f80e2800f003400487c9002618e4007901d01ce195c03e80071d72063c0194007802618e4007800d001240743e480e70cae02cc04981551cca08940b180070076020a004c02301660034049807d002618e40578225046608bc0048e05007a010402480471e023c2c6ff8ef3003600142a78f14809301f47588df71d523a7400d80050a9e3aea023c0230762024c03e8155008e3dcc7038e5d1e5a00143c2854f0109011e0ca80270126109c00d8e531c8e001c2a78b3309a901060138eb31f363c3421381551cbd00f6034836b1d663c347048f751e5e06541cf804704d637c41ed878c801b009c00980b31d2216048fc800d0046205c1b89145240636a46d5863b00790036057802701660d647488581002618e40078f8321be16fc8b480410d3618ec0064035888e009a009c0e3006a04b400f800f002500de7fd9171259500d600780350202039400f811707c601aa01ac0b3001e009c0a18035003e111c0d68eb306ba0184011817102c100d60a180b90216035415984c703c20714022801106ba00d4759401387da3954011400f8166004c007809301963672007c027014e003c01b80131f224a641ae80e2806f004c01380a7001e04cc72d4013804e029c0078133035638740038d2f01b2009c053800f035604cc70e80071cbe026401184b3012a3992003c07d000e08bc11982251c8e394c6f28008801f009c05380490166003c0098359228a12fa009c0af009e003c05980270026029c40b83d7096600dc748809f00e900de01380b30026003c02780af102e12cc1eb80a7094a42f403a807719c600dc02c805d0bb2013404b8da11a92025621a80e2806f009c053805f00e200dc34d4077804e029c04f407580be47e47588f9b1f4610d4108802d89b6259c2c6896a801f004c0598027014e12e40078d3101ad003e00780270026029c0278eaf013e3e3a007c0270972008c25a8013001e060440b9033012a09fa007c0270972008c25a80130166013c40b9033001e0d940b58e0b064e00240da814d006a09dc03b837101b23ac40ab80bc8027009c059809300fa029c009802d0b6612e403f8022805b009c05380488027009c03e80a7002644a42d94013804e02cc049807d014e16cc25c84b521ce07248588023002600a61b58eb31c123eb40d080dd0f7e0ecc112866d00520022009c0751d623974796802d014a136c1ab822500260022052ceb11f4610d4016407f9f1e0dac7c84077804e029c02f8d9f1b5211fc2f440418082367202acbfb1806161c5fa402782e602bc02a802307da015401180af254205440528077044a015401180f7004e)) (q (ReplayFast.packedGroup 5 0x40028003015e131c022826f029d001600180af026d000e011802b000602bc00b84ff000a18e401880090002013c1a4809f1f0236ec79c8fdd1ac201c4331853d219a08fc7b7867907920f4c0054009801200040278349000a00c431c8023005602bc00b84ff024e02740e38fdd030e01bc0384005815e005c0028001009e035402f814907c60d241f681c71fa90016000804506824b2c39f870b25820d04965873f0e6604b4006809d000a0f8c25881290332436c007400d80be04ba004c001008900161f184a880033c8400b80b3021202bc0018009000a000401781d707da002a000c0050012005c0598109009e000c017817100162fac036800d010e426432b80a9000205b40cf400d8006005c0598109000a05c40058009009e2fac08f800d25ee006c05780ed000e00fc0be80cc800b002400b8023003602bc02780050852004484c82d10ca2082c14a4011802e000c05981090049001600b80b30212002400880af000a00cc5e983f08023017c00b802f017602fc1388285002210a4002803303ae03c40ba818a8013000c00b8297002a02ec05f80211406002402f828504e1002600b8297017e10ac20591850862016c05d80b30212003497b8023003600ac057800322d60fb405080190012004c028804107363482004c02f0011006605783ed0006005c72a81ca802b005c215840b0bee10c4027803d002a0bd41a6816d00b6051c0c74015807a005c215840b0bee10c419782970166042400692f70046006c01580af009e000c02f801d003212f40ce83d707e20bd41a683ad030200e40138035002a0ffc13680e1095612040144027805a25ba00cc05f002e10ac2fb82970166042400692f70046006c01580af0006354c17a8019030211948118d2101623734013839b0275007602f803d002e10ac2fb8297001a4bdc00180b30212352c00d802b0256070c17a8165030200dc25d828507aa3664028801d06de00ea020c0171d0a009a01bc05f002e0a5c00692f70046006c01580af07ae03a401b80e3002e11fc0144037802e10c419780b3009e01045e78bf9006e2fc2020c01708560fe4218832f052e02cc027804100860b7c0c2404398ea330c01b8ccc80830964462403d802e02cc0848003007a0096012817a807b005c00692f7000604fc7218431052e02cc027832f0279001e003815d07be03aa01dc217015500d605380b3096e1c7c85483c5026100ce05384c28063161c2bf8575015e04943dd81028027004c8ba4003846a000a017c16f000500ae1188002804708b40014017821e000a002cf23000610942c580b305ca2fac2a8817f04fa005c1eb80ad00f2) (q (ReplayFast.packedGroup 1 0xf7c01580230cfa057c03781068013000c05780b30235001e000801f008a017c00283410692001c1f6819a800b000c059811c8007000c057804f0296) (ReplayFast.packedGroup 0 0x2780b300020014022800700120d04001815b0172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30237 : (runProg 6 (evenMask 217) (s30237,get4 s30237 0) p30237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h64 h76 h84 h90 h93 h95 h100 h102 h107 h110 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4215 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R Z5025 u14 14) u107 107),Z909,Z909⟩,⟨(R u57 Z2095 57),(R Z5750 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6938,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5272 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2414,Z5820,Z2414,Z2414⟩,⟨Z3388,Z7155,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u14 14) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5470,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2625,(R Z6538 u28 28),Z2625,Z2625⟩,⟨Z3696,(R Z7434 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z680,(R Z4886 u76 76),Z680,Z680⟩,⟨Z1879,(R Z5628 u32 32),Z1879,Z1879⟩,⟨Z2832,(R Z6802 u44 44),Z2832,Z2832⟩,⟨Z3863,(R Z7708 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4342,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z5044 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨(R Z3069 u107 107),Z7045,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z295 u102 102),Z4643,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1221 84),(R Z5288 u22 22),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2452 u107 107),Z5840,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4804 u76 76) u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z6727 u44 44),Z2652,Z2652⟩,⟨Z3739,Z7467,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4927 u14 14) u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5644 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2864,(R Z6841 u28 28),Z2864,Z2864⟩,⟨(R Z3939 u107 107),(R (R Z7744 u28 28) u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4447 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1051 93),(R Z5215 u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2215,Z5785,Z2215,Z2215⟩,⟨(R (R Z3234 u61 61) u64 64),Z7077,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4683,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5305 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2505 u128 128),Z5858,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3545,Z7267,Z3545,Z3545⟩⟩,⟨⟨Z500,(R (R Z4836 u32 32) u76 76),Z500,Z500⟩,⟨(R u36 Z1726 36),Z5507,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2735,Z6749,Z2735,Z2735⟩,⟨Z3784,Z7558,Z3784,Z3784⟩⟩,⟨⟨Z787,(R Z4962 u14 14),Z787,Z787⟩,⟨(R u7 Z1997 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6863,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4025 u76 76),(R (R Z7772 u44 44) u95 95),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4549 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R (R Z5245 u22 22) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2321 u61 61),(R Z5803 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u95 95),(R Z5440 u32 32),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2548 121),(R Z5990 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7338,Z3620,Z3620⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4867 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5612 u32 32),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2769 u125 125),Z6772,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3828,Z7613,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5006 u14 14) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2044,(R Z5734 u102 102),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4089 u14 14),(R Z7819 u44 44),(R Z4089 u14 14),(R Z4089 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4235 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R Z5032 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2115 121),(R Z5754 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u95 95),(R Z5276 u22 22),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2426,Z5824,Z2426,Z2426⟩,⟨Z3422,(R Z7163 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5475 u107 107),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2633,Z6602,Z2633,Z2633⟩,⟨Z3712,(R (R Z7444 u28 28) u95 95),Z3712,Z3712⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4891 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1909,(R Z5632 u32 32),Z1909,Z1909⟩,⟨Z2839,Z6812,Z2839,Z2839⟩,⟨Z3875,(R Z7719 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4355,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5049 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z2183 u110 110),Z5773,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7050,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4655,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1225 84),(R Z5292 u22 22),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5845,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3491,(R Z7238 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z460 26),(R Z4810 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),Z6734,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3757,(R Z7479 u44 44),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4931 u14 14) u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5648 u32 32),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2869,(R Z6845 u28 28),Z2869,Z2869⟩,⟨Z3955,(R Z7749 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4462 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1060 93),(R Z5219 u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5789 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7090,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4691,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5309 u22 22),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z5862,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7274 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z515,(R (R Z4852 u76 76) u102 102),Z515,Z515⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5600 u32 32) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,(R (R Z7588 u28 28) u95 95),Z3801,Z3801⟩⟩,⟨⟨Z799,(R (R Z4981 u14 14) u32 32),Z799,Z799⟩,⟨(R u71 Z2013 71),(R (R Z5721 u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2910 116),Z6868,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4038 u76 76),(R Z7790 u95 95),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4557,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5260 u22 22) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5807 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R Z7139 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),Z4731,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1425 84),(R Z5456 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2570,Z6018,Z2570,Z2570⟩,⟨Z3651,(R Z7357 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4871 u76 76) u107 107),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1817 u107 107),(R Z5616 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2803 126),Z6780,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3833,Z7626,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5010 u14 14) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,(R Z5738 u102 102),Z2064,Z2064⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4099 u14 14),Z7826,(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4248 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z5036 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2128 121),(R Z5758 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R Z4614 u107 107),Z247,Z247⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5280 u22 22) u107 107),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2435,Z5830,Z2435,Z2435⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4777 u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5479 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2638 u52 52),(R Z6674 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3718,(R (R Z7449 u28 28) u44 44),Z3718,Z3718⟩⟩,⟨⟨Z705,(R Z4896 u76 76),Z705,Z705⟩,⟨(R Z1920 u102 102),(R Z5636 u32 32),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2852,Z6822,Z2852,Z2852⟩,⟨Z3883,(R (R Z7734 u28 28) u95 95),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4365,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5054 u14 14),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2188 u110 110),Z5777,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u116 Z3117 116),Z7061,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4664,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z5296 u22 22),Z1235,Z1235⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5849,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3501,(R Z7249 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4828 u32 32) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u36 Z1713 36),Z5498,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6739 u95 95),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3761,(R Z7526 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4935 u14 14) u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1984 7),(R Z5709 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2875,(R Z6851 u95 95),Z2875,Z2875⟩,⟨(R Z3990 u76 76),(R Z7754 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4526 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5237 u22 22) u32 32),Z1105,Z1105⟩,⟨Z2295,(R Z5794 u107 107),Z2295,Z2295⟩,⟨Z3319,(R Z7103 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R (R Z5432 u32 32) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2524 57),Z5868,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,(R Z7283 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4856 u76 76) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1763 u102 102),(R (R Z5604 u32 32) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2748,Z6758,Z2748,Z2748⟩,⟨Z3808,(R Z7592 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4985 u14 14) u32 32),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2021 71),(R Z5725 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,Z6877,Z2920,Z2920⟩,⟨(R (R Z4053 u14 14) u22 22),Z7800,(R (R Z4053 u14 14) u22 22),(R (R Z4053 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4567,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5264 u22 22) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2347 u125 125),(R Z5811 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5460 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6202,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,(R Z7394 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u93 Z631 93),(R Z4876 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1831 36),(R (R Z5620 u32 32) u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2816 126),Z6786,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,Z7668,Z3840,Z3840⟩⟩,⟨⟨Z859,(R Z5016 u14 14),Z859,Z859⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5742 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),(R Z6897 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4116 u14 14),Z7834,(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4319 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5040 u14 14),Z969,Z969⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5765,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7031 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z285,Z4627,Z285,Z285⟩,⟨(R u84 Z1213 84),(R (R Z5284 u22 22) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2448 u107 107),Z5836,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3443,(R Z7198 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4781 u22 22) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),Z5483,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2645 116),Z6723,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3733,Z7461,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z714 7),(R Z4903 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R Z5640 u32 32),Z1925,Z1925⟩,⟨Z2859,Z6834,Z2859,Z2859⟩,⟨(R Z3899 u14 14),(R (R Z7740 u28 28) u95 95),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4435 u32 32) u107 107),Z35,Z35⟩,⟨Z1023,(R (R Z5211 u22 22) u102 102),Z1023,Z1023⟩,⟨(R Z2210 u44 44),Z5781,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z319 71),Z4675,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5301 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2498,Z5854,Z2498,Z2498⟩,⟨Z3517,(R Z7254 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R Z4832 u32 32) u76 76),Z493,Z493⟩,⟨Z1720,Z5503,Z1720,Z1720⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6743,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3776,(R Z7542 u44 44),Z3776,Z3776⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4957 u14 14) u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1992 7),(R Z5713 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6858,Z2888,Z2888⟩,⟨(R Z4011 u76 76),(R Z7762 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4535 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z5241 u22 22) u32 32),Z1118,Z1118⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5798 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z7124 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),Z4707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z5436 u32 32),Z1370,Z1370⟩,⟨(R u121 Z2541 121),Z5872,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7316 u44 44),Z3609,Z3609⟩⟩,⟨⟨Z551,(R Z4862 u76 76),Z551,Z551⟩,⟨(R u36 Z1770 36),(R (R Z5608 u32 32) u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2761,Z6766,Z2761,Z2761⟩,⟨Z3824,Z7605,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4989 u14 14) u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z2035 36),(R Z5730 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4077 u14 14) u102 102),Z7811,(R (R Z4077 u14 14) u102 102),(R (R Z4077 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4583,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u7 Z1148 7),(R (R Z5268 u22 22) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2407,(R Z5815 u107 107),Z2407,Z2407⟩,⟨Z3382,Z7149,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4743 u14 14) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5464 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2599 116),(R Z6410 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3674,(R Z7413 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u93 Z641 93),(R Z4882 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z5624 u32 32) u107 107),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2827,(R Z6796 u28 28),Z2827,Z2827⟩,⟨Z3859,(R (R Z7693 u28 28) u44 44),Z3859,Z3859⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5020 u14 14),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z5746 u102 102),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z6920,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4201 u22 22) u32 32),Z7847,(R (R Z4201 u22 22) u32 32),(R (R Z4201 u22 22) u32 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4223 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z5026 u14 14) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2097 57),(R Z5751 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5273 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2415,Z5821,Z2415,Z2415⟩,⟨Z3390,Z7158,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u14 14) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1578 u32 32),Z5471,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2626,(R Z6542 u28 28),Z2626,Z2626⟩,⟨Z3707,Z7436,Z3707,Z3707⟩⟩,⟨⟨Z683,(R Z4887 u76 76),Z683,Z683⟩,⟨Z1893,(R Z5629 u32 32),Z1893,Z1893⟩,⟨Z2833,(R Z6808 u28 28),Z2833,Z2833⟩,⟨Z3864,Z7709,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5045 u14 14),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2166,Z5770,Z2166,Z2166⟩,⟨Z3071,Z7046,Z3071,Z3071⟩⟩,⟨⟨(R Z296 u102 102),Z4650,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1222,(R Z5289 u22 22),Z1222,Z1222⟩,⟨(R Z2453 u107 107),Z5841,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3470,Z7220,Z3470,Z3470⟩⟩,⟨⟨(R u26 Z450 26),(R Z4806 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6731,Z2657,Z2657⟩,⟨Z3750,Z7469,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1946 u46 46),(R Z5645 u32 32),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2865,(R Z6842 u28 28),Z2865,Z2865⟩,⟨Z3947,(R Z7745 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4453 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R Z5216 u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2280,Z5786,Z2280,Z2280⟩,⟨Z3254,(R Z7078 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u26 Z1296 26),(R Z5306 u22 22),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5859,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3546,(R Z7268 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z503,(R (R Z4837 u32 32) u76 76),Z503,Z503⟩,⟨Z1729,Z5508,Z1729,Z1729⟩,⟨Z2738,Z6750,Z2738,Z2738⟩,⟨Z3786,(R Z7561 u44 44),Z3786,Z3786⟩⟩,⟨⟨Z788,(R Z4964 u14 14),Z788,Z788⟩,⟨(R u71 Z2007 71),(R (R Z5718 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6864,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4026 u76 76),(R (R Z7778 u44 44) u95 95),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4551 u102 102),Z88,Z88⟩,⟨(R Z1127 u94 94),(R (R Z5246 u22 22) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2334,(R Z5804 u107 107),Z2334,Z2334⟩,⟨Z3351,(R (R Z7133 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),Z4723,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5441 u32 32),Z1391,Z1391⟩,⟨(R u121 Z2550 121),Z6002,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,(R Z7349 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4868 u76 76) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1814 u100 100),(R Z5613 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2770 u125 125),Z6774,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3829,(R Z7614 u44 44),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5007 u14 14) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z2047 36),(R Z5735 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6890,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4093 u14 14),Z7820,(R Z4093 u14 14),(R Z4093 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4239 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u20 20),(R Z5033 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5755 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z6995 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4604 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5277 u22 22) u107 107),Z1182,Z1182⟩,⟨Z2429,Z5825,Z2429,Z2429⟩,⟨Z3424,Z7164,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4774 u22 22) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5476 u107 107),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6614 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R Z7445 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4892 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1911,(R Z5633 u32 32),Z1911,Z1911⟩,⟨Z2840,Z6813,Z2840,Z2840⟩,⟨Z3880,(R Z7723 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4356,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1010 84),(R Z5051 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2185 u110 110),Z5774,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7052,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4657,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),(R Z5293 u22 22),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5846,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3495,Z7241,Z3495,Z3495⟩⟩,⟨⟨(R Z462 u14 14),(R Z4811 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6735,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3758,(R Z7491 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4932 u14 14) u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5649 u32 32),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2872,(R Z6847 u28 28),Z2872,Z2872⟩,⟨(R (R Z3973 u14 14) u76 76),(R (R Z7750 u28 28) u44 44),(R (R Z3973 u14 14) u76 76),(R (R Z3973 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4463 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1064 93),(R Z5220 u22 22),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5790 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7097 u28 28),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4692,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R Z5310 u22 22),Z1355,Z1355⟩,⟨(R u57 Z2515 57),Z5864,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7275,Z3564,Z3564⟩⟩,⟨⟨Z519,(R (R Z4853 u76 76) u102 102),Z519,Z519⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5601 u32 32) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6755 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z800,(R (R (R Z4982 u14 14) u32 32) u107 107),Z800,Z800⟩,⟨(R u71 Z2016 71),(R (R Z5722 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2914,Z6869,Z2914,Z2914⟩,⟨(R Z4042 u76 76),(R (R Z7791 u44 44) u95 95),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4561,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5261 u22 22) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5808 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,(R Z7140 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),Z4732,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5457 u102 102),Z1427,Z1427⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6086 u44 44),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3653,(R (R Z7358 u28 28) u44 44),Z3653,Z3653⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4873 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u36 Z1819 36),(R (R Z5617 u32 32) u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2807 126),Z6782,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3835,(R Z7627 u44 44),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5011 u14 14) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2076,(R Z5739 u102 102),Z2076,Z2076⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4103 u14 14),(R Z7827 u44 44),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4249 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5037 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2131 u107 107),(R Z5759 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),(R Z7018 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4618 u107 107),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1209 84),(R (R Z5281 u22 22) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2437,Z5831,Z2437,Z2437⟩,⟨Z3434,Z7194,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4778 u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5480 u107 107),Z1659,Z1659⟩,⟨(R u116 Z2640 116),Z6713,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3719,(R Z7450 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z707 7),(R Z4897 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1921 u102 102),(R Z5637 u32 32),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2853,Z6831,Z2853,Z2853⟩,⟨Z3884,(R (R Z7736 u28 28) u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4425 u32 32) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5055 u14 14),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2204,Z5778,Z2204,Z2204⟩,⟨(R Z3120 u128 128),Z7063,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4666,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5297 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2485,Z5850,Z2485,Z2485⟩,⟨Z3503,(R Z7250 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4829 u32 32) u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u36 Z1714 36),Z5499,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2703 116),Z6740,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3762,(R (R Z7527 u28 28) u44 44),Z3762,Z3762⟩⟩,⟨⟨Z758,(R (R Z4936 u14 14) u22 22),Z758,Z758⟩,⟨(R u7 Z1986 7),(R Z5710 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2876,(R (R Z6852 u44 44) u95 95),Z2876,Z2876⟩,⟨(R (R Z3998 u32 32) u76 76),(R (R Z7755 u28 28) u44 44),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4527 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1106,Z1106⟩,⟨Z2306,(R Z5795 u107 107),Z2306,Z2306⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z333 71),Z4703,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z5433 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2525 57),Z5869,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,Z7284,Z3572,Z3572⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4857 u76 76) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5605 u32 32) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2749,Z6759,Z2749,Z2749⟩,⟨Z3809,(R (R Z7593 u28 28) u44 44),Z3809,Z3809⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4986 u14 14) u32 32),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2022 71),(R Z5726 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),(R Z6878 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4055 u14 14) u22 22),Z7802,(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4571,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5265 u22 22) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2401,(R Z5812 u107 107),Z2401,Z2401⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5461 u102 102),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6206,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,(R Z7401 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z632,(R Z4877 u76 76),Z632,Z632⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z5621 u32 32) u107 107),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2821 u102 102),Z6788,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3841,(R Z7689 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z864,(R Z5017 u14 14),Z864,Z864⟩,⟨(R Z2080 u102 102),(R Z5743 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4117 u14 14),(R Z7837 u44 44),(R Z4117 u14 14),(R Z4117 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4326 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5041 u14 14),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5766,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7042,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z287,Z4628,Z287,Z287⟩,⟨Z1217,(R Z5285 u22 22),Z1217,Z1217⟩,⟨(R Z2449 u107 107),Z5837,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7201,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4782 u22 22) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),Z5484,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2646 116),Z6724,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3735,Z7463,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4922 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z5641 u32 32),Z1928,Z1928⟩,⟨Z2860,(R Z6835 u44 44),Z2860,Z2860⟩,⟨Z3915,(R Z7741 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4439 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5212 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2212 u44 44),Z5782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,(R Z7072 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),Z4676,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5302 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5855,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3519,(R Z7256 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z496,(R (R Z4833 u32 32) u76 76),Z496,Z496⟩,⟨(R u36 Z1723 36),Z5504,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6744 u44 44),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3778,Z7547,Z3778,Z3778⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4958 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1993 7),(R Z5714 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6859 u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7763 u28 28) u44 44),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4539 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R Z5242 u22 22) u32 32),Z1121,Z1121⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5800 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,(R (R Z7128 u28 28) u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),Z4711,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5437 u32 32),Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z5958,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z557,(R Z4863 u76 76),Z557,Z557⟩,⟨(R u36 Z1771 36),(R Z5609 u32 32),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2764,(R Z6769 u28 28),Z2764,Z2764⟩,⟨Z3825,Z7607,Z3825,Z3825⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u14 14) u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z2036 36),(R Z5731 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2941 57),Z6886,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4078 u14 14) u102 102),(R Z7812 u44 44),(R (R Z4078 u14 14) u102 102),(R (R Z4078 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4584,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5269 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2409,(R Z5816 u107 107),Z2409,Z2409⟩,⟨Z3384,Z7152,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4745 u14 14) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1571,Z5466,Z1571,Z1571⟩,⟨(R u116 Z2602 116),Z6422,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3675,Z7415,Z3675,Z3675⟩⟩,⟨⟨(R u93 Z644 93),(R Z4883 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1871,(R Z5625 u32 32),Z1871,Z1871⟩,⟨Z2828,Z6798,Z2828,Z2828⟩,⟨Z3860,(R Z7698 u95 95),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5022 u14 14) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z2086 57),(R Z5747 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6926,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4227 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5027 u14 14) u107 107),Z917,Z917⟩,⟨(R u57 Z2099 57),(R Z5752 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5274 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2417,Z5822,Z2417,Z2417⟩,⟨Z3413,(R Z7159 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4750 u14 14) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1579 u29 29),Z5472,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2629,(R Z6550 u28 28),Z2629,Z2629⟩,⟨Z3708,Z7437,Z3708,Z3708⟩⟩,⟨⟨Z689,(R Z4888 u76 76),Z689,Z689⟩,⟨Z1897,(R Z5630 u32 32),Z1897,Z1897⟩,⟨Z2834,Z6810,Z2834,Z2834⟩,⟨Z3866,Z7713,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5046 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2171,Z5771,Z2171,Z2171⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7048,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4651,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1223,(R Z5290 u22 22),Z1223,Z1223⟩,⟨Z2454,Z5842,Z2454,Z2454⟩,⟨Z3471,Z7222,Z3471,Z3471⟩⟩,⟨⟨(R u26 Z454 26),(R Z4808 u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1698 65),Z5490,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6732,Z2665,Z2665⟩,⟨Z3754,(R Z7470 u44 44),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4929 u14 14) u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1947 u54 54),(R Z5646 u32 32),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2866,(R Z6843 u28 28),Z2866,Z2866⟩,⟨Z3950,(R Z7747 u28 28),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4455 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5217 u22 22),Z1056,Z1056⟩,⟨(R (R Z2289 u100 100) u107 107),Z5787,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7079,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4687,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5307 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2507,Z5860,Z2507,Z2507⟩,⟨Z3547,Z7269,Z3547,Z3547⟩⟩,⟨⟨Z512,(R (R Z4849 u76 76) u102 102),Z512,Z512⟩,⟨Z1732,(R (R Z5598 u32 32) u102 102),Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),Z6751,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,(R Z7568 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z794,(R Z4965 u14 14),Z794,Z794⟩,⟨(R u71 Z2010 71),(R (R Z5719 u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2905 116),(R Z6865 u44 44),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4028 u76 76),(R (R Z7783 u44 44) u95 95),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4552 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5258 u22 22) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2336,(R Z5805 u107 107),Z2336,Z2336⟩,⟨Z3352,(R Z7134 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z4726,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1392 u95 95),(R Z5442 u32 32),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2551 121),Z6010,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z7354 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z599,(R (R Z4869 u76 76) u107 107),Z599,Z599⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5614 u32 32),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),Z6776,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3830,(R Z7619 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5008 u14 14) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z2049 36),(R Z5736 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4095 u14 14),(R Z7823 u44 44),(R Z4095 u14 14),(R Z4095 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4243 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z5034 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5756 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z6996 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4607 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z5278 u22 22) u107 107),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2430,Z5826,Z2430,Z2430⟩,⟨Z3425,(R Z7167 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5477 u107 107),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2635 u52 52),Z6618,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R Z7446 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4893 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1914,(R Z5634 u32 32),Z1914,Z1914⟩,⟨Z2850,(R Z6814 u44 44),Z2850,Z2850⟩,⟨Z3881,(R Z7727 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5052 u14 14),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2186,Z5775,Z2186,Z2186⟩,⟨(R u116 Z3105 116),Z7057,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4659,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,(R Z5294 u22 22),Z1228,Z1228⟩,⟨(R (R Z2478 u46 46) u64 64),Z5847,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3498,(R Z7244 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z473,(R Z4812 u76 76),Z473,Z473⟩,⟨(R u65 Z1704 65),Z5496,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),Z6737,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3759,(R Z7523 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4933 u14 14) u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,(R Z5650 u32 32),Z1977,Z1977⟩,⟨Z2873,(R Z6849 u95 95),Z2873,Z2873⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7751 u28 28),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4518 u102 102) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1067 93),(R Z5221 u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5791 u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7099,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4695,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5311 u22 22),Z1358,Z1358⟩,⟨(R u57 Z2516 57),Z5865,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7278,Z3568,Z3568⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4854 u76 76) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5602 u32 32) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),Z6756,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z804,(R (R Z4983 u14 14) u32 32),Z804,Z804⟩,⟨(R u71 Z2018 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2916 116),(R Z6874 u44 44),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4043 u76 76),Z7798,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5262 u22 22) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5809 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,(R (R Z7141 u44 44) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1429 84),(R Z5458 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6138,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R Z7379 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4874 u76 76) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1822 36),(R (R Z5618 u32 32) u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2809 126),(R Z6783 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,Z7660,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z854 65),(R Z5014 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5740 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4107 u14 14),(R Z7829 u44 44),(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4251 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),(R Z5038 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2136,(R Z5760 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z7023 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4625,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1210,(R (R Z5282 u22 22) u107 107),Z1210,Z1210⟩,⟨Z2441,Z5833,Z2441,Z2441⟩,⟨Z3437,Z7195,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4779 u22 22) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5481,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z6714,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3721,(R Z7452 u28 28),Z3721,Z3721⟩⟩,⟨⟨(R u7 Z710 7),(R Z4899 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1922 u102 102),(R Z5638 u32 32),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2854,Z6832,Z2854,Z2854⟩,⟨Z3885,(R (R (R Z7737 u28 28) u44 44) u95 95),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4427 u32 32) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5056 u14 14),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2207,Z5779,Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R Z7064 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4667,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5298 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2487,Z5852,Z2487,Z2487⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4830 u32 32) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u36 Z1715 36),Z5501,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6741,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3763,Z7539,Z3763,Z3763⟩⟩,⟨⟨Z776,(R (R Z4955 u14 14) u102 102),Z776,Z776⟩,⟨(R u7 Z1987 7),(R Z5711 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2877,Z6856,Z2877,Z2877⟩,⟨(R (R Z4005 u76 76) u102 102),(R (R Z7759 u28 28) u44 44),(R (R Z4005 u76 76) u102 102),(R (R Z4005 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4529 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R (R Z5239 u22 22) u32 32),Z1109,Z1109⟩,⟨Z2310,(R Z5796 u107 107),Z2310,Z2310⟩,⟨Z3323,Z7120,Z3323,Z3323⟩⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨(R Z1365 u28 28),(R (R Z5434 u32 32) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),Z5870,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7286,Z3579,Z3579⟩⟩,⟨⟨Z547,(R (R Z4858 u76 76) u102 102),Z547,Z547⟩,⟨(R u36 Z1767 36),(R (R Z5606 u32 32) u102 102),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2755,(R Z6760 u44 44),Z2755,Z2755⟩,⟨Z3818,(R Z7594 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4987 u14 14) u32 32),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2023 71),(R Z5728 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),(R Z6880 u44 44),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7808 u44 44),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨Z141,Z4573,Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5266 u22 22) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2402,(R Z5813 u107 107),Z2402,Z2402⟩,⟨Z3378,Z7147,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4741 u14 14) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5462 u102 102),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u116 Z2589 116),Z6270,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3671,Z7404,Z3671,Z3671⟩⟩,⟨⟨(R u93 Z635 93),(R Z4878 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z5622 u32 32) u107 107),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2825,(R Z6789 u44 44),Z2825,Z2825⟩,⟨Z3854,(R Z7690 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u26 Z873 26),(R Z5018 u14 14),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2081 u100 100),(R Z5744 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4119 u14 14),(R Z7843 u44 44),(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R Z5042 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5767,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7043 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z290,Z4631,Z290,Z290⟩,⟨(R u84 Z1219 84),(R Z5286 u22 22),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2450 u107 107),Z5838,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3446,(R Z7205 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4783 u22 22) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),Z6725,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3737,(R Z7464 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z5642 u32 32),Z1931,Z1931⟩,⟨Z2862,(R (R Z6839 u28 28) u95 95),Z2862,Z2862⟩,⟨(R Z3931 u102 102),(R Z7742 u28 28),(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4440 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5213 u22 22) u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2213 u44 44),Z5783,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7074,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4677,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5303 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5856,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3521,(R (R Z7261 u44 44) u95 95),Z3521,Z3521⟩⟩,⟨⟨Z497,(R (R Z4834 u32 32) u76 76),Z497,Z497⟩,⟨(R u36 Z1724 36),Z5505,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2719,Z6745,Z2719,Z2719⟩,⟨Z3780,(R Z7548 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R Z783 u32 32),(R Z4959 u14 14),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1995 7),(R Z5715 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6860,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4018 u76 76),(R (R Z7765 u28 28) u44 44),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4542 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R (R Z5243 u22 22) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5801 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z7129 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),Z4715,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1388 u95 95),(R Z5438 u32 32),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2544 121),Z5962,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,(R Z7328 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4865 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u36 Z1773 36),(R Z5610 u32 32),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2766 u125 125),(R Z6770 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3826,(R Z7608 u44 44),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5002 u14 14) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z2041 36),(R Z5732 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4079 u14 14) u102 102),(R Z7814 u44 44),(R (R Z4079 u14 14) u102 102),(R (R Z4079 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4585,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5270 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2411,Z5817,Z2411,Z2411⟩,⟨Z3385,Z7153,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4746 u14 14) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1572,Z5468,Z1572,Z1572⟩,⟨Z2611,(R Z6434 u44 44),Z2611,Z2611⟩,⟨Z3677,Z7416,Z3677,Z3677⟩⟩,⟨⟨Z647,(R Z4884 u76 76),Z647,Z647⟩,⟨Z1873,(R Z5626 u32 32),Z1873,Z1873⟩,⟨Z2829,Z6800,Z2829,Z2829⟩,⟨Z3861,Z7705,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5023 u14 14) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2089 57),(R Z5748 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6928 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4211 u22 22) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4231 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R Z5030 u14 14),Z932,Z932⟩,⟨(R u57 Z2102 57),(R Z5753 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),(R Z6993 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5275 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2425,Z5823,Z2425,Z2425⟩,⟨Z3418,Z7160,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4769 u22 22) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,(R Z5473 u107 107),Z1649,Z1649⟩,⟨Z2632,(R (R Z6554 u28 28) u44 44),Z2632,Z2632⟩,⟨Z3710,(R Z7440 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R Z699 u94 94),(R Z4889 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1908,(R Z5631 u32 32),Z1908,Z1908⟩,⟨Z2836,Z6811,Z2836,Z2836⟩,⟨Z3868,(R Z7714 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),(R Z5047 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7049 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4654,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1224,(R Z5291 u22 22),Z1224,Z1224⟩,⟨Z2463,Z5843,Z2463,Z2463⟩,⟨Z3472,(R Z7223 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z456 26),(R Z4809 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1700 65),Z5491,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2693 116),Z6733,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3756,Z7471,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4930 u14 14) u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5647 u32 32),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2868,(R (R Z6844 u28 28) u44 44),Z2868,Z2868⟩,⟨Z3951,(R Z7748 u28 28),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4459 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1058 93),(R Z5218 u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5788,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7085 u28 28),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4688,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5308 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2509 57),Z5861,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z7273,Z3548,Z3548⟩⟩,⟨⟨Z514,(R (R Z4851 u76 76) u102 102),Z514,Z514⟩,⟨Z1758,(R (R (R Z5599 u32 32) u102 102) u107 107),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6753,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,(R Z7578 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z798,(R (R (R Z4980 u14 14) u32 32) u102 102),Z798,Z798⟩,⟨(R u71 Z2012 71),(R (R Z5720 u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2908,Z6866,Z2908,Z2908⟩,⟨(R Z4030 u76 76),(R (R Z7787 u44 44) u95 95),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R (R Z5259 u22 22) u102 102) u107 107),Z1129,Z1129⟩,⟨Z2339,(R Z5806 u107 107),Z2339,Z2339⟩,⟨Z3353,(R Z7136 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z4728,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1393 u95 95),(R Z5454 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2560,(R Z6014 u44 44),Z2560,Z2560⟩,⟨Z3649,(R Z7355 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4870 u76 76) u107 107),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5615 u32 32),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2800 126),Z6779,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3831,(R Z7623 u44 44),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5009 u14 14) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2054,(R Z5737 u102 102),Z2054,Z2054⟩,⟨(R u121 Z2951 121),(R Z6892 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4097 u14 14),Z7824,(R Z4097 u14 14),(R Z4097 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4247 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5035 u14 14),Z943,Z943⟩,⟨(R u121 Z2126 121),(R Z5757 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R (R Z6997 u28 28) u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4610 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5279 u22 22) u107 107),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2431,Z5827,Z2431,Z2431⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4776 u22 22) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5478 u107 107),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2637 u52 52),(R Z6638 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7448 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4895 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1919 u102 102),(R Z5635 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2851,Z6821,Z2851,Z2851⟩,⟨Z3882,(R (R Z7733 u28 28) u95 95),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5053 u14 14),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z2187 u110 110),Z5776,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u116 Z3106 116),(R Z7059 u95 95),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4662,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1232,(R Z5295 u22 22),Z1232,Z1232⟩,⟨(R (R Z2479 u44 44) u64 64),Z5848,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,(R (R Z7248 u28 28) u95 95),Z3500,Z3500⟩⟩,⟨⟨Z484,(R (R (R Z4827 u32 32) u76 76) u102 102),Z484,Z484⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3760,(R Z7524 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u14 14) u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1981 7),(R Z5652 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,(R Z6850 u95 95),Z2874,Z2874⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7753 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4525 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R (R (R Z5236 u22 22) u32 32) u102 102),Z1072,Z1072⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5793 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3317,Z7102,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),Z4699,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5312 u22 22),Z1361,Z1361⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7279 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4855 u76 76) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1762 u100 100),(R (R Z5603 u32 32) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2746,Z6757,Z2746,Z2746⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4984 u14 14) u32 32),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u102 102) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2917 116),Z6875,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4046 u76 76),(R Z7799 u44 44),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5263 u22 22) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5810 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,(R Z7142 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4736 u14 14) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1438 84),(R Z5459 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6142,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,(R Z7388 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z629,(R (R Z4875 u76 76) u107 107),Z629,Z629⟩,⟨(R u36 Z1825 36),(R (R Z5619 u32 32) u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2813 126),Z6785,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3839,(R Z7663 u44 44),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z856 65),(R Z5015 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5741 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z6896,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4115 u14 14),(R Z7833 u44 44),(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4318 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R Z5039 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2145,Z5761,Z2145,Z2145⟩,⟨(R u121 Z3045 121),(R Z7027 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4626,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1212,(R (R Z5283 u22 22) u107 107),Z1212,Z1212⟩,⟨Z2443,Z5835,Z2443,Z2443⟩,⟨Z3439,Z7197,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4780 u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),(R Z6721 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3722,(R (R Z7457 u44 44) u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z713 7),(R Z4901 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1923,(R Z5639 u32 32),Z1923,Z1923⟩,⟨Z2856,Z6833,Z2856,Z2856⟩,⟨(R Z3895 u76 76),(R (R Z7738 u28 28) u95 95),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4431 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R Z5209 u22 22) u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2209,Z5780,Z2209,Z2209⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7065,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4672,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5299 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2489,Z5853,Z2489,Z2489⟩,⟨Z3506,(R (R Z7253 u28 28) u44 44),Z3506,Z3506⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4831 u32 32) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1718,Z5502,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6742,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3775,Z7541,Z3775,Z3775⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4956 u14 14),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u7 Z1990 7),(R Z5712 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩,⟨(R (R Z4006 u76 76) u102 102),(R Z7760 u28 28),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4531 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R (R Z5240 u22 22) u32 32),Z1112,Z1112⟩,⟨Z2313,(R Z5797 u107 107),Z2313,Z2313⟩,⟨Z3325,Z7123,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),Z4706,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R Z5435 u32 32),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2538 121),Z5871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3606,(R Z7287 u44 44),Z3606,Z3606⟩⟩,⟨⟨Z548,(R Z4861 u76 76),Z548,Z548⟩,⟨(R u36 Z1768 36),(R (R Z5607 u32 32) u102 102),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2758,Z6761,Z2758,Z2758⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4988 u14 14) u32 32),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2030,(R Z5729 u102 102),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4071 u14 14) u32 32),Z7809,(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4575,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u7 Z1146 7),(R (R Z5267 u22 22) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2404,(R Z5814 u107 107),Z2404,Z2404⟩,⟨Z3380,(R Z7148 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5463 u102 102),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R u116 Z2598 116),(R Z6386 u44 44),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3672,(R Z7407 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R u93 Z637 93),(R Z4881 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z5623 u32 32) u107 107),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2826,Z6790,Z2826,Z2826⟩,⟨Z3858,(R Z7692 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u26 Z884 26),(R Z5019 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5745 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z6907 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4196 u22 22),(R Z7845 u44 44),(R Z4196 u22 22),(R Z4196 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4338,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5043 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5768,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z7044 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,Z4635,Z294,Z294⟩,⟨(R u84 Z1220 84),(R Z5287 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2451,Z5839,Z2451,Z2451⟩,⟨Z3449,(R Z7211 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z440,(R (R Z4802 u76 76) u102 102),Z440,Z440⟩,⟨(R u65 Z1692 65),Z5487,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),Z6726,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3738,Z7465,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5643 u32 32),Z1937,Z1937⟩,⟨Z2863,(R Z6840 u28 28),Z2863,Z2863⟩,⟨Z3934,(R Z7743 u28 28),Z3934,Z3934⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4445 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),(R Z5214 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2214 u44 44),Z5784,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7075,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4679,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5304 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5857,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3524,Z7265,Z3524,Z3524⟩⟩,⟨⟨Z499,(R (R Z4835 u32 32) u76 76),Z499,Z499⟩,⟨(R u36 Z1725 36),Z5506,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2731,Z6748,Z2731,Z2731⟩,⟨Z3782,(R Z7557 u44 44),Z3782,Z3782⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4960 u14 14),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u7 Z1996 7),(R Z5716 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6862,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,⟨(R Z4022 u76 76),(R Z7769 u95 95),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4547 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),(R (R Z5244 u22 22) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5802 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z7130 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),Z4716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1389 u95 95),(R Z5439 u32 32),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2547 121),Z5978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4866 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1791,(R Z5611 u32 32),Z1791,Z1791⟩,⟨(R Z2767 u125 125),Z6771,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3827,Z7609,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5005 u14 14) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z2042 36),(R Z5733 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4082 u14 14),Z7818,(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨Z194,Z4587,Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5271 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2413,Z5818,Z2413,Z2413⟩,⟨Z3386,(R Z7154 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R Z4747 u14 14) u76 76),Z387,Z387⟩,⟨(R (R Z1574 u29 29) u32 32),Z5469,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2613,(R Z6518 u44 44),Z2613,Z2613⟩,⟨Z3691,(R Z7419 u44 44),Z3691,Z3691⟩⟩,⟨⟨Z679,(R Z4885 u76 76),Z679,Z679⟩,⟨Z1876,(R Z5627 u32 32),Z1876,Z1876⟩,⟨Z2830,Z6801,Z2830,Z2830⟩,⟨Z3862,Z7707,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5024 u14 14) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2093 57),(R Z5749 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4213 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30237 ok30237)
