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
private def s31276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649520484359) (lf 57349) (lf 57349)) (node (lf 56628540137507) (lf 1144037461124431968) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 972859992816402452) (lf 2040053) (lf 2040053))) (node (node (lf 221195) (lf 139647037456470) (lf 221195) (lf 221195)) (node (lf 1958063) (lf 1008926174841929818) (lf 1958063) (lf 1958063)) (node (lf 69825364451415) (lf 8634112179761805312100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 139649520484376) (lf 1204243) (lf 1204243)) (node (lf 2089153) (lf 9371972910223507357750) (lf 2089153) (lf 2089153)) (node (lf 61029808365639) (lf 828743704423596040) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673))) (node (node (lf 87971467575436) (lf 12886311068) (lf 87971467575436) (lf 87971467575436)) (node (lf 50033081294923) (lf 981901273039798348) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 936849886690279432) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 1071975471858434118) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335429) (lf 116561118134283) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 105565331488822) (lf 11879620745) (lf 11879620745)) (node (lf 1531270608053633044) (lf 1080987063388209238) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 828753600833699860) (lf 17114783975) (lf 17114783975))) (node (node (lf 774704907479523466) (lf 1144037459983581280) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460881) (lf 1144039661221429348) (lf 12953460881) (lf 12953460881)) (node (lf 1144036915530023070) (lf 9372026982006338224234) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 891813891624452122) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 136352327729176) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 128655746220108) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 7305586267904576503816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 7453376411968333201450) (lf 3162463) (lf 3162463))) (node (node (lf 14966579355) (lf 1026920781068402742) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 1026940568519524428) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485287) (lf 972891877848776712) (lf 140203773485287) (lf 140203773485287)) (lf 125353654517767))) (node (node (node (lf 4630585349) (lf 9060401228) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 125357211877476) (lf 15772000427) (lf 15772000427)) (node (lf 12618104422856248672278) (lf 1144046255204073558) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640414) (lf 972885281584218132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302667) (lf 1144040757645852683) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 1026926280371372086) (lf 1499191) (lf 1499191)) (node (lf 123709555343520) (lf 1103490770289606676) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309867) (lf 891813892027105312) (lf 3309867) (lf 3309867))) (node (node (lf 47832447000599) (lf 119852807929880) (lf 47832447000599) (lf 47832447000599)) (node (lf 6778560579) (lf 126456722931798) (lf 6778560579) (lf 6778560579)) (node (lf 61030076604459) (lf 6051252706886319079432) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 936856486981271620) (lf 3539301) (lf 3539301))) (node (node (lf 123708011454609) (lf 116558702215244) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989323) (lf 1080990361923141708) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713584) (lf 7674512144379207122956) (lf 202317723713584) (lf 202317723713584)) (lf 128651921014808))) (node (node (node (lf 1105927) (lf 116557292945492) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 981901278542774356) (lf 1433647) (lf 1433647)) (node (lf 1558295504352788506) (lf 9372026973210245202010) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 8781370837496880168982) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 125354795368472) (lf 3288473609) (lf 3288473609)) (node (lf 16577388695) (lf 9371900852629469298742) (lf 16577388695) (lf 16577388695)) (node (lf 8634112179769926238370) (lf 1103503967650562116) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211591) (lf 882806693040783396) (lf 3211591) (lf 3211591))) (node (node (lf 1270031589404983306) (lf 1080987063388209176) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6912860231) (lf 1117015865776078944) (lf 6912860231) (lf 6912860231)) (node (lf 1071986469458690218) (lf 7305658325498614562824) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3457393) (lf 7453376426261984362564) (lf 3457393) (lf 3457393))) (node (node (lf 11476983971) (lf 126454307012694) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 8265123246295321624660) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899)) (lf 139648446742535)))) (node (node (node (node (lf 548869) (lf 105565330522123) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 1117018062383415396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107586627) (lf 9371999948313946046548) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 7674539170375017906196) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 1035947767908483083) (lf 1269899) (lf 1269899)) (node (lf 1369155862660497424) (lf 1080983768879988826) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 105785658228184424395685918) (lf 8855491123045232099428) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293461) (lf 8191237156723686408214) (lf 3293461) (lf 3293461))) (node (node (lf 1812127763) (lf 1080963973643681816) (lf 1812127763) (lf 1812127763)) (node (lf 1499295) (lf 8855491097756464660534) (lf 1499295) (lf 1499295)) (node (lf 65427854647335) (lf 7674512142180183867400) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 7305793449980110340134) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 119858311430234) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 1080980466318344268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 1071975472529522768) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597575) (lf 119859653066763) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 1008906383632629814) (lf 1351817) (lf 1351817)) (node (lf 117112149942421) (lf 1053967664244621398) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7305676346494193844244) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 1053967664244621323) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 1144040760733057126) (lf 1466419) (lf 1466419)) (node (lf 193520556818464) (lf 1103464381204840456) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293473) (lf 828752502127362080) (lf 3293473) (lf 3293473))) (node (node (lf 10182981044251920580612) (lf 119852807847960) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13356277955) (lf 116561118150740) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 8191029983444245594120) (lf 16711999717) (lf 16711999717)) (node (lf 3342687) (lf 891813893100847152) (lf 3342687) (lf 3342687))) (node (node (lf 1318945) (lf 1144014371380248630) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104516) (lf 1117012562409111628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485231) (lf 1071975467697684488) (lf 140203773485231) (lf 140203773485231)) (lf 11543830552))) (node (node (node (lf 4630683653) (lf 125351037075463) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 136352328155256) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007636) (lf 8855446081551400173658) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783983) (lf 8191246162823429537812) (lf 17114783983) (lf 17114783983))) (node (node (lf 1433735) (lf 1144042956669141003) (lf 1433735) (lf 1433735)) (node (lf 1396180759362289702) (lf 1116998272918945846) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6778806339) (lf 1103492969715548186) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 1071957877122252832) (lf 3309873) (lf 3309873))) (node (node (lf 84023517546408279781031942) (lf 128649974693912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778691653) (lf 139650862661718) (lf 6778691653) (lf 6778691653)) (node (lf 1630363545428901930) (lf 7231844327605877866504) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 909835988728627270) (lf 3457383) (lf 3457383))) (node (node (lf 8265006124671624773776) (lf 128653330301004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 1117021358502264908) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 828744804203675660) (lf 16175194349) (lf 16175194349)) (lf 136348770959384))) (node (node (node (lf 581639) (lf 1053958868151468039) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1053958872580833364) (lf 3154468903) (lf 3154468903)) (node (lf 120410684874907) (lf 8855464099248444571744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 136349911810072) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 1116992771199778870) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848542244) (lf 5534653800828964536328) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408201) (lf 7305793448880598712356) (lf 3408201) (lf 3408201))) (node (node (lf 120407194837147) (lf 1053967664244621336) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177349128326) (lf 1080989267780304996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 7231889363602151653384) (lf 16175177963) (lf 16175177963)) (node (lf 3391859) (lf 8781541999571487998020) (lf 3391859) (lf 3391859))) (node (node (lf 8338730055520019054755) (lf 1008926173768187994) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192781) (lf 8412724220483030745172) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 118759604977676) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 11543347211)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1117019161895043174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 1008926169741606998) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 828750302298767380) (lf 8523800679) (lf 8523800679))) (node (node (lf 1206973497100812292) (lf 1035951068658057312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460911) (lf 1035951071141085280) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195679) (lf 9372026978707803340900) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 972891878788300822) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 116561118134296) (lf 10403094675) (lf 10403094675)) (node (lf 17114259615) (lf 9372026953419035902006) (lf 17114259615) (lf 17114259615)) (node (lf 16040911075) (lf 5682272789415183171592) (lf 16040911075) (lf 16040911075)) (node (lf 3408215) (lf 7674737338654227218470) (lf 3408215) (lf 3408215))) (node (node (lf 6375596059) (lf 128654404452458) (lf 6375596059) (lf 6375596059)) (node (lf 129206509461699) (lf 123151745466444) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361574202983892762670) (lf 8191237149027105013768) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473791))) (node (node (node (lf 1335443) (lf 125357211287563) (lf 1335443) (lf 1335443)) (node (lf 1515657) (lf 1080963977670688822) (lf 1515657) (lf 1515657)) (node (lf 9002984002601856041108) (lf 1053968763756265558) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3080313) (lf 882806691967041556) (lf 3080313) (lf 3080313))) (node (node (lf 647199) (lf 1144039658134208523) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 1117024660526923888) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179345) (lf 1103496267042521096) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 7231871362397781671968) (lf 3211559) (lf 3211559))) (node (node (lf 116558702747794) (lf 131948912148504) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624729795) (lf 1035944475413495892) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 828747002958528520) (lf 2040039) (lf 2040039)) (node (lf 3473761) (lf 7674728336952530599984) (lf 3473761) (lf 3473761))) (node (node (lf 1297089471455674384) (lf 119859653607514) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1495237412451287052) (lf 1117015860944044108) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762366017710) (lf 6051198665889813790732) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 116553869885451))) (node (node (node (lf 11074084997) (lf 131950455947340) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 119858310889548) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 8634103167064992415834) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 999917874464931860) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 1144050653250650123) (lf 1695919) (lf 1695919)) (node (lf 12416639155) (lf 1116992771199696950) (lf 12416639155) (lf 12416639155)) (node (lf 15772459235) (lf 134704671277094) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 8191237162221244547104) (lf 3506485) (lf 3506485))) (node (node (lf 100066162565254) (lf 1008926169741606936) (lf 100066162565254) (lf 100066162565254)) (node (lf 125358554259650) (lf 1053962172457893978) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407546245323) (lf 8191075019440519381000) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 1071965575314260038) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 1026937273742819412) (lf 2885984291) (lf 2885984291)) (node (lf 16040730831) (lf 1144050653250650188) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 828750301761896460) (lf 132507191877809) (lf 132507191877809)) (lf 12886179851))) (node (node (node (lf 1630343) (lf 123154362794070) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 119858310889558) (lf 11879702695) (lf 11879702695)) (node (lf 120410617757850) (lf 8855473106447699329120) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 828759098526138390) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 116559775957016) (lf 14026940557) (lf 14026940557)) (node (lf 1466539) (lf 9150566945342316298294) (lf 1466539) (lf 1466539)) (node (lf 15369789637) (lf 7674476113383164837896) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 972886382169604132) (lf 3195211) (lf 3195211))) (node (node (lf 14698111123) (lf 1080990361923141656) (lf 14698111123) (lf 14698111123)) (node (lf 5436399685) (lf 1080990367291932774) (lf 5436399685) (lf 5436399685)) (node (lf 16175177901) (lf 828759097586614280) (lf 16175177901) (lf 16175177901)) (node (lf 3539315) (lf 999917877686157380) (lf 3539315) (lf 3539315))) (node (node (lf 1315106069256880132) (lf 1080983767806247002) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 132506252353743) (lf 9150593983432754987092) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 5682272796012252938260) (lf 2007219) (lf 2007219)) (lf 119858310889483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1144042958682570858) (lf 12416508041) (lf 12416508041)) (node (lf 1744981) (lf 1117012562409111638) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 972865490374623252) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 1053965465221333003) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 1144037462198173792) (lf 16174686381) (lf 16174686381)) (node (lf 1008928926708908190) (lf 9150666050922397696102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 7305676349792728727578) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 125357211287576) (lf 12013723795) (lf 12013723795)) (node (lf 12953460897) (lf 119859653066828) (lf 12953460897) (lf 12953460897)) (node (lf 16040911015) (lf 6272568599774962565128) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 891813892698193962) (lf 3391835) (lf 3391835))) (node (node (lf 1319071) (lf 105565331357750) (lf 1319071) (lf 1319071)) (node (lf 1053955576127045770) (lf 131948912230476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090799) (lf 972886380290555912) (lf 132507192090799) (lf 132507192090799)) (lf 9060319243))) (node (node (node (lf 1089541) (lf 136352327852152) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 116561118855252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 1080992560946430038) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521802424) (lf 999900282278887444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 417813) (lf 954868686333313078) (lf 417813) (lf 417813)) (node (lf 123709958062288) (lf 1103466580496564236) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326247) (lf 7231916398394055458848) (lf 3326247) (lf 3326247))) (node (node (lf 30238247673875) (lf 1035944469373550616) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235375299) (lf 1144030866470584404) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 7674539163777948139528) (lf 2040049) (lf 2040049)) (node (lf 3391845) (lf 972886382974910512) (lf 3391845) (lf 3391845))) (node (node (lf 123705863954589) (lf 128655746629738) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 1080989262411497548) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 828743704692031500) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 125351036649479))) (node (node (node (lf 13221601413) (lf 139646433067015) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 131952938975308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033349713947) (lf 9150621008329054142554) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 7231844335302459260950) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 12886179864) (lf 2214731789) (lf 2214731789)) (node (lf 12282388647) (lf 8265096208204882935862) (lf 12282388647) (lf 12282388647)) (node (lf 15504007363) (lf 134704134553680) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 8191246169420499304480) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768329) (lf 1117012562409111576) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276495052932) (lf 1026943873228505184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411962059) (lf 972867688592605192) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 999913478834339920) (lf 3342703) (lf 3342703))) (node (node (lf 11208532131) (lf 1117009266290393172) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 1035944469373567060) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 7305676342096147333132) (lf 16174948529) (lf 16174948529)) (lf 125354795368459))) (node (node (node (lf 9739988966106397196292) (lf 126450683002891) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433771) (lf 128654404042838) (lf 1433771) (lf 1433771)) (node (lf 69825498701915) (lf 9371999954911015813216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221))) (node (node (lf 11879587985) (lf 126455380754456) (lf 11879587985) (lf 11879587985)) (node (lf 11946770586) (lf 9371954895824997842998) (lf 11946770586) (lf 11946770586)) (node (lf 15369543845) (lf 5903624711100845686792) (lf 15369543845) (lf 15369543845)) (node (lf 3440973) (lf 828759099599880230) (lf 3440973) (lf 3440973))) (node (node (lf 86322065875085) (lf 1144042956669141016) (lf 86322065875085) (lf 86322065875085)) (node (lf 180325276237892) (lf 1117021363334217834) (lf 180325276237892) (lf 180325276237892)) (node (lf 62129856929895) (lf 972874285662470152) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 972891882009526342) (lf 3424633) (lf 3424633))) (node (node (lf 15369347237) (lf 1035951070067343456) (lf 15369347237) (lf 15369347237)) (node (lf 131955422773392) (lf 9150611997831264501844) (lf 131955422773392) (lf 131955422773392)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795)) (lf 128654404042763))))) (node (node (node (node (node (lf 90117) (lf 139649520484363) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1035953269090599012) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 9371981933915436531796) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8191029990041315360788) (lf 2007269) (lf 2007269))) (node (node (lf 352267) (lf 1026940570868416602) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1026940573351444570) (lf 1450033) (lf 1450033)) (node (lf 69825364451359) (lf 8855473108646722584676) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 100061329932312) (lf 1543675923) (lf 1543675923)) (node (lf 17114341551) (lf 8855473083357955145782) (lf 17114341551) (lf 17114341551)) (node (lf 61029808365607) (lf 7231790284410349322248) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 118759605190694) (lf 3375445) (lf 3375445))) (node (node (lf 86321998758028) (lf 11544002636) (lf 86321998758028) (lf 86321998758028)) (node (lf 50032947060803) (lf 1008922871206674508) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574799) (lf 118759604944904) (lf 69826572574799) (lf 69826572574799)) (node (lf 3187075) (lf 972891882277961802) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 12885606407) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 100067101474870) (lf 1450149) (lf 1450149)) (node (lf 186922681532436) (lf 1117015860944044118) (lf 186922681532436) (lf 186922681532436)) (node (lf 17114783927) (lf 7231871355800711905300) (lf 17114783927) (lf 17114783927))) (node (node (lf 774704907278172292) (lf 1035953265466703883) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16174817457) (lf 1053968768185483366) (lf 16174817457) (lf 16174817457)) (node (lf 1843297) (lf 9372063010803357253738) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 936849887898239002) (lf 3211553) (lf 3211553))) (node (node (lf 5704425491) (lf 139650862661656) (lf 5704425491) (lf 5704425491)) (node (lf 5033746499) (lf 131954281152588) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7453160220494521352200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211615) (lf 7674737340853250474026) (lf 3211615) (lf 3211615))) (node (node (lf 1302679) (lf 1053942378832674870) (lf 1302679) (lf 1302679)) (node (lf 44535388921869) (lf 1035947767908483148) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 8191291192222633558024) (lf 131407411994831) (lf 131407411994831)) (lf 125353386082315))) (node (node (node (lf 1409392645) (lf 5771984907) (lf 1409392645) (lf 1409392645)) (node (lf 15771984035) (lf 126456723505254) (lf 15771984035) (lf 15771984035)) (node (lf 12618104419007622332438) (lf 1144050653250650198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210015244697710) (lf 8191237155624174780436) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1433739) (lf 1080992560946429963) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 1035933479626129462) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 1103489670912180246) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 936849888300892192) (lf 3178801) (lf 3178801))) (node (node (lf 47832447049751) (lf 123151745466392) (lf 47832447049751) (lf 47832447049751)) (node (lf 5704884293) (lf 128655746220118) (lf 5704884293) (lf 5704884293)) (node (lf 58830516477995) (lf 6125039683181291503624) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 118760410644548) (lf 3359079) (lf 3359079))) (node (node (lf 864779649745649808) (lf 123155772080204) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 1117019159478976588) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 972858892767887372) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 131950455947288))) (node (node (node (lf 73735) (lf 981901273039798279) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1008922876307046484) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066955) (lf 9372063002007264231514) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 126454307012632) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1026920777310191670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 134704671539270) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 891813892295540772) (lf 3227975) (lf 3227975))) (node (node (lf 1270064574955216906) (lf 1117015860944044056) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 6912925767) (lf 1144037463540351072) (lf 6912925767) (lf 6912925767)) (node (lf 1071986469458493610) (lf 7674593206973476683784) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 128653330301014) (lf 12013854883) (lf 12013854883)) (node (lf 7583965263) (lf 8486484175180238897236) (lf 7583965263) (lf 7583965263)) (node (lf 811091) (lf 891813890684928012) (lf 811091) (lf 811091)) (lf 139648446742539)))) (node (node (node (node (lf 548871) (lf 100064618446902) (lf 548871) (lf 548871)) (node (lf 12282290339) (lf 1144039660147687524) (lf 12282290339) (lf 12282290339)) (node (lf 6107586579) (lf 9150666041026793046100) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 972862191839690772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 1053962166686400523) (lf 1400971) (lf 1400971)) (node (lf 1369155862660497424) (lf 1117012565899018330) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 105785658223678075989245982) (lf 9150639028225121796196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 3422740499) (lf 1116992771199516696) (lf 3422740499) (lf 3422740499)) (node (lf 2089143) (lf 9150639002936354357302) (lf 2089143) (lf 2089143)) (node (lf 13208400242012121219142) (lf 972858892499451912) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 7674728331454972461094) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 123156846313568) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385855918090) (lf 1117009263874179148) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332567834670) (lf 7453367386077380771848) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3383707) (lf 8781650092559614853200) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 119859653468250) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 1026920782142144566) (lf 12416589961) (lf 12416589961)) (node (lf 119311307415701) (lf 1080989262411497558) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 828759098391920660) (lf 25233924214) (lf 25233924214))) (node (node (lf 647179) (lf 1080989262411497483) (lf 647179) (lf 647179)) (node (lf 450611) (lf 1080992564973011050) (lf 450611) (lf 450611)) (node (lf 1585320401457250336) (lf 1103473177297993736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 7305649331493499338784) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 123151745384472) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 981901279884951636) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 8781325793804024987656) (lf 1892581) (lf 1892581)) (node (lf 3375457) (lf 936849889374634032) (lf 3375457) (lf 3375457))) (node (node (lf 53328528744465) (lf 12886179916) (lf 53328528744465) (lf 53328528744465)) (node (lf 12248998395249496195084) (lf 1026943867054456908) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452495) (lf 5534689831825006821388) (lf 140203773452495) (lf 140203773452495)) (lf 100064618266648))) (node (node (node (lf 4630814725) (lf 125351037075467) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 139650863038590) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034163412) (lf 9150593986731289870426) (lf 15034163412) (lf 15034163412)) (node (lf 17114783967) (lf 972891878654083092) (lf 17114783967) (lf 17114783967))) (node (node (lf 1695879) (lf 1117024657037197323) (lf 1695879) (lf 1695879)) (node (lf 1396180759362289686) (lf 1144019870683217974) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7181492323) (lf 134704671260708) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 7305793446681575456800) (lf 3326257) (lf 3326257))) (node (node (lf 819742003734659206) (lf 131948912230424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 1008926176184107098) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 7305631303900850290696) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 936857586492899398) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880453079184) (lf 131951865233484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027448523) (lf 1144042956669141068) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107217) (lf 972859992279531532) (lf 132507192107217) (lf 132507192107217)) (lf 139647037456408))) (node (node (node (lf 1122439) (lf 1053958868151468043) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 1080980470345105492) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244874) (lf 9150612004428334268512) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 139648446742552) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1144014369366655030) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 6272523563778688778248) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 7674728330355460833316) (lf 3457353) (lf 3457353))) (node (node (lf 10537361555) (lf 1080989262411497496) (lf 10537361555) (lf 10537361555)) (node (lf 126457193447558) (lf 1117018064799334500) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726117) (lf 7305676339897124077576) (lf 15906726117) (lf 15906726117)) (node (lf 3424627) (lf 972891881875308612) (lf 3424627) (lf 3424627))) (node (node (lf 1351717) (lf 1026940572277702746) (lf 1351717) (lf 1351717)) (node (lf 7584096337) (lf 8486511196778003169364) (lf 7584096337) (lf 7584096337)) (node (lf 2023669) (lf 7305793435686459179020) (lf 2023669) (lf 2023669)) (lf 116559775956999)))) (node (node (node (node (lf 286739) (lf 1026920777309929483) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 1144040759659315302) (lf 12416508069) (lf 12416508069)) (node (lf 14698569923) (lf 1026940568519524438) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 7231844334202947633172) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 1035951066443415563) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607919) (lf 1053965469650600032) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202833862863) (lf 9372063007504822370404) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 8191291199919214952470) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 12885606424) (lf 12013707411) (lf 12013707411)) (node (lf 1144019870683611294) (lf 9372062982216054931510) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15504007367) (lf 5903633718300100444168) (lf 15504007367) (lf 15504007367)) (node (lf 3424599) (lf 972886382303821862) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 131952939335792) (lf 6375596055) (lf 6375596055)) (node (lf 129207314800843) (lf 125351037157452) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 8781532959386884407304) (lf 132507192090855) (lf 132507192090855)) (lf 3506559))) (node (node (node (lf 1597587) (lf 126456722931723) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 1116992774689718326) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1098995421161226388) (lf 1080990361923141718) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130777) (lf 891813891221798932) (lf 16712130777) (lf 16712130777))) (node (node (lf 647215) (lf 1144039659006836836) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 1144046258291196016) (lf 1466531) (lf 1466531)) (node (lf 123710025179297) (lf 134704671031304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 7305658338692754096160) (lf 3227943) (lf 3227943))) (node (node (lf 116558232961156) (lf 136347495530520) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 1053958873923010644) (lf 14161600707) (lf 14161600707)) (node (lf 16712081637) (lf 7231817306008113594376) (lf 16712081637) (lf 16712081637)) (node (lf 3490145) (lf 972885283463266352) (lf 3490145) (lf 3490145))) (node (node (lf 10625756950164884619280) (lf 123158188490848) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495239061920055308) (lf 1144037459110920268) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8855513644349823500462) (lf 6124985642184786214924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060401176))) (node (node (node (lf 13221568645) (lf 136348502523980) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 123156845822028) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 8855464095949909688410) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 972862191973908502) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 1144050654123114616) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416639143) (lf 1144014369366573110) (lf 12416639143) (lf 12416639143)) (node (lf 15369789635) (lf 134704671359024) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 8781532972581023940640) (lf 3522869) (lf 3522869))) (node (node (lf 819742003734659206) (lf 1026940568519524376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 116561454579844) (lf 1080983770222166106) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245291) (lf 828752500516749320) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 936859785516154954) (lf 3506539) (lf 3506539))) (node (node (lf 2886000675) (lf 1035944472997576788) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 981901273039814740) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 7231844329804901122060) (lf 16175177937) (lf 16175177937)) (lf 10470088780))) (node (node (node (lf 1122313) (lf 125351037157387) (lf 1122313) (lf 1122313)) (node (lf 1450159) (lf 123156845822038) (lf 1450159) (lf 1450159)) (node (lf 999919527894007962) (lf 9371981940512506298464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7305703369191469744150) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 11543429144) (lf 10805715081) (lf 10805715081)) (node (lf 1466523) (lf 9371927874227233570870) (lf 1466523) (lf 1466523)) (node (lf 125909316706469) (lf 972854494452875272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 972891879727824932) (lf 3342667) (lf 3342667))) (node (node (lf 8043492070650799079562) (lf 1117019159478976536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294601) (lf 1117019164310962278) (lf 4765294601) (lf 4765294601)) (node (lf 15906676909) (lf 7231916385199915925512) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 1071975471724216388) (lf 3252619) (lf 3252619))) (node (node (lf 11611185315) (lf 1117012564825276506) (lf 11611185315) (lf 11611185315)) (node (lf 132506252353681) (lf 9371954912317672259668) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 6272568606372032331796) (lf 2023651) (lf 2023651)) (lf 123156845821963)))) (node (node (node (node (lf 1106053) (lf 1116992771199516683) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 1117024659453182064) (lf 1515687) (lf 1515687)) (node (lf 46734814781461) (lf 1144034160575987798) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8191075026037589147668) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 1080987064931844192) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1035953270164340836) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621479582) (lf 9372026979807314968678) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 126456722931736) (lf 14161207443) (lf 14161207443)) (node (lf 106115221553312) (lf 123158187999308) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781959) (lf 6493929528659879837704) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 7305793452179133595690) (lf 3440987) (lf 3440987))) (node (node (lf 14966595743) (lf 100066027733046) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173398212746) (lf 136347495612492) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735783) (lf 8191246156226359771144) (lf 140203907735783) (lf 140203907735783)) (lf 116557561364487))) (node (node (node (lf 872488965) (lf 136352327729163) (lf 872488965) (lf 872488965)) (node (lf 1342130966160039946) (lf 12886310998) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 52232641372183) (lf 1117021358502264918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 1071957876316946452) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 1117019159478976523) (lf 1302673) (lf 1302673)) (node (lf 3422855189) (lf 105565330784310) (lf 3422855189) (lf 3422855189)) (node (lf 123709958062240) (lf 134704671064076) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162411) (lf 7305703374689027883040) (lf 3162411) (lf 3162411))) (node (node (lf 47830433718291) (lf 1080980466318344216) (lf 47830433718291) (lf 47830433718291)) (node (lf 8338874188302428700867) (lf 119859653066838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549855972) (lf 972862191034384392) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424613) (lf 972891880533131312) (lf 3424613) (lf 3424613))) (node (node (lf 106113677893777) (lf 131954281513072) (lf 106113677893777) (lf 106113677893777)) (node (lf 6376005711) (lf 1117018059967332428) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385)) (lf 125353386082328))) (node (node (node (lf 11074183301) (lf 139647037456460) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 136350985551948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558297154224275530) (lf 9371981937213971415130) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 10469605400) (lf 3288473613) (lf 3288473613)) (node (lf 12282388631) (lf 8486457137089800208438) (lf 12282388631) (lf 12282388631)) (node (lf 15504007331) (lf 16443441336) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 972891879459389472) (lf 3522871) (lf 3522871))) (node (node (lf 18143619751945) (lf 1144034160575987736) (lf 18143619751945) (lf 18143619751945)) (node (lf 125358554259588) (lf 1035951072483262560) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407411962027) (lf 6272640657369000624136) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375473) (lf 1071971072872398928) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 1144030864054665300) (lf 11476967587) (lf 11476967587)) (node (lf 16040714439) (lf 1080980466318360660) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919390896) (lf 7453250294686092181516) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 126454307012619))) (node (node (node (lf 79174032212100) (lf 128649974693899) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 131952938975318) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701911) (lf 9150666047623862812768) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 14027071633) (lf 128654404042776) (lf 14027071633) (lf 14027071633)) (node (lf 1581239) (lf 8634103147273783115830) (lf 1581239) (lf 1581239)) (node (lf 130307497435301) (lf 6051198663690790535176) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 882806693175001126) (lf 3457357) (lf 3457357))) (node (node (lf 88521223348365) (lf 1117024657037197336) (lf 88521223348365) (lf 88521223348365)) (node (lf 180324605132808) (lf 1144042961098489962) (lf 180324605132808) (lf 180324605132808)) (node (lf 69826572574827) (lf 882806691161735176) (lf 69826572574827) (lf 69826572574827)) (node (lf 3449251) (lf 8191291226307494019142) (lf 3449251) (lf 3449251))) (node (node (lf 15369281669) (lf 1053965468576858208) (lf 15369281669) (lf 15369281669)) (node (lf 1080987069898670224) (lf 9371972926716181774420) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763)) (lf 131952938975243))))) (node (node (node (node (node (lf 155653) (lf 105565330522119) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 1053967667600113764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107603027) (lf 8855491114249139077204) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 8781325800401094754324) (lf 2007253) (lf 2007253))) (node (node (lf 614411) (lf 1026940568519524363) (lf 614411) (lf 614411)) (node (lf 167129056133136) (lf 1035947772606201946) (lf 167129056133136) (lf 167129056133136)) (node (lf 105784551419033653416149022) (lf 9150621013826612281444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 1008906378532012056) (lf 1812111379) (lf 1812111379)) (node (lf 17114341535) (lf 9150620988537844842550) (lf 17114341535) (lf 17114341535)) (node (lf 56631493189671) (lf 7305577260705321746440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 999900283486847014) (lf 3391829) (lf 3391829))) (node (node (lf 87971467526284) (lf 116559776546900) (lf 87971467526284) (lf 87971467526284)) (node (lf 58829979623499) (lf 1035944469373550668) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 999900281473581064) (lf 69826572574767) (lf 69826572574767)) (node (lf 3219847) (lf 8191291228506517274698) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 12886007894) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 954863188104085558) (lf 12416491657) (lf 12416491657)) (node (lf 119311307530437) (lf 1144037459110920278) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7674593213570546450452) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 1035953267949748324) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 1080990365949755494) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332689952801) (lf 9372063014101892137072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 118759605092378) (lf 3244321) (lf 3244321))) (node (node (lf 5704458261) (lf 116553870311448) (lf 5704458261) (lf 5704458261)) (node (lf 5570617411) (lf 136352327729228) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 7674521149379438624776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 972891880130478122) (lf 3277151) (lf 3277151))) (node (node (lf 14966579351) (lf 1080963976596946998) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1053962166686400588) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994799) (lf 8781587002582412951560) (lf 131407411994799) (lf 131407411994799)) (lf 126452897726475))) (node (node (node (lf 2483134469) (lf 123154362794060) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 128655746760810) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248573974) (lf 8412724223781565628506) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 210015244697694) (lf 7674737328758622568468) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1695883) (lf 1117021358502264843) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 1053947878135644214) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913040483) (lf 1103490770423824406) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 118759605141536) (lf 3211569) (lf 3211569))) (node (node (lf 84022336846697872777953286) (lf 125351037157400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6778626117) (lf 131954281152598) (lf 6778626117) (lf 6778626117)) (node (lf 1630363545429098570) (lf 6493974564656153624584) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 999906881764573252) (lf 3408231) (lf 3408231))) (node (node (lf 1008894837821505680) (lf 125354795368524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989319) (lf 1144040757645852748) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 8191020978444014092300) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136348502523928))) (node (node (node (lf 188423) (lf 1026937269984591883) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026937274816561236) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 972867689532129302) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 128653330300952) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1035927976699150390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531981545509) (lf 134704671621200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 936849888569327652) (lf 3293511) (lf 3293511))) (node (node (lf 10404368998033136959498) (lf 1144037459110920216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768159698950) (lf 1035953271506518116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 972868788104249352) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506545) (lf 972886384317087812) (lf 3506545) (lf 3506545))) (node (node (lf 15235080355) (lf 131951865233494) (lf 15235080355) (lf 15235080355)) (node (lf 6510223437) (lf 9150566961834990714964) (lf 6510223437) (lf 6510223437)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059)) (lf 100067101294603)))) (node (node (node (node (lf 155659) (lf 100064618528822) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 1053968767111741542) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 9372026969911710318676) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 8191048004439824875540) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 1117012562409111563) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1144034163663290458) (lf 11879702701) (lf 11879702701)) (node (lf 123710025195727) (lf 9371999957110039068772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 972886381230080022) (lf 3211543) (lf 3211543))) (node (node (lf 5570224147) (lf 1144014369366392856) (lf 5570224147) (lf 5570224147)) (node (lf 2089135) (lf 9371999931821271629878) (lf 2089135) (lf 2089135)) (node (lf 13208400242012121219110) (lf 8191020976244990836744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 972885282792177702) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 125355869569124) (lf 6375612447) (lf 6375612447)) (node (lf 99740291233317385788735498) (lf 1144030862041055308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 7674728314962298044424) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255))) (node (node (node (lf 1335435) (lf 123158187999243) (lf 1335435) (lf 1335435)) (node (lf 1515697) (lf 1035927981396901942) (lf 1515697) (lf 1515697)) (node (lf 1098997070630109380) (lf 1117018059967332438) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 25233924214) (lf 7231916391796985692180) (lf 25233924214) (lf 25233924214))) (node (node (lf 385031) (lf 1117018060974129252) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 1117021361992040554) (lf 1499315) (lf 1499315)) (node (lf 1585320401457250336) (lf 134702523547656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 972867690203217952) (lf 3309861) (lf 3309861))) (node (node (lf 117108525670533) (lf 125351037075480) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 1008922877649223764) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 6272586614173472079880) (lf 16712081639) (lf 16712081639)) (node (lf 3408225) (lf 118759605272624) (lf 3408225) (lf 3408225))) (node (node (lf 1297054836638023696) (lf 116561118724180) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12248998395249496195084) (lf 1053965465221333068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773452463) (lf 5682263784414951669772) (lf 140203773452463) (lf 140203773452463)) (lf 12886007832))) (node (node (node (lf 9463472261) (lf 126450682920971) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 116559775957068) (lf 95119232770189) (lf 95119232770189)) (node (lf 16644776148) (lf 9371954915616207143002) (lf 16644776148) (lf 16644776148)) (node (lf 17114718431) (lf 8191291198819703324692) (lf 17114718431) (lf 17114718431))) (node (node (lf 1433759) (lf 1144046255808168048) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 981884780365316150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181459491) (lf 134702523793446) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 7674728328156437577760) (lf 3391797) (lf 3391797))) (node (node (lf 86871553228934) (lf 136347495612440) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182403) (lf 1026940574693621850) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164155175485482) (lf 7674566185375712411656) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 118760544862278) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880453062800) (lf 136349911810124) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027448519) (lf 1117024657037197388) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107185) (lf 6272586616372495335436) (lf 132507192107185) (lf 132507192107185)) (lf 11544002567))) (node (node (node (lf 1237127) (lf 1117009263874179083) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 1117009267364134996) (lf 7449468967) (lf 7449468967)) (node (lf 122060489244826) (lf 9371972933313251541088) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 972868789043773462) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 12886310936) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 8265123229802647207990) (lf 16711688377) (lf 16711688377)) (node (lf 1603336999258325028) (lf 7231754255613330292744) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 972885282657959972) (lf 3490121) (lf 3490121))) (node (node (lf 120407060603027) (lf 1117018059967332376) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457663250566) (lf 1144039662563606628) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726061) (lf 7453250292487068925960) (lf 15906726061) (lf 15906726061)) (node (lf 3473779) (lf 8191291225207982391364) (lf 3473779) (lf 3473779))) (node (node (lf 6778298403) (lf 1035947771532460122) (lf 6778298403) (lf 6778298403)) (node (lf 7583965201) (lf 8634085149367948017748) (lf 7583965201) (lf 7583965201)) (node (lf 2007267) (lf 972886380558991372) (lf 2007267) (lf 2007267)) (lf 116559775957003)))) (node (node (node (node (lf 548883) (lf 1035927978913873974) (lf 548883) (lf 548883)) (node (lf 1368229) (lf 1080992563899269226) (lf 1368229) (lf 1368229)) (node (lf 14698569875) (lf 1035947767908483158) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7305631310497920057364) (lf 8523800631) (lf 8523800631))) (node (node (lf 1207006482650996746) (lf 1035951068926492768) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12953460909) (lf 1080987067414872160) (lf 12953460909) (lf 12953460909)) (node (lf 140202833862815) (lf 9150639029324633423974) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 1071975468637208598) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 119859653066776) (lf 14161191059) (lf 14161191059)) (node (lf 12953526449) (lf 116561118134348) (lf 12953526449) (lf 12953526449)) (node (lf 16577847527) (lf 6051207670890045292552) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 972891879862042662) (lf 3490135) (lf 3490135))) (node (node (lf 10805829787) (lf 136350985846904) (lf 10805829787) (lf 10805829787)) (node (lf 129207314768067) (lf 126450683002956) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 7453376393276635529224) (lf 140203907735787) (lf 140203907735787)) (lf 9059893259))) (node (node (node (lf 1597603) (lf 128655746220043) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144014372453990454) (lf 1400875) (lf 1400875)) (node (lf 1098997070629994644) (lf 1117019159478976598) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130745) (lf 936849887495585812) (lf 16712130745) (lf 16712130745))) (node (node (lf 81605370723245044590002182) (lf 1053968763756265483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 1144050656337707128) (lf 1466515) (lf 1466515)) (node (lf 123710025113761) (lf 1103503963624030216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260711) (lf 972868789714862112) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747780) (lf 139646433067032) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235342531) (lf 1080980471687282772) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 7305604282303086018568) (lf 1974501) (lf 1974501)) (node (lf 3514795) (lf 8191237171017337569328) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 125357211746404) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1695823) (lf 1035953265466703948) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 6272559594774731063308) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 119855827861528))) (node (node (node (lf 10000375941) (lf 136347495530507) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 126455380754508) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905995) (lf 9150612001129799385178) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 6493974572352735019030) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 11544002584) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 954863182332723254) (lf 12416639127) (lf 12416639127)) (node (lf 15369789603) (lf 134703329247300) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031))) (node (node (lf 18143619768341) (lf 1035947767908483096) (lf 18143619768341) (lf 18143619768341)) (node (lf 125357547602052) (lf 1117012567241195610) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307900334283) (lf 7231862342004387381256) (lf 130307900334283) (lf 130307900334283)) (node (lf 3285391) (lf 118760813297738) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 1053958871507091540) (lf 3422871587) (lf 3422871587)) (node (lf 14966972619) (lf 1008922871206690900) (lf 14966972619) (lf 14966972619)) (node (lf 16175177905) (lf 972865489837752332) (lf 16175177905) (lf 16175177905)) (lf 10469605387))) (node (node (node (lf 1677795333) (lf 125353654517846) (lf 1677795333) (lf 1677795333)) (node (lf 16040468655) (lf 125355869110358) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 8855491120846208843872) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 972874286601994262) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 119858310889496) (lf 11879456905) (lf 11879456905)) (node (lf 1400987) (lf 8634085132875273601078) (lf 1400987) (lf 1400987)) (node (lf 15906676933) (lf 5534689829625983565832) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 8191291207615796346916) (lf 3375437) (lf 3375437))) (node (node (lf 88521223397525) (lf 1144040757645852696) (lf 88521223397525) (lf 88521223397525)) (node (lf 5436399625) (lf 1144040762075234406) (lf 5436399625) (lf 5436399625)) (node (lf 1080994218402152620) (lf 7305703361494888349704) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375481) (lf 7674755370644922777670) (lf 3375481) (lf 3375481))) (node (node (lf 15369281699) (lf 1144034162589548634) (lf 15369281699) (lf 15369281699)) (node (lf 131956429430990) (lf 8486529211176512684116) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023635) (lf 6493929535256949604372) (lf 2023635) (lf 2023635)) (lf 125355869110283)))) (node (node (node (node (lf 1138821) (lf 1144014369366392839) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 1144046257217454192) (lf 1368201) (lf 1368201)) (node (lf 186922681647172) (lf 1026943867054456918) (lf 186922681647172) (lf 186922681647172)) (node (lf 17114800375) (lf 828752501322055700) (lf 17114800375) (lf 17114800375))) (node (node (lf 702640716170477700) (lf 1117015861950873696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132504104607917) (lf 1053967668673855588) (lf 132504104607917) (lf 132504104607917)) (node (lf 9371954918371161129118) (lf 9372063008604333998182) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 128655746220056) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 125357211287628) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 828744803935240200) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 7674728333653995716650) (lf 3473755) (lf 3473755))) (node (node (lf 10671579287) (lf 954863187030343734) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173196812426) (lf 139646433149004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735759) (lf 8781541966586139164680) (lf 140203907735759) (lf 140203907735759)) (lf 9060401163))) (node (node (node (lf 1409359877) (lf 136352327884920) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 119859653738586) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426780905495) (lf 1144042956669141078) (lf 65426780905495) (lf 65426780905495)) (node (lf 1999084) (lf 7305793440084505690132) (lf 1999084) (lf 1999084))) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 303125) (lf 981890284097585206) (lf 303125) (lf 303125)) (node (lf 123709957996704) (lf 134702523645972) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195179) (lf 972874287273082912) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 1117009263874179096) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 123158187999318) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 8191047997842755108872) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 891820490707484740) (lf 3457381) (lf 3457381))) (node (node (lf 123705863938193) (lf 136352328024184) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449747535) (lf 1144039658134208588) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 7305577262904345001996) (lf 62129856716849) (lf 62129856716849)) (lf 125353654517784))) (node (node (node (lf 13221666949) (lf 139646433067019) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 139649520484428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275482) (lf 9150639022727563657306) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 5435957261) (lf 116558702215192) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 8855392018564662329398) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 1071975469308297248) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527668744) (lf 1026943867054456856) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 6912794691) (lf 1053965470992777312) (lf 6912794691) (lf 6912794691)) (node (lf 131407411765419) (lf 828753600028393480) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408241) (lf 122060287705182) (lf 3408241) (lf 3408241))) (node (node (lf 12013838499) (lf 123155772080214) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 1117009263874195540) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7674611223571009454092) (lf 974947) (lf 974947)) (lf 128653330300939))) (node (node (node (lf 1138699) (lf 131950455947350) (lf 1138699) (lf 1138699)) (node (lf 1433767) (lf 136350985551958) (lf 1433767) (lf 1433767)) (node (lf 69825498701903) (lf 9372026976508780085344) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 118759605059606) (lf 3211535) (lf 3211535))) (node (node (lf 14027202705) (lf 131952938975256) (lf 14027202705) (lf 14027202705)) (node (lf 1581231) (lf 8855464076158700388406) (lf 1581231) (lf 1581231)) (node (lf 9003074083391570215076) (lf 6124985639985762959368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 891813892429758502) (lf 3490125) (lf 3490125))) (node (node (lf 720662262378037388) (lf 1144050653250650136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 180325276221448) (lf 1117024661869101168) (lf 180325276221448) (lf 180325276221448)) (node (lf 62129856929871) (lf 891813890416492552) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 8781587036667273412678) (lf 3473785) (lf 3473785))) (node (node (lf 1026915284114751620) (lf 1080987066341130336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1080987069898670224) (lf 8634112170965712289876) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1728691) (lf 7453160227091591118868) (lf 1728691) (lf 1728691)) (lf 136350985551883))))) (node (node (node (node (node (lf 286725) (lf 105565331185718) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 1080989265364385892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 9150639019429028773972) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 1026940571136852058) (lf 1155211) (lf 1155211)) (node (lf 1369155862660497424) (lf 1053962171115716698) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 105785658228184424664121374) (lf 9371981942711529554020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 972885281718435862) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 1035927976698888216) (lf 3422724115) (lf 3422724115)) (node (lf 1499311) (lf 9371981917422762115126) (lf 1499311) (lf 1499311)) (node (lf 61029808136231) (lf 7453151213295266594824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 11544002646) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 1053958868151468108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1071957875511640072) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 999917878491463760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 12885606411) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 981884785868357686) (lf 1515685) (lf 1515685)) (node (lf 119311307530389) (lf 1035953265466703958) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371723958) (lf 828755799856988180) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647185) (lf 1053967664244621319) (lf 647185) (lf 647185)) (node (lf 8855301943827497320592) (lf 1117019162968784998) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 193520556818512) (lf 1103463281693196296) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277089) (lf 972891879056736282) (lf 3277089) (lf 3277089))) (node (node (lf 5704425477) (lf 5771984920) (lf 5704425477) (lf 5704425477)) (node (lf 6644359235) (lf 139650862661708) (lf 6644359235) (lf 6644359235)) (node (lf 16175128805) (lf 972859992011096072) (lf 16175128805) (lf 16175128805)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163))) (node (node (lf 1826975) (lf 1116992773615976502) (lf 1826975) (lf 1826975)) (node (lf 44535388872717) (lf 1080983764853276748) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 999917873659625480) (lf 140203773485263) (lf 140203773485263)) (lf 10470088728))) (node (node (node (lf 4630618117) (lf 123151745384459) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 131954281644144) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930389) (lf 8486511200076538052698) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310388959) (lf 972886381095862292) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302663) (lf 1117021359777448042) (lf 1302663) (lf 1302663)) (node (lf 1396146124410372118) (lf 1080969475899916342) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7181475939) (lf 1103475377529241626) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 999900283084193824) (lf 3244337) (lf 3244337))) (node (node (lf 84023517438318590189256710) (lf 126450683002904) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5167947781) (lf 136352327729238) (lf 5167947781) (lf 5167947781)) (node (lf 1630363545429098538) (lf 828750301493461000) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424615) (lf 1071964475802632260) (lf 3424615) (lf 3424615))) (node (node (lf 1008911880453079196) (lf 126454307012684) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 1080992560946430028) (lf 7449731143) (lf 7449731143)) (node (lf 202317723467824) (lf 8781316788803793485836) (lf 202317723467824) (lf 202317723467824)) (lf 136347495104523))) (node (node (node (lf 319495) (lf 1035944469373550603) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1035944474071318612) (lf 7449485359) (lf 7449485359)) (node (lf 122610245001371) (lf 8634103170363527299168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 131951865233432) (lf 5436088337) (lf 5436088337)) (node (lf 12953526455) (lf 1080963973643943990) (lf 12953526455) (lf 12953526455)) (node (lf 195719848542276) (lf 5460866824533992112136) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 118759605174308) (lf 3342663) (lf 3342663))) (node (node (lf 10671595675) (lf 1035953265466703896) (lf 10671595675) (lf 10671595675)) (node (lf 113263053914246) (lf 1053967670016032868) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071985919098699946) (lf 828755799051681800) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091))) (node (node (lf 15235113123) (lf 136349911810134) (lf 15235113123) (lf 15235113123)) (node (lf 7583965261) (lf 9371927890719907987540) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987)) (lf 12886310923)))) (node (node (node (node (lf 286731) (lf 981884783385329718) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 1080990364876013670) (lf 15503646887) (lf 15503646887)) (node (lf 14295916739) (lf 9372062998708729348180) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 6493974571253223391252) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1026943869403299936) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 1026943871886327904) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862875) (lf 9150666049822886068324) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 12885524504) (lf 10134659219) (lf 10134659219)) (node (lf 2089119) (lf 9150666024534118629430) (lf 2089119) (lf 2089119)) (node (lf 13208400238163494748198) (lf 8781316786604770230280) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 8191237165519779430438) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 126455381196902) (lf 2080595991) (lf 2080595991)) (node (lf 120410416439491) (lf 119852807929932) (lf 120410416439491) (lf 120410416439491)) (node (lf 110621361578709332299202606) (lf 972885280778911752) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3441023))) (node (node (node (lf 1597579) (lf 125357211287559) (lf 1597579) (lf 1597579)) (node (lf 1450121) (lf 1053942379906416694) (lf 1450121) (lf 1450121)) (node (lf 1098997070630109332) (lf 1144039658134208598) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 25233924214) (lf 7674638249566820237332) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 1117018059967332363) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1144042959756312682) (lf 12282388643) (lf 12282388643)) (node (lf 193520556703776) (lf 1103490769484300296) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162407) (lf 828753601639006240) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 126450682920984) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1026937276158738516) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 6493947543058389352456) (lf 1974503) (lf 1974503)) (node (lf 3440993) (lf 7305793455477668479024) (lf 3440993) (lf 3440993))) (node (node (lf 10625756950164884619280) (lf 12886179926) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495239061920104460) (lf 1080987063388209228) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762366017742) (lf 5903624713299868942348) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 9060319256))) (node (node (node (lf 10000343173) (lf 128649974611979) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 11543429196) (lf 130303739125925) (lf 130303739125925)) (node (lf 16644833497) (lf 8486529214475047567450) (lf 16644833497) (lf 16644833497)) (node (lf 140204243271902) (lf 8781587009179482718228) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695903) (lf 1144046256076603504) (lf 1695903) (lf 1695903)) (node (lf 1396180759362191382) (lf 1080963973643862070) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15504023779) (lf 1103490771497566246) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 972885282389524512) (lf 3473717) (lf 3473717))) (node (node (lf 100065692762246) (lf 139646433148952) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377182341) (lf 1035947773948379226) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407546245347) (lf 972865489569316872) (lf 131407546245347) (lf 131407546245347)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 139648446742604) (lf 2617548835) (lf 2617548835)) (node (lf 14966989007) (lf 1144046255204073548) (lf 14966989007) (lf 14966989007)) (node (lf 16175194321) (lf 7453178237092054122508) (lf 16175194321) (lf 16175194321)) (lf 11544002571))) (node (node (node (lf 1368199) (lf 119855827861590) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 1144030865128407124) (lf 11879702699) (lf 11879702699)) (node (lf 122060489179290) (lf 8634112177562782056544) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 972870988067061782) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 11543347224) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 8486484158687564480566) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848296484) (lf 7305541231908302716936) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 7674737337554715590692) (lf 3162443) (lf 3162443))) (node (node (lf 14698127515) (lf 1144039658134208536) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 1053968769527660646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 7674611221371986198536) (lf 16175177957) (lf 16175177957)) (node (lf 3506547) (lf 8781587035567761784900) (lf 3506547) (lf 3506547))) (node (node (lf 6778298373) (lf 1053962170041974874) (lf 6778298373) (lf 6778298373)) (node (lf 101553901350691461298487312) (lf 8855446078252865290324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 972891878117212172) (lf 2007251) (lf 2007251)) (lf 119858310889479)))) (node (node (node (node (lf 548899) (lf 1080963975187660854) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 1117021360918298730) (lf 1450151) (lf 1450151)) (node (lf 981901281160872082) (lf 1080983764853276758) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 7674566191972782178324) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 1053965465221332999) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 1117015864433901664) (lf 11879686289) (lf 11879686289)) (node (lf 1144037465621479630) (lf 9371999958209550696550) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 123158187999256) (lf 10403111059) (lf 10403111059)) (node (lf 12953526433) (lf 12885606476) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 6124994647185017716744) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 882806693443436586) (lf 3359067) (lf 3359067))) (node (node (lf 10805829783) (lf 139649520730238) (lf 10805829783) (lf 10805829783)) (node (lf 981897982089117834) (lf 128649974693964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090831) (lf 7674737322161552801800) (lf 132507192090831) (lf 132507192090831)) (lf 10470088715))) (node (node (node (lf 7158066364012550996100) (lf 131954281152523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 12886310988) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232641470487) (lf 1144040757645852758) (lf 52232641470487) (lf 52232641470487)) (node (lf 16711884985) (lf 118759605043220) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 1080990361923141643) (lf 1187979) (lf 1187979)) (node (lf 417829) (lf 105565330702390) (lf 417829) (lf 417829)) (node (lf 123709622460577) (lf 1103463281961631756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 828759099197227040) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 1026937269984591896) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1117009268706312276) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 7453178234893030866952) (lf 2040037) (lf 2040037)) (node (lf 3375461) (lf 7674737344151785357360) (lf 3375461) (lf 3375461))) (node (node (lf 106113677910173) (lf 126456723374182) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436465227) (lf 1053967664244621388) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762097385646) (lf 6493920523659648335884) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 123154362794008))) (node (node (node (lf 11074117765) (lf 136348770959436) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 128654404042828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 9371972930014716657754) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 828750302432985110) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 100066027552792) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772475619) (lf 134703463465030) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 972886381901168672) (lf 3408183) (lf 3408183))) (node (node (lf 13745439023113) (lf 1053962166686400536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 1144034165005467738) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307900137643) (lf 7674584199774221926408) (lf 130307900137643) (lf 130307900137643)) (node (lf 3309935) (lf 118761215950928) (lf 3309935) (lf 3309935))) (node (node (lf 6644097059) (lf 1080980469271363668) (lf 6644097059) (lf 6644097059)) (node (lf 16040714443) (lf 1026937269984608340) (lf 16040714443) (lf 16040714443)) (node (lf 132507057660081) (lf 828753600296828940) (lf 132507057660081) (lf 132507057660081)) (lf 116558702633044))) (node (node (node (lf 1677860873) (lf 126452897726550) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 126455380754518) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 9150639026026098540640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453))) (node (node (lf 14026940553) (lf 125355869110296) (lf 14026940553) (lf 14026940553)) (node (lf 12013887643) (lf 9150593966940080570422) (lf 12013887643) (lf 12013887643)) (node (lf 15906676901) (lf 5682263782215928414216) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 828755801064947750) (lf 3391821) (lf 3391821))) (node (node (lf 88521223397517) (lf 1117021358502264856) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436383241) (lf 1080992566315188330) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 8191264204709729747014) (lf 3408249) (lf 3408249))) (node (node (lf 11611185285) (lf 1026943870812586080) (lf 11611185285) (lf 11611185285)) (node (lf 123159329751184) (lf 8855464092651374805076) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (lf 126455380754443)))) (node (node (node (node (lf 1204357) (lf 12885524491) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 1144050655263965304) (lf 12416589989) (lf 12416589989)) (node (lf 186922681647124) (lf 1035951066443415638) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130743) (lf 7674584206371291693076) (lf 16712130743) (lf 16712130743))) (node (node (lf 774698310208405636) (lf 1117015860944044043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 1117018063457157220) (lf 132503030833297) (lf 132503030833297)) (node (lf 1144037465621381278) (lf 9150666053121420951658) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326235) (lf 882806692369694746) (lf 3326235) (lf 3326235))) (node (node (lf 14161240211) (lf 131954281152536) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 126456722931788) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 7231799291609604079624) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 972885283060613162) (lf 3490139) (lf 3490139))) (node (node (lf 1302683) (lf 100066027814966) (lf 1302683) (lf 1302683)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 7674755336560062316552) (lf 140203907735727) (lf 140203907735727)) (lf 123154362793995))) (node (node (node (lf 2483101701) (lf 139650862661643) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 123158188621920) (lf 11611234467) (lf 11611234467)) (node (lf 12618104422856248672326) (lf 1117024657037197398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087))) (node (node (lf 1695889) (lf 1144040758250029158) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 1008911881861857334) (lf 169328146415636) (lf 169328146415636)) (node (lf 1013431976446263456) (lf 1103489670777962516) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 882806692772347936) (lf 3244331) (lf 3244331))) (node (node (lf 47830836387863) (lf 1144030862041055256) (lf 47830836387863) (lf 47830836387863)) (node (lf 5704818755) (lf 125357211287638) (lf 5704818755) (lf 5704818755)) (node (lf 61030076801099) (lf 8781343808202534502408) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 909834889216999492) (lf 3506533) (lf 3506533))) (node (node (lf 123708011454621) (lf 139650862907518) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 1053968763756265548) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713616) (lf 7453151215494289850380) (lf 202317723713616) (lf 202317723713616)) (lf 126452897726488))) (node (node (node (lf 13221798021) (lf 139647305891916) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 116559775973460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224209946) (lf 9150666044325327929434) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 972865490508840982) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 10469687320) (lf 2214731785) (lf 2214731785)) (node (lf 12282290327) (lf 9150539923744552026166) (lf 12282290327) (lf 12282290327)) (node (lf 15772442787) (lf 134704671522884) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1035951066443415576) (lf 1269787) (lf 1269787)) (node (lf 5839118407) (lf 1080987068757049440) (lf 5839118407) (lf 5839118407)) (node (lf 1071986469458690250) (lf 7231871349203642138632) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3441009) (lf 130856380727406) (lf 3441009) (lf 3441009))) (node (node (lf 15235063971) (lf 125354795368534) (lf 15235063971) (lf 15235063971)) (node (lf 8781650092566125297862) (lf 1144030862041071700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 828759097855049740) (lf 974931) (lf 974931)) (lf 136349911810059))) (node (node (node (lf 106507) (lf 136348502523990) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 139649520484438) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701855) (lf 9372063005305799114848) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 136350985551896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581215) (lf 9150611981338590085174) (lf 1581215) (lf 1581215)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369))) (node (node (lf 87971467575444) (lf 100067102130230) (lf 87971467575444) (lf 87971467575444)) (node (lf 1663051) (lf 1144050657679884408) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 909828288926007304) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506553) (lf 999917877820375110) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 1117015863360159840) (lf 1368103) (lf 1368103)) (node (lf 131956429430928) (lf 8855473099850629562452) (lf 131956429430928) (lf 131956429430928)) (node (lf 1108019663920054450) (lf 7674521155976508391444) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136350985707640))))))
set_option maxRecDepth 524288 in
private def p31276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c3a547438f161d0a36ec6dd0eb11ca636e87288e031b7438047278e4e1d5a356c7270d591c963aa87248d4f1d5435346538f0a194a2f4c7710bd11db63b785e88ecf1db42f446578ece17a200cc6570031195632a80188ca7194c00c46518ca20062839c0df00c641ca807c067201d42c60c490b0a10b0f348424fa980e23ea27dac0fb1f690e5e04683968147021c051409f810e027a1ccc08d07310e76046839c842301bc108424581160912217c605085d054e03681528143021c050414d80da053227ec60309f910d6302843488631814218442d8c0a10b2219c605086518e630086389f3302247cc4173811205ca1b5c07106d50db6038836c9f8f0cc47e350b580a63ee20f0c06f03c142ce1409064a0e741cc03c50b1810204140b050af89ba00da856c10f029f01b40a7505d81c24172855c19702a301b40a8503b81da0276043809c8d771aec11e46bda0761af203dc04d00d601ea854c4f906a90da6012803306d1429e25b83fc86df01c41b750a58c6e113a851c4b32143066c24f509f9f9e127a84ec56d04b5426e07d83f88de71b7437946978f061a5a84cc07f01b601140485097820605540a250958112068484550938066007c1ab5091806a0d627d6c0531f59423e1ec85248d03036c806420780ce081a05ac6810169423607e83cd01a5422e07e9089879e034a843c29101a51b8634c86e0a10b01bc28e836c8e8b142c3b48744a06740cc05a500f84d2403a841c6e10de31e14378439b811a0e6a14fc29f01a540d605a9035028d0e7e046839ea1030f3c25046858d0a02d283fc06302b2051a33dc67b0169404680882068ed31e1c3b485e8a0fb0384806502380c6408a820c6690d8d408e01f80788d27056406f82650d251ade031902e8d27018c34987270d6e0814009800720451a4e031866d0d264102819d033041141ee347869aa057006405a902b0ca541e6087907780da06940a65075821e052a373c6dd0dcd414682880b48cfb19f405a5073a0c206b2838c40708ee1172837c47718d908de0418236a0db1c0436e86788d831b043938676a0d7182423c8660a04b40940d85069880a402a32fc65f0e150ffe1ff84a89fa31e3438cc7870e311de63bd87788d071a0c05a47058f0e1c1235dc6bb1fa20a12833c61308f619123b0c0ed0ec11a1e34387850ccd41961e880d2813703ac04d414b80da068c16a814aa0c71e0c35d46b38ee61aca830c6a50cd31dcc334505d80ce41720a4c065016a40d40a4505f81f612dc0e5505d807a01e2338c7850ce11b0e3618286a0933e7439b50198bd2406439b42398106019c0e9904904721ac482dc7850d7940ce81986b2a0b306fc18d505780ce412282ac18920a702d404990518cf61e0c337504f81b60a1a04dc087009a026a826c04d009e060a33fc67f01691b8e3b986e2a0971adc39386e4a093074c1035047864610ec1b2504581a600ac0a65043809e3ee2820c079000a051281fc091050a40f6338903b8f0a1b1281cc08d206f0f2c06946c98d9202d2347c7730d1d40d634790338ee619fa364c6810d22051232cc6590d911d86043817b0ec11a2e3c1868aa063019401f80df02b240be03c8fa1816a3e84332469d8eaa1a7280fcfd305091abe80f86aea05b1e0c35746998f0a1a62815c7850cf940a635081aea04f03940d69025816a3e843505023828a01e4810c68b203f1e0c332501d8d46406e3c28686a0331e2c3b3501781ca403280ac6590d6d404e3c6874d8f0e1d32808c6b7016a1964341500f83a60812806c2850d8702d43618fa18f0619ea3b0c0550135197632e876080f703ac03d46db8c123e82330c3eb1fbd079633086da83c7078c0f285fea017107c3c4c70b0c5e197e32f877e8cc7198c3c450098c1618aa803c6090c891b363c386cc8cc7198c3ba862ea00b185c1b1843e85d3187c30082e90c71400e304862ea0033f2401b4fff8e0e107a7fec6150c893fee39584a88dab1e2c36a4ff9894e1c143c3872c9fef101c22e4ff582820b2a3b5c76b0bd11c1e3bd87069fe70c5c31b84c09fe31c0c38bc78b0e2d3fbe0df84c08cb7196c36c82ca9fdb17a438d877b0ed53fae21f870f8e060a963c5870e85270a9414980d29fd3172431e4fe78c363f960a084409fc719042df8fe18f121e2c3ad4fdf8c563f7625383ff8ef21dec39743f587ea02fc1ff4fdb880610720eec01f00660d4a0edc1dd03b60be27ecc2f90116076c13c82449f5f0cc47d74fd7811a0f4c198839e9fab043c0974fd38d5e3f463c186c29f9f02fc06781c486cf01c41b346918eaa1a427e6c3690a27144c28d85fe9f97031406580369f9307740ef85fe9f8f01c41e983669f8b18dc2284fc381e6065c0e14fc187ba034a7dfc115082d3ef60cd84989f770edc1f74fb981e61c86035807a839b1e0c39041c7839a02ec0e34fb78c02187431c4fb5896a3ece1e783fc9f631874310853a9f5f02341e983969f5702341958faa893701c41948368892f126c06784969f5b01ac07b807a9f570f2c1cb4fa9879a0d9a7d3c62d09d23e963bb87398f0e1ce27d1c38508c1047e08a811f02fd3e8631686431f3f1dd47cec78b0f113e6e306862e9f33047c0b94f978c1e18ba13bc40f082200da0f0c1e104ee08427cac4771f27101c22d4f9187ca3e327c7c3e707d62ec27c6c36306f1) (ReplayFast.packedGroup 6 0x19342da46bd84c60a1435e8236a337098c0e8823ca33340f414351978b7a0a2a8cac19d022e054a1d6c3d30759464e38f87930e3a1d442bd854523231774320518f85e643ea8c6c25301de027a8c4c17f096611b28c0d1810635460e1f48fe2a30343d42605169898a13a28afc403083d45663a18736a297100c8a5515588f6419c254c4a9229f1ccc3c9514ba0ce107c383878e826b0a5418d4131826a007c09851418af6190a7ffc1251ffd44de13c831291771d4c37e915e916f12341cc48b5881a10b2451c4470f491fde2b4863c875b0cc41b7435b8fee0eb445d860106b6228c426c5730c790d6e1d688bb0c02021403f863d0ae215b442688b7116a0d141ad48c189ce1bdc3a743ab81f6072a1adc3e707550d461a8802306b50eae1d591812291224e38e86fb07611e96206842e875b0eb43bb9182875b1d341d691370e32020404288c1112618f42f786050f4a4562460c6ef22a9219e38287390fb7139c2f1841c875b230445188b70dde1f6c042807f109a0eb4433834b07610eb638c86ef010a01fc8b48433067a0f9c1d6500b881a10ca460d1830eee1d34444914111820214041856f0ad6462445b48898c0618f243cc16f030520ce8c085488fb720cc3ed8889024218f43028fff10cd1f6e3ed8833a296453a3edd00b10f2224c31e87a58f4a01f4040807f10661f6c3fb816f08da32e417f82fd091a025c069518b84820be28a5d141118218240428083229622d48a38548a01704848a088c10c121004206900b10cd462645a85498af615228c3c4d10abd46162f8863c90f321e4042807f23061ddc37783af1099460e8a09003118146063a586f4a2ff1c1423d917d8e5a129a8bdc16f08d945de23c845ea2d302040428401081a45a243cd1411182182443c913b0e5d21e68bb88789fff02040429133080a3ffc38d51798ada18f28bbc4a522822304304862f228223048bac60922e71dd47ce864490f321e4254517185460c6a43cd141118211ec43c516f8eee18ba269c4d509a600da8b6c40d08d50a7e2fa846a851f0a3c14f516b8bd618f28b4c4611111167e2cf859d01a6458c8b3c3f3097945962cf80d2a2c706f40dc80d2a2bb1d4c37e915ca2c315ac31e515f810a01fc8aec3e7075d456e2a8863ca2b322248998866a2af09042b05155810a01fc42683e5075d454e37d871ca2a30a742ed514f916e15c43fb514d810a01fc8a1514b8ada1fda8a4c085010644d28a3c62b228b1de43a7514387d20eba8a0c301106544fe838913d8e3644ee3bc862ea2730f3c1f980d2a26f0214041856f0ad2228c45a9135898e152a899c40508c11b9603386e50dc64054007c67f001e081a898c085078619ea897c08701da034a0d6c1ad21cf439c048512d80b20272844c19b01f64222895c4d70abd44a679c912786e63cca892c3d10b65448e2328f988d8309a40e986c0a1c315ac870512181a20fe288fc199039544760d1814ca15f137c8574f7788a61262290c52107760f147ba45219f0a0ee47bb451f8a3e14842ff511b89c217fa2e6c5cd054d4466302863ca22f06640e15115866a0ccc2ff4fc383063f0a889c73b0e36116a888c59d0c9d1abe0e790230d5e0812887c3bb0cf544361948fa8a21701b40d180d2a21312d40e551078b4e193a882c5bb0b19440e2b485950ac5175e2eb863ca203035c87fc03b00f143f608481609f8b12dc7e250fb86260ab417c50f98d321a8c0d650f785fe034a87ac273034e422a7e0c1a71f8143ce07a8720a1e316dc2da90ef89ae1592876c59701a542ce0d1806d216543ae0198366a1d306bc04990e78ce21a8a872d04706ad43661ee90d89f830a047e050e387b20db2870c4d10ac9437e087814ca0c341840d750dd8652436e1ec8366a1b3193486450d7828e1a4400c50d5a1a603b41fc50d38ba618f2868c32906cd433e0fe90cd806a0d52865c6010c7940a633d9028a1930a042db50c7806207f235dc0e104c6020c35d50c585aa430e0d18150a183095431e50bf9f9207f2028c0510e4142f60878152a17719341408312a17313e41ab47158e2a1db285bc71708b5425e3348078a11b062401e9072a0ff03c404f505589f20ca41ab478b84c6020c3c380070f151b0604886c10479414e8108078a08f0cbc19685fea07f1ccc253503b84ca40ce06d80450f0d40c607d83f6a02301540bd903a9f9b1ac482d823c8f17098c35d478780fe40fa340c07f0d011e1603f90528f07019c808477b80ce40ca3b9c0d920a91dc60388fcc8edf013c390476b831640c23b1c3c1208d1d660c590968eaf01c48464755831641fa349c18b0d2508e6134823880f3018c03c416181020582102c067040905960408164812301fc0484389810a0e221b2c06906c9058e04081628413019c104414780ca051a0a2c06502890e1e0428386871702141c5409380fe024a04ac07f01291d1e1f483a8847b020c11e438d810a0e3211dc08304751cee3bd876a8e6b1dec3a347138ef61c4a36cc77b0db11a563bd86948def1dec39d46ef8f0e1bda32ac7730ca91aae3b986aa8cf71e0c33d46518f06194236fc7830ddd1b4e36f86d28e671cd4399471f8e6a1c7a38ac7350e291c2e39a870a8dfb1cd437e46ed8e6a1bb23a8c7630ea11d263b187488df71d8c37d46eb8ec61baa39ec7630e79195e3c586568e97)) (q (ReplayFast.packedGroup 6 0x4ace94a92b3252a032c05c92b4a5671efc038845108564aca95bce7702b23afa95ac3f71ead4ace93e9266a17300a400d90b8a55318c432f8fdaa52b4aa41bb929507ca0fac3df8071089e3d94014801b10a214d41aa52b182b23b2a957c4f50c794ab6038806d1cb6055c70a52ab8c121902954c071252a01ac9488d98a54f103424c529587d64a541f28850a54b0c5c0e552a38a7608b411384ff1ae63554950c1cf24b94a7e014801b0ade0d5294ec42b08a14a561b8837500d649a46c792918f7e113a945c0cb0052201a935c323070d472e0c791caa4d300a400d926b0a6a0d5a1c1c06f00d635940308da924d209b41c1526ba4d64462937c63d24d700a400d881189ea0d52403c56907311efe06380b900d61efc40388110c6e49ac0e5926f06ea0dc46bd842b102a4a2c296926ca4df18dc9379290a4d701c40358029003649ac94a8d7ca4d701ac014801b06ea0dc4935529ba52635f2408c81125221efa94cc4c509cd4a5e1bb8e82a52b14dc1ab9292a52314e4945526ba4d635ea941c06b1af5205e038881710fb0dd41bb8e3c902f01c40358d0506e2340a40ac06d00d64a0a408c2fb100e18dc3df929110220dd41bb807100da39e479e8157085638ca408c8070c6e1efc038806b10220fac43e9295102e14b440a83631af94a560a0929490fb14e443e5295900e18dc036806b1a392046408887100da01ac0a08d1c827304f409c902aa5270dd41bb8f3ca523112c403528f86ea3d3a943c1250845201e3df8e6d250e0bb417588069cdb01c403588779b4e0dd47bf4807818e02e40e5806d00d614c429c928b1cda4a3c6938807028242ec9348876a51f01c403683751d1a056476b528b8f6e0fac3e14203a0461994101867aa4d301c40358da90a0e366275ac0c700e23de428390bb1f111efe934928f2516032c06380b900e201bc036806b039608b411385310a720ff46d08e911e2a3de47798edb1e76056413287950f7e0d843b54ead9cca35640ac8eac9cdb01bc036806b1aca39b40ac8eb4a51f0bb4945528d80d6369a945d269250e3d72944c0cb01720ff47c352878196031c31c861d093d4a0e72b92831a0201b4035928582aa3472941c06d1cae01ac6a34e579cae05640ad8df69caf38440ab8e56a50334940aa8d08a4ff055c73d4ec782b23b1a93ec0b901960fda70dc15702b2386a93dc2ed039549e66c28e7f02ae38e293bc5811f1549d6322903fa07e1e4a934c63724d149ce0b7817e8e571cac7f3527182b2056c6ff468782521a1c03c47d78fae1e9a934d269019602e4038806d00d614c429c83fd1cf63d2c6c0926d02ae38d42159264a4df01c4036806b1cf235f40ac8ec0a4db1efc1b187b2a4d3032c05c8029003614e41fe926924d714dc1ab526980d6360403892679e9649961b98f40a4c748648be52618c2e1c54802472b854a1caa8fec0cb017247f2387c40324be1c3c7f3525f824a457a92ec2650f05496e2fc85fd03d149660ce814ca4af073c92ac26d040d494e2168132a4a3008c014802f006a09dc218524f9f960dba926c3db06dd492e05f80bd0c9a16e2924c32b072d491e0828164a48b115c0b2524380ca064c3415241867217fa91fc0b9016e0cac02e8036a47b01741aa523b8a0e150411c5239869e016c27e523787ae156419c8398a46b1834307830b15cd48ce8b184bca4631d4438e522f91c204944e847d7824a1f5a822c06d208948b63bb873909cd48ae2cd92298c42193a913c61f05d618e2386c34908461c24386873d0da613b4912c5e5057d488e1a49221898e139a90fc34509cd48760cc91a8a43711e490d85e30bbe15148098640a43711e48c9920ea4330d2443352178bc6106c2765215830205fc02a809ea427131427383a924231bf439f48c1898e23042a2520f88f2116a906c57909961512877c08d011643ba905cf471b0e0dcc7a852099aba3bec1b98efca40f3bdc77f85411e0d1d7e37b875ea40b048415f52038242107a900c3e70b7d47fe046808908dd47f62e783fca3f73e7432151f9869647de3b691f58e1610728f9c5650ace15a42db51f18aee190a8edc08701160a748ed51eb810e02248f543838b1e1c9c341438187020e0c81551ef898e13a28f6c08d0112123c23751eb837e06028f4c3850a89479e1c2845aa3cb101420f51e3811a02248ee4ff58c363fd28f0c3850a95477e04380890301477620684708a2314442ff51db8ae2096a3c0c60f0f01196e32d878e83cb07941654781859618bc0f2c1e50f01476639d878ea3af40840a251d580b2027a8e9c5dd0bc610fa0f3c5ff03ce0be28e8c08304c61a0a8e7c49f01760fea841c3bf06460d94841838c8ca3019c0e78650a39b0f0c191850706c9472e0849034849303bc124809ea393184432151c781f247160cc80d2a387066c06951c19e860ddc7ab51bf9c6a0ddc71851bd87b60db28ddc5d9079a0fe28dcc4c71f4d46de2778fa50c5946d626384eca36746a4069808905f146c632e877c8bc33f4422e42cf81f603b46e042c7858e178416751af807646b61d180929d0f0ddc743507b82ae41ea8d5c05b026543f60c790fc8ce7425c33951a9811609e406951a781c201e28d2c103021236b28d1c09f0ae20fea81ac065206941ee081818f02c241ec0a351a183a208da8cfc4d90c4a17fa8cec0bf017a) (ReplayFast.packedGroup 6 0x1c46be86371b3601b469080cb018e12843da87c502820c2c40c47b58c1a18ac3ba82a5087e101c3da81410616203a406c7a9058a01ac0388d7d0c6e366c06580c7101a0b04250830105dd203641c830b101920e606580c709411ea6162806b00e235f431b815d1b36123c3d4887f11021eee30486948f5301ac162807100da34846be815d1b3618dc24787a902821eec40c883900d601c41738d7c8f7701ac162807102ba366c2598d4b0c1a18ac3be87750e923e7415291d300d601c40378d611afa1eec132889b845a35d23ddc06b00e201b46908d9b0f76057424780e7031602ac0308645204a0ef41f1850b119a14bc45f47bb80e201ac04280811b2a119c69a47a98f8a1ecc3e5860d0d2b45cc80142c582ba075c038806d058a0ddc1b98e150c0a111c4478f7b1d1612cc76a81590f8a1ecc306862b0eea3e74152843f080e1ed424786450f95170e06580b90873174c1fc42c583ae0574055889b096212cc6f686951c2a1814223842b0f6618f43e2860d0f2a037c038806f00da1ea47b18e851e160d8c1af84390c561df43ba865d03aa0b1413682651ede170c2e487c28f5318341ba862b0eee1dd439c82a523a6139c3d487ba9c2b009400d81328f5315cc3d44ded80e200a400d88451159343e76183751d8122b676583751d99226e014801b113622b41ba884519fb3db425b8ed0915b01c4014801b108a3d9a44dc071004a006c44d8f67085604ca44dc0df0d2a01bc0368375113622b4223842b0f661e543e28e891e8a3c3c1b1835f0c1a10e4315877503aa0b141328ce1845a3cd2456c0cb0172227467086aa913b00a400d83529137037c0368f6d1d2610ac0c590b91dea418481146958052006c34a884588560d4a34ac07100da1a541ba8f671d0612cc95846958d2a3db474284b302b23b3234ac4b1096e3a240ac8ed08a133d042588f4482bb4a4434a80ab0f7e227406580c700e201bc2848375115a33f444888710c1a18ac3bb877d0e7219740ae8845093e188429285770b3616fc44d48458a5e4a22284c69501561efc44e80cb018e01b40358da71a4e142467e889110e2127c21e864b0c560cf4038806f0eee1df439c86eb02ba0df4292859b108933f61b188708a13032c05c806b1b1e0dc428448ad86e60dd406580b900de3dac78692bd115a0ff2422c89b07ce211234ad29100e201ac6cc8695019602e40388f6506ee4ae234ac0ab0d2a075a0bdc0c7017201c40e2817b207637b234ac0cb01720fdc014801b06a610ac1aa8695108933e6038806f1e251a56038853511360f9c7bc41d7815601c4014801b03ae1a54722881719f221141aa83e70a6a226a67cc1d700e201ac68286951c8a391c724806d1bf612cc70a8159102e00a400d83550f5e0f9c29a87c28d2b01c40eb8cc1111d0c9625883f683af075c055832524fa1a52456c5070a5e224234ac375018e02e40368dff1c6a1edc0ac92a51c2d0c960eb837306ea01b419286951c6a392c31b84b31c2e037c938806f1c4a01b46ff87b30f2a1f141b18439087a0d7c315877503aa0b141368e4f0db638ba34ac0cb018e01c4037806d096212d47208e011c32056493686950f4a10bc25085f50bf21934292488f819602e4355d0d307f11a56014801b0a560d5a192c06d1ca239347018e43096e386c06580b90052006c1fc83550a4e49b2161d0210ea9075e0358d0d03ae1efc2278d0a83af01ac0378cfd00da33d468080cb0d5633e40c58d0b0962342440b83b906e2039c31b82c306c610e421e81d7064a0b1404280811a0e33dc193c46724910c96035806f19fa09941168cfe83af01ac6858d010c6e01bc67e81cf03ae075467d87370eea13e4275862b11590b160c5878283ab075c0ea8656858701ac0378cfd00da33d4030879d10fe005403586951a1d0056283826d0cfe1b8c1b28015064e0c940a482c505861e5e31586570ee91aae2598d0a8d2b1b6c326888082bb0cf426184f109ce223a055c0cb017201ac25192950d5602ac1fb8d088157128c355929500e201ac055927d1b2d02ae0ae92950d5602ac035927d044e355a0aec7bf0d5601ac2278d8281571aac3df9295015612b4397869502ba1de431887c48a130fdc6d040ab819602e435583f7015514161be86ed0efd02ae94a806b1b4201ac94a8da31b021efc94e8d8d063e012c28280ab045a35da055c06d00d634940c5806f1ac6073c07280ab02151416035807f010233c469c81790f2d042e13280610cfa1a0c92e8653202a1424282810b021a081432b81390eea18ac3e240ab80de01ac6b1826500da349406580c700c202ac1e38361077e36941038d9f0d62194c0848d3908ce4ad6326849c8d574a44355477381021dca355d295256a1aaa959c6f10d613ad61168f3a9173081c1608eb48d571aac95992950f7e032c05c88b907fa089c779822d1e761f1495dc06f1e2a09940368e91018e02e40ac8edb038a05ec8198dee91734aec3df852f11720d8c43f52bd9ed647f47b952bba52a032c05c807125730fdc7bc4e2f8c9a1f2a355d295019602e403886ab07ee3912355d2b3252a00a400d837324fa38fc35583549c3f031c05c81ca8d5701bc71284e309f2387c01f81cf03e21aac363822d1c5e03841328284a56b3f743184cbf8052006c302860306ae32fa959d295019602e495983f71c69))) (q (q (ReplayFast.packedGroup 6 0x3306677880b819602e440583f8997f02ac23a81a9002a12f4653888e996b01b40358d1f19570dc4692481780d6205c6844ca780d6009400d86050266329a430d1b10b7d1f4e430834310811f0606580b900da01ac6548d1f06e21aac69245c3802a042c038806f00d635846af83711ac601ac0378cab111d005606580b900e201bc00a87c106ee170c7888ccf0d55170e00a85c300e21f4c660863c917f056435dd06100f1170e3e08377002a01c445f86bb039e170c1138eee917f1f041bb810b019602e4038843924cd209633280788d7705ec31b80ab019602e411686bb087211d425e844e8d771f041bb801502f601c443f8f370f820ddc036801500e205ec43f8e8b015611d4065802901c2099435d882509fe14ac10390150f46490c1e083c90a423df42a8839890ff12dc93e47a38f460d143cc46bb819201c401385d30ad215c42e4928b0d75209606580c9017201c401480270a7615ac2b983f9073216cc35dc2451eea3df435d8f228f830054085817b015601c479e887f214a22fc76587c1062e20923e0c0ab02f6042c00a80711e7a38f443f90a51ec622fc7658cdd0c7a0eec071806d1d06064c0378f090f8205041168f2f04ca32d410281cf044e3ba265ac07100de3c2413280610d66405433f91d100fe3c6c6f582510ec11aee2a086ba8f83042c00a807110fe3d8c66e863d0192009c65a85690ae2172494587c1048a3da47b085411e3532d63e183e70f5d22fe23a81a9097921fe06580b907ee042c00a807100da3a0c0bd84b71d9605641f08f3d06f218dc37587c50f6b1df4318435d88761eca03ac22d1e6100561ba8373021602ac06580b900da00543d9926d08763a1429783f8802b02ac0bd810b06e60dd41ae87b5019602e403680150d563a1200ac07702f622fc31b844f06ea0dcc05583c5021601bc0c9843b02b21e7443f8227045a00547858eeb1e62073c03a4015819602e4037806107f2173c25b8eb1002a3b4a45fc37506e6042c0bd80cb017201c403692671cee22fc1fb8159096e3afa1aec06d1bf210ec1ae48bf86ea0dcc08580ab019602e4038806f00da499c73b8efb07f2386c2ec8f2686bb0f1406580b900de01b40308cbf1c7e37e4711927d07f2064c25b85d91016384c7168dbb02b201fc002407580ea0d7492e420184ca1b0a085c01b00520d5427a8e1480eb09940708061000a19fc03a86e302160d9400982010291216e0e7820490a705dc04e479f8b02142a1c0cd011c660dd471a417b815611d465a88bf10a637b40bd83810972031c05c92a510b505ee4298e2500e233e423a806d1ef23ce474683bb04ca089c77884b902f63b5c252879f0ed53896429847500de01b41ba8f151d223cec1138e1b1de612e495d48bf9c4a22fc1b98883111d38960388ce3111d386e1e28061032610ec3ce800581c2099433d90350cca001403c4d5780d632cc31e48bf917e355a70ac2c50c7922fe45f87b521a533ee113804519f537b60388d571b27391c1ba8e4a9aaf01ac6854cb580d608b46c180711e9a214c1b98883108a3d0a429c07110a63d34438c3751ead216e036806b1a9e368469384a5087621c21c0c07100d636620ebc22d1e8502ae1c080ab03ae216a658c1d30f05216e1b98883111e216a441c2c519bd216e1b983750052006c672885b1ed502ae0eb8381015601c4014801b1ef2338c1bb885b1ec90576134905681570e040eb806d00e23a340ae8883096a3b5c0ac80df015632c47b2804100f201b40388e8d096a3b5c0c5815901be4182658c1d700e2338c42248cd819602e494f83f8917f02e406583f8910701c47bf48819f3e3ff21c0c1d700e201ac1c08d9900d600a400d8cb31b420dc46c7885b902218f2429c06b1b050e060eb80b901960e041fc48458172032c1fc929f0c79206605c80cb24d20fe21c0c38121a5202e00d907f0f5315c431e438180d632ca162c02900361814301835683af057416281d7096201ac65a888e83af0b140eb806b0052006c3d483811b460dc44228d908703075c0ae82c50f5212cc1c0837100d600a400d8819101621146bd481980de01ac014801b108a357a405c8190fa6000c1dc80b900da01ac00d880b1a3e352431b818b01ce20346b48839254615cc27b809f1aaa0114676483980d620e240cc06d00d61f4c4058d1f1a92062c0738637101f0ee40358061101a35a404182690cf619bc4078819254620e62e4928b1b2648ec6c54819819602e40358029003615cc04f839919da46b46c5480f8ad215ac951480d819201ac013880d048a15a42b58557254602146c5480d8ae615c412892a300fe33b2405c42b11391ed6012801b0f691f4e012801b223204ca3dac60502650e06162806b196218f4162806b03ae05746c087b508563634213863709660e04247806b004a006c09787d31016119c0bc8d9f074a33c2405c0cb017200a423892150ada0e623e9c8530f76216a1c0c2c500d6075c0ae8d810f6a10ac6c684b31a9a01b469280cb018e00a425083971b3e1f4c405806b019600a41cb8d9f010a01b4692818b00de358c05c806100360d141a383a519e205e48c6809f1a7235dc12a8573021209940728d571106073c1c0480b8f5e21040a0830b10151f4e05c806b0036027467883a50fa51ed631b844c8f530b14038806b1b2e20343d482c500d6) (ReplayFast.packedGroup 6 0x39405a90350d4e10ec94680c907fa47f424f85bb0c7e0e0a064c4a30365000e08380270026005403581f11b420dc41dc8d8f0a12032432885cd020601840a286c90d1a000c3eb45cd8b9a0c2c035801303e236841b88d8f002a048406580c7032639b444e87a50941173606481070f55032606382c1004e0054083806b03e236840098317019201bc18985cd06e2363c25c864b21760484038926d0a4a22742fc842e8b9b1734013450980de01ac6b282650a11194603580e90a1308b46bc41f1820e004c06580b907ee01ac25a835d1b4d041e0358013002a048406380b902aa353c0838d8f06e236840f881cb096a10d46d3843b0fa507c6090927d086a1aea083c029003620446ab4027802a01ac013810703e2055c6c141f1820e01b473e4107802a0484013881500d6004c03681071a3a0dd443f927e820f00540138157020e01ac00a8121004e2054009928306e221fc6c041078052006c1aa84f500d6009c00a8157195a18f2013c06b004e041c6c0801306e235ec656926e820f032c05c83f700d601b40138d1d00261ecc6c1843b09623612013c02701be038406b801306ea0dcc0838f2b1e4e377c3cc8eb6820f032c05c81070bb20fe2083c07100260dd4933801500da39ec081806f1e0200f41118ee5039e00a400d83550f5a138c34486ad03e1009e00a803d00f2042c01340ab832610ec0a340278cca1a2c009837506e600540368f431e8239dc0818027096e142475f843b0ea9009e009837306ea3d043368659019602e4038806b07fa47f42dd85d924163c9c13382868027032c05c8071004e004c083880b01564a4c3288f4a8157202c00a806d00e2041c73c802702ae004c01e887f1e96038c4128107004e01b40388e790026202c43f8f4b01c61a1c2598f4f03260eec66b88511e520c64055863c90a301c40378efd00c2099433d808301023c6417a8ea08d0f041c013801500da01c473c8157020600f4009880b10fe3d2c071885108321a1a428c02900360d5c29b8448901701c40838f4c8faf406c3d6c029003621441a94799858a032c86a41078216041a21cc31705dd041e00983170026009c00a81070872055c3d6443980e201b494b8e8a820f032c05c8439020d1aee0df87d6820f01c4083863c8ca312dc1fb41078c0a3f1467140ab819202e4014801b253e0a9c2b98354802701c40098ec1015608b475d40ab802a01c40098ec1004e01c40368e5b02060484956806f1d6641743328667203600f40948419113a3b2c1a1833f044e3aac3cc865080270054013803d00e201bc036815b0156202c35d80af031639e47358e8b1ce60ddc82e8e831d1a19943338637205a406c44e84190252004c08382050f021f1235dc027002a056c06f803d00e201bc03686bb1e223a2c79b810320ba199c45f901b094604a420c844b1ef11aee013801502b6037c01e879d0d75214620c81289017009c06f8015007a01c403688510f3a08b44058e788f3b128c3ce4851815601c41168f4a907341741328fa09017062c45f47af83161e9e06f88be815702ac0c5806d00e23314013801502b6048440581850f4d02ae06580b901560fda3d1c267226102ae013801502b6037c01e80ab02f7425c35240ab8946009c00a815b01be06ba013c07100d600540368caf1afa3484081802702f6352c0aa818b028e1a3c35280ab0f46365c3d780d919811ebe251806b00e201b4690818b02aa06ba3d1c4a300d601c40368d210316040c0aa81470d1e1a9407381ae8f3b129494a467f81b2024a0bdc17b0b9b0c5c70f417b80d601c40368d21020636640bd84a3037e12dc2598d971b361e7444d806b00e201b46908193077601bc6b080c9018e018413280e902921a141608729091218fc189417b818e02e418b81c2804f01ac0388d9900d601c40bd8d97015600540368d21020601bc6b08d7d195e032c014801b0f5e05040aa813f1a9612cc6cd83bb0c6e18f401385730ae215b41aa83991b1236543d183a1045a14ec4288d7509fe0fb4132877a804f0eec037807100d6358406480b91072009c132826d1aea0c5c2e68d9c804f329c037807100d635840648061004e02d433f869d0d66403c6b582450aae365492282f51a69329e064807100d6009c04180851ad636542ab8244907302e4038806b0036037404f8cee8f5f01ac038817b1b2e32bc31e87af07ce1f0c94f928b1b120e846ca417b819602e41fc806b00e232bc86940ab80d601c400a8d7d00d601c40368d21018e02e46cc844f0f7e49f46cb80ab24f6352a055c155094a1eda00ac0cb017202ac1fb8015021601c4035817b1afa35ec1b88d80902f01c40358d491a9a203e1b88d4a82f705ec05590a4901b0dc46b145c399e20dc467640ab802a042c0bd80ab00e201b403580610b8632fc66e880d1b12352c6908d05096e064c6cb9011077633bc02380dd074e08b46ba82650f092036653806d00d60f1440b8d031a3e35240c984b70c7a3634808863719da01fc06e880f101a01146b48d55107213dc9514817902e12dc6538cce902f0c7c1b883c5194e128c06580c900d6018440b8cb51a9a064c21d863d202233c41168d7719f21b9c3948365091213fc283863f1b4a17242db4cf980fe099406d868499bb32fc00a810b02f601c40358d7d1af6351c1b884b71b01333e23a888f0979)) (q (ReplayFast.packedGroup 6 0xe643288023014512ae2e68761013d032606484ab0ad215b43fd47b38a5e0dba3d6c39b0f570e64206879d865610ca3cac39b07320cdc8bd47618042008c3aac24501a20e62398c64f0bea0bd423646bb8102021404187170e9645242a588850bc61182356c16f08dd19460b7846d0bfa0be22e6c0bd017e091401a83988957032425545b184f6034a255c4ab0b9a021403f86510ff615bc2d887f48ca31734042807f0ae615c42d888aa8957230c2b887f88193173404080850106194435d84750eaa03243ce845f11161d8437a86fb1f3a1cc43ca87f902de1eac35683e9095606a40c08251012e026474d8e9d07aa468a3d5c475091e232443d86130c891d8632880850eaa173403f87608f3b19442e6808500fe1c7437d8761a29a0ebc35683e10f561e7426040c98d7615b43aa847501921bd47ce82fb0fca0c047fe88028d1b0fa425340c98ca21e642b685cd010a01fc1d880c906961fb2064c08500fe17341d783e107620cf4328914d0d5a15b404080830d1a130421a842d03361d8420680c91b9e155c6e646bb8d761d523d5c6510b9a1a343d5886a8eab1d542b687e68eab194441a46bb8ca217343aa86ad229a1be437a87071f3a1c5c3d687b70d761efc18087b28f7f05bc236846f0bfa0c0417c855710f6419c46446bb810202142b686bb10d60d2c899888b02de11b4200841c8f6f19442e6914d0f5a1bd438b8081010a0c0434387b30ada23248bb888a8f670204042880322ee1fc23d6c6510f291d56328875509761e760df87958fba15b43e747558ca2173434687550f2a1e742b587aa8cbf497c32f8f9a8f57021403f83e706860ebc37c87071fb621ea3cec08500fe0f9c1a183af0df21c1c7ed88728f331aec3fa856b0ff11e562e6808500fe0d2c1d886f90dee1c1c3ed475590d615b43f6468d8ca21734042807f088e1e542b587550ada0f9c1a283af0df21de437b84e70bba1a323aac08500fe22bc43983e70c1a0ebc3aa862a8f2b021403f88c507ce0ebc31887558ef21be235dc5730ada22a2356c8990ada1fca328c5cd0ca21ab42b986bb010a020c8a4854911611aee45d85cc8d5b021403f8083100645742a446518ca215cc18087e68d1b18b43fe46518b9a021403f80830ca245742a54689837e12f2343c16f029519462638301106117362e685730fd1173642585cd0ada1fa22e6c7e9109e45243a787510ef21e443ea881f052a173431888548b9b0bb418d8843037e173483388468b9b0c0442e45c3888e18e22d8d1490ea61bf41a283b08b5f171c8d886308b370f740d392b4887b0d2c8da435d8c2e18343098c9c858b25ac498834b1275076617c82471fb1075e1a28bc482ef260c4c6834b1309052e206846c8217136c01b41098c121732083c517249903260ba8f98818f045c0a54075807a469a037c1d9042101862d780d10b61009e120825880370204084818f2055005602987208027182c262922d0c59003e28392548007000c009800f002a0dcc447806d058a330a00ac00f00da01ac0018013195218f446687c0801f004c001810b00da32d41b983751d09000e00980710006042c00d837306ea031c064800f115a12cc0838cfc801f009c009801b06e60dd408580c700de3c2c00a815700c2003c03a40c98006004c00d801502ae075a063c00310fe005400d81570026000c0eb80150036055c3ca801306e600f408580030206009c03780610962031c0838f0f001e0322083c0150036055c1ae8012818f01bc0308ed11d62064c1e2843b045a001475c401b802a048400980270006042c08381550036429205cc3711b45006e31b806b089a1814219840d087a205c25980c706e2364421d886f06e2032c05c806b0052006c42083971b160e8c22b85c310a634ca063c4b30196031c0358029004a368c6c6843b10de21041cb8d9f08ae0e9469c85c302ee05ca21ec06b096e12c46678d50820f000c009810703af194422741078006009c08386370f89041e25187950216000c0098015024201c4037806b0c521ecc936844d087610f4219862b0bea17e43be87750a4a19747ce85770c821f2c2cd87c30b7e17041f08371020e36440eb84b31a9119b6202841c8ca30d743df45cd8cc619020ebc15504ca075a284c04321d10e0e358820483af039c0c5810300c2075c0d9431789460fda0f8c18b01ca40d20ebc6a50d421a3c33d835f028d06b606c81ac820f01bc035880d1abd032606f881920a602ac670400f8316037c081905d04ca1994334868b205a1d541b1835f001d000e064801300060dd4083801502ae009c1ae8f8709823ad40378f1502ae038482e82650cca40b41138ef30d5e073c18b88b8820f005400181570f6600540018157002607c43ca837300de01841af81071e1a075c767912701be062c41c41f1820e032425a80150006055c009837300de3c347b881d71c36449a083c01300060dcc441884481930054001815700260d740648003002a055c3df87c48193032c05c83f70026000c1ba83731ed6005409080cb018e00a400d80c906c610ec21e8f870c5612643bf87a50e660d5c253852b1121032600a800302ae1eca001c013020e000c1af87b28007041c035801500061e546a78027002603240358d4f1b421e7426087b68193062c037806b1aca040c06580c7017201841168d7904ca) (q (ReplayFast.packedGroup 6 0x2ed423c86110a9a1e3478840198a6a1e5440b84cd02c20062266c3cb073500661bf839b073a22bc18e8483003229243448994803313341518018899b28f434489888907265c25e81bf149505863ca8eb080331014304900322761ddc3ba871b0e0a1aec22d9133083e120c0938123057205843b4869d099a131c41780189d630e6c5a5c299115d210e1bf884316aa3c645b0484386fe3c6c5a586091522210c2a6c4cb080a1c643a6876922663ac42a64f1b997e28f278cccc108f21c7c3c98b731e23161c30886409e1f161c1a183e51edd3b3680187771d9a2d6a40bc535102d34d689d86f90751205e3ca88171a693ba654584051dd2131c38f82fb14660aac30a876c8f2f0aac3cb4f0b8c5e1ddc39c92229deb0d2c4334e73950632fc5474e4d9f2a29fa69acd350f2a0dfc5258a3d147e32fc5244d358f2a34d414e88af073534d63ca8f0b06fe34d45b08b6b16aa330438d871d0dee1d4489a82351c9a2c9269acd35169610145ac8ef5163534d63048d35169a131c7398b189e171e541bf8b6d16ae2c9c2028ef586961074384873d0df61d4421e83b1226a07ac047823504b93ac611a8eb09ddf28d453f814112013ba65458cc1152d3ac60af8e4985520be240bceb107351e5640b85710eaa1e542b889848f2b205c77483010c763bbc72447318ca21e541eb87309c9315c4524922b0ae23bd451b8e4914853bd62b7857114813bbe30e8cb50c9e0e6491b833708da0bcc2ff4eeb846a44d2774c8170ae21d544c888170ae21d547748eeb132d39b6736873e9dd7205c2b8898105f625fc30a82ab098e488c39b86570806261a735c34b1cd53ba640b85710eaa15bc4c64ed588f619023aac7550ca13b4e262860b1f4d3b4615586190cad3b3e265858711213b363a68eaa9d9718941724ebb819a070a744c61d0c9d205e40b8e890602260465387949d730f842bb85da9d133a2432888171322222440b8e890ca23ae486589949d7319444c6899702ee182475ad16f0e724882759c33724813ac615188ae9d57132c2c3854490831be43b0c6f709cd1d563aa876109562102744c8170a6a08d41bf888b1322222c4c691350e9e1bdc0bb9220908305bc09981828eab00c40198754902f14e4744888b102e0c044d648179d12222c420881713593a7610785249d13222c74483011372222c7448301061648ac4de89b71332132c30582ab0c5e1ddc3b48403135d3a6e1e584bc9d13222c42088171d363a2240bc29d115e096412d8057013a02f407888169d370a647164e89911626e444589bd111626d44df89ab098e39ce1a584e71f4a400a736c70b0845393621e829903d60962420c535108122be1e588ae9c8310540b8846c9083222c720884113aa08d4445837f098e44d43a789c10dee487a720c5391c81202e1f2880a9c8321047208301053a08d4445837f1c9a27241a58a171432182431787770e0a108c735c2bd0c5e1ddc39c8705242e1072726d1350e9e1d4c37b86fd1c9a1de44e69003139d21064458a05111627448658e41060208d4445837f138a28244208a0a9c9f0f2c1cc4e4d869610f41d881eb011e097a420c60906862102724c34b0025390644589ad046a222c1bf89b9136a26ac89a834b0e9e1d4c37b86fd087a0ec40f5808f1b1138f61a58fda9c5f0cc41e98398911705bc4454e2d83f20962712c17321f5388e7f68cc09c3f067c0b94817902e454270dc08d04ee10b4217832b025600da70ac48108b526a630789a88f3b023401b812f0f3937e606783129bdb11ec6094deb8e9e373e37b92209b4f04440974d9d8e3245f26cac033004604ca6c6c587189d032e15582be805300a40654d6b880a35aa6c5c12520d1362614c825e9ad718bc3bb87050e32107c899812102be060a6b1c5dd0c55032e065839e9ac303ec0c04d5f8996182c3cb4d578e161cfa6aac6210a4934e63059147241934d689e8cc090d721ac3c74d338b021b6a681c5e7083d33f63bb863099f31d34678c75d0b7d33be31b8d46999f18442c08640980b333c6024ce19c7616f471a4cdda37e3402667c58117f933162bd858717fd2f4e23c847b17a523ae09288ea998710ec83d4b5d96ba2de45998b7b197e2d42660c405241d32fe202920f0c1244f265ac61d222132a62028ca9226532be9078ca99fe21072653d16b222123662408c1e9193219c3bb48c3824a236245dcc7708f2317245cd1c11b0522be1eb85da915b0a6c12f489d819a072a44dc579180522461b1850a8a9b132c2c3854c821315ec084488f86923f6a445c46d0bde18f2441c57b0db5198e331906690ff152443dc57b10df1d443c8864290d71de48014851889a12e2423c581239121161b1891a90871ddc8014841a2de1c143a6841d0bc6152a0e4c195039120e613d85b49033000c06948178a5e16e240ac05f21511e1e06d8786901b0394048450981b214223cfc6110f3d202e1a292128ff303a48cb47f3879e473a3c5c0db0f151fa607b876e804f15b401347e5808a024a3eec57b24351f6e0c892448faf03f48dd47d584e6471a3e9c04301211f2e0ad908c8ec701a43b1467f808619fa3e2c19702991f0e08b92588f83069c85d475980ca1d623dfc56b230d06860d091228f6f3c8c78e83731add17362b885690956173405f80a1013e1944011839c8b9b15c42b484ab0736) (ReplayFast.packedGroup 6 0x297423b83e91d2516265ae8a710b122a125aec4790fba2d745524e4d9d9a1a1c1bf8f1d156a2a3452582fb146a183c31787770e32393278ececd0d0e043400c8f1d15163cd654486090af629441f488610c5d3c761bf87dd1562182431787770e323e5453d4ecd8d0e043400c837f15022a5454c8eab94e6388e20384812326116a70ac4810c8133062038e14821b2644653810c97430484280c1a902fd043600c8501021a2a4c5348ba1066e0cac8bd839b15560f2c54e8a57155e2a1c1f4834b08f23db25d0c755073914064c88ca7021a1d5400c810d06fe3f5c5498ba107360f2c1eb8a4505f62aac5578a6914ae0fa45438aad145e101423c8cc10a520aac30a8f7b1f161c6c55185010e752e860868a9306fe29a45438cbf155d04365d0810c9b470d8c3cf410d803204346d1857521962ab270dc71b0e263f9a6f6c14105da39fa6d1ca9307360f2c1eb8ca7150e2aac52b8aad155e14a41f4847924ee2a8a653c301148910fe21f86bb8e261c6a18ec6090c1e2c320b0c26720190436549837f148a0bec5438a2f0c1e18bc3bb87191f2a29e2014caab20d62aba00cc0190c0a329c014831d194e0e6c0b0810c8a5b3db47bd83731b450436086837f0a6a37b45498aad0a5a2a7435d8a569bdb04346538ded06022a4c17d8881955e2a1c517847911023e5a6f6c10d1489329e00c810d0c0a18f42b88ba18d0e26423cec4791bd9043629c810c8b1311ec5ae410d803218147118029021a0c7626684bd07360e7406880cf006a00cc011833706560c743ce843302ea18f42b882450a4e43ec2fb9110821b388c1ce8023006a00a400c85891c460e6c1eb83cb021a32d45d0410d9c460064086839d006a00a40118588821b04344ca4ba1821a26f2516c48108f2308a2c4c44f1c35149e17c82790489043671180190a4e0c04086431d8d121e72086c39d07360f2c1eb82fb06560cdc18e85350c0a0dfc219863d0242032465a8ca7098e32d47558609174218bc3bb87750d9a1d3436a91350a8a162451682ab0ed20afc0f681ef046e1afc359815d059a01940868654945b14bc5164eab996a28d452e8f970eee390e39c921e994f2a84304862f0eee1d34755852f1535149e711801907360e7406883cb006a0cdc1958527222217dc76684bd1c8610cc0ba82f9194e15c41224ecda222181c1bf8ca70ae23ac631787770e3228fc51e8f951475149e711839d06560cdc01a839b0796033c06880190c0a149c25e8e43086605d431e8571048a43ea293ce23073a0ce419b80190c0a0dfc29384c71d6218245d0916f098e14bc39c921f163d3ac675886070c1e17fc1568aca9d6318bc3bb87391d61149e711837f1d9a0dfc78e86090c5e1ddc3bf874d0e663aac293852f16c9149e2938b1f169e11e4791c3e5094d3c7629a8b6c9d9b2d8c5ac85271d99390e0678e42983b120460e4e239c460064302863d0ae21a1c4ca4f1b8e6a142a711ce230032181431e856f0ae21a1c78d8609131a3c444c14f1b8c0a18f418085710d0e265a788c3451d693c3e206842d0f4a3ba6195923c9c47388c00c868713013ac690f8b269cd70d8c0a08e789c8702fc1e581c30979389607292a09c4700643cac6050f51153602f805b0865006600c87950a9a29a23cac5390f2935ae2c38eab20264722627c601055a187c2ff4795989e0c0400c879507360f2c1eb8d6b196a29b26b5c3cb07ae0dfc2978cb514de2e845334cb58ae24542627c79500320e6c0b08a38976f3f748014ba19d561d3c3bc900896bb3aac8098f1089070aac8fc401980320c045ae853509052d763ca8cb507352d2e1a48843a44647d439f44838f2a00641cd839d01a202fc01a80330046153404f8245090520be202881788063062241d1110c0e17dc067837f090515363ca81610735120e17c815f02e6120c2a687770c56296c54585cd869632a22a6c719226628f2241ca9f1ad62a0a0b0c571169500663ca8fd7003215c42b7839d0066008c19588170a5a04cc0b08aaf09060d2454388fb14f204942408e42890731445db8c2919020d0c24083631ecd05861bf8795003215c42e6856f0736034406783cb073a00cc011803502c2205c2968483048a2e84417854d06961a2491087370e963aac4c7482f90862a0a40bc79502c20e6c1e588508a9b3894099818302be28f4654834b146d058600c85710ade0dfc0b0852d0a9a2a7452b8a930d77202c551454d8f2a00641ce839b07ae058429685710ade0cac1e5837f105e1aec263881705f62e845ae84050a9a28b454882ab0c2a388a5aeca8110162a1240bca3d0a9a290a35dc6bb102e210e2a68a9a905f15c42b7852d06fe20bc55041618f2a00642b8837f189e0dfc3ca80190ae217342b7816116ba210c17d8ee90c123ac42028cbf098e294c514834b0556195c735870308413ac63048a511ce70d2c3178e6b0eee1c1421148438a5e210a5aece73153d05861bf8a4b05f62a3455a8997146a183c6b540198a7200645ae8795099a3ac40b08a871e1e2ab278cc125083d3c3e26686091b16247434489909d6328643448b7a96bb00643ca8b5d06fe313e5578a87152632fc5564b5d8f2a00641cd83cb07ae45441bf8b5c803314e400c4ba194a2153452a482f95322aa44058a5c8a9b161c308854d0f1a190a40bcc451e1e313a35dcba11756))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c51a523b890629ba85ec4831495140691d91cf152e473c922848324162ab426391cf156a1404545840508f242f28aac2ab0c2a1cea85ec2fb14660aac30a91d91ff914068e7816f156a42f453e81210a02455292ccca917a149566548a5aa48b473c53650138af639248098546a48310048bd44838602120a571c60d0c1e2b8a241c483227d48ee8e78029153d48b65228a3d1442131c20287968f6b1cf43da522b9bd6469a90dc0e90b7a099c3615217a39e2a5a3cbc60f0f2d120e1808482a427477438d4f9f8eee3e7a241c30b1472482c51d8a45144228dc3068403098e120a89dc4032275482e8e78a48a2e7186c8b951fb962a2cc41a28012a2e705048b9476d8c360aac3b65173a2e611728a9d153075142de85b87368eb747ec3ad51fd816a1c9424251f58c26101c24085e10c892e462408b90a1f342c40c480e721f14776155861b0e75474e0af817ea3a31bb439f51cf8052472629c91c78c0215d431e44a9895219128e0d195029e00c415a8526a37f41248f75057a0ae149a8c8d1910a8d46ee2ef845ca36b11e423d8c16a35b11e423d894090df21bc8d3c4c70a8d079e0f385269e7305bc79c917aa3470d2433651878ebe171a8c1c3eb24c545fe1a48405108545f60108031026545ce35d8440a2bb48c42a25151806a105a8a3c4211aae488289fc029148141c60b791dc9dd70e141d44ca9870a0d2c3368ca90e12057c3a88eeb05f1386e20384771c3641c289ecd5709dd44ee1a58842a0af00840189056a26f0f9c1d4513182fe0604894c0550265449e30b840323ed448e8948d78821304240e54fc59f8a11c286ac44b0c7142f655a914b14f942ee306913ea173033c1fb50a98aee11d474450a58236053a395c72b094d423635d8f94a0f70f541cd5061a2fe3f6a82ec3990046415e0999024a01f0d0c1f28ff90cd91d9639987649e6b4094766c05903052e8620384771fcd1d5689b82f8835b1d0c3ad40298a6e00a2084c0bf093d00a601481ad16ba2e8417d83010eaa11d40848a97155a296c55a8ab114660fa481f8e498af618543204109805206b45d083010eaa11d417d8b5d021239248078f350c1e18bc3ba877f1f3a1ccc76684a707d2297279aca231e6a28d2807ca3114b2183c82b4e49863a2aac52b83e91fbd042601481ad17420c043aa847516ba2a64549810915292e865d08a489a6b0f541cc4ba1835a05bc0148b5d147e28e451b8a4714760fa4306862f22761ddc3978705095e2e848af4cbf86863f6a657c0bd24291d560b7875508dd297e23a84a68f1308d472441ada01e32bc52f8cbf035a2a2c5568a5b0847101482e41ad8f122944513860f06860f9431787770efe1bbc38287330766108c25384af008604940c681ac8f1334d43c48405145e41761a183e5070a10741d48d9d8df61c2269ac301146d32fe54b8a5314522a043c4c3430c1e1e2252fc02914c629a45308a4d070a0f946ce8a5e995f00a4830907b197e2a2c5568a5b156a10141c28343195d32fe65f8a2714a22a34307834307ca18bc3bb877f0dde1c1439983b30846129c2578043024a11fc0d64cbf997e417451a8aaf0c1e0d0c1f283851a6932fe2028a2314ba295c155860f197e11e489d862f0f1e1ddc320853f0ed141ee0149061152e294c54c8a810c120d0c3c4c7890cd941a61a1866ca0c3298c5308a6f149a29b482ec60908f2415e1f28fdea01f403c829c2fb149140960bf818301da027a80ec4051f45406e1f4857b0b7d403e17d830b201e292c51f8a45146e28f41c28cbea01f00a451c42c98556183c1644feda0ce3ff4574470f88f61c3a583c6090c1e182c5834fdd87aa3c72745c3731d153f661cd83d507ae3a227ebc4cb0af2151a7e2c3d5093d21861f388609c470e147114fa5889e10d27d0cf751f0b06640bf4f7d8c064aba7b1c2b3056a00da758c089010e060a014c02916ba3d8c758840d0d0e05bc23a8471061638bc18087c11f0a0fd42948a45146e291c51d8a4307d20d8c2bc8f7c9f0b0c2c5ae8f8514923e7e3178f8b8c1e183455d4f858efe1ccc2538a3707d2291a758c5371d613dee4a48385124d3ac60148301149200a4185830116ba3ac47b14f7582fe060c07681ca9d633dd43078a451d6228f41c28a369eeb2af455b8abb158e2b141f583851b393dbe13782449edb0cec01b4f6380520c0451f4129825240740d74f61889e10b2014c029081a1a1c0b78f3988e20f540d3849e9e6b15ec1f48f389e3b0cac1cc4ecd8af64aaa014c49700513aae30182b309aa17fa3eec3850fb900a60148eab151a2abc52e838507ca29fc6cec4771b3a3e52086c587239100a60148eab021a2a1c51e8a8b05f63b345138a7115121854528847b0af6460a551c22309f904360148eab021a11e45ae8aa31e3a15ec3ee8385146e0bec5278a230c26101c320878f0e263f9c4774aa395562ab452b83e90a520184551858107ea3e2a014c10d1d562d740148f35150d3ce681f92aa8053182423c80290cc23c7652c838514b211e41fa83e51f093aae7558a989d9b15bc8654eab95022a4c5ae8a9514a60e147554e93880210b2726c48125552d762b78888821b04341ea81a709392a161f5858990c2400a086c10d00320dfc3438ecd1c9a0e6c1ce80cf07960cdc19c832b0a5210cc62790bd0b122acc5468a7f1dde) (ReplayFast.packedGroup 6 0x79630481e5200545fe31290f70bfd45d61729173823617fa87bc2af21ed44fe02c907ea26302f405f85b8a1ef0ac401b506d879e0fda002c06700092f5623d8c1897a72f4c5ea4be188ee2f7a5eacbd509022f8282ed1ad12a212044a1505792b6405e23b894ea00f044c08a85fe8d7f182435f4fed817e033c0e54fe58c6e3d0257cc3e515f13f8e04b81809d0b10542364caf8c1630da57cc3431ed52a4e2b68888951f0bf487b429b812e0a6c12d4a8188260e62512c57b1fc522060158a8e83df07bc3028a250c7a22042ba82fb195e0c0454086090c5e1dd41528af9150e28bc3048a9295f3182431787770e722be2540caaf098e2a02657c301005206fc206816f0d0e22dc653817f242a060423a81a705660ad4717923f07e603ac0a687bb14ba3bbc1a28e82952729e420588fa9503401c5464881944a0bec512802903de181431e8575060206fc44084c107e648540b78a9291030c040148447195e17f45408029037e111c8e0816f0d0e22046539215030212c42158e2f01d629f452d88ff068a3a0c0a08a329d073a1468f83751d0532be45b8a81955a2a2c55a8a7d14b628cc47f86bb8c36101c1c2848108161aec22d4a2583de289454085fd055a32bc217842d025a0d541958ca71fc932be54082ad0bfa28940f78fe5005205bc3438a71034e12cc65783129fcf2b1448e814116852a060f78a251fce22dc52286310eea3e743bb8739098e2a043048645243e29442408a4e9fcf28940f7830b116e3f9631887770e72291457cc4c7243e29445278af914453c2e263921e995318243078b10994f05bc2384a25949214e45124a93805212ec26081a707e21282512d1c7149122de014840d02de149c01a8687116e11c2440c16f23111fb605e80bb06251fae13e823286770cec7b1479786520daa22ec3f107e646ca22ac4c70a8911061c28b9a863b00a444082b5194d07be22e82fb03de11045498a69063a18ac90c8776881712046544409960e18aa0f7c02908ba07bc15a81bf05e644c20f7c4c708ba1104440830105f63f9c3048f0b0c12131c53087eb0fda28943cb8409081618bc3bb87750e721d347ce86d503de11543224a938602117651c845d055a1104549922c9d63050473e445d948a28e4440845c9c8709cc1894cf1898e390a654c4071fc91106014844105520ad415691c914920c045368ca7155a131c5458405069247dc55a86151465329e0df816f22612a761a491f695270ad42fe802902de45ec238848d20b92a3e00e81331d6129c6247917a912315e44484a27a0da0fba386c1250e19150e11a922a89071ce4678445da2fe28f2220c029090647242a181bf144e220422e8c3b1946317424082fb161611044bb445d94e2415c0af845d19522a2a22ecba917361364240845d0e361c1c92f893294e349646314a27890647242a18bdd181e415c0af816f17ca136424082fb15be45cc49e454394da22042a18b54910305bc82b4731889a12ea220c4030c3605048b9844102be1c440bf870524051afe309861515d11a5620391728bc3184c24084070bc21902331c0bf09411406263921289070c0428084828a8749545564501948a28e46548a368907120c1858a87144e29845388a51098e0aac30d840323f11366202840717b9120e014848f0e621ab20f3d2311f4500a626c8029151e00a426c8a9d005222040f382a90bfa1afc26c850106022a0c5508a750c121e7431784070eee1dd438c874d0ed23e747ca85430a7e46420f3c029090622040f386bf09b22a0c53a860d060211dc34a8aa0890700a426c86bf09062a84304866314e9220626c913e8d7f00a426c91cf153d136635f8a931102131c35f84d9055a28a4307862f0eee1ce490f8a529103473c54b86bf89b21afc7f69017055a220435f8ca6a02f17f46538f389fdb1afc8e78aac9503487c52e486b8afe405a35fc86b09b20ab42fe8a810a020c047f684c70d7e401e53f840724893fb691d8a8c9fcf498c5374a8189b20ab443582a9147628844768a7382821e02435c4c709b20ab415485fd239e482c2808a3314fa2a2c30d8477080e1da43888fe711fd14061808f3889b321ac54984d910d614047f681e705f6131c5398a8114522be6203879689b321ac90b410b89b2042a280c86b15262be4280886b200e18243178a81217a29ca803c48310d62a6257cc4831fda3ce4200850110d605bc17d82f9046a131c3cb900715f142f624091749d270cf47494fed947e21ae4358fed0d7e42f45228301155d42f64358fed217a1afe23c87ba83df131c2a2913504d60b240e982370d7e1acc32a815d03de45a285ec4c710d63fb485e830114fe101c17d9244a17b131c85e830b149542f651d84070f2e2882435cfed10d6079c85e923b8c12198c53850bd90d6079c5468301217921ae85e8fed10d60bec54384c714c2289c5388b4b88061e5a435cfed169605bc17c923b14f221ac833523b846a05bc803d0030eee1dd43a68f9d226a401c1bf847508dd42f685e8fed0c12198c51d50bd9696079c51e4feda4160bec85e91cf247611e47f6878f155a28cc53e84c7080e455291dd20b239e0c0455a50bd8a02473c54581e782de181420686871e72192c0f34b4b8a02120c85e923b16960bec55784c724c72a3420292449697120c91d8aaf09063ce42008b4aa48b)) (q (ReplayFast.packedGroup 6 0x12f4251818b03621a8c3388137012a023c9098d09097a0e8c1f38d0711ce04ee19587f71a6904de06c818b03621a8c34c81371a12437409d92f702e60e8c68383d52492114c233816519ed05ce351867119f6024a0b1c3e103520364977808f24260cf4251860502c61f0c9808447084a12c416f88bf036205cc3508cf51a1a07341e2843b0912279c30485050c5d05ce16f87c302e6237c0ac8e03078a12120b9c35f02e50b7e3e1910d1a0a37ec01d87ae82c70364251860525de34bc0c481b10d461a6416f81630962342a0b1c14b1a1a3eac0b18d0685bf0364251860525de34bc0c481b10d461a643d3814b1f5643f416f81891c06058c6fe47a7894600ec2588d370f4e380269bc4b1034a10bc208814c82c7115c0b14d2fa21a023c9098e071c1612c470682df25f237c421d88de85bf068c861814d05aa0b7c16d82e1003e00cc8ba84f106a922fe0c6818b1c0505ce3e1803b01b222fc0cf806302e611ac1e58f1d0bae37d434092eb1a6d12160cf87c300c6036403f8d2f1c0605cc229846b090a0f2c78e87250bae02d46fa82631a6f099c6f9855d1c0905ce0b9863d003e00cc4084d2f8076036445f4d2d88a605ca3d1c05d025d19a62b585670aa70cbc1aa4289a0ea23340d380d90946394c69d8065031606cc35286a30d521a84334905b0cb243fc1e78d2f051234b404591391a6e155c2a987a29a6f3c742da87a39a6e1e8c69f428980fe098c11d867b051214f42be85bb0b6a34fa820d041050934ee69d81591ca54c0625d81a1085d4bfe1aa8033025d175e2eb80fd07f14bf605d80cf07f13c761e58f1ca5f7056493892f186ea37ea704c01f25e133de7038e0906ea33da958c1a502a133fe9588d1b19fd4be66f8815919ed4bde0d48e56a5eb017c01b834d25a1373604180811b994bce34c86a289e713cc96852ef84624bba35ec1d10d7904a60818128a5e300cc1aa52ef8352005407a831a8253062c0aa804302511e2e2a0878aa5db05546dc52eb8106098c80652e98ada432a7bacf7525cf065c0bf4fd5809e3f52972c04f02654b8e07981caa5c305440a780bb25bf007c390401180224b7600b8782a5b711ec4d752d987920ef425352af8ad64aba2c8c3c90b214b5e032806705994b5603d823284b315c412c52d3891e11b223ec58308fa190213fc70524bd01be13f806ea5a3017c0fe43398bf211b423883391a6947668ec864493fb0f541cb49fb87ce0d144e1c5bf0ebe139a4d9c9c3136627fc29c89fb13f94b360cc92c381e607124fdc9f9108e1e44961853713ed26ce4d989fb259a27f24fdc5711315270e29789b313fa14c44ff86090a5627dc80187770efa262c3a6865d0ada27ec4e192cf8af63ad422a83a10b7d4b3630490030eea3e744c5856d228227ea964c2770859165e45785970abd4b1e3a48790a5871604262873d0e923c6e32e84e70f3e0dc42df49b39e361dd47ce89b30a6227e429c884713f926ce4d989f725863c6c96392c8a5970a5401352c98efa19742df83e713854b1e29a89fd0b0214ac4fc49b39366262a962c39508d526ce4d992c713fa27fc78d87751f3a1df43bb8739052a4b24962857b25094b2630481eb09d247bc26189fb23e2455a963cf1b0eee1ce429789f9098a487c4e152c5804e27ea961c53513f945a6423904922d13c6e96189f7200627fc29889f90c2213144ee853913fa211c2c083631e361e3a961c537200627fa960c0e907764032942c4c70e7a1d4494284e899f333e42a252bf80be397a7fec7471b3a3f6a32dc6150cb63ff281bc195011203ec81b46cb8e021b2a95ec1050312059295dc0f7257312c483652b58aba20e2958c15b02b237d2957c4d10ac14ab62ca8560a5471c14374529f82b2399294ec629089d4a5e26b91569d8f17d4325917a9cff39fc7638d84a52b0dfc2af52918aba0e62946c5c1236346c4316528b8bf617cc17252899aba141c6be5285a34e07ac11a8258a50716543df51578ada455a406c043101949fe13387f8a4f7055493d452188ea14828e4c56923911f9606d87e48fa703643e9527d821e1f12101c067040504e603281388d930194364504b8a0e47348258208a4f7062c0a346b58d6a19ac03c8007040d49de30e82810c9d49be302844d19b549b61808ac4a4d307ac11a8256a2cb125425e459d8b3a4592182c3050606034a933c48f0979498e71b8d8302ae39f292cc4791ff922b604b88ac99873d3473e8d831d4a38dc6618f5ca4ab033406785b4a48b3cb47738de920763c0a91dc0eb013d48c60df91709a37056c0aa8d1a89ab13540fa820b055e07a2916c6990ccd485e060849ea42706fc0c2520b880a1082901c0bd113932be0c28181022246aa625c05d02652f565168bd518950d761ae8caea3f306643aa51cf8b32158272bce571a8e4a1468051cb869a103c21951c98b2615828e0c08901160be272fc08d1cbd3a160b68e84a367127c23750b9817642e2220cc19088230ea72fc32b006d386672f8e191a16056470041478206051a72fd1b31a4e056c72f51b382aa055c6a74521878214828d6c337072d3cde88e82e4867717f42fd833a8cc702ec33145b9850216e2798c43b239535de6bb8f3106e63cda687cd0f1a8d3f2e20a816d1f96464669a84709f9711ac236839902da3f2a40bc4d9102e2f928c4c16908d9) (ReplayFast.packedGroup 6 0xf241e0929e800b067c6d68081033236bc06f81a71b8a068c6d591a52616479c6d98187078a10ec05580050d2236dc3359023044636c2985c199034636bc0ac8daaa6130384983d1bb19cd4c1610d8db2a6070ccc21951f3878e0f0c8f942198432339a97dc26725f54c068688dbaa5f7085c6db4219843236e297ccdb725df08b46dc4fd38502041c1ed802f01a50a1e2de80e904c209f413c8db31b6a05747e9828683674bbc0d95173823245ca97bc3751b814bc618a87c0a5df0564658423784c608da975c1a70c9a157423884a0844b08946d8406b80d603d406952b786ea37042588dc2a5570ee41db83bd1b7a4a7e6df8dc70a2e0eb28f9d1f31b79472688a8fa899f7162c1674cb182a636aa2c5c37506e2339c85a8dba85af0b5c6dc446587aa33ea169c2d31b71091e178863f017e09e412381d9054e14f42d385bb0b16371a16dc083196101b602f8cb7030e06340c581891b8a36ac6d683cf096201b40448117093e12648ca864b08ca0b6c7e491c8a493020c0408db524770bd46d646c384ca019c3614225844a36e290bcfc71b7947ce7e38dbe8427084c6dc51e7843636e28e7c18702a147268238036a37f003c6de51bb846236e228ac507063e0f1c1b245118a2a1442888c09703091676069859d22220f3c2ed51b3a366363c1ba8f6aa3670dc41b98da0a3633e5c58051a191aa04944c25187a56e35ea8bac493222137f66fe8ce4a1df43bc12e515d833e0be287fc8e3024a274a2adc5fb0ab60be287ec1eb004d433e24e90cf01a5424601090909fd70fa4257435fa3b6022c8e08029060217ec1af8feaa1df007401690eea1e303a435e50ef853207f2873c38522ba116a867c0c50182023404491b2a19b15b487750b7a1e2158a858c0c301824064189505d880e3b4282bc0c50182478c2238498a08302dc00e8720a0330ab48e04feb818a030c046808b23e53f96017801d06a91d8e06292168dc31d8c37087da9d6b15c48654e75880e0e148ee874f0a8939be3068eb49ccb15cc4444e53811602348704e0d8482009c12e80ef0139382e1a592209c0f180c2f685eb0c0214ec10b852480a303cc0284e0383261e0a700c5250a7537fe3008605089937f61ba8ce29bf70ecc90884ee9beb15dc8ab4df381e237c61e583f89af30af47694d5b837e12ea69fd01909cd26ce4d98a009a7b073c69bc265040d34be07883f887f7128c1fd4d2b8bda18ec8e74d258be2470268dc6030c0a0d4268cc12513b1344609289729a1b417482b89649a1346fc8a04d078ada341626b856099f70cdc231839e99ef0b940d19175029933d67f28f6a919b08fc17c48bf80424332408c0e120451e9e1f385c68f47461c27746a980c61aa23c5c0e101ca03a46a646a980ca01a469046a1a082408a33fc479255519a630684771fbd1906026923a8baf1014263834b09ce0e1485b459380ba10b22b7cfdb08063faa282c40723cd13ee2bd854689130f74282435f89ae4722193c111022a11b20e6c593225506d68b4897c83630f341b6416388f23e7438b91bb0c8104ee2f38442815f12e407d84ba812b46c42e3403b8352128c302808f25de025421584bb0276058c242835f030218f4193803b039a0c540da834c807712140d484c109760f3c02e80d909460c541098301069a13ec2b8856d049e12240d880af031614142b7803b0f0d15be68c8d230f1634aa282c2810b691226127834d01b21a8c33884890122098c132803b1ab513ee27d90ce89131aa432c834d01b20a121afd2ef012a10ac09d81630946181431e848906be0732244c0d9008a0244337867520c61a9c0d880af0312062c69d91a105ea39ba242cd8302b239f21a6cd7902b239d2144c3cf0bad073694f8d58836b036484c90330cea02bc35381b082c7058c88c4173806204ba0b1c17302c6128c06c81b50d4619c434c813b0352025421584c109760f3c97786050bae0c6c18082fd06be073484c8e7521fa0a2408887a2839b0f3c02e81a7039a1a64214842b069a0bd414490fd1cc90d7e02e84fb25fd0d36408808f04ae069c302834d0aea19a48648515208e12841798470839b23342b79139005e0d520bdc03b012105ce0d48095085612ec30284c1079e18f418088cd23d610a40b18ca70cc62a3a0b1c1a9012a10ac260805d0c0a0cac78e916106a904ee0d48095085641e425d4095a5de06a40b18095098212ec094cd371c31025604a816301b24bbc0218419094604a409d817b096243740e687c325620d7c0c4817286bf0b5469841cd81b2023c0d484a31a4a348472b83b9039a06246888315011203fc68d83271a460e8c33f86790e020fbc00185bd1f8234aa193c3d5064d073602180d903621a8c34c867101260e8c69183d52492114c23392471a2105ee04a80d925de010c20c84a3025204ec0e6817b1a51073604a80d9094607340c481b105bf1a8c34c90b0839b036497787c3012a04ec02184a31a7a05ee0c68173a1ce06c20b1c0d9012a010c25190e7036904ee25180d9012a010c0ad813782f606d204ad2ef02c602540d484bd21ba04dc0c4818b19ee1f0c9788dfe826f00ec0d484bd21ba41cc09b92fa812b181406c92ef0352058c25e808f2426128c684813719ea062c04a81b111be4bdc0b983a307ce341c09d89e4826f0bec95840958c0a036497781a902c6))) (q (q (ReplayFast.packedGroup 6 0x91c6de843b0152040481a815925da087e1158ce68293052498341d98a0e00420a4d309022e36ac0c982471b7a10ec00b8dad015200cc00885071b8e05240b8c083010a36d46df83d70aba05c41cf4149822e36ac05481931b72091c6de843b020240d40a481591b860b046d7863708710046372801106c9005e1238dbd022e36ac03280a90102063c8f38db304de36dc0ec930909fe005c6e2843b078a1a1437382d2802f00ac0128269002e371c0af82471b7a00cc00f864d043e0efc1dc8dbf1b82173c95a8224843f005c6e3864d005609bc6db821f004a0014984826901a6045c6d5818f0102019405481010cfa1a640b284530cc509be00b8dc7022e36ac0c78081048e36f40548101004a00ac002827505ae09a4069806b01f203f46738daf1b8205641dc8db91e621b246e282c125e109a600b8dc7048e09a46de41d9802e371c1238dbd03b209a61e891a483b3057c019801f004a00ac11282471b7a045c6d5800502be005c6e38db7043e09bc6e2843b005600940699309031e02a4040806504d21a14394867d0d32040401981d90c7e122c22984571b7e15741cf41d9a26215740ec426f805600940698033003e492c7b1869b05f109a610f80171b8e057c1238dbd0066007c012802b000a0ed41e283bf01a637146df924b0aba08967b182f8843f08f400bd1e71b66045c6d5818f048e36f40548507078e0a4c1238dbd23ce36cc28381171b560404012802b000a005c06a930d01a637041e783cb1b8a1b846df4017848e36f41e391e71b66141c08b8dab031e020403280a90d061a1480a86e704d2087c6db8225001e339c00b800706ca0504817421f822e36ac8f38db31b72091c6de83c7031e02a404080650d064054283821f24ae36c2134c2471b7a0f1c08b8dab031e02a404091e71b66141c3bd424784de091c28e8db2848f045c6d58033048e064c86d8dc4848f00cc01581171b5609a4054826f09fe0a3c14982c1000a36e41708db7062a1d5c6e0930d0626019416d8db505ea36b404087830d06073c3938db1048e0d9a170c2e107b643aa170c0a926120a3c13784ff05b636d417086c3010248ea170cdc7006616f47d48dc0852709cc13c8db71b6a4c2416d428f80660ed41b3428b804a00ac87a427185ea36d2137c03306d509a6019836b21d60f646e281171b560ed40c983cd1b824c3405483d31b7e02140328683202a13fc28e82091b65045e1348117047b0a046e3411784d20a3c6db826f04e236d46d981170d6208f427f815c847b045c3588269051e36dc1388db304de36d40e991bf04d203441b44117822e36b4134828f1b6e09bc6da82711b66074c14580d101520404019905b0d3208f40b2853d0a82114c1cf8dbe851f0a3c6d9827d04d10896984850725420892147c033051e4c2414581171b5a0204054826901a200cc00283671b7a141c3bd82c102a10a2e13480d1017a045c6d6811b023200cc0c88dc52376339c1458dbd06ea4adc8368dc0851732dc3b842698066146413483671b7909a61458dc700560094002851901a603541348db3022e36b40548507078e33ea145c1170236046465b85b90516156c2ff428b8caa146428f85b70b76001408b81190b7246746df802b004a034c06a8dad0152040417082f906260a4c6db828b0d8a1a643ed91ce8a3f32dc08b8119023616e48ce8dbf09fe147c82f8dbca33b157417c45b98caa146408d8119006632dc2dc84ff0a3e36f482f83991b7d417e0158025000a146406980d504d236cc08b8dad01520efc67dd05f031233ec6d7505f81021dec16090c28cab00ac01280050a32034c06a82691b66019c08b8dad0102046c08c80a9020200cc65b86490c9a17fc6e2819120be36fc1e08654a0bf15641cc4655816a1a743ed45198a3200149868dc12376339c07080df1b6e36bc18c905f1b85146628c82d51b71146600f865507a60f2c6de8dc1017e146232ac1171b5a020405483b504d236cc03380b50d3a02fc080801f1b7e1f6c6e283d9079e36f46e0851986ea1c8467342d7804a00ac00280d5261a034c1e88dc085a74b741b2428f877a0f1c6e08fa91b7909a616b800502a102a613082691b8e00c4054828f0a320842147c2d3015109a697d80a883b31f6c6df40a9814a09840808033003e00940158031000a36cc136826504d2371c6db8db501521f54069806b1b5e339c7b182f51b5a195412281d9051e36c48ce85b31b8a4bac08d84151b560e7c0ac8dbf204648b43ed52eb996e144232acdb304d236d417a80a904da371c0028655239f371434dc64d25d6105425046559b6609a46da826d1b8e15746df853d05ea36b405981010066115c3ed869f0de60e3419181071b7902a66d9826d1b8e0f5c6df83db1b7a0c8c1ee8dc5004a09a46da82651b6e02cc05680a9020200cc00f802b1ec60bd46d684570fb61a6c34f86f3071a14f40ec8db1039e195401f930685ab0b548e7529f877a0f1c1e18dc11b7a36fc0468756a0cb09d48324005800a339c94f8dbd019e02ec9884005800a370494f8dbd019e4c061bb9300a6230d9c987c0230e414c360719306a61708c4976529f800a46966e0818786ea4c1a055c3c5015636f2002d30723ce36cc03381870332067c0d3930b1b5e36b46e280df010200146de80ab1b7208b48868db71b760994020902e8157) (ReplayFast.packedGroup 6 0x90412e423787d216fa115c7390d9a4894274422598ae3634628421f8ae207dc6c442198b3243b2109c34b09cd08262ef841e840f00cc011812e840704944eb41f195622a5c1f48a5a83b302341ea91c283a739ec71a81571b01072623b8c408367305423d8c46830f31248da8c6082e3099c819416da3660ddc6cc415d89ae134429d41498ae20fe20a2c3852326117a08bc4c51385034e1c291530a0902ce2b487bf0aa6157a058c4851d8902ae2bc85be812715cc27e406d8ada09042b240418502471200bc1311cad00261dd80dd0746115c0b2869f0d3a1bcc33a83870012024a006c0e7221d001e03085b707ae1592002c21f1b720014132822d1b6d0016003800d000a4aac1674005801a46ec002800701fe005c6df8041242d005e0598dab23760f0c1e08016800b01b40068007017a001407e929f1b82371c1dd8dc525e236e2036c00d058201b46d992ab016636ac00391bb19ce370416780fd1b5e1a4c6db406d808236f403690851b8101b60208dbd07760ef46e28dc70a46438a020c0b31b56001c8dd83b9078e0f146e082cf002f371c00b8dc4801b087c8dd8ce7008236c40e7800701aa01b4332902d040a02ac831800d1b6e08dc6da8207016636ac92482f50406063c6d640ab808236c40e7806d0cca40b4102800701aa46ec673806301a6492433d406d808236c48dd8ce7007e02cc6d5800701aa02fc03680788083089c6dc400da49202cc6d5800701f236bc0c580fd1b82035405f91bb19ce018c8178041001901c60a29021204501b60ac8daf059e0ddc006cdbb21a209ba003c0071b7a01b400683d901563712006c00d1b82001c6de91bb2602339a036c00d1b8246ec673806d06ee36ea036c0071b7a0ca40038dbd06ce00346e0806d000e36f497c91e71b664c241ed83d31b8e36fc2de80850d85003600680071b7a045c0588dbf1b8e001c6de83cd000a01c48d48db50a82479c6d981d325f209947e6815c822f13fc0d840b1800e485a036d1f31b8e001c6de80118a2e46f2003c011000a01b4058800680db0044002806d058232c40a491bb19ce00140c9818b1b8a36bc6dc92b72549034e1608011000a04f4658406d8292061c6e091bb19ce4be48f38db304ca034c0068dc706e636ec10486b90dba01b408b904b1b7e0f2c78e83f90a7a441208bc011000a04fc08b406da3ce36cc0c38dc101a646ec67392f904ca082435c86dd02924c240068dc706e636ec6e18011000a1abc6d8806d1b5e05346d581931b8a0f3c7da90a30b7618fc2c7414980220014003c14d000d034e28380d2800f061c6e0800701a700346e34007800e13fc97c91e71b6636ac0c38dc104ca4c2400283c703b2000c16d843b1b6a37141e791a8800f36ac97c91e71b6609948dd8ce72612018c0698dc70a0e0f1c0ec835b0f061dec33d800702822092069c187001a3702055cdb905aa064c6d540a989a213f2006d2ef1b6e36e4069821b1b66089c6e180f719ce36c405e80a91b5e173c1e88637015605240068dbc8293145c24d81070b6614ec19a856b09f900361329309002200140a48363029a36ac0ac876b204600341614149839e09949848011000a081c81686652046056408bc14d1b5502ae00880ab1b8a005c83b8daa81a736e498292ef1b6e36e4118822719ce36c46e18265015236bc2e783d107fa12c46e280ab016636ac924876a81670044002814c8153370c07d85cf07a2429a053c329020d009607e9064802f000c0128005002e09d48454025802200b400e802f011a36fc1df8dbd0a2e493a00bcdaf19ce36dc00b8db319ce056405380b304261a846d840178502056405380b10166004400286930582005c25191390366436435384ff0d69005e32683b5093d004601982471b7a005c6d68011076a0f141df82191b89004600b8dad022e36ac0548101004a00ac00281491b8a05b40e480111b8e05c41ee80d3044a3704167909501ee36bc6db8ce702b207c2112c1c9029237140088dc702e208940b682471b7a045c6d580a9020208ac6d7818b06ea40d49858ce68457091c2c58dbc843309a46df4011848e36f410c8db30a0e05246e281c9044a05b408b8dab015200940158011031636bc8dd908925ee339a0e4c16d043236cc1238dbd03920a046e3850704e609e46db8db5050e05746e086b90dce473428a8dbf1f5636ea0e4c23d002e36b40a48dc508ce36fc229816d043236cc1238dbd0a0e420c2a082791b6905b60a48dc502da4c349848dc1051636da0b6c2471b7a045c6d58dc30292371400b8dad004a00ac115818b1b5e46ec673816d21124bda0b6c4b3017a03448518fbd060605b40e4422b848e36f41b182191b66005c6d680a905b609c210cc27d0432091c6de8375045509be1ba8dbc84d3119c1cb422b8292371411280171b5a045c6d580a90066009401580051b8242241e78daf01a6062c07b8ce702b2370c258849908ce36fc04286b7008200fc6dd88151b610896012802b000a035498680d3079e37020a4c149043f479c6d94149845636bc0a48db7048e36f41128dc70a0e045c6d580a91b7209a406f821e84d3064c21d80108457005c6d6816b029236dc07c80051b720c540e14225829236dc00b8dad000a05c41128daf063203e40b581c282e3005c6d6803302e108960a48db704ea0b5c08b8dab0326)) (q (ReplayFast.packedGroup 6 0x458c40c80f10309451606080cd22893e160cf8f84a10f0a84843502f80522602001c003205d408e0019022a03f000c80f4415800610527f0c0031fc1270e00189c29b5b000c6d6456580061592394c0030e511a7e001869e8ef7000c3bd5181800646021e9c00307a5076600181d8a377000c919410b8006042a10cc00304313f4e0018fd2a073000c81c51b380064afa012c0030049010600180408b3b000c2ce517f800645fa269c00309a5433e00190cea10f000c84351ad80064bd28d4c00325910c160018304a06f000c81b433b80060cea72fc0031cbd2a3e0018a8e88bb000c22e50f7800643da7b1c0031ec54696001921ca33b000c8d447d580061f52897c003225d458e00191628b3f000c2cf4fc180063f02845c003211500de001803684ef000c13b49fd8b2a09044fe519987423f7a4fec9fd0c9d46163d491738fee07ba8acd0af22ad0ffe23b83fe9503123c9698a8108dd454e2ca864f0bea17cc23682f5188d0a7e14f90eaa2a3165487585590bea311c17a92d2a28b000c06792fd246542a61a588670e5a1d7434690a9046d07361bf81cca20703bc0c049fda20627f462348c186960e142eb90a91181441e018915099fb3bd467e44638bea46b42319106a273131469f512d8c0a1fda1a7c34f247210ca895c5fd194d40f681e87a4a21f000c20a92c5006d156624785f90be611ac2ac90eaa2131ab444585570ca1441630e844721e942be00190aea1eb000c24791ed1fc243aa876c43b23f916862d09296a1d7123c32749fd89ba27f2872c0971e611d963b28236a14f123c25d50a3800619448bd823f0829427e2d09228832b06540ba81c280e30384038486190c218aa84ad1730299224626588909ebf141c7af508988ea356a6a3cd471b0a12946c050858fee00a2832c56d0ac1417e1a4869b898a1a6a82ac453072d413e2b99118a097182c2bc928ca09315cc865503d896649ca7f1c4c506c6139c8ac879e9aab135c2d08d54837706ec7f1502f8bfa1054121c24305f13b3602e8ecc9c0315b48c2918a9403085470049e98afa0f8c2df45458a8a16fa4eec9e913ba12045004ddfa05e379c0748ddea05f036c06e8f2a88c7118c1ea91aca05b15ec5e84d8d8c1a36326edc08300fe02146ed502384ee10ca810c34b236d407e2ff8415882a104c01b501581f20c6415350018982066c25c4ffb899615e48734fe189761a7c25c42098e0a08227e6c06d07ae455a7e5c98103f2009c11e80a901de44b26d9d1571b6601b27dec345226d3ed61f985da9f2331a4615847b19213db695e922d1b893d960c992c09e63090484e4ed587ae4a4275dcb8506922ed260ecc1d18d915161d085449c5b40248a28fd69b9b00648b648e7891e48a2101c20311cd371e246846e9b8b00f406f815b00f11e0e7af8ee71eae3d343c18f028b7317742dc4213869639b41094dc39fb64a8c1bc409383f2024a6e0c4cb23ed36fe262921e9b7b101c23b92609b77184423c8644953b131454e4db987d2171a6dbc7e5207a413a6dac5a1225536ce1eb83969b63021c12b48eb91d6276a6d7c05f20a936b60f981f7006d346668c88e89b5748dc2354d8d8c1e18245754d898d7e186c5894d63880e10fc2824d57a3a20de267dc47707ca034a679cbd518c5339e1f583e7173d23260c488c88d3f03ec34f4cb78c263b52658c19b2211165e2b4859693af00c44eb41ef89c607ba3abc3bf24d513ce2f6875686bf47ac1af44898c9a12220efc1df09e5096614e8258988f15a4956435d8c520d720e6c5690399305603f8dcc974f0ef490d401b80ca006a4ebc01f1f95102e309840a86bb18241ae45b186524c0a2b2c55f0aca0f6c2d8485381da214a4e1c05b2001232606c81ae8ff304bc098805d11690b8e019814f05ba0b8c88a4783839e003c35986c704da1e0c3fc8f2c904b016419583548f070dd41178d828ef7067c8d4409181b64664048416da36605b47b24771a5363d2a3adc44709711d5e2f985fb050d1ca6096812b02151bce791872d0e5e1ce43bc8d63243d1b9e46486308dcb47447c846e1898a1a7236ec47b24e91b2615081bb06350ffe1ff8f9a8d87486467e46b98c6e3b0a35ac19b213d1a6e34d888e8d6304848e945c58c863f842e246a18b021844291469f87a2010234ec34b1c7a1a6e6ab84e68d271314285416d82da3de2342c48f1d111a0e2b982951c59195605783f9097117762ee8c990b0e327a2eec57b0b0232522dccc9d194a15e465145999d923a040ac8d868b1f036c80f458b831a1eea2adc0231f51154e2628ccf258e1e7a241c57b0906488213dc27b0b6d148e3ad85be8a3f160408b451988560b8228ac4b72061127e07c81ca8937090c0f441dd80ba10ac0ee813289233abc73481591ab9122e119848584fa08420f3c38503ce1512054c56b0151117e26185dd23e215821dbc3b707460e2a21cc2a106350f4e096842b1ed90f0e0d3864d03020f741c3c16f09410da60ac8cf286cb062c0d74335824a26b2181c621092616ac32742e180ba36541ab42dba22a0d9a16bc0bd1d750b5602e90e485a7412491042cf8af6469a161c3c508760d92149c18100aa05fa147c05b00ae060a145c06304ca40ba143d11506d5058e23c81631ff509c61f583e5174d09be2b4856d054d09a65ea8c7e848f12448c4423d8ada) (q (ReplayFast.packedGroup 6 0xda46ea4ce7869241825c8c3e707d62e445d9492b99ce25841f3892a8aaf155c17c4d759f8e35d26cfcfc7237a1efa6b2cd651ab932ae7418d9f19551b2e36583ee9b4b2e6c5e88481175136464a68959090225f2655ccab1a41339e1f283eb12612e460c38ce707d62e4245cc351117135d68de856695f33e3c5e68c0b15f231ea438cf4d10e2360a6b2cefd06ea3c02003c0070ac102e66c880b91b3535666ac8ef306ea3bc24bcc35102d9035e06b80df1ba1255e6ba8d64929325244ab848112f135d678683731e2535ce6b983711ae9367e1bb8e8a8a8336946cf85411add488e1e784baa36b30b462a84811925467e61f8c5f090232928bfc57b0a451dc63b8917f24ca360269bc1cf051634da0e4c57b0af230da0c3c1c9030d464687191bd1d11412e8258f429cdb0d247369222a313184c7674c7d87ca2f32610c3f51ead061e6108c7d0902061a0e4d1b50392061a8bfd29306e235ea877d28f1eb1412e6c183731e99223e1a4913d111d409e73692989d633a0473d85bd1ce13a4e1f38dc29a9f13141094cef99de353a6e1c34306c6370a4eac40d13aa0cac2384e2da33e042c8bf4dbb96360d2c5964d5f8e0a32fa19cc16f0671171e1f482371fd61a342e392d904ce06348134bfd83d613a25c3c08b010e097256cc5710116021c877825a95af2c543368b18958b4b142ff4ac38af64802560c38507612ade26384e71d26195a4f4d2a3167d275620691910295230e4af83e9125d0cd64618335122124760a78e568f0304b409584d28a1b2b6456d8ae11b762b5a264cbfd1b7e2e1a222c9d51409097e1f58a5282770fac5d540ab89923e2c09d862b0eee1c140558ab9157632fc55b40ab827618a47c5862b0eee113439c80ab05de14ac12f84451652488c59f425f9222488c48c40ab8276097c5948b411f1618ac3bb873924462cfc31482ef0a6a02ac51d425f82763e2c31587750c52113417784451222246c201825e888b11149708eb08a1705448ca90ad25cd11167588151215a065c930425f89963b4209dc13b13d22434315877d0e92097c222850b1576224429a8ac68a17243431587770e722b02222c13b1589097e09d89e9158504ee12f8e2d13d2243409d8a43147648d45ae862b0efa1d244488a4684bf1e5431489e9121a18ac716813b05de1dd4152877d0e920aac12f8d5f080202ac4488363080e247c5a98141088a11d423591891d0a3f1c0a68e78815702ac5a2425f93d22434315877d027618a415582ef0eea1b5432e891b16822dc40a082cd03fe1e045b281f90ae62c7c1f385c705064b5412f413b921a18ac3ba82a50daa24745a18b6f06c604ea055c4cb0c561df432e87490af202ac286850b10c207ac0fc8371236e2e4a716ce2d13012b065608f0b156d38b63ca862905de4adc4f4890d137226ec0fc862b0efa1d244db850d899638b42bc904b046a1434141825703fe4b5295bc9e924d718a429d51bb86d60ccc21650a3a3da46ea80ad1ff214536263068d8882f7035c0bd4fe7885249aa658c2732029275e07d8cb08b1f00cc4eb43d3884e0f4a145c2650b1d0646070828a826f037c09b400d831a0032004c191001138362b68e0c9123185c44849e98a56132431887750daa1e0448c8b3f041a2b023c0c7770e721dd48f78f0b056e2adc48792b7162d13267f38ac505561e021a0c3410992139a435c3eb13d219842df85c7095e063443552c98eee1ce47858b1693ab272473989d4a58f457418952c58bfa0bcc969435980ba0d62960c349068a2492924c6210216492209dc14102763fd2106c2ab1fe907a610681e8a57f15ec65b52b78daa3fd20b4c0bb02d148a60b78754a377123c2d6c303245216b48dd52b5829e42b4208842ea55b31042038c6083d308fc0f450f58c4243d26b1c4771ac5457e4e8915f13bd4aae1a592a88f3b15ec64345b587a216d2048c265012106de3ce81b69edb115c7b6421f8132087a572c01908dd24363058ae491b3049448641b3836611e446c523583de2902276c5e309d92b96306860f15c936766ce83b09b5717cc6d546638cc612f2654d23519514a960988004a54732fc58e455b8ab61c826d5c5f9091e36ac875529fa55e43842d38396a537015c02d8184a5230b9c946c29520b149d60fd81f5006d340e31787770e0a1b3468182bea4d7045462552619b0638dc0ad8ec4a26344c47e04c4588ee31ca051c0a301fd307614c8026836f30746224169836e05a490a524984ee17fa91dc605081a17fa91cc04f086548de1838309103148ce73d81591b01459e8b388188b27164c217522d8c1211e47ef4393803211aa1c7c48d08d61a241c783931c9d16ae2d685ab103148960958036895306a42544439838210e22d1c56d04824a5c14d85a2a43b4a5c2d1c5a3151d486e2bb86daa07b40f43435217889a356a8f9c1410902196a8c0c1bf23d646046ad5089a1121eea2d2c5a30b4a20628f8ce09204542163ca8605210937368a8848f1b99479e13b842e9fc33f8432751d3864e1fe2890c0bd22410a3614682971031473e05f80cf0385473616c8232a31b061402c918c9bcb47346f283a3074237826f2cf3f074e37928e6cde71ea60e947a04f0f9e1e41c275ec1ab20190d361a68ebca38b0f441fc50f79fc23a22172d0f705c9470e787916c9eeb1f0c7ba51bfa376) (ReplayFast.packedGroup 6 0x18244c987cd0f9e260c23e85c71fd636e411b81ab0b160582361c5650d861e544c146c382ee26cc32fd0030efe1ccc3be86eb0eee179637787391aa516be2288e368acb02a431887770e0a2efc0bb86310eee26cc2b289cf1dea276a2b2c6310efe1ccc3be86eb0eee1bbc39c86c31aa62702222c4c51b450b364968343126d05de17d80a902ee2b8c31687750daa23844d0820d13bd05de18081770aca197c44c85af059a11144e742cd9b1a18b43bb8739059a3c2c50c42cd859a220c47242cd8c5a1dd436a877d0cba1ddc37787391586487c1a283e71346278c2f291b7012a0ecc0a0903b0599197e46a897f130e0aac53945af9952264c4e5862d11321ddc6788a14888b220c4e44177815205dc22289d111c2197c4ef44458602111430489a8888b18b43bb87390b5e11120bbc0a9259605da4c2cb8d24322ef20bbc985131a05dc37345658a5e02a42b282590602420a182d1db0ae20c1465a5083a10615dc58382a30c561df42b886db14164a141208a189e2710bc2c992ff08592efe917915e8b5f131c2d743059f6a0fc4182456586022efa26fc1f31e25126e26f849a89b7394c2b241e989b607a21c8c4dd072144de04491669ecb01947b243d382560f4a892c605249107a615981e8a21f47fc88746dd8c261b72873c30b1e71420e2b882a323b632d47da83f1151d41a68e987a49e1b1ce45548dbf14b92efe5df80a9223215a47864c97a4424a6464b4f0d960e18ac3bb8739131a26447858982977f02a47868bbf13193c365378a0a8b5f139c1a28fc5138115fe26390e68afb0fa431885af0efa1dfc32e87330b8e08dc3468feb0afe15f40c68ebc9c3f15b411e88ad010e02645478fcd0bf642bc0b5918a871f47ac1c78f0c9c1b38349408d45003e008c8058db30bf6387c8c54f2f85ea060244cc60522f1213e44c914d109d3ae62b6824122ae45742d280068cff19fc75c922c8a8b15ec2a24eef93ee281c80d8a049aa736fc6a94ecf8b0248026a9cf2307ca0d14785847908f60ea4841837894df28d452e8f2f14dd34e66a983731dc52efe801877724322612557c88b08ea1eea533cb070c561ddc39c8705155e4a644338a66955f2a0c3368a64815314ac054435d8af62efa054c35d061602a247dc64f224a12f21aece6522c223ec1ae862d155e292a5d2cb99179e2f1c7678bc0955f1dd47ce8a45021a290a555d223098129e690091370aee4a52535cbad178e41ac5d24a6988c6157a3c0c5f90f0210ca52bc1bf242928be7ee88b491f70bec05446b186ea360a0d2c1a502950c764958f568153180c426916101560c048b08b5d015228c45178883146902a6732831d01524584014431d9cca4584055830122c20c7435888fb151a2abc52e83851a7214ac55448fb8c1e458418e86b10c561dd41528883150e23ec2058a788d632d745598b5d22c20c7452c88fd15122aac35d8a7a863b02a418e860f0c560aac3ba86d51f3a1a1c23a82cb0c8a3bba18ec0a922c202ac0df8b5d0c1e18ac3bb87190e0a0c7453581bf14ae220c5468a5d0d6229ba52bca8714ae41a4534431d8152458418e80aa94d72aac52c8a6b15121ac680e86b123c947be3be865d0eee1bbc8f740a99cca02a2204c05306a502a629a89930a5602a48b0928f081102a618080a8a51f1df43a48987131e22444c851618c064582054c0ab01522604940ce0d00b208f2007c1cf0516003a8f7c747046e0dfc8f7526986c6293a8f7c5770f7d0eae0a683ab0161358604b8d60a23730b462a8c8b0a0a2eea38ed0470e393e661a1856e9cab441c0f1452792b20e1449942458a4e09147cc49fd848239544fe4925964a2de41c28b548e3b3f2488d45a78b52169c40c47158c361c522a5c4c70e361c7437b875123de49a42a547b18f62171c49252718af20e1467c47158e2a2e8261acc3515d2185c5824c358c32186c61a4dd594a239cc53047658eca3faa6bbc10f1e6d35ce6bb8dd51ae520be4178420a4cb49dc2d9413b87ce04ea91acbdd06c630027d7cfaf0ee145161eb864e95f30d4422483f515f143c694f832b21c141be2238fb6a05b49c49404e558be6311a707c5610ac613741cb43918722169c2af4d459c1a015411e4cff99fe383c6a281571ca9086610c85609f8b0d0c1a489c49e5f183c7394245819a09148ae45c1a1e2170249ac93519fa24fa789c4db03d13c3612388189aeb13cc6ba4ef1a05a2f22745c44d02d93a1e621897d02822c4a6fcd0b503092be657c8e451ed533168b68d0c98830d2c4e64c3d86c63d32488d1952562052a487c9191222243c6a7891a981b05bc209839508e130160688df891370fd4228816c8a1b226c6628c04899313242c3850c854f02f405f85b684eb09d41534bd59882072461e489b981a226c60441b383662f52741cc0b0af6303a722ce4517f20d0c1a48bba9c8b0d141a48b8a836b25ec4b981b512d914362868c029c7f438c3b84d9787ea1dc2679d06f18ad09a624b82688f3b15e43ce4be39f8a11b2134c2691eb914362868beb24b22f8a0d9c1b318b611dc61b4bd5836631ca134cbd504d233cc23b8c42895b0fac2564a4d868a0d245264b83868a0d245c1428989820a2425d456589a215ac2b2487d90fa38fc1b98e4487770f141dd8d969bab0ddc1ba8f2e9b97069c8a24d279d223a1c69343699b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce430482c3159e0aac19d8bc7253a2ada161d0030eee07943bf87330efa1bac2f241e580ee033480187751f3a1ddc39c813d04f20b240f2888306762eb20f2c0cd00ee04f416490030eea3e743bb86ef0e7209e4161833b15ea213c44b82ab0f761b6c0f285850326400c3be865d0dd618241a283e7240202541be858320f90b2680187751f3a1ddc39c8279175e0cec7858c748587400c3be865d0eee1d3430492ce83db04f403b90030eea3e74066827905860b240f688830f761b6c423906708ea11e42bb8b97252e44245d141eda0061dd47ce860908fa1dfc399877d0cba1ddc3778ef507d2406c3468feb03da48b423a81a90f3621a400188628593400c3ba8f9d0c1203348338bdb1ce62e62161d0030eea3e743bb873904f20b0c164833b8ada387c12081eb08be13a2164c609059239cc4418bac8593220c5f642c3975e3bd45f7422b8efe1ccc3be865d0eee1bbc8a685c683db33f46dc914d046e1a347f587b104ce11fc75e413d819a01dc0f68a351532183c316877d0eea1dfc32e86d50e660aac16488011566200c52e8901059608dc1f48db9027a4b641368ebd095d07b6066807704f2400c3dd86db0efa1dfc23a83c90cba1ccc0f68687045611e423f88f5151229443f887ef0b0a36e475e8fea83db01dc0f6400382de45ec149800283db1eec23a860904f207b423c802922123752115ca53152a400c3bb86ef0c1221841a283e70b0a46dc1d99033012907b65298cfd14c501de13c81ed23d606fc06684c91132446417e8077045641ec1618181037605fc1288a8f05f20cec1ec85fb05660f4c7f742c3913209e417e822b20f611d43dd91eb037e0bcc19d8fef0cc62a3c6c683d90c561ddc3be87390dde1d241a084df0586165c2b3833d244232841f38bca8683325c0eb8345174a2e744488bca867709e417e822b05fe4202115c16f03760e3a03bc27903da0a5417e82ff23d61a246c6862b0eee01dc1e68a8f237e025c6b0812105ea095c0f5822a80ef07b4264889904f21a1c34484cd1ab644648f581bf019a01dc149818102fe09440ee80c786760be203bc2791ab6363431587770dde1ce444c86890d0e13341f0862905e601dc06382c3913247ac26f85972426159c047833d24420ecc5e540c789c614ea03bc279052a0bcc17a88991ab6363431587770e720d043be86eb0d121a1c26683e1037e416406391eb0f761b6c2ab84ff09be165c909856700f60cf4277922106fa0de44a48cff00ee086c13382850d7a1b1c37186b30586495c73345978e520f4a2b3d1eb20460264909455789c649aa264c0cd09c609e40f682fd099211d43dd86310eee1ce42ab898524323c2c6044557a3d615b48bc82410be217b414d8eb8899309e43149216818f41d4063817e83db263413c91eb05fe132488c8597017e0834250827903da356a106d03d02de3034838812d1ec6155a0f6c0d5017e09e488c860505fa0bfc06691eb037e18a434491bf01e204840958427025a060485782f305ea17fc31384ff03da0dfc288856683db363431587750daa07b451a8a7f041a24020f6cd8d0c561dd436a87770dde1b6c3dd83c9045607b433f82ab05920b2c13680c91c0519fe5188fbd1445165e13c82fd05fe47ac0668629151e295c17a85970d1211d41ee83d50f76159c26b8b071305165e1e890390ac305742b344c984f218a433f8a6e871f10341c740cd860203343ca8279019a18148b940cd8b2e09e4271856115b2033449a87310c1e0aac31587770eea1c1436a8ff5043e15c426486c9044e22b2264c2ff0c52114427183510ae20a743908a8f115e132465a8fd302d9132683686ad1836468c5ef40cd84f215842b88aaf0b2e033429790030eea3e743bb87390db64864264459784f20334271856115b2461417f82fd0be2117465a86890a5e44c2066c4e304f2158456c8629019a165a398cad319fa2b822cbc2790c5211442b88e1f044e336c31e40cd8ae20a740df87a90bda165c06688ad012e32ba066c0cd1032069c39845618ac226360f782788cff1134844456184f20a8c2978b071306158480187751f3a15a42718aaf14ce2e0c1a483450cfe2e022b0d21b0ac1260e786916e8ac315a431e85ed0ac23ed417a8a56926f130c7e647e384821ea469585f1258d1f862bb929684f309e43f182790fc2135c4c191570b4215dc36d89ce8fc7266c307816103d63e9c26389c88fc309e40b081eb1da6271a3e7c43300b6431c09747cd917e4b423dac3450f6a13ba13cc7cf04f205840f587e10c1e1f3431647e183d6267c30687e12372268a3f0c89912fd09e60b081eb0fc2266430782788fc31f8430783012042276a3f0c99d069613bc39f870b1c7a267a3e7c16103d6400c3e6c7770e721b0e1a284ee8cbf0dfc907449b8566126a2b2c5f914d105860b080a9136a15940b089aa8acb05844d7816113020d1473792a9137238344d644218696108213cce73135905de302840d1b562b12066c569019a09e410c4161860202a40b08a0b02c202a44e28161015226342b2817720061df432e865f1c1a3bba32fc161015226343ca85648afb15ec4fd41618aca05dc0b0865f136628744e787e10fc6265c706857d1431197e0b085650f2a265a0b0c56502ee26cc36181610cbe272c4418e0d13910586801877f0e661dd47ce877d0cba) (ReplayFast.packedGroup 6 0x3a32450c42506ad05ce0108172913b39840ad8e04912f1eec55043c39f82021c1e14863961e000457e485d88a6125a42dc02507ba12f23f7cbc3179a333c5e847cb825a09da3b0c1a723391d7e203848122251d660fc80a88d7b0c2c05542d185a20bba345cceb1bb20dd46ee411d8bfe3f2408e91b2878f141c1e3925c8cc706140c0811125c90b0e80c82c28b6f000405543ab9afe361422b8d30836f0eac0db8c2e8b17112c66144f3a31617ec0364499898e3e8c3b0871a88230d14900875f09dd0f3e8838fc8875706dc67943819fda0a9c44e85b6863b48a425042e585b647243f742e39d66393a16ecfed20610b268e7909a858f275c7f042699c2e35340ab8e5c84170db41b580bf261d069635e836a8123018c0348d7c80eb33847154071861601d4314844f00e2336c1a0809104160694134420b8122189403a8629089e01c478182dd19b60d0417d81c704160b2410389c302c1024603a8629089e01c478182dd19b60d0417d8091058e09a216ec2c100f608bc1148de91e5a3b9c16cc26510b50b1e29d844f19b60d0418e844f1e063d843cb90e71e9a125c4388f5d0b9e3d7c0d942698c52113c71b842f21ce2172100c97506c6253a048c6290a7616ec2278f0300ce071c4df8ec50b160244103836b1e9a09a403d87e9045e37a47ab8ddf1e5a01fc1dc820084d3081c1b58629089e48f482540919c6e082c03d822f1bd23cb40218090841738dc76282c11b063714332868b0eb239f43e187cb1d4901d61858074834b0ab4163407580ea01c417d81a5137a09a466d834121cd069603a818f8c3e18e203ac44f0a6201c422786630c3e112c03a818f034a112c03d8df90865063e03a844f0c3e01c40c78fd5009e081c172418f889e112c331861f08660ab47048f3680eb0bec038844f0c3e112c03a818f034b04ac1568f36831f198c7ba820a80eb01c42278663031e112c03a81a504174a2c627418f89e6313a03ac2fb089e14e40c74071841e01c4314844f0a76336c10e8d8300ea188c0c3904b1e9a0dd47ab85cf0c9e0b6418883cf208e12641a8923d0f4901d60388629089e087410b820f04160bec16e807505c60c761708d9506d6412a171c12d025646a43cb8f0f092e0b8a03acf2d00ea1e9421a842f092e1e5c20882e39eba21c468690b907550b7610a816080e30c2c0384187a1c646f4327407180e20bec0c38539089e09a410589bd043e1054873418780e214e482940718616083c29d861f21aa0bec107853b043a01c40c3820b025a09dc873820b05f6083c29d821d00e2061c095812d006e0fd430f860110c60b8c16e877105b2445216ec61f0c02146482382dd01610b8e105812b025a00dc1fa820f1fda0db415690470ee1061e30f90d51eea165c1fa849710c6074c93c8b91030d01c610a8217043a0fd41078071040e0dac91e877080e3071c1fa80710896498418e4071838e14ec3008071075a438c1b582e322da395c4314071838e063c0d28070831f0fd424b89bf031e4b6c4ee418fa1de361203ace371eea217473e8075031e05bc752425f84be0f941f38a9484bf097c52c407187ea0e041608d0f1cae24ac6c08f2b1dca39ec081818b00e121ae69c8ee090d30f447444863892e0fd44958d0d1eb1217e1c68c2090b70a2c42d485d892e3d74686812517a62f9c5f08bf290b3395c46a43418bea0d0203ace7d1b060b049318e3700ea040c8eb484f87ba423a340c2650d01207671a8e3106e238ca400c20311d6160487f47f18e42005491c47ef87b212f2296d2651d1102e629680b906ea0ddc7b347b1840e49423d1c2351fad1e6e1b18f9889fb08a427e47498c3e170a398c4cb0e891ca61fa8f788dcb125c72846e388f6129c8a78cce8dbb13c43c046c78b023232163c625058d1b1609581848d7b081c2d84219855a0a642b88f312316090404b830909ba0862183c2ad0616462c18384dd1d720a5c87244dd89ba05ac8578dad013208f2359c12d1d9a10ca33fc94f127e417c4ba46638c3e18041a0c5f90bfa33da0d2c7c3034a0d02169c57b05a6190a2f2c4072225171e1a286e51b7d165e20690e685930ac408782c88acf123474d8dc68aaf0f9c3d1455387d61b72274c47b0aa5137e308836308f615ba264c3e520c10f4e5e8834b181d09d615382748793138c1a28eba871b3e3c63e8c7a868310345f1433b87d6147a164c20f1d95016e02d81fc858f35dc76542c3855a38b2157c349068a2c52142c08b1b6108de01882af03db082c79b41e581b243a20ecc16b05f104f6742910e819b07648a2407785362a3a000c301019a000409e807704f218c43bb873903da21645d9885f179e2b4c42e860f03ca2f2c318877f0e661df432e886a83db033403b86310efe1ccc3ba86d50efa19743bb86ef000204f40f682850d1a3fac6dc914d046e0f240c6826701ca40340328067058e2072142c2790c621ddc39c88a103ca3c2c63c41ed8c621ddc39c8279119e07947858ca083cb15b470f824103d60a6c547893709d1000613c80cd00ee04f4801877703ca07b43bf87330eea3e743be865d0dde1ce430482c308fa0004441833b0c5229ac005c16f081a27547b040018d1a3fac6dc914d203608dc23c847f01ca099c142900d0d8a000400586f10f0e0e348a142c384f2033403b813d20061ddc0f687751f3a)) (q (ReplayFast.packedGroup 6 0x5960b28f048493092477b4165801a4ae20a3c00d08ce051c86e83d906ce0ccc0b28433081105968718531089d051e1ec8324813b3f1c0b28dd7028e3abc06e809d1e0505960b282de82f705ec7344165828e3abc7818ccd0796027419883171be5051e78181471e02059477d83ef08c904062338e210202040c1c443ef87de14a66eb800d009a1c821f7c4671e0605941f780dc8a2b08bc77c41658a2a375c06e8f031f8e059228ac059001a47541958353209e209218bc8070c79044e8868efc81bb3c0406e84671c42010c00481131aba0b7c77f8673235d0b7e2cd811382263c04125c4671c423bec1bb8d5d035f08a415e8ede82cb0f2c04e85151d5d051e1e5851481b3119c710927b0d2219d204ecefd07960034666809d028e357495d83f907ee3c1406c8dd7009a1ea404f414781be041433586a7079600341fb8009094612c40d7818d1e0904162338dc51c4102760d484671c423a5c0828189013a092c351869902ca051c904424b835202746ae80df1d2e06241e58009001a0c5c0d7409d9d2e0f2c233800d07ee0b7c6eb804d02fe02720a3c4531f55036625180d904963aba06cc07f078a01a42338e21001200340c680d9205206bc13086a520721a3c0ce8e690876051a16fc4671c42128c0048f03096e3abc16f88c889b700340458fc11e0a119c71080090d3e0f44757877b01ca063474b8457035e4bcc95e44098ce20ca42048f010ce20ca47e38eff0cee357407184671c4200f4251800909b63eec84b86fe89b719c46d78f0106523f1c77f8677020e3c1c3cb83670606033c006835109b602a42948ef08cef0e8c1a980591bad19c67818efb1e020ddc6ae844d0a62082a337c04f025d19667d68d5c88cf119c77d8ccd1e0610ac31e84f506a1166e7e38d6489233c1c1338ef888cf0cf40068ccd0ede35741bb8f0124120f34355446586ee3572228cf7b12810fbe25b83ef1f4a11421f7c4b7023314e41fa40098232002478083a1999a0e7e86983f482330464757800904963c02137c07b1ab9092e25b8f02801300241258464801301ec004424b801201ec6ae824b06ee3bea125c00902323abc66690111c42055c7348197008a05441a085130f2d044e006801480133c0c1d08efb073e002473481191d5e003466680151aba055c71082730632065449a863d0062044c13782f904963dba004c3ef001211961f08d6487df0464757819702a21f0c93e82fb1f85002608c8eaf1bae1f0c74b8197029a04041d08efb21ba3f1c78280091dfd0ee60878934873f0e8477d83e102323abc0068ccd002a35746b28233065236bc7818425085638840ab8e69008a0e7a1d0cdd701ba00341d3837106ee3bf46ae82290e4208bc76f80231df21f9408386771e0e19641339196873f144c1b543898f8a39a208cc00d023235741c48e6902aa1dbc7104389823235740bdc00d25be447208cc073035212440d180730352253a07ac2f11ded011608c87c4801b3c0c0068011001a02fc783804521a23bea022c0451e0a05ec78083bd01aa0ddc6ae80f501d603cc77c8dd71d5e16f41d38983094a289a022c17b1e020ef400680d5017e02ec86e8fc71df63bfc1b38377010a0e8401980231aba3ee407a80eb029a3abc77c8dd71cd2260c133806503164142006c17b1e0203546b28efd01ea03ac079806907720dc477c8dd71d5e3bec03f880d0ce2003478382670cfa06240c58e970f8639a2006c0f51df201a40bd8f01077203cc75780eb1bae203433786790e021b7c831805301aa26141cf8f05001a3bfc19187570712114c29e859b0912128c2dd8fba801b03d477c80f31d5e03ac6eb8ccd0656011477b800d10710e7e07a8ef901d6375c029817b1e0203cc757880d0cde418c4c286790e020ee406a84a5031a0fbc2dd867a808b157417884650a22492a006c04520c601fc0bd8f01017e098c8cd8773001a14f474b8f0508ce0e7a4c2c17b1e0202fc1d18eff06563b541cc83551dee14f427c919b1dbd2036029898307463bfc195880d06a610ac71049838fca20e61148ede8cf705ec78083b900d220e477f80eb1bae01fc07a8ef904523b7c33d866f213119ee19580d50cf6098c76a8ef69073014c0758dd701ea3be40bd8f01077201a406a80bf017a33341d1832304523b7c02287e50cde1e1436f826307123bdc29e88390b660bc4324852b0a22411c450417b81e203dc6eb8d5d02f603dc6ae80fb1d5e02ec4a7417b82f644024a7c49102b6253a0bdc6670ce203dc6ae80f102f6375a4b9c2f51ded253e86f8e20917b4acc3ab45dd82de380212ccd931a15085e11682170f05001e5b985dd0aee2a9c0038795180214d44b98c8506921c340f58c1d04b2150c64a45dd954e001c3ca8c010a6a2f0c6428d11042639b426191571929001e55380071cca3212003c30105fa2a9c45e85dd0ada090400385fb05f2137450845dd99320c0464e82fb160a18541558c950bba131c8a0878d0e9a1da422a840117860dfc1c28a11194e31622e0d1410f2219744378d090b8245fa4a4c2e7026924fe309857b1c29228e7d58df107ea22fc1a88e09247e228a49bc0df205105c60b883b28fa711ec81f8cb68ceb19d43e949358856312a457c2c1028218dc46788af046242ac8568d991dae056c72348cf84161e5c1b581b10066053c69348af8c6e) (ReplayFast.packedGroup 6 0x38c85385cf043a14ec22680a91222395c490429f86020bbc13180e3016a499c85391ed091e173c29d844d053e472c80580251f5a2054119429f889a067c0a5426384c6123c87585f508d63a2405a926701f2038c853853b089a45443d64263891e3a2487585f525a60bd423580b524ce03e407190a7255e1eac22640f9891e0f2c1e8829e81c7038c07c840d026103e607c8559258a098c300861d0bfd098e13180f9091e11ac2a880e3016a454c2ac832705b604bc1a7853a84c7123c07c91531d1243ac2fa92d305ea4abc29d4247801a16cc87540f981c602d4933824721d60f4407c8a80848f499c24785f508d605de1038e4e81f302d4247800d21d6067c89b85b281c73b1c05a9267091e003487583d101c611ac9698247226e23ec2a8863d2196180c29d40e382de17bc05a926721d60f44006848f08de03348ad88fa819b454454040b5a3da123c05a80e3037a05d4969846f0bea0034066804481c702d424783270ff2123c07c85f508d60eb405a830b01c60c9c3378301096e0bbc49a877081f302d40bb813081c7441409840b5861602d407186011fd21a12071c0b501c603e405a40e3a2a2123c07190ea81f306641809151015647b4247859f05de373468c80ed997a3fa2071c5f5072502e668c8279245d02d616f80f9091e18fc2518199062e02f405f80d5037a03ec07980ed258a39040a980e30c0218748828685232214b4354853d0ab23cc41a885ff1ae632ac05c80b505ea157423740b58326114c1928469182a0ca405a83bb234221f205acc15090e1c8c3928699016a098c74c92471c510ca60c983c5087647f413187b706e20dd46b443259bb6148424387230e4a1bc405a82630d161edc1db8f2106ea35b2071c301091e128c22982ef064a43ac2fa85f308d64b4c1d682f50d520c848ab80ab0f5a038a190c3011301038e0718d1900fe38d47138e2b1bee38e47198e3b077a0c82192c3010b663cc44c0432184c6064c876431783320c048f6848f06420c5c020432183320c3487585f525a60c048f68321103103e618091ed01f206643ea832521d63b1c0e1432583320c04247831787ae1ab40e142df8a6a0c0424782df08de11ac2fa800d21d60bd40b790e1239e16ca16fc2df21d617d49698317061a40da18bc2df060243ac2fa92d305ea4abc19087ab062d0c860b791ce862f123c16f8e8910a10b7e29a83d705be16cc2a8888885bf399424792770b520c040558a4885b7113485342cf85da113214cc57b0fa509be2d3915884c342345d041ad8b0211140d685be84b70bec000424b9ff238f2124c3e5076648446df4221811e3cc20e8c363187506be54792370155067687f836311bd05ee1b188ae82f3149c4bb41698556449a0b2c6110c2e310a0a3c1f91301044e0b7857b059e115411a837f020f44ac17c41058af61702080cf2f04b503d62d2929681cf19fc4b740e39a324a92024c181052603c402440df834e0e1a06ec07b0cc503660b7816917c502ce27b863c815b15ec2c440a780aa04440bc812e813b026412d4063a512361a026c063165a14e4298853717d20c04026406397e2018c04e8be900022cb204ecbf10eb2298a031c2fb165901365f98bef14c62fac2c08611052a45a40f585c1004e2fb2022d163001b0a048754009815a092c0268329014e0d9c0838797001a3abc66681010012011485583410a25002602683d91e0a443478083b509fe39a4004819301b235740718f0700c6027477f80851dee481c13592430cfa1c9c37885910b1a12041f3838a801301341ec8f05013a3bfc00486650d2e0bd43ed8e96801303646ae80e308ce388401e800900f1029e07380dd1e02027477f804d014e002407a80df07b20ca41d186771bae45b402c80b308a103d606e8f010012039c1f3894a81cf002449340dfa1a2013206ed10d009b33340068eaf009a0b7a06cc467035e3882056cf01001a3abc666804d9e0612dc1cf400d801a03746eb804d00c609ba026c147001a3c0425280e7013a3bfc1e0818d010a0024814804d1df603640538f0704ce02b477c40d9801a0b7a056c00d01ba375c0268efb00b209ac124404d801a03746eb8f0106ee09ba024c14920fd003600484671c42027477f8147031a037c77d83a1094601246eb807b001901261d28508801b128c006809d1dfe051c1e0818d010a00246ae8063126d00360268d5d00920034056855b1df902b60a3843b02f5013603980df199a48241e6836d0a2e146c78382db04d603d2024c0df009239a4026920904c200341e68fa9005e442a026c0491cd21454006826304ce3bdc783808b21650126056809d1dfe037c77d832108ce38840248147031a0214004810324f6435c0828d5d01b2375c0268ef902260592026c04d04423b7c0e8824882cb027477f800d04c6099c77b8f0709b60f441fd41058d2219ac08241138bb2173c24840df82ca39a42338e21028e044c93d868f0d4a002406f80a506ca128c00680d91bae44fc1fa83f705320f4424840df828e0594734811308ce3884081809d1dfe0f040c68085001240d406f8658822710ec0894165813a3bfc0a383c1031a02142338e2100123eb46ae803d01be059474b819d0d6e0224006826110320f44783826b12e505966ae84671c42027477f8f6d028f3c0c782814702ca0b7e06e85291ac9))) (q (q (ReplayFast.packedGroup 6 0xa5409a86390bea14c41748351117e122c821842e80bb039c19e82ab01b2131402286390c0e17d47db8d3f25321cdc3a08f9d0daa1b4c06581eb0596017429c8a1d255a460479c405d808a036431c86070c8619142c384370a7229ec4f28e1f1871011606c81b3067a017402281b30b763edc0ff84750a6e093c18281b72302277a182c5310f2e14dc31c85f508d6228c195887100a600541ab86c920d1093e0d985310f2e30f406c41ff83fe036402e8ccf0f2219742c0853724022e4a0ffc0d900ba16040d985bb0a621e5c1b18f5121b23d3a02ec1b301b214c47db879700ba07fc61e8c2483ff16ec02e83eb184107067bc8f890a0e3c5202ec0e700ba38dc3f49043098101768c0853103661e5c0ff85bb01ce18e42fa8fb705d238dc02e90ad025e04447a68201016239f475281c1028221c425a8df108da3d747aa8457183507fe29b80d91f6e0ba458084c503660cf427387370e8618e43038aeb06c6143c0ff86930aee2244586873f0dda0c1412783e11f190c1606c8fb705d22bac1b1807306f5093e7db82e9049e07ac11982951469093e29887970c7217cc6ac91570f99091615391c483af3e047b983731b5106ce0d980e70c7217d4298904b06d606c4019802324a633720d9c22f01ce0c6c8218e3681b314dc122824f0a623edc29c80d9190e31cc5548c9b026a0fac0d484af0e5a486460188b503ae125c0d98f7081b33edc29886390be6181c12285390bee0c1419280d90aa6309a192cc33154a11ec254813481b33edc29886390bee17cc30382450a720c1429c86390c0e17cc29880d9020a0fac29185770aa6455c6184305912a31945488c7113f2041436482fd1d7231ba127c539049e09142988a9101b3091431c85f50a623edc4c78aa514ee2aa406c847b07d60fd424b8f86849f0cf412286390c0e14c47db85390a6e04d40d48305049e31cc63882d325d231ba127c2450a720fd47db8531026a093c073832507d6392a192cc331936452c833847b0f261ccc1928bff0f4a1b92192c1a909590c166328c271906321c833847b0f261ccc256424f826a0a5429b8539067a091431c86070bee14c47db82e90c02410c45f90cb22f2122c0f5824f064a0d04182817505f10d066398c7118ca34246374325986e309c61882d318650c1618284ef0e6e3e748338a12860b320c1928c86848b18e42fa9181048a0c147328f12860b4604298898e848b14dc8c080e70a62091439f870b06820c144f084030842271a1a0d1810a62274a122d1810a62274c8c080e70a620c148c089e10806263c4e3834b1c16091450681eb1a8a4a0471843058a62280a122c34b227a1082073c34f01ce14c41228b85024a24ba122c34f01ce14c487f9181060a3edc122836512ea25c44af88c306810d960928c0317fe01341f4834188f63d5c3f98f5c848b3edc2998351048a04945fa83c91e85091649c8975048a257a19dc4070e550c160738639024217d42988305085e2f62182c53101ce0b16092894681cf14e416280e70c7204842fa8fb7085e2f7c29b8bdb019a2f5a162c1210a723edc29886390bea039c29b82c5060a10c43cb8c3c860b013418282db17f6171c5c643059712171c5fb42c58a6e14e431c81210bea3edc8c0842f040648bc1828fe311d5039e20c8125058a14c47db853701cd0cd61a48fe2858b0cec20182c52302106419a86390c0e14c47db82ab024a14e429b88e110020674262874486770b148c0812511bd0b1616281250a7214dc4a1894512960d2419d42c58682049420c85390a6e258416284de8683049429b905f05b6257219ac2e9066a0d044cf8365070e14dc4d043878dc2266a1a0c335069e0ba44ce433586ca0d3c29c834105d2460419a8ad515ba0b6c0264335a30214e41b2834105d20494481833512090d961a7853105d22b6c0928906869f18e42fa8121085d0d067db863902420ba42fa842f11b22b8219ac12505d20b6c48442619c36098422c871486672c0c1b18ae6866305d409843299cb235240ab8e12864f28ac0008a32864b32041f58298820f05bc083431785d601c2188c3450aad03360668846860b48bc1a2834913810c0e02e8207025e48f4278900685bf0d8c7bc42db87d61b8a14fc70b0ed9098e206907122f605bc1958d351c023cd2123c32d114109161a184c884270a7418241658c1605920f9c90d186907a60f981e8833f17f41224177899647a208ec56d01f3197437d873d243e0d142618a7881c7464c28240cd898a16043c6878f0f221ce439a8f1a816b38d431b8e4a80df04941094045a5321cdc7ce8846801b123c006909f06021af40378045060226f2022c0b5001a18848f68303008a49ca05ac00d11ce02d496281310c0a103428840b5819a01bc00690f5214602d4206844c819b123c8b6846f02de04c205ac00d091e427c538817680df14c4006d1ed091e02d493380f904c6003430e927700de172c2e883f30b3a067c066406f801a02d48538637001a441405a848f24ee499c8f680f90a5a4bf418080e300de206407b811d0c02187484a8e57237e0cd4487411d8ad6432a037c0b524ce03e42f98559048d003613180b524ce03e407190a7060247b4247806f0622188c012800d1b56206407b844d0c0a10340a5916d201648ec08e82d1239901be14f826300de0c0417780b524ce) (ReplayFast.packedGroup 6 0x28ba042c07f12ee24cc042897b00fa258c4ac87dd12fa05e447f8e65061625344b6890b080e14047ca4085810601f484288e8810723fc732896d01061cfc385893d126638f44a64083927a01fc4bb8e0b126502061a288411f7901f6474805f810624cc4b6834500be00344be807d12da01fc4bb894d0c260b4c47f879512f5017e03f8921037e24cc4ac81790102060404783b10dea1c5c4a6805f1f25020603f896d12ee057c0408dcf0e35020603f8959126625dc0408fa280fb01f4090896d124206fc499807f12ee24f41a58085011e06040af80c912b2482c7f8901c819324840df8085011e05bc0c0408580fa36541ac896d126624f41a58121124206fc251807f010a163c89492e50266374c6768039026d0216499807f12b205e46ce920a80fb25b40428921037e05fc0af9213011e24cc03f897724e625640bc80c9127a1e54180807d12f503261a588932039021603f81ef12d9020e73288fe80ff01fc4b68a9311fd01fe03f897d0602248203fc07f0ada23fa03fc63f09c601fc49087c911fe23a41208e1f053607ac90e81b480ff23fc04184d7000e248414e89330a6a25b403f8963068a08841244083926614d44b6807f12c614bc003880b06fe01b203fc53512da24cc490852f000e01fc4be8611098a0bec48582ab068a34fc2b49119127a100c4a64081880e253203fc9210b2a084c47f407d929a25dc4be893312b205e46c880e280af015c03e807f00ae054c0ff800100fa14ac7cd887280ff40241ad407d82a6098c1a0834f034a05cc02b807d0102021403f80830fb205bc064863d1972222c0778cc9198e0f5460684ab035e093445641a58eee1c6402b8081010a0d7c17d8001034a22121afc7770e321d3402b912d04b6020404188851152212c7d185e323c10d3e02b825b11550d0629a8e650ff5098e0a981ff06021ddc131834100ae00043ba8f9d069e204c45488b10c1e090432188470aee341c1ad434f80ae1d64131434180ae00043a68085010615241808e651161098e3bb82630e9a020c04285490602200a131c05700021fd43cc888883ff0bec0a9417384b6015a0a9c7e702a620dc02b80850106098c3bb87750e9a3e740ff883f0a9220d436d884702e507fe18581fe84c7015c316860d104d07fe3f38057015607fc549883083ff015c404860f0156020404282790c5a1ddc38c85dd10521184203882682a702040428263094614d4418881f0fce1e540ff88210b9a054a0ffc0570c7e07fc3f180aa83ff1f4403e81ff04321f9a131c05703fe14d4418812f0fce1f4403e821883ff20d40ff87770e9a45245ae883083ff18c402b41cd88ee3e54203861706c610fa0b9c7e106b5015e02b81731075071615591f2834b44cc432419fa3160ad4187826e820300347ec405782e61f7c03e87fd00ae23148bc85ed00ef3f342b6824100ed015e3fe8057037e0214041830105fe0bec17e88d11036185443f88cb0f5215c414e85f10202117404b84bd0786176a02bc19f0f8e015c0cf888d01923ffc88c886c833f032402291190895015e0b98057118a1f7c44f830101020214014816f05fa06ec0cf88cb0f522b9466481a707aa433a0cfc8d1033e215202bc7df00fa30340b787fd0482387c8c58c1500ae3d8a077c16f00fa0204042807f010618f44458cc7199232e41ea8a8f1daa03bc07885da833f021403f80831066450a0b9c601019218f20a9c829107e0034416412f8b6e03b43029179000228fc09780011442183c37984750b6e00040a9862d0eee1df43bf87390dde1bac3998d531495054e1a28013213e290a097c27901da04bc529815308ea1a1c5288477149d054e2db812f1446294c076860f0c0a3f7c3fb825e825f03b430291790b6d03e62fc840d081e36ca076c5b7000203b40978b1514722ae41a2856d0c1e0f94009862f16621ddc3be86ef01f20ea40e68b34825f000415786e681db00046dd86e7009902e62ee8b1921763e540af837f09e50286131900a80bf0c046c84019803214e4227852f0a720064050853505fe45c417d82a301723f3c961834f01da22fc704848b02a6017c097926281db1ec43d988708173028429a82a3210a0d0445c40a185fe45c415180fb038a0d7c8428535151e112c1a883cd0682412a00cc2ff05fa14e400c845d0be2434a00cc2fb03fe10e49188535094645c415185bb0a5e03b42b885c9014202e400c81730ede016c24540198a6a0694861819f24c612cc00c83df151e3f943b8419f802a1c843f8900b0042067a05ccddf026202e41a88e2b1c6a38ec0028e3124fe0ef41d386ca81db14d488c85db026202e407641ffa46214d42b491190a7204c405c81fe869f04c405c85ae868308a410e844b00f64912199c447256a233c746408b8116023406180c5216d03ae821872101d60602134d02d04d10cae85a81d2864b3e743a58643234e328a182c9bd04f226d201bc0371ec62332174c435085a496c3e5424fa59a0c6a0ffccbd0c7906ce35f8d89188506860d085931b4e10ba022c2ed0089039e1a1928681b33cbc12b405d82820d8c4678e8d215a391a022c1b30a72017402280d90a6214dc3cb8c3d1855017602282e900ba14e4518804500ba0ba429c8ae71f6e2c4406c84c509c60cf431c86070be614c407381eb066613ac39b874323121a4c6fa8b0881cf)) (q (ReplayFast.packedGroup 6 0x3440b8621000e188c30380b90af2132c00681cd05561d9c3a88fd7241a08d42208683019202120e6ce65146502e60068ac909960aac3b38751124a4832042cc5d06c61cc2041c61d010602145364093860228e2042ce65009a003430e86230c42181c0418007102e2f7456f8bf9098a0aac3b486d705563fd403e40838c460c041cf404d809a188c180839f009a0c0431180ed01062d64026862301da020c18086070c5e1ddc38c8705012602143364093809a188c07680830126304c76389de8127013431180ed0106181c31787771abe0c0458e4083809a181c18080830c5e1dd436a87770e321c1431180ab0126107c78c81cd057202e40e892d704562a4c51f40b9963626ac05c8a3683a320141158abe839b2cf458b88230455024e05481eb0806340c20d8b3d23de2c5a041c04d0c4603b4041862306023e7c180870513d20c0429a8b531d8e26ea041c6230602181c0418535015207ac3178d030eea0a945af8b4507462b1a041c4050602181c31787770e0a1c6420e8083010b2c7459f847723323e52041c30116b10136042861d0c42001c311804d15be2ba456880831d262c3a026c61d0126073463d8bb1184601343108e93000d073604180848127021404980838bd61ea40414093839a0aac042861d0c42001c04981d101063b1c16f83bd224e310450441d18c3a074216fc5f3076507461808b368127188430e81d11716302c1f485f30126020c042409381261e5c22492350e5107460e682ab010a187431086070be6100c16f808301262a4c003844907ea0e343cb8f791b82074216fc0850be60cf40498082839b021430e8ec713cd021630e8621000e188c30385f3102e02146118bdd18322e6c1a183b70846107461d87090ad614d437d865d14f230fa042c61d0c42001c3118607010a2b7c57b8af115a211dc3cd40858c3a188400382df010a07342e38ba8839b18743108007010a13141dd82de810b0b7c30e8817010a2f945fc8b8b08ee187431080070c0e48d40e690051ac60dfc3898c0725061cbc3468c0a810b0b7c30e8621000e02145d483e51b85021630e808507830c045b540858c3a0b7c23b82ab0c42001c30380851b7a132c5e481d11f31021616f856b0c3a188400384491b3e021216fc61d102e18840038607009a2ec41e084c5099631ac63b85350892367c1fa838d05bd0f06155834323ed0ef626284cb19150eee1558dbc810b0d8c2f98477039a0dfc0428f7e876f2ba461682ab15390ece32491568763395424243a9868a355c6df43a5889e217a1d1c3ff21762e8487c8668874311347f7438b8ad613f21c4c56b15450b166cd8e8f02b23b620f9c9351239054e0a98b4083930bac3a4807082a729dc0a98601052a0724618802721823cc20e4c1530a7230cc176813503520c040f98c1f03921d945ca41f382a60bb41628a7682a7001c0f98c270002054c60f8a7705ce0b1694689e083e7001c3ac8a7682a7054c61381f3209e29da0f9c00717b2054c61382fb03e602a40f582c51a05054e00384a302a50abe1768018823b0abc598852b135a2cbc58a8393166e2ca4306811d1e222cca08ec11d07120c2c59c438994720e242ee8b2a87130e4c59b86310eea3e747268a39055e2cc41c48b350aee15ec1c54393855e14c459842af87122cd4157858107410abe1c98b37055e14dc597439387261b6c59c42af855e0e8659c839386160472157c4c507122cd42c08392823b0e8c08e8b3107422cbc2628ab907122cd458a82af07ce36fc28f873716720034594905d16550e8e594804d07422cbc08e8b310b8e2c521d0c39f0a6e2cda1cfc0ab14720e7c5498b2e873f04745988ab90c3218b43bb8739055e4a6208eca3907122cd42958b2f0a622cdc55c860f162a18b43be811d01550e4e4fd8b1487174a5c59943898a722cdc29a8b2f0a5e47ea0f3c4cb03cd0e1e5b6888316cd0e0e2fe82a9240a10ca1bdc29d0705015e02b83c686cb015c814435f80ae3d921adc0571c49064602b8190869f015c815434180ae2e9a199c057254104e602b8138853b015c329429b80ae19f2131c0570ed5093602b900c8493395c03e4221a18241fa109c493233907fe6828006836b18dc3b841798c7e04de09b8173147904de09b8173165624540928e6d25d22d4209bc0e3026e05e20d2c447008905e61808914826f038c09b906f02e620ac0bc90c30a62464459d8abd1cd62d3a0bcc4e300e105ce18080e2826f0bb4175853116762af40bd8b4e81c7038c631813701c6318c12d8b5682a70bec097413798ae1d6454640e392b6306c0718be708062d5c2988c5b04fe185c1b187110886050417d8af281c72d5c0718c4d1836256c176801918c20fac17d8af3028227d428580ef87ea39ea071c4470a62489c60d8c5b06c6256c57981410665032673a8a5a810b191c2af40838c3a3b1c4ca405581061a1c0df8301233e317c61f807d00aa06040af808480ab30fc03e81bf00aa05fc939815f18be0c048cf80858d2a0bec58740558d1203c45e68c3f00fa015404f82fb060240545878ca518be1aec90b8899193d020e6058c3f08061a241f091eb06020bec58781b305562f3465f83430e121c0c8fb86fb1f3a130c1808ca51562190c1d480770a7e327a03fca1b142e15ec50f407d80fe01f40418085081a23a43438ca7089e) (q (ReplayFast.packedGroup 6 0x974077808316a6088c51e408381de020c1f38b18810703bc5a6808316a600948c281aa810703bc5a680ef0106038c2988b4e81c7020c0bc80e301de06b459d42258b021712077c30101dd04de84283f481df06ac09b827f010609c42858225053e2bb4608814101de0f9c1578c4881df09fc138808305da0abc077429f81c609c424b827f044a020c1f2829f056611ec17682af07ea3d62159c0830a6e304a14fc22507ca038c13f8083068a0a7c29882af02a6147c60b429f844a020c0718271092e04dc23d85c7053e14c4577429f835604dc13f80830a1637b213fc941044a09c44a880830a6225542e3853712a509c6138808303560bb494688f484e306ac04182ed251a08943648a57037e04dc0b580450a16111c06e81f3230e0d0c53042258106011409b8225088e2b345c08b8f12520aac30d814104fe1b5c1654225810608942258044844b020c0d581370a1642145668b9f12522e3c1fa814104e20bb473d413785f6020c1128b4f0a722d4c59d829f072614dc09b8b4c853f020c4158537039109be201829f24bd097629b8082844b14c40414223804a1ea20ffc1d1047905ce7a88d9506d5020e0ff81730356088c07180830f2a08920ffc1730c621dd47ce825d021a07fc5a7852f04450976012822303fe1fdc5a8422382e608943ac817303fe088c31887770e722d345a88f0b163108960ff8a3c8447088c0ff8b52844707fc0b98223147a1b6c6998577252e2d3a111c1ab01c607fc0b48a3c83ff07fc0d58173044647ac4439019025d088e0b9825b02e60c04071822304ba07fc11286da844700948bc822284bb05cc17d800103fe0974628830101c6220c2978c5284bb06ac2d1822382e60bec0008a8303ff45840ff40e58c12400c3ba8f9d08fa1dfc39983eb150a198404a84af0b0a11fc072824c83ff05cc3ac81ff0a6a2a220ffc1730eb205cc18080e311062a1a0b9c17303fe31541118b551752317c1f3834503d62a2c0d5830101c6120c70f8c5c844700943d48a8a82e72d545d481ff18aa0d14545822318be0f9c18884111bf60a0c0478f3118ba15ec0b9422383fe3154545879517ca1c3403e41ff804a213454541fd8aee16040ff4137866a04da0fbc34b09da10820d5c1ab13e614dc4f581f70a6227b20fbc17901c614e406689f0835706ac4c4827913d607dc54989ee83ef06ac13c89eb0a6a27c44d883011106038a0d5c2fb136103a607481ab095d0096012823103f90096301860504ba37fc111802503ee14bc0d8402583ee009431d85db0c021814008825d089a37f20fbc1f704bb37fc65941f783ee09746ff8ce484bb0ddc30086051a36113466f41f79bfe32cc0fb8dff199637fc30186010a7613fc12e851d079a00946698cd11a6e34bc65d425d8c0618141114243834e0c4a111cce306e60d4466f42179d06301a0fbc22703f900960fb86030c0a0d441168cd5004a1f5c116837719b100961168cd7045a0dd466c8d250bb2381c97e802483fb180493741f7845a08bc65641db83b6161c2bc8c9083c332043ce8c8283b71b1c64441d1812e0264156923723163f340b590ae833f01ec3b7818481db1e3c8a040b98a561a0c3d180068127024c18086bc812718a418080830172024a064c223042d02e618080831f95024e1858304810b0acc121408381da0c2c049819f060202e402681d1010a076c064860309a207ec0f081f70066020c19e8e5f0f7e15dc52386310eee1df4382865d24022b5a041c30b017203242688083012615ac0fb83910c520e2c295836d113507de0268083061602e40cf81d1010a03b40ed80c90c0613440fd81e10ad60c0431492751ec60c3c80385ff0236118c2b28db50b4e493432681f70c8241fc17784f90ee107de0be80f305de162a0f0cc0d1ec6407a076c0ed019207ec05440ed83a20c2c05c808902d642bc0b7809301060134064860324ea0fd4076838b044e078417b8faf21c1078604980830c52013488a889a81db180c82382f721e10326185808301da067c06441d18616020c076819f060202a4520419f817205a6120856d03a20974798829703ee05a4279808d033d05a6120856d03a209740fb8f31052e02240b441d1810e025c04c819f02d305ac0b3826e81270c2c05c80930602020c07685351481024e2ee89fc81070c2c041809301721684732926a8127024c0b48301039b28ec9558a3682d30c2c05c916101930c045204083810601341859175001a02e42ca85690c9e383c24a82f5233a06f48818fb481070c040418980810b00b400e8e5303f9020e18582790eb20c044da404d810a0b7c064804d0602020c31186210c0e05a41808a411ce61b9c5278a2309ca2d2a0b4cd03148235e452140c9819202120a3c14701510136042804d019315ac8b5404d8c3a01340068621010a3ec42b485f30b2a157c1d68623188e07840648817000e020c722835106c63c247ed8f690a061c0c76881690dc22b42064c61d009a003440b8621000e020c3118607076d021631180b9010a18743108007077a013400688170106181c7228169019234fc15582bb111e2ba20b4caff02d230b2064c00d01720d2441791470e063b4493640b9860202aa042c04d0a6a020c006861d0c4618840038817010a327c5878c3f09963b443818cbf1799021630e80851cca2ab2042c61d009a) (ReplayFast.packedGroup 6 0x17431b84470c3a0c2c29880250a723a240088101017a32c40a481b501e641040cc85a7238d052685a8233050e4b42080c149001a040402e84471b2a3efc09884b11d120f4430e84b7017a432c02482f3027a153c29684cf0ae9040602e84b11d1204042e580e48203017425b810105ee06120a4c05d09623a242e590ca820302f4190405d85ca3edc05e805d0a7214c41758aa5146229ec0bd88fc80bb14dc2dd810102923edc02280bd03ae15dc74490c5092614c4175822d04360c140c3816d01e203ec891895711da05b41f082d51c323ab409083470a0e0ea4511805d149d075e2dd8101060a05b40eb83d10c9a1952080c2311f6d02f605e81010293089c7db4101817a08a405e81f9088e02f408084b7035632bc098800d09623a241e880830c6e173c1fc80fd06163cc48618e57064d04061828100822706ac6574101888e04040fc80bd817a0a5c05e8113045a3eda089c0bd0292031424981128293111c0a4801d005e41041b38353036a12c41fc85d11d1105261398819092a044e93b8e8901ca39940898819008205248b241139d120f441ed822f088e04061a881b4817b187414282e304ae02f40808fe11d12111c08983d107b612f418082f5239e41240c183510ede06d2089c2e304ae02f4187919c8203125410940bd82260b8c161835b0a6e14e4072856d01e602f4223830101ba040407b80bf0c6e14c41b485b31f8a379467a8f471e4e16f44e54369888e04721adc447066b14dc1a842c38226111c29b830506a2044c29c81b5096214c4161432791ca238446e88c111b50b0e05f92e90a59044e14282e304ae3edc87b82eb046214c4871811302da0b0c17a8d6085873edc11882eb022614c414282e321ee438c0b680fb0436255c95884750a6e14e402280bf017a003404180e30b66075c1938f1308020cd4756834d13720d1c2bc82c2868f34dc1b44335801a020c4dc833512ce25ac7fd892c866b0cd41c2892f0af224c219ac54b08b50c9e0988e1911ca238446e85d711b50b8e29c82e3088e14dc17b807b06a20c460da83058a624642181c02321b606d217bc4b101e221a41fc42e3850a43dc24a849305c602f411182e5030f3edc30e853104620fe40c3816c85cb3edc175811285c744bc40c80f1098109660c4835a822714dc30e81131fca3f82089c259022606f40cc853709263f94186881885ab2a6c53a817b1455096630e82b304b1028646f84070141096608980451f6e14c43cb8199038603ec113823104b23562161c9e5134a05ec5074259857a0962089cfb70a6e130429882310c3a14e455583f901e2044c30e8181030a0bcc0a7c1712479044e704814f06a20cf41598f131c321004050c8d711be238447182ab0c3644e2040c081044628ea040c9af05862d0c0408abb02260c2c5a4408185c62cfc1618b43098e2d1458b80a1167a044c5a4800d01060e14040411385c62cfc2638b450afa2c5a050c2e3167e0b0c5a184c7168a28ec58b82d505ca028408e82f7046a0c0c5a4811320261d3c23a924122a90c0e51d82e3167e2c5c16a8b45014242a408e42f78ca211d48c142e5962e2d141f482e3167e2d0c26382d5010649c4298815285c728ec2b990cb05ab0b545a342df8e9a1ce4263854524410b5616f82d5167d0b7e3ac8a3a85ab0b0c5a192c90c610b0e0718a3a814310342dd80a1194e17743438fdd116a10ac22383f5068a0f9c67a42bb801a020a012c0250761088601282208573009438e42b3804a0c0a152c02505850a7e01291c8851300941724287804a0f3a13fc02505c509e60128eb284e30094143425d804a0a22126c025230908ae01282d4841b00943fb4209804a14420f1c025200d06de01281e2835f009488a41ab804a43020bcc02521a505c60129046827b00942ff413b934e186c4f340ef8042008c27040e9824a082468140b3804a039c059800081cf02a400040e5804a18f2056c3eb176e11d423c847b010604f44c34095a3c6083488c4001800202b40128f8b04f202ac8bc862b0eee1ce43778a37068a13bc8c28a4710c20f9c0b88094815b00045208025000245e40554003804a153485f4001800602b4000830101ca1ddc38288f714ca497c53a40ad8002000c1808629015a020c550832711ee3e5c3ba82a5081629d2072d003236102b62068003015a05843e687ce815b0004180868708ea225a001c0ef00060c040008a0b0002400c3bf873313ee2714791847b13bd000e0778629060200040018b0118da2ef430783e50c5e3f7c3bb870508ea2ef44b780e717f6113c8e181b68007088c07780010602400c3bf8733000631a45dc8f911e45000e0779003000204ec0bc8003175621240724003815a400c3bf87330efa19743048ecf240202542bb85830b0a06ac835868d1fd603a4041847503521e8400188a68357319c94b8c6481d31a347f580e9031a09320bcc7b9125a08ac4ae40ef804a000431480ef20061dd436a87a902f2220c43182ab12d63fd46154179804a45e40008afb055625a47fa8c2881df03bc0008301044632445de802506020004580860f22f218b43be865d0eee1bbc64681bf23d60f9c900809504ce05e4041816f0376159c0d7417987ce0e1477583af068e1e1a077c0010602282c071802500022814801877d0cba271456187a9140d038e01291788107))))) (q (q (q (ReplayFast.packedGroup 6 0x426c42c3800228b215bc00113790a760008856853300044694297800230fa143c00118450a160008b6084e7000459b426b80022df212dc001171508860008ad0843f000452d421980022e6a10bc001164908560008bcc842700045d841ff800227320fdc00113fd07e60008a1a83eb00045bc41ef80022b220f1c00114d907860008ab083bf000454b41db800229220ebc0011569075600087fe839b000463d41b580022dfa0c3c001194905860008bd0829700046214147800231fa097c0011625048e0008c0e821b0004519410780022c3a07cc001143d03a60008a7c81cf00044f340b38002269a055c00113b102a60008c0a814b000405980830152029465180ab00be31dc45d8bc907ca403c603908507ea125c2278f868167000450b800101520294651805f05f631dc58580b3013221e4096807d180e1c3c61d40b3800202a446380b3020e329c11f841481670004054816f202a06ec46380ad87aa2a3a055c001142d02a60008aac814b00041808b78802700045858b0f0af62c4a000c00101f2004c0a389b4812b3a14041409383b6078203cc40d0105000604a800101f242c405980790295000600080b3012602941568223116d02960528001012602cc31482ad03c6189429d40a58126163c00091e30c621ddc3668759015207ac0fa91ad070622da049c093203202ca049c0010166024c05481f503f609dc05280ab055a04f2055c0930eb202cc31887751f3a03e43118625148602ac0868a44814b0004054875903be1e02049c08301f2004c0598631167e42f41858b6c800300043ac801301f2246405280f9002626d430480ad1b16020c07c80010126004c11185dd070e2da2056c0f900262cba052c0f90126004c5b6407984320c1a000c001058202ca000c0ad000204bc17d902e80030004054800109f202b407381610c12000409781eb1a06049c09186310eee03a426887750c520e2c1c48227042a002403c84491e8501e6033841b067e075414e837b0cce029413280791ae1058604980aa81cf0bec51c40ad8002039c0fd81f5025e024c4bf8a35145200a429a80ad146104be000916102c2182409780010a6a400c3ba8f9d030e291c8a08a44830f0bec304853501ce07ac0fd81870f7611d43448d030242088490941879326220c4c841618126058452582fb14690586049812f0582183c073862d03d61ddc36680cb024a24020a5d161000104be08e80f985f602ca000c00100260bec52040ab85f6292a04ac30b0165004e31887770e7202ac361814b05f6052c318812f00261034041809501f21dd42008161098e020485e830b16f5058615b80810c1a195a009c14b05f602540c381b502c207fc31887770e7204bc04a818702c202ac0098099043e1acc78581cd05060bd412b41cd8c621df432e87a716ed004e097818702c2004c219812b0c621ddc39c80ab1e1636fc0e640138c621ddc39c833d2442004c2718e09039b0a945b741b5812a061c5c3856d203216da0c3c0ab03d61ed2055c25b030e073405586310ef2075c0da830b164d078e19c923a83af2c840e6c0950ada44640974187825e02543ca825b164504be097814b89c60002097c14b030e04bc04a856d0c621dd47ce87770e321ce415682412316057c36d845f0aee158c1bf9133010617745fe8160825f0bec097414b829618c40c382fb19fa1de45908b23025e06d630480ec825f024c097818785f604720a5c223012904be67e8b26822711ac041409584b6025206cc14b0105025604a81cd1471025608984e3000226040f7809501b2020a089c12f1302044c2cb8082822704bc06cc30b1496400c85e8a3a81a72c3c58587dd15a10346135836480bf3994180928d05da06fc4a4800100d6017c08980e30366036406880bf071e088c041818708ea06d40698bcd020a2f42069c00100d6131c0d9838501a632944318c3f05561d7a069c3e701a506d66518c3b038a2c2a0c3c11301b202fc068838f010606fc4a480e504462aac94682ed000206cc03580e323d61a2402a83e1099a0f340c381b502be06040bf829304a204ac49a80c6836b0d140da82d30932101c62141b5994647d461d40d3868a0b4c0698c42830f2f245e88da51449036694681bf052a061c04b822701b1061e8f58a8e82274a340df829505da088c08980d9012e061c1fc83a0830f06fc176844d155504066038b8b042e15fa035ca9f00d6061c1e091b5185a04046358c9322361c7c3c99066820304045b54187985a2dac17d8aff055601ac0c38101820228220c3c0830ada09041e08c930c2631ac0bd85770ac60dfc8ab84c30ebd05ee2038cb70bc21e340af87190cbe13ca035ca0916d62a7c0808c6b04460c040354149806247c2080c10115fe038c64582ab04460c046478c930c2a45043c786d9059625b40a08c2c82032dac9488a9e817b1374036406b991e2eec1f48c930bba322c14c8c2c80bb08fc26a402588520d62008cf451e7e115c74f400d80ba00940068101062100360088493092a4104006827300d50036182805d0c6e01ec01280110926040422380bd001a187429b8531043a05240bd881d20f204c46ca92e520b20e5c0f183691bca130c9458a4f04de288a0bdc8f711e223cc47c8a4d0d35052602e80110966111c05e80dd234100961ad805c802314dc08084bd001a) (ReplayFast.packedGroup 6 0x44c1558615080217a203ac6d10e161b3c39e805f007622640138a93015607ac0fb806a8033018c03a805f03fe018c00c82e700ea026c02f822308ea038c1808e6500d602941d880f91c921e343c8865d05bd029e87e80ca8137017c059407580320b9c031807d01d211d408682ab0282196c18081d68033018c048905905ee018c03e8091003200ec09a84b501c602942448e6506020ec4035807505f642b475882e303660412048c091045a0a44150829500c60bdc8f5832d230205ac17d82ff043e422c843813b126a0f540538de481230c0414a806303ae026c116829505f6430c03182a3054201f404884bd07f20f2c0d0822f1cfe1204074409b80c60a540df82f68123018c01d844d1ab604c42268e3680d34b0416640638a6e14e40d2853105da00ec2518069037e47ac02f80dd20b21b2407282fb1b96142c196857506a2421c0b582f50a7a35d41da83690122018c7188ebf1af639dc8c38f471e2e44a40c580d701a1018e04d8133004200e42428009013e359c0318238813f0dcc76087af1cf1026e68083731c6501a602281a50a620bb401d8131013e38c406f80b5096212dc0d88e39026a384471983c5031a01a41b98d01013608bc10e80051c561a0400440df86e20ddc719820b1a01027e0d28350807700ec04f80df0446468206fc09f00760b5429890ff0406003447588010c22190c3c6878f0e721cd42918537245e131494c83710f3d02a607c87930c8615dc94b807e813f0bec0909213037e02a425e80f100be027c011801f0c820f846ad80df02fe00ec8ca82f3025241641248e57050614c4006816f0a6e18cc1d0813d098604fc4b58967044a25ba09fd2c109ce1cfc376870b06f219b4100893b0d4224e2094c2cf1ab502a617d80df024206fc0bf805f242600ec8ca812900fa190470c84b104d2049412d83e7015104ee0df817f0252465402f9213062a1904124412980be484c17680450d9212c403d809f23aa0c0a06fc179037e0a8c18d803b1fde3fcc226403b834a00ec29a806b049a00ec29783588077048401d80df034a0f2409a82f681bf069490981bf00f605fc3e1824880770f24862803b097a0694090807d025210cc2fa85fd00f20a7c180813b027e08c406f413b886617f425e85f5053e01e42fc840107c20694909805502fe03c41fc83d102be086c29282f5000e14ec95786a1014a0b4c0f3816082530b9c01d84bd024208b4113821b025204ec909805f227d04a60d2807d097a04840948425067a0f840ae85f70c4e14ac104806b02e2029478e922102261cfc37686fd06fa3bac0ab889d04b308542bd816082e304840d284bd01c605c20aec4bd034a01f4090910d025205747be85fb2242048429d85250b6a009c0b8d13f24260bda0aec1a5084a0cf4090813d02e2057427880a51e3a01ac1aa92210226016439b92131f3a07e4073893f01f104fe073848101f1037e16280df1a5205546a840df82420dcc0ad8328807700ec17392b0807704840d2807d025212c401d84330bea17f4144823104d2037c1948377101d037e0ad81551a3e0dc4690403b8462048486e81a500fa04a425882690076484c0bf805900be43740d2911909ea027c29d821b0aea02fc6aa80de80770694090807d03f2039c1f183ed007609640ab813f1a960d8c113821b1a8208b46a1833319fd096668983751cb500ee0d2807d01ce056c0aa8d2106c6001c29581a5024201f4073836302aa056c01d8ce903f20f9c1f182270436209468a813b045a345c69180f919fe096469e85bd0bc222f2094c435098212ec7d6812887930f340d281bf07920bda1e6c1bf02750f260df81a503f2048407380f903fe069444c80a51c460f9c03c8e65086601ac19e848286b306941ac81a5079214ea09dc1a5027601ac1e4ce6505ed04ee0d2807d05f602cc155813b0576039c1e486d71fe90f2615581a501ce101c3b484c705ee226405243c79cf6055476143c39eb2115c75143b1876209aa1e0c1cd1f2a0a5a1dec07907290eee3f68c0507f90ede03c842e87673b7474a81591b510ec602f81f8875f08fc2ba41a180f20e5408984b102de06821d6c19b1eed0ea6161814708ee052a1d2c40509310e8e22984a08743114c20b439f88a612721cdc45307350e76229839c810711b4041439788de020a1cac47101050e4e239808287230e54041438f891a020a0b7c16f01050e3620980828717184c3af42258c2208921c4d0cd0b4502e629b80b886d3033c1b441d1810e074207ad0cd01e90e1e006911e87070d4c296432d80be295a012c32d00490dee1a98fb086d3031442d42c7896e0b1a1b2c08909b90d6e14a802703d60904341806b22d2001a1acc2230a6a0bdc126806a864308540b0847b196e4afc1908577252e02921a9c5390602088c0ed43478baa039219fcec10c6e3b5a19cc2e50021076615a81d883eb0fc41f98a8e801702941a28cfb0016020a069c6870105029605281f480030004069410180020402035c00100d504ee000813a83fb00040fe432780020e9205cc00101710156000805484930004124407f800201fa03ec00100f906ce00081b2864b000419240078002001a190c0010fdd0c4600083d2860f000457c4305800220f217bc00113290b960008e4485c7000474342d580023462169c0010b7107c600081f08597)) (q (ReplayFast.packedGroup 6 0x2e000816901490006009800b02de057c000805f23ea06d2009c00100be0202005c0010026022c732805f1c02088c0d3800b216201042fa85f90bfa0be43aa8235047e09dc1d18077041e213a020c0010026022c732806b00be380405284c7044611d400590b10082076403a8235013a01f43a787510e0e1e4404d85df080a1914091409b8202049421082168117069c02f90b101320a3c149904d1d9a029c0de84b3096a1d5491b83d902d90106000805f0026069c00582231cca0e8c60282a50a75004e005800100be42c41118e6500d6004c04580410d6601f403a80ad014a026c1a28161042a02ac06682a5000d02b6858824122b20a0487d409b8002088c009804100be42c43598e6500ea01f4045800b0a7a026c05682ad05a23014055839b070a3d5449a8010815b14f403582f90eaa08d415282d32455029e15682f11c86095a04dc00100be022c0c1807b01ca06ac128825305f243ec16887ea80eb04ac0a440419cca0b94732800b044601ac02082ad05f2462c11a80a5098e37ac04e40418002017c03a81bd0116002c8588e650eaa301417785fb05e20104832839b06a2004203ac08b0002017c149818102fe048404d80a70eaa0ad403a40a7811e3994005822300d60ab40e882f9014a08d4263809d0e9e1d4c38386fd24162b0412d409d8a8e478412c409b9cca0b92045c0010176033c0dc830903463e14000800b00be088c732806b07f2067c03e82ef097e02ac0ee8345230d01d60d980011cca002c02f90b100d60b2c03a918b22b20aa42bb81b50c861e3436687050ed20afc272920b04e501d600582cb0366000402f82231cca01ac05284c700ea0aa43b4878d076245040da40759cca01ac05284c700160b2c0d980010446017c17c823500ea151c437874f029647740974075814e0292009c00b0002088c02f90b11cca17d42fc85fd05f2462c11a823f00ea49540dc8f850526047c3e58013006e08ac03b81af0a4a086c19c40758bfa462c17c82350bf217d4000822300be39943aa8075035e103c03b808b0aee3a72045c06b014a0b942a14077814a01ac00382d302ca0c9443787370622325a03ac00b0bfa000402f90b105f208fc03a825101c901d60c187cb022a0e82009c3370739002e00981830016015404a80d90106312c8d592e50bea17f411e827f1c5e3a2a005c001002606040de800a8027000402f90b10132004c04b800a80270254041838d006d002e000805f1c020e3c3b08075036900061118e6500d6038c05284c7000205bc005807705f61afc0458055072a11d420085fd23b20be411a886f0556004a045c00102de01dc0dd8e65011a2a3c1ea80d9060d01de07280e3000205bc005807504a20bc40c091f9033201dc084805480ef02941bf8d6b000e189413c8fed073101d6052816f05f217f42fb85fb055a0e54041837f1c5e026c3e08d6b04fa14940034001800201d404584f3231602342fd822300ee09aa045c2231cca01ac05280750002002c0e68215070a022c08382ad05f208d489a87530e3e0f02045c215070a399403584c7015a179c907871f0f26496203ac00b000201d4052808b0426388c143408b814a399403584c70fba08643ee85bb080e184c190878d0e9a1da43c484fa80eb002c2dd80010ada09048c5808b03fa17ec03b828502f60202000c00b02be088c00081cd042601d4052856d048207f42f0828680eb0b0c0a240018446057c0058e6500d601d404e80a5098e029400082ab015a1f742bd85e1043102b610a838507160a5a04ec223001602740568216813b02241b2807680eb027403a82fb0e321cb4005822308f21a3413540ad84d6038c3ee80a480eb02740af8089001645dc03a837f017a029204ec00b08f2088c0af821906423f447fb4075870a45dc6608286801706d404e800b02c201d414c8e6500d606ec90e80a5029602b403c913b024502b60dd8395015a020a04ec1611cca01ac04e80a5098e0e140da82fb025e0aac1d4814b0366179204ec075071206d2005c0750532059c005824109ae03d47e68097051a4272005c16f02be05840a38e6500d6029404e800b029502760b0812306220e9203ac161019605bc0038e6500d6088c0c38075013a029416980b9022e0dfc1de83108197032c0528223013b399403581610ada001c26281470532061c03a809d0eba1ce427391190621027612081d90ada16fc6dc8577050602748ac40cb82c239941c28223017314f40358007098a061c03a82d319f1029e1d8857b0369026e17c81a7231d02461eb839a80eb061c1f4814680c70f0c7a9405582de0e5a01dc07500330c0400c80630076039434481bf00aa02fc024815f02de075c8fa80e880ab0bfc00c868923d60bf402a820d00c60cb4547903905ea0f442b040558602006434480910136018c01d8055014a0f8482c82e7014d02ae1108161038a0862053c1b322fe075a04dc0190d1247ac0fa407580c60bdc01dc06300be07fc031805f0032024401d807505f602cc053806301363994035409b80c6088c02f830100fe029417d80b3098e026c73a80e68137018c052822300be0064180807f01f20bec059861503f221ec263845506fe0bec08980b308020aac30a873b01d901d602f830101f2088c0fc86cf0da61d4403a80a500fe02e403584c708aa0dfc1c282fb0166) (ReplayFast.packedGroup 6 0x3d5c041844709660cc403183968107000c0328ec300da013c0e98f570896071c7f68427012205d41d6839480db000c00080651d86065c3e1814d215600ac08d82b10c3e04f47ab806d088e071c36e831680db000430f82b1027a0194761804f089612cc04180631f8e0124278909280cb013c6c0815b24663d5c71a83b9021e1dc483b8fc70f86437c03180cf01b236541b3404f8002019403683c71c6a013c7ab80a7088e4b94098811101d5029e000806500da0f1c71a804f21e63cac03d8de70ede035473d8f57089610ac7a080470a620874114820b00123b947a581cf1a6e0994145831f06c204e4102406d8002029c7ab806d1c6a1f0c032807b089605f4006853911d6080c29886a121fd029e0008f57088e41049708537062d01b686f80bb0edd019603282c100a201ec10e822f1dca379c00482d91e55019600080f3014e42ac028876f00f61c8400a8e7b1dca38d401180391e8201940818f5709663d640c980a900da3d2a054c31f078a087411780091e56377c0e78265069d029e001819925c502960018b62813b1e5c8dd409b8b86000203ec2eb0001000e001800080eb0d0c1a48bbc809b0d2481340458c22184c0a9403b8a6e0002001c003008a00ec22540379a020dd4719403386fa219c374400380020bb40008045006602543cb842b0006069402692e9044600dc7328e09026a3f3c85a83010d6a06643d680071a5a021a026c001009a069403a404d809a000403e853911f901f60008003055e264a026c2fb000623540008045006610ac00181a5131600041f580b5009a42ac95892e10d72056c6a3404d800202d419583c6806700040228033045e18dc00181a5049d00ce00081a50a720fd4000804d0a62011431b8003034a1dc41b6836b019e3f3c019814d026a2162026c001008a18dc2988003040e14e41b581a51b2d00de00081a507e9000e00080450c6e14c400181a50a721b24026904100f61fc41178229043a1c84105876f05f6103c8528079030a41340d4815f06022a3c17a83f50002095c0d2885d0a62011431b800900fa00dc045826d013a141c04d80771e89027673c8f4b1e520d7c7a7409b90ba0dc428380771eb1022e7a38f5b06e23d4203ec3df1bca15dc52e816314a501360008539034a0fd4026401180fa0042026c001034a011400186370a6218cc29c86c9009a034c3b8836b04e216c4045813505e64852045c7711f8e05d40458090809b3ecc71f40038002432c0008531008a18cc31b842b084a1b2417d80150006013418c918c80070004022842b09ea14c4319842500060954974818305e60ae2026c04d0915025e04b901712c9025e2408096813305d40e3407d87560dcc03e409788f2250a04ac5310001023e29c800080eb0464000406d8a620daa020c001034a111c020842d02da01e475a82c90031010673280410002069400684471d6a0acc1db8019239e426c32a900107450066000800d09824bf400c40418002111c2fa8f1280270d8c24082c48017069c1d1400780f2044a000c00b00820bec00980b300ea03e430a8007012e000412081fb0b760a541ad909d09ae023c036837f01521bf48a181fe800f004c04a8006812f00ec005409584460bda003c00b000e07e2005c00b056d01d6020830100e90246213817500c6044a045c01106ee0eaa043c06300ff0eac1ba807d9e9e3a8422b8f4880ef054c2408c4480030004111807f01f207ec07383eb0fa501d600082b680d748f4216405f83360e7a026c1b7046501267a08d8106e63d2a020c01305ed006600c84ba806f0f5c82a401995560e8a009c00103b6001e00c80e50026001c00080290ad215ac10f81f100d6078c0ef80e908ee092a009c0070002078c0ef802901ca08342b581e1043e07c4035834b01d238f47fe870506fe1cb452f8054800f0004014800b05f601f40ef908503e204340ea830103ae004c0038479067603a2003c16f000e021491290248027004c0b780790d65004e000800b0602075c17d807d03be42140f8810d08f2004c35984010e5603a2009c1df021a01f40af8e1b01d1002e00081da800f0e341c8839480030004185800106020d4c00382ef064d001e0008007061e0c341808e650926004c00588811032025c0c0816b05ea0bcc22684931032025c325864d06a609741448257253614ec0858a008027124c182916280170004732830d061e001c249835323be206404b91110d8a060409682f30a7607a48924007800e00047328013061e0c041a9806b05de054400580410a76012425b8036809316b4043808d1bca0a72020c42d0bea17f48e08fe0806f0bbc03e803701ee067a01bd187068a085a005c2ef00fa002c7d68fe51c120dec16381f31fc1002e1a98fe50b5a14ea003c0011cca004c07282bb061e0c34180806b001614f4440804d0c9e15dc04882ef006e06f48b182c70b560f6c003821702ee1d3c37b8041067a4a62020cde50132214c12880c6806f000418082ef00fa004c026864f01ca399425e83d105ca0d4406e8049232a461a009c0010602002c29e83531cca004c020816f0106015404a838d011a00dc1cc8fed052501060358217070a09ac142811d080a0d2c3a386f90dee1c1c21e82bd0841004e00083011cca01ac00580d300260a1423b80808027131c0f7821701020aac1c2861b0bc9))) (q (q (ReplayFast.packedGroup 6 0xdc473c8ec11bc63ca4771818b074e011c1328db707c61e12014c003002e18fc04a8e570a3200a401887708053023c00b863f000a065a00fc44b0005005e040801f01d60d4c002801680473e348e89298803f001400f80b901660d4c06883eb00b9007e04a80050006050400f83530896058c73c836300aa012409b811a803f050405580a5015a0aac262826104de026403c8363005239e200bc3f512560122002c095001a00c400180a9003e001400684a3004600b400b819d1afa00f40a381870f5e3b0200bc0030152007c0068016805b008c002801f000602a40068e79033a005e0a38187002d008e00180a9003e0014011801f000602a400684a31cf201ec0398de3028e010c0c3802d1d8205540c588dd06860792011d0ff06c60202002c0030152007c098800d1bee05940a3836d030e38cc708818b004601ec114822f043a00140478e1d1c56002406d90c9039e015c71d4023800602a400f8131001a05941b68e331bee00dc02484b100da38e200fc0030152019404a8023003e06c487184bc803f023c01d8023012a000c00f80a90ee20f84258804b1cae01a4028404b8006025400f80230076023c3b884b107c202a4251917d00a201ac73f804f01c6016c435804b013e35f468e806d88760202027c00301520034030804f0b3101ae00180a900d1014600691871cee3cf47a2843b0402054c4a2851f1295008e04a800d0062000c25b8771003f000c04a807b208202a4006806b01ca198c25b8fb900a206f400f8023209a05bc0b287d5234a0bcc1d08257025200ec09e80ef0aaa379405e406b800602a40324053978e2f3c2c38bc0800704b40298049011e4bf40a8800300a6012407b808f0296018e0b283f8800702040318053000600ec04a814b0162039c07c81ad01d5018e0298049012a023c06b81b1187a020202ec3f50091002e0b2800a80ab035c1f5811c80a7025402a879707c2023c0a58f4d0d62014c114821d0f060a9c3904055825a02540a58f4306e23d34018c16506d900b679e80151af9000e096800302960592001c09502960db40168003006242840cc8183020200ec04a814b020a05a40a6808302da029c096821121260b84855823324c646cc04b8054806300b40a58171019a17dc0cc803100d612e2018c09506da000c016803b020603cc4bc4003805a00ec0a58003029200c40388035828e01b2018c14b02be05c404d9001074617dc0b78090800700b40a5810102ba057c0b88002805b023c84d40299f8e438c08940219e6205e200cc083017e02ec01a8031004202541b780fd0052023c072856b010a018c1aa8d2d003204dc0b6402981fa025405f80bb006a00a40168147001a05e47bb8062805b00d4010802d1ec600c4091807d03d900a607e80950146051c02e8028814702fc05d811f001a05e49538eaa80530084016803109a6023c07e80c9017e020c05d830b026601e41d180af00520fd405140fd811e03f4096814681fb02fc01a809506de00ec848816d001a0fd2064c34701fa02fc01a809506de02ec016822d051a052c0b580c8800306541ba8000814f21dc7c3408381f603cc05f803500420d9c0b6803b06a900fe02482270076023c053816d0aee00fc04180e19fce025425c84c120020a9c1ee83a302c20e52041c0491b423c547c18e911de63de41df822d012a3cec0bd826504c63b6a01fc16d00920cf40068095045a020c6d08f151f063cec7488ef31ef209941df80e1007e006c0c8811702861aba08bc153022e2512041c049045a003403e8da11e2a3e0c79d8e911de63de41df80e1007e006c0c889090286252a00dc03f1e2a073c13280a71f063a447bc815906460efc76d801b01063a9a0cfc09906920d0c086419b9f0e01de0e080768007000c121419780060eea000c33f000106566778000801b00340004193839200020c7c00305b9061e00191168307000c901417f8006390a0bec00100060e1a0bdc003070105e61c1800082ef1d240004171831e00020b5c00304e905a6001849e82cb000c6024163a32200020b0c0030329057e3ad800082bb000c16b415b99ea00020abd0570001053600192e282973edc0004149800642c20a3c0030fd905160018fec827f000c520413b80063e8209cc003149504d674480008267313c000412f80062602096d227000104ae31a8000825318cc00041238c3e000208fc61d000104760018b5a8237000c4db411980062dba040c003010104560018b1a8223000c58f410f80062c8a086c0031639042e0018b688213000c5ac410780060c4a082c0030395040e00181c28203000c0e340f98006246207ac003123d03b6001891681d7000c49140e980062dda073c003123503760018b6481af000c5b840d180062b1a067c6370001033631c80008197000c52140c78006291a05ec003146d02e60018abe816b000c5af40b380062b2a056c00316d902ae0018b748153111c00040a7816a000204cc0030239024600187548107000c04c406d8006447a035c003180a0c72031c07900d60eda027c09306921432024cf570002013c19a8001009e01240318f4080cb0cd400040638a6e01a2027c003012a013c7a58049108a000c0248912809f00047e384470092438c8c88cc51eb10126027806d03a63d5c0318fc703ba0122031c00100ca3b0c036804f03a6) (ReplayFast.packedGroup 5 0xa00fc12b000500761168002802b089c0014013819e000a003cf7d08523c4c00380fb031e03940be81b90ba64484001807d020d001e0018011045a001a008c21b0005001e0478003208610a47898ee92022089c0ba8395247a49f40968011000e0034005815e800f0e540a28013000e06647bb8134800f02540038077014d004e001812b065e04f412f82f104ad004677490112086048404a803f0022060c0a285b3047a097a008c00d01c100060008eda801f01f40014007828a017a002c003019e05b2001c03b000e0d4400181930009000e0038013001a0d4c0018089003a00bc04680b7018a0ff401d824706ae055c00a8367001d001e014801f00060224017808d018a055c820800706ce0042014c013001a001401d8070803f004c006801e8027023c002801302ee025401d802900560d44018802d1b2a0dac019803506923cf49348a54806b00cc01d810c806700ec01580310052025409f8d4f019500c60158005002600ec0bb8029012a00c40198139018e04fc06583e70a3d00ce01588ef024a00a2018c12500d100b60098005007605dc1a88029012a38c41a483431d7601d406f8bb90b0201241228e3a8057004c04a80e300c200ac014803b00ea00b40498c970e7e1c2c0188e3d17a900c65e28bcf0af22f2a015c029002600ec04a80e300c200ac1a4802d006200cc26285870b021a7461c403382a6100c42181188063014c2c0835c805b00140bb83511e8d00ae0098005012a038c0308029007605dc04983511e8e01a41a18125176a2e4c71d836302e500a6002801302ee0262009c0950025005e1a480328027023c1fa80490026138c0028123046e005c038802901120074015802f011a4104927807e802b00148208070802700ec00987bd00e20012009c005002622cc0384013802a00140918237002e00a4038801d005600bc05b80c1018603148208875249e411408280128053000c225800501b202240384017800a1d8c0384015800a2294038400f810e0e4a002d0c3000900261f583e5021d001601d8081000a005c0478009012a011400a800f00aa339c06e400f88f60b6c1b1800f0215005608e905f0211003e1a4856e801302640478009002e0254002800f0102039c07a80ed06c613a2007c0f90013005c31f8005006a005c31f80050012023c0cb400980920254014820b00f6005c31f808f043a08bc11480091bbe00b4018803d006e3adc75f8dd11d52005400782a71d9100f603d8e771b9239c47318015001e0a9c7404037841601ec0aa80371e4e37847188ee1001e1dbc153808a806f051c00a4031800639e479e8ec108560554719402d80ce)) (q (ReplayFast.packedGroup 4 0xc0098095013a001c09b8005003e002c01d814f005a00040128ee90242003c95a86a9002a004400e808f05e20bcc86c81a7072a3ddc1da80211d5a0d3469d83b30f16099c0c483410536006c82d8d6f0a8208ea010c005067a24ac04080f90046039a00cc0030026025404e8007026e0014005803b1dd2048400792b50022023c0698009007e04d40cd40078016004c00a8011011e00ec003842d0032446417487cb09360eba00cc0130006025404e8030800f004c04a809d00160064047800700562aac1fc4019801a004c00f80bb017e02bc1d18079085a001c01582b301e205bc0c0400b8006004c1db800b017602fc00c91e7004200341d180ae8043004c1db80bf086a016401c80d50176003c00e808f00060fd407f81011d9a051c04783f51eee004c008801d012a00840bc82f50a7a097c6f78f150d823c92005c013085e103c21a803b005e002c09d835502ce016408281848017003c047800d0016018c0af400b801a004c1db800f001500be0098095013a000c0178031808204ba017c013001e4ad400181011c3210d41db809500760cf40504009801204541f380b4805b025404e8003000e0012015c0a9098100a60148581001e023c06840298582161c2c0863f0aee023c00a80e9018e009c8ab824102fe17ec8ae40038462) (q (ReplayFast.packedGroup 3 0xc04780f48007005400e8003011e004c27f80070c7e00a4005800100760d440348f331b1e3bb47b9881100c2199429e906323363c7c13d83d107b60012005c00b000200ec1a88007005218fc00a801d011e004c27f8125009a067c7b9813f004e0182003c08f0026001c000803b015a003408483eb06a20fd40cf8f6a800f000404c834925321cfc385928706924a6439f873301d6003c026800707d612bc093818d20e6005a007c00d01d9002e0008098800f0fac25340018006004c01d808f012a027400080b7018a052400683fd1fca0012000c013012a027404780030016001c000801f05660fd400240018032) (ReplayFast.packedGroup 2 0xec04a8001000a026400380090692000c08880ab07ce007400a84830232009c06540098006023c04a80d6800f00041a98099001a00141a4835100120fd40ad40058006025406e40038006023c01d810b00020014001808f098a0264037810e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31276 : (runProg 6 (evenMask 217) (s31276,get4 s31276 0) p31276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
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
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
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
  have good : Claims4 f s31276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4249 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z5041 u14 14),Z932,Z932⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7049 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5285 u22 22),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2413,Z5853,Z2413,Z2413⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R Z4783 u22 22) u76 76),Z387,Z387⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5498,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2625,(R Z6738 u28 28),Z2625,Z2625⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4924 u14 14) u22 22) u32 32),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1873,(R Z5709 u102 102),Z1873,Z1873⟩,⟨Z2830,(R Z6843 u28 28),Z2830,Z2830⟩,⟨Z3864,(R Z7829 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4431 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5209 u22 22) u32 32),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5799 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7097 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4672,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1225 84),(R Z5302 u22 22),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2453 u107 107),Z5870,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3469,(R Z7355 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z440,(R (R Z4836 u32 32) u76 76),Z440,Z440⟩,⟨(R u1 Z1666 1),(R (R Z5604 u32 32) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6757,Z2656,Z2656⟩,⟨Z3750,Z7667,Z3750,Z3750⟩⟩,⟨⟨(R u71 Z746 71),(R Z4960 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R Z5726 u102 102),Z1925,Z1925⟩,⟨Z2862,(R Z6874 u44 44),Z2862,Z2862⟩,Z3950⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4518 u102 102) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1058 93),(R (R Z5241 u22 22) u32 32),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2212 u44 44),(R Z5815 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7148 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4707,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5437 u32 32),Z1341,Z1341⟩,⟨(R (R Z2506 u110 110) u128 128),Z6142,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3524,(R Z7446 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z503,(R (R Z4868 u76 76) u107 107),Z503,Z503⟩,⟨(R u36 Z1715 36),(R (R Z5620 u32 32) u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2735,Z6779,Z2735,Z2735⟩,⟨Z3783,(R Z7743 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z804,(R (R Z5002 u14 14) u102 102),Z804,Z804⟩,⟨(R u7 Z1992 7),(R Z5744 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6896,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4554 u107 107),Z88,Z88⟩,⟨Z1129,(R Z5269 u22 22),Z1129,Z1129⟩,⟨(R (R Z2320 u46 46) u61 61),Z5836,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,Z7201,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4745 u14 14) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1386 95),Z5472,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2556,Z6618,Z2556,Z2556⟩,⟨Z3644,(R Z7523 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4886 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1771 36),(R Z5636 u32 32),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2767 u125 125),Z6811,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3829,Z7797,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5024 u14 14) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z5761,Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4117 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4319 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5045 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2100 57),Z5785,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z7063,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4631,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5289 u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2426,Z5857,Z2426,Z2426⟩,⟨Z3418,Z7269,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z398 1),(R Z4810 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5503,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2633,Z6743,Z2633,Z2633⟩,⟨Z3712,Z7605,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4929 u14 14) u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,(R Z5714 u102 102),Z1894,Z1894⟩,⟨Z2840,Z6856,Z2840,Z2840⟩,⟨Z3880,(R Z7845 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4439 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5215 u22 22),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2171,(R Z5803 u107 107),Z2171,Z2171⟩,⟨Z3071,Z7111,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),Z4679,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5306 u22 22),Z1235,Z1235⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5962,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3473,(R Z7401 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4851 u76 76) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z5608 u32 32) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z6761,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3757,(R Z7690 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z758,(R Z4965 u14 14),Z758,Z758⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5730 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2866,(R Z6880 u44 44),Z2866,Z2866⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4529 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5245 u22 22) u32 32),Z1105,Z1105⟩,⟨(R (R Z2289 u100 100) u107 107),Z5820,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u95 Z3255 95),Z7155,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u71 Z328 71),Z4719,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5441 u32 32),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2515 57),Z6270,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R Z7452 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z519,(R (R Z4872 u76 76) u107 107),Z519,Z519⟩,⟨(R u36 Z1726 36),(R (R Z5624 u32 32) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6785,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,(R Z7748 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z808,(R (R Z5008 u14 14) u102 102),Z808,Z808⟩,⟨(R u7 Z1997 7),(R Z5748 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2905 116),(R Z6907 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4573,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5273 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2339,Z5840,Z2339,Z2339⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4749 u14 14) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,(R Z5479 u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6714,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3653,Z7539,Z3653,Z3653⟩⟩,⟨⟨Z629,(R Z4890 u76 76),Z629,Z629⟩,⟨(R Z1814 u100 100),(R Z5640 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),Z6821,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3835,Z7802,Z3835,Z3835⟩⟩,⟨⟨Z859,(R Z5029 u14 14),Z859,Z859⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6997 u28 28) u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4211 u22 22) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5049 u14 14),Z969,Z969⟩,⟨(R u121 Z2119 121),(R Z5789 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7072 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4654,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1213 84),(R Z5293 u22 22),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2431,Z5861,Z2431,Z2431⟩,⟨Z3427,(R Z7283 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4828 u32 32) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1598 95),Z5507,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u116 Z2640 116),Z6748,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3718,Z7613,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4933 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1909,(R (R Z5718 u102 102) u107 107),Z1909,Z1909⟩,⟨Z2851,Z6860,Z2851,Z2851⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4447 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5219 u22 22),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2186,(R Z5807 u107 107),Z2186,Z2186⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4691,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5310 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2485,Z6010,Z2485,Z2485⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4856 u76 76) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5612 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6769 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3761,Z7707,Z3761,Z3761⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4983 u14 14) u32 32),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5736 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2873,Z6887,Z2873,Z2873⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4542 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R (R Z5260 u22 22) u102 102),Z1112,Z1112⟩,⟨(R (R Z2294 u76 76) u100 100),Z5824,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3317,(R Z7167 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),Z4731,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1368 95),(R Z5462 u102 102),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u121 Z2538 121),(R Z6434 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z7465,Z3569,Z3569⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4876 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5628 u32 32),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2748,Z6790,Z2748,Z2748⟩,⟨Z3806,(R Z7753 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R Z5015 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2013 71),(R Z5752 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R Z6936 u28 28),Z2914,Z2914⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5277 u22 22) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5844,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,(R Z7238 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4774 u22 22) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5486,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u116 Z2589 116),Z6726,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z7548 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u93 Z644 93),(R Z4895 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1819 36),(R Z5644 u32 32),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2813 126),(R Z6829 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3841,(R Z7812 u44 44),Z3841,Z3841⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5033 u14 14),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2064,Z5772,Z2064,Z2064⟩,⟨(R u121 Z2953 121),Z7037,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5053 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2136,(R Z5794 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z7078 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,Z4659,Z290,Z290⟩,⟨(R u84 Z1221 84),(R Z5297 u22 22),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2449 u107 107),Z5866,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3443,Z7336,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4832 u32 32) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1640 95),(R (R Z5600 u32 32) u102 102),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2646 116),Z6752,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3735,(R Z7645 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4953 u14 14) u32 32),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1920 u102 102),(R (R Z5722 u102 102) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6865 u44 44),Z2855,Z2855⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4462 u32 32),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z5237 u22 22) u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,(R Z5811 u107 107),Z2204,Z2204⟩,⟨(R Z3120 u128 128),(R Z7134 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5433 u32 32),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6038,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3506,Z7436,Z3506,Z3506⟩⟩,⟨⟨Z496,(R Z4863 u76 76),Z496,Z496⟩,⟨(R u65 Z1704 65),(R Z5616 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6774,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3776,(R Z7714 u44 44),Z3776,Z3776⟩⟩,⟨⟨Z788,(R (R Z4987 u14 14) u32 32),Z788,Z788⟩,⟨(R u7 Z1984 7),(R Z5740 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2877,(R Z6891 u28 28),Z2877,Z2877⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4549 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R (R Z5265 u22 22) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2313,Z5830,Z2313,Z2313⟩,⟨Z3326,Z7194,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1378 95),Z5466,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u121 Z2547 121),(R Z6550 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7471,Z3575,Z3575⟩⟩,⟨⟨Z551,(R Z4881 u76 76),Z551,Z551⟩,⟨(R Z1763 u102 102),(R Z5632 u32 32),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2757,(R Z6802 u44 44),Z2757,Z2757⟩,⟨Z3825,(R Z7760 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z840 65),(R Z5019 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2021 71),(R Z5756 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2923 116),Z6975,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4603 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5281 u22 22) u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2404,Z5849,Z2404,Z2404⟩,⟨Z3380,(R Z7250 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4779 u22 22) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5493,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2602 116),Z6733,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3674,(R Z7578 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z683,(R Z4900 u76 76),Z683,Z683⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5648 u32 32),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2826,(R Z6835 u44 44),Z2826,Z2826⟩,⟨Z3860,(R Z7823 u44 44),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z903 84),(R Z5037 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5777,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2961 121),Z7045,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4239 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4251 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5042 u14 14),Z935,Z935⟩,⟨(R u57 Z2086 57),Z5782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7050,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4626,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5286 u22 22),Z1182,Z1182⟩,⟨Z2417,Z5854,Z2417,Z2417⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4804 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1588 95),Z5500,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2626,Z6740,Z2626,Z2626⟩,⟨Z3707,(R (R Z7593 u28 28) u44 44),Z3707,Z3707⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4926 u14 14) u22 22) u102 102),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1876,(R Z5710 u102 102),Z1876,Z1876⟩,⟨Z2833,(R (R Z6844 u28 28) u44 44),Z2833,Z2833⟩,⟨Z3866,(R Z7833 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4433 u32 32) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5211 u22 22) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5800 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z7099,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4675,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1226 84),(R Z5303 u22 22),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2454,Z5871,Z2454,Z2454⟩,⟨Z3470,(R Z7357 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4837 u32 32) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1672 1),(R (R Z5605 u32 32) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6758,Z2658,Z2658⟩,⟨Z3752,Z7668,Z3752,Z3752⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4962 u14 14),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1928,(R Z5727 u102 102),Z1928,Z1928⟩,⟨Z2863,Z6875,Z2863,Z2863⟩,Z3951⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4519 u102 102) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1067 93),(R (R Z5242 u22 22) u32 32),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2213 u44 44),(R Z5816 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7149,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4711,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R Z5438 u32 32),Z1355,Z1355⟩,⟨Z2507,Z6202,Z2507,Z2507⟩,⟨Z3545,(R Z7448 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z512,(R (R Z4869 u76 76) u107 107),Z512,Z512⟩,⟨(R u36 Z1723 36),(R (R Z5621 u32 32) u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2738,Z6780,Z2738,Z2738⟩,⟨Z3784,(R (R Z7744 u28 28) u44 44),Z3784,Z3784⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5005 u14 14) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1993 7),(R Z5745 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z6897 u44 44),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4557,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5270 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2332,Z5837,Z2332,Z2332⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4746 u14 14) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,(R Z5475 u107 107),Z1387,Z1387⟩,⟨Z2560,(R Z6638 u44 44),Z2560,Z2560⟩,⟨Z3645,(R Z7524 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4887 u76 76),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u36 Z1773 36),(R Z5637 u32 32),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2769 u125 125),Z6813,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3830,Z7798,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5025 u14 14) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z2036 36),Z5763,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2945 57),(R Z6994 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4119 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4326 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z945 84),(R Z5046 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2102 57),Z5786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),(R Z7064 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5290 u22 22),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2427,Z5858,Z2427,Z2427⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z401 1),(R Z4811 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5504,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2634 u52 52),(R Z6744 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,Z7607,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4930 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1895,(R Z5715 u102 102),Z1895,Z1895⟩,⟨Z2847,Z6857,Z2847,Z2847⟩,⟨Z3881,Z7847,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4440 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z5216 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2177,(R Z5804 u107 107),Z2177,Z2177⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4683,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5307 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5978,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,Z7404,Z3491,Z3491⟩⟩,⟨⟨Z473,(R (R Z4852 u76 76) u102 102),Z473,Z473⟩,⟨(R u65 Z1692 65),(R Z5609 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6763,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3758,(R Z7692 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z776,(R (R (R Z4980 u14 14) u32 32) u102 102),Z776,Z776⟩,⟨(R Z1946 u46 46),(R Z5732 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2868,Z6884,Z2868,Z2868⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4531 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z5246 u22 22) u32 32),Z1106,Z1106⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5821,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u95 Z3256 95),(R Z7163 u44 44),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u71 Z329 71),Z4723,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5442 u32 32),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2518 57),(R Z6386 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z7461,Z3551,Z3551⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4873 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,(R Z5625 u32 32),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),Z6786,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,(R Z7749 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5009 u14 14) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2007 71),(R Z5749 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2907,(R Z6913 u44 44),Z2907,Z2907⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5274 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5841,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,Z7220,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4750 u14 14) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1429 84),(R Z5480 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6719,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,Z7541,Z3656,Z3656⟩⟩,⟨⟨(R u93 Z631 93),(R Z4891 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5641 u32 32),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2803 126),Z6822,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3837,(R Z7808 u44 44),Z3837,Z3837⟩⟩,⟨⟨Z864,(R Z5030 u14 14),Z864,Z864⟩,⟨(R u36 Z2047 36),Z5769,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2949 121),Z7009,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4213 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4347,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R Z5050 u14 14),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2126 121),(R Z5790 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z7074,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4655,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1217,(R Z5294 u22 22),Z1217,Z1217⟩,⟨Z2435,Z5862,Z2435,Z2435⟩,⟨Z3428,Z7284,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1604 95),Z5508,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u116 Z2642 116),Z6749,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3719,(R Z7614 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4934 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1911,(R (R Z5719 u102 102) u107 107),Z1911,Z1911⟩,⟨Z2852,Z6862,Z2852,Z2852⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4451 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R Z5220 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2187 u110 110),(R Z5808 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u116 Z3105 116),(R Z7130 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4692,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5311 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2487,(R Z6014 u44 44),Z2487,Z2487⟩,⟨Z3501,Z7416,Z3501,Z3501⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4857 u76 76) u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5613 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2703 116),Z6771,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3762,(R Z7708 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4984 u14 14) u32 32),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5737 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2874,Z6888,Z2874,Z2874⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4546 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R (R Z5261 u22 22) u102 102),Z1118,Z1118⟩,⟨Z2295,Z5825,Z2295,Z2295⟩,⟨Z3319,(R Z7184 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),Z4732,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 Z1372 95),(R Z5463 u102 102),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u121 Z2541 121),(R Z6518 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7467,Z3570,Z3570⟩⟩,⟨⟨(R Z545 u107 107),(R Z4877 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5629 u32 32),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2749,(R Z6796 u28 28),Z2749,Z2749⟩,⟨Z3808,(R Z7754 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z823 1),(R Z5016 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),(R Z5753 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2916 116),Z6938,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4078 u14 14) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4599 u107 107),Z141,Z141⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5278 u22 22) u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2347 u125 125),Z5846,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7241,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5487,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2596,(R Z6727 u44 44),Z2596,Z2596⟩,⟨Z3670,(R Z7557 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z647,(R Z4896 u76 76),Z647,Z647⟩,⟨(R u36 Z1822 36),(R Z5645 u32 32),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2816 126),Z6831,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R Z7814 u44 44),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z891 84),(R Z5034 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2076,Z5773,Z2076,Z2076⟩,⟨(R u121 Z2955 121),Z7041,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5054 u14 14),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2145,(R Z5795 u107 107),Z2145,Z2145⟩,⟨(R u57 Z3034 57),Z7079,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,Z4662,Z294,Z294⟩,⟨Z1222,(R Z5298 u22 22),Z1222,Z1222⟩,⟨(R Z2450 u107 107),Z5867,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4833 u32 32) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5601 u32 32) u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),Z6753,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3737,Z7660,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4955 u14 14) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1921 u102 102),(R (R Z5723 u102 102) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2856,Z6866,Z2856,Z2856⟩,Z3934⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4463 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5238 u22 22) u32 32) u107 107),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2207,(R Z5812 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3204 126),(R Z7136 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4703,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 Z1296 26),(R (R Z5434 u32 32) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6086 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3517,Z7437,Z3517,Z3517⟩⟩,⟨⟨Z497,(R Z4865 u76 76),Z497,Z497⟩,⟨Z1706,(R (R Z5617 u32 32) u107 107),Z1706,Z1706⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6775 u44 44),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3778,(R Z7723 u44 44),Z3778,Z3778⟩⟩,⟨⟨Z798,(R (R Z4988 u14 14) u32 32),Z798,Z798⟩,⟨(R u7 Z1986 7),(R Z5741 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z6893,Z2878,Z2878⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4550 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R (R Z5266 u22 22) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5831,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z7195,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1379 95),Z5468,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2548 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7479 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z557,(R Z4882 u76 76),Z557,Z557⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5633 u32 32),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2758,Z6806,Z2758,Z2758⟩,⟨Z3826,(R Z7762 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),(R Z5020 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2022 71),(R Z5758 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2928 u128 128),Z6976,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4607 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z5282 u22 22) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2407,Z5850,Z2407,Z2407⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4780 u22 22) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5495,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2605,Z6734,Z2605,Z2605⟩,⟨Z3675,(R Z7589 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z689,(R Z4901 u76 76),Z689,Z689⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5649 u32 32),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2827,(R Z6840 u28 28),Z2827,Z2827⟩,⟨Z3861,Z7824,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z906 84),(R Z5038 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2080 u102 102),Z5778,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4243 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4317 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z5043 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2089 57),Z5783,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7052,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4627,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R Z5287 u22 22),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2423,Z5855,Z2423,Z2423⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R Z4806 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1589 95),Z5501,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2629,Z6741,Z2629,Z2629⟩,⟨Z3708,(R Z7594 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4927 u14 14) u22 22),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1879,(R Z5712 u102 102),Z1879,Z1879⟩,⟨Z2834,(R Z6845 u28 28),Z2834,Z2834⟩,⟨Z3868,Z7834,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4434 u32 32) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R Z5212 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2164,(R Z5801 u107 107),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z7102,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4676,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,(R Z5304 u22 22),Z1228,Z1228⟩,⟨Z2463,Z5872,Z2463,Z2463⟩,⟨Z3471,(R (R Z7358 u28 28) u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4849 u76 76) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1674 1),(R (R Z5606 u32 32) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,Z6759,Z2665,Z2665⟩,⟨Z3754,(R Z7678 u44 44),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z749 71),(R Z4963 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z5728 u102 102),Z1931,Z1931⟩,⟨Z2864,Z6877,Z2864,Z2864⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4526 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z5243 u22 22) u32 32),Z1072,Z1072⟩,⟨(R Z2214 u44 44),Z5817,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7153,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4715,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R Z5439 u32 32),Z1361,Z1361⟩,⟨(R u57 Z2509 57),Z6206,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7449 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨Z514,(R (R Z4870 u76 76) u107 107),Z514,Z514⟩,⟨(R u36 Z1724 36),(R (R Z5622 u32 32) u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6782,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,(R Z7745 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5006 u14 14) u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1995 7),(R Z5746 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6898,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4567,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5271 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨Z3351,(R Z7211 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4747 u14 14) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z5476 u107 107),Z1391,Z1391⟩,⟨Z2570,(R Z6674 u44 44),Z2570,Z2570⟩,⟨Z3649,(R Z7526 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z625 u29 29),(R Z4888 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1791,(R Z5638 u32 32),Z1791,Z1791⟩,⟨(R Z2770 u125 125),(R Z6814 u44 44),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3831,(R Z7799 u44 44),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5026 u14 14) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z2041 36),Z5766,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R Z5047 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2115 121),Z5787,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7065,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4643,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5291 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2429,Z5859,Z2429,Z2429⟩,⟨Z3424,(R Z7274 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z402 1),(R Z4812 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5505,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2635 u52 52),Z6745,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R Z7608 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4931 u14 14) u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1897,(R Z5716 u102 102),Z1897,Z1897⟩,⟨Z2848,Z6858,Z2848,Z2848⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4443 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5217 u22 22),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2183 u110 110),(R Z5805 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7120,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),Z4686,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5308 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5990 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3495,(R Z7407 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z484,(R (R Z4853 u76 76) u102 102),Z484,Z484⟩,⟨(R u65 Z1694 65),(R Z5610 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),Z6767,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3759,(R (R Z7693 u28 28) u44 44),Z3759,Z3759⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4981 u14 14) u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1947 u54 54),(R Z5734 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2869,Z6885,Z2869,Z2869⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4535 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5258 u22 22) u102 102),Z1108,Z1108⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5822,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u95 Z3257 95),Z7164,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u71 Z330 71),Z4726,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5456 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2525 57),(R Z6410 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z7463,Z3564,Z3564⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4874 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1746,(R Z5626 u32 32),Z1746,Z1746⟩,⟨(R Z2745 u61 61),Z6788,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,(R (R Z7750 u28 28) u44 44),Z3803,Z3803⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5010 u14 14) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2010 71),(R Z5750 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2908,Z6920,Z2908,Z2908⟩,(R (R Z4053 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4583,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5275 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5842,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,(R Z7223 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1438 84),Z5481,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6723,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,(R Z7542 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z632,(R Z4892 u76 76),Z632,Z632⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5642 u32 32),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),Z6823,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3839,Z7809,Z3839,Z3839⟩⟩,⟨⟨(R u26 Z873 26),(R Z5031 u14 14),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u36 Z2049 36),Z5770,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2951 121),(R Z7018 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5051 u14 14),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2128 121),(R Z5791 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z7075,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4656,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1219 84),(R Z5295 u22 22),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2437,Z5864,Z2437,Z2437⟩,⟨Z3434,(R Z7289 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4830 u32 32) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1637 95),(R (R Z5598 u32 32) u102 102),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u116 Z2644 116),Z6750,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3722,(R Z7623 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4935 u14 14) u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1914,(R (R Z5720 u102 102) u107 107),Z1914,Z1914⟩,⟨Z2853,Z6863,Z2853,Z2853⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4455 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5221 u22 22),Z1023,Z1023⟩,⟨(R Z2188 u110 110),(R Z5809 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u116 Z3106 116),(R Z7132 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4695,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5312 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2489,Z6018,Z2489,Z2489⟩,⟨Z3503,(R Z7419 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4858 u76 76) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5614 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6772,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4985 u14 14) u32 32),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1977,(R Z5738 u102 102),Z1977,Z1977⟩,⟨Z2875,Z6889,Z2875,Z2875⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4547 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5263 u22 22) u102 102),Z1121,Z1121⟩,⟨Z2306,Z5826,Z2306,Z2306⟩,⟨Z3321,Z7191,Z3321,Z3321⟩⟩,⟨⟨Z334,(R (R (R Z4734 u14 14) u22 22) u76 76),Z334,Z334⟩,⟨(R u95 Z1373 95),(R Z5464 u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u121 Z2542 121),(R Z6538 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩,⟨⟨Z547,(R Z4878 u76 76),Z547,Z547⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5630 u32 32),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2751,Z6798,Z2751,Z2751⟩,⟨Z3823,(R (R Z7755 u28 28) u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z825 1),(R Z5017 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2018 71),(R Z5754 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2917 116),(R Z6942 u44 44),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4079 u14 14) u102 102)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4600 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u71 Z1165 71),(R (R Z5279 u22 22) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,Z5847,Z2401,Z2401⟩,⟨Z3376,(R Z7244 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4776 u22 22) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5490,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u116 Z2598 116),Z6731,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3671,Z7558,Z3671,Z3671⟩⟩,⟨⟨Z679,(R Z4897 u76 76),Z679,Z679⟩,⟨(R u36 Z1825 36),(R Z5646 u32 32),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2821 u102 102),Z6832,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3858,Z7818,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z894 84),(R Z5035 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5774,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z7042,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4231 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4365,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5055 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5796 u107 107),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z7085 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4666,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1223,(R Z5299 u22 22),Z1223,Z1223⟩,⟨Z2451,Z5868,Z2451,Z2451⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4834 u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R (R Z5602 u32 32) u102 102),Z1659,Z1659⟩,⟨(R u116 Z2649 116),(R Z6754 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3738,Z7662,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z742 71),(R Z4956 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1922 u102 102),(R (R Z5724 u102 102) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6868,Z2859,Z2859⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4464 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),(R (R Z5239 u22 22) u32 32),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2209,(R Z5813 u107 107),Z2209,Z2209⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7145,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5435 u32 32),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6130 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3519,(R Z7440 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z499,(R Z4866 u76 76),Z499,Z499⟩,⟨Z1712,(R (R Z5618 u32 32) u107 107),Z1712,Z1712⟩,⟨Z2719,Z6776,Z2719,Z2719⟩,⟨Z3780,(R Z7741 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z799,(R (R Z4989 u14 14) u32 32),Z799,Z799⟩,⟨(R u7 Z1987 7),(R Z5742 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6894,Z2888,Z2888⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4551 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R (R Z5267 u22 22) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4741 u14 14) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,Z5470,Z1381,Z1381⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z7485 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4883 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u36 Z1768 36),(R Z5634 u32 32),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2761,(R Z6808 u28 28),Z2761,Z2761⟩,⟨Z3827,(R (R Z7763 u28 28) u44 44),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5022 u14 14) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z5759 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6977,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨Z194,(R Z4610 u107 107),Z194,Z194⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5283 u22 22) u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2409,Z5851,Z2409,Z2409⟩,⟨Z3384,(R (R Z7253 u28 28) u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4781 u22 22) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5496,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2611,Z6735,Z2611,Z2611⟩,⟨Z3677,(R Z7590 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z699 u94 94),(R Z4903 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5650 u32 32),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2828,(R Z6841 u28 28),Z2828,Z2828⟩,⟨Z3862,Z7826,Z3862,Z3862⟩⟩,⟨⟨(R Z915 u90 90),(R Z5039 u14 14),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2081 u100 100),Z5779,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2963 121),Z7047,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4247 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R Z5044 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),Z5784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4628,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5288 u22 22),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2425,Z5856,Z2425,Z2425⟩,⟨Z3413,(R Z7268 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),(R Z4808 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5502,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z705,(R (R (R Z4928 u14 14) u22 22) u107 107),Z705,Z705⟩,⟨Z1893,(R Z5713 u102 102),Z1893,Z1893⟩,⟨Z2836,(R Z6847 u28 28),Z2836,Z2836⟩,⟨Z3875,(R Z7843 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4435 u32 32) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5214 u22 22),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2166,(R Z5802 u107 107),Z2166,Z2166⟩,⟨(R Z3069 u107 107),(R Z7108 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z4677,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1232,(R Z5305 u22 22),Z1232,Z1232⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5958,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3472,(R Z7388 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1675 1),(R (R Z5607 u32 32) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2693 116),(R Z6760 u44 44),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3756,(R Z7689 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4964 u14 14),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1937,(R Z5729 u102 102),Z1937,Z1937⟩,⟨Z2865,(R Z6878 u44 44),Z2865,Z2865⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4527 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5244 u22 22) u32 32),Z1103,Z1103⟩,⟨Z2280,Z5818,Z2280,Z2280⟩,⟨Z3254,(R Z7154 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z327 71),Z4716,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5440 u32 32),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),Z6246,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z7450 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z515,(R (R Z4871 u76 76) u107 107),Z515,Z515⟩,⟨(R u36 Z1725 36),(R (R Z5623 u32 32) u107 107),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6783 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3787,(R Z7747 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5007 u14 14) u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1996 7),(R Z5747 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4571,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5272 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2336,Z5839,Z2336,Z2336⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4748 u14 14) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1425 84),(R Z5478 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6713,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R (R Z7527 u28 28) u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z628 93),(R Z4889 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5639 u32 32),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),(R Z6819 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5027 u14 14) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z2042 36),Z5767,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4338,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),(R Z5048 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2117 121),Z5788,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z7071,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4650,Z247,Z247⟩,⟨Z1212,(R Z5292 u22 22),Z1212,Z1212⟩,⟨Z2430,Z5860,Z2430,Z2430⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5506,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R Z2637 u52 52),Z6747,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,Z7609,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4932 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1908,(R (R Z5717 u102 102) u107 107),Z1908,Z1908⟩,⟨Z2850,(R Z6859 u44 44),Z2850,Z2850⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4445 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5218 u22 22),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2185 u110 110),(R Z5806 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7123,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4687,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5309 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6002,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3498,(R Z7413 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4854 u76 76) u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5611 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6768,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3760,Z7705,Z3760,Z3760⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4982 u14 14) u32 32) u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5735 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2872,Z6886,Z2872,Z2872⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4539 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R (R (R Z5259 u22 22) u102 102) u107 107),Z1109,Z1109⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5823,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7166,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4728,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5461 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u121 Z2535 121),Z6422,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7464 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4875 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1758,(R Z5627 u32 32),Z1758,Z1758⟩,⟨Z2746,(R Z6789 u44 44),Z2746,Z2746⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5011 u14 14) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2012 71),(R Z5751 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2910 116),Z6926,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5276 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5843,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,(R Z7234 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5483,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6724,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7547,Z3661,Z3661⟩⟩,⟨⟨(R u93 Z635 93),(R Z4893 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1817 u107 107),(R Z5643 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2809 126),Z6824,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3840,Z7811,Z3840,Z3840⟩⟩,⟨⟨(R u26 Z884 26),(R Z5032 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2054,Z5771,Z2054,Z2054⟩,⟨(R u121 Z2952 121),(R Z7027 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4221 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4358,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5052 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z2131 u107 107),(R Z5793 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z7077,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,Z4657,Z287,Z287⟩,⟨(R u84 Z1220 84),(R Z5296 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2448 u107 107),Z5865,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4831 u32 32) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1638 95),(R (R (R Z5599 u32 32) u102 102) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u116 Z2645 116),Z6751,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3733,(R Z7644 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4936 u14 14) u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1919 u102 102),(R (R Z5721 u102 102) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2854,Z6864,Z2854,Z2854⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4459 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5236 u22 22) u32 32) u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2202,(R Z5810 u107 107),Z2202,Z2202⟩,⟨(R u116 Z3117 116),(R (R Z7133 u28 28) u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4699,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5432 u32 32) u102 102),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2498,Z6030,Z2498,Z2498⟩,⟨Z3505,(R Z7434 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z493,(R Z4862 u76 76),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5615 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6773,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3775,Z7713,Z3775,Z3775⟩⟩,⟨⟨Z787,(R (R Z4986 u14 14) u32 32),Z787,Z787⟩,⟨(R u7 Z1981 7),(R Z5739 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2876,Z6890,Z2876,Z2876⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4548 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5264 u22 22) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z5827,Z2310,Z2310⟩,⟨Z3323,(R Z7192 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4736 u14 14) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨(R u121 Z2544 121),(R Z6542 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,(R Z7470 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z548,(R Z4879 u76 76),Z548,Z548⟩,⟨(R Z1762 u100 100),(R Z5631 u32 32),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2755,Z6801,Z2755,Z2755⟩,⟨Z3824,(R (R Z7759 u28 28) u44 44),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z827 1),(R Z5018 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2019 71),(R Z5755 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2920,(R Z6961 u28 28),Z2920,Z2920⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4602 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u71 Z1167 71),(R (R Z5280 u22 22) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,Z5848,Z2402,Z2402⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4778 u22 22) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1490 93),Z5492,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2599 116),Z6732,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3672,(R Z7568 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z680,(R Z4899 u76 76),Z680,Z680⟩,⟨(R u36 Z1831 36),(R Z5647 u32 32),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2825,Z6834,Z2825,Z2825⟩,⟨Z3859,Z7820,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z902 84),(R Z5036 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5776,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4427 u32 32) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z5056 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5797 u107 107),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7090,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4667,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1224,(R Z5301 u22 22),Z1224,Z1224⟩,⟨(R Z2452 u107 107),Z5869,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3449,(R Z7354 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4835 u32 32) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z5603 u32 32) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z6756,Z2651,Z2651⟩,⟨Z3739,(R Z7663 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4957 u14 14) u107 107),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1923,(R Z5725 u102 102),Z1923,Z1923⟩,⟨Z2860,Z6869,Z2860,Z2860⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4467 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1054 93),(R (R Z5240 u22 22) u32 32),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2210 u44 44),(R Z5814 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z322 71),Z4706,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5436 u32 32),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2505 u128 128),Z6138,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3521,(R Z7445 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z500,(R Z4867 u76 76),Z500,Z500⟩,⟨(R u36 Z1714 36),(R (R Z5619 u32 32) u107 107),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2731,Z6778,Z2731,Z2731⟩,⟨Z3782,(R Z7742 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z800,(R (R Z4990 u14 14) u32 32),Z800,Z800⟩,⟨(R u7 Z1990 7),(R Z5743 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6895,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4552 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R (R Z5268 u22 22) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5835,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,(R Z7198 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1384 95),Z5471,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 Z2551 121),(R Z6614 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R Z7491 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z4884 u76 76),Z599,Z599⟩,⟨(R u36 Z1770 36),(R Z5635 u32 32),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2766 u125 125),Z6810,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3828,(R (R Z7765 u28 28) u44 44),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5023 u14 14) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2024,(R Z5760 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2940 57),(R Z6982 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5284 u22 22) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2411,Z5852,Z2411,Z2411⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z386,(R (R Z4782 u22 22) u76 76),Z386,Z386⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5497,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4922 u14 14) u22 22),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1871,(R Z5652 u32 32),Z1871,Z1871⟩,⟨Z2829,(R Z6842 u28 28),Z2829,Z2829⟩,⟨Z3863,(R Z7827 u44 44),Z3863,Z3863⟩⟩,⟨⟨Z917,(R Z5040 u14 14),Z917,Z917⟩,⟨(R (R Z2082 u100 100) u102 102),Z5780,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7048,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4248 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31276 ok31276)
