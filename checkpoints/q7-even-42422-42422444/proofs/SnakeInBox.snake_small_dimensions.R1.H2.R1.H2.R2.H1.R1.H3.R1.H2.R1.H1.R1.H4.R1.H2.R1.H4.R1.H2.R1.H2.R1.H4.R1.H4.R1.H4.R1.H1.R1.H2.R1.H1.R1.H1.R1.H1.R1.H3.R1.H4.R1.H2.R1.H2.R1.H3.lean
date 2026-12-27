import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s41693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123152416636939) (lf 57349) (lf 57349)) (node (lf 3288670245) (lf 819754095341912116) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1103473177566429196) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 7674476113383164837896) (lf 1859763) (lf 1859763))) (node (node (lf 112160656171140) (lf 837755299309240348) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695672337) (lf 8855274924974350483510) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406036) (lf 1130522263792844822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 14563942551) (lf 7527091329569755938856) (lf 14563942551) (lf 14563942551)) (node (lf 8120705077) (lf 8855473085556978401338) (lf 8120705077) (lf 8120705077)) (node (lf 6510338127) (lf 134705745002532) (lf 6510338127) (lf 6510338127)) (node (lf 3440973) (lf 6494001601647080685604) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164884652048) (lf 6863008545114027376684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1035947768177016922) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915945) (lf 1130514569895690302) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 1044943978355015748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 7822176177757792567324) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 8265006135112823734324) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 1130522263121756172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781943) (lf 7969687068957837836296) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 8855355975473992138780) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 9150503894947532996662) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568621060246) (lf 1130512368456482842) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 8855274917277769089064) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 8486457142587358347328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025212113) (lf 1130517866820010022) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293535) (lf 7305793449980110340134) (lf 3293535) (lf 3293535))) (node (node (lf 15235063971) (lf 837764095804915756) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1117019159479009382) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 1130522266879852612) (lf 15906480301) (lf 15906480301)) (node (lf 92365687947275) (lf 1071984268622544976) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 11074084997) (lf 8486276978811053899804) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 954862083760619572) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 1103490770289606676) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941725) (lf 7674611221371986198536) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 85769021325340) (lf 14161240211) (lf 14161240211)) (node (lf 434213) (lf 1116992771199893558) (lf 434213) (lf 434213)) (node (lf 16711885013) (lf 1130507970812559392) (lf 16711885013) (lf 16711885013)) (node (lf 3260715) (lf 6124994653782087483412) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 954855486690852904) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592311) (lf 9150620994035402981440) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 1130512369530224682) (lf 7181475939) (lf 7181475939)) (node (lf 3359083) (lf 7674728333653995716650) (lf 3359083) (lf 3359083))) (node (node (lf 99517413499043) (lf 954857685714108460) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270537) (lf 1103475376321282056) (lf 5973270537) (lf 5973270537)) (node (lf 202317723713584) (lf 1103512763877933126) (lf 202317723713584) (lf 202317723713584)) (lf 98962757812235))) (node (node (node (lf 11275411588) (lf 6863008536317934354460) (lf 11275411588) (lf 11275411588)) (node (lf 1062946280693858444) (lf 98963160858676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957683957892) (lf 774711501998358568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 918836585679126586) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))) (node (node (lf 990878240020267148) (lf 9150620980841263448104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 8486511196778003169364) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012120989734) (lf 1103492971191943216) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359091) (lf 1044949474571059248) (lf 3359091) (lf 3359091))) (node (node (lf 10847144912192639614982) (lf 1080958476085919788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 1103503963624030216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1130534362313244752) (lf 811091) (lf 811091)) (lf 1116994970222805003)))) (node (node (node (node (lf 286727) (lf 136347495727115) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 7527109350565335220276) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1103478675124649996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7969660047360073564168) (lf 2007253) (lf 2007253))) (node (node (lf 139275) (lf 7527136358968959959068) (lf 139275) (lf 139275)) (node (lf 11216124835161333661736) (lf 8043645207327418089526) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14564352199) (lf 138004279771158) (lf 14564352199) (lf 14564352199)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 14563844233) (lf 819747497869492264) (lf 14563844233) (lf 14563844233)) (node (lf 1405189058732654632) (lf 9150666026733141884986) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 12913153249393756454942) (lf 1130496976098770982) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342673) (lf 1044939578160955428) (lf 3342673) (lf 3342673))) (node (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 9150666044325327929434) (lf 15235342531) (lf 15235342531)) (node (lf 131957033582760) (lf 1130522266477199422) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506559) (lf 1044949475913236548) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 756690506419077148) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 8855301945472603127860) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 1103512759985618956) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 6272640657369000624136) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436219409) (lf 8855392004271011168284) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8855392018564662329398) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1130522264061280282) (lf 1777753) (lf 1777753)) (node (lf 3293473) (lf 1044926382410612748) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957988797898440714) (lf 8043645199630836695080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 532539) (lf 8265123235300205346880) (lf 532539) (lf 532539)) (node (lf 123710025113761) (lf 1130525563401519142) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473761) (lf 7674737338654227218470) (lf 3473761) (lf 3473761))) (node (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 1130480481410842632) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211051) (lf 138004280148036) (lf 7584211051) (lf 7584211051)) (lf 837764092583575559))) (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 1103500665894404116) (lf 7584096337) (lf 7584096337)) (node (lf 210014640652382) (lf 7453277314084833198088) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182836931262867980292) (lf 8855473069064303984668) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 1116992771199942710) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130512368859136032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 1044949472692011028) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 8486484150990983086120) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 9150539935839179931724) (lf 4228341791) (lf 4228341791)) (node (lf 15504007363) (lf 1103500667370799146) (lf 15504007363) (lf 15504007363)) (node (lf 3506539) (lf 1044949474168406058) (lf 3506539) (lf 3506539))) (node (node (lf 99517413499013) (lf 9150539918246993887276) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352457) (lf 1103486371437723656) (lf 5973352457) (lf 5973352457)) (node (lf 132507192074417) (lf 1103500669518282826) (lf 132507192074417) (lf 132507192074417)) (lf 1116991671687872523))) (node (node (node (lf 614411) (lf 8043600157037493141532) (lf 614411) (lf 614411)) (node (lf 1958065) (lf 9150620987438333214772) (lf 1958065) (lf 1958065)) (node (lf 1728659) (lf 1130500273559961622) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707))) (node (node (lf 1252030385236402194) (lf 6862999535715749363752) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1107989974220161190) (lf 8855392020763685584954) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 1130500274499485732) (lf 14832853205) (lf 14832853205)) (node (lf 3408201) (lf 7969930271034297679894) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 6715425585324827770924) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 116555346903124) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288167) (lf 1103500667773452336) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506547) (lf 7674728344649111994430) (lf 3506547) (lf 3506547))) (node (node (lf 127005875314855) (lf 9150620983040286703660) (lf 127005875314855) (lf 127005875314855)) (node (lf 14631403723) (lf 1103512759717183496) (lf 14631403723) (lf 14631403723)) (node (lf 2056437) (lf 1103512765085892696) (lf 2056437) (lf 2056437)) (lf 105560230330379)))) (node (node (node (node (lf 548875) (lf 136347495776267) (lf 548875) (lf 548875)) (node (lf 128104984289447) (lf 837768493448773684) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323589) (lf 1103489670241091596) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 253959) (lf 864776897073512476) (lf 253959) (lf 253959)) (node (lf 11879686313) (lf 864791191127326774) (lf 11879686313) (lf 11879686313)) (node (lf 16577667271) (lf 1130493676758532122) (lf 16577667271) (lf 16577667271)) (node (lf 3227927) (lf 7231790286609372577804) (lf 3227927) (lf 3227927))) (node (node (lf 118757994446996) (lf 7084387486198430908456) (lf 118757994446996) (lf 118757994446996)) (node (lf 3959840795) (lf 918839883811356736) (lf 3959840795) (lf 3959840795)) (node (lf 53332690018385) (lf 1130507971215212582) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473749) (lf 6494019617145101828134) (lf 3473749) (lf 3473749))) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1117015860944126048) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1103512763341062206) (lf 61030076604459) (lf 61030076604459)) (node (lf 954848888546885643) (lf 1044949476047454278) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4630585349) (lf 6715389547731715719196) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 8265060178308352278580) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214727) (lf 1130491477332590612) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437720) (lf 7453232278088559411208) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 981870487788011548) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 981884781439172662) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 1103472079396962336) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 7969786150348663422988) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 8855301938875533361192) (lf 120409073885339) (lf 120409073885339)) (node (lf 532533) (lf 9150566950839874437184) (lf 532533) (lf 532533)) (node (lf 123709622460577) (lf 1130534359494672422) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391845) (lf 1044949473899970598) (lf 3391845) (lf 3391845))) (node (node (lf 29140078370853) (lf 8486367059599694495788) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 1130485978969063432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 1130514570432561222) (lf 7449960527) (lf 7449960527)) (lf 1116987273641295883))) (node (node (node (lf 73735) (lf 7822230220953321111580) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097868) (lf 1103512760522489876) (lf 15034097868) (lf 15034097868)) (node (lf 3187075) (lf 8781442887394336833544) (lf 3187075) (lf 3187075))) (node (node (lf 10537312389) (lf 6715389554328785485864) (lf 10537312389) (lf 10537312389)) (node (lf 134152566636692) (lf 8043645209526441345082) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558295504352788506) (lf 1103500666699710496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227961) (lf 7231871356900223533078) (lf 3227961) (lf 3227961))) (node (node (lf 88521223397517) (lf 1008898682219397160) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 112157300392012) (lf 12953575607) (lf 12953575607)) (node (lf 1603336999258325028) (lf 138004279935018) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 7674701315354766327856) (lf 3309935) (lf 3309935))) (node (node (lf 810740302977712260) (lf 981879283881033772) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 138004280197194) (lf 132506789224625) (lf 132506789224625)) (lf 100062269456391))) (node (node (node (lf 80999653353768227677749252) (lf 819740901202378780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564839) (lf 7084387493895012302902) (lf 1564839) (lf 1564839)) (node (lf 48933972369477) (lf 1130511268676403222) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260681) (lf 7969903241739952013320) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 8043591156435308150824) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8486484160886587736122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 7969876230037792391194) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 7822230229749414133804) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 8855473099850629562452) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394310) (lf 134705745100848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424633) (lf 1044943977952362558) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981128999074) (lf 6863008549512073887796) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921925) (lf 1103464381473275916) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439)) (lf 112156897542155)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715371533333206204444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 9150422829054728552500) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 8191029983444245594120) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 9150449837458353291292) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 8043699250522946633782) (lf 16174686377) (lf 16174686377)) (node (lf 16577716375) (lf 1130500273828397082) (lf 16577716375) (lf 16577716375)) (node (lf 3195163) (lf 7969660049559096819724) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 8264979106917989695528) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9150503900445091135552) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 1130512369261789222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440987) (lf 1044931881713664038) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 8043618180232095678508) (lf 3422904355) (lf 3422904355)) (node (lf 6778691653) (lf 1117019159478976612) (lf 6778691653) (lf 6778691653)) (node (lf 1630363545428901930) (lf 1103492972534120516) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 774711497837576203) (lf 8781587038866296668234) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 4630683653) (lf 7822194192156302082076) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103478675661520916) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 1044926382142177288) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1008906379203444790) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1130496975696117792) (lf 16711950553) (lf 16711950553)) (node (lf 3326247) (lf 7969876222341210996748) (lf 3326247) (lf 3326247))) (node (node (lf 119859250954395) (lf 918826689671823400) (lf 119859250954395) (lf 119859250954395)) (node (lf 434205) (lf 105560230625344) (lf 434205) (lf 434205)) (node (lf 1013431976446263456) (lf 1130507971483648042) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359079) (lf 7674701312056231444522) (lf 3359079) (lf 3359079))) (node (node (lf 88253503491431971867082756) (lf 8043699245025388494892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270597) (lf 1103472077786349576) (lf 5973270597) (lf 5973270597)) (node (lf 16108085478) (lf 1130522267014070342) (lf 16108085478) (lf 16108085478)) (lf 864790088797028363))) (node (node (node (lf 1122313) (lf 8486313007608072929308) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 1008905279691817012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1130491477466808342) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 1044939576281907208) (lf 3260675) (lf 3260675))) (node (node (lf 14295408773) (lf 8043555127638289121320) (lf 14295408773) (lf 14295408773)) (node (lf 3691307031) (lf 864793390150582330) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066907) (lf 138004279853088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 7674638250666331865110) (lf 3277119) (lf 3277119))) (node (node (lf 121506840682637) (lf 92366091092008) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 9150666036628746534988) (lf 532543) (lf 532543)) (node (lf 61029808365639) (lf 1103489672657010736) (lf 61029808365639) (lf 61029808365639)) (node (lf 3441009) (lf 7969876242132420296752) (lf 3441009) (lf 3441009))) (node (node (lf 56628540153895) (lf 8486511174787770613804) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 1103496267042521096) (lf 58829979607107) (lf 58829979607107)) (node (lf 1085498367650955440) (lf 1103503968455868496) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 918836583665713159))) (node (node (node (lf 112710479093893) (lf 7527109337371195686940) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1130514567211335702) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 8191327221019652587528) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 8855247895680004816936) (lf 10805764245) (lf 10805764245)) (node (lf 4362526761) (lf 1008908577824047162) (lf 4362526761) (lf 4362526761)) (node (lf 14832738461) (lf 1103496268921569316) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 7231979448788838760480) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 8486313016404165951532) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 9150666041026793046100) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 1103489673596534846) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 8781587032269226901566) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 8043600170231632674868) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 1103469879031496716) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056419) (lf 5534653800828964536328) (lf 2056419) (lf 2056419)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 155653) (lf 1117015860944044043) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8855256909476329340980) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 1130494775330652172) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 7969624018563054534664) (lf 1728691) (lf 1728691))) (node (node (lf 112161729912964) (lf 837755299711893532) (lf 112161729912964) (lf 112161729912964)) (node (lf 62126769446953) (lf 9150422830154240180278) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 1103503964563554326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 14563860617) (lf 7822239234749645635624) (lf 14563860617) (lf 14563860617)) (node (lf 8120606761) (lf 9150620990736868098106) (lf 8120606761) (lf 8120606761)) (node (lf 6510338079) (lf 1103512761596231716) (lf 6510338079) (lf 6510338079)) (node (lf 3457357) (lf 7231871364596804927524) (lf 3457357) (lf 3457357))) (node (node (lf 87046201075363972919820304) (lf 7084369473998944649260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 8855473103149164445786) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803241) (lf 1103496270666399806) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408255) (lf 7969903274725300846660) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 8043537106642709839900) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 864790091213045812) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 1103503963892465676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023607) (lf 6125057697579801018376) (lf 2023607) (lf 2023607))) (node (node (lf 5435957257) (lf 9150503880653881835548) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607913) (lf 8265096208204882935862) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108004269683425430) (lf 1130514567479771162) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211553) (lf 1044925282898968588) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 9150422822457658785832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 954868681233039424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212065) (lf 1103500667102363686) (lf 123710025212065) (lf 123710025212065)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 8855274919476792344620) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366530) (lf 9150666050922397696102) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957301805228) (lf 1103503967650562116) (lf 131957301805228) (lf 131957301805228)) (lf 1080956277062172683))) (node (node (node (lf 13221568645) (lf 774704904928591900) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8486457135990288580660) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1130514567077117972) (lf 6510223437) (lf 6510223437)) (node (lf 137455329968348) (lf 7969759126551875895304) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7748434236364146507923) (lf 1080949679992897564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434197) (lf 1035927976967716918) (lf 434197) (lf 434197)) (node (lf 16711950553) (lf 1103489671583268896) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 1044926382947483668) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 954855487093506088) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592287) (lf 1116998268758081600) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 1130514568553513002) (lf 6778806339) (lf 6778806339)) (node (lf 3391851) (lf 1044942877098541098) (lf 3391851) (lf 3391851))) (node (node (lf 99517413531813) (lf 8486457131592242069548) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 1130496974085505032) (lf 5973352517) (lf 5973352517)) (node (lf 202317723467824) (lf 1130534361642156102) (lf 202317723467824) (lf 202317723467824)) (lf 98963160465415))) (node (node (node (lf 106507) (lf 7084369465202851627036) (lf 106507) (lf 106507)) (node (lf 1450155) (lf 1080962874132430900) (lf 1450155) (lf 1450155)) (node (lf 14295916691) (lf 1103475377260806166) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7969876220142187741192) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 8855211866882985787432) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 9150503897146556252218) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1103475378200330276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260743) (lf 7969876227838769135638) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489035404) (lf 1080956277062713384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 532529) (lf 1008922871877861460) (lf 532529) (lf 532529)) (node (lf 128108608643271) (lf 1130514568956166192) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391859) (lf 1071984266475061296) (lf 3391859) (lf 3391859))) (node (node (lf 100616656707747) (lf 1116987273641754668) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410282221763) (lf 1130525561388253192) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1103503968992739416) (lf 679987) (lf 679987)) (lf 1008911876090232839)))) (node (node (node (node (lf 548871) (lf 126450951569415) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 7822257255745224917044) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 1130500272888872972) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 5682272789415183171592) (lf 2007221) (lf 2007221))) (node (node (lf 139271) (lf 7822284264148849655836) (lf 139271) (lf 139271)) (node (lf 11216124826914660876304) (lf 8265006136212335362102) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14967054535) (lf 1130534358420930582) (lf 14967054535) (lf 14967054535)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 14563942537) (lf 819747498272145448) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 7822338327135587500096) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1103478676869480486) (lf 15101321435) (lf 15101321435)) (node (lf 3375445) (lf 1044942876695887908) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454621) (lf 819749696892747820) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 1080987063388242016) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093864) (lf 1130525565012131902) (lf 136355080093864) (lf 136355080093864)) (node (lf 918820090991050759) (lf 1044953873959813188) (lf 918820090991050759) (lf 918820090991050759)))) (node (node (node (lf 872488965) (lf 8855193845887406506012) (lf 872488965) (lf 872488965)) (node (lf 10994520700901422022666) (lf 9150449850652492824628) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436465223) (lf 1130534357749841932) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456473) (lf 6494001586253917896712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1204243) (lf 9150539909450900865052) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1130525562596212762) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 7231889365801174908940) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 8265006128515753967656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483381) (lf 981890278594658368) (lf 483381) (lf 483381)) (node (lf 123709890961617) (lf 134705745018918) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490145) (lf 8781559997477323096102) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 8043645201829859950636) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 1103463281693196296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211047) (lf 1103512763743715396) (lf 7584211047) (lf 7584211047)) (lf 981879282806915079))) (node (node (node (lf 11074183301) (lf 6862999529118679597084) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 8265123228703135580212) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298487312) (lf 1130525562193559572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210014640652350) (lf 7674638242969750470664) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12147925139) (lf 1116978477548781596) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 9150666024534118629430) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275530) (lf 1130514567882424352) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 6125012669280108625942) (lf 3260721) (lf 3260721))) (node (node (lf 2214830101) (lf 981877084857778216) (lf 2214830101) (lf 2214830101)) (node (lf 11732417495893935570974) (lf 1008918473428697164) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (node (lf 3162479) (lf 1044953872214982698) (lf 3162479) (lf 3162479))) (node (node (lf 6641602578041397330052) (lf 8265123224305089069100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1477229061658427460) (lf 1130507969201946632) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507057856721) (lf 1130522267282505802) (lf 132507057856721) (lf 132507057856721)) (lf 837769590141796359))) (node (node (node (lf 1155085) (lf 8264961085922410414108) (lf 1155085) (lf 1155085)) (node (lf 1400999) (lf 1080962874132480052) (lf 1400999) (lf 1400999)) (node (lf 14698569923) (lf 1103486372377247766) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7969885227341442498568) (lf 3178761) (lf 3178761))) (node (node (lf 1252030384766599174) (lf 7084360464600666636328) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1107989974220161174) (lf 9150539925943575281722) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197)) (node (lf 3424585) (lf 1044953870872805398) (lf 3424585) (lf 3424585))) (node (node (lf 6375612447) (lf 6862999537914772619308) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1080980466318475348) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608413863) (lf 1130522265537675312) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 1044942878440718398) (lf 3252619) (lf 3252619))) (node (node (lf 15503515811) (lf 1080958476085968940) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 1130534357481406472) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007267) (lf 1130534362850115672) (lf 2007267) (lf 2007267)) (lf 1116998268757737479)))) (node (node (node (node (lf 286739) (lf 1117024657037197323) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 8486340042399976734772) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 1103490769752735756) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7453160220494521352200) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 8486367050803601473564) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 8855301946572114755638) (lf 12953460909) (lf 12953460909)) (node (lf 14564253847) (lf 1130494776270176282) (lf 14564253847) (lf 14564253847)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079))) (node (node (lf 118757323341960) (lf 7527109343968265453608) (lf 118757323341960) (lf 118757323341960)) (node (lf 3959775259) (lf 8486421113790339317824) (lf 3959775259) (lf 3959775259)) (node (lf 53332690018337) (lf 1103489671985922086) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 7231916401692590342182) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 5704884293) (lf 9150666047623862812768) (lf 5704884293) (lf 5704884293)) (node (lf 58830516477995) (lf 1130534361105285182) (lf 58830516477995) (lf 58830516477995)) (node (lf 85769020735499) (lf 1044953874094030918) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1409392645) (lf 6862963500321660567580) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 918833286741590068) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 136905574121688) (lf 7674593206973476683784) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3422773267) (lf 8855419025868775440412) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 8855419040162426601526) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 1130493677161185312) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 7231979437793722482700) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 9150449844055423057960) (lf 120409073868947) (lf 120409073868947)) (node (lf 532525) (lf 1008911876358930496) (lf 532525) (lf 532525)) (node (lf 1013431976714764496) (lf 1103478677137915946) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424613) (lf 1044953871946547238) (lf 3424613) (lf 3424613))) (node (node (lf 55528357437477) (lf 864785693569187884) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 1130488177992351752) (lf 15503777987) (lf 15503777987)) (node (lf 7449927759) (lf 1103496271203270726) (lf 7449927759) (lf 7449927759)) (lf 819754091852234759))) (node (node (node (lf 188423) (lf 8043591149838238384156) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 9150566944242804670516) (lf 130303739125901) (lf 130303739125901)) (node (lf 16107839692) (lf 1130534358286712852) (lf 16107839692) (lf 16107839692)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139))) (node (node (lf 12147990677) (lf 6862963506918730334248) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 1130522264463933472) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277113) (lf 7674593214670058078230) (lf 3277113) (lf 3277113))) (node (node (lf 86322065875085) (lf 1008898682622050344) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 1080976068271964236) (lf 12819325111) (lf 12819325111)) (node (lf 1603336999258325028) (lf 1130534359763107882) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342703) (lf 1044939578966261808) (lf 3342703) (lf 3342703))) (node (node (lf 810742502000967812) (lf 8855419034664868462636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081294923) (lf 1130512367248523272) (lf 50033081294923) (lf 50033081294923)) (node (lf 1085498367919587536) (lf 1130534361910591562) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 100062269456395))) (node (node (node (lf 81000833945388945089052676) (lf 8855256896282189807644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958055) (lf 7527109351664846848054) (lf 1958055) (lf 1958055)) (node (lf 48933972254741) (lf 1103490770423824406) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 1044946173351772168) (lf 3293449) (lf 3293449))) (node (node (lf 1237139) (lf 8264952085320225423400) (lf 1237139) (lf 1237139)) (node (lf 4362526773) (lf 981886980462428218) (lf 4362526773) (lf 4362526773)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 1044949473094664218) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 8043591158634331406380) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 9150621005030519259220) (lf 12953452704) (lf 12953452704)) (node (lf 9076870068535266394278) (lf 138004279984176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3449251) (lf 8781541996272953114686) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 7084369478396991160372) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1130485979237498892) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 134706148212846) (lf 2023651) (lf 2023651)) (lf 112157300195339)))) (node (node (node (node (lf 1204357) (lf 6862945485923151052828) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 7527136372163099492404) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 1103496267310956556) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 6125012661583527231496) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 8265060165114212745244) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 918834386253217846) (lf 16174817457) (lf 16174817457)) (node (lf 16577519767) (lf 1130507970409906202) (lf 16577519767) (lf 16577519767)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 837761896379007016) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8043735284817523802176) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 1103492970520854566) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 8781442903887011250214) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 8264979109117012951084) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 131948912394340) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 1103496271069052996) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 819747494782369803) (lf 8191327260602071187536) (lf 819747494782369803) (lf 819747494782369803)))) (node (node (node (lf 4630814725) (lf 8043555121041219354652) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130500273425743892) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 8781397851398063046664) (lf 2056413) (lf 2056413))) (node (node (lf 14161191059) (lf 1008892085552283676) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 1843417) (lf 1103478676466827296) (lf 1843417) (lf 1843417)) (node (lf 3162411) (lf 1044942875085275148) (lf 3162411) (lf 3162411))) (node (node (lf 981886983818403986) (lf 8855355982071061905448) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 368669) (lf 1080969471202197568) (lf 368669) (lf 368669)) (node (lf 1013430876934635680) (lf 1103489672254357546) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408231) (lf 1044939578563608618) (lf 3408231) (lf 3408231))) (node (node (lf 88255274378863047984037892) (lf 918828889097732140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 1130493675550572552) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 1130525565549002822) (lf 1974385) (lf 1974385)) (lf 918833285130780679))) (node (node (node (lf 2751602697) (lf 810733701947621404) (lf 2751602697) (lf 2751602697)) (node (lf 1062946280693907620) (lf 8855446060660679245876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1103472078725873686) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 8781505937789120135176) (lf 3285391) (lf 3285391))) (node (node (lf 14295670933) (lf 8264916056523206393896) (lf 14295670933) (lf 14295670933)) (node (lf 7986405399) (lf 8855301948771138011194) (lf 7986405399) (lf 7986405399)) (node (lf 122610245001371) (lf 1103512761327796256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309887) (lf 1044939577221431318) (lf 3309887) (lf 3309887))) (node (node (lf 720662262378037388) (lf 1080956277062664232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592305) (lf 981901274113589332) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 1130511270421233712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 7674737344151785357360) (lf 3457393) (lf 3457393))) (node (node (lf 10846928731713944436742) (lf 1008900881645305900) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99739700883462732043010058) (lf 1130517864806744072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085497268139327664) (lf 1130525566220091472) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 981886979388424199))) (node (node (node (lf 112711552835717) (lf 7822257242551085383708) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 837769592960401462) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522401300) (lf 1103496267982045206) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293453) (lf 1044953869933281288) (lf 3293453) (lf 3293453))) (node (node (lf 10134659209) (lf 9150395800859894513704) (lf 10134659209) (lf 10134659209)) (node (lf 8120705079) (lf 9150593969139103825978) (lf 8120705079) (lf 8120705079)) (node (lf 8265136760400524181660) (lf 1103500666968145956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342667) (lf 7305766425083811184672) (lf 3342667) (lf 3342667))) (node (node (lf 53328528793629) (lf 810742498040643628) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 1008926170412744794) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1130511271360757822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 1071984267414585406) (lf 3219847) (lf 3219847))) (node (node (lf 3288670247) (lf 8264961099116549947444) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 1130491476795719692) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403)) (lf 119853881704455))))) (node (node (node (node (node (lf 286725) (lf 131948912345095) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 9150404814656219037748) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 1103475376589717516) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224480056518695862450) (lf 5534689829625983565832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112161730035853) (lf 8855274910680699322396) (lf 112161730035853) (lf 112161730035853)) (node (lf 62126769446929) (lf 7527136373262611120182) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 1130525562327777302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 5903624713299868942348) (lf 3293455) (lf 3293455))) (node (node (lf 10805747849) (lf 8043600163634562908200) (lf 10805747849) (lf 10805747849)) (node (lf 8120705065) (lf 1080966172667363386) (lf 8120705065) (lf 8120705065)) (node (lf 6376087631) (lf 1130534359360454692) (lf 6376087631) (lf 6376087631)) (node (lf 3490125) (lf 1044926384021225508) (lf 3490125) (lf 3490125))) (node (node (lf 10625756967207516225552) (lf 7822239236948668891180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1080983764853407834) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880550) (lf 1130517868430622782) (lf 136355549880550) (lf 136355549880550)) (node (lf 3441023) (lf 1044946177378304068) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597603) (lf 8264898035527627112476) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8486367063997741006900) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 8265096193911231774748) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863656) (lf 954863183272247350) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108007568620961942) (lf 1130517866014703642) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244321) (lf 7231871351402665394188) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 7527136365566029725736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998013082) (lf 8855392024062220468288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 1130522264866586662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408225) (lf 7969876236634862157862) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1117024657037197418) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 1130525565414785092) (lf 1957999) (lf 1957999)) (lf 1116985074618007563))) (node (node (node (lf 10000375941) (lf 8855211860285916020764) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 954862084163272756) (lf 3020251149) (lf 3020251149)) (node (lf 7583965261) (lf 1103496267847827476) (lf 7583965261) (lf 7583965261)) (node (lf 7986864223) (lf 1044928581165465608) (lf 7986864223) (lf 7986864223))) (node (node (lf 1220629) (lf 1116978477548732444) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 9150620988537844842550) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 1130511269347491872) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 7231979442191768993812) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 9150539916047970631720) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 9150666030031676768320) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806307) (lf 1103496269324222506) (lf 6778806307) (lf 6778806307)) (node (lf 3441003) (lf 7674737340853250474026) (lf 3441003) (lf 3441003))) (node (node (lf 95119098552453) (lf 954857686116761644) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 1103478674856214536) (lf 5436383241) (lf 5436383241)) (node (lf 132507192107241) (lf 1103496271471706186) (lf 132507192107241) (lf 132507192107241)) (lf 98963160465419))) (node (node (node (lf 221195) (lf 7527091322972686172188) (lf 221195) (lf 221195)) (node (lf 1450151) (lf 1116991671688265780) (lf 1450151) (lf 1450151)) (node (lf 1794259) (lf 1130496975025029142) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 8191237149027105013768) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 9150359772062875484200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 8265096210403906191418) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130496975964553252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293511) (lf 7674737329858134196246) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 1116985074618548264) (lf 2214846491) (lf 2214846491)) (node (lf 532513) (lf 8855446078252865290324) (lf 532513) (lf 532513)) (node (lf 131407277777095) (lf 1103496269726875696) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424627) (lf 7305793463174249873470) (lf 3424627) (lf 3424627))) (node (node (lf 12282306727) (lf 1035922479409578028) (lf 12282306727) (lf 12282306727)) (node (lf 119860459299010) (lf 134705744773128) (lf 119860459299010) (lf 119860459299010)) (node (lf 1666396739890462770) (lf 134705745428568) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008911876090232843)))) (node (node (node (node (lf 155659) (lf 131948912394247) (lf 155659) (lf 155659)) (node (lf 128104447402149) (lf 8043618184630142189620) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 1103486371706159116) (lf 130305886871693) (lf 130305886871693)) (node (lf 991351) (lf 6272568599774962565128) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 8043645193033766928412) (lf 253969) (lf 253969)) (node (lf 11216124835161333661712) (lf 864791190724673590) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16577716441) (lf 1103469879971020826) (lf 16577716441) (lf 16577716441)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 87970997764232) (lf 8855256902879259574312) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228341803) (lf 8043699256020504772672) (lf 4228341803) (lf 4228341803)) (node (lf 15034212570) (lf 1130500274633703462) (lf 15034212570) (lf 15034212570)) (node (lf 3391829) (lf 1044949473765752868) (lf 3391829) (lf 3391829))) (node (node (lf 15101075617) (lf 8486322023603420708908) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 1117015860944076896) (lf 15235375299) (lf 15235375299)) (node (lf 1117024664621465768) (lf 134705745215550) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 918820090991050763) (lf 1071984267817238596) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1409359877) (lf 9150341751067296202780) (lf 1409359877) (lf 1409359877)) (node (lf 10994736873683535806474) (lf 7822338320538517733428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6376005711) (lf 1130485979774369812) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521933528) (lf 7231871349203642138632) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1543675923) (lf 981870487385358364) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 981884781036519478) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 138004279803930) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 7674611223571009454092) (lf 3227941) (lf 3227941))) (node (node (lf 102814874558611) (lf 864783494143279144) (lf 102814874558611) (lf 102814874558611)) (node (lf 483373) (lf 981890278997311552) (lf 483373) (lf 483373)) (node (lf 123709890961569) (lf 138004279902246) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 7969930279830390702118) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 8265006130714777223212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366468) (lf 1130484879457419272) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584211023) (lf 1130534361507938372) (lf 7584211023) (lf 7584211023)) (lf 94564711235595))) (node (node (node (lf 13221666949) (lf 7084360458003596869660) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 981883681524891700) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 134705744871444) (lf 132506252353741) (lf 132506252353741)) (node (lf 210014640521278) (lf 7969786148149640167432) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14295408787) (lf 9150666010240467468316) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751380) (lf 7527136375461634375738) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224275482) (lf 1103496268653133856) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 1044923084546768918) (lf 3309873) (lf 3309873))) (node (node (lf 2214830093) (lf 8855419032465845207080) (lf 2214830093) (lf 2214830093)) (node (lf 106115691405495) (lf 9150593979034708475980) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542276) (lf 1130525563669954602) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244399) (lf 7231979457584931782704) (lf 3244399) (lf 3244399))) (node (node (lf 810742502202319010) (lf 981879283478380588) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229061658427400) (lf 1103489669972656136) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132507057856689) (lf 1130525565817438282) (lf 132507057856689) (lf 132507057856689)) (lf 864791188308672523))) (node (node (node (lf 24740152582149) (lf 819740900799725596) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564843) (lf 1116991671688314932) (lf 1564843) (lf 1564843)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 1044943974328483848) (lf 3211529) (lf 3211529))) (node (node (lf 1252030385236402182) (lf 7527082322370501181480) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1107986125593821334) (lf 8265123232001670463546) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853149) (lf 1130507971080994852) (lf 14832853149) (lf 14832853149)) (node (lf 3457353) (lf 6494001596149522546714) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 7084360466799689891884) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 1117009263874310228) (lf 12953567408) (lf 12953567408)) (node (lf 127008828350631) (lf 1103503966308384816) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375481) (lf 8781532989073698357310) (lf 3375481) (lf 3375481))) (node (node (lf 127005875298467) (lf 1116987273641803820) (lf 127005875298467) (lf 127005875298467)) (node (lf 14631395522) (lf 1103463281961631756) (lf 14631395522) (lf 14631395522)) (node (lf 2007251) (lf 134705745477726) (lf 2007251) (lf 2007251)) (lf 1116998268757737483)))) (node (node (node (node (lf 548883) (lf 6346436651858344083484) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 837768493851426868) (lf 97318121808009) (lf 97318121808009)) (node (lf 121510062301325) (lf 1130512367516958732) (lf 121510062301325) (lf 121510062301325)) (node (lf 974903) (lf 7674521149379438624776) (lf 974903) (lf 974903))) (node (node (lf 9961593097067841011718) (lf 864776897476165660) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16174686381) (lf 9150449851752004452406) (lf 16174686381) (lf 16174686381)) (node (lf 16577716423) (lf 1130496975293464602) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))) (node (node (lf 118757994446984) (lf 7822257249148155150376) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638576115755) (lf 918839884214009920) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332689952801) (lf 1130511269750145062) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359067) (lf 7453277330577507614758) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 7084387488397454164012) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 126450951569508) (lf 6778626117) (lf 6778626117)) (node (lf 1630363545429098570) (lf 1103490773510832196) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1116978477548142603) (lf 1071984267951456326) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 2483134469) (lf 7084324429206577840156) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8486421107193269551156) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 7969741112153366380552) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 9150566931048665137180) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 9150566945342316298294) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 1103473178908606496) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 7674701295563557027852) (lf 3260711) (lf 3260711))) (node (node (lf 102265051635858) (lf 7822338313941447966760) (lf 102265051635858) (lf 102265051635858)) (node (lf 532509) (lf 9150593972437638709312) (lf 532509) (lf 532509)) (node (lf 1013431976714764448) (lf 1130500274902138922) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457381) (lf 1071984265803972646) (lf 3457381) (lf 3457381))) (node (node (lf 55528894308389) (lf 8855301941074556616748) (lf 55528894308389) (lf 55528894308389)) (node (lf 15436669122) (lf 1103469878763061256) (lf 15436669122) (lf 15436669122)) (node (lf 13503521126143666995278) (lf 1130517868967493702) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 8264952078723155656732) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1008905279289163828) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430988) (lf 1130488178931875862) (lf 131956429430988) (lf 131956429430988)) (node (lf 3219847) (lf 7305766411889671651336) (lf 3219847) (lf 3219847))) (node (node (lf 14295474325) (lf 7084324435803647606824) (lf 14295474325) (lf 14295474325)) (node (lf 4228309031) (lf 864793389747929146) (lf 4228309031) (lf 4228309031)) (node (lf 122610379350171) (lf 1130525562998865952) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211583) (lf 1044926383081701398) (lf 3211583) (lf 3211583))) (node (node (lf 121506572230805) (lf 8855446054063609479208) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935583414) (lf 1117004865827799116) (lf 105565935583414) (lf 105565935583414)) (node (lf 195719848296484) (lf 1103486374122078256) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375473) (lf 7305793455477668479024) (lf 3375473) (lf 3375473))) (node (node (lf 810742502202318980) (lf 9150566939844758159404) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 1103492968507588616) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919587504) (lf 1103500669920936016) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1116992771199516683))) (node (node (node (lf 81000834017446539126980612) (lf 9150404801462079504412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958079) (lf 7822257256844736544822) (lf 1958079) (lf 1958079)) (node (lf 1531272257522516036) (lf 1130512368188047382) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))) (node (node (lf 1499287) (lf 810740298614734888) (lf 1499287) (lf 1499287)) (node (lf 3691421737) (lf 8855419042361449857082) (lf 3691421737) (lf 3691421737)) (node (lf 14832804045) (lf 1103492970386636836) (lf 14832804045) (lf 14832804045)) (node (lf 3244363) (lf 1044926383752790048) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 8264952087519248678956) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1080980466318524500) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1103512762401538096) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473785) (lf 1044946176975650878) (lf 3473785) (lf 3473785))) (node (node (lf 26940786663461) (lf 7527091336166825705524) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1103466580496564236) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 138004683096174) (lf 2023635) (lf 2023635)) (lf 116555346771979)))) (node (node (node (node (lf 1335429) (lf 7084306414808068325404) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 7822284277342989189172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132676) (lf 1130517865075179532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130743) (lf 6272586614173472079880) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 918820092602056732) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766697) (lf 918834386655871030) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568621060294) (lf 1103489671180615706) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3277083) (lf 1044916486805815308) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 8486340035802906968104) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911211163) (lf 8265096213702441074752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 1130514568285077542) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490139) (lf 7231979452087373643814) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 837764095402262572) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 1117024657037197412) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177933) (lf 1130517868833275972) (lf 16175177933) (lf 16175177933)) (node (lf 864783491727163403) (lf 1044953874765119568) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 9463472261) (lf 8264916049926136627228) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 8043735278220454035508) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 1130507970007253012) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 8855446047466539712540) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 100062672486454) (lf 12550824083) (lf 12550824083)) (node (lf 2040025) (lf 1130500274231050272) (lf 2040025) (lf 2040025)) (node (lf 3195179) (lf 7969903243938975268876) (lf 3195179) (lf 3195179))) (node (node (lf 119859250946194) (lf 9150503887250951602216) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564735) (lf 1116998268758032448) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1130511270018580522) (lf 1859683) (lf 1859683)) (node (lf 3424615) (lf 8781505956480817807402) (lf 3424615) (lf 3424615))) (node (node (lf 95119098552483) (lf 9150503889449974857772) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352519) (lf 1103473177297993736) (lf 5973352519) (lf 5973352519)) (node (lf 62129856716849) (lf 134705745281094) (lf 62129856716849) (lf 62129856716849)) (lf 918833285130780683))) (node (node (node (lf 9740061023700435124228) (lf 8855247889082935050268) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 9150593965840568942644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1745107) (lf 1130493676490096662) (lf 1745107) (lf 1745107)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 774711501595705384) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680295) (lf 9150449853951027707962) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 1130534359092019232) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 1116985074618499112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592305) (lf 9150566961834990714964) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 1103490772168654896) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 8781560002974881234992) (lf 3482023) (lf 3482023))) (node (node (lf 10847144904496058220550) (lf 9150593961442522431532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 134705745363024) (lf 974947) (lf 974947)) (lf 102261695397895))) (node (node (node (lf 112711552966797) (lf 8043618171436002656284) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 8486340043499488362550) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 1130517865746268182) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 8781623031379431981064) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 6863008542915004121128) (lf 14563860629) (lf 14563860629)) (node (lf 8120623145) (lf 1116994970223149114) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7674728328156437577760) (lf 3375437) (lf 3375437))) (node (node (lf 53330676293661) (lf 8855247897879028072492) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 119853881786458) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 1103490773108179006) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663433) (lf 819754094939258932) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 1103472078054785036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 7231754255613330292744) (lf 2056371) (lf 2056371)) (lf 119853881704459))))) (node (node (node (node (node (lf 548869) (lf 131948912345099) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 7084387492795500675124) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 1130496974353940492) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 6124985639985762959368) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453707908) (lf 9150422815860589019164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11215908654132547092496) (lf 7822284278442500816950) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834291348) (lf 134705744887830) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 14563942549) (lf 8264961092519480180776) (lf 14563942549) (lf 14563942549)) (node (lf 1405158271735988264) (lf 1116994970223198266) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6376087583) (lf 1103475378334548006) (lf 6376087583) (lf 6376087583)) (node (lf 3178833) (lf 1044931881579446308) (lf 3178833) (lf 3178833))) (node (node (lf 12953329821) (lf 8043600165833586163756) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 1117012562409242714) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465768) (lf 1103500668712976446) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473791) (lf 7969930296323065118788) (lf 3473791) (lf 3473791)))) (node (node (node (lf 106663500726404) (lf 756690506016423964) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831877675) (lf 864790091615698996) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 134705744805900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147481) (lf 1044925282630533128) (lf 8121147481) (lf 8121147481))) (node (node (lf 5436088337) (lf 954848890023739420) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 1108007568218308758) (lf 1103500666297057306) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277089) (lf 7674593209172499939340) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 7822284270745919422504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126002723126591642) (lf 9150539929242110165056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179297) (lf 1103503965637296166) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440993) (lf 8191237165519779430438) (lf 3440993) (lf 3440993))) (node (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 112163408068740) (lf 1103458883646619656) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856929895) (lf 134705745264708) (lf 62129856929895) (lf 62129856929895)) (lf 810742494416699403))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 8855392017465150701620) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192781) (lf 1130517865612050452) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449862207) (lf 7231916385199915925512) (lf 7449862207) (lf 7449862207))) (node (node (lf 46732801187861) (lf 1035913683316555804) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 1080963973644107830) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 1103490771094913056) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211569) (lf 7674737328758622568468) (lf 3211569) (lf 3211569))) (node (node (lf 1946378261) (lf 981877084455125032) (lf 1946378261) (lf 1946378261)) (node (lf 4228341815) (lf 8486457149184428113996) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 1130517867088445482) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 8781559999676346351658) (lf 3457387) (lf 3457387))) (node (node (lf 99517145063557) (lf 8855392013067104190508) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 1130500272620437512) (lf 5973254153) (lf 5973254153)) (node (lf 132507192074449) (lf 1130517869235929162) (lf 132507192074449) (lf 132507192074449)) (lf 1080962874132037643))) (node (node (node (lf 352267) (lf 7822239228152575868956) (lf 352267) (lf 352267)) (node (lf 1564849) (lf 1035926877456089140) (lf 1564849) (lf 1564849)) (node (lf 1728707) (lf 1103478675795738646) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 1044942874816839688) (lf 3514795) (lf 3514795))) (node (node (lf 1252017190627065862) (lf 6715425583125804515368) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 855784546461073558) (lf 8486457139288823463994) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 1103478676735262756) (lf 15101305051) (lf 15101305051)) (node (lf 3342663) (lf 7674755344256643710998) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 9150666016837537234984) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 9150593983432754987092) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 1130517867491098672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473779) (lf 7453367415764194721854) (lf 3473779) (lf 3473779))) (node (node (lf 15503532199) (lf 8855473077860397006892) (lf 15503532199) (lf 15503532199)) (node (lf 13691871426) (lf 138004279656456) (lf 13691871426) (lf 13691871426)) (node (lf 2023669) (lf 138004280311896) (lf 2023669) (lf 2023669)) (lf 105560230330375)))) (node (node (node (node (lf 286731) (lf 131948912394251) (lf 286731) (lf 286731)) (node (lf 97318121824393) (lf 8264979113515059462196) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301381) (lf 1130507969470382092) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 7231799291609604079624) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 8265006121918684200988) (lf 253963) (lf 253963)) (node (lf 11216124835161333628944) (lf 8486367065097252634678) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14967054487) (lf 1130491477735243802) (lf 14967054487) (lf 14967054487)) (node (lf 3211543) (lf 7010429357724455305228) (lf 3211543) (lf 3211543))) (node (node (lf 972865490509791368) (lf 9150404808059149271080) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228341787) (lf 8265060184905422045248) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 1103486373450989606) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 1071984265669754916) (lf 3424597) (lf 3424597))) (node (node (lf 123158188531868) (lf 819749697295401004) (lf 123158188531868) (lf 123158188531868)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549880488) (lf 138004280098878) (lf 136355549880488) (lf 136355549880488)) (node (lf 954848888546885639) (lf 7969930297422576746566) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 2483101701) (lf 6641602571436743295004) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380184383498) (lf 8043699249423435006004) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449747535) (lf 1130488178797658132) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437736) (lf 7305658325498614562824) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1812111379) (lf 8486484144393913319452) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8486484158687564480566) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 1130534358689366042) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 7674638245168773726220) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 864783494545932328) (lf 120407060603027) (lf 120407060603027)) (node (lf 483357) (lf 8855419045659984740416) (lf 483357) (lf 483357)) (node (lf 123709890896033) (lf 1103512761730449446) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375461) (lf 8191291208715307974694) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 864785693166534700) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 1103492972668338246) (lf 7449960551) (lf 7449960551)) (lf 94565113888779))) (node (node (node (lf 13221798021) (lf 7527082315773431414812) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 981883681927544884) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430988) (lf 138004279754772) (lf 131956429430988) (lf 131956429430988)) (node (lf 210014103650366) (lf 1044931879700398088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516339626131) (lf 6641602578033813061672) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 7822284280641524072506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224209946) (lf 1130517866417356832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178809) (lf 7231862349700968775702) (lf 3178809) (lf 3178809))) (node (node (lf 88521223397525) (lf 9150566937645734903848) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 1035940071327170636) (lf 12953575611) (lf 12953575611)) (node (lf 195719848542244) (lf 134705745051690) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 7305766433879904206896) (lf 3285391) (lf 3285391))) (node (node (lf 774711505958748292) (lf 8486484153190006341676) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229061658411016) (lf 1130511267736879112) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507057660081) (lf 134705745313866) (lf 132507057660081) (lf 132507057660081)) (lf 954863182198259719))) (node (node (node (lf 42334217805837) (lf 8486322014807327686684) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958059) (lf 9150666023434607001652) (lf 1958059) (lf 1958059)) (node (lf 1744981) (lf 1103489670912180246) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 7674755336560062316552) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 7822230227550390878248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 981886980059775034) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3490121) (lf 7674611231267590848538) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 7527082324569524437036) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 1035944469642133588) (lf 12953567392) (lf 12953567392)) (node (lf 131407143297191) (lf 1130525564072607792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249))) (node (node (lf 15503646887) (lf 9150666019036560490540) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 138004280361054) (lf 2007219) (lf 2007219)) (lf 112156897542151)))) (node (node (node (node (lf 548899) (lf 6641584557038233780252) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 8855274923874838855732) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323533) (lf 1103492968776024076) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 7969669054559328321544) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 8855301932278463594524) (lf 1140957193) (lf 1140957193)) (node (lf 12953460905) (lf 7822338321638029361206) (lf 12953460905) (lf 12953460905)) (node (lf 14966907031) (lf 1103478676064174106) (lf 14966907031) (lf 14966907031)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395))) (node (node (lf 118757994430600) (lf 8043618178033072422952) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638576050203) (lf 8855355995265201438784) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 1103490771497566246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391835) (lf 7969786164642314584102) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 5167947781) (lf 1080990361923141732) (lf 5167947781) (lf 5167947781)) (node (lf 1630363545429098538) (lf 1130512371275055172) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774711497837576199) (lf 1044949476315889738) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 102266125508770) (lf 918833287144243252) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1130496974890811412) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 8191102041038283653128) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1008892085149630492) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1008906378800791606) (lf 12282388643) (lf 12282388643)) (node (lf 1777877) (lf 1130494776672829472) (lf 1777877) (lf 1777877)) (node (lf 3309863) (lf 7674728317161321299980) (lf 3309863) (lf 3309863))) (node (node (lf 119857237680274) (lf 8265060171711282511912) (lf 119857237680274) (lf 119857237680274)) (node (lf 434221) (lf 1035933474257403968) (lf 434221) (lf 434221)) (node (lf 1013431976714698912) (lf 1103486373719425066) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506533) (lf 7231979454286396899370) (lf 3506533) (lf 3506533))) (node (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399685) (lf 1130491476527284232) (lf 5436399685) (lf 5436399685)) (node (lf 16175194343) (lf 1103500669249847366) (lf 16175194343) (lf 16175194343)) (lf 864790088797028359))) (node (node (node (lf 581639) (lf 810733701544968220) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 8486511179185817124916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107962577) (lf 1103469879702585366) (lf 16107962577) (lf 16107962577)) (node (lf 3252619) (lf 7674701293364533772296) (lf 3252619) (lf 3252619))) (node (node (lf 12147925125) (lf 7822194198753371848744) (lf 12147925125) (lf 12147925125)) (node (lf 4228309015) (lf 8486367067296275890234) (lf 4228309015) (lf 4228309015)) (node (lf 121510733373595) (lf 134705744969760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244351) (lf 7231916392896497319958) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 9150593959243499175976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1117004865827848268) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 7674728336952530599984) (lf 3408241) (lf 3408241))) (node (node (lf 1368103) (lf 1008900881242652716) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 1085498367919390896) (lf 1130522267685158992) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 864793387331960839))) (node (node (node (lf 95118293049477) (lf 7084387479601361141788) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731369638) (lf 8043618185729653817398) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1531272257522515988) (lf 1103492969447112726) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 1044949471886704648) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 810740299017388072) (lf 12282159251) (lf 12282159251)) (node (lf 8120623157) (lf 9150566947541339553850) (lf 8120623157) (lf 8120623157)) (node (lf 14832803997) (lf 1130514568150859812) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 7305703374689027883040) (lf 3260747) (lf 3260747))) (node (node (lf 6375858207) (lf 810742497637990444) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1117009263874359380) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1130534360165761072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506553) (lf 1044949475510583358) (lf 3506553) (lf 3506553))) (node (node (lf 2751782949) (lf 7822239241346715402292) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1130488178260787212) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603)) (lf 1117009263874179079)))) (node (node (node (node (lf 1597573) (lf 7527028272577902870556) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 8043645206227906461748) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 1103500665357533196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023655) (lf 7674539163777948139528) (lf 2023655) (lf 2023655))) (node (node (lf 2214731785) (lf 918820093004709916) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833321) (lf 8855355989767643299894) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917878626533526) (lf 1130511268944838682) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293467) (lf 8781316788803793485836) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 837761896781660200) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 954868680830386240) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401054597152) (lf 1103496269055787046) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277151) (lf 1044939578295173158) (lf 3277151) (lf 3277151))) (node (node (lf 12013838499) (lf 8486340038001930223660) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1080990361923174502) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 1103500669115629636) (lf 16175177901) (lf 16175177901)) (node (lf 92365687947271) (lf 1044957173300052048) (lf 92365687947271) (lf 92365687947271)))) (node (node (node (lf 10000343173) (lf 774704904525938716) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 8265096207105371308084) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1103489670777962516) (lf 6510223439) (lf 6510223439)) (node (lf 2007261) (lf 7231889363602151653384) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 9150593952646429409308) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1080963973644058678) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1103486373048336416) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 1044949472155140108) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 8265096200508301541416) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 1035933474525855808) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1103490771766001706) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 7305793452179133595690) (lf 3457383) (lf 3457383))) (node (node (lf 99517145063587) (lf 8265096202707324796972) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 1130494775062216712) (lf 5436399625) (lf 5436399625)) (node (lf 202317723713616) (lf 138004280164422) (lf 202317723713616) (lf 202317723713616)) (lf 98962757812231))) (node (node (node (lf 11342520453) (lf 9150395794262824747036) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 1035926877187637300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1103473178237517846) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 8486276985408123666472) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680279) (lf 8043699252721969889338) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675210) (lf 1103473179177041956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211591) (lf 7453367393773962166294) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084556) (lf 8855473075661373751336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 1008922871475208276) (lf 4362592289) (lf 4362592289)) (node (lf 13208400242012121219110) (lf 1130512369932877872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506545) (lf 7969930285327948841008) (lf 3506545) (lf 3506545))) (node (node (lf 10847144912192706764806) (lf 1035922479141126188) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99740291233317385855918090) (lf 1130522262853320712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1103512764549021776) (lf 974931) (lf 974931)) (lf 102261695397899))) (node (node (node (lf 94568470126724) (lf 8264979100320919928860) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446957) (lf 837769593363054646) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 1103500666028621846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 1071984263790706696) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 7084369471799921393704) (lf 10805764233) (lf 10805764233)) (node (lf 4362510377) (lf 1035930175990972474) (lf 4362510377) (lf 4362510377)) (node (lf 6510338139) (lf 1130525563267301412) (lf 6510338139) (lf 6510338139)) (node (lf 3391821) (lf 7674737335355692335136) (lf 3391821) (lf 3391821))) (node (node (lf 10625612834976808796176) (lf 9150395803058917769260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1117012562409193562) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 1130512370872401982) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359103) (lf 7969885260326791331908) (lf 3359103) (lf 3359103))) (node (node (lf 2751782921) (lf 8486322028001467220020) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 1130493675819008012) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 7453115184498247565320) (lf 1859795) (lf 1859795)) (lf 1117012562409111563))))))
set_option maxRecDepth 524288 in
private def p41693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c46bb506389fa0234045826d1aa6019c31a85fb0be2038c334909101ca1a3c32a869920c60492848c2d904e234c2843c379024a0f6c34e874f0ded420e052908aa07b337481e826d1aa641f484182e51a62065c1698cdd2096421c846908f84ce35da846c05503f60d9c0ed817f0d5e1de4350508b82fe422604a90430d41421e8418cdd0c76026404f8c2b17d600f4829807f210b03ec0ae5083a0fa17f42f8905ea10300f4030503d827e41fc81e8caea0ff18dc31a8138a0fb18dc82b8354a0f702c483cc0950d0241de32b869101cd41ce072906f83b640fe349874f0d691eae072805d0d1a1a8e3bc866a8ac305fc06486a30ef61a22047c08f04e2099c69881fb1aed023e31b808f06aa03d4047863720dd023e1ab826d1aa618d42b087ab011e019c83982671aee410481f8de119ba3f046f8903920e2411a83ac3ef07b541ce64586350ac209c41a88d3105b2261a2b0c26d0ac2354a837c271206a0d52836c7810ec1418605290468ac315841ab808f0c6a019c8308df104e2099c6988d7700aa41b2830c0670ac20d5c830808f20dd41c605080ff17d541be81c863504e2099c8298d311aee32bc02a90470992410404d906f1ba5417620383e88ac3418404785610c6e18d419e835505a60b94133826d1a62414c6bb8d5300aa065c0ed8caf00ce1abc35886b30ca2195432b86c50d7a1a04116854120ba37c481c84c9012a374c054809b20df0fa46f084071855417669880550c6a17e42f884fd092e15ec837836720ba337404a8fc101523782837c0551362410414490678c264002830c08f191641841368d5320ce19a605580b10cd141868308df11916014c047863506ae099c1368d771aa6019c836d03f20823374835cfc11bc141a602980e4a0c3322c029808f0c6e18d481c906100d21324657813d04da02ac6a9906706ae18d431b8139011e099c6bb903f208e337404d81511855419e029863706aa0b4c13880ef1a621a540cb81db20cb197c35b506189fa18d42fd85f120c1418e26490619ba63fc4253505f84e20bb282ed03907ae193c82dc59520b31e0c3a1c77d0e85415e1338372a0ab1adc04a865f0d09414e31b863520911a2e31a81d583121432048cfc11be1023e048904b19ba023c657816d1916158407c81f30bfa17a434582cd039b073400e81d48d1718dc31a85fd0bd2341416781b512e604844b5408fa0963374047808d0ac218dc31a8139027a053c09f8151003600840558c53185600cc03886790cae1a2c04881f3039e34140da80c8a09718dc31a816502ce412a828c19703b5413e6f88fc1091e125c6f08deb077a370a818d04d2061024604886370c6a09c4133826d209a34c46bb8d531be2065c286904f06aa0b4c0ed86b50cb61a4c8288caf027a02ac05e80eb191541460b680f51915413e047808d0c6a0d5c8278287195e1b140b2865119ba1aec0c5822b0242046c41d504f8c6e18d409c813d031602f466e81671915413631b863502ea05c4825cc8b195e412605e813ca08f0a1c822c0950d8a410e3bc867ca08318d405482870d8a194433e8095085210ac3ad503f8c6e18d405282870d8a1b2c328865b0cfa1a9c04a90391be214342878183027e40f409c8caea07b04fc0a0814318a630ac81dc04500fd40e631a843708661d6e6e18ff11ba51996332875aa06f18343258faf9f5e18a2819c04300c119a68178cae8cc71dfc3c286690cc61d5439e85c103f6157a817c6370c6a04f22b0d02f2066158481ac5fd0be20bb2819c0f5205d15866fa902f2066278c19e860d0c961dfc334876d206a1e14331873d03ae0b9481b83af0ad615844ef50378bf617c425150358c1a12a43145033a066130c2f885e90c6140be81790338c6a27344eb84ff206314346f8502f8c6e0d541338fff831a0dca0d3c4b108923ffa0d2c1a5034e1812816c4c12011199e3338776a057182432150298546407a813c0f505d940963078628a0471834326502181a64076305901ca03f05e41b9501d855a0b32316c6070c59406e3068628a03312f431850178c2a193280ac5190e1a1df439250138c12117425b84f701aa1202808c609055e036c166500f89d6190a806c61b201712f4804c6070c611d963b285e48e1f1dcc38750078c0e15f430c862ea00b1c2c38ac7810e29400e38a87810ed918b62be862ca00319242df877f0f021d527ffc6291ffb14647fdc7710ee61c9a7fcc01b00460e927fbc19f033a0c9a7fac32304da0c9a7f9c38507c93fc61c283ec9fdf182c1654fed85163fae3578fe98ef21b12193c637064d3f9e1de8e6c9fcb1d3c3494fe3855e0b2a7f0c19f0342181224fc61f076a127a7efc4f108453f762f985ff09413f6e214844a9fb313fc28e4fd7898a3f047e34fd589e2109a7e9c5a10c8518ce30386329fa314a422b4fcf842a01827e6c21900c13f2e06581c1004d129625285f5093d14be29786429f9314843214fc797ae13245f14fc58942127c30f8fc29f7f0dfc7df4fc386fa0ed27e0c5290a193efe20083e49f7b16847ddc5fb0bda3ee627c86429f6f1dbc398c77d0e613ed62fd85ed0b423ece27886429f630f542684faf8eda3eb63c0877e912f225c19483351109225e44b832f15b53eae19a833b13693ea644b833310893e9e2308463004d3e9617d830512193e8e22284491699) (q (ReplayFast.packedGroup 6 0x358c2c884c9045a0f7c11c90eb87de020a82ec63520b942ae85586b4a1c709c4686898d04da34d40cb8c6913d6023402a81f321c20b6484c81db19321ad405890aaa1c318dc2fe85f105da0dcc1aa503586f60ec24f5c98d04e2343404790ed04da34d44f5903521d527ae0cb90df00aa07cc31a9053193227ac0ee85570ab6357c7f890e11ac602542c8867f0caa1bcc24b8d6f09920f841ba83b493d7414c64c90df00aa18d435986570d020254871817113d632f2876c06721c943ae63490df00aa07cc04a86810cae1acc16c90e980aa4144872c26d1a6940d6871909d1377426465e498d811e437c1388d0d00aa18dc31a8c0b04da018c69a903506aa26344dd809521c632f48728c69213a05d483f8d6f21cf062c28650e58c6a414c64c817113d735bc7e089eb1acd438e0b281671932414c63450e1a0a632640b890d9892e35ba4ddc19700c601540f986350cfa19fc34086510caa195c33586bd0d6607742ad8d731abe3fc46b18591045a090c6748219178e00ac02e498da06a18dc1aa868b04da34d460582711a1a023c04c809d012e32f46b38bc721b2263410c8d72931b302c67482431376357c2ad898d05b2436e07f8c689377302c31d86390c6a3fc47e18d631ab610942c883f5137543662fc85f10ae615fc0c68456a06b09c404790d91ace34341368d35032e07cc02a82d303b61acc32b86811816018c86f85fd0be240d404a8099197a436c17650df8c6a10d421c90dd9ac63fc46af50db9816018c31a8fc11ade10ec04a809701fe2f1a81ac635206a414c64c817102ca35bc7e08cbca1b334341368d35032e07cc02a82d303b61acc32b86811816018c04e842f012a40d48298c9902e205946b78cbd13d718d42868527092e35ac1de8d5e93cf279c2d789eaa1af014c86ac02b012e410a004c067047e026c00450d39fe236ea82fc05320bd434605580b1205e3252867c0950d02195c34890cd80a603b2865cca11fe2328a864c0530142081c04a867d0d02194432b866b0d22431e02e800301c943160208fcca15342a404a50c380820182860c071050e42fe33b90bd8ef61b1a85dc18720fd42e60ba9068a16342c404a50b78ed61a4285ac0a506ce411a859c367199142c634890af8ed61a02856c5fb0be2129a855cfe501c942a6342828d0d9b197c36650a7841a32b2852d0a5195605d462a50a582da05c464240098c6a0a1c82386c50012014c02b865118ca31d435d8ff1045a164463c50a380ca019c64a50a1815202845ed509f8b5e25e284ecc9902da31a284bcc9502da319281dc1572075424e02982c5060e039484686cea11f1bcc1ee508d8ef21a3283dc05320f5421e029802f013e410e02e8095208619aa82fc0950d02195c34880ee8d3b1d3c34e504f830e01fa825c18706e5410631b82270b5e247281ec8e10b5e237a818c7550b810b967f58286811f423c172808f0c7209e4136825a8d47015431b8095208e1a041ab865706aa1acc16981da85cb09c41728beb1a621a8c66e904f20f91a8e81e808f04aa35dc1728beb014209446a98d31032e01548258067047218dc31a86a306aa0d5c0c6903101211a8e69880550bfa17c416982ed03b6424c334c6a30d5d024631a9041208e378481c809085cb40f404782511aa634c40cb904b05ca04fc83f8caf20be015407f8c8b0cd20b640b69072a0bf0b9409f907f195e17f42f88cdd20fa050417680fb18a5412e81e808f04aa35dc82581fb1a61412e81e808f04aa35dc103908717d50b9681e808f04aa35dc8468beb040e40f48258cdd213232bc84b82d3211a2fac028808f04a2354c82f86510d1a1abc8288d3105ca322c334909b82da039282fd097207a023c12a8d77211a2fac050904b19ba17f42f8866b2126417a84cc15120fd425e81e808f04aa35dc8468beb014201448258cdd04a2354c11c863706aa0d5c1388d31040e065c14386c50d92194432b86af0cde076c16c909319154256016805ca127014407c805d005a314a846d04b19ba18dc31a85fb0be242341aa80ff02160634848c50d094142368258cdd210e17f42f880ff05d9421e81e9071808e41ae1058060a09740f404782551aee09446a9904b014a09c4698819720d60b4c846506b82f241f2827d03d011e09546bb81fd04a2354c0cb8055014a08e4827506386ce0a1a827c36705a60a1c7f581daa09b1de4357503d811e1bde133868b8c7204a6136825c811f09b46a9903d04ce35dc047823f185608ec682804700fe0544657813f011e09b46a9903d04ce35dc11f8c2b04763414023807f02ae314c04180670c6a02bc83181291916014c0b6909101ca1a4432b8681012a1a2c81c8dd31be210a48354129a0c6023c1368d53207a099c6bb823f185608ec682804700fe020c31a81290d16374c264904e8d1718d47f88409080e370c6d683b71bc104a66bb823f1856055c62980af00ce18d40948dd31fe2101c6e18de100ae10ac3458df102e2049404a86990cb71dec33f41299aee08fc615815718a602bc1f780670c7218d48388de10bae10a4843904d1be2424c37b865b0d3a04a41138b85030e09fc596509380ce0f6c1bd84971b85421e09286990d3a195432d867f0dee025400583daa0e30fbc31a8fc1082637c46d6903902e2421a831d03d04ce35dc31a80a91bc23f046f890631916) (ReplayFast.packedGroup 6 0x27ae23f8b5a93cf414c851811b011e02240f982710c6e18d46848c9500aa156c6a08ff1092e279c6a18d4d086a05c426480950cfa19fc34086510caa195c36286f30d6627ac0ed8b3f85a60d541ab85ab051d27ae31a855b1a823fc46a18435002e16bc1f0417b808e01fa08dd053011e02240f982710c6a046c7f8849702f609b46848d4d192a350c21d89e580d2279c02a84971a9a18dc0b889e5012a411c34083570cae0d5435982d303bd279e05280a1197203fc5e149e5892e3534264817100d20154829823908fa0254050809b1786301c405d085220111f611c806900aa19fc34086550cae1a6437986b303ba004c00b812507b604fc1f7806f010a301a0bdc11b092e414c047808903e609c40bd82810b221d34649847d1a511d360338055032e197c11686b10d471dec35e447d811e09c40f98089023605ec1408591086a089403386390c6a17e42f8817109921fec5c089d10ae616042bf825b03862e1c5c28a4f08fa0c04823447d8c6a0a1459682f706a22ac2140c067092e18d47f89053194634746e68171032e10ec35180a50142332c07f8bd682f7019c24b86351fe2414c0f98239047608fc0bd85bb0b7a09fc140847d194634746e6817100aa197c21d90548e9742bc359447d83e618d421a85910e9a11f402a874b0ff511f60f984350b221d34033863508fa202c32b86b30cbe34846498ce10992011c22b8b2d00fe23260c58372901718d4340809502e2140c0b5850719222dec6478b2d008e062c03f474d80ce309467f8d291bb6011c02a80830cbe0fbc20986b11b4a19541bc908e82f7125c82981f302f610d42c885b50e9a195c359880b1a52203602a865e901707cc31c8635101a17542bf880b11922e02406c635101a2e14464c65f0e971324649417b847e08ec11c8067092e18d47f88c191a3a33dc6e680550cbe011c21d86b10d66195432b86990d021d342da82270c6a3fc48298ca300fe125c09f8dcd087605c404a8123014a02bc665903b1885046e044811b047a05ea114c23b0472019c4c681f30c6a16f487f827f0502089c59f8b81045216b482e874b012a04842838cab1f820dca3a5c067131a19fc34086550cae1bcc359865f1a323474670837b07ba011c875422980ce26346908db5194a197c21c90f90d6505ee0bd811b00ce09c44c685f10bf215ec829808f011207cc31c82291926065c32f86af0d62194432a86c50d7a08b42c88ca320ba175c65280a90b7a27aa114c639023608a40bd806704e226342f885f90af6023c04481f30e96175c4f289e7119216f469081970cbe1ac432a86bd0b5208b2464c635119201f41f449e780ce18dc31a8dc721f6347405485bd032e1a8c5c1812116011d2e08d822902f6019c138898d0be217e42bd9053011e02240f9905d21f61d2c4f28d1d032e197c35886550d7a08b42d488c9210a27624f2c6370b220c4c57f474b8c72089412d81f30c6e16ec2ea821913b2164457f85b50e96194436283290511276668e8bd70cbe02847f6422982f6046c03382710be217e42bd9053011207cc04786390c6e18d44e7899f13ca279c11485910b62175c82e8d1d1946048408f86a31082029405090851fae332a0bdc11b00ce09c44c685f10bf215ec829808f011207cc31d86390c6e18d4345910b02be4434888823f0136273c4cf89e513ce210411485d7023e443c6498c8f13b205ec351511180ce300c5fb8bfb0cbe02940b29054a21f18dc31a89cf133e27944f388410b22113408f83e91945443631a842f087610e487d8c151b6a36ec1f4823f0a1a11344f3510b8d16046c13885f10bf215ec8298089011e18e488585d713ce08fc60a8bf7183a16f41df88c9210a2ea24f3c9e50b52279a885c6350bf617c47e090f78202127223ec06718062fdc61290f70cbd046e138898d0be217e42bd9053011e022431a811b04da35045e18439014211f4603802b077e0f041dd8d471a9634f47df8d430202301c64a90a30c7618d40af8cb90286442c46383d5115d442e0b281432213025403991078cfa1de433a447d88fa046c1368bc31a820efc1dd8d471a7a44162098049010511f608d826d17863504829863b0c721a2c12d8047077e0f041dd8d471a9634f420983ad010211f4228853102b9046e1368271131a17c42fc857b20a6023c04481f30c72428c6848c951a8210e4842811b1192175410c825b19ca064c0ee86af0ca21b148808c072207026c124828aa20300f403f411b83e618e431a8d510432096c672819303ba1acc32b868121fe046c2d488c68237046c08f80950502273a87fc6370b522bfa464c6370c6a2e0c580811f1191421631d80ff210943f631d803d007e058287dc435087236c287cc657024243b2330c0950cc21a1a87bc6b302e243be32b90ed8d020252874c76b0dc1438e35b87230dc927ae31b8b9f1602089c145498d80aa015c68c465f832e0772044c1f304e2023c686898d13d60224871826d1a6a43bc32f8d67014e03fc65e465f807a065c8298c9921d21ac435b86550cbe43b43728d6f21eb437c02a905d1ac643ce24b8d5f21e3156c81a50e9a1d20b4c07f907ca1df34341368d35032e414c64c808900aa07cc31a8bc7013e028c65e8d671f8208746b7804721da195435881dd0aae156c6af8fc31ab6124c1e38d6aa1db437c35e86f320ba))) (q (ReplayFast.packedGroup 6 0x42848408c188caf18d46a18ff11a81194602a80950d02195c359867d0ca21b1431b865f167e4142644c63507d242841f7802b00e531c602a905103be156c6a04b9f8ed61aca5bec0a101362ea2561c5f90be240f447085730afa16a447149e7849208fc67247fb8d4a19be3b5866e8d5f01540fe90948627014c07342298b22347208dc635086a10e4044cd1d1fe23462004c271011e07cc044811b0ff608a468e86351fe2346421c8c6100a62df431b85fd0be20bb4870835506ae09b44f38d090012019c601809520ba19f469086510b7a1b1414742298452046c047808904e218dc31a85fd0bf217c417690e106aa09b41898ff107da15ec011837f205e1abc63a8c7107760ee45d8810b19012abe05480948d5f18d47f8835703e618dc16c86af1a8232542ad8aaf14fa047c0c3886e8d5f015431b90510d5e194436289eb0152026c850855b14fa16a41138288862709c408d90e104da18dc2f885fd05da0d541ab805504521fec047808903e618e463c831305b2065c0ed86af0ca21b146e889eb0142026c5eb8c190432096c88649eb8b520a3a32ac55b1b7d08a608d82710c6e17f42f8822905da0d52114c11b045219541368c648cab08a43fd811b04e2023c31a85f90be20c4c7f8857b0caa09b468446558c6a3fc42fe85f105da09b45618d40862709b46a142298ff6046c04481f304e2019c870822918f23474029819705b2414435886550d7a08b411c823b047e33dc8278c18845309c408d90e10be208940338357011e02240f986350bf23fc41f6857b004640bc644822918c20c4c68c89e7043210e44f58bbe845317c42fc86351fe215ec2fe82ed044a07cc31c82290bae10f482e8fc1214a2e7c56190a11b7610ec0044ac38ab60b645614b9f844a31d45f98439001108a60f990d118ea156c5cf874d045208fc5f950d18be217f417682d921cd32262f885fd05da18e42ea90e71a5a0b6464450a18c6a3fc41f48c15080e36d27f6c0a501422eda563d0bd05151fee86b808f086a046c04481f304e218dc2fe85f105da43841aa835704da2b1c63287fb00122fcc7f6823904763174827c047209d3fb62c8806903e63fb43a647fb811e046c13890e104da2b1c63285910c6e17c42fe82ed06aa022431a87fb20fe42640c5868b17e6143411f8c850a0e27423fdc08d011e046c13890e104da2b1c632859121ae10d4034808903e618e431a8c55214a3f042eb87fb18f92b1e138811b21c209b431b85f10bfa0bb41aa90d70112023c31c8635214205b416c90bb212e42942c88fc10bae32942de8ac68ff716f43fd50a184e2046c870826d0c6e17c42fe82ed06aa0d5c0bc90d700aa023c21a83d100d202240f9863505b2432488590d117861644004905115622ea435990990cae2ecc3408fd721420252868d0e104da18dc2f885fd05da0d541ab843503e618e410c825b221a041486885910012263c5ffc23b17fd43468688ce5212630da886c1872201442e31c85f90be217542b990e70b223542873cac70b562b0a86bc08f086a01a408d808903e609c431b85fd0be231841368d090b220bb4870835506ae0c4c4f389eb177e086469649eb80a6028404a904721ae19f411c8c030ca240ec33590951869279e31a816d02ea324c69490e720fd0c4e68486390bfa17a412d8ce1043a0b2c11d897b058a041461a411b84da046a140cd1d0ab636c208dc11b20a6023c13890a313ce0c4c2ac82811a3a16bc4f550f9a17e01d2875c77b0ced33fe822828a93d709c40448b7d011e34b42d589ea96fb02a404d8d2120ba300a4f5c08f04e218d47f88d190872263404481f30c7227ac14586c50ca244344e88b850d1641742eb49eb8c6a3fc468c823b047e3384601821920ba2efc1df8d208503023c138905302360c4c2ac89e7214602240f986370c6a01544f58ff1092e0a046e88dcd047208ec11f843b02e233dc60c8219008e2f5c05080950d02195c359905105a60d54827907c93d7023c2ad819700aa02240f986371b6227ac5be822d0d761af432886550d8a1ac482882d306aa0d5c14482870b7a026c6da905d18292df62d7808e93d7023c2ad8dbf011207cc31c823b047e33cc60a821920ba175c6da90a1085e16f42d787fb832e015431b8635170a2c1487c81210ca202543628681051e195c1ab86b306aa0b4c82845598c6a324c651855b1fe23282189c9e720a6428c08d8557011209c404785910626324c2ad8cad1942156411d8c9104322ecc7e18c9f09260f1c6544559832e015467f4313811e279c08d808904e20cf48859053214616443fd8d29092e34642ac898d1a5a164421a81f30c7218dc4f5823d062644344d0865104b6070c2d586c5142a0cc414449eb8c7218d487581af0476096c4e847fb886a155c31d86350bf617a40b884c916fa1fec68c8fc31a2a124c1cc89ea8ff718d43fd837b07c21bcc32a867f012a02940508cb701fe2efa886c67d0d7608b411781950242338404a821901422efa885c08f13ce414c851811b011208f47f650f98cfa1aec04a8121046143ae31c86350b562e142ea8583170e2df42a79023215f3eb4397508f9b6a125c6ed506d982a125c6124fd79fae2eda7f6c19700aa164467fc1f30c6e08b435d86bd0ca2195436286b120a20b4c1aa83570b560a225bdc5e520da1cba5adc31315e5) (q (ReplayFast.packedGroup 6 0x59c0bf80e5216e1a9289cd1390e9a2b1c07a8c990bfa17c4886827105d5450601f8060a27f149489ec3bf194944ee2fe85f105d144e63a685fd0be244de133826505d119ee391867aa22313fc0d3425584aa05ea384c18d0a7519863308708a03317a42fe82cc8cbb1c8c32e474da22240641a3874ca1ef43dc25351118e9a44ac89386350c6e2ac48888187031a04e455c84ff0a1a32aa888d1110e9904ee00d803d02c604ea844d089030544d63a78682a22344ac893833d06dd40663a6912b224e0cf480c913518aa444407c836ea26b4344888c6370bd217f488882cd1429444631b8a7f05ea2b1a80cc63714fe0b5c3a646678cce1c4a7fdcffb0a351d368889019158e17a42fe874d14020b348688271221a44c61338c988e9b406456383030e9a2b22888d01922622a4431a86372222326a80cd135158e17a431a85fd0c6e44dc64d9117203144de0f9907d04ce09c489b910d193144de13385e90bfa43448179099059a008400d868b039544d62f485fd0596406656385e90be20bf417a901914d944ce3c187178efa1c5a898cac70bd217c418282f920322b223b8c7730ee1446e34280949fd3326c8298c6c8e1b1df43864ac78c6e068c48f85e90bfa0cbc195882911ee034c166474d8bd217c480c41a38346446c46c913120a63fa463691331982059c0298d570c7618d431b813d0272008c05c8163226e355c69c8067014a18d41f68d81226a09cc688874d032e155c11685b90d7a16ec56351359aae34e403391351b2544de8298c6d02ce014c31a903d00fa09bc1f48d931b0201a489ac435216944ce7f4913320a631b40298d570c6a18dc09e81392132008c05c813f181e30f4031809b006601c433b877b0cfe1b1c89a826f07da0a2c6c98d810b7a10d46c280951f8205d46c551358bd217f42f8863904ba26cc17582cd131e0bcc4bd51339aae18d431b835706e204f409c9099017204fc6078c3d00c6026c01990c09fd3414c8998fe90bfa17c417551338bfa17c4175912b86ae18dc895513191b218dc64d913122660d5c895d129225544ce46c8c9b2262446c7f4c36d224d1aee35d8fe9050d449e31b9126a26323642fe85f1225f0794174512d8b7a2c12893d12915b1446e0d188d90522446a88fc1e905d1446e8938c9b223e17f42f883472236263a894c347067e2a42893d0530c6a18dc88885fd0be20bac88f912715220d1c63682d91a2208446c751278652447e31b82911341068e46c911f0346449c894512b868229fa894cc9b0c6e44a414b8ad8a25317a42fe85f10c6e0d0453f82e904120844165862f142a0c0458351278bd217f42f8863720a60bac53f912715b20d0463682f305f60b6450a8b071a220b2c106862ea24f18dc31a9110a23f068c46c9127047240f482985fd0be218dc1b682eb15b229fc1a08d571a720d9c11f911f1981449e0d188d90c6e326c64c836d06ba2b62892c639224711342eb511d84621afc35e876b0ef61acc36390510cbe0d042ab8b9b851e16ec2dc41a391b2068a344c5ab1735068e0d18c9b205e068c3448c9b20a631b40298239207a34e488e8d1120a21adc3918695015603aa88ec239207a34e482985fd0be20bac88e8d5706da08fc5488c0f06ce4264660511d8bd217f41048ced059628040db8abc8d13068c88e912522461a22892c8d920a60b6463651139b0210d46c9503d8c6e444a344d05311b231b402982390bd217c431b8d11224a33b4105819b041a08245e582370c5e355c7eb8d39014208fc02e8c0f0cda2b0c3bd8c3d0d1202b481e82f305ee2d0a892d02f0bfa17a40d782cb11b208e42f88637004202e411b8c3d1a720b1411d8a271aae0bec108862f14d9448e46c9121852e0db288fd099181d44760d188d91935068e1a381a2a22708dc853c021205d068e853833d0c6a17f42f88637067e068c8299112834708e431b8c95034644660c88236a22f0b3405c813c834708e431a8637192a08dc00e8025033a068c131826f07da32446498c99195e328c124805503b601a421a8bf70d6e020c39183ef0d0a1be41ee8379193e104c65280a906920252853c33d222e0d1c19f91190bfa17c488e836d1522429c174511d842e32b288cc2390bd217f42f88c910476090c64c8bf70596446488dc2e9042232b288cca9114020dbc162903b185d445e1a3833d067e414c31a85fd0be218dc889c2eb152244461b781870271439e121823f19da08546ab503d8c6a18dc5618c3d019204fc09c4ac38c6a18dc5614fd78c6a18dc015802d181e30f4561c0b902a604ea471c18702c5236613a826700111dfe3c0877f20451e66344877b0cd91e5e13682790bd218d42fe85f90be218e431b90e704ea023c138911111a6236447087990f2e40f456185a90b6215cc2bd88e511c63fc42eb91131fae4454868905305da234417b82cd119d3f5e0908cff014202947eb5115992a164465151138c6e234c2f485fd218a0b2c19588cea22309c487381fb0402081c67090c3177d443e0fd8d1ca21b07ec6494fc79f8e2eca885c1210a0e32aa873c27904ea002286bc20319c1434605c902ea14b42948688bef02822fda868c149028630ba852cc31191e05145fd50959996059c63c4bff997205940b38c9520a6319232dc0950cb61af24f3c9e717fe301a827c52509452cfe21c8435085e) (ReplayFast.packedGroup 6 0x373421a91a31b1609b46a68591221609c4694510b9b5234546f8826d1a9a019408c863704ce35bc00481fd0ca2442c48f51a39b5234546f8843500ca01440b780950cfe1dec34c86bd234609ac6a68591062e471411880130245468e6d48d151be210d4032816f00a2025433f877b0d7a34a48d18d4d0b220c5c0cb8230a34734546948da91be210d4032816f00a2098c6b781fd221216ec2de8ddb08a60fbc21a80950cfe1dec37985a90b560f7400b9054a32f0d1c2d581dea213025433e87790d8a0d6c1474d159b5244248d18d152366475c04b80a304e2465a8ebd1a31b52442468a91b3207205c403280510c6a025433e87790cea475c1388d57236e0efc8d79196a3af099468a51b382e2019413291ed04ca191c81c8051012a19f43bc86750c6a3fc46e18d77077e18d48eb91af847e46bc8ed4d15a21236a48f18d150142025c051919704ce479a68acda92212468c8f18d930c6a0fb41bf8ff1207205c403291e504ce46cc68a916b8ab645aa8f2d1f1236d478e31a91e2a367364c6bf8d19223a357a8d1d1e5221218d48d1826d07da46cc8db51f1877635ea8f7c5a90b5643fc08f88c69b27023c6c951a3a21218d41f6837f234547b605080a323cf47a482e8d66a3cb36a431a910923c73fc41f6837f0c8e46368c68dc2a3b700ac03a5109899236a481c817100ca374c8848d4323c63604138826723c2476a8f1c4c91b52469a884cda9099244228f0c0a123c5476e68e8d63223b07f432851099ba609b43238d80a1df0b5468e4da98c6a36a48778da59fe23692877cda9221201940288dcd21de09a4139827504de35bc6948d8b1a9a02840cb81fd02de476c1eb911ca3b7014482a85570b72171c6f750ef9b52373403280511bb6028c214826904e609d41378d6f1a52362c6a681fd032e05bc8f34dbf83fa0a3c7f590509b53476c137827304d213240b880650c6a47847f883e920ba10048d191e921de171c6df83bb1b5143be02885b90aae345468c8d5f03fa479268ac051086e43bc68a51e98142025c6054d1580a21acc1dd8d151ab6065c0fe81dca34713248d18656a3c309bc139826900a2350c6b18d1d014207f48f091e5832e16e42ab850520a9476e1398269099205c4032863523b647a47f883ed06fe47941df91eb878a365a8f2d1e51b6947a60288dc71ac63474051842d032e07f48f3c09520aa19f42ab87790b721b142dd823d0515476e13784c923b547961dd8d9ca3c7099c6b151e18b8e37428efcc1904ba477611f9194a3b7476c32b51b58b760a3a884d109236a09d46c551b5862e09bc6a65109a36a442413a91b6a21346d4264811f024201940288635086e477421e8275232e44246c051dd899246d431d86350c7247741f483ed06fe109c0358275077e465a8eec2751b0146d618b91dd04de46d28eec3170992047c090806500a218d421b91db087a09bc6a191d322130fa404b802b07de44228edc3bf23b309bc6a351d7985641746f051d5a38e374a8cbcd8b1b0a303c2649196a3a735346038d47099241746a151d19916364c05883170255473e6e18cc921f610bc0a190a0a39b31b463c91cba33e46a28b7c64722dd47268d88d388d0f1a1c04a51c78c8e37328e2c3170b220cec11751c3990a132463c51c19be213243ad51bf9b86191c6dd51bd991610d463c51bb8ed61a448d651b98cae10d46a9475b8c6a1d6a8dbc6351afe362c7f884c91b0146d632b84c91a9946ce1dd837f1af542b61d790aca36346946a951af87de0fa28d6c05101cd46ae37b9115a22a32ba8d4c59107c1469e3238dd2a34b191c6a651a3877634f28d0c0b101cd467e18b8015002e04ac1ec8230a33b191c6b7519b9fe2373287dd0fb1b8610c46e951998cfa02528cbd05d1b0146561b083171329432e31a8433086e432a8c9cd730aca357a8c8c31715d9463e31a8433086e36047f88d7ea31b0eec6d650d3a1a637328c5c3bb193d2d6e2c88b5aa31316445795055a0aa07728b0c635086a10e48b0518781420a3a8c2c77d0ec71d8c2f2518381421eaa8c0c19d04c119ee038867b0d6d458e1a09162a2ff18d431b8a89068e2b428bec05103f200bc02e517b862e0d2a8bcc66f0d9145de1e48d7f0916362283bd0770d4945d604f81fd0f5545ce6a9914d1a0945c681a8d7e9b4b0fb46dd837f077636928b7c5911b9945b62b28d2c958700ac0168c03158630d28b5c3bb1a2945a61b0828ea2cf0b5c6c0516585ae34e23d5c051218e1c8c35b81db002600143d550c780a219cc34a90c6a07310ec81c474b8e96077a8b1c6350c6e0cfc53b516199963fc4664515f8e9e1b628aec4330129456e6ab82e118d145668958ad88d0b1a1411586c38e461b0a8abd157195d45360ce914ca2af0c5c6a9515583a2454e0ce825c8dcf1b743735107a20e02523ccc67f012903263cc80c8a2a302bc0568c9320a631828a7cd35062e355a8a6c637049a08da3fdc7fb02fd452e3378678a28b02c40725135862e08aa563c06704551bde3a69139158e1bdc8a25117a26a025237bd0530bfa17c484c86f705d52b1e88b914b2272414c3a68ac70bfa17c41758267040e33a288bd139158e07cc2f486350bfa18dc8a690a7222e072a8a6c6350c6e006c09e514b840a2b1a8a4c639228f0984131825ea28b44e402c905321a204328a1c051013e)))) (q (q (ReplayFast.packedGroup 6 0x32dc24b826905e2316466e82e10b2229fa570c33d09fa17f42f886371b8e423c8fd8d2105e20b841348a7f0b223782117cd15023a027c04b80a3239e02848d9916b062e18d42868265045e41741f48ccf0812149c57051cf8c6a30747e08bfa845f0ebc31a85f90be218dc134857b045e3f046658cdd196e16448d1422f9b8e37842c8822ea36718d465e8fc11acd45ae31a8d9d1f82098c65c4d9d84c6351a6b9c2631aa50a0634c86bd22d508be1d785f90be218dc8d98d20823b345431a8281062e08bc1e88ff1023a35cc6ce82651b4209cc8fe85b10eb5368621782730eb5367631a8d1507da0dfc7f88d970a1a089408c863b0c7218dc6ce82691abe0f148508db500d608fc7e0825d1992057c0a188329b3b18d41f48ff107a2046431d85f90be218dc3ad857b085e42846da806b1f8211348e7815f23de22126b9c11d1a2a08bc21583d38c6a0fb41bf83d30a1932262928ae187820eec6d0411d8c6a3454117850d07da0dfc1f483ef1fe20a040b7806500a2025433e86810ef21dac33a869115c2365c018811d240609946af83c5214208fc03a411d845e18d468a83ed06fe3fc42868375050201940b78051012a19f43bc8ae11b2e00c433f877b0ca619d40cb8def003231d408e848f19122c161e48db895c30efc1e9c3c1077636842928d9c845f0a0418b816f1a2a019402886351ae614342878dd7045e36c424b8c790162039c34686930ef21d3c35086c107a609cc6e9842f1b8e3f04665818506c209946b143d398f234740cb82e104621eac2d881fd1ba609a46b1422f9a2a0a046b98dd70c6a1434287831702de019431b843508520f4c1eb8ae1240e09cc7ed8de10d1a1a4c7e0844d0ef21d3c66e8b050d421b041328185045e09fc6bb52078c6e18d4286833d0bfa17c4903826921f6475c698849705c20bc453f5207867a17f42f8863723fa125c178912b15b206341b851fd867a18d431b8db51abe3f04664837123430d8456c4dd78c6a14342188dca9ae70a040b78d1500ca014404a867f0d021dec3b586990d7a1a446eb8d7322d636c424b91a118f135ce6eb806502de014404a86810ed61a4468a8fdb04e6480c6b98def1b62125c63c4fdb80a246848eb4d738c6a3454286850f050201940b78051012a1a043b586b30d2219fc3bd86bd0cfa1de43838317067a13f431b9203032e08c41ea8def23ae09a48f385b90b763f6c8fd8fc10b8e11341b88acd068241440fe8d72a3f7423c63e51e780a2155c82a81fd2325475e6e18497191537be0b780651bdd375e140806502de014404a867f0ef61af434c8d150c6a375c8b5850d1b970f041df8dcb0a4a371a8b5c31702de01942c88231045e004c19d8122a287011c0434dd79bae345431a827323f5375e8a1828100ca05bc02880950d021dac3598dd71a3a358c0fe82d520a1375e140806502de014404a86810ed61b8433f877b0d7a1a6433e87790d8a089419e8d150c6a467c1df850d04ee0ec41e085570b7216ec6eb85250b8e379a6ebcd211ace375c0fe852722d2333a8a1cd150c6a0efc28682691bc243e629283c11bd50a060b78d1500ca18d431b828107a23fc41f483ed07de00941bf914306b609ac137823704c608e48b5875b1a32357c6cb842f03fa00c485090f923cd45ae31a8ff1087246328a1c63507da0dfc1ba8ff100a20d6c135826f04c60254340876b0dc246348a191fd1a31450e028916b07610d6e1e8835b0cad0a060b78d150c6a478c8a18281087243ec21784352372125c6e3826b237a3f0408d82e1199645d41318d62850305bc68a806500a20254340876b0d220a0413591d7240b350424b91a118c9475e135835b8c6a14341e083bf23ad0a068a18d1521e2098c1408d1502de019402880950d021dac348835b2407014468c8497234231821adc051012a1a043b586910cfa1de4362833d0c6e47f424b91ff03fa480c11b823906b60a1a901c6810ed61acc028802503220774900c557076947fe028915b01da31a28fec67d0ef21b1433586371abe07f48f38239046e06748be8cf2a3cf18d4143828b06c216f46648fc11b690a06032816f00a20254340876b0d6619f43bc866b075e479c68e82811ac607f40ee800500b9479e032863523ce14341e083bf1a4b34942928d20a3cf0dec02880950d021dac37091fca1e301940b78051012a1a043b586e11a8634248788d41092e479a878c05121e147f62ad83b0a28734548f1833d0c6a17f42f886371aa6374c1358d3123fa43ec21483d7092e37841788c8b1f8244ac05882e119ba29fc08f9142a3fb354c1358d3102de01948fe8dc3092e37bc64551fd8c6a47ee1e083bf1bd637848fcc5250a1945ce33e87790cd6354c1358d3122fa45ca8f1c27302de09a48f191f3092e09bc6848d3518ca47de0fe91f585c21eaa8f9d1e523e310c488551e3a3c647948f6c16f00ca125c1378d0923cf37bc63251e584de35028f1c6350a1a0f041df826f23af351c2928d4aa21709bc6a14def816236a6170905e9a2b34546d48da58c6a36926d4cda91a2a37c40328dcd221602846b782671b16098c6a68591062e099431b80a11ade098c6a680a31bb637c4694819704621afc3b586b323ae16ac58285d11bdd475e028805b0cbd47166948df10bf217c431b8dbb236715ec8d1c55b15fd442e6d48d151be2) (q (ReplayFast.packedGroup 6 0x2242eb83bf023a01940288d571abe35dc8bb816f04d6025468686810ed61a4405ad19d092e47fa044c27504e60efc044816f02da33cc6bf80b3892e31b2044c3bf01662c1408e806500a218d40448d7f1a223fc413781fd1b0234e404a81970cfe479c3bd85b90d321bcc2dd8cff047208fc11d8c0f19da011c041807f07de04fc1ef8227024d022621e83bf01661694582811d00ca014431a86390c6e025433f877b0d321af404485db016a0c5c579812b078a004c115823b0b262bc42a386130aba1ce43c0872f0aa22bba2c9c56523ce346205acb05087a18e404485db077e09bc6a08565078a0ed41be8d3c8113019402883bf012a19fc3bd86f30d322c1408e86350c6e16e405a831702562bd400a8013088a479c1ed8088816b0efc2dc826f23ca15946a840b38b4a2c1408e806500a218d431b8d571abe05bc7f8826f1ac609cc69a914f1a1a065c57991e7012a164c578867f0c261dec2ae86990e7604ac3be80b501661d8a8dec5a91701466e2de9172a323355c8ce8d76a31336042c88b84a2ef18d431b914f1aee2bcc2d48af4a2e718d45c285af170525362de8207129943e66ab86471aed2c161328b049fb7191c6dc4dbb80a248126dcc6350c6e36ec6a68df11fe20c5c8c48dcc9b4b04740328df11a9a36946e68d2586f646a2679c16f02e2362a582c26716091d2e3a58094960b2c1408e86350c6e09a46c98c151afe3fc46c0826316b634e260acd931a2218d42fc85f10c6e0ebc2ad857b17022bc42d48263170634e414a8227139d2c16582811d0c6a17f42f8816f182a33cc28682690a1e34946cb8ff1092e0bc48de91631b72046c17085b1156136e631a8de11fb63f043468cdd0ef248326cbc6350a1a43ec6da8fbf0a4a365c1e38db89a4b18d428683af087243ec6f08c899f7e3222679c63504d240e46f88439086a466c8df4c1582de2c1403280511a4a09a404a86810ed61b8434890f915c2480c6928b0502de0194028811d04d20254340876b0dc21a4487c8ae10cfa1de4350866b0c6a143428784fd0bfa17c46f791fb1f82305424b82f118b2458c0c24c15999206048be813f028633cc12a8c14a1f318d42868de121f23f6a692c2691a4a05bc032805104d2025408e86350c6e45dc1d78ff122e641f418b916f15e545ce0b7806500a2025433f877b0de61af434c811d22e61d6c18b8197233e0f6c093822b07de01bc09f8239010a30aa8bbc11d0c6a17e42f886370af646fc8bb855b15e20c5c83e51778cfe1dec35e869902de04740329173062e34560cb8127067608aa582d191160a34540328051077e45da36fc6df238f1dec3794b05960a4646215842f085209a43ad4b0582de345408e806500a218d413480950cfe1a043bd876b0d321af43798691077e2c147ed92031fe2125c6f791cd04c643c2582c3bf1a3237bc63a848f1609345608e806500a218d41df90e11a2a362c6bf81711fe236041348d93012a19fc340877b0ed61bcc3489191002a0f246c4849301ce31b2870c635085a10a48694d15877e09a48df8d250c6a3fc4032816f00a2025433f877b0de604741e49207238e43840b78065023a19fc3bd86991a2a47440808deaa40f01940b78051012a1a043b586b306ea005c1da8557239f0b540f051c7a0fa45ca8c8d1a9123943868d491c6a0fb191c1318d4c9a4b34a43238d309a2b10f431d8537023a18d431b8df119ba45cc28a9190923b098c69c465182de0474032801506f604ac18b910a823b345408e8651013e028405190ff04ce46ca328c65104e2194448e811d0c6a35fc7f882732226473a328cd25123a18d468a850d09fa481c904920b0ca23f04292907d092e4382906c6a1030941f62f885fb094603d483e465180ca18d46908d671b6a47ec0fe8ff102da371c21a865104da351a905c2672413481c2d2891d023a18d46bf91cf1fe2444a903c11d1b2609d468a811d0c6a1434692891d0a1e01946888d7f21fe3fc424b826f02ca36046368d39239e0f5c0588197235a1a3434987790e9e1a843608181023e08c2692c11d1a4a09cc6c9842f04e2473a8fec4bb0945349621e891d1a2a047431c86371a4a364c21791cf04ce175c00491ef092e122c13691fd0b7a481c0b6812118c207f44905207885e019402880950d021dac3489203079207f43288d4aa3fb019408c8d0d213a31a405882d920bd47be21e86390bae17e42f88d191abe15ec0fe85bd12bd473e48e8d15023a019402891779afe125c63680b102da41e2692c275123a345408e9176923b345431a850d023a0efc48e82710782473a48ec3bf1a4a0ebc08e8d1500ca014431a85f90be218dc8f78d930af610e457086e10ed61a0404a8165024246cc87f800923fa3f0465b855b03fa24728fec5f1075e17e42bd86391a42175c2ad822ea1ff18d487f51ef877e345431a850d023a0f0413a91cf9b0a14946c450ff9b0a3f046604d2584ca34926e5c4bb0a75349608e8d1500ca01441348d9308720efc57086e10ed61a0404a81651a4a099c6604d258c6a3f041338d8495c318d42868ae106ea0dec6e58b018c6a0fb2570c4390c6a143402883b10782156c69249638b7616ac117495f92be16bc4b1422f8c6e43fc580411d9a2a18d42fe85f10c6e0cf408e809f0142025c05191b322d60c5c117826521422b847e08ccb1992) (ReplayFast.packedGroup 6 0x1de433a811d0c6a27ac6c28d931a4a360482e91af181d27ae2c9855101121d6c0328051016a0254340876b0dc219fc3bd86bd0d32047431a8637062e2bcc0958127002a004c057813f045608e411f823b0e3e16bc1d8471f98a630ac682804b00fd164e2a880890eb6019402880b5160a08a413580950cfa1de4362811d1aa634e431a836d06ba081c4f58b2c8aa309cc114c0890eb602d408e806500a218d42a880950cfa19fc34087790ef61dac33586990d7a1bcc35985930e3e08a46bf8d111b263fc40fe8d810cbe46a42ab8379139f3f0c6bd4229823a02243ad80650c6a18dc18b8af30256004c115823f2142273c1148d30939f02243ad8065023a0c5c095800300a207f402e471f8b2602243ad806500a20254341874f0e3e19fc3bd86f3016a047431a89cf1b0a35fc6888d391fe207f46c08ae11f8635ec1bc83db078e0fbc6c484510916143c2848d8a95c3025433f877b0de618dc2ab90550322005c11b83db04720fbc67f85bb08a5273e2c980890eb601940288551012a1a043b58691139e34c49018aee939f164c044875b00ca01442a880950cfa1de436280b5023a07f457089cf0aae2e0c31a86370b5e16ac579833f051d2e0e6e18fc31b5a0f1c6f54ae18b26154408e8d530cae0f448788fda939f025433e87790d8a18dc3a5905505a606448b1823704720a1a2c9c0890eb601940288551012a1a043b586b30cfe1dec35e8699016a0ebc2c989cf062e34446c981fd0ab6197a4e7c5f10bf215ec08e80650c6a18dc579812b024e2bc400980af027e16bc1158c53231a08e411f804d129b01fc61545938be215442fc83af0af602243ad80b5023a019402886350c6e164c6888d391b2607f42ad8b8120aa06442d48651846e08e467f4593811215443ad806500a20254340876b0dc2164c6988ae115dd164e08e80890aa217c42fc83af0af61d6c0328051012a1a043b586b30cfa1de436280b50c6e07f44a685930b7633fc147823922c608dc169819103b5164e2f885f9075e15ec08e86350b26156c8de91728b27047458280890ca20ebc0328051012a19fc3bd86f30c6a46347df8dd306f6164a4a6c3af0c6a18dc6a98c710ab60d1c57846518be217e41d7857b0c6a18e469085d71bc2156c8de8b828aa302243ad8b0500ca19442a889cf129a34440cb91e70b722e162e38d8e929b019402880950cfe1dec35e8699016a2c1408e83170256049c009813f045608e411f823b129a2bd602880950d021dac359867d0ef21b140fe905123ce0d045cd49cf81121d6c0328051160a154404a86810ed61acc33e87790d8a194405a811d1a4236140fe819720a2479c16985b922c646d22a8c5510ec709bc69c45518aa202243ad8651016a047403280510bfa17c404a867d0ef21b1413786571a1207f43b185bb051e0ba48b1476380ca014404a867f0ef61bcc582811d0b72479c229801720e91d6e0b7816521fe33ca328c6510eb602d408e806500a2025433f877b0d321af43b18d11062e04ac0938013027e08ac11c823f04762536601817b19c11d8e340876b0d6619f43bc86c500a207f4828865f05a6155c2dc85bb0b8e0a3c8b18d8e8eb72c14044811d0c6a17f42f886371b0a0c5c174836d22c62b42328c11d00ca014431a855104de34e40b780950cfe0eec3bd8d511a7a1a6437985c71f7e1944885859387b60fbc22945518112476205ac089160a047431a8d67016a15446bb8271001234342c980b304da34d42c881ff1295164e1388d0d1aee18d42fc85f10c7218dc1d7855b0af62e0457890e5044a16441138d63139e417412e455184ea02d6582811d00ca01446ab816f0aa235dc04a867f0d021dec3b586990d7a1bcc34885931abe02cc05a826b239634d205acd571aee05bc05a8d0c8b272c146ab816f00ca01442a880950d021dac370867f0ef61bcc0448d670c6a164c13590f9078236948fc8d6a8b2735dc57091908aa309cc5828d5702de047403280511a1a025433f877b0d321af41378d35229e3452044c11d0c6a17f42f88637011210ac217842921c21d6c6d082750b263fc424b8d811a3a15448f14593885610a431a8db107da0dfc8f5455185e231e418b82e114ed02ce31a90dc811310f4582811d0c6a18e404485d70166023c004894d077e2c1404480b304e2023c00491ef087a18e42eb8065023201442a8809502e2436484e45518cfe1dec37990e50c6a3fc46b1811d00ca16441ef8445170902ce21e8b050c7202242eb83bf023a019402886350c6e1544059826b22ee05bc04a86810ed61a442c985bd0c8e2bd46dc83171b75164e04480b304d60194028811d077e10f458286390bae15448bb816f012a19fc3bd86f30d7a1a6408c86350c6e1d8a059c551087a2c1431c80890bae0efc08e8593231205bc0b680b319e546260448551087a2c1431c85d7077e047403280510c6e46246c98d1122ee16f48cd81fd0aae33fc82a9119847244628c4c08900ca014404a86810ed61a4433e87790d8a154421e8b050c72175c1df811d0c6a18dc8c485bd0c8e2bd419f828f03fa480c6945189811204741df843d160a18e42eb85510b2634c41e48deb9bd6124c6f78c8aa2ef18d46c98d7f1a7216f47f8918895df191c69447638eb6354c8ab919f15ea11141ed45938bf217c46e1857b2335154621e8b050c72))) (q (ReplayFast.packedGroup 6 0x32041e491fa812704741e98af520a626ec31a8637027a02e413780ab00a2024c4f28d0918c2347403380e70d1a1a4c3bc874f0cd61a0c05a809493cb18d408e83d315ea414c4dd8637027a008c4f28b9b03fa0ed46384b9b876a357a4f2c635012604741e98af520a626ec31b813d017209bc05580510aae311c0fe8b9b0cbe019c0cb86b723ce1c8c339869513ca02d62fe85f105e2047402d86f70c6a10a41eb80b50eb63f041b84c47823a464a049c11d07a62bd431a8637027a008c0498d1922da0ed2049c11d07a62bd482989bb0c6a18dc09e826f0156008c04981fd173631c41da8c4723ea31e2638d1f518e9311e0cb806700a2155c8f3865f08661adc642872305c2431a049c11d1ac6456c634809300d2417a5cdd1f518c92bd602d8c991946328464980a103fa2bd424b8c55160b05cc8fa4af580b609bc64a819700d2326405080891956432c57a43d3960a0f4a5c1cd1d23ee31e25c0c05b0c6a17c42fd817302d2022462c850d0a4e128a4ddc09f014226ec8f44b5b8c6a18dc09e80b91a6a30dc3578d08960b18d482983af0be217ec8568aefa3fa14321e9c05b194609cc08e805b193218d41e9850d078244fc65443d380b6324c0fe826f192a065c218806901420144044809520aa19f434085570ef21dac2dc86c50d6616ec147834103b502d605a8d21188e1abc6b3411d80b61bdc31a863704d2047464d8d93027a008c1e98591123b0fb46c043d3923a0476132805b0c6a18dc08e83d31fe20fb4650802302790f4e08e826900b61bdc02886350c6e0f4c829813d004602ac1318af1160a164468e8db118f2065c1708aef01d52c168298d4318ca05cc38f4af180a2322c6a98d311b8605cc1708197139e2bbe349874f0d6a48040f0471f8c6a18dc09e80ab20a6016c37b805100d210d42c88d0918ca0b8407286930e9e1a0c04a809f012e32e484c8c0687a7098c570411d80b618d408e83ed00460dfc817918a823b18d408e850d075e09a42f885fb07a6414c8fe43d3875e43ec02d8051195e324c6518ae10ab60dec8a683b119221b940c981f90e461adc0ee411d84d2016c31a83d307da008c817811c87a709a41d7805b0dee43ec1e982632362019c8b786350c6e04f4055905300b602246458d3105c2417c04f80970e3d2b8602d91aa93d7019c82f46578c8e195a4f2c91718f1273e0288c8b122e34c24a5c173191631e44a4c59118c9245e17080e48e3f337484c8c2a88fb354c2ad8d0887a7016c08eccaf0c8e32aa05ac05b013e025c0518ccf183a4264652408982e605dc64290531955016e31a811d0112028405180b507a647a46b3905d23c209d4047800904da34d42c8805b12950f4e13380b58112028c050809f07a62524132871f023a0224050809701460f4c23e86350c6e02d46078d9320ba2d6c6c045939a22364c31a85f90be215ec6bf855b170102d631a8637023a1c7c18b85fd0be202d42c989168e3f022405080a307a6027c38f8949a366464238fc91d0112027c051916b07a641f46b94593852e0ba43ad447d8c6a17e42f886371ace36146f08d9d062e2bcc2c885af1b8e2bc47f882650af50f4e1348089014204746ab894904e644ea05ac05b0113047458280b501120f4c047827100120d6c21c811b04da46e40fe859287a709d4044422980a236fa049cd63086635ba044c0b5160a047431a86370452024c81c835b08fa022418b8af30b6237c47e0837119ba0d845684089816a024c81c80890c6a444c6c98d8b1fe210e46cb409384e61c7c11480b5012601441e989e5231e34446c58d7f03fa125c63680b1235a1a3434987790e9e19ac35a805d0cbe00c42ab89ce93cb047458289d9a27625261b6875a87a7252438f8229016a18d4218843707a6362c6c08c890a190f4e05a843708620224582811d062e27641e98dd693b3089431a86390c6e373482e825d184a08fc4cc4949845202d4044811d0c6a17f42f886371b0a09cc18b8d21129236d47f88dc7086647ec84782e105e229da4a4c0b5011210c421b8dc707a6376a38fc273160a355c0448d67016a047431a85fd0be21c7c6af80b3086635bc7e0849706e20bc43add16322fd1c7e05a8089160a10c421b8d6307a635ba114c0b501122c1408e86350bfa17c4114903906b611f42a88439086a46e413586571f82365c1b891611fe2125c1788d810de70d848bf46578c6a434a2a8c6350bfa17c46c98d531be209ac7e0837119ba0d84174917e88fb02d481c80890c6a37846ed8439086a365c7f88dc686b7437c6bb4229816a09bc69c82290cae0f4421991e31a9908a621b91f106b6353205acb05023a02d41148551011e09c4004847d040e164e02880590c6a17e42f88637122e252c2d782270b2216a44a489d91fe215ea23ecb05045215441388009011e02d408e80650232014431a85f90be209b468481fd129616bc2d489490af60ebc32b89e5212e025423e8cfe8aa309d4114c0b50112047403280510c6a1d6c114826b012a19fc3bd86990d7a1bcc2a8859313d61c7c6c98d7f1fe236042c891a907be005400b83ef024a08b409f8239047e0214607471f8eb6019431a8637062e2bcc0958127002602bc058813f045608e411f823b21421c7c8e686470b2236e424b8db093d7164c2a880890eb6019402880b5012a19fc3bd86f30cfa) (q (ReplayFast.packedGroup 6 0x29dc1ea8a7280db098c03640ef80122fac049c64717c5023e883807480db17e42f8863700da09a437b816f02da33cc6c08d111a72364c63684970b2215ec6bf85930ab6048457f406da14617f42f8808f05e209a437b809300da36046888d9318da164416c80b100aa00245e586350c6e29fc558811f10e243f407786930e9e1ad482881cb83e60182036c5fd0be20bc431b831700da347463c8dd300aa065c05882e114fe16bc85581e080db17f42f882f100da02ce16a80b2823b13248e182e11a5101b618b86350c6e1f2c53b8a7f07ae25242c883d9016234c40cb8def01de1a4c348874f0ed61964360869b003208ac091802900da08e409f894c81670b5c630409384d21bdc2fe85f1011e0bc40048635178634e46a18d0918ca354c02a80b105c210d404991a51bde03bc349874f0d6a02cc7e08cb90132301c01e80611f9e07cc064cce50326076a059c635091614340048bc30c7617e42f886391a8e14ec04e8c07007a02cc20e8fc300c2086c2b940b3807a062404040938bf217c431b8d410af611f41878a7c811f023c13486f7016603fc04782690dee032424b83af016618d408e8d81198246dc6c98591210a024c4588143181d047624b83af0dee428c08e8657062e125c31a8637086a16443ee8af309920a0466a877b0cfe025404c80931849047618b8497075e18d431b8cdd23824214049887d028630aa064c0b301fe17c42fc857b016618dc0648d811a2235fc6c98c150ab616440ea40c98be217e42bd8637062e032468e8db11ba6156c117829b15ae0d0407a8a7c81930c5c2f885f90af618ec31a8637023a1434247853b019237d42c88aff0caa34b208ec317023a164432391c4823b17c42fc857b0c7637c4264811d019214dc0e58de08def445489c455985aa34c20eacaff023e421446341cb8c6a18dc18b864715da145466e411d8c8e37d2064c21b0ba21622059c0090c6a17e42f88637177e2f2c5eb8beb062e16445798fc7092e15ec8d18bd2811f00245e180ff1a8609a46a984351a1201540048bc3214632e404780950132301c049c03d210a01841489100811f354c21a8d0900aa1a043b586e12392125c6a0837b08fa0ec202dc22b0026065c0958d1d099234a2004c09304e218d431b80b303aa024c02d800904da3252004c11d00b6326464981fd0c6a02cc7f88ca107a2024c37b85f90be2252c04780090af6156482088df0d16417489e40b3812609b431a86370e3e04f400d802120a60474049805b0dee252c047800907a6247484c868b0f2e279c0e582bf0166164411f8c18816718d431b813d015641fc09f90d1023a02cc0468c3716b600b4064491d8166016c37b8bff0b224252059c0b3012609c4049891d139e099c4dd49cf8142024c02d9130923b2474049805b0dee252c2d8808e929709d4049491d812609b448e806700d2350a48ec05b0dee0474049871f04da09d41e9808f00a2025433e87790cd62d6c2c8911d1a391c7e049826d04ea2b8208ec2670127016c31a86370126326c09e8023123a016c04986f7023a1946688855184d634e42c882731b250476034805b01263fa464d86350c6e04f405c8c3d20fe04fc08e89bb1fae355c357866d0ef619dc2a8817502ce362c66090ff2132303c1f980728aa304740498d5700b63fa464d86350c6e04f405c8c3d13761abc33587790d1a02ac8d640938166024a0eac13d016b008c1f640b38c6a3fc402d8b0100460dfc8178c9f07763282049c05b0dee024c059826b15c2414c4a58093016609ac57086350c6e04f405c80ab023a26ec82980b500a201642a88db118f2350c03381d5012a368481c8dc70ca237322a8c093016609ac57086350c6e04f405c80ab023a26ec829805100b201a42a8809521f610cc21a84291be23784328cfc10916043a2a8c05b0dee09ac57741d5a3761a02059c0b50126047402d86350ca2414c83f80b302e605a404481d518b102ce08e8093016a19444dd90530aa22e0c05945518126047405a865120a617f42f882f100b61bdc38f8225139e0d6c219843507ae10a42a88de0939f40f411c80690c6a18dc09e80ab20fe04fc4dd905300a2025433e86810ef21dac33a866b0d22273c4f28af1158601c4601805d04a2435a578c06900a20254340876b0d6619f43bc86c50cea08e402d86f703fa0a2c82385a722c641540ef83d5000a064c170807518ba09445f949e580a231a448b8d0c8e3f18d431b813d0156008c829871f15e1194602d8caf15c232646518ca1192601a421a865102e6022424b8c548ca307f4050805b0dee014431b80950cfa1a043bc876b0cd61acc4f28c5505c21d2c0ed85a7032219424f2c1fd0142016c4f280b70d5e30ba4f2c05b00a245f402e8c91005200c40ce802706fa327a05ac093023a016c37b80b504d62b8482989bb12962b8431a8637027a02ac82983af21f6016c37b805113ca01a404a8aef8d021dac34891ad1293252464549e580a2350c63c806720f10f4e6b18d350b2235da05ac11d012602d431a85f120a60ebc2fd8aef0126047405a9053215902d61d785f10bf215ec87d805b0c6a18e46578ca31926156c05a81690112323c7e085d7069208ba05ac55b00d2016c64c81fd0142014416a874a812709cc1e9811d00b618d457a9053012605cc0bb816901122e0462c848b1f82) (ReplayFast.packedGroup 6 0x18d428681cb0d4a1a9c3b5874f0d221a0c04a843123ae02c448b41cb8a1e0612077c06d00b6231c077894d0b2600f44cc816f00ca029402a8435012a19f43bc86c50d421f2c1b081cb00c207cc0c291690a1e16ec22b41cb886a01540b780651bb616f40e5910893331f2c6f848c786e218ec0af88c7129b1f2c66a48c78c6e0d843e58c251017050c187887686b705bc004863b0c6a2f1c6868cbd06b635dc02a87cb1ade202c01e850d097614ec4a688c7092e31a48ad8061016207cc83948c78be217ec6af84a30ab643d487188c6929b18dc0c88193046e094467448c780aa473a405c05502de01946058099012a1a043b586e11bde43cc63447a980da016c13b471f801218dc5f58bc3176e164418b91a080b709bc02d40e98d6e1c8c34a80e88dab00f4342c57f00c1016e03685fd0be218dc02d8d631a860c5c174836d21de0a061ae8a70824f02a42168094823b350c6b186390c6e477a02dc06d0c6a049c1408fc10e3e253434287a913b2253418b86351f8205bc264805b0ef61b541ae86351f8205bc8bd80ff0239016e03286990d7a231c02d47a98c6a3f0403680091f8e2762342c31700da05bc03286350c7218dc12e880b047e026c4cc87a9134213241eb8d29012a065c342494d8c6a3f044a5471f8c6a3f0438f428180da05bc03286350c6e0dc41408d091a1a32dc18b8361014a1f5c56c8ad107ae132404a8d290cb719f428687790a1e4832140c06d06e2049c0b780650c6a0154140850d0a1e149432d894d062e065c4e789e5007a276453b8cd306ba18dc56c83d5159a104c2268cc50b720ee466c8565199129de02a863706c2029456c83d507ae2b3422685b900c2155c0f9905493cb149400486350c6e2edc5ef8fed06c22b6456883d507ae2b346f7841317622f3c24b83b917a5273e036812700aa0a041b886350a1a143c32d894d062e149465e8d6b13b20d7c31b8ad907aa2b34209844d1ab616e41dc9192929b18d428685250a1e0dc431b8d351972352c1b080a513b2253456c83d507ae2b348f684131a820ee469e494d82de01942fe85f1023e060c353874f0d0602541eb91f32252237e24b82f08cb701540b780650c7618e431b825d02be253418b8197139e237c4f28bfb047e026c4d0822b07ae196a4f2c9e5062e237c31d815f0c6e0d84052919515b221dc11f83d7214a37bc07d8bf293cb002431b8bb723ba2ea24e7c3170c6e32f4605814306be21da4a6c16f00ca18d469a8c071972050c04d83610306225444686a707ae445a23ec68301290a0602a806d06e205bc0328637050211f418b894b13b2132466a8361014a2b641eb80950d061d3c36c89ce92971f2c6b7447d80d610f48e989d8850318ec31c863704ba057c140831708fa237c2648cd523ba309246fc6350c6e2b444cc8361047e2fea23ec6350c6e32f46058d6f0286132443e42818c6a34d46038cb91a9a050c1b084c91119049e036816f00ca17a431a85fd0be218dc14081271a423424686842901520c5c23e85930a1a149c46f894d04720ba41b6863106ba1f5c8238a71123b0bf456e48df9a1a3424690863b0c7218dc12e842318060fcc11f89968b271f2c694447d824e342418b806d1a1a18ec31a863706e232dc1b08ad10992164c694412780da0a0431a812708fa1434293891d11be252c4a649cf85aa45ea4ddc429155d25360c491009297065c18b805502de01942f485fd0be218dc11c822b0d7e1af417486310ed61dec16a86b30daa45ec82883051505237e69a8d471a9602a446f491d8c6a143429384fd0c7618e431b825d0846247418b894b1ace307411f89a113320f544cb494b8852252c6058c21015237bc5f983bd20d9252e21483170c6e02741f98def132e08fc86d491d9a6a301c6a38d4b0136237e21491ed077a350223ec05502de11f438f8317032e1f2c6ed842900ca35bc05480950cfe1dec34c86bd0456231e11c9101207604fc62588b1815e048a38fc7cb1a9911f631d86350c7218dc12e842308fa0c5c405871f1ace376c11f84c91331202e61287cb8992276238fc6350c6e0fcc4cb8adf047e13246b7447d8c6a17f42f88637180e35346a384c907e62b7c1a382e91531049e03682810c7618d41b8847d024e164e6e5850c824f01540b780650b260c5c0cb871f0cfe1dec34c86bd045608e4880880b027e049c09180b123851c7e38f8d67199e376c052915c8e3f10a404a80a9014e32f22c9c63b0a6e18d469a8cb91a9a351c1b084c90a2a2ca223ec06d06e218ec31a85fd0be218e4211815f0b26143429d848f05e211f22c9c63904ba18ec31a86370a6e1c7c18b8593099221f456f8aed15a22664037817d17f51c7e31d85371a6a301c65c8d4d1a8e0fcc1b08515161d0a060b7806500122efc5ed8bc3178e01540548429062e065c04a867f0d061dec3a786990d7a1b641158239047e08ec5d48bbb008e0a0481d8bad00fe02bc09f812285030c5c0b780090c7618d45db828106c214348bd853b05c2123c5d846578b22456223ec63b0c7218dc211815f0cae0c5c0ea871f05c2348465b847d18051c7e31b8c5918fa11f45f946579a8e32e46848c0718ca0fcc0a182e110c9195608584a08b2718dc6128cd51bb611f60a183f310f10a0631d8537001218d431b8fc717c62f6c5db851515d9075631a863714fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4652165c2cb0121064607880c281df0c5c0b7826b214617e42f8806103e6084c1058571032203bc2c9c63904ba18dc6bb8cdd13ce46522acc19b039d08be1b8826b1a6a32e41b0822f007a01841adc2131aa108be65c863b0c6e057c4058c068303072c02d808906e202440b7826b0c7208bc18b80e706b6084c105825b0302195c2c985588caf10a421a8de08b2718ec31c8083220210740ae837d01aa0ea22acc05b04d602241b881cb045e0c5c31d86350c7218dc21185590fb61f741ea87d88ab3016c135808906e202441ad820b042607cc0e5822f062e05bc851855903d208ac6fa41818c72096c2f881f3214617e487d8571032206042accdf501df258c077435b80b602241b8809104d6072c11782cb862e039c030422f8c72175c31b8d351aa632e46a383610b7a0c3c56d41cb84e6016a077c0ef039632f404d8bfa8397029404c8c0a832318dc02b87d72166357a0c0c63b024f17c42fd910102ba421408484a281df025433e87790cea03bc65e8ce91816050c01a824300e103be4f38cfe81cf18ec31a86390c6e00fc01e90fd00864294212887d11060f5443c409184d600245e382730e3d0226132805a80db00245f3405b8c6a17f42f8863900da016c64d8ca3193202440448fc101ce32bc2eb82e906da1562073cc990c6a3f0465280091766324c02a80691936039c4dd817301fe3152044c09100b6328c034806d193632ac0448647195d02266558009176632646498c9b0bfa17c42fd808906da0ba44ec835d05aa13fc545853101fe1282044ccab1936022464980551932329409380e78d021dac3598c9300aa326c88682d520a2072a048c05b19260154651806900da326c64c91390c6e0dc4647816906c2029407380ef0dee32bc21a80950cfa1de43628091208e45a411c85a7046e064482a40ef9936324c89c85fd0be203bc21883d71942237c37940ef814a05a402a8069012a1a043b586e101de02940b48055012a1a0c3a786d90cfa1de4362836122d242a40c081cb84de32520c0ccad00122ecc89c8637044e08fc1a58adb17ee076436a8ad681df16ec2dc8cad0aae159481a8ca081cf01b402d8c99191e029464d836102d20dc46498055194601a42fe85f10c6e32ac86580950cfa1a043bc876b0d8a1acc174910d05aa45a4538874b0b76465c2ab85b9195d02460048bb303ea32448628cac80b701b400486350c72019402d8bcb1b0234446ab8055012205e407781811f8243fc2eb81cb01ce26ea0e5cd931a2217e42f8816d18da125c2bd8d7f2336156c090822e830300245e58d110bd218d42fe85f11b1613246c782e9218a041467682cb187a0b141ad89f881df34446ab805500122f2c032818103f603bc0b681ca81df18d4286850f02f243fc054842900122f2c4dd867d0d021de43b587070dc203bc67f844b031208e41f985928303355c6888cf31b160db40c087630bfa17c417484c9086634440048bcb00ca17a431a81970cae042c3188b8515662cbc17d8b888caf34440fd805500122f2c31a85bb0b72155c82a828515120d6e16c81cb81fe31b20c0cd8b19e600245e5805500ca361409380e78d021dac34880ff18da02c416c80e48123016c688806d1aae01546c080651982059405280911b26444c04a867d0ef21a84362836703f60a3c2dd85bd1b0a072c22b40919aae3304052816506e2344402a806506ce07ec0c08d8b012202542188d7f01ce065c3b140e780aa0d6c2dd80e68123029433e87790d8a0a3c04887628303019431a8637086613248238ad1165a089c3b140e7814a05940048bcb0c6a143424b850f18da02c4073868d0ef21a843628181051604fc0a182390b274404607435b82ca01542dc8557092e077463686b701621c8c34a80e681231a043b586b30cfa1de435080a502ca18d404886a481df10a42dd85b91b1e155c2b29170812301542dd82830b72155c32f405b80ca01b4004863502de016c077865b1f8202445eb8d1d1ac6374c6e38055085e02a404a86810ed61a4407f8c7921de4512048c05b00da18e431a80ef0cb63f042eb85fd0be20db4048835b05d215661ae85590c6e2b6c1a38a928ab316a4893435b86da18e431a8fc10bae17f42f886371a1a0ba416a835b22560cfc2c941d5867e0752115c637062e195a048c16f00ca18dc6bb8d311bc2015421480a9012a19fc340877b0ed61a6435e86b3045615641ae81fb012244640ed422b80122fac0b780651aa6455c0cb822b047208fc6159101207604fc4588c528f53002431b8bc317b60c5c2c8912c8cb7016c8ea865b00da17f42f8894b0f9634a4174835d05aa0d6a049c0090125196e036836c8b2716a4540435b8c6e196a08dc63707a6453c8ac40ef80da0dc402d816f00ca002431a80ef17ae34746b18dd3199601541b080a5234e373408d806b0a1a072c353874f0d061b2c04a8b3f0b5a07cc8b4411b9ac6332c05280650c7618d460c815f0286225428685b10a1e4222077c06d06e2016c3d4835b01de046c1ae8cb70bfa17c431b8593092e0bc462c82e10cb70c3c538459399ba32dc2fc85f10c6e15ec664855b061e2b5a08dc16f00ca18d41b080a50b2634c408d850d03961a9c3a78683012a014c4c6849718c1164e052836102de019431a80550b2610d432d80948d4b072c286459380aa02941b0816f00ca) (q (ReplayFast.packedGroup 6 0x1540b7917b01924142059c1fb016503960b682d90f550326359876b0dad02ce0ff8e48812b099c02d40918dba1bea044c6750ef21a5a02dc0090bfa17c431c863700b60464829808906da0bac3a6809117ae36046b18c7922ce0d74538809504d6350c113812704ba41c412d40958bfa17c402d905305d602241b68637012231e48b38d631b020d740b9800917ae18d468e910f04560254665907f027a053c0558c43212633dc10c8dd0812b02440448d63221e34741b685fd0be2016c82982eb18f2459c6c0835d0c6e29c43e6817300a604643a680a5012a350c81e8239216a16c41378dd2812b414411382e48123016c08c85fd0be2414c175874d012a154402d809121320254607907f029e30f401981191fd2014c0448d5700122f2c09f80691a220b640fd80b3019234e481e91490432363a064c09b20a208fc33d40b3812a016c00480e517950256048805b20fe053c84c81190bfa17c482982eb0e9a02241b6863902fe1d6c1eb83d5012a09ac12e80b30192039c10589e705ae049e31b8983023b0cfc4c040e780b60224048817f01cb18d431b813d00360182064c05b20a6022408c85fd0be20bac3a6809504d609cc1e940b38c7209ac12e80690c6e31a46168bf318ca0d74019809b047e04744ca8349011d025602d81190bfa17c482982eb0e9a02241b6809102fe18d484c863b0c7217ec059812708463f0432a409180b604642fe85f120a60bac3a6808906da07540f980911982355c328836702323fa40b3805300d21d3431a863705b22a2453883d7216a08e4113903d1a7102460ea81f300b602240738069023217f42f8905305d61d341b6875b07ae0244135820b019240bc0b981190bfa17c482982eb0e9a0db405580b901ca02546598c3106ba0b5c849409582e6014c16b809481cb05cc65e8ce918760b5c0c040c980d2414c62c8c6903960d8408e409180b617f42f8905305d602241b681d501ce032404840958c6e02941b09047012a29c434082270ed630dc34880e48193414c08c874d019204ec31d85e90c6a17f431b907f027a008405c8163059a01f40e9422b85b207ec47f41d580b6022407381d500b5039e00480e71795068e031809b049200d4038409186e2414c2fe85f105e201a40f9811903461d6c1eb83d920a602440e586350c6e04f405580b9045632dc6598c3105c2064c01b81db0032197435b422b8c6a18dc09e80b920fe04fc0b99053012208ac0528361211508ae0488d0d187633a48ad819320de03920e5d05318b231a462e8169014a0d848238239047640f4632417f80d241fc0a7813f2132414c0048635178e2ec45be8ba9175a014c0b9803302fe01c433b877b0cfe26ec04a8bdb08663f045f1417f801208e411f903d1785047613587e704e62522073d05300122f1c7f68bb1176e05cc1b090d1175a02b400490531762014c83f813f20ee05fa072c0ad01c90226132805b20a6046400485e90bfa17c41788089213241fc0a782630456039c7f48bcb1a22303c61e8d39042a439c1668ced22920b6414040e78c6a18dc09e8263015641fc0a7909902321d34829863b0bd218e42fd80e7217609a40e58fc1021612041658425023a4752165c02300360ea20e5c0b303950a0616289688457016c82985fd0be20bc431a8637027a006c08c874d00c2039a0e5c0910c7618e4211811d1a86374c63c8dc71832019c0b980e5085e02748584127824e1d6a073c00917ae2f0c2c8826917d5022602d80891b02098c07340ed82121282073c11920a617f42f882f10e9a34e42c882691b25022613180888193039c3ad408980b6414c2fe85f105e20224115821b04d208540f990d11ba2414c04881190e9a25240b982d7039603b4349874f0d6a4144064422f815a424a115c05b20a617f42f882f101120756030813b807e18ec31a8637027504763ad894907aa04741708d090b2234c20e5c2d702e632dc61a8ce122a206061af909281cf0f5407382d70239049e1ea811d83aa2a1208dc0411f9d039e6308c5906be0b54542409180a60154630408982321d340048bd704d22fac2c882631785016e02d826b011209cc37b408980b60224073809081270c044d540918112016c1328d5704d634e46c0863904e6364c2c8809119da096c11d820111c1024600490c31795022608e83170112024402d826b0bfa17c431b8093024e03fc17582730236072c115818118f1072e31b8c8b06ba0b5c5384181a2ce0a02093c08906d9024e044809100b609ac1398009178e2f5c31a863917d6024c7e085d70f51047602d826b00122f0c1ad80910012016c1358bc3011234d42f485fd0be20db41ae80ff18ca0bac085810522ca18c41668a9511fe0c0c4f940ef81a64062048c05b04d6002431c808901222f2c6c08d571a7209cc6c9859101ce018401f8041007a43f412d89e7214a210a073c0091796084c6c7409181120dc402d826b001218e431b809117ae358c6658d43023a0d8418b803d15b209cc6e985a90b5e2b6c56b86850ba90246044837100b609ac2fe85f10c7218dc04881cb030208bc18b80e701de0184109820b0baa096c229812722024214175811b0456337432b8d04824f09ac31d86390b26109411581e91f8503be31d805b011209ac1b88091039608bc18b80e721f603bc31c82cb0416096c09346578476) (ReplayFast.packedGroup 6 0x339627c842299c313bc2598bac99bb116c23b4cd987aa166a66ac02b00b9334e0d98c3c999f15042a74ccb82360dca664c4ff0999331623284e49983061c1b746678cce11da65ec6db0f0924d64a08395126906ae07a845d08fe3f0c25141a9835206ac3024cb98e2e1c9428d4cb780ce446a659c43106f60ec436f83e0995f10d41bd855b076132b61f383ed09d63052655c06908661af2652c0d705a1328e309864a994317442294c9f993e393c0ff8f18993f07ec1038e388eff1dfc3b64c9b88ca2bd264cc5410aa532562e08c938cca1dd2648c3c9078a3b8a647d14b00e11156051917c882f105c041859f08a9322e05f813c9913014c83c4c85809e009a640c5490c4218120e5c28703962b1a63ec195047608b263cc5bd051d31d60b390ce98e3165c636c33d18d308941904c658d661e2438d86a50b5216542ee864898c3089c2d48f3c98bb0d3415a832098b314142d8864898ab13e403e816298a711248004c4b898618ca623c18d17fd310e43d8335159d30f629f854e987714fc2d5854f0abe30de341872e986b1e0c29f8c318e62153a617c6b70f1130b638787849857130c2798534984b034c1664ac389ee2b0a610c0db059930762778642983313bc23f4c1588ca1382607c0b90269302e2d4864a955f1d243558aae980f117c23f4c03870a0ed25ffc37317f7099c1b74bf78a9a2fce36a8744875b01341d343a38746007c1d64beb88120dfc1d24be78c3640225f1c4ff0a352f7e274845f09012f6e3b7901a97af04c4157832697a71c34398854d0bc211d25e7c6350c852f2e15782ce978f0abc1664bc38da61c925dfc0f50c46129a5ddc62305d52ede15185d4976711742414bb18d4a166a5d6c45d09012ea615682ce97370d345c2c62301ea0baa5c1c60b0c852e0623b86af0eee18a22ccc5a90b312df60c5836e96b713b457a4b3f8e4a146257fc62301ea12dc2504af582621382579c4ff099d2bc6151837295df1dbc3144aed895a11dc23a80c50722058c2138179087a147a570c45f09bd2b7e2f68642958703542404aaf80d2018c22283fa95330a841b94a8185420dc253fc2af064129de15085d693cf01a4031899893cb01a4033898c93b3037c16849cf8ee21d124ddc29d06d9266622383fa931b15042cd44d188b613424b1c0550dca43a483290ed001e07724a6c4eb09c9252e2af86990cbd25260248080922f0fa41f6837f1fa9237e051809701423aba463c60b03a122c62798162901700f404047fb817a04d23f3c5a108491f7616b90688ed3010c3b447db86c205a417247d988ca139c28584de8faf123c08b47cb839a073c15882cc8f5704d409c80c109bd1ea627a902a8f0313dc321477d87120e1c302477b85c202b4074865a8ef307fc32d477388ba11fa3b5c6db0e32132a3b4c21b00c11d9e1568fee8ecb452c039476385b2196a3b0c6b51fca43322e7c5cf0c851d76294818e8eb713d432141b9806606e23a9c04f07491d46016805c8373090c0dc474f87020ea232bc2d90cae1d3681f81de8e5b1cb432d474b87ee01ca3a3c4f509011d067f280188e7f172c321473d86fa0e9239cc025074d1cd630386428e673f840e940b182da02c4189472d8d6a19f4183472ba07e195a35fd08d0cad0e0e1be83a88693019c11d819506910e061c183810c09095e12b86428d5b19bc02e41b9832a0b1411681b90d5a1afa391c02b05c91c7e35b85188e3b026c01a82490e0d1c4e832867300b90bbe5cf865a85cf0b9c2fb82ee8d831b048af834a8303007c0c0470780c64302047c063011d1c1602a90548e07059c843449f893e128237fc0d71f951bee03391348def01a469246f38c6e3fd2378c16722e91bbe03191da8ddb00247e346eb87923f9a02ec05100b9048e032812283b701540ed407580c601d2116c06704590496032812482570194095407180c601c21eec06907b90ec602b83b083c301540f041dd80aa07720efc05503bd03ae02980ea87b701a41ed43df80d20f7a039c06300e51b8622383f88463019c11843e180d20f8236ecfab1f511b6e3b987648db31dcc39e46d78ee61baa36ac7730e651b4e3be86fe8da31dac36846ad8ed61ab235ec77923311aee3bc86f08d6f1cb439546b38e5a1c72357c72d0e251aae39687048d4f1cb437746a58eba1d1a34cc75d0e7d1a5e3ae87028d271d7437646918eba1cd232cc7810cb11a363c087408d071e0439c46818dba1d4a33fc7230ea119f63a786d28cf71d3c35346538ef6194a33bc77b0d5517963b485e48cbf1d9c2f246598ec2179200cc6590031194e329801885cb027c02882e48cbb0c5c0b7834a8cb7015482846578162014c84d46558c3640b2328c04f1f990b3e30582ce864718dc19144818c121202270c63509c1138e31a84e289cb18d427244df8c6a137a243c609090d120e304848288ff182423f44858c121212166c60b05990b4630582d08c5f181c31743258c6e0c92190c637064102561e880948c5b1864316463b8c163f8a31cc00917b518c60048bd68b2700245e9455180122f3a1ecc009178d0f5e0048bc287a700245d4435b80122f2a1a4c6bb04590b963fd805c85030284357422b8b42096a0eac0a506c20a1a064c2d50191072e85e86bc830300940e9417f8a62115a09dc1fd2305049e286846509c9039e39186da8193))) (q (ReplayFast.packedGroup 6 0x3f9a87fc32f109943f619a8856a1f743ec19c8331111543ee4288335143943e642d8335144d43d617b8a8ca1e70a841b650f185ee2a9a877c0b901c1439e0be8b44a1cb28a450182fb14dd438666b8ded0a2a377286fd0c121bb0ce4195887ea1b709b41b650c1941e0cbc42a487b86560ce443d508b90a20cbc5055089910e0bdc430506386560ce419888769feb0bdc5484fe7909a0cbc5034fe394220cbc42b4fc7866a0ca44254f45942a0cbc42d4f4190be3bbe1978a189c9f28ac5138a23203615044e7859a9b8f10d46e34dc38c6e370a072c1ff01c91c1e04d87069aef184c7fa4c79815231e20d5c4b70355326e05290628ef705cc3bd4229814208a2615c43d1f8d01d601a80748ca701543294af59fc63f9a557c5a91aed203e0c48c2a900302948b446f788621bda3fec4e921111fd6027908a8fd313e472747df8682405a3e3c4ed19351bbe04b86ee8f5f3d147a083bb1c811eb62bf83b48f4f0fa41f3802507162bd411b4793874e11fa394c0830dfb007c1f3451d8c82105e09883fb89c2180c193425384a61e9c19b83fb0f8e01a4031841721821eb220bc7c700d2018c2cf90c1100d0fee407859f0f5d094e3d387c70c8201940348067155e1bf427e87e90fea133c3fe83fb0d2e1ca419b87930fbe1ebc098850b1002111c28e817902be094c03b84171ddd434e223851887f72abc03487e90f8e190403183fa8feb2abc3e3864100d2018c38d869707f7279c1fd8801087a12ec29d818b0f251bf63d386fd0fd32abc19887e88dfb1e9c55787c721a620044f386fd0e2a436c3ef90dd0c82019403487f509a2326c3fe50dd955e1f1c4f387df21b61bf438a864100ca01a48448af30ff91f7e19587dea1b72abc3c950d984f20dc286bc29d06e11e4e19c8792a1a71904868c4bb2197063429a4aafa1962abc3e350cf83163622844c13121111f1e3e387f10b420cdc3d650cb80d2019c2cc50c7856a0ba23f9c1b50a9d1f1e19b87f30b421f1c3d750b384f20dca3f9c7f30f8f27942a087450daa0b042a747a78f8e431c3d387c10f8a27942a090b30e89431e03480630b42431a859c6d5048e153a3e3c06900c642cc3e3859d218f1f143de87c1218327943a486ab072a0ff2859c7c521661f143a187570b52170285ec53f1b0134762c08d1ca17715046c050b393ca1f02858c7570b8142b6010801b03a142ae0cd81f0a1530b6484e50a58c0215da389c2d903fe02b401690a520d2023438981dea14b07fc3a650a38c060bb2850c2af064542760c981f703b5426e0cb81e0a133012c0704c4398860ca4197888aa12f0e6c64c502b86720cec4bf4fdb89de12027e3c3bf20551bae7e38e770dd639ea7e3cfdb1f8d4256311849705d93aee75d8e67191f00ac64744d99a821702060c0c109b1424e0c981daa11f20dc41f839b1071422e10b824d033a073a844c45f09c1421e2a580269f5f18347d78648a10b15941da4c8f812e323c02e507d813e017283dc4db0a1941e683c907b105e06d441f507b836206cc42b5079902a209c0db88169f9b13cc7e65077805a028402e5075809201fa839c55b03b941c627c8162a0df116c23a506d8e4a147a7e5c1931f95415635881dca0a7136c09b50518bda179c25350418a56190a81ec167014a322281ccac70d8632da81ac1790a3d40be0ba8312a0573e041e28f908ca7019c0cb8652811300e40445019876e3852378cc930b7d198617086f080eb092403a444b8cc2112a7fac5ab0ab93fb62f984a69e373c6c1e54fe9814207f435e8c890cd6000c02e4fe79f020f1c7c94fe387760f047c54fe19b660f146ca4fdb87820efc7ce4fd7832e1c120d5c62303553f4e1248cfe9f9f39b41dc8e66802b00541d84fcd8b3e190a7e5c1f50e0939be30483a887eb39bc1fa8e009f8f3e441e48f928cb319643b646e38dc643a47f290ed001a0c4a7d5c5ff0be6128a7d4c60b1f713c6e35387768af3471c35845758af217cc2ba4f0389ea2eb2767ce8502ce3a02757c60d0c91393e2d0807d084d1b7e1bd8caf0dbe0f6a724c37b07b537d60b6907a9be316741f34def8a7e15326f5c4eb1705378630d862e81d303a40f04ddb8c9a1c7e38f87889baf18743174b3f89da190a3a5cd6f167d049615a8322811302740b8814509921d2c04481249ba713b40b14dd1832607726e6c16906be422a092c0af028a049226cc4d90279371e1ee85b50cfe1be26e1c07f1f72020a6dfc05302ea446a6ddc15100fd1f760b980ad0fb936e6233838d0c0936d60b990689b631a042da4dad8c163f4a6d2c6a50e35368631b86429b3b11841d34d978732363e2a0854c9b1703d43118d849b1313cc29b4d8588ca137c60184a69b030e542a64d7789fe35dc2f085df0b2a41643244d7789fe31946a84d738a9e178423b4d6f895635ae1cc8bd29acf19040af815d008a020a6b1c54d07f2357e35587369ab7188c24e4d578b5215046a9cbf70b29354627f84ca9a9b169c2a385949a97168403e825c9a8f01240434d438b5e157a6a0c6d50eb134f61c884829a7314a42284d35820a0dca698c5911e3534b676782d91e0534a60d985549a4b17441b94d21888a16fa68ec6190c5d346622185189a2b130c8044d1189722f9a686c2a31ffd34260c6836e9a0b3eb43254cf787361532679c39b19db1794674c6af08e9) (q (ReplayFast.packedGroup 6 0x263419b8745211e0c3a924c337107d2fce1fd822507a20ce45f95247856a0d341915245869a490e31090c697e72fcc920c33b12f52fce19d897717e625ba91fc301145947de8458a49238747dc593508ba386422a91ec1af036a096c14f8932a46f0bcc55d43fb87f647f41199236a4770c0c4955239860247ca91bc29507ce097400f8080a46b096c919c25d2463011c040522f8b5e2892916c39b24571534914cfb72035489e357847aa44b425c911cd5f07f948865e98bdaa43f0bcc550521d85fa23aa90dca1b05f627d2885c3012215486617f893c96270c0458952178606249290ac30511d911b6236813309c1484e36a8d80a4230bdc432520fa412192a906d00d14d9482e2d78ca324130cf41b6520786022c428b9c57d22e54816427885717e70e6c5f952038c6e0ad46405201870a0f9a8ffc603064547f627691fb826213842f68da0a3f30c0455551f785e62aaa8f9c2ff12ad47c61798ab4a3df23ec17c8a04a2af02d48ab840b052a09728abc0b522ae0c9c2f78da0a3d718343098b98a2af0fec8ab42578c6e0a8412d825d0816095c1f685ef004604dc19343fb816a13ac1fd813307c60a548f5825b04ba067c203832123db09d42eb51eb852a009c03dc07b04b947a631b86430bde0d3c19051e789ea100423f846108be0fb28f2c6190af5478e30f857aa3c3175c14f858aa3bf18246d051dd85ee0c0c48651dba03613fc3bf51598606242a884d159168543e688490f8a3b30bdc55f45998e8a0c3e36a8d8e816b16647f8830f09f201f411980b5027a05840af91d781f2041c25251d586620cac56e51d3968a0bfc4b351d1860a23ba8e7c301239b0c0c49451cb8cbe28828e4c01f03a147160c38370a3870c048dec2f7150d43d618090f4a3730bdc54451a386022caa8c7c0f90949459e2338026a253116c27f916d0e321c5c38787250956146c23b8179018a3152889c2fb144943763468754a18318541a0864aa117287417d89f69f8f44a45114f41a34628826c9c2fb13f12ec65328bb114b9356e0f4857495db1774314487d89f21dbc3bb870d0d6e2bb232fc45b09f245b438c87170e1e1c9457643118732459a187c5991fe208941e882331e8a0c3c43d8339065621f4188854111010c4622d832b0672166c3a287490d6645b486e8fb5237a221c30686db231e0aa42548d5b10c10c3e7e3910f22263d14137822507a2422c7f1845b0a82166c3a486a50d6613448dc884b061e0c4432f85a9155e18346c990c11e8247062788734a3730f4488982251e8a3f8c2a0859b0e921acc26887450e1e116c0a391b89f8f444c7e38f4504de08941e8908b1fc615042cd87490d6613448e1811f238221328e1ca07238345b453b844d2181444e506832f10a53d168898f44a37f187c24e51bd897246ee30d849ca3730e6423c51b783ee157a8dac47923671abc39b50db8542436a8d8c45b095a45b48c78718a35f216419a8a248bff17fc2f9849ca35b16ac81b51ab817a04da8d4c341140144468888a58a34f0c0459051a585e62b2a8c6c45b0e8a1d2438786b32319468e17d89faa3430bec501519f867246761988898a337217c19a8a2aa33312ec24e519788b644f423b5195a2c2406a8c9c33d0c954646254849ca31f1c3c1618476a31b13440a3847697632ec48b6518b86022cea8c4c33d02320c8a8c1c3b90ab945fe6d2916ca2f71d5c2df5177889216fa8bac6130b5619223f9c5410fe545c68b88b74a2e718642b851718b562dba5c7c5a90b5e2e3a5b8c5a90b5e2dc28b7c2ff12b945b622d8d50a007116c6a884ad200545ae2348604a00b116c80284d0a2d30bf44fd5167949e2964536845b095a45966a89005a00a11d25f9c54117e615328b1c5af206d45861cc8bd30edd400e3069002a2bf013c1d44b87970e2e428aec2f3154d2e1e27f8b86a2b708642ed515985fe0c044b2515787da008c09b514f86022c8a8a6c2fd125d400e8018628a28b15042cd8745223b1b546cb50898b061cd420185da9c9f0c144794bb18a822ec438d4599a112393c8a2911d229a01f48ab914f044a0f440d7832b0b31455e19591568b330cc456d859915a9455e1988ad8a2a312b423d514f84c609828a6d11d1c9e451403e914d04c6098411283d1035e453c1948a290b32288a8a7ca17142216662cc854122194536513832914293ef647482fd13e1393e8a28fbd1c9e09b4131836d229a0cac1988acea29b282c1948a1c9f7b13ac7de4e4f87c6451403e84eb0c6a08941e8812f229a009c136826304c2071402787e9089a0db432186071c9e0cac198891106062b72727ce4f0652453c4744e4f944212ac727514f860a28625f9cbf30b3545360ce9149852a09828a2c4eb02623ef67de84e0a26344c45b6513f8b523eba89dcadf09c14226844913aa27b1abc3bb901aa27713ac27085ed179d44d62d49036a2630c0458f4ff586023fd2896c6a50f0e192a894c2fb13f9422689482330c6a13ac3fd826b04da190c2f785e705e24222895c8cd018e2de2844c60706560ce48445129846644747f351278b56328a88ec26d04c60db288cc3390662223a88bc3011665445617b8ab695732e4417b8ab898eb014c63a511386560ce4441510f90ba0cbc50b49cf939e4092886cbf30a9d442e181892ea2130ce41988894a20f0e6464c4fe79f8e) (ReplayFast.packedGroup 6 0x1acc36d86a50f120a9c4c68c6d2045292e5258973095a473e2a0901b0ede1cc43a1854f048226328e5c3d1149a400c52a51a391ea0bf44fe4dcd87361ede902871108e90d661fe851d029a0f441ac87b706623734894c337136d37368d88c59866e26b23dbc331066e26aa1acc97906b228ac3dc87b7144218348b684ff095a1acc38b87890e4a3164811851b0a32029c6e6435986b2441e199897e86b30d64199897492f3287c199897286b345b427f86b30f120d621fec14d07fa0a8432f83e88d2f08cc6a5465fa2ae02d46a543fd8a3a053434b83fd0cbe25e445f8b350466352c14f91f292f305341e89157016a01f46a5825f053e06bc4bc8e4f22da1c6436a91069c9f2cc417f894e8cbf197c8ab80b51a960a7c180923a961f0a9c190465f829a0f448ab80b500fa352c32f829f239d0ff61e883fd161e2ca61988b34961f2c34587916d0e321c6c36a86a5131a0cc41128b19247a425a587c33116612c361988b3c87fb2c34594845b222e0c041fe8b0e96530cc45944b0d895a46c48d18541060248b45864697829a0f441f491570d2e294c8948a5c8d2f05341e89157016a01f46a5829f0d2e197c72791ca8d2f287c18288f087fb12bc1fe435986b2408a1fec39b08ea1c4434886970d4a425c1fe898d035e01ac112825e8a3b484c28e9262a44f1c548b65225889a0fa28e0d1c107d1484e0a6813f22ae0fa2844c2a32111463608c8324a2df27548b689dc8a3b0ce428e511d829a0fa24bcd16f1679174e180892c8a3b04fc0a6863707a246341f49157223a150419d92532056100c28e905b0b2a174c4bc518da23a0e6425792208a3b0cec4b98749231a1acc254851d240713c4939511d827e05341f4915724bd14764b9916d12e9091619b89c4829b44740a6859f0b3a147412292030b3e4962901c339223947ee3a286d5187944760a6859f0b3a14741228bf792e20cec42847a7860231a237ec225131909160a6859d0b3e147412292510b3e498a122c245066e09140a6859f0b3a147437e87a7029a167c5fb9007108d427e913873697ef05342cf863d0b3a19042368331106a06a492547a78672091237ec59f07a21bf42a087a707360ce45fb88409aa70ad462e834d0c3a09ac17447a78b3a167c19c88368dfb167c19c883e848b05342cf859d0a3a0f443d384dd0dfa0e6c125898d048a0904912424b8736092a5fbcbf720b51bf62ce833b109d137619d88568353188431b924718ba137437e81a92406009a3d3c14d0b3e167428e83d112ee25bc1cd909f029a167c1e8859d105e25dc4b78541066a25b41cd87a70b4a354a3d3c59f12ee16744b7854123f60e6c1e8829b0bb210f41fc911d0e01147632087a70a3947ee1cd857d12fe12bc915509f8b3e25dc2a0909f1aa531a617b898287f70764782414d829a13ac909814d18d20fec948929309d647ec455888b05ee0c0c433928d10414a4e63483fb25220c043e388aaa5231f1c42843fb86720fea947c4b116bd4a361a6928b85460db21fdc3fb18d22fca944c4b1137d4a1e15a913b8c420bb242cd05b0b2a21642e9c5a50afa174a634d13b18d205341fd84eb23f613ac94383370c6e1cd442352878c6e1cd442f51fd8a8215f42a788b90e5e1a3482d513ba3fa44ec634814d09d60fec8fd84eb066e20d46d085e7250a492a8fec301227731a40a684eb0c6e47f489d885aa3fb31a40a684eb250e113429984a9245247f2943c4eb0c6e44ec8fe8855095a48a69148d96a3fb47f442b528598ba0d3486352838ba609a42ed5281853649e293fc62301ea128293ec2a30bad31a61fd814d067231a293dc2a324f30d3c1b65277889a14da93ac29b06e531a66349240a28b18749304c69a4be13ac31b925d0c8617bc1e89145069e31a2939c44d0a6549c62d78a68a4df11342e950c784d6431a935c0f524d307a431182eca40b1a446c7441785f6288a187c96905f625b20a6c30f082e0fec0a6920524b22142902c14d07f60ce45f9517385ee2a92847c2f713090536187841707f60534902924f07f60c3c20b814d240a49ac9029201066e18dc41f8847211e0cc439a883509ae31749348327064a20c43c18601067a185432585a50b5e45cc420526b866e49aa936c301112149ae20b8301106a317492552698e62363a902c82f07a2481442d52678bee18ba902c84f10ae0e6c2a09205244715341229222882f13b420b526585ee263a0a6c3fb029a498e19c9240829b0ce40a652618b0618ba82dc5470b5e16520a6c30f24020fec1e8814d24c2135c1928327067a180415a925f0a820cec81589690c2a416c2d285af22e625e2930c14d07f618dc929c735205505361fd814d09ce497c2a0925307360cec4ba84ad2455053618783fb07a249746d085ef0642497c2a0833d24a60e6c306926107fa0fe40a6843d24c6416e82d864aa4c716942eb83690746330a930d25b0e01497e19d8976a4bb0cec19a896ca4b71b542a65253867625ba909c6071b4144ee098913a861f0fec1879253242647f492cc3371071495e1989255866e26a2909c22507a228b45228a410a8226349098744a4a70ce41fd830f17e70cec4b8430f87f608941e88bf323fa49448fe830f109e20bc42b839b131a092e3a287490daa1aac84b824b07f9494642d924f866e210a926c33724970bdc418430fa492)))) (q (q (ReplayFast.packedGroup 6 0x170a95cc2af18494ade2338604a56313fc22d82af095a4ac438c87851992408c08c833d21414ac638792b0a56b0e4420e52b1a56211da959c2af0de54ac606282cca55f0e4c22184ab202a41ba956c26306414aae1998a2a99830cf4660524389fa490c52352a98b52185432452a7a3be324c81252a58eea4a8e34c855ea3434684514469d830e2bc2091caf112090066091869d00314a8622d84cca53f020c0b0529d88b63ec2664c45b1991441e89491071455487694e82fb24394a76473830513e54a6e2558abaa5332aac17a8944a52f0c0c17b8902a52b0bdc4834fc581f23f12949c4b116394a469398a5d09562922939c4b1095e28fa931c4af1545497e92e9213a4260bcc17a8932a4bb0c0418182f711fd494e1808303124d49469138320a49f13fc527524b83ce15da924ca6d248718340d3523d855e48de06f82cca3df47bc515522d92f60ccc513522b91d60ccc467522785760af40135213921e0bfc54a51fd844a0c9262cc33118b13abe2d48eae955f0f54557471f8e3e19228fdc44309621462378c6f1203531c62a385af18e2328a8c6c5df067a165c26682252319238e06a88e2a23f188488f51f1869a33028efc5ab0b7d472e88e82f706022a2a8abc2b522ad431e1a68c5d0c46431a8b2c45b22c9470619e8124a3771884942515d869a0dba3f9c45d22b902d605a87f28ffb0cc419b89b28e6b167439a40b5816a13a43fe81a90c1236842cf91bb2482216a8ddc60909d236842cf87fd0672493a8c4c59f1b41270e1bf83e68cbf0a6410e41a9835202d432f8ff104ae0fac1c5915c8cbf02d40d489c30982197a4e1c0b509d2270a46dc1b7036a236a8aec4b5237506a60d487f38fe60fa28abd0c7064144a61989128a29f18842a58604a23b48dc59a5089a3e22cc26e1c9770666288a6adc975066628826a9c33924912fce17b830312112c6e258854f13b73edc31449c38b3a477a3f9c0b504af18242ce84f51b4106a605a860909d21ff46d0859f0352095c236d02b10bd095e0d480b509d218246d0859f0ffa0ce441d41a9816a13a43048da10b3a167c3fe81a908da20bc12b885688db06a405a84e90c1236842ce859f24be1504236896f13b6197a236c0b509d218246d0859f0b3a497c12bc3d10cbe12a48e741a984ae02d430484e91b4216742cf846d0ffa0f4419c92490fe606a492647f38fe60cdc42047f385821fca32fc4e908be197a3f9d1fb20b50d66179899286230c441ac438d8c3e181212bc257071a02d43fe83108cbf11fc5ef837f0759100e0f49286871b095c05a87fd06b1095e2cf80b509d2477a122c4e908be013c0258484829b462481140b5a23a167405a8403148a053431b824504ae354c8448aa705ea250a12bcb2307da0e2c1c6865e848b02d42018a45048a02d42018b77016a100c522814d223a095c8a7465f96364572201cbf3223a167432f80b50c6e270c6ad873508061fcc2be92828fe718dc2ce908907a21fca6add11d0b3a197c3039205016a43ea5f9d11d0b3a197c3038dc31b41270e05a911d0b3a197c303920510a2455c5f947f39386416c3a286d5066e1fca4e1c337138533a62d7905b20b2328a58dc6070c6e0ad430e86048cbf4a0432f4a7785360db24e0c59d0536175a3f9c9c10fe6235a12bc59d14ee08cc12b4a7785421a5a4e6c59f14ed197e32f814d016a48944e690fa8cbf02d432f814d07a233a42a0833116362c9c58e84ff07fa2c848d885a51ab53ff67fe901aa363165482c8eae9ab702d40a68ff105ee0c0c54389270afe356a898c2f31545400e14f826099d302d4898865e939f273c82d49db89520e54915465f816a292450e911d0cbe0ccc4b8465f816a167c32f829f23a10ff682d905907f927461cc87b690b333a439b451d836e06d446a4359a4ba20bc199884c86230cc419c8337106902d60a680b50b3a0fa205ad00d0a3a0d64188814d016a489442c89d1219e493a4e8d225139a43e205ac0b5062121664e6885a86230d640a6885907a2274418889db23622e424edd003066e276a188c31114c127464e88337149d46c68d8917f866e27b242cc14d07d20a5432f435986b214740a6863723964704303863707d2481442c84030e6921661e892130a82216494185410b0641e48fe854f0e5e489c2f2485990aa214c8bf8858a427492442b52058c6e3ee28e5c3590c0e05346d083e91b8713e48ab4d8999de190a41dc337108d179619b883a86b317941ac814d223a13c4226853707da245c00f8dc31b76292e2f786f2939b06246c449b986fe457a2f2c359016b05341f4844d016a455c3f4807d06fe457c12f43fd8b5e184c32443598a3a05341e883fd06b2292c4dc89cb139a116c2f2833722dd17962a0871b0d661a944c68337044a31744c982a90c2a17924e6c33713a9272e19b89e293730f444e689b923e60fa419b883d09f236842f3928513130bdc4c449b993720cdc4e549b993720cdc41d84f91b42179c942898785ee261a4dcc4ad20360cdc3b789b923230e6c5e949cd939a46c47ddc33713ad273619b89cc961f0d340f4924294970f445258a6514a629745d8854108b645b427f82250e321acc62e8789140a405c30a833d161e1b6a525cff107a20fa48e58a4b23e621544ba8fbb09f236842f39191239d47ce22d85410c1a45b427f87190e36) (q (ReplayFast.packedGroup 6 0x421a8d8d013061e47f404982b5055e46c4256897113ee4be417e8187239d46c63d3830f23fa024c15785ef054e46c44b9897109fe47cc89f83d5260946c60c385410c1a4be498191b1239e116c32c51cf91de2bc452351b1a48a23c23d3d01301261f1c27e830f23fa1e9c25882b5030e0cdc17b913f11a30c0c46847a7826213b4049860309ca0f443e384fd061e47f42a082b5055e1e9c4b491b105fa16a4467869d12f91e9e04987c7061e47f415a82af0f4e12b44fb82fd030e490c57888ee8f4f024c8fe813109da180c27283d1239d0c3e809809323fa0ad418787a7061e26448fe430f812647f415a82af061e024c94f82af23fa0ad41538d93259a12b497ac33314394b362a0860d0666287422d9237873233b2843c98709fe44fc181818705ee2342629c5a918a5024e80980929737187c30289c58a92421a049cb9b049627140498337218e26224e2c093138a309452c49c5938a024c61289751736061c97c8a5b15e223cc17e915d13f52e6e612809318b12716049900d138a297258dc04f074e2ac601281ce938b48dc1254093a3fa12c4558809323fa2c6c27f833720264bd44e24b1b9562024c8fe84ff227e0c0c58d8337030e0bdc86388d096370c0c18084ff2026264446a89a908b631a40a68623204a409c0f489b09323183458d48d193222bc44684ab1a3fa309496684ad15622d6e8098a44956347f461292cd095a2d6c558818720264be45238af111de0bf45cd89f6a59b024c8fe8c25259a13fc8098a4525eb406c22d814d8ede1db438b8fad029a1332966c093098a309497a92cd16b54c164be91b312dd4bd680992f4a60308943a192daa5eb2ac404991fd184a183427f913f2606431c980818725e94c0e0d98fb6a603061c9808af105fa48a4477530189fe44fc9148a46a5eb280c57888e696b7404c4b84ab1a0262ac4612900d25212ac6612922d2026024c8fe8c2509fe2ac4199830f0c462d6c81187890d6e0d9428d4ab197b649c450e4093a02630948fe809325ea4b1c98082f7218e2ac2980c093218e47f43068c2525ea4b1c58d8986a5ff02a48234b1b8a8206dc58d52f5a58e28f425692c72452293a968c76f24e31cc46cb524595e229424bcc60d036e3eda271d01b0ede1db43a18fad131a408c1e884fd09c5024e8fe8c25258e25e419b8092a3fb404c12551bb96620ccc4ea518d837e071c013516f92520bec4824bb1924e0bec4814b5b867a455a16ec27504e215d2125d00d0496278c5ad82af05b92d6e806824b13c6309416ec33714c9092e806824b13ba4ae419b8a5c84974ae480692f52556092c4bf89ed0a820b7430185ef0bee180415a899316b6275422d86db0e321d143c2916f231a0f544f791b313792d6e80689ed0a8204c42768b5b09ca13f41e883fd13d20d3c192826f044a09ac82c857b13de46cc90042dda01a27b496389d508b613fc16e811919921c6438d86b30d4a1e2463889e90db646ec4c946db8552185436d42dda48e0c8c4c9833d0552185465e901684974aac97a92b905ba0ad42f782a70c060cdc8068a6d140a150430a824b14a6116c27f86db0e321d143c284cb231a0f5453791b31475092e8068a6d0a8204c42768b5b09ca13f41e88bb114760e6c1254bb1a36629bc1a791fd20b10b7695592f52572403496382dd05bf0cdc53642dda01a150416e8c5d04d60cdc923811918ba08945298cc90e361a942cb924524e10b7619b8541201a2814529861508b613fc968811919924bdc38c871b0d660cf436d86a50f120c8416e82df18e24aa4324822504d629a453785a517620f5451d91b30bd6317c693849723c54b4627f8323067a405c3c1870d25a14aae95c900d255644a44bf52aba01a4ae4955521fa43e2c6294fc4ed0262180c2fb84e525aa0f9c900801f253e020c0af92d7820e4b5a97ec623204d4aae89492aaa5f7119c2a4838ca5f316a411e52f789fe33248999016a5eb40344e492b925e70cdc52450598b524aa482c8596a22f445c52a52238602290288ed11d14b9364e8dc83011b2546e68dc8a1e86b326dc1ac897ea34b4694537521fa43e28ea844d08914a519d635d8674a3f346443b7424b8496488c2cd4241930a0bdc4b8423d847a1d5c3988743199e090496d51bda37a0bec8fc89f6a37b46f450e45998b324b6a81cc19720714bc61d4841c8cb3196431452ef860225c27dbc6291f6e333a8d9c59d2409356e8d98c989a0b34143aa4c5998b2356a976c07920e14b56276813107c64b52975c11902b91d2e255874aa5d31b5439352e7a15e333a972c4f90e694b8e96d90590c9d4b861998976a5bf269c19b8a1aa31b13fc2a085a90c9e4634324510d8506170211ec5410b8208f4123910d25b54b762d492da898303542608480a25b44b496dc5410b2d4b661988337135d4b5e07c84a2a5ab489c068807902c14b4e206815ea5a312ac1cc906ea59f35042e152cd92f625cc22d89d112ed1d2e224874aa59711246b7917aa59312ac3dbc39908b61eda963c1310de54b162a386170b4e07660ec855e9b4b13446d28594a58711e48d98d8e97872f0c1fc52c187aa0fe2802c1af0c751bf61ea839b20de401438881190d4a1bf419349d18956274292ad25514393e0e8d985549d730e4c7c38f8307e63ae2959c13125654afe1128a7ea57b1d642e052bb9926) (ReplayFast.packedGroup 6 0x4bda4c3d21323dd25e65158a6f050623ea48bd25d243901e603c801903160d3c1b748d18b52400203cc7b700f11ff66368c0a8f6f188c1a991568dfb245c2114079a0264ae49558079095e422a333c4050c85196630f85728b373b8470783bf1db9138e11284e28b3304c42724079a02601e22cac6370032151627986428a871ff491644e387a2166a125d10914d909060db81b511c906a62c7857082df17dc80441238a82165203cc07923e2048c12592b9232a05ba0a6d1610c51048e00c807918b218dc00c84f300f2048c2f78643056a0abc15386030316092c2d189890a8a062c0d4845b0a82183491b4123803201e40c5824b184a4b1c27185bb23e2048c1208987029a23444b4414d85ee0bf40a64123a58e00642a181230c1a4c0c19b814d8dfa00640c5814d15e223b20a6c60d003213cc226814d0c51048e0c5860d2606048c306930305ee1a74478454383161834981854315e2240a2a1c5bb03160bdc8e744e380f2309496380190316092c8f8854509c61edc2a144e3a3e2151427192f9066e280a271c61125a218a20d4c4e305ee06a45284545848215144bc89f68a8b0bdc97c8a468a8706a44e944e3956606a689a82df067a436203cc24b00f20abc15a8d670352150403c82b5055e17bc153824b09c646cc2a18545060215042a2921b07360ccc4b9896908b6184467645458a8a0cdc6344545943e27cc50d845b0c2233ca2a1c637003213cc2f7864323661512271c079056a0abc12584e30602150c553897c8a870c0497c91a089c706a403c82b5055e17bc153824b003213cc31b84e30b322d72271cc992372116c19b854113e6184432c41a9849601e415782b5211501e6271824b00f206a42a18d5b1929150e30591b30a86199c17d9021131d199e1998543962a0e6c9638b2d227a41ba0d4cb23165e2c8c17d8990829b167422d876f029a1c3427e906f03524ad203cc24b2452138c1258c25258e28f46e592ef0496199c03c8301145a18341ea9303139e23bc9358a4280f3092c18080190a8601e48d985eb0bce113412584f30c1a4c0c477901b0b3a1dbc3b687431f5a31c452181e90afe15dc7f883b325e1372e6128a1d12f226a26b3cd6705f60c045004d679fea289a4c3c98712e53266634896c947b30948454667860228f2271c24b184a138c6b383331931138e271824b184a199c5538d5a98db31b496d4aa7a26a0d7416f4667954e495422d8c9525f225b4306901b1f6e0b1c3334c99860225f2271cc2504960064279813106460c9c19e82251932359c18084e314d5359e51483371369326664c91351ab70c04199897a993344d464ac7fd144d2cbe1808a44957346347f74aa7965a2cbc2d4903720360cf43b79301064126468108aa685bf16a464a901a8497092c16f89911572006462cc18b24e9264612582df056a0abc00c89911572356c64c917f003226443db8c58993329b43db8a5295730abc883498982624b4c27245998c060064279813125aa13922a2c019026206246b342df803217dc68a424b803213cc31b8599131215144f6824b03163f1c4f685a317060b7a2a2c5450b32262464c86fd137a0e6455c81af036e3fbc51d4c998a8a16644c48019132232640c584f30c6e372c7e3c29b069e0dc26e5c5a3170627564ea833714a5326600c899123761bf44de833316312d762d186428a8b16644c48019132227245bb8b4916ba0f546e5843d072a0fe438086d50a8a32626e5c4f31f8e062c6e54fc786662c9a4c8c50b0f8d16664c492b90b320b7c4f64599a572264496380191ab63f1c22687b70b312e264f781b714dd166662c8b8918ba0e642d482250b313f1e00c818b09e6372a6add2f3139131665c48ab50b52316421e8d971a531cc48bd4c59a19e13f495492710f0526464c8824b13d92ae66ad906e93234b1c4c88ab90f6e275255cc3330f6e2cc24c8cb27066627224c4cd11003115160d781b71fde29222a1c59d089a245c7ef4477a16617021cec3991a51092e1998b42815f169c11e4019803202bc8068b8d04960abc15a911514a9092e00c80af201a2e346128a5505ee0c0455b90c7166502be809824b0a860ad415791fd00320e742a182b5055e47f400c847723fa150c3e384fd2036180c276813109ca1ddc35b851b02f202bc0af45438496431c12592c723fa0064612839c88ef12b423b439d873a061c2a1898b066e27f22a1c60d09fe0bdc17e88f515e2069c5314477a2e629021cecaad061f0bdc526424ba3fa0064125901323fa0064963830f073a0c04970439d935e0cdc511430fa0420c3c17d8aa525622ab2187cb1f25622caa125c2b5055e024e87a8fc68033403404982af056a00641258ab914b1092e809830f066e024c187824b00320ad44c4430f8496006404982b5055e25d44fd82fd11e64be452d869d18b10066809830f01260ad4157824b003212b40b7d0f114890066049830f0496006415a833724c902be96a87288033024c125830f0c1a0abc153813f06161f143e18a451322293c927845b20361dbc3b6870d0e2e46145e98fad08ee33242a18545073a408c057816f0031264604982af061e29141258603026213b427292d5146e1e9e8fc901a861f404c8d8830f23fa024c15a87a7095a423c18182f712064be40c38af115511e9e8d887a7061e47f404982b51322))) (q (q (ReplayFast.packedGroup 6 0x85c904520b95e2160c31786330bee49aa8cfd19f0c1a22dc0d78fb71175467e320919e898f30f43978fad047a22f4173c34b186a4b4a11ec2a3241622ea104c88f104a0b9c0d78f1b10aa070c45b883d047a082426388bf241e22f42ea857f117230f4348877520360cb4257887f20222292907c825116e06bc104865f098e483c45f4f3593b61552104c23d116e06bc13c82170546082445e8dd7117e197c96988b90c1a3cd42e087570eaa1cc47d6854f0c9614f416a85730c4221aa969c5ab09b230f26ebcd1d1bae22e44359183980e0b541a5423d8b4a22dc0e1883d035e460c45c85b7117a169411e88baa33f12a425788a501b62eb28c1d19f117a0a8c94584c7067a460c45f519f8c2614fc61e872f0d06157439887570d221dd42df85c1077a09e481284c7117d3c6e173888f104a3c6c45e919f0b2e22fa8cfc2f710d60d4494551838a7e183432590370f061e1439886d92306154a78dc8251e3622fc17b886b116e197c30681af25a60cf48cf864aa5a706bc64c81d703d2301c45c52d18cbe483e306920f233f1e0c3c287870e621dc433285550c520f0c2df4f1b904a347445c81af0b5622dc2638c3d04f21362238c2b517090b9e447882505ce0a7441e847110d61d9c390c33710a9197e2d488ba88e320f439088bf05ee215431d832d10fd0b9e44788b7104a1c8445f865f117a183417381d703ca079c43588b905ee14fc2d588550abe3fbc168873b0d320a9c06d8731230a1dd4452854d08e24092173c21d1e3621ac1a882e69e371c8445f82f710aa0b4431d80db10fe22941a384af226a22ea32fc2a31e3621541688af106da09c4082865e9e370a8c39088bf0c1a0bdc4358f1b0afe22e48cf821d05ce0cf41a6887f117616bc8968225044e096c41e42e785ce03fc1b5519f854615fc45c853f03ae467a952c42d02ee4bfa8cfc60d117616bc2af86990f0e482a78dc2a30a1314242ea4d778d321e1a61ac33d233d252e78d86288e4322dc390859711791c8668e88b90a7e184c2d5872104f20a742e0883d0eae1d643aa87310db23eb461e855f224e06dc16a88550ece21aa390cd1d11721b043c39209224d1b062d5853f0d221a64331c6650a9a35dc1db85be8b2f160c6f0450984e6087a263cd1d11720db419e834b117a160c13a85d4869730d4893431584d6087a0ccc5bb0aae16e42a381f30b52183431292a5033217043ac86d90aba157c0ff83b90b1a3e348198e7e833318342d485470cc6302c7578177254a0c1417e827d03f6157c39d86d90e861d646a6859723be10cc28881991296131c284872101ce0c341a54199862a06643608ac6a54b151c2d4860d05be18a40fd92a4a4c7150434886a524c6153a23bc5a90c1a0dbc19e8c0b0f0e199423b4deb8c6a37aa7ccc433085a10ec7cc52cd8e621c342aa82c708f14b1e5628b4105e629a295bc23300314ad60a98136834b06940f852b18ad63f0a3bcc2d90ef14aae05e9052a53f1494228475b8b3a1d6a929c5bf24a6363a8ffc13123fd4a6e1b48220a52713a4321527f818e11ea938c4fd0efd49ae08382cca4cb18042f982eca4c74b6c0d7822504b549762cf82a10ba949560408260a4a70fc4091519f84f20db28cdd01d03a130ee8cf919a980f184c61d413b85b204ea3f3c07d0fcd16662768598898313dc2604075813601d2371c4e9180d187630e8d148843014c371441f8842190420f509385aa424a871c55b195e438c0ef524f82ce0c4a922c6b50ce2490e02e800503b937d60328df4a477070c7f743a5809a0e927edc4bf1fb548e60e1863aa46f05f428d522f8a1612bc2588b628eff1dfc80d522d89fe405a90ecaf51cf503de07b83b50945436680090d881e303c4176521b81ea49fc90cc6031775485e14c822104e61752061c5f50bee030a909d1cb1e8147f60c588b0a3f3116c23c517382120882634d17318d1118e22f8463027947ce233838ea3e30ad497e51ef8c464ada8e8d2191475473e90b8a1aa39b473450f43d9865225aa1ebc4b111e50f4e1ec83d707a546ee31b8544a37310f41e7516b964e0e4c58c47978c3e45aa08ec34102390f5e1368797047e0f5a8d9c37f004d46c625884af15c90c4e0568312a3430a8413050f1a1e225fa116c59104592c06580805aa2ff0e2c1f2517b8c060b328b9c4b124c5458607a92fd04e22eea7adce4b1eae0eec7ad4b3f8c6a2cfa89ec9450956255a76ec62120021812559cab31db944568478c24a2130df484747d78fae043287ad25323a22872878ca19044e29b286cc62322d542ce0678026a11f0ac41598026a0030adc800508b93ba12ac4e4508788ca274a800c2b9004d3fd61a0834712213fa62a285d51f8f09d402d464f8c92193c3098b03067e2d02770c0551fd13b7656e83471529372e221851e9ab748bc51349cf960e16bc5814991939e2642679d291060231620b0c13d02c133b607a927f094a119c1da4b15962a2c9a672c07d19c9326607a82e6992b034c1684c6da522316418082f318d34a6c5554c59965e2c9c2558b34965f12bc9494b2d831214e2591cacf068e2a1a58ac94505fe2922559c341067e2a0a553cb3109fe2cd251ec15f020e05823f3c4f90fcd274e27684de939f48e491d8b349323297447983051441263e221898e930f245c4c3498f872612ac7c349898682) (ReplayFast.packedGroup 6 0x330c50280ff05b231ba327c3c70792366a0dcc1b9028a07cc25480c50c7e181c304860b0226045c37e91a5235612bc1e4864f2656125c0278d3b0a6633e416292909a77045c303860b08ae062461d464f8c0e369c6cd85850ad615947e885571a2636ac6d18d3b209a19ac83b8d5904ce193a69dd301101a35e41368d3aa3870f046ca51ab818a12a40a281b9022e179c2f683c9078236cc7e8849ca2d719ac02e46fd818a12a437e41b9895203140dc8bcd0dfb11cc8d28112837318241d191ab17722f940a284a9018a181c3058113022e0b1494881b9009245aa0dcc60907462ee4303858503e618fc5d386fd0aca15ac24b8be9043a14cc131840117822f542c881b88dfb18241d1863f0bce18f42f6849d1fa2142c37e51ab828a181c5f285850aae07cc25480c50bd6179c304820d02262ef48d28473179a013c1c183a917a215ec1ba837f17aa10c41d886e520ca20341378bc0a34b181c304860b01ea47da8cec413074545ae1c1841317a20ef45ec512f882625226a7c6070c1646920a2cd4f1a1a353c254863f0bce181c304860b0bda45ac8978145094214d4901853301fe0e8c90b85c723ee11cc6d18dab0c9f191c6bc41459a9e13f48d5916b09520314303860b225e05142d285b725fe4cdc327919d10bd193e30386090c16193c3c18731238629945248d9714d9470e3038609018e470a97fc50b0bce17b40c492ff20924ca42514145818a18fc6a782990c7a175c29491ab0a1612a42ea811120920574226916b225e181c3058117101643140a28261266e20ec42f53378c0e182430591bca35712a48b58d4f018a17bc31e832306424cdc285826304de08cc2eb844d0a5204448d588b1007a045a99bc63f0bce182c2f684a10a6a03cc0c48137016a137a897c5e70bde44ba8b5d16b266b179c2f792ef84e2409a8b5c6070c12182c8b591bd895e46f28b5cd4f0952031431f86070c1218f430593350a6a14ec13a8267089a175413683a304e215fc088849725de4cdc2398a490c12181c198916aa66f181c69d8d131b3236546d585910ab62e8299ac1890bce17bc31e860b0bda0d54379829904ea175c29484a1016a1f648d54d4f895203142f385ed1a9e15fc99a84a109460ed4601802306fa044431f85e9024e4cdc0c3928b069e04d299bc2990c12181c31f85e70bde18f4305818f02a2109422885d704e609d41748c6ca66b182430380f50c1631b430486070c164a440f9835715e2061c945834f10f63c6e30586070c124a4431e80c709563c6a999c8bf018e2d9a6a7c6090c0e353c5788cd718b218f414c8d710baa0d849994d4f83e618f414c92170baa03fc137827304ea321c6a78d2b0ef6363290bc63d242d4cce13a8d8ca663182c30386092522422c0db932f96da12ac5c6528f895e4a3a996c04307054cae3048382a65318fc0c48535264f125c0885325830e045a991d081022d4c860c48534a08b02a4822531f8b1e1962973d2e71815076630b81d8a63b09e493147818c121e0298dc2710af54c661538feea62f303c4a6531597a62bba39cc01d0e713d661e28f58a1b3436401352cf840a081c9678554a62713ac26f471d86c21c72968c6cb04064b42988c45d0c4603d425152938c1218d4949530f8c82097201ec03d01054c36023808296032c041bf805a95ff117457f530b9b2e12bc4ed530999c213bc2599307809a11fa982c4f70909419e2d59066a6030b540ef52ff8c7e0572979cad7068e2a3a78cc169014e1a1a646cc8d03ee080478c4c8d9e0e07ec7824bf58b0618ca0a2c145191a05245fa4145828a05045fc52f19d220ee474952ef8a160fa2970c95d11f606dc472526b836206cc53241b5836a27f40d8898a836b06d40d989688d9700bc9354183830619ec3654c1d8c12307296ac1fd24894b4e2628136a5a345e4143526b84060172907c6430822483a929c67b0309483e2e78452a413006c9044ea180ce01947505045a08a31e20e5c1950476072a905ce8d1d0e0d24745520980460e9a8cfc5571ba1005e00880170e09415621d842f0a31194e3299054a327167c12d5161a2c22a1418089f4a2c30bec17b8a1a9a8309e42e14cbd81ea045245ec8b920024bf245dd08f004e032c16648b98a920ecc2bb489b855a4582324c60f0b5e192243fccbd0c991b0630185f70941197e2d48d29199d131e2228395047b16fc6a0854c841320944478209098e226c11e88bf0d82197c45e46c18546160c57886330216088a32fc8b90b56197c13c829d107a22dc45d887f2161197e1b6833d224e1e1c36088b6847b226c45c8825111e0824263823d0c4a197a61ac0db05a108f62cf883d116e22ec2d7887f0f0608f244dc8250412131c447889b054615fc0f3821e913720944478209098e347432fc8bf117a22dc30688bb0b52197c2d0883d10fe1d5c3c185c1186a302a43fc7310e86333c96d81b7044e215431d887e8cbf22f445d85a9117e22dc306889b0b460a741b6833d18161e0c3c387310e86199492944c7911e131c32f88b69baf0d441b6465f9bae215468e88bf05ee21ac8cf88bd03d218340d7920904f2197c2e087551f5a464c64c52099a3a4b4445f519f8c4207a42cf82a315e215fc110804101fe074c0cf82ec898f22e444781af098e22da6ebc1af116e467c45f8d1d1172482c45e8dd70696)) (q (ReplayFast.packedGroup 6 0x17bc6318c830c16288c3048a1d208b27cc308814c9a0f13f47d74cad8586027422a8179028a181c304860b05f632b42dd8d070fba47dc4fe8c5f097627ec693c4491ade41b262fcdd51ad216f41ae90368fbb181c2c7858518be04046ea8d6901521f72683ccad060a0b0c22a81451a0e349a817c4bb089227ea693c60b1bca377422484bb11e5341e0a28d06995b0c141618455028a18f43058cad0bb623e4683cde502164bbc0d78222995b0bec16185e70bde182c6568a0302e305c48134cad88aa027463182fb0586181c304860b0afe32b48fb89fd13fe183c9858a00995b115404e8c630bce17bc641c1e5204d318e2f385ef0c0e18f430589870b16163c81385670bad317e2f385ef02e20bb204ec455028a179c2f68c5f021603fc250809d0945317e22a863d06da4cfc2d285d70c0e05141ab8c630b1e07cc2c28c83020237546b48bdd0152317a641c557190635945e28c670e260efc685856b1ab9320e2ab81f3067a320c5ec8c7b267a1d4438986731a3e1b341068287048e33e2641c145015231e4364866f216e1d445d7902f0efd318e6f28d711bba042c0548be5040e317e3a8917918f105c6303858f03d2161204ec36d091609b499a834f013904e62f385ed21ed027631e818706da0cf41ab863f0272320c138809d010a01fc00d801f009204d4656841c813b18f42d285d70c0e1dfc21d809d1a4e18f42d285d7087602742f385ed0152317c6a48d230942307c033805503f61fec11f904702e2329a62fc1010216317c6438be51a5605d409d4c5f815210ec31e85a50bae181c2c7858503e6155c63c8c630d9a341c62f80671b7d02763038d691ae235946998d0b181204042c7858500ce065c04e8c6703e6155c0ba87049a4f37546ee8d1f0202042c2c281fb0aae318a641c36d0f570cf49384139830e18f412e825b008e02041b6833d06ae18fc2f385ed04e249c409c84e121ee18fc31e8ff12656107209cc63f0bce182c2f687fb0f5604e409a84a108123614856810b0aae07cc6418c63177a347c1e28d1298c710ec02a8c63175e2f645e28bc102ea019c8224c63a67a1d44389866b18c641344064c8397c2320c3898d26a67f11541b6833d028a40da99ac2751bd14c062bd85848fbb155c0f985e70bde0b4c0f48d2305da077c07f904d17ba19ac3a84455828a11543ee92ff9bca0b1408592ef9bba34045f291ab877e0f1497f8dbca11b0efc6de47dd88aa05146f284551bba05148d581f30202042c6438be501461d44335908d0fba099c6c6529994de37946ee844909762972817c0ad205d46ae6f285ef0c0e182c977810b097604042f78369170a46ac1328f1aa357182c47389fb1bba2f94224820514064a6468044738776367a22ac4730422085c10d81f3028a11546ea8d2317ba33ec051917d0cd6413484982671b0d1156239810104ce46ac1088f1b042e086c0f9860704c60a642c28557260211545de8d1f1a5e317c68380a3085e02b40b989ea88ab077c35a904d1fca19ac3ee8baf18f6115462d53019a1e31ac3898bc89e373c6c68782d918d546ae2f586070b9216142b291aa88e717bc303860b08e64bbe4c3826717094a6615081cc9e370b5c16a8c5e88e7181c14d858e828b051423993351e354a5e30386090c164a5c94c8a48a52f182494b86090c1623be4fb82fd11dd45a618191689e374bbc0c7933f0c0e1824305929126023c6a99fc5ef06a22e12977c5e70bde181c3058187130e4bbc5c2533d814602846b2533ba2f20a3a99cc2650ae54cde258893ea66b11cc0c681451abf17bc303860b130e4cd45c2447389520314239811693af299447d81b312fd236e4798a55036625d20d8c8db13ae06c44a843ff87fe357c2aa51a58c12182c07a89f688e7031423991a4a6530c0c48151a5895204445ff91a49e3731a417a82f7128911ce0a284732066330c6d384730952031431f86070c7a182c8408d3b0b1e058c980853b206617446778f1b182141e60a49078a603181c304860b2522031c25584af117d3c6e0a4826120f134ee305804103a206740e6863d2102046c12e4b7b8262491a0dccb7b0a9905160dc81450bde181c304860b1a763c6c6239291260216142b590c504364bf41b98c6901fe0b1466f82d918b54c0678d8c4700be4cac6d384570786377278dc4a9018a4c9408b818d1e354bfe6d3804f26553c6e30486070c164a441ab81f3052e3c6c1b6834f10f534ee0dc92ff1a762ffa97fc1b9028a12a406285eb0bce181c304860b0bda045c0c69291058a12747e886eb0b0a46ac1b6827523c608345dc921799e20efc67c51ab84d208448f14d3b8952179c2f686fd81fe128a0dcc5eb0bce06e48d5821300be1bf499581450c0e16142bd821b218a18241d184a90c7e17bc30592171a7603fc97e8c6d0a7609bc2098259220d34ee0dc805f0dfa4cac69d52178952179c2f684af234a128a8d5c1b900be1bf49958609074636f41de8ddd0826031431f86070c1634ec07f91a502c612bc61d4d3b8952179c2f684a28dfb179c2f786070c12182c37e8da708e646948fb81e505d91bf60dc86070c12182c8628213043634ec37e82c5143a12bc5154d3b8bce17bc30386090c1633bc23991a505da47da37ec5ef0c0e182430592fd0dfa11cc8fb46fd8c0e18243058d131ab20b148fb8367095e) (ReplayFast.packedGroup 6 0x2fbc5f6872b0cce3a5a917c26504ce3a24747819705c218b2395c0a91be918b639581e08b633a7c2178439087610d474b8e931d363a542458e99091648047f88f030a16115c31685b1245e2e442558b76a6d716ec2de84571d2d4da61de8e98832b06540fc81dca6cf0efc74b5365877e37da9b1c3c31d314d869b08e9d218a42a474353618d6a3f9416c90cca6bf15ac1da535d877e0f0474b85251d314d6e0b486bca6b3019c8764c85878a3a42146c3811909082e02b842900d2029c1db83bd1d223a6402187691d1a4d5c35e86a10d8a4d4c2248367051e0a340fd820104723a241058e86a6af059c0818e80a6ab1a849a9c36703094d460818e98a69f15ac74e534784263a7200ac0ff1d024d1c74680151d124d36109934b82163a64819934987723a4200ac4392666156c16c81df0d6a1ae47f286e7002a03aa9a3c7691d22042c1dc8e988dcb07d40ea855b0dca41946e85345847607d414543438b22019c63e823b0d461b1c3cc834305194d0e1db8e909faf019c7eb534180ce4cfe1368e8aa66b431474e533383ea4bce0fe8e9d25e63a1a97fce9d077e4bce8628df6938710044e152ef88023a42955c0ff1d014a8e26d8ff0a3eb47d4740529982f2059c0b28e811d0641c4955420b84161562938c497249f191c74d51cb8c8e3a3a0eac55b06ee10e41d8418383aa0d840b481829f0f472c73183bf1f0d472e1db83bb1ce902762cf829f01392cce59984ad163d469689b832d0666281a53dca7b151a0d1c56a4a7b86820cfc53d4a7da5e60d0419f8a7c891312442448604823b04744c18347132946065938899018e28aa5ddd0011775452e0408258a26f0cc419b832b1329438627c841ca16333ec0a28c32a14b03f4846c037175541e6056905e8ba7174c47a506d9be636f42ad8d2aa08b01140704beb809218245f5502f8c1246727dcc04d01c13d061e28c6e8faf0a8414f87d69e0b03845d54eef80924caa71dc37f075123ae78282051c7102fe05f81348a3b23ac28e892c985b30b48374e29877e0edc7334d4f804a0ea21c6c45d0719349e0be8dca9907111c28f4c638152072a62fd1390c852fee2d08fb8977f17dc300857093b717dc85247b39c52164471d47ab83863252235c02308d604d44a6474193b6363a389c07d0b420a847dc868b06d90bb6213842307220f446ab420f830e035462a412f80fa16840978027052646046a541718102097a04ec1c304b500de161809d028a031401b817106ae0d9410741718c0e182c01b8145013a05c45fd8a2a841f05c430486070c1629245328cd1199a12ec52e8449073229bc661820f053e261c07a8cd70ed20432107c6070c16441a0b8c6070c1618f41b98a2b0e26083c0b884bb14ba112453785d705da09d465f42ed86ce09d46aa41719ad20d9c6684037813a00dc1b980c50c7a182c0b88a23060a0bec10788f513fa03d417681110bb612ec531844914a905c604e8037028a0dcc062863f0c0e18f43058171130e03d40868d3b2102318c680816304c2309c83c8cd682e30dcc31e860b02e2176c6b88cd71bba37941b3906c82e30dcc30386090c160bb48fb8741208a05c4107474186e6182c31e85d70afe16943a089f3144a14fc308901b206e1dd416a92a28e831694389903685db179c2f7902701ea084c086417185f6182c0b88a0305f6182c8178c5e82e3179c2f78170841f33341b38d64806f0274062860b04f21eac1ab82fb0fae00dc08b810d234a12ec24980f51e8227f45e9820f1906280c2d28d6f2161083e30582fb053e0ccc4b4403786ae1f5c0a285e70bde017c1078215043600dc3ee82ec806f0bec1ab81450c0e182430591f713fa1ed43d983991bca34ac66b8d011b4e040c0c980370752321c1ba80ad0e82493a3ebc5e70bde181c3059137130d1eae04e863f0c0e182c3d585370fae2fec5108d27130e2efc8704d278c7e14dc3058a21043643825dfc5e70bde181c2f69027177e15ac2c54cad8736363a3ebc09d018a043407a82670fad320e2f585e70c0e163c2c282110af52f4e5f2908d1bb91f5e304860b06de288c50e89f30c224c2c51347ab813a051406287d70bde181c30587ab06de2e144c389f3041e086c78d87dd82063792389c35f06ba32ea22acbb506ce2f1204ecbd31906027422a81450c0e1824693871316f2031c4668187168a1f746a74713828a115404e8c8317a6349c1628607195a042c08084bb0fba16142c785570e263bbc0c3844923953bbe303860908924cca389cbd919f231ec10687131a3d32b60a28455013a320c5e98d27058a17bc3038dd51ad233ec2de8de9195a09d41b68b851b0e357c54a82d5041a348a656c14508aa09d465646efa2961bba693c60b0c0e29bc0bc8eef1456349c6ea8d69195a16f499a4d278c12181c3058a4914ca12ec6938a5c9ddf181c305836d030e217c1a78eee97a7115431e85d717a647b613a836c97a7051422a809d19060b0c303860b145618245248a650c7a175c1cc8c630afe47b4656810117a547b622a863d23d92f4e303860b14ca29a429f8609149216942f78b85140a185c78d81d70abe2f4c39d4cad9ad20d746c34c8388aa18f42ed809d028a4bfc303860b2531027622a81450c7a182c04e82c3195a320c2ed8de51bba41b651484bb08922882641c2c3013a32b422a81450bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac742416d9d0205cc8fa40a7814e3a22095c5c702fd03ae1348e9d1d1a03ac74c8ba904ea09bc1398e8f1d163a2416a835d03f6196c5cf86c9050e08ec74390c51bee0f1c1e08e911d2603ce1be908481d7171c22b8e8d175214942988e9b1d0a31d40b582731d1201540fd827504de3a3c74582d505de4d62074d20f1d21030e22984f108ad02ae09e8e82811b03cc74080eb1d26030c741808d087210dc218842b1d3e3a6c74a8e9709b63f04742827304d209d47448e8d1d1e33fc3308df6811b04ac74480eb1d2603cc74080e9011a05b474f855b001e3a3c133826d1d1a3a2c999872b101a3a5c35c86e7195e075474a8fbf1d2102360958e8901d63a4c0798e81015602345d48e8d0cba09a413190691d3e3a2c34a855b158d05b60958e8901e63a04055827504de3a3c745817305c227aa074c12b1d1203a474d80c31d0603cc74080ab09b63a54034816d03ae3a7c13a8e8f02e636a20ebc16d01863a0c0748e9b09b63a54262812b1d1203ac74980f31d02156c0078cb31d1e164499f416d81d23a6c0798e81015602345d48e8d0cba09a413190691d3e3a2c34791c701863a0c0758e93098a136c37b8e94825709947468ba901e63a041388e8f02e609ac745806702d903a60958e8904e203a20b6c0ab191103a60958e8920be3a3c05580f31d0203a485c90b702563a240ba805326b21c12095c12b1d1a03ac749816d1d3e156c0798e810156098c1338e8b1d1e0b840ed90b882db04ac1348e8c825703cc740817501562ea40958e9f1912019c0eb412b975203cc740817501d63a4c073c55b2666005e4b180170761030e0618c7d04d23a7a061ce8d175231f474f847d1d1203cc08c80c31d0205b40758e93015609d41378e8f1d160b8418b80e70d3e04ac21b842b098a3a6c74b850d08d2413a63ec47d1d1203cc740816d00ca03ac749855b087248bc7468ba91f9636d46fb82e118fa3a3a917c0eb1d2611f4744855b01e63a04131922f1d1511f682f925301e63a04138847d1d1d494e0758e93087209cc74f505f975209947464db581d63a4c21c869f81e63a04032816d0156417a23ec16d00ca014c055847d1fca03a483440eb81d603cc740869f051131f6133826d1d1a3a2c5d481fd1fad1a7e9a7869e8cbb03cc32e8e808d3f008c1da465d84ce3a3c13282e11d110a2616c8e8881d703cc740802300360ed42ab80eb1bee0054742806102ce07cc0f382891d1103ae32e8e8d1752008c1da855701d63f9496a8c7c8d373a6c245909281d703cc74080ab01d519760798e810156008c132826704c63a247478e8b076a155c6da81dba07e426a074c0f301d1039e34f80e70d861a6c5cf819705c21bec0ed827b0cb93f2e5d4855b1f964cd474351cb892e3a6a8b5c1ff1bed0f9e1f683e709d61382866c055014607fc16a865b173e4d640b481731d0a3a04080909387923a62008ce8903263a4c83986b9173e419437384390ab6015400a8e8503aa0ec474880110086424c74d8cff1d2e028c1de911b26ae3a62849c0151d0a05ac87680a500c23a3410d8e9c9fd733fc74d82691d3e099c8e54cff996e3a4c00a8e851fd63a649ab852508ae3a7486285d11d0e3a3410080151d0a174474680a50b8e3a7c21c90c51d0e16ec02b90931d1209ac7458067047633fa849c5d11d1a171c74f90c5219a3a1a7f5ce9d196e3a4c7f58e8d0ed24d227f5d0c51d0e32dc74980151d0a02947f5903303e6084c7448367219a3a7c13a85c71d1e115c0b490930a1e494c35a50cd802a3a141b38193014a41cc35a8b9f0cf61b243b0828f1d164dac136850f1d1e05a40c24feba5e232de00a848b264d326e1be8e911d2e122c9b14c7da69e3a22563d0652135029e00a8e851d02059c9b040a38146029c5634c75886e3a4c21d84331d3e3a541c29084975302940508ac79d0a00546fb47618476326a365c0a10d951d3663a80670e0b09ac74540058e0a1af4002916a8cff0edc7494677877e3a4a316cfc319090c361868e8f03ee09c4744451d85ae064c0fb81db0d6a2e7c7f290ed001a41a2186c2d7002a3a140b3830d1d12064c0fb876103b50c3616b80151d0a0d7c19e81af061a2ea474e821304ca0dac7468201035e1474269c26b04b10c3600a82651d1a0dac100934711fd03a616b8e80802b3a740748e93061a005474740e981d23a24109935f003e0182074c0e91d1e03fc740817326c100569a68e89002a4d2a186c27101d23a22144c74d219907866018e94837708e41444015a18a3a1c0f990930d621a8c10d8e8d0326005474f81bb03af09bc74541bba18a3a1c11d830d158d03a60748e93002a09d474f40e984da3a2c8628e870376086c746819303e6075c07481db0d621a8c63e82751d3e164474a8ff108ca300c2ab838501fe3a043168e832546042c24f41bb84da3a2c8628e870326042c819806101fe3a440148e8104ce0b640fb8e8d04b2076c11d86b10cee06ec5d9839911ad03a674482d92555004e74f85bd085e02a42ab92711d02014c0b9800f1d1209ac7458cb70cfe16d42c886471d2a3a6c2698ff0801f05cc02982e1001e43b482f8b9f00260782007c00d001e03a2395c5bd015209c41368e891d164bfc9998e87101a3fac9a2466780ce065c7e592f30e09134e1d985b1092e3a041f3855709b63a0c9178e8d09a6) (q (ReplayFast.packedGroup 6 0x2342ab83b506ea027c74a8e9f000a028c1368e8b0b223a7402a8bef17da0f741f7845308a2172c0538e9b02d614bc74240a7892e14a4767408d813e3a5474f80071d260014051826d1d16164400b8e89032e0154008800d1bee07f4046880d0d621ae435191c70d0208c42da830b0b76114c1f783df098a04840554005813e3a5403480050022005c7448ba9013e3a54034800d1bee014402a80071d2607f42ab8fc31d2200c4821400580aa004400b8e89001a37dc0fe8ba900a20012051ce8f02e605dc8e58e80813f001c7498c030aae3a7c04f8e8f000e3a4c02a80111752005c744800f24e23a0204fc0071d2601540068df70022005c7448ba904da3a2c60185571386199c74883c71d32124c2458e8102ea3a6a02ac0071d26015404f8e9f086a078204fc5b100ab004400b8e89175200346fb81fd00aa05b413a8e8e80ab001c74984971d3610b421d80a31d2d001e04f800d1bee0f0474c80a7000e3a04247810103ae3a6a003c007002e0a22003c0171d12015474b80c3001a37dc00881fd03be413433586b90dce2ea402e80070761030e2ad80a2814f029c04fc431086e3a5404f8e9a814f015474b8011002e3a245d480e7014703ac74f409f80aa3a5c0068df707764d74977845080cf135409b4017801a37dc00b8e970cee005c74b800d1bee3a749588c84802f3a741358e8b00ce09c474782731d3e00440068df717de2fb400b8e930ad60ed460183891d2a10d42c8809f041a42ac16991ef05c63a040b990c8813f3a2c5d4800d1bee3a1c101835d0691005e04f801713863a5200bc2711d1e09ac74582731d3e00445d482790b22005c0f9820d06ba482a00bc26b1d1609cc74f8591013e028c21c82711d1e00445d48279001a37dc0288017014e3a1c905834306c216ec0ea40a78336013c8cd90aa813f003404f8df6814709cc13582711d1e00440068df70ad2079c0f781eb01463a544e1809e81473a7c21c8e8b00ce09e40068df70b22005c48583bb1d22028c743825904762382051cba9001a37dc028808d17de2fb4027828d03a2073c1578239123e0d741a29046802f00341038df680233a3405380111d2e3a340068df7002e3a1c0518e8b04d2099c74f8e8f085e4332051c0111d2e3a3474e800d1bee1fd4642401780223a5c7468165001a37dc00b866b209a06541318e8a802f00346fb80a322f9004674681651d3a00346fb8bef17da174413180c308ae3a2c1328e89032e00440f9821703ba3a1c826802f0cd641f474285311d320f1c07440119d3a005c1328e890022098c74581970ba203ac74f8165054a099c11c8e8f03b61ac4351822d0df63a547418e9f2546493a0edc00d03b637da008ce9d0ba2115c8fe80eb1d3e098c74580c319420fbc0b2819704ce0044747840508223a5474884350b220de41ee86f50df22e7c361909b068e08c2008c2631d16099c7478357001a37dc0468bed1b4204d40ff8010802f005c053c2651d11027e1dd8e90802f3a4c0538e9d0ba200346fb8017013e0756742800d1bee0f0422b85311d31005e05380eb1d3e3a4c21c8e9d0ba205940068df703aa0f0422b8e9926ba14c474d8e8502d6005a0edc1ff1019029e0538e9683ab00348b54165801a37dc1328e8902ca3a4c2ad8e9f01d64d9a0b2ce9d0aae059474b85d108ae34442c24165801a37dc064c5570c59029e7498055801a4d9200ac23b051500360068e9c80230324741400d802a3a1402a8e8100a6059c0538e97014600440f9821b042608647468e891d0e0d9c16c909d0d6a2e7c8328fe50cf61b248348317051e0034220911a8023029c74b80a3002a3a1402a8e8102ce014c0088e8d02ca3a7c0ea8e930aca42146018c9b1d2a3a6c655851526a9075605382e11d2d05960088e8d014e3a5c0b28e9326d23a4c0538e9705de3a2499981da82cb029c74b842f00223a3405180151d0a0154740816700a60d9c65b8e9b0a2a0c5c35486a10d9a1af463c806703f63a2c1358e888023005474280a71d2e028c02a8e8102ce014c1348e9f085e046c0308e87003e0044749935f03a900460538e9700aa3a041d782ef061a0042053c0a71fd63a32053c0eb1d3e015474080151d0a33fc74d843b218a3a1c0b3805317520594053821303ab3a2416c909d0a3a2e7c747934121d9029e02a8061003e4d7c0534165975203ac74f80551d0200547428cff1d3610ec0b38e930416007402184211d2207541bb8e890762084c2ab874d05a607c202ad35100aa3a5c0758e9f19fe3a6c0b290c51d0e005474285131fd63a3410083170d521b343b08e8b0c8e09b4747431797524d4a105c0eb1d3e4314743806103e6084c0084165802a3a140b58cff1d35015600a8e85011a2fbc5f6805502d605a40b28e9b1d1e3a0c24b84991d26082c74a929909b60f9409e831b1b71015602a8e8d0ed23a4418b849326c50c5e02a8e8d0ed219fc7484055862e0054051843d08563a4c0818cb71d3614e421680151d0a0d9c0c286a104f211f435e80550fc63a24138836a88fb019c3f28e8b04da0daa215c3bd26a10c5e00a8e850a2e4d42177d34705c340cc9a141db9d26005474282e11d124bfc2ad8e871ba22e7c36481da85c3005474285bd0856015c051934705c21b340818e8102ce0d9c88d87a324ea1e72170c0151d0a076e1b38c7883af) (ReplayFast.packedGroup 6 0x1b0c51380090d3648048438f450def0a4c93c46e78b420a4c119825a8d870d5c87c83290f8e2852354c4fd0c1a146a2a1ca6b001229642238ffc8a37002452c851b1bc229b42588543144e15f617d8a010efe0cf435445438a36150c0048a590afa1a6a35cc5db087a376a2bed25d03b6169421e871e8a37150c28d920d14ce002452c84b1204a3ebc3bf87770b4a0cf435b8d19146e3ff42be8a2723521aa619f862322ae28522bec43d0b3a189493e858a8a3716ec0048a590f861f142ab857d14da12c480d87770d6e1dfc7d78ffd087e146c6d88f188a872984535854314ce187c3548a45001229640d3902d14d906b60f681ac8d5329ac004874b14b1150e0048a590892419a004c5430012345453645438012186c536400989761ae4522800914d618942a184fd0d86289c12582fb14020b4c53385ab0d511b0e0c686bd10b60dcc14992408d7b415c5be46b98d72063451382fb1402189412586b5897e13bc22e82d30d6a4c4235cc4bf0d72311c51382fb197a280235ccce101b2018435c8a0105f6311c51346b999c203ec25f84ef0c46117425182d30d6b3f0c23f46ad897e2b0a266c45b19ba133406292ea8d3f35041b945438d3e150c25d8535031243e234fd0d10a8713cc42d8543144e063435688f70d3e0dbc1a68f448d5b0dcc14e92408d3f280417e920c8a8713cc19a885a8a4316846d044b9823e216c19d86430b4225ea004c543146e1ab45368009095212fc2908a4480131ab45368009097214d40c4869f095e2914670845d0b6316c460c46ad8972130c356818d0a72349431946ad8972203c87c45438d5a150c53646ad8972130c90145438972150c90184a903121a7a004c00909e643e2004c00909de13c45228a37095e1482004c009097212a4865400980121a7e42d833b1e8a1ab44bd40098972062c29a84a920361dd4349869f0972062c8678a610a8610f451b83950f4e0f3c522800918391a7e2ce8a61146e1a7c32084b90d6a4c8442d46b58b3e4902356c6370b3e1ab460e8a448d5b12e405a859f0972406c3b7870d0d5a28dc278844d083a3ed41c884df20de293a356c39320de1f64527411f90b618dc31a907f2272285408f8a4e8d470e54530454389e249da25cc543089a28dc25c8a450d46344453685218f4e298225cc6090a8614942858ce108ba2b0c2a18a4f0d46149429084b910b60ba419d897b2312285408f8ca90c851a8e2a185211a2229b425c84af148a142c67090130c12293c174885b067625ec8c48a15023e317a2a1c6a30952344453684af0a862912351c4b90d46175c14c8d1114da406c3b68fad09fa408c19e8d0904951a8e6888a6d09fa169435185a51a2229b427e8543148a1aa62578fae8a8712e427786091a22117423f85430bae09d458086428a870a6c2a146a389523eba2a1c299049512e62a18a610b3e25ec2ce8a37097229b419d885b20262914350c4af0f4d1a7e25484b30f4e291225cc641189612e42e5853a8a87167c2a1897b03160cec42d40e981d23e3a34dc97b065a0cec50a801910b51a06138826b0641074e0278d4f03a519fe1d183a900923f7a125c24b221623dc1828a268cef439433b8a9306022b2a33bc2f305ee2d12333c667174616bc5d246678b5216ac5d0466180c6014486a465d8c3e128a32dc5471a85086e13e821a8ca716a46948d8e8c8f34142df40c38b56030a316c4f508fd16d62988450893f117c67084b30a161f641bf89c3093e03e429c45b19f8a14d22b4c2710439065e0cb865282df05bc7f745598a7e33da28ec33d09fa486a28bc1af1929145680e876701ae156200bc0170ae513660e681d10b3e454a21fc4b1087e14047fe44cf899e20d41948832899f0ccc196887688fb0cec19a89ac88830cec19789a4886f39841f98e5e8843108449c8393126910ae06e80cf1389109e026874e88430e6449a4405a55242bc6c743e5814241f41b3933a87bf080c3ed436180a207f4821434987364b0a1a2cf9d1f160f1473d40bb8176459a1a1c1e506a2326218bc18d15310c362cf929285df303c66242e9817204da022c04501010b861ca85411ac50b4e30f81e9204e326407a86030bfa17bc30084a307663b74133805f03aa0872156d21322390a3627f8cb909990a262218bc31b95096647581ff03ee389a11ec025046d08c620a873e845b008400d81ce843716ac26c8cd28417111c2df41eb8b3a3eca0f0cbc720120314254847a8243037409041dd8b3e071480141db8b3e0a842ed41d78a920ecc2b841d5809601040894195855a4bf20b6c5a104c105961bf83ec824307245e540eb89de14ea074cf87078a39aa073c59f0b42114a064c3d518ca133a061c53f047902ae22f860d17be121425483910e81029e25b8bac8147169c2df409f853a0dca046c5f7184901562d08ce4802f18042f982e8802702e495a401182921c72006c4070e51001e20f85a11fe213ac21340058022001474b80071d2600346fb80131d0205d434d4013800a3a5c0038e93001a37dc24990928023001474b800d1bee321400b8e8b000a3a5c0038e93002209b4747826f0026001c7e18e92802f001474b8055000e3a4c00880171d1200346fb81fd175203247eb400581d6001c749800d1bee004400b8e8903fa2ea404685571f863a4401880050d5a1bd2002c0071d26))) (q (ReplayFast.packedGroup 6 0x32e62d0807d04bd32de332931d0b81145e28b8cce995f47fc2cc4cab8c0616625efc4b717bd32a60658ab8994316747ea4c9b873e18b2642c0dd216531f614a8c18886f10dc6fe4c7987763c8a63ac3991a591ca6301872898bf041c1b94c4b8456452a0fac1f51779133627f84cc985716745c14c2187221b8a60cc07d02d92fbe06f917b26092fb60fd8e249787167c5c14ba985ae0b5476a4ba589de14ca47bc8f71e3d2e8e6a984dd89ba25da422c845067225f25d0c32d065e211a5adc04f0f952d3e3338f7a952718042fb857704e62efa0edc4b703b508562c7857683b7036c1688c210c06120c0279109090213d43208ac31fb617dc8168a9303b6113c10a897b169d0856227804f0f96085430085f70c0609d402787cb16fa09c45ad811b0dfb1bf41b94b7d841a4c025add29b022d08561b68217042a1baa5a7c641009e073c2c78b4f06da046c3754b4f84da2d3c08d8369022d2d3e4a4825c83b7013c5a781cf08a2076a5a7d28b08a209d493e4b01872a3cd2570cae115db30ac7148e6c95c339dc7c483bb1f21076e0ed89cd158f16dc2c54a9385623082536c4f7090d236e7bd8f750b223cea0d8c1b111b529ae52083931465299e138836c94c301048354a4f9f163e4c1db8f9c8507188c2518fab0bf6180c527427b84f60a0c4f74a599f4e1212527d1ef21b124b60668482923b0cd41978a71123a2442484c92d158224241828a8c925b24b44ae82f9167924b617e82fb125929162568866946f28dc522886305fa2262522c2f9060a21d251bc819105a0bec40e4a27a3a22c6250dc2fd152528564b388e504fe24ca500ca0106620ce44444a0194360cd442749eb8f0645d24e1c32f0656217a4bdc1c305a102fe18d80be92c7028402884392085252e5a38399169d24e67c68f430b223e1249ac16b02ea3b3247bc2d91db520ce195883291c3119425048b99e923afc11f8f60910b0e6c84f8cf690ef17dc3008572883b108c83a841c90b7184c27f864c906b111c2e1480f80ea42fc88147f588ba029c25b86a9019a0df423f47f3895a33723f2c023003e038225ac62309691f8e7f9917f094512d6251921904e212d23e3c04f07051f160de81c5004d1f0e04b8cd48f47117460c47999f5a328a3c0d20714651dc64ae8b3d05fe29923b4d1cf060248523b0ca5510ae05f4511475b889a176a08fc11f0fbd134e5f3874c84230844269474da2c2487a395cb9321ce2332394c5f709451c9e2558afa8e3f298c8ec8b9c8e3b443c195833911091c4e25889fa8e0b04d42724701865e283a37dc6090eb5033606680d9004d196e309865a871b18241c6446b87c611aa37cc4311c911b9e2d08dea83af187c0eb46e1847246921e9c68b07a51b0e15091928d5312dc98846a38c3e22e234dc59f234119162748ae082af055c022414f829e0ba2302c0631d4117e622e93088beb17c42fc85b90aee18d47f88fc68afb35fc31a8ff100b5150e2cf91488a7b0adc8a7451b86fa0e1c24244e19b26422225cc4f10a751026029817322350556024837f08120e9a05cc09b1fa5019e05c815500cd0fb626d83ec896b17d485140e981d23e1c1e083bd07723982074c0e9096a0f1c1e18e68896b3df41e48e5c81d303a47bf4397873612b498a431f81b6029a038c4b11a321c9439387310ee22bb46c04009a01a29b40048a5900e2289c35486f9072e4034536831f001229647fd901a863f40345368071144e0c7c2be900d14da1aa40048a5900e2289c1cbc4ff0d86293a18fc071144e002452c817d10b6403453684ad16b50a262cf8780825f01ec00c411f985e48da03dc5a1240901c637c811f00121a6c8068a6d0d5201ec42d84b914d601c480d876f0512293c232908707c613e427087310b4201f4149812f1a960984137826b035e071498f8a610a7a153a144c60d0012444208fd00d14da12e45358a6700f6216c66091ac80e328dc0048a59097229ac223807109fa146c28c85dd0e4a1cc46c08a6080e328dc0388a6d0012296425c8a6b088e047c52784ff089e4abc7cd84b51489047e51b807114da002452c84b914d6111c03d885b210e0f4490087f3148a0e4c37082890d5605e43af869e80e3002452c84b914d6111c03d885b0f861f1480d876f0eea1ddc36986650d6e146428f84fd02d61a6c27f85010472293c2e19087014a0f443cc86e1133243ac1cb807080f704fc08f800914b212e453586fb0b56299c30f8543146e1c14527846509d61c0480686a3182a137c536864507c618a43b78731067625ec7a286e7052606bc530854f0a7a01ec30286091ade291203dc5a1063e01ec91347058012296427f86a3897229ac0048a59201a49222a1c4b914d61bec2d58a670012296438086a3149e13fc2a1920c8e031aa490646fb89724034536860d0c521dd4332800914b245dc53544b98df6291480986f90012296437d8a45097228dc34d830d149e110c7a290f30012296419e834d1402185427f8dda89b3167c15084d923411bee90686f9232a298225cc0090d36182427a871309711be60048a5909624832351c61f08ca1be4253849d0aae131435184a90012296422383ef0df632cc37082890e02052c387847b096e291237dc5bb0012113c2548f7d0df6291425a8a6d0c1a252a37dc13f08de3fe47dc8ec70296040477f46f987de) (q (ReplayFast.packedGroup 6 0x25ec0e1829f03d6035c92a41478e2e2c440a3929c9f6b105c736d30b23ed06e62a081b89b3b389c4484d3d9f6a3bfa0a5c14b190511662a08731230a363c22c8d3c94db0aec11a82e9064d1f16012829f0f8a167c73646ad872a1d0225fc18909e6058c03b8c550d5a12fc6ce8a6c9fa73f4c58f4fd5868e44d2642d13f167526b664289ac9fa742ec5854fcb8c4a3d0c20b897b12113f1619a833110a93efe31a84e7178501563f491b300a93b6e19a833110913abe2d482df226a3abc95285be914f229c46040a38892028a566c4cf1db621024cbc3290666265a4d3c9a7065a2b32573c32915cd3ed685d8a00969711245a54839866a0ccc41c4fb38c1615127d2c335065221827cdc335066620c2547ca8f0621286e1578a1a851318dc1444859895a216274fc32d1d3d32862268ca0917b188c45e4f9380a2410a1b0c0a106c10f9610383e487bf00bc1ef4ad9814a4d6a0c1c0a5030526c605092d0930726c496348839106422a271ccb909c61f9a441c4af2511210e421833b065a220a421c9a1065e210a447c8630676260a23ec47d111d29c6538832f10c526ce447832f15a526a64d489b3065a2b624d4c33306522682445c9a90676222a444cf9311120cec4d34f9386660cd441b48959f2626cc19d88949f270ccc19a88429f0f3e1c5778c429f0f3e1c566832f11113e3e7c78ad9065e22527c7c3350652220a7c3c335065221e2453c89f15de229a7c2c59f18393dfe0f382910439370e30f86011b86423a7bec29118313dd6148821e8aeb09bc2ba4f618bfa48ea05cc399152d018e03180b89e9709d42bd4dc3876615ea652c63508ca2e6a55ccf4b0e5a3cca469d08f1571206e17e8ca4902b205440d833b11a52356915833706622352654d25725ea25c2547c01907b121be547833510dd2b56546833113f9285e96c8dc2908b0064422499d81aa13dc0ae483f907e220419d899c907f0cb4197883e92fb32a4440833515a921164228a17065a25f2734ce6915aa0cac5114f498032268a7a1c01913fd225e91c889699530ca41978890994b47745014ab99176008455c4ae981b633824e3c9c7065a2ba250dcca9178d25ae7d28a1b1261212e0e38ca48a77041429d482f92d620bc196884a9e7727ec25689f69e330ce49264873867221ca449d1af06720cc44494eff9c4e38a274dc04b02b53a1e0a9810c83bb01dc0ee4e25a0c63f9a56bc59f24661b0a00dc023003608cc928499f8392035c5e54995855e38945e34911932a0ccc194899e91fb244447e49ff9d362b5a4d7ce87135e22424d8c9b105ee444a4d8ca8f060227fa420c9b110820ccc44949b1866a0cec4d84edb855e31c2767c2a31d9b299c1104c1588ca305426f87fb2402129205fc0bf181e0b32642c32d15a526064c0832d065625a24c0c981066e27c206ec0dd038e06fc64240dd9fde0b4406e908e9d2b3a54508832d12ed32168478c8505991b86370833306522602370ca71065a260a1ecd1370dc20f644b64acf93520cb4567491185fa0bec488496b86760cbc4b54e5da3da397218ac09d03860a7c18a45b18a1616c2763c5a10f512b6e25b8486936b0f4c1b849af867626ba4d1c9b506520ccc4d149b5936a0cb456d4ebf89fa10f45964ea186760cd446a4e9f86760cdc425491f923e0cbc4144815865e0cb440a4e9d89ce2e0a74dc329066626726a7c60b184a034c64a85fd1a9d3a661c98b529d2f12bc58f441785ee105a74ac32b066e2672749c26904413a3e1358e8e9d23011c025816281ef11a407b48c9853a2322422c3370656211400c89a29d1f099412d49ab93560cec44641ef8c4216dc0f7857281ef188c07b4e8d8086044a745d25d04ea43ca744c29f1f9a167c31a85db244a3fa2060c4ef0c1203540c484bf018229b429d9189220a058a743c333066a20fa660c637198139a6194833114212b5e4d7832d15a926564d8832d15ad133e2678e69065e0cec4ca4e85804a007c0e7495194aa0c0c4a84e83a2820452740ce81066e0cac46940eb897e06340754485821a40cc2424e8191d20cb44674e7b9f720432736c23504b5266e199899a9cd718f42ed448789ea121c240847f073e0332243c4f508c23e9c06683a1090d341612d8d0504b939a619a84ce9cc3167493747a38bf21e8a72fd3070901397632085d49c9317e425987a3874e1e8a122c45f0489005e1a881ef06d618841338269002d03c615c80f08e67462c53142458c1218d412287329c5349b442b4e27866a0ce45114e258dfe3fba6ffcb370602297a4dcc44d183201544dc87e89bef2f1c1578fef037e071c30586371b6b02ec0658b9a9b634a4417b8c689b53119c5cd4d818b52082a5dbc2a3176e17642ce84508eb716743ad45b188ba13bc2d84d7f89661e8a2d8cce1096616c26b1c50b11c1354e2ce8dea8973113425c4d4f831222c47e681eb2619350e2ce8fa89a830a747ff4cb78b5232da35ec18b0d7934b6279818902ba41240884d2989e236b2692c4f3031222c40ae90812092043a682c04703a109de0f2827685130a2400c4cff8e5e1a3496d443781b640721fac43707ea0fc41fb8dfe818313dc35680d5097e062429a80c102b933968028cce8d3f199434f4cd581a63152669c2071c5933162f08cf690b30e6c1cb85dd0bbe21642a64aefa3222bba660c60b03d5) (ReplayFast.packedGroup 6 0x177e1df8fa08b2718e42a883b70b25151e2d486468a8718041c744bf927a0f544a744b98732427c6cb4227844e272224fc44316b10d2e1a58b6e8903041466544678c4612ec07a8d6288b3035425f43f79902271476e416584063e4a087c3f107ee3af2006c165001a01e44388335152101e60068165157a043c240807908b1043e0b2800d09022a4422c8467021d120600681651522116424f84678f560c14485445982ca359a0ccc0810a850596240800d02ca2074546416582ca12043058467001a18942a380790c961b7422c84b90c6e48e4157899f178e265444b88ff019636a40cc886e8a8f0594006888d0a8e12e44208a850bbe189c6e6488d821e192a420d30b0a8d207619984b9131501e666a80790dc11206233862523ee024c306930a88cf0594574800d2026119a0b2c00d093e0594240800d0a8e12e454584ad103912e6312833506520c1425c86dd247228da25cc0d30f5612e240ed2291519151e5438335060a219c3d5890282cb120420b8164893f127c32544818c4a0ab4258848089c70e4423f448182ca00345ed87430e622b5454785411b1e333c1c881af09c6119e76d846713e50596240800d02ca151c80886dd9f4a29c2325cf9b111d151e2a3833510d62194436885910cd151e5458a85151a21645434165801a059424080d30652127c3d5830509732f1c47e449f80321b820b2ca8502ca2a32240c00d09023b6c8098625055a4584049885923ed12060068a85151a27cc0b284678672218a0b2ca8b10b2404c543400d85f6003459c8165112a059403c800d1352059617d8467001a059417e892f24723e3a23ec7310e1a15342f0847888cf0bec00681650f5645321a3ccc5259905960068d66828f111c1058c8321a6170c82a816b2105003617d8347028e059420b8611001a119c567930b135d119e0a38467001a0d1c0b2860b055e33045e380d701961bcc17487d9194a0f8c50d86dc88cf00341a384cf001a051c0b28417068e1844157848105fa3fbc5e381af0de6127c50d846705d213ac1f184df09fa11f45998c8488fb11f47db449f8c4a127a240c165055e00340a38bc70de61204174449f9d4228da240c6370c161674807400d868e0594069848109760624458800d257234b2240c165192a06bc3088147082e0d1c3128c591f6e3d0a22cc5a10c1611347b081eb25060a545639124868f051c0b283470c4a25f40a38165082e0d1c22c86112615116617e8c42882f13d418f43478c4a335480987ab0c220bf44848c951256249c0d784ad1f6d05960b283470c4a0bdc33b841725f225b21a3c1470b420594308862508b20bdc33b8417196e16a43c3864b068e281c73684b708ba13d42408adb093e29b223fc4b708ba18b222cc6110c4a404c7da416582ca0c440b2814708b22a3a1a4ca1f067222320b2c165028e0d243088d9d261643ea0b2c1470692167425b845d09ea11fc1c8849f097205944d944b98c22151a24fc4f508ba11fc1c886110c4a127c15684b9082d151e28b8d9d097312c43a04349a026116414a8c19035e0d2222cc4bb09710d263088a211f6e105a0a3c2fb0692207422c8547028e043c574888913560f5448e481d85f611643ec8547028e043c1e8834915d2247236ec6dd10820664750881c923b222c44486dd135e0e6c6ab410f8976062427980d31162057401e810f001a41249868bca801b12ec3ec850b001a2cb21a4c2fb08b2151c57481471a9e12ec267888b111224744d5845b069226ba48ec4e70fb2142c9008535231e2f1a2a3c1470622051c17d90130c224b7c5978a16828f0bec0a341d98a8e16bc0ec41479a7a2cec4d684590c2224740a3862905fa25aa0a3c6110ede1cc40a38fd3124a4c2c588496b895e310a0a3c7311fa64c2c3988fd311223a5c0a38b2a912f225c4b549258ede1cc458b87750d321d0c25d84e70fb2142c23283d1240230548df8d4d24723f6c6568b36923b34f459d89ad08b218947df8f6105fa28dc4848c43124a24a448e845b06932f1c06283489677116425d8d3d1a4a1eac06986110c4a0bf44b58909192a2f1c7fa81af25cd2c5e5928b3b195a2c5a69ec6250e9a26b43088417165f18948de86ac935b11646bf839109de404c574860914023e1c4d68d9c936713bc3048c1d23120d5402d49ad85ee281c8c48a291aae0f441ea87d91b2511664d989ad08b20bec23ec4cf062211f42569011111526b617d845920262cba4cdc9ad0652266a4d9cfcb1a7a116417d8fd705fa310c25689b3247224aa621cc432472249a7ebc62501b625ec51b901112393f2e22c862509620ab27c3c32b21fd34f617d84591a7a1eac7c384ad05fa24aa7c3c7ab20260bf44934d3da0261164510c625055a12b48fb445985f6116228bd1191441116669e84590a2e3d0c4d745178c22145c44484cf08fa3edc42c81af1116036c5e545178c22145a22ccfcb1a7a189422c897d92fa48e448441478e1a051c66e44598c2218a43b78fb7035e116431d8f8688b312dc22c4fcb9a7a034c3088fcb0a2f18a43b787310a2d34f669e86110c4a0ab420b91f7072e458269ed0130c2218a43b787311a7933560c48cd49a4b3efc2cf860b01a61eac8dd8d2488b3036c98c84589ec33d847eb44b9831212e27f2c0d514da03327edcb2516424b144934d218b5234827ebc60b0b3e)))) (q (q (ReplayFast.packedGroup 6 0x300c8c6812784d24c7a003c08503b602c422b80071806049c12a804b0706107a093c2970b1a300c31d8fef0c96022422b834512aa098c08382690bbe247c80d89390c8e1dd41e2869f1441001e05881db010a182c30f83b308ae049c210825500960b240d2874f000d0696164804b04aa115c305822d124a2e6c20f84651fe1049e058861f03b6182c0938fef084e06fc0e3821707120d12093c0b10766212c84740b1810a02c42ce8deb034a049c1b941a5853602c6058836f0b1a06942bb804f04511afe3068f348caf177c48f860d1f6e209c197891a8aef06940ed80b106de16342bb83a9045115de85581af0b1a0d5c74282390aee327c2ef865720361dbc3ba876d0e6224ac3328fad199e1e7c3d08a1e8caf12bc99b45df92ce25144ab895d0cce4b2a2bbc2931d090696058836f0c1618ec1688fef0c0617dc0d292d70c0a0dcc27e858d04b2115c13485770cce257c48f860d034e2e3a2bbcf950bbe39fa1b7c0b10cad08a622b8ae0842b183441f40b18c3e0214058859d1bd608541668fef0096242c36e8021034202fc2bb85c923d9085630f8215024f14340934215952618041b9836f0b924c6a0f3c2a3251615fc13882208163187c0f380b104520b3402586dd0342066c10a42298452079e35f81bf038e1b7416686010e5a079c4ed472d8c3e085c8f68b7c8dbb182c1648db48d7f0a5c0f3821c8caf161414b8ecc816308a47f74085a01a02c414b80848713182c24483891175181630284a688433fbc06b908e81970e8c57040858162032c04281db0842195c14982068caf0e8c4cf44218b1a192c21040cb8162021430f80cb059a0994300858f04d215ca065c1db01620214227858f07461084325804b0592032c32b8085089e182c37589c50911195e2c78ae08c97099412c40b1810a195c1fa865703e6076c042844f06ae0afc30f8df70c960b44166897b038e180415983a32286423c1d98ae101d208345be826f0d7e04d408080b08c97182c325804b059206fc6da464b8c3e3fbc111821d0c0615ac3254657810a076c32b46bf84ea0daa32bc58f0842299c64f4421889e0e8c21089371f11192e96b83728c0b03f424e43f58b0a3b32183c3b3152508a62c78a92840f3a141da4085a01a0212093d1d7059a180c2fb90f6817f187c4e2857a810b0a6c04240b1912a166c16c83070d7d022636e9108810b0db41a881db074649e41b9836d08a209d42eb826d15ae021413880bf03b616ec1ab82bf01620b443028101024e0014114848b2402022454789431dae0f1476c408991be26cc4478f99011205d46fa8661040e3bb2044cec1151a3b4476980891d9508a644a88410451049e32082bf0c96049c1fa896d15161afc16c80b31539192e6f892011d0a22542cd81f30d7d1816074873d0226125c90086050c9600144a1464b8f5e380c73a8e791ce2398c71080891c1118164d6872c816311442eb8ad7010a181432085d90b760d5c08380f901d21cf490081270c9607cc4ac87af11be02c2325c0e924021cf4302858b0aae2a1446f86570c9602c232bc9530e5a108432b4a858f5e254c437891e8f5f2a144414229912a1ebc1df83c51e7e08a47aa47af8f5e08a47ad4a8f857e0b641834a8d9dce0f1476f4a8b9c0a384c70c8e0f1bf2382c0448e1492db26cc7198e071c3638c46fd80891c59192e39e81fb135902c614786c90d9a19bc85b864b01620f0c7078e65085a36fa058ce150162387a39ec73d12da0f1c1e48f5692db392c1e18e468e7b25b472644bf897e2592375c6eb0e7a0d12313c62724392a1654283c31c7e391c11f8dfc940f2a2c50383bb078a3dba545cf691ca60efc7b247978f2e36a40134a859c96380411f8e40933f162c4cf4345868a25564aa83c7078639da4aace6707923e222e5c5cb2081103e2ce8b83081e176c07985d6927720b41978922926f24dc2218449127524de4aa8445126d29c60699324946f13dc27c83a2907f210c7db883e944320ac1978920943f3abc4ad4a079caa0edc72b49f38ace0872420c2d90b37166c42089f2936726cc79749f3a03238424d9ce37078a3c9a4d6c9ad1c660f1c79149ad87920f0c71646579de2195c771498f9f462d645bc898f172526ae1d1899f889e2b8205cc0b91535265608282d092fb01341d4496d9eb23d7a4b5c11b21863ffc1b68275176d25660f9835724fa16741d1872d12b20c1c16c8c911dd1256670b86bf85b21afa446c6351d391cb671a8f25078a3cb2183c1ff0e5a0c1c33e86710f863aac1e28eac816707ec0ff80b28f671ecc103888c92a7254c0fd81ff1c99254e71a82071e2d08c62cf82a104da09d412e9235046227324a1c0a103fa24be147917900b923f616c8a9a912f430c47e4895912a225a495c953128635bc4ac492595620ea248ec8cb067627b2485c26514cd1b3e16c8eea8d7f0c1c39686cf1c1a1afc70e490381420a1c364866f173e490a47fceeb1e660b6455c48fda2820b42458c207040a07fc78048979c6638b41db8e2e816702cc72885911c79225644a83c5077e3c8244acc791e51223e75383c51d490016016802b000922367888d311e2921be7218e7d0b2239c23d9c7b31c6121061e283bb1dc920762b4836c8dbb013402782d08c970f1c1e487c31d6d191e7398e450b2239fa31cc7c30ea20012313caf51f9d) (q (ReplayFast.packedGroup 6 0xe8c31d81af1436008c5e39239055e18dc003860b043208340b780e90c6e1cfc27380ee82df0e8c06284a901fa172c0cc40b981ce40441d18087178e02e491c860b02de114c0f0ca4f03c23e241de8f8082df18dc0848ae10b46410205cc0871a220d42043c0b90b2e001c07390112472212c0438a1b055e18dc3058df702de300c3be849108a2081c08783a31d7222220b7c16f01ce02e480883a3000e2f1c31d83ff0212046c22885d9149e31a462c81e1068209d47b543ff82de039c15780b907cf1a0414c822082df039c50d82af017240440038bc70c7606bc91c86371096182c10c816f0efa124424d8389831e04520b7c3a302de03a431b873f09f61bcc26b84d50bfe47ca0b7c0250d020e8c06284a901fa02ec0b78199840e22542cd838905b211ec38886af0d221ddc80d8555158105be31b873f09f61bcc26b84d51fda47ca05cc0e714362f1c80882af0c6e182c34080b902de066422780cb021218ca0f0c3c307723e420b7c007247218ec50d82af0c6e182c10c816f0333186c3be416f889e40441d180e920222f1c31d81af0c5603f40b7819903c21c443488555135d066622783a30332210444a4199930a0664554416f889e0e8c0b78389912a166c1cc839311f905be22783a3112a166c16c8a97072a2a9205cc44f01ce286c01282af02de1a0480892391096021c5e38637000e0d441d183890dd603ec05c810f91060ccc62c40b98746293c7ce8f8b1e66300c08786cf01710e26084838915c10d460b7858483332a5c5528aa310ce01bc22383fe823f2d9c4558b27023e2aaa0b7cdf701cf08c40e180e702de12f4073c231033248ec2fe8d2901cd0ac64f9822281cf06641188f61033208c40e18c35000e0e8c006830901ce161433385b91f19039e4bd81c3052208443208f7f01ce042429d4211808a09820ccc23112f6070c91d82b10bee180c425819906a2084414f809d04d6087408480fb21210846118923b0bfa06640038dad1096168446981c3186a25ec062835507ce00341088419228d08460e1840f0422102e2c28b4e8423180430181c30766075c6e1838f08160842207c5a104de0a4412d43e794f62acc1e983e7073211ec38886af0d221ddc31485dd0a99066611881c3186a25ec0038355109600340cc8ab30746113c207830984aa0c245b6440f9ed2263c7d181070e563be2202c4c317e90d2e1a58b7487eb003411643e7956612bc1e9cb23067e0d0453a436f8a923fc4925435188d622ea184c39307322d5212ac39507322d22118c007099d08b657e8229865a278a0acc159139108562288a06840f20e444541e794c2276a0e7c33b066622620dfc3b71ed505661968aea824f003455940ef826e1bca044c9ef065a2c22003c007112e022414b8ffe811303bc0448007030e332c64a40ef800e03bc578889681df001c08282d1218a25aa044c0070112225c003829d1a6a25ea044c00701de430c00380ef14c2046c020910106ae0afc0f982191bc2049c5e382cd0c0617dc84786a303b60db4136815908ae0224601841f06e603fc08588ff110606fc4c788b882b30dcc07f810b0945049e003848101df001c168803f00c2001c1688105052e0dca003c0070d7a001c0778007024e073c5e182a1153243cc0ac826d261d073e8068127000e061c0ed80d314e21eac0868c550b1e124c4d5414f9b72107c2d14127824e412c00340b181620e645518b6316c2185c973413595762e4c5c884051719049e14d8007184a04d414b845705922d6c1328601029e081c8068126833b3a645b5414f95c2163c2c4826923c904d664a800681672da41c98b5081632e2c1cc8b64812b12cc6bf83810f4502162598d7f06fa1e8a003c0071ffe02141b48bfe810b3424003404b86a243ca003c0070bfa3fbc16686350be217ec025808504aa0dcc08380f92121021631a85f10bf602147f892d7053626d2025d00d000e025400385fd059a3fbc0258635038601fc469808506fe3fc422b8592812b163c036408580b618c404a83d2800f403444d80850c16001c615813506da39741188007010a30ac09a8e5d0166162c09a81db103a02c40d78bc7033a053a0dfc32d2361053e10a8ba10882221a058c1db000e02cc7678135103a070c0d781f30162300c042836d06e6103c2dd8357057e041c81d841f0b8e0d3c136814f033b220c0ce832d0e4e2baa0cec4af096246c419788a4829f085418486d10cfa1b24338884310de1f0c8c38eb081670214003813506da16746f580b10766079c138814f05a22f1c166908f0b6e09b40e480b2829f0214003813506e6041c07c81bf0592012c2ce8deb029e0db40f382710162182c2868fdd0f2e07040ce8ff723da02ce7f88815108602cc3d941bf8b3a37ac7f7850d0d8104d614d80078162076c003813508ae06fc1688bc7059a06bc04483f50b1a42ac64f89550cad06fe1fa858d039e012c1c181be839f0fd42c68fef0112115c0dfcc5f068904d604280b1076606fc1688bc7059a180c1598089211e4634023858f08ae0ecc20f8345091604d41f341bf8162001c0ed822900960e0c22b82c9009606fc1d9860b0dfe163c0e781a109120d12114c3b3084106fe30581a500960b240df87970ac615b411041a5844615ac10e40078162021422b800705a20b3413282550c020acc044841f070a) (ReplayFast.packedGroup 6 0x26dc0e782068147318c2e0408d873646d467b408996860ca4583408784d615d2041c2672559016e043805a80f338ec7ef40679df60d9c7a7403d80ce00f46a78079055e30940334079807a344404185b900ce001c03c83551566102a043c32d06662b72041c0670c16020c31b82af0c762f1c06e81c7019e36a2041c067184a187c01e80670c06020c3ec850b01ba0e148cc408381a612ec696403d80ce4ae4033803d01b9016e4d28329136d00f602d8089062a001c0338089010e00f402d807915660d54041837d017202bc7bd4083804a08dc003807906aa2fbc0438ab3045a02340eb80cb017d016e044803d000e0d54033860b0b0615fc05187ab00f202cc27c810f06fe0df402d873f0106037c057c9cf015e0cb44f4410f811202cc2ce806709f200943d58007007a08dc03c80a30b0615fc1aa860b17de08b404680bf073235ec39f90e1070a3d9450389110ab6084c78e40bf96ee16bc5b9408d9eda3cf41cc808c8167019c04487ab000e00f405185830afe0d5430580bf06fe0df41d18a3700b6276439f82190166037e7b98f79077e396a05fc07906aa2fbc11682551eda02ce48880af8b5e26a2051c0070b06049a044c03d00ce022405980af000e0d5403c840b24ce309204ec53f0aba30dc2a74089813a019c05f800713fe00f404e8067017e0224059837d072202bc0038355021e3dcc64a81af0432155472d87310eae0efc2df8f48811b2ddc1138aea8113019c04e80bf000e27fc0468067011200f404e80bf01661614057823d07de001c1ba835501463db479b8f670b2210d41ee86f50cde0ebc2be860b03e6186c3be8c95042e08641648f4d1ca641dc76240a3815e027403380b317de02fc0038399192a06bc0518ccf069502c65b8917081471cc43ab83990162271c1a580a301bd02360578457000e0d5404640af800e019c04e80bf016602ba05fc1c31ef902be53d8a7d023a3d2405789a8816700f405981d681732efc61240b38766019c01e801f004602fc1068c94813b04d404e837d023e019c5f7800701120e1c012803d01721eac1aa82371ed63dec46d80b3073245c205cc0070f5602e209ac3b3013902e605c84ed07a629ec05c84df1346266c27e874a823f02741d9900d0b09043e4d189a90b4e244205cc11d065a0ccc4d1899b135202e45578ad081bf2b9c590409d80ce001c1aa809d00b6043c30580de821f0274033810f1849037e51b83a301be25ec5ae410f8c06150a04ec06706fe2fbc003860b023e1eac22783550b46043c0f083d109522cfc04e411f80ce1eac227837f023e019c04180e8823f168c227806706fe2fbc1e8800706aa182c2548b3f013a02360468a06821f3dc40df8f76813b29ec1e9811d07320cb4199899b22ca2b42046c0670107086464a403d800e0d54033803d0112016c04180dd1a860232041c06701ba019c01e808906fa09cc5f7810f01062fd493085830bee0b340848e92810709bc04e800700f22acc137837d003e0d541848f671e6e114404182691ed23acc7a683f3047e26f2087c03d011b0ecc2dc4089870a037201ec00706aa019c01e808d00b6350c0448d1d0b7102260038355011a016c033803d09f204fc0f98dad1f5201e413785b9156609a40878391083610440448c2501a6325430185f70c020acc0b089d309fa492c10c813508923ce47a88eb51cae08fc647410f80ce30943018601071e0372046c03d00ce023408792e50be24982087c06701ba09bc01e808d013a001c03c837f17de0d543058ab3184a32542fe815907ea043c065c3991ed50236033800701ba01e41f180230b7209cc065808d0b0218641b7408d800e0d54559808d1f51032e27c840d01a60582046c5fd0bea0d6c10c8fee810f0234930403d810e00f4033884b184a180c30084c107460e3c88a4087800e019c01e808700f22acc1aa800700f2325402d860b021e032c5f783091ed5043e2e2811f146e190a043c067192a1eac61280cb010e16e2065d0130745021e0038bef019500f60338c250bee00f480484bd007b019c64a80dd06fe00f42288086807b12a40038067192a06bc61285f701a61eac06e837f17de0e2c1aa810f042a00f4085810302b641ec253411f8b8e0864503410f94f62acc1e980e787321afa065c44f01ce079c06540e786aa159c10c8a07112a0b5437040b9932e269a043c0e904320782033c0e7055e18dc3058a1b00ce1df41c380b9010e008c07784eb092a137a05dd28f265d019e05c80e71436008c157816f01ce182c4258bc71436009405d8023055e18dc5cd80b9010e03148089239000e019c2f9861b23e60e440a7810901f6129427e810f001a047c23d87110e161a947d68acd1239053e003884b01ce48e450d808700ce2f1c01280bb0172008c157814f01de13ac26f84990711053e05c80e71436212c91c808700ce2f1c01280bb00460abc246931301dd02e604380e71436008c15783e301dd019e5e3802501760abc31b860b0702181437980670c8601fc2ce8457029d021e04380e71436008c05c8385055e05be3ec80ee8173039c80883a314362f1c1578199017203ec0b74207866a211a0b7c0231f5612948f990530de502e605c816f01ce0abc1f3419982de021c05c80e7178e404415786370c160424065852b0b9e1a048b9416f810e02e420280e72022))) (q (ReplayFast.packedGroup 6 0xc0487e411d83c64bf206ec0dd012a189408e803d0ece242208ec0dd1b3a025606e811d012a1d9c5004095823a1d9c06e82c921f2025485d8fc50e6e110c25886b706ca147a164c0dd012a145c42c90fb21f2110c03882e109fa0f441ea86450691025606e811d1c4a188c15a86370d4243ec304809484631d9c08e4085810a1aa20abc4c51fe5047600680dd81ba04743b3814ba18e124208ec14b01ba001c26040dd829603743b3811d02ae0c0c427832f218e28220abc8ed0672207a08ec0dd218e03743b3811d188e055c118871d088e0b241ad87570eb21d7c39886d30dae1adc1cb435b8e3a36047a242c98c1a477c2d5835a84630c0c3b390df14b63174112800925ba16a43a1815b0eae08042e0411d82ae03743b3814b188e04741188339058220ac223865f105108c63b3811d102e23e419788e918ba089400492dd21ba36020abc0dd0ece012c0a7d0c7070d04764798339104903760a58c47029e081c31d811d05fa0374539411d83b604720a7c00702ad047608e832f029d055e0ab814b188e08dc10a8859088e08c418182fd11de00241648aaf0ca612a461089f886b708b43ac4231988e052c26188e70c22002411386ac82af052c1188157040d08c6246823082af052c623823710b20d6c18182fd11de212419d89690542167c34d815715310d6e623814b046e130c40b88ef0676233c879830d067a23c411391da845b14fc36a86d9236e30f2103c22d06060bdc48041c393e20cbc424414b829600f410381c314660ce444e4207988e00f40a584b1116e0ce452a41c3829600f45d1823903e6311c1ab901b0eea1db43328fad03860d6c3e08a630f7e081a1adc3390841070e0a5803d06b62e8a0a5c14b0962070c62381f306ae0ce410441c38386052c258803d188e28c452d80090a8216a426341c383860d6e34d880b054615a487941c3829600f40dfcc47039d052e0f98c4706ae406c3ba876d0cca3eb40a58339066e08240e181bf11421e343c58eaf113d070e0a583390656070c43c928d2421070e62381f306ae052c19c8209037f406c3bb86b70eea1a4c3b786d30e62107a0a5d01b0eda3eb43ba8665007a07cc1ab814b038606fc3dd87bd147208e4103ceaf0011070e80d876f007a12220a5d01b0eee1adc0a5803d188e070c10381be83870a8c80d87770d6e1dd4349876f0da61cc40a58c4706ae2bc40e1859f0d36055e1ad815702c1070e01e81f3083e070a103ca31061a28bc8148be28297081c62386250176081c2678c4702960ce444e901b192610820a5c207099e311c01e8a5514c628cc42b8a41203629ac0a54207888207cc623835709ae110462384cf007a07cc1ab82070672082411c860d20361dd43b686651f5a12cc450878d0f163abc45344b38eee1adc3ba86650ede0d1c45487910f1e051a103c339066e081c3d38836888300f42678625188e4a4401e8c47084e07cc1ab901b0ede1dd43b684b30e621d0c3328fad0472002422089e50f763aba267c03d054613542678ba289af0ce4258820889ab311c26a81f306ae0cac19c820909ae4a3443d885910f1135e15184cf1e311356623803d0c4a4a4426a8a551466215c80d844306761ddc4bb86b7206a2a6226acc47007a189415192910c1a18a43b7841b099f1a6c405881c896712cc10344c386720bdc40c44c197e6468a116c22d11d912462488fe2897b11dc00444b38f4e06fa118c63b0461129e80d841b0edd03de01180f6835b152c0d6446188c2326a252cb7d0b1d02ae27480aa89370a8456b44998ed2289a0e1c1c30411109e2138a38892b25d44b7885912e10d361a690f2868f1cc41a3449186720cac440448d8d360b440ab8a9889131cc485d8008888332b42138d81147d109e52d8859148d108645b88c31b02230220fd0bd072d0fe651a839b14850e5e2588d1908860e5485d84ff07f232cc1e541b1872e0e6c0d88554868f0e6c1a3441b9ad6081a20cc8f5066e2372207c6a90ad64bf2206c1790711102e8d38a4287ff18dc60e43f588ba12dc49643f389de06aa1f3c4af21f50f5e3128cf2816312bc05843d381ea12ec089438b89ee238a1a8c019108a0b7c004833706a10dbe0c680f506de12ec741438981ea04321c3c82f1d3e0ce441941ad856e06b21c2c1ab09d20e0622e84b70c4603d4848436f831a12ec07a811086b7252413042c993ea0b244fd4351865626821a5c96f065a282218ad32913ed0b263068629192636020a5c7770d6e1dbc38684ad0296454210ac81b04290ace4b9833b10a509ee19c832b10c1095619c8337106108de8b4929511e5089e11b830305ee089a11bc3d705fa1c4a116c2fd13e9089e2588906842b243417b88f8840f2fdc19c9258837f06fc42741e78962296a0ebc4b11461073e25881c30e4220f20e1c33b0385071e2588a5683870ce44ba41bf86760ce44b741998dde1f0a0b7cbb1060a0bf4543410f821e2852074c6270b8e03a20b0c4b71765043e13d8b4504f6043a0adccff199d056658c8b4307aa2cc20a7c9151236246442c8912826b0be4562411f874a1d4c167411d904e20944108859103d043e13e89b681bf167c14a826d246a097420a85d681bb0cbc43240cf96ce0e6c5a640bf817e22641978adc819711145a540bf866a0ca4443403d807a07940ca40b98a7e157a059c1cf015f) (q (ReplayFast.packedGroup 6 0x3dc070836f01c2189412b82b3a1ea1834985824a84f71a8424c40f79136038407b862504ae012c31290f507ae0e6430687410495075607a800b03aa2eec800827125f9095e07a84b70d52162c20783b3056e40041fa80cd1d190956136849a81ef0384312858e81e3189424c899110b243d2070c0f104aa0a7c2bf859f0c4a12ec07b821907e6038404a825b04de0b8210cc4bb0312081c65e821325f903862cf803d038a083410c92fd07a6081c07042558c4a1614078823189760b4a078c34303ca08c412b829f04aa1684078828704b503c697e82b70bde17f431180f1038a09ec27c873f00a90a1e1368c9884f7188c01e820d043203c484c818f0711095e07a803d046218942c281e922764a1c2fe85ef17f6389212ac23109ea11fc3548aff03560e7c1d0856b20024252118c25504ae167c2bf829f0c1a08c412d826d04d63262118c03d07ae18a43b7870d0e6206bc58082310aa6178429f8475168d08c61188399247d095e14886250b0a07a407a913b24ca188c64c8257043a017c80083b31e95095e312858503d244ec9328623038a40041d9827509490956809803d012a08348f88e2484630e641ca8b0a840f17f42f7854483af291c0eb8a42839704b419341c38212042c62a41b5800e02aa0a0c03d01a6061c64a80d118aa1f2a055c08b0d7a022c80981410396022c0c38a9904720d5c103829d06d60cf40e1860d036a109c10381f3011604fc80d90370ede1dd43bb85ad0da6199435b80ab15de000451f40aba03602ac3b741c38116061c0e5814115320d5c0da82f7038618345548aef153d070e17b81c304621e9c5514231811604fc42c860d0f9e051e0a3862883870bdc54b82c304a905060e5808b030e083c0e182310732050212ac60d20362e043b782c10bc230c20e1c29d0386435a103c2370462216410341cb83960826809808a8397072c35e808a8397022c0c381ca83af406c3ba86650d321dbc398860d0a7e37bc8ef85ab076e15720a0c231028248820e5c08b0032075c57881ca83af022c0da837304f20d420e5ce8105fa26020e3c29d2095070e1368d4a81a3034497641bf941e282c2668a0c82ab11cc6db400b804a4722000d0d3190620d44f38d8109fe140c0528287208e1b1c000800b238e1c1c1f08998828f1ddc35b87750cca1dbc36989e7028d02ae6b58a2c81170034003808b038e05540e184a908c202aa0aac1c3037e311c1ab82f705fa05520e1c1bf05ee0024045860d070e071a0dfc1c70116072c2548461038602ae27a80ab175a3f940df41cb8116071c0e1825706160d5c17681d705be09520aac4b10e020822045c08b02aa001c17b860d06b608c20aac00701161834118930b04a9050611884ad046d022e01e808b188e06d2045c03d0156406c3b787770e1a1c5c35b81cb02aa0bbc17b800901163f540a041558396406c3b787310eea00f430681c70b3a0a8c0aa82f700123edc0d7841b24c60b24159827b065e16bc5094155838e167480d87770d6e00f40aa90f315320cf40bc90370b4a49f421e851f2502437a0e5c03d1a82129a0dac6251b6102ae0068007038e02ac0da81cb188e095c1ab830b042a089c18a438789c61d020e5c0ab069e44820dac0ab0616072c0da8007070d0e5e0fd8c06870f0d5c10a8231070e08dc256831585be0c5400442dfa0361dd4332876f0e8618347db85a905be4b742df820118c50e1e0c684bd08ee0c5617b825484630c5417b88ee836b02ac0e384eb0c1a16746a98da1252e08c411b81b505ee0d6e9858008836b12b430682551f6e06bc16082b3036a239a12ad1590011072e055830b0c4a00f493d825505de0bdc948808b807a00240f983570c1a406c7db876f0eea1db43a186651f5a27941ad92f905be4b74757808b03950d6e01e80090c1a4c2c52342ef807a0bb479d8339148a21aa176c03d038e406c0aa87750b42075c65b8009067221c212ac1c709d6079e28590d082ab00f412a8849067625a2055c00d000e055417b82fd01563ef4197881682ab001c0e140ab85de071c275803d05da16841ad82f71a8200241cb845f01564c5c1c384a90dc6479c0aa81e6872f071c2d0803d0c4a4a441c3d01b0eea32dc38e435b807a070a176c03d070d05560aa82ec85df00340e3859d09d618d46a982ef06b60a8487986430bda09b413a86c304ba273485684070e0908c6275844d0462063438485a50a6e12a468342ef838e1674275863505460d6c4dd8e8b0c860cf413a85ed139a09b4361825d0432101c26f894d05de13f43fd811309521dfa1adc1c71aa60e1a170c44d23c23982159c2330d8509ee6cb887b10a108c622689c083c70acc19c85e50565070e13d81c283af21cc501414190ba29445238a5b095a1fcc664814117c5071e0068007038d073e61e87990e5d071e0e781c705ee0ce443241cf838e45840e38c4713ea184404a81af0012075c7db41c7838e0d5c00641c7801a078c19c8095035e18340048fb7188e0b84113860d035e3edc66787310eae1cbc7d686830d1a08c40e38d21039e0b240f342e18c1a02540d792731f6d0b262bf8e8a846316bc32d905b0c92328c1e883d509fa0b5432289f883c702540d7823105ee0c0c4318c4703c60822118c095035e2134623885503c718341ca84b11e690376713833110ad025611880dd012a) (ReplayFast.packedGroup 6 0x32f453091f0835b01c4078900d02b60acc036810f08b213cc0c4807d18aa057c0628b1523aa04c4727845b058209147c18478821f09040e6810e82b701b4078836e81ab0c241d18f0a80db1edc036900d01aa01c40eb8a1881ab01b43db900d035902764bf846d003207b2036c06d201a01c404e804b08da061c0e1409d80da4034038809d030e2a640e1409d80da403403882c3069a095a036d00d01e201c406a8a6f11f601b48098a49013a2972036d00d00e230ec806807101aa03c41278a6f14ba23ec1008a69050e01b4524809da52209ea036c09d0b1e01b206ac2b301aa083c80680f100e2404c0ea82c1056a474c10f8131064e056c125421f81e24034198899100e22a9c3a5420fa01a03540d6c07123a90356159818722ba093c15980d500e240340d6832b161106b6038900d01e206b4195821f15f608045818621041e13f427f8af701ea08b4470420fa01a01c43a58afa835b0cac49140d5830e0e2c4ce820f00ee03547d381ad08c5035606a900d01e201c4982858f0e72053c227919b1d920b1478642b3a01a0a1c0388c3a850f431c806807104ad093e80680f100e207341438a6f11f625fc13e81b305664034038824e858740ac41d42b7818e2512159c2a505650a1e806807101e207341208287021f0a9408782b38b1e3c1a143c07101e2403412081cd050e4a1431085870b72199c787428780e240340f4415b844a16a40ad4283895609ea116c4a904f5080630985ab045a1d642e08201072d086630985ab04320b9a13dc3991ade112437492cf079d086611682012579081610288b117da388a102c20103ee081471541d786520cac51541bf8e8e0e9c24140f1807a01c40df861d01e235040c681c3a2ba07a2078c1bf0c3a03c401e8071220e30ec0ea81c30b3e0a7c1cc89b9074608646d38e88838706fc30e803d00e230ec0c4827b03ae03c40ea81c301ea12ec088824519da031423e84fd13d509ee11881be84af270c50c8339110d093e86381e8843f29241958aea83d307a44bf81ed865a28620f4c337065626920dfc34300e200f40df914503da03c40ea8c3b220e07a40f781d7043e28ac9488a3b06ca42f49748dca843f14fc161833118b2221458c41ef853e0a1a0f4c0f503d215fc93281ee838b0a7c0f4857f117a071410f41bf81e201c40df803d201a09161cc81d4837f4034078803d00e2070c0ea81bf03db2ca452e41bf807a441c11c81f303da0cc43e481be83db1fb40df41d796820cc453441d5964e0cc452441c3968a0cc453741bf88921d2c6b792cb09561ba4392875720aa0f3c28f85c300a202841b2816b208d06c62c28f8881e31ad407841ad846a3172078c0f1070906462dc844f0b0a199c7d0814f9f46127c5c9411d8f8a009a078c4b705a502166c7800880e3021400380f1010a01c40a740f1810a1af408e808500e2189407884a90322431c94883031d0106460c380d526460e2a078c11d010a061c038901320361dbc398870d0e2e064407881ad12e625c44ba849509f213320d6c07120361dbc398870d0c1a03c438b8187065a45740df8a0b09f206c41a540f186060cdc07888d68323406c3b79013023a02140388b7b1d020c0c0c88d6b12e1064674083030c1a4c0c004411d86860212078c2c1058635ca042c071010a065401e8514810b01c418880f1023a183423384bb00e2021487a80f5031204440628191239a116c2578b80832301c4078830511a90476038808507ae465465440f180e203c207bc2b7023903c60f291f107b1021604281ab15b60adc0f692fc810b404c21b8623010a0254122838080e3226c03840e188d2064200bc187002d01b60c38609041e0e2c06a84f700ee412c12781ad1f4e2964840848524120e9c03683f70a360b8c4ed409d830e18241c580d5133a01dc128919b214e3174231853c80e303dc070809d01e203d403884bb038643d425783991bca3e2c0ea897d009a00941d9828283ab40cc08941c38bf213bc45e81ed0fe901c607886251322038404e84b100e243d46b78bda80e318944c884b10c12117425b8aff1bce13f429e807115b61262078c09d03d2038464c92fd04ea21da04ec0f1097602740ea86250386404c175827b21e902760788467097603d431180e1013a167c14f85d50eb6176c3f18ced1f8e09d47e485ef1709027607880f5097603840e19013031232f402f82ed096a06bc1d78c0307061f9c0eb860f013a02c416f41d784ae1a8420541c381e20fcc0eb889307ce40943b787310385075e1cc90fa838737bc44940f18c4a0acc80981d7132203c487a85a100fa12b40e1901b0ede21f439885e10732154c0d78c7c83870acc80981d701e201f487a813f01c208e4175800b03aa070c1da915f07322bb475d8e67060a0c0c9678a2885d7168465c826d06a1075e15981d7053e0bac143cd4b03ca0a1a175c2b320260f5c070860d05be06bc17641d783e60acc80980f50c46038411c81d707de01f41eb82e105d623645fd8de5184e070c0cc8be485c317f42f78bfa83af0acc80983d70c1a18a43b7873105c235ac16081d685671894177831503560aca1a8ce8f19310c560788095096e0752177ce2503ca47c2176c1e51ee906ae27a81aa85c3155461e825707f22bbc8d342df8c521dbc3988c3d1602095e5898a3481ef0a4c6eb40e19136))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7a10cc93f007a086451f42eb866e0cec1968a3f114a4ae4572421b96ce000455182f705fa086a171c00705ea28fa170caa305e60be410dca3f007a24fa10cc0012261028e5b08b650432028c4df4219843624fc01e8337147d028e5b080a3043224fa051c5ab06ae184c0f9803d137628fc19e832b01462d8a16fcf631cfe080c787408594ba02144ab42d39e623e842ad8f90858709a499c42b990022b6436242b384920662143cc4f189a190a125c5790df102ae00080ab098108c600080aa845b44ac5374135845a00044c18135007a258209ac22d026a2d02116c22d16060d3c125823084fb08cc12e427b84660c92125c00714d200041258ac4849f185427f88d08147302c3c38665225a4b9c0518546849726ec125422d865608b2125c2f512c10916616922c846327a419b822c826b000409a422d800e29a20c6c001121103a60c6803d174a480c29c80e921862652074cbe701d20e8c1a240e98746162c2b280e8831b480c5d283a3240614cc32084f3031a02541168ba5068a03a42738ff304621724312827506da090600091f684630d142e48095246212bc75c827506da0004269422d8236456c861418d845a2f9c0d6818d0a7108b614c853309e6190429c85db0b06063461d40938002024a10fc67500e5083e000871e840f2ea447b41ef959602ac55f41eda5c207b4935824112fd07b64ae926b13c50796045824113ad075e161846c817316ac30a8fad0d06449c16a80b8839f00041aa41c58b5e073a0e1c5831d1506ce51d82f5154106c60008916835b00044c341ab8002069e0da800c833b00040454191876a189a0adc0011305052e2a08fb124b61c62087c131167e03462f783268197032c0688aaa81eb001c50240d1800e48f40608a828197032c0d780071fde03041578a828197032c55a800701824acc54140cba12e1cdc35786ab0e5e1c541cd845b20de0f548b692c10952132c75f8aba81830ca454a40bb836e06cc502803d121d01b6036803d14ba02ec19c88be81771174561406d89ea01b44ab408585ea2aea036c31f14ba0bd40008aba80970c6c645401784ce29fa000c89b00da005c30e8001009606443b8404b80020dbc00bc00100da03d40a58001018201b4065900d030e2a642c7801700da043c224858f2026012c05d808509fa03441d1844f1f120e4c18492a71295034627c8c55018a03446c58b7f149a0c0c4a34085a3d611240d380851731043e0ad8b9c81ef0da491a40f5832240343b840d189fe405466e40cb92a240345c6404b83862db2000c0c10002167c025820f040e079497e40c794ca0ce4462404b818e07b40009145018201b40259117202607140f784b101a237fc3c0902508860e4c3b787750eee1c3434986b708f60f3c6e580c500b21032063c04b03da01b40608001228a07146ff8e29222e12c4812876f0eee1c3435b80c70f02349c8fd8a2309fa2bfc068839324fd031e0368001228a012c0f680c1038a37fc88b84b1204a1ddc35b876d1f5a03d471486230356034406384eb1b0a13f432492371671012e060804b000303dc06080010196232468881d68197032c07bc343000234440368733097608c407b8dff021e03442d584af235a14747d740cb800234441a18c3a800306b407a81ed00da1894227814b20260e8c00087330f02034406583930362100c734400183da1894036814b202602ec0d683a3027e113c0f980c104720a748638187238a0cf40008b8b100e20145a9877f033a10fc22185031eae42d477e40018c4a02ec0008a5506562be2000c0cb06ae08e480d8ffd0eee140428186b70a3e406c3ba86650002170c3f787f120c1052e036814b01b906b607b8adb03da1894060806d0176083c0948733222e1124036911709f203d47fe82e109fa13fc9348d8b035904a603e85a1053a04a48e2420f83da01b477f814b80da052a000c4470c1a18a47fe876f0eea1ddc28086d30cca1adc00041ed868640340ebc06d03ab2c3453240dd9c4e037444840f183ae475450c40d181e22db2060c0d101820d0c1b740e185720382087c4ef0fe90306060810e838725041818a40818301b40608a16835b2cac1808a4c818f38a480d87770d6e031c3b081ac818f0c04063919716550306060806d251a3a520d6cbe314990306060806d13c20cdc531410f821e01b40c881ad030e457474a41ad80da2e8a0c8c5d3060a0c0c511415b92b60c0c53140c180da0304087830314aa043c258844901820c0c0368977203609f495d410fa01a01b44e58a64818303040368fbb14a9030603680c1083103c69118b1e81830304068c06d142d0306224900d00da030453284b1254e034452f40c1a01a01b406080d1961e3a52060c5bb00da03dc06084a9017612c424381908183112419b89df254e278a042c519185e45d2036c89b00d901e64998071866a20b2036d00d00e20304078806d035a0acc0c484f308b229241cc815b1456021403c83a306520d9450c8cc323110216524839914de25e406887570e620212068c5c10b520022060c06d056613cc0c4900d02b601c408780c1035a01e418483a300e203c4806806d23aa0b048c484bb197a34ec67740798b3e03040c4807d089a034403c8ca0835b01c4806815b220d043e03682b3031203c4806815b00e2163c0878459035a475416080d50976) (q (ReplayFast.packedGroup 6 0x886671823f19cd08561138221193e085474581b11ffe37844ab844908ae3cc210ac001044e088464f82151bc2243a10ac221193e089c74581b105aa378410a895c844f001c1108c9f1d163ffc000837302f2089c11b860f036218a43bb86b70892147a180c0ab121d0ade15b88fa85f7253c125c00104962ad2174c0011506286417a8922836700040d9429585c60c540d8425381260e6412040e1825a0382104c8cd0b52232a0ecc1d90e761a643a1878718e10536003811680df28ec42f806f12fd01960008209029a019418083050f6a00f43cd420980ca0bec0a641db8c4a09020a6c14d000e000403281b50fa60bdc3e0414d80ca00040a687cd0f720bf401e879c829b019400082f70f990196806829500ca40343f6814d0f9200f406987a4829b019480682f30fd901a65799133245901960ed8d111012094c40881db13ca1d240a680650fc20ffc3fc406584121e540ed806500d21acc19c84d10f9222343ff42098d7a076e1048381201a0e1c3f0806900ca1ffc0ed87f909a21acc3c490c70faa48b419e83850f924ae485082e9178d0e16034806504120e0480687ff03b61fe426886b30f120e141c387e1218e1f54916833d06721e540c3838915022044632881287130cdc3d84387a01a0536195814c870b08241c0900d09fe1ffa0edd00d03b61f2480983390f290e068068802841340341044253800e094a104c0070f92082419587e0841308243ca801905d704c4175429580021f52104c339029b001c3e440e7800206d407386250c1a08241208295095a0532073c209000206d401e816f095e00040458c95035e08240da803d01ce05ba104c00104110b366228c390b7a31420eac59d2245045e8098001022e036c06e41bf86fa0eb208bcce12026000422e84b717be05841c08117008606fc1be850d093a17dc16680dc8127024c0ea438199c2404c0c7436fa2a6098206ecc3b0116037214fc29f03590dae150829d0b1d0d963f48c190ba2115a0bec933105a05f44ab422b809e06fa0b6c3a3075201240b6408180fe08ac040411f89de13c408f41ff87320d9472381ff1e250d960fd8cd2868704d400081b502b50bfe4c581b51325032e09880ca842b0d0c89341b18362403410a41b1800e24c40d88335105506c6003893125720ca449040d385fe034a0b7c00102dd02ae05581b0804300843e2435b8002497a171c2e314dd0d4e000929686a300042704165805e059206fc27501bd0d360008c6c869707f44814215842a259a1a2ce5903fe3c7a1a1c53f0b561e0c3c287870e621b6433142ad80020ab218dc31b201a297218ec3951d46351c785431b8c4a0a5452a4237800208da14ac001036a0ab213ec29504f90c5600082f515950c465a282e1057e00f406989668613430c31d42f180020bc4507831106122462178ca7905e20c4653c803d141e403417b8afa8613001c56982f914f10bc617a891885df36f41dd8da6817702ec4c9409587de02520bdc00112ca05ec0044277800e0022125c2f514a507962d781d91aee43020d9c1b3127905ee17a8ac881eb00043a640d385f20302014c59d005213ac31a813101e900a6014863509d616745c180d3030207940bd83ed01e905ee06980290c6a13ac2ce8b8303021ea40bd41e58c6a13ac2ce8b83016a07920bdc59d22be05ec21240d180d210c415c40298052034431a84eb0b3a2e0c39a8141069e06b20c9c62f0359050632185ef0641034614c859d0a12167401484eb23d200a40c980d1001a092a068c59d01a6034427581410ba2171c1a9827681a304c40688594817702ec560424b81a6160c31a84eb0b3a2e0c88341e595be137a0c9c0290c6a13ac2ce8b83016a136c0688642805318d4275859d005203d431a84db0c86182c05a40298b3a13ac31a864301a6167427584c507de17b43058609129a166426f8133063a00a42128fb904d6098c13785d503ca16ec0f9857f1f860bbc6738d751ac2342c6ae8193049641ca177c2ef1a36300468b8cdf0df219d403a42ef85de0bc44078c1285e3064c17886b10d8e41cc8818c2885e3471c87586f900ea305a177cd0319ea33c421c86de83cb17ac2f385ef0c0e182c2c591e3092e122c17890b103da079426040298bda253418e859901a64404177844d00fe44bc135826304de007c014830914ee063a184c59d0baa0dc46af87ad0612336c6618cbb1962331c3728cb4861316ec0f987ad061235645e283bb1ab90c261848d7d17a237046d78d1702d201a421a836086130c4418483bb17710c465e68dab1b3235e4689843900d205a41b0430986120eec5f4430980ae1b9421c8d1b1a1e01a415c42ef8bda166406984eb0283167420e40d38b3a13ac31a86430dce1bec069873504661f5c2f784fd0b3a0c8419e82750bae175421e844d06a60d3c0a0857f130d0506636800d026a184c6ed911c81eb292c32140d381a613ac26f85ed0b3a2f3a069c6e70169032e6558326818300045608001140a030443a80cb066a2a52065c00101e9030600080d3178e2a0c06581410181032e0008aa101962b22176c0d3192a06242798e910f950bae119834f06490856000821485c7298c118c2310c4a0b860008676843716a4378421980ee0972051c00104322a8c17180a284330b8458e40a3927e086c10c8b1d1a3a0bac4df81c30146) (ReplayFast.packedGroup 6 0x1866af829900c1020e303860b06b101866af80010bde181c30581ab049a085c134808304ce098c0068ab300c233ac69b80bb05e643c2126c0b90bd6179c16141ab8522357a05cc24d0c0e161414486070c1606ac09a824d01720b842d585b91be502e613c82950c0e182c14e80b905c60cdc4f740b98002181c2d582e70b8202ec05c8754852b007400086070c160a5418080b90b5640c2144c1ab0c0e182c532801d12ba024c14e89ca835709342dc8df30c0e182c0d5828906862e52144c2890b522e5a144c6070c160d0a0d5c5af03561a22126c7d70c0e182c12682a3039a162c6808283815607b2132c3c51b4d09660268382849b0a646af4245977a2f442ad8be884871d1411bc45b0db5081e2d487450f0a1ff20fdc4af03f5081600e895c82db457c0b642019a8202aa033c06706ba0d7c77b409982ea02620ffd0810d35076e3c38665221905be0008b1f003a249c01e824102de3474590416f82de2c9400e8927007a287454382c1230505be58f816f01ce2c9c00e8597124d05be0b78b27003a1014493416f83b600f40b741fb8962028a0fbc1510eb907c62f5930080cb019415c41e780ca41e20b2c06502c906e6032896283670194204417b80ca0d8206bc06515b103560328f9281a7019481e40c180ca3b8204ec065089502660328c88810b0194343405b80ca1c0a01fc065216900ce49d801d807e001c04282fd05f2403430a8001006609ac01f8271003a016c0d78a7f15662d145a192e71679016e04282fd05f2403400e803304e6000401f826b04e229fc02d82d1192a035c6258061968a2acc56e89b718c22d0a02dc265006500fe01f81f3035a242c019403f8caa030400e803f201a0b8a01fc03f02f6016c27381e680b7030418d900d010a0bf40608060807f021406082fd05f228ac01f80c1003a021417c805a807f186468a803e80c329241418a6480b728a45128201144500fe00e808505f203045148a1d14460a0c18d4033803a07cc806858f010a00cc0fd81f705aa00fc02d834502363d4a02dc033010a099c0fb82d5007e327c0f990c2807f32341338f08806700cc02c8c9f007e0a4c019805903e623ac0e68007007f00cc02c8c9f04ce00cc02c88eb193e07cc00e82a5049a021417e82f9018200041a28de11456005c559403383e600cc01f8de1035900fe0198e39010a07cc000803f006638e404282fd000203ec5e38de106aa2acc78f403f840e0c241aa4033800e38e404282f9018207cc8408ea9007e2f9c081810b02123b5477a8ec302ce02b404c81490066158201fc1f31c7242047548085018205ec17e90c300c2090c01f8ef51ba63b0c0a4885e803b0074003900d022e016a037cb1b02c1016e00e900d010a0bf417c8b3d164e0e6402d806f1f7e034c22d809d178e03149618b42813b2c9c22d8b3d0732185456e82ab03722d0a037c05b0b3e0074806808505fa0be459e8b270732182c0008c59166a01bc559824501a62cfc05f406f978e031425c8b4280b70074806808505fa0be459e8b27073226dc1ce87370d5e01bc62c847b018a2f1c02d406f810a403417e801d03e60bb4059401d810a030417e82f9003a4034515401d803a07cc037900d0b1501be04280c102f60bf40f9900714ca01bc00581cd061a0a844858a4922be430c0ff406fa00e030404282fd013a25fc0f981ed14ca05ec31a801d065a286401481b3072a01bc7ff85b109ce17341d18d88813b07cc87982a10d3609c4840820480df030404282fd0139007604280c105fa07cc00e9007035a299474581cd03da25fc0bd832d143200a40d980d50b620a24037831c803b021406082f903e6000411b827104e607c48558265003a29dc0308d5b05bd090e12c8c8d010a0da407f8206846f021406082fd05f207cc11b8e8b039a40340f683fb026908de6f08a2a81830c0c11b40858486344406081f3000202140558a048183000415f800705d2003406042e99a22090e80681f3010a030412581f3010a090a125c0070155021618180848487063407380c0846f4034042c2bf03e600041ad808505ea00040f9835b066e264c15f82371556090c150829505062b02121c2f5000207cc1ad8243030e0c52121c1f306e60d6a042c08505ea00041a4423785ea00041c3417b860a2f9c11b82f505fa05ec42f901317ce1af418d8a4901a6090c532417b860a2f9c11b82fd03e604fc0bd824b1e06121c1c0832f05d10e0653681d68497311c11b82f5060a2f9c125831a82f7311c0f9823705fa0c145f381b305ea0c6c069813f03ae110c17a817b0f121adc7ec817915320b8c127800882f70bf417a81f3245a0cf487982e3049e05ea11bc30517ce07cc1c0823717ce07cc00080ab158203041c281ef05062aac1c3d01306290e165f3800101820e1443a818715320cdc4c9438597ce0ce4060438183e60c145f380ab000203041a4c6bd062b0ce443a4305a01a07cc18282f5097608dc18180d300022b0425b8aab08b62744564430589760c6c25b824b81a607cc0558a651492090e9648008846f000411b8aba81a7090c17e80d3000e403412542438002090c8068ab4848700040698303000e27e2069c00104862a24182900d01a5090e12182fd05f2402c598424385fa0be430d8b30847f0cc41a4422780020c0c17b89048443088412182491a65))) (q (ReplayFast.packedGroup 6 0xefc6ac8d5d1ae21f1c2c2919f19cd026e03083c51ab218241df8d5d06fa3bbc4be8638805f181c008802f013605dc2c78ddc82ef181c2c791aa8137181c04d402f8c0e00bc04dc58f17c900be30380110136163c6ee824d005d023e0478177177207f466f4177840607d2047c061178a339c0fc8d0a807f0184303863d0c1600fc047858704d605a4680825b050505a6030863d0c16066c0c2408f80c2023c01f82630445035e06b827f05c104ae030904b00fd035e303860b042a2cf2047c001041a00fc03085ef0c0e09cc13886811d9a003414c81aa807f004403086070c1218f4305803f011e035c0958be517b215ac2b3820d17a22fa41308bb9076e16f45e682e305c20b2c02482c520963c12095c0d70472023c01f8011025615ac106921706c626c2095c011011e00fc6ee812b1be615bc5e9412b83e617ac2f385a502d215c206bc08f03e600fc008812b01ae15ac2b78ddd1be605a60b491ab1a0105a62de8609078a369c1d18eef07de203c61340d7802204ac047803f17a6159c106921701ae37041df8dde81af182406b8db308720eec6cd86cb074619ac33683ef0d7643ac03a8c1b17d63714135837b07ba16446a240d78c0e182c06b412b811e00fc00886070c162f945ec8567041a2fa45dc80d78b7a083c1188b8881370044303858f17a5023e04d803f002215ac2b78ddd011e37ca04dc0110136159c5e9409b8bd6179c30381a8811f16f400e81b0807f00440308d711aca2f142b583bf1ab900d6030822118122ff411d8c04805f340403086070c7a182c13082828023004409580610c0e00bc01a85850b1e155c0f9803f17ba023c5e683b9034a2f42047cbb900c22f1430483a308260fbc5d380750cf22e7c6e8806784e22ef201fc607025600bc01a858f00c216140d281f300c21824134829b1ad2023c6db403597ca34046f2804d053500be008812b00c2181c0bf803f006a163c6b88d0119ae080c017806705de026c83e85570cd641346e882711a55026e0308d710916300c2498ded1b9e24d4138843302f634aa033c0611ae2080c30483a308260fbc1598c26806b00440958034807f0044095803f17c9015e030821c807f181c2c7803580c215a2008c03502fe019c5f286070b1e04ac5dc8061002208740308bb5179205a45e281f317ca159c2b58be917a210e402b8247007d019e03085e70c16019c04d836d0325026e033812b00c2088a033c09b006a004409586070b1e019c06b817f0219035e0838061034a01841b881f30c0e182430582b104a6018406b8d5d02ee365206bc06101ae32ec6ba8c670872016a06bc0510d9619ac0bb8d79198636ac21c80d682ef182430583a30596104c7dc813f0d9619b4875802f034630343ed8bf880cf181c2c781f3013600bc01a8011025601842f7911f020203f41b681a5056205dc0068067077635e46ac8dab198605a40dc406780c20db4303860b00ce31041628a2a82ef01841b686070c12182c1d1841320e2037204dc035002204ac30386091a0233ac2c781f3013633c41dd8cef074610042098cf517fa10c40bb8c5b020219840b48cb082ef05cc330409b80c2069201ac1cd025601843048269006a2f746b48db70406023e1dd8d9f0746104c1f782b3183d00d6030860905362f145e48bd100ae0ee45e683a30802104c1f78bd5174e10c401a809b0492023c0b48177176a3f445f0429b80c218241e383c11b2a35741d1841304060fbc1598c1284d32ee467883c119f5073603080110256073430381a50b1d099630481fb266107365f28de5009b18fc31e8265265601340a282868023073422b826317ca36346f680111bca0f041328fc31b7900460308d7117ca04ac68082030a62335c0088c030926373c643843300b500465f2812b1a0236f400882ee812f01840508097181107361318be5039a369c17783c709163792131c6070b0908560db8a2a8077098c5e6803b177107363038fc30b0a04ac6808d8d1b7a3f44008cbe5005e01846b882030c7e182431e8cd702d207342188dcf17d60dfc2008c27074a004414341cd97ca01846b880a101a9061668281cc825706bc21e829b042a09a45e6812b075e0a5c31f85e70c0e182430580930482155439b86a70d5e0f2c254834d028a30fc8fc83511ac6142c07c8534825701846ac80a10c1600742f585e70c0e18241778d95041a161425283c11a26155c2d28d9f025649141b98cc30cf60b84049824106ce4b2c15681850a4a05ac6d142698c12182c027932b05862f4415c818104720e8c00e83ef04d10b0e161804f00c24cac2f585e70c0e182431e860b0746457c209818104ba2f9413784a4858718241d1860b042a0ae40c08239009e4cac00e80610bd6179c30383ef0826066460483c1184e307c1068585094a04ac600855717f20d9c1a542b9809e39ba152c04f00c2182431e860b039a002c46383ab08260dba10ac60b039a01842f585e70c0e00740d680ab12160a244ae858f042a15cc1a1429b8c0e1824305829704a50a663038666852f01847ff8456852b181c304860b04a50a2603091ec84f3181c304860b012609041cd80f484d3104c0cc8c1284cb0f1c6d34263806200bc677424d9dde099210bc1ed19f506ae5598d9081770b5c54a40b98c0e182c156406180c202e42f585e70c0e0a5c14d858f0585) (q (ReplayFast.packedGroup 6 0xc00885d7091e31cc1398d1703fa2c1413a8d7c80571824165863d00a2000c0088061077e0174015844d0a4e0754039867f1b8a10c4032808519f1019666680611aca00442dd860b001607cc0324085999a01846b28051002216ec101806580ca0212039cccd00c23594304837f17d625f48af8c1b188a33e413a814907be360a015c60905960efc02e8003091e00ac63d83bf00c2004431e85d71cd601cc030933d0c0e162c13981f31a3e2c14042c2751b0501ce2db80108057182431e82cb077e0174001848f002201842008413012e01cc2ea8d71184e321c6e78275005610c46c6817302ca03540478d0080e7182416583bf00ba000c008807300521432039c4130006182424782cb0c7e182c039813d1f8228f473d40738826025c20086090006123c165863f07de01842f684c50e0a04fc0428d61182e00ac03986790cde1b2c3e18cf5011f07cc1524085812e0144303843106f61be437a809121d219bc04283b10aae162c0f987c30c722fc4083816717f101761f780030022018431f85ed1baa35a42268401082602846e48c1f0056143426280290e0a1be409f821e80ab156c09a402d82aa0f1c8e140058406023c2b58d008007000c02a80110b76018431e801d00ba00141ab8fff005e0dcc0c3828902021754012857f013200b40a280331ad1026661f8fc30271009600e86070c12182c055882d227a0adc62440058c12004402a800300ba00141d18025020203e403acd9f028a30fa012c0611ab2368c31f86070c12182c661816b06ce009461f80fd0a6a0d346cf40258c16181c049801d0002182401682e5027e026a002c011004a0154001805d00c218fc30386090c1617b4226834d000a35b46ac8d6901fa0b2c20084130202137c6b0816306a204dc2648c96800b1824303860b004a0044226834d00aa000c02e801d00ea001405b80fd1b3e378c66884131f7205ac1b38c1f027e1c8a002c02500aa000c008805d013200b40028413187d026600e85bb06c600ca03ac0a107de040407c8d9f1892063c209802d20ee04fc3b28c1e80bb0a54018801d0b7601841ab8373020200cc03083c71ad1000e02a8025002216ec03085e70bda1284828805d000600c400e829506ae0db41b9826d020e09c40198c671a1630e46998175062640fc3bc4033814224ba001c011004a01542f385ed0942414402e806100663564050801d18de05d409d8d1304e636ac21d809900060352019c01120a2018430386090c163f0c1be915f12fa069408681ad0156061c940803280bb01843048d6d003a01d41f7805d1b463bbc1be915f18460acc67e405d8c1600740308d6d014216ec30386090062017433986cd051e0d5c129407580c218241d185b5013a368a02ac5e70bda015403a84a0813b0dcc13c407580aa2f84012905109762ebc0ba86070c12182c04e8bb5020e11445d583ef06261a3c34a90eb20ca01d45e68253003a01841b6826d178209c43b18bbc80eb01845e286091dde0df48af8ba700ea2ee204ec061178a181c304860b02f20d9c1b9810d02de024c1cc8259179901565f080250c7e181c305805517ba05145d5802f01f22ed429a85130559015603080fd02020dcc02a409b8116460202ac60b0c0e024c304824100c211545d5863f0976039c1cc9181179a46740b14025804a015404d8baf214a2f7204dc061002239ac31e85d700aa026c012809d1baa03f401b8c44813b01840088e6b0c7a175c02a809b004a179c2f683bf078a02740798605006e310204ecd9f0926015a04dcc7b20a203cc7a040579b2a366c1df8bcc80ab015c04d805502ea37641e28be0813701846b283c51789015631e806100220154735857f01c6414460185d700ae42141ba80530b76026c5ec8be117aa00fc1f8842d010a027404884ff07b5026e1e28dd91b8a10cc13980c11a3d015e03080110c7a175c73580e320a203cc6cd8bcd1ab2368c2168175018209cc689405581c60044030863d0bae39ac30390510aca162a012c5e70bda12a401280e3094100fe0308054804b009401f4055a67a02a45e2403f80222f6401f804f828a311201fc0610c7a175c73585e70bda193c0798604804b18fc254853307922f845d78025028a2eac017c06101f20dca012c51101710046017803f00c20874304805701362f3416583a3002218fc31e860b22be013c012837f0302108c02a90452119026e008805717b2026c03086070c12182c1db8bd117ca16142b28be90b7a0004170820f20960e640458b7880af00bc0f9803f0022181c0bb8d1f00ae366c32783bb1baa36cc6ee85850aae366c0188061267a0174335904d03be0b642498c7a80af004401f81771a3e018499e802f03e618fc30386090c7a182c1d182cb1bba16142ab805722be013c012837f0302108c02a82511f723514622880d0cd21d420bbc09b005e07cc01f8609078a0efc0bb8d2b1a26345c1d18eef0f8e03cc1f78c0119be34bc2de880e82ef0efc1e483c5013600bc0f9801100c2181c304860b00ae46ac2c2855702ee3f846cf80010aca36ac2de82e1041e412c1b9808b020e08b461f41778c7e182431e860b07460b2c8af804f0f8e00941bf81810846015412887e51a7e310440686690501015e017803f00ad026e01781f3007e004403086070c1235945e28d0b267a026c335904d078a) (ReplayFast.packedGroup 6 0x17c01c902f0066084c00780610c0e182c1b9803b02b60a546d58d1318de368c61f8cc30b660b640ba803f814a079a01cc0030c0e431401b80330b0a16ec0f980610c7e182401c810b06e6058c008838320a1004601d8011052a304201dc061052a3562008c80f07de025400840398006181c8628037006616142dd81f3001e01846f48d6918fe378c60f843b00a605d4031403780064204819863d00c20984303860b0002007405581ad06a6243c4ae81ed121631d2019c0030062003c2f585e70bde084c934857f0af60ebc002829700060164018843d079a1a4c3ba86e90e62181c304860b052a024c1208d971a2631bc80d82d9159100c6007800300c2181c31e860b0bae00c4085810906e600dc16682e08063179c2f684a0805f000c2f386070b1e084c0f8400f8b4a000c02c80610c7e181c304860b0002003c7ff82950126090401784af0116406c7d781890eea13f434991b90a6d00be001860b0c0e01840078fff035a017c30482950bce17b401781890062042407d8275002a0e0c2514031800600c4081863f0c0e182c00085e90c7a09d4137827302823c6c541832b140900c6007802f031218fc0ae85e90c7a14d40888275017a09bc2858141027900be305860700c2003c7ff802d80020372015c02b000500460018609052a0e8c4058c110022330c015c10b020a01d2008c0611ab2000c3058607035a017c30483672302226461f814321de3272007c6090c0e003c00181030022414427e860b00c2042c1b985a50126090415692cb05c2039c0d6805f052a12a40008275002a0ea41bf802d1aaa319c65d835f00562a52016c60b0c0e0b840d6801d000200b454a87eb005631cc6358c7701a2315a016c35d06ce32fa015c00300c218f478d82d705b6084c35c4015800201843038d59198631bc6bc836701750046305860700c2000c007810b06e6024c07382950206000400282731a2635646618c6f06ce0b6454a400f80c2181c304860b001e47b41a6400f8c0e182c00780e70512024a007c6070c16004414491070006003c02f86090c160a546cf83a3075201f420987e5006e3122008c061000618f460f80150022098200ac0611ad2000400186070c16005467d824912fe020c1628373020a312200ac003002343146f2400f803a000c03086070c1218f430590811a7602ac130913d042d001600186092659000e0018005092e00aa002c015000a003c1e083c707920044016844d1b6500ae00a8005001e12a40018011005614a408a402b80c218f473585d701e6193a00ac005001e12a400183c1002a044c002800f0bce12a430486070bda000c1e08015094601340fd80110c1600741a68115227a061c3f287ac802b051430486070c16125c0178c40801f001400886070c12182c00a800f175e00ac2268145175600be017834c8057003c5d78005000618241d18bcd0772125c5e8400f801e0056002801100c218f473585d717b20ef41e18bd101e62f32007c0e3000a12a408a80010006018430386090c1614a41a68c6906da0b64033400580060044030800517ba00c45e8800f179a0edc1bb8be517b2171c2478baf003a0a541b9836d020e09b45d58271178200e40568bbd048a065a007c00517ba000c007848f175d003e30483a3000a0184008863d005600cc01d800f08262fac2eb8bd9007e011c5dc8bd5085207cc0308bc5002216ec1378bc1002a09d436681b31791011e304804907520044030863d0746104c2eb803303e60b2c3058181041a01f41288bbd04ea3ee45e08bc90ef62eaa007c03b000a00ac01981f301c618241d183ef17ba00c45e88061178a00442dd863d0c162e9c00785d717d210045ea880f1772457c0c0820d04ba2ef41368f1b21c5003e5d3860907460fbc0308bc5002216ec31f863d0b8e108c1bf915f001d00ee0028be48067181c2c58be4805700cc00e802a806718241d18061002218f420985b70bad00ae304863d07460fbc0028bdd00620044030860b0056457c0c0800b04ba15fc043402b974e01845e280110b76003e4078bb8800b0184304802b001e00c46b48d9f07463bbc1be8fc307de307c8af8005056633ea018c48b0005003e015800300c2003c2458d68801f00ac1e2804700060044050803b089a122c6f2849718fe003c601907b0ad6329c0728d22801f000c01583c5008e004401d848b1bca125c63f85c71bd20fbc05080310b76181c6e48379052a0d5c007858b03e600ca007c435002216ec2ab856b1b8e348c2c8800f1a9209b46c340478006122c6ea403b8062000c01580110b7634e424583e519a100ae00180110b760184015802d078a00c41dd8db31aba34e41f28cc6805b18241d1802d00064a7c02b402b805600ec00885bb003a01841dd8d5d006200cc1ab8294807700b417780030022018402b8d591b2a149405085c71b56123c21c8c6f1bea327401d81f3040607f46778d1304d605a201dcc6f00c2356400883ef000616ec023803b19de00cc02d880f06ae330c0fb8c10808f01846ac80110142000c2dd86090c160144608804700ba08e403e828b21de1b2461f866f20ed0176023807f1b763a1a028c63f0c7a01ac83d842480570fbc03086090c1600ac6db8d5d00a2104c609805d033208e412481d319e101760308d5d03e6080c1528cf080a301846ae80a10c7a)))) (q (q (ReplayFast.packedGroup 6 0x34564407d801a2a5203dc00d13dd01d600689dc80e700345c94071801a2b8a035c00d15d501a60068aca80cf003444c4065801a248a031c00d12790186006897e80bf0034472405d801a24ca02dc00d12c90166006887480af00344554055801a2de2029c00d0fed01460068051001a015c00880530d7a2e445c3805516ae4abc8098b7680ab015401a8053801a014c00483391195015e00680571196001c19c800880af0154175800d00a301445834055801a0154583832d13d901560068055188e2e4202ac00d0a1e006448e4053801a00f400e896480a300341858089065609da020d081023601048aa402589e20092006c0010019013e5658ac9155e2a82026c2932095011635e804d057e011422c8240808b12ec02691d506b601141488696808b0afc000804d06b64754279802908de0b84023823903120074287813f01ea0e6c0278b2d09fa0e8c1488445068e01141988783202e2a52027d1d5009a13cc0148452809b1af48944047809a031c02386bd009e08a400c8afc809f061c04f8204809b00f41024049896e1dca023c18d007a024a022cf5703063bf2001c0030f2d00fe00192fa8077000c7e64039800604ba01bc0030a4100d6001807a8067000c0f5403180062e6a017c00317f500ae00185448053000c8c4402580063682011c0030a5d006e0018642801b003400d80230c4a0cdc17b82fe8047008c0da801b05ee0ce443640238046006c003813f0c4a06d41ab80ab05ee1a7409487d1156e2a6c0f784b10c1a051a011c0070401006e003824b003600946a081b514c627f430880230c520a743bb86b70636112480f851e804b06d4003801b14c6008c012831b0892086c0044025800e006c0da8a63004a062c25e4025800e06d426e40238962311c18d401b800e06d400d824b1a1a25dc19d832d10ae0064508401b800e092c151801b036a002487982c9067a458c52f401b89623ffc18d401383b64302008d00d00220004009801b036a2ab200dc01b007a00040da830e80370074113800711e1004e00e800100220d4401e916e80230044009801b06a2071c17d401b8026275200ac9c508560382009c03d003a253a008c013003a004401e8929066a208a009c0070023004419c8a4d00220ce40ce900d14a500460f18853047e004445a88ad002a22bc68e8012802b004c0e188b305820b9a009c01d10450046000886905ee214a007c007007a0014000890f0b3e0abc193811914fe0cf431b801704ba003c9188fb317ae255c4a784bf00d1003e00b803d1266352c03840058b3e0abc1938bcb04be054c00980290089000e008800f00060184304863d000a175c00d801500860e0c0178dbd077a377200dc0050022000c03083c3052a0dcc082804e802b003c030863d000a175c303860b1b3636ac6ac80230b7a3ffc17040058002004400186070c12182c00d8005004a00ec14a8241095e05140158c3f198603ec1b38c6f002a2a5416c82711a25009600d8003002212a400780610bce18f42f6837306da061c7ff829701fe04141a7802508a217543d6846b2121006e00884a9000601842f385ed003600c437e82948037000c008800f00c217ac2f386070c1218f400d8a610ca215cc2ea906d026a02c46f9401ba05e000c81986090746010c008800f00c218f41308033003609940ea802f1ae100ce008800f0006018430386091a0633c4680802f04261a140ea8cdf03f60152018c00f00060184303860b1b2a369c01780231ffe06b4109857f1a26056c2ad8daa8047004400180610c0e18243058145069a34d461f401b8002004400780610c0e182431e860b074640bc13082651ffe075400680d70105004600180110206003c030863d00361754001801101f64314303860b1ad233ec6248001058a03fc668837306ce024c0d38a2a803700440018061003600bc00280ff02060dcc14a8d9e803700443ee8002802300446f2801b002231fc0308d69001e37a400185ef0c0e182c2c7802f0b0a084c93480051a46367c16c8295052e07bc2de8dd48037003c00880611ad231fc001863d0b7617542eb90c519f600dc0f982131a4642a402f8b9f0d92440c60f902f1b3e0a541ab81bb02550046018800f00c218f400885d50036003c030863d000618fc6f98c871ae23774217810b0212335c14380ad01a5006e2928456802300cc018800f0006018431f85ef0c1218f401785bb0bae43142928109253e00dc08581f30426017c578857f25fa008c1d4801b080e058c008829519dd006e30483a9005e000c862800d00360d9400c83550069006e31e800d0c7e109403080032202020413680350036047201ac60715660a546bc40238006003c030863d0bae10f402c85eb0c0e182c2f6800d026a008c1c78391079e1ba43988def0125008e01180610c7e17bc303863d080e0f8c130816301de08f401a80ae805f003c0174033891600c60198031000600e40858de48073003c030863d0baa10f400185eb0bce181c304860b06e60b840d682950126017c0618da706860e0c2b840338006431401b8213001e018401c803319ce340c67d8c5b19fa337c619810b05b205d421d803f196100e62f380030bda03b2019c0030062431401b805f042607cc01c902f0066042c63f8de31b3e312469182d902ea0a541ab822e806700c400190c5006e) (q (ReplayFast.packedGroup 6 0x3e740f083c106fe0e9c0218e76802f19540238f970072005c00380db0c760c7c16783070045005e7cb8f0d0caa011c000803b002e045c00780eb0106002201dc65507aa002201cc4b7005e404c7868655008e190401c8bb31f12036c06c8395002e05c4066823500a100e68098e4924124b4c77984c900ee3e7a01ac0bd003202ea015c04f00c1008e06080b10a7e00ac27c84f309ee008c01a82f100d6184c27f845b0ab2023439780c51f5a4074093864c806b14fc0118035065202a201ac0352042049a01ac85b06521e0c0b787310ab1008e050809500e2026422d84ff067e184c43f82ab2042027a00cc00300460062017c45d1cbe1e4a011c6bd2572000c055401587360262006c075089201ea001c009002a000c35e800d04da010408c80470002099c13a82711a96016c01181170a8208e418585a9005e027c04c80130662018c01e801a805f16a41ea80c91b4a3d747a38f2b0a0e14140b78053050a40e2011c01500061af4006826d0002099c6a582710c6e00ec13a833d025a01040528069012e0f541798ce90036030401e8121138a4c7a006c00d04660c82006c00d000500560018189000613cc0af8003002a0036157800c802b000c19382511fde0036022801a800700e4001804104f6000c020800d06321bca006c33d001200ac02083270c0617dc300801107a2480413a8ce904e215ec0604003807200bc02380090006007c00290a1024a006c809800d07aa008a006d0a100360c9411281250a8202144c6807d048605ba001c00900720034017863700e6025c27f83d507fa030401a8069248e0ad4193823505c2048400a8002806b025c1ea84ff008e150430a80550bc60a9c6a883230d660cf43c4922c801b00e40178047001216a4006809507aa048c3a290130daa1c3c05980a3212e47e40d780c5058e2f2c00d400d801216a4023854109fe2abc80980a108b60034112905925c6470404f400d89fe16ec1928327067a0a9c15a887f0c2a0032017c02f023200d48098047012a02cc051845b02960022017c02f0232011c0008081003600242a08039001213fc00686150552015455792a90f061c5c80992a10141015604b83d50ed6116c8098054810300040178119006a13fc004800d01361e0c38b92a1010e020204dc4ff0fbe4aa400380a4805f046400f80350136025404c802f06824bdc040409b803e0014023809b0012150404387190e361a9466c822514fe0c8400d9013056a090411b807c8137002402380050a82021c38d86a50662336495f801a810f0f54579929d2026028a042d0a10662006a011c0230131020e04b8095049e027a040d013014101fe00d80ba80ef1314286405b898a0fa2026c4c507d500462728010809704cc008404182620042015c4ed00210096274801080431194008401b80360b8c01580208037010400d80110b420134004804b004a0c6a026c0b9009a02fa00dc05b013618d427585a10035016e1f7804181360104023404f865a021a025c4ff0002021430a8c528057007c016801f0112167c002863700560c6c0278083009632bc008805b064a0c8408c82b51312021202dc6370b3e00ac95b404b800a18dc2cf802b016a41ec95b8324808311141ca8653001100be000809e804f001c01e801d018d008e179809e804302fc00f80bc802f026c0db809c801f007c08b400584da007c2cf8005001e0a7c12d400f803e0014007826d067a00b400b80c1001200840088ce907aa02dc198809a8043032c1e88ce8802f007c002802d04da167c087826d003e001401680270042012c00b81dd0359008600f8005005a09b40118327004201dc74d4027857a072a010c0050576489c0e8857f07660b7200bc637000a2714001801f004206b2002c26d0c6e0cf41578005064e06bc0e481c1008e005c09680270012071401f80c0802f09b4007859f002e48d2007c26d005e0074007402f8c6e00bc00f802c8047099c00f81cf0046007c0c78041067a167c13a826d04fa17648c98219257205440d78ff703a2011c2bf80c1038a0022020c023003e063c1368d4b08a1008e00f8041039e167c01480230a4614b407485d6808318dc0e7401f8542412c879825500b6010403f80070542167c0b6801f09b244bc068404180fe016c0208007008e02041cc80830672015a020c0070b3e01040ff408180b60a842cf85510036020420a80d18bae2b1c2ed40818542167c86d825c80ff0c5c18682a10b3e016c03f85d70bb6162c2b2850d010101fe150805b061a013403f90f28103117425b91be80ff004428684511d8e41fc345905d21021bb202dd0f3009a167c46c80df00350146048832f00e1013e1ab81168013000403f805101020074179805b007a0022006c00d009d01160068044808f0034023400f801a003a067c00d0411031e006817c8187003418840c1801a04d205fc00d01e101b6006806c817b00340f440bb801a075a05cc00d04ad01e60068078816f00340ac40b3801a033a058c00d017d02be00680b2815b00340a740ab801a441a054c00d166902960068b44814300345a4409f801a2a8204ec00d1379026e0068a3a8133003458c4097801a2d6204ac00d1699024e006882c81230034451408f801a22fa045c00d119902260068a2a810f003450c4085801a2812041c00d149102060068b4280ff) (ReplayFast.packedGroup 4 0x2ea006c0af000e01fa005c655022e12dc008901308ba002c14e800d0c5a0124320836d06e609b407b400d801a004400581bd07221954011801f000e12dc80981af008e121c2aa87310eae006c19c8091011e022c067820a8017001c25b800d08ba002c00b822b02c1005e006800700161954008801f0b1e006c25b9013008e000406c80cd0342067c0cd8017090206441c8802f0011005e32c85f5071900460068017007a105c06d806e801b30d40128011087a03ac006402f9b1e02e419c86d5244e0164045800f8c2a081a006c655001e0044056800d202630d400d84b700da112419c808a801b30d4012800f002210f432a80eb005e0cdc006402f8636112417140258caa404c016400f986a003a008c6550022001c31d9013016100460129013002211fc20984110caa2b6c00b825f046a02e2012c0110046113c007c655001e00d2011c655188e045a008c01109ea0c7c32a9013004600dc05c4023802213d418f80178caa00d2008c0110caa404c00b81610092036c32080bb2026195408b836b0421005e32a814d0722404c32a8047006a003c00d83390012194c04540118caa117400b8025202612dc0538049063e3e7401781bf06fe3e4400883c1181e39dc07d81050cba1ca401680c124ea1a042dc82d2802f005c0ab84b71f22))) (q (q (ReplayFast.packedGroup 3 0x3fba005c0030c6e00c4060847103ca0162000c001004a003c002801714fe0894157803d0026046402380090a82000c31b8079003e002c19a834103ca008c04880c11f0a00a41ea803f002a047c0268f668017026466c87490d664a74005816e804b005c0098119001e000c31b8033003e008c054800b02de116c62c80270519008e19a8341011e4bdc0058056803f016419a807c802f000c0164013801e000c00290a10059003e061800900060004016803d0b5201e4007833500260162007c047000600b41578009001e1b546724015802e0cd400a816e802f015c1cd8090801f0294007807c801b00640068011857e) (ReplayFast.packedGroup 2 0x2aa000c331001202fc0048089000200640084009807a007402e80090666017a004c03d003a0174000832900c9001637b8001801e000400b800b000a428402582af0012008419a8013007a0174157863700620304340819503b201f2005c0052142012c0108003007a024c0338005055e002400580138392)) (q (ReplayFast.packedGroup 1 0xaa000c0010006001c00d4003800a000c15f80b88007002c00081c70016000c00e832b00c9002e15f8034800b00140064009800e000600480010036) (ReplayFast.packedGroup 0 0x201a00240018001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41693 : (runProg 6 (evenMask 217) (s41693,get4 s41693 0) p41693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h87 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s41693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4659 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z981 28),(R Z5323 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6726,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4973 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1198,Z5428,Z1198,Z1198⟩,⟨Z2185,Z6220,Z2185,Z2185⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z579 76),Z5091,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1407 28),Z5578,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2409 63),(R Z6394 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3674,Z7490,Z3674,Z3674⟩⟩,⟨⟨(R Z780 u12 12),Z5208,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5828 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2701,Z6580,Z2701,Z2701⟩,⟨Z3881,(R Z7801 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1021 u92 92),Z5345,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,Z6088,Z1973,Z1973⟩,⟨(R u121 Z3059 121),Z6775,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5009,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5462,Z1223,Z1223⟩,⟨(R u107 Z2238 107),Z6268,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨Z615,Z5112,Z615,Z615⟩,⟨(R Z1495 u94 94),Z5612,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2482,Z6432,Z2482,Z2482⟩,⟨Z3755,Z7605,Z3755,Z3755⟩⟩,⟨⟨(R u65 Z847 65),(R Z5231 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5864 u117 117),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z6616,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4167 u114 114),(R Z7848 u52 52),(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4932,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1081 30),(R Z5376 u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2038,Z6142,Z2038,Z2038⟩,⟨(R u126 Z3207 126),Z6824,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5043 u114 114) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5497 u114 114),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u76 Z2284 76),Z6316,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3522,Z7040,Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z5151 u114 114),Z653,Z653⟩,⟨(R u63 Z1560 63),Z5645,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),Z6468,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3801,Z7662,Z3801,Z3801⟩⟩,⟨⟨Z895,(R Z5271 u114 114),Z895,Z895⟩,⟨(R u36 Z1827 36),Z5982,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6650,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4952,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1128 u94 94),(R (R Z5404 u114 114) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩,⟨⟨Z491,(R Z5069 u117 117),Z491,Z491⟩,⟨Z1358,(R Z5538 u117 117),Z1358,Z1358⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨(R Z703 u94 94),Z5185,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨(R Z2638 u52 52),Z6510,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3833,(R Z7725 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R Z943 u23 23),(R Z5300 u114 114),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1897,Z6018,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6688,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4687 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z997,Z5329,Z997,Z997⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6744,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4980,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1204 u23 23),Z5435,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u107 Z2217 107),(R Z6228 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z587 76),(R Z5096 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5584,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2423 u43 43),Z6404,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3696,(R Z7537 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z797 76),Z5215,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1701 65),Z5835,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6588,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3885,(R Z7810 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R Z4917 u117 117),Z35,Z35⟩,⟨Z1041,Z5349,Z1041,Z1041⟩,⟨(R u7 Z1981 7),Z6098,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6806,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z5018,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5470,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3473,(R Z6969 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z624,Z5119,Z624,Z624⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5625,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2489,Z6440,Z2489,Z2489⟩,⟨Z3761,Z7613,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5956,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),(R Z6624 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4937,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5380,Z1088,Z1088⟩,⟨(R u36 Z2047 36),Z6154,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6833,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z5048,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,(R Z5504 u117 117),Z1322,Z1322⟩,⟨Z2310,Z6324,Z2310,Z2310⟩,⟨Z3547,(R Z7165 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z663,Z5167,Z663,Z663⟩,⟨(R u63 Z1569 63),Z5715,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2547 121),Z6478,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3808,(R Z7680 u52 52),Z3808,Z3808⟩⟩,⟨⟨Z907,Z5275,Z907,Z907⟩,⟨(R u36 Z1836 36),Z5994,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2911,Z6658,Z2911,Z2911⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4958,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5410,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6192,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),Z5074,(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R Z1389 u92 92),Z5548,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2380 126),Z6360,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3653,Z7283,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),Z5193,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R Z5775 u114 114) u117 117),Z1640,Z1640⟩,⟨Z2648,Z6518,Z2648,Z2648⟩,⟨Z3840,Z7771,Z3840,Z3840⟩⟩,⟨⟨Z952,Z5305,Z952,Z952⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6026,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2950 121),Z6698,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4715 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1003,(R Z5334 u114 114),Z1003,Z1003⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4985 u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u87 Z1209 87),(R Z5439 u117 117),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u107 Z2223 107),Z6240,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3425,Z6893,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5102,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u30 Z1453 30),(R Z5602 u114 114),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2459,Z6416,Z2459,Z2459⟩,⟨Z3712,Z7567,Z3712,Z3712⟩⟩,⟨⟨Z811,Z5219,Z811,Z811⟩,⟨Z1712,(R Z5848 u117 117),Z1712,Z1712⟩,⟨Z2735,Z6598,Z2735,Z2735⟩,⟨Z4083,(R Z7825 u52 52),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u23 23),Z5366,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1990 7),Z6112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6812,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5032 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5484 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2259 36),Z6294,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩,⟨⟨Z635,Z5124,Z635,Z635⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5630,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2498,Z6448,Z2498,Z2498⟩,⟨Z3776,(R Z7625 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z875,Z5242,Z875,Z875⟩,⟨(R Z1791 u43 43),Z5964,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2839 63),Z6632,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5394,Z1108,Z1108⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6166,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3318,Z6838,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z477 76),Z5058,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5513,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6334,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3583,Z7219,Z3583,Z3583⟩⟩,⟨⟨Z680,(R Z5172 u114 114),Z680,Z680⟩,⟨(R u87 Z1584 87),(R (R Z5739 u114 114) u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6488 u52 52),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3824,Z7700,Z3824,Z3824⟩⟩,⟨⟨(R Z914 u114 114),(R Z5288 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨Z2923,(R Z6668 u52 52),Z2923,Z2923⟩,(R Z4345 u114 114)⟩⟩,⟨⟨⟨Z268,(R Z4962 u117 117),Z268,Z268⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5418,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2138,Z6204,Z2138,Z2138⟩,⟨Z3355,Z6870,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),Z5080,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,Z5561,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,Z7373,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),Z5198,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5780,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2660,(R Z6526 u52 52),Z2660,Z2660⟩,⟨Z3860,(R Z7780 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R Z967 u67 67),Z5313,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4906,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1012,Z5338,Z1012,Z1012⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u121 Z3046 121),Z6761,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4989,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1215 87),Z5456,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u107 Z2234 107),Z6252,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3443,Z6897,Z3443,Z3443⟩⟩,⟨⟨Z599,Z5108,Z599,Z599⟩,⟨Z1484,Z5606,Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),Z6424,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3737,(R Z7586 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),Z5227,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1726 36),(R Z5855 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6606,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4123,Z7836,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5370,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6126,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z6816 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5490 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2274 107),Z6304,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5142 u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5639 u114 114) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2505 u128 128),Z6460,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3784,Z7655,Z3784,Z3784⟩⟩,⟨⟨Z885,Z5260,Z885,Z885⟩,⟨(R u36 Z1820 36),Z5974,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6640,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4263⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨(R Z1123 u94 94),(R Z5399 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨Z3323,(R Z6854 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z481 76),Z5065,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1349 28),(R Z5517 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2334,(R Z6344 u52 52),Z2334,Z2334⟩,⟨Z3610,Z7243,Z3610,Z3610⟩⟩,⟨⟨Z693,(R (R Z5179 u114 114) u117 117),Z693,Z693⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5750,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2625,Z6502,Z2625,Z2625⟩,⟨Z3828,Z7708,Z3828,Z3828⟩⟩,⟨⟨Z926,Z5293,Z926,Z926⟩,⟨Z1888,Z6010,Z1888,Z1888⟩,⟨(R Z2929 u128 128),Z6678,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4377⟩⟩,⟨⟨⟨Z291,Z4968,Z291,Z291⟩,⟨Z1182,Z5424,Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z6212,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z6878,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z5085,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1399 28),(R Z5566 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2394 126),Z6382,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,Z7453,Z3668,Z3668⟩⟩,⟨⟨Z758,Z5203,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5786,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z6570,Z2664,Z2664⟩,⟨Z3866,Z7790,Z3866,Z3866⟩⟩,⟨⟨Z973,Z5319,Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),Z6042,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6714,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4667,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z5324,Z982,Z982⟩,⟨Z1952,Z6052,Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z6727,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4975 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1200,Z5429,Z1200,Z1200⟩,⟨Z2186,Z6222,Z2186,Z2186⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z581 76),Z5092,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1409 28),Z5579,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2411 63),Z6398,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3675,Z7493,Z3675,Z3675⟩⟩,⟨⟨Z782,Z5209,Z782,Z782⟩,⟨(R u65 Z1695 65),Z5829,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2710,Z6582,Z2710,Z2710⟩,⟨Z3882,Z7804,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4913,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1022 u92 92),(R Z5346 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,Z6090,Z1974,Z1974⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6793,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5010,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1226,Z5466,Z1226,Z1226⟩,⟨(R u107 Z2239 107),Z6272,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3470,(R Z6957 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z620,Z5113,Z620,Z620⟩,⟨(R Z1496 u94 94),(R Z5613 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2484,Z6434,Z2484,Z2484⟩,⟨Z3756,Z7607,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),Z5232,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5866,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6618,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4179⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4933 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z5377,Z1082,Z1082⟩,⟨(R u36 Z2041 36),Z6148,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6825,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z436,(R Z5044 u114 114),Z436,Z436⟩,⟨(R u30 (R u28 Z1300 28) 30),(R Z5499 u117 117),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u76 Z2287 76),Z6318,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3524,(R Z7105 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z5153 u117 117),Z654,Z654⟩,⟨(R u63 Z1563 63),(R Z5648 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),Z6472,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3803,(R Z7665 u52 52),Z3803,Z3803⟩⟩,⟨⟨Z901,Z5272,Z901,Z901⟩,⟨(R u36 Z1829 36),Z5984,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6652,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4297 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4953,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5405 u114 114),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2119 121),Z6186,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6859,Z3333,Z3333⟩⟩,⟨⟨Z493,Z5070,Z493,Z493⟩,⟨Z1381,Z5540,Z1381,Z1381⟩,⟨Z2345,Z6354,Z2345,Z2345⟩,⟨Z3647,Z7268,Z3647,Z3647⟩⟩,⟨⟨(R Z704 u94 94),(R Z5187 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5770 u117 117),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2642,Z6512,Z2642,Z2642⟩,⟨Z3835,(R Z7732 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z945,(R Z5301 u114 114),Z945,Z945⟩,⟨Z1902,Z6020,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6690,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4693 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z999,Z5330,Z999,Z999⟩,⟨Z1959,Z6060,Z1959,Z1959⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6748,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4981,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u23 23),Z5436,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u107 Z2220 107),Z6232,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z590 76),(R Z5098 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨(R u107 Z2428 107),Z6406,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3707,(R Z7544 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z800,(R Z5216 u114 114),Z800,Z800⟩,⟨(R u65 Z1703 65),(R Z5840 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6592,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4077,(R Z7813 u52 52),Z4077,Z4077⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4918,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u23 23),Z5350,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1984 7),Z6100,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3105,Z6807,Z3105,Z3105⟩⟩,⟨⟨Z387,Z5019,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2253 36),Z6284,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩,⟨⟨Z625,Z5120,Z625,Z625⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5626 u114 114),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2491,(R Z6442 u52 52),Z2491,Z2491⟩,⟨Z3762,Z7622,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),Z5239,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u114 114),Z5958,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2830 63),Z6626,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4938,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1093 30),Z5390,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2054,Z6160,Z2054,Z2054⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6834,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5052 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5506,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6328,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,Z7175,Z3548,Z3548⟩⟩,⟨⟨(R u30 Z664 30),(R Z5168 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1574 u23 23),(R Z5732 u114 114),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3818,(R Z7683 u52 52),Z3818,Z3818⟩⟩,⟨⟨Z911,Z5285,Z911,Z911⟩,⟨(R (R u36 Z1839 36) u52 52),Z5996,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2916,Z6660,Z2916,Z2916⟩,Z4313⟩⟩,⟨⟨⟨Z247,Z4959,Z247,Z247⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5412 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2126 121),Z6198,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z6865,Z3351,Z3351⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5075,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1390 u92 92),Z5549,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3654,(R Z7288 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z714 7),Z5194,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5776 u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2649,Z6520,Z2649,Z2649⟩,⟨Z3854,(R Z7774 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u87 Z956 87),(R Z5307 u117 117),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6028,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),Z6700,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4461⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4723,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z5335,Z1006,Z1006⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6758,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4986,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 Z1210 87),Z5440,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 Z2224 107),Z6244,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5104,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u30 Z1455 30),Z5603,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨Z3713,Z7580,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1723 36),Z5850,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2738,Z6600,Z2738,Z2738⟩,⟨(R Z4107 u117 117),(R Z7828 u52 52),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4923,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1051 87),(R Z5367 u114 114),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6813,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z5033,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),Z5485,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2269 107),Z6296,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3501,Z7001,Z3501,Z3501⟩⟩,⟨⟨Z644,Z5125,Z644,Z644⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5632 u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2501 u128 128),Z6450,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3778,(R Z7628 u52 52),Z3778,Z3778⟩⟩,⟨⟨Z877,(R Z5243 u117 117),Z877,Z877⟩,⟨(R u107 Z1805 107),Z5968,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 Z2842 63),Z6634,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4944,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5395,Z1112,Z1112⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6168,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z478 76),Z5059,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1341,Z5514,Z1341,Z1341⟩,⟨Z2323,Z6336,Z2323,Z2323⟩,⟨Z3585,Z7222,Z3585,Z3585⟩⟩,⟨⟨Z683,(R Z5174 u117 117),Z683,Z683⟩,⟨(R u87 Z1590 87),(R Z5740 u114 114),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6492,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3825,(R Z7703 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R Z915 u114 114),Z5289,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1873,Z6004,Z1873,Z1873⟩,⟨(R Z2925 u128 128),Z6672,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨Z269,Z4963,Z269,Z269⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5420,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨Z3357,(R Z6872 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5081,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u28 Z1395 28),(R Z5562 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2390 126),Z6376,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,(R Z7390 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),Z5200,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5781,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2661,(R Z6528 u52 52),Z2661,Z2661⟩,⟨Z3861,Z7781,Z3861,Z3861⟩⟩,⟨⟨Z970,Z5314,Z970,Z970⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z6710 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4907,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5341,Z1015,Z1015⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6766,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5005,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1217 87),(R Z5458 u114 114),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u107 Z2235 107),Z6260,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩,⟨⟨Z602,(R Z5109 u114 114),Z602,Z602⟩,⟨Z1485,Z5609,Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),Z6426,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3738,Z7587,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),Z5228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z5857 u114 114) u117 117),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),Z6610,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4131,Z7843,Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4929,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z6817,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5038 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6306,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3517,(R Z7014 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R Z650 u69 69),Z5145,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5640 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2506 u128 128),Z6462,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3786,(R Z7658 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z887,(R Z5264 u117 117),Z887,Z887⟩,⟨(R u36 Z1822 36),Z5976,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2878,Z6644,Z2878,Z2878⟩,Z4269⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4948 u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1124 u94 94),Z5400,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6178,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,Z6855,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z482 76),Z5066,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1351 28),Z5518,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2336,Z6346,Z2336,Z2336⟩,⟨Z3611,(R Z7263 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R Z699 u94 94),(R Z5180 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u30 Z1608 30),(R Z5764 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2632,Z6504,Z2632,Z2632⟩,⟨Z3829,Z7713,Z3829,Z3829⟩⟩,⟨⟨(R Z938 u23 23),(R Z5294 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1893,Z6012,Z1893,Z1893⟩,⟨(R Z2930 u128 128),Z6680,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4389⟩⟩,⟨⟨⟨Z292,Z4969,Z292,Z292⟩,⟨Z1193,(R Z5425 u114 114),Z1193,Z1193⟩,⟨(R (R Z2162 u46 46) u58 58),Z6214,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3378,(R Z6879 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z574 76),Z5086,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1401 28),Z5570,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2396,Z6386,Z2396,Z2396⟩,⟨Z3670,Z7454,Z3670,Z3670⟩⟩,⟨⟨Z762,(R Z5204 u117 117),Z762,Z762⟩,⟨(R u1 Z1672 1),(R Z5819 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6572,Z2665,Z2665⟩,⟨Z3868,(R Z7796 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u28 Z975 28),Z5320,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6044,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6718,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4633 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4681 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z984 28),Z5325,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,Z6054,Z1953,Z1953⟩,⟨(R u121 Z2964 121),Z6731,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4976,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1202,Z5432,Z1202,Z1202⟩,⟨Z2187,Z6224,Z2187,Z2187⟩,⟨Z3388,Z6886,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z583 76),Z5094,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1412 28),(R Z5581 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 Z2415 63),Z6400,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3677,(R Z7499 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R Z783 u12 12),Z5212,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5832 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6584,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3883,(R Z7806 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4914,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5347,Z1023,Z1023⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨Z3071,Z6795,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z5014,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u72 72),(R Z5467 u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u107 Z2240 107),Z6276,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3471,Z6963,Z3471,Z3471⟩⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R Z1497 u94 94),Z5614,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,Z6436,Z2485,Z2485⟩,⟨Z3759,Z7608,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5869 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,Z6620,Z2825,Z2825⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4934,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1084 30),(R Z5378 u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u36 Z2042 36),Z6150,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3228 63),(R Z6827 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z440,(R Z5045 u114 114),Z440,Z440⟩,⟨(R u28 Z1302 28),Z5501,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2295,Z6320,Z2295,Z2295⟩,⟨Z3545,Z7137,Z3545,Z3545⟩⟩,⟨⟨Z657,Z5155,Z657,Z657⟩,⟨Z1565,Z5650,Z1565,Z1565⟩,⟨(R u57 Z2516 57),Z6474,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3805,Z7668,Z3805,Z3805⟩⟩,⟨⟨Z902,(R Z5273 u117 117),Z902,Z902⟩,⟨(R u36 Z1831 36),Z5986,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2905,Z6654,Z2905,Z2905⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5406 u114 114),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6188,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3335,Z6860,Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),Z5071,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5544,Z1384,Z1384⟩,⟨Z2346,Z6356,Z2346,Z2346⟩,⟨Z3649,Z7273,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R Z5188 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5771,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2645,Z6514,Z2645,Z2645⟩,⟨Z3837,Z7769,Z3837,Z3837⟩⟩,⟨⟨(R u87 Z948 87),(R Z5303 u117 117),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6022 u52 52),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6694 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4709 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1000,Z5332,Z1000,Z1000⟩,⟨Z1960,Z6066,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6752,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4983,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1206 u23 23),(R Z5437 u114 114),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u107 Z2221 107),Z6234,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5099,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u30 Z1449 30),Z5600,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6408,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3708,(R Z7559 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z803 76),Z5217,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1704 65),(R Z5841 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2717 u100 100),(R Z6594 u52 52),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z4079,(R Z7817 u52 52),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4919,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u23 23),Z5363,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1986 7),Z6104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3118 u128 128),Z6810,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5030 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5482 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R Z6288 u52 52),Z2254,Z2254⟩,⟨Z3491,Z6977,Z3491,Z3491⟩⟩,⟨⟨Z631,(R Z5121 u114 114),Z631,Z631⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5628 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2493,(R Z6444 u52 52),Z2493,Z2493⟩,⟨Z3763,Z7623,Z3763,Z3763⟩⟩,⟨⟨Z859,Z5240,Z859,Z859⟩,⟨(R (R Z1764 u100 100) u114 114),Z5960,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2833 63),Z6628,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5391 u114 114),Z1103,Z1103⟩,⟨Z2070,(R Z6162 u52 52),Z2070,Z2070⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6835,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z5054,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5510,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6330,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R Z7200 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u30 Z666 30),Z5169,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1580,Z5736,Z1580,Z1580⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6484,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3821,Z7697,Z3821,Z3821⟩⟩,⟨⟨(R Z912 u114 114),(R Z5286 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5998,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2917,Z6664,Z2917,Z2917⟩,Z4319⟩⟩,⟨⟨⟨Z259,(R Z4960 u114 114),Z259,Z259⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5413 u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z6867 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5077,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1391 u92 92),Z5559,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2384 126),Z6368,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3656,Z7321,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),Z5195,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5777 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2655,Z6522,Z2655,Z2655⟩,⟨Z3858,Z7775,Z3858,Z3858⟩⟩,⟨⟨Z958,(R Z5308 u117 117),Z958,Z958⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6030,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2952 121),(R Z6702 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4904,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,(R Z5336 u117 117),Z1008,Z1008⟩,⟨Z1965,Z6076,Z1965,Z1965⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6759,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4987 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 Z1212 87),Z5441,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u107 Z2232 107),Z6248,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5105,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1458,(R Z5604 u117 117),Z1458,Z1458⟩,⟨Z2463,Z6420,Z2463,Z2463⟩,⟨Z3733,Z7582,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),Z5222,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1724 36),(R (R Z5853 u114 114) u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6602,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4115,(R Z7832 u52 52),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4924,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5368,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6814,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5034,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z5486,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2271 107),Z6298,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3503,Z7004,Z3503,Z3503⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5138,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5636,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2503 u128 128),Z6452,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3780,(R Z7632 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z879,Z5244,Z879,Z879⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5970,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R Z2848 u23 23),Z6636,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5397 u114 114),Z1114,Z1114⟩,⟨(R (R Z2080 u72 72) u103 103),Z6172,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3320,Z6849,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z479 76),Z5060,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1346 28),(R Z5515 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2325,Z6340,Z2325,Z2325⟩,⟨Z3608,(R Z7225 u52 52),Z3608,Z3608⟩⟩,⟨⟨Z685,Z5175,Z685,Z685⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5741 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6498,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3826,Z7705,Z3826,Z3826⟩⟩,⟨⟨(R Z916 u114 114),Z5290,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1879,Z6006,Z1879,Z1879⟩,⟨(R Z2926 u128 128),Z6674,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4363⟩⟩,⟨⟨⟨Z270,Z4964,Z270,Z270⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5421,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6208,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5082 u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 Z1396 28),Z5563,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2391 126),Z6378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3665,(R Z7421 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),Z5201,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5783 u117 117),Z1659,Z1659⟩,⟨Z2662,Z6530,Z2662,Z2662⟩,⟨Z3862,(R Z7785 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z971,Z5316,Z971,Z971⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6712 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4908,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u92 92),Z5342,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨(R u121 Z3048 121),Z6767,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5006 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1219,(R Z5460 u117 117),Z1219,Z1219⟩,⟨(R u107 Z2236 107),Z6262,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3446,(R Z6899 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z606,Z5110,Z606,Z606⟩,⟨Z1487,Z5610,Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),Z6428,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3739,Z7597,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R Z5229 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R Z5860 u114 114),Z1732,Z1732⟩,⟨(R u126 Z2812 126),Z6612,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4139,(R Z7844 u52 52),Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4930,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1078 30),Z5374,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5039,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R Z5495 u114 114) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6308,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5146,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1553,(R Z5641 u114 114),Z1553,Z1553⟩,⟨Z2507,Z6464,Z2507,Z2507⟩,⟨Z3787,Z7659,Z3787,Z3787⟩⟩,⟨⟨Z891,Z5266,Z891,Z891⟩,⟨(R u36 Z1823 36),Z5978,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2888,(R Z6646 u52 52),Z2888,Z2888⟩,Z4271⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4949,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),Z5401,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6180,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨Z483,(R Z5067 u114 114),Z483,Z483⟩,⟨Z1352,Z5519,Z1352,Z1352⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩,⟨⟨(R Z701 u94 94),(R Z5181 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1611 28),Z5766,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2634 u52 52),Z6506,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,Z7722,Z3830,Z3830⟩⟩,⟨⟨(R Z940 u23 23),Z5296,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6682 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z293,Z4971,Z293,Z293⟩,⟨Z1195,Z5426,Z1195,Z1195⟩,⟨Z2177,Z6216,Z2177,Z2177⟩,⟨Z3382,Z6880,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z5088,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1403 28),(R Z5575 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3671,Z7463,Z3671,Z3671⟩⟩,⟨⟨Z774,Z5205,Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R Z5824 u114 114) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,Z6574,Z2697,Z2697⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩,⟨⟨Z976,(R Z5321 u114 114),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z6046,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6723,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4635 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4683 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z987 28),Z5327,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z6056,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6735,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4977,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1203 u23 23),Z5433,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2188,(R Z6226 u52 52),Z2188,Z2188⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z585 76),Z5095,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5582 u117 117),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u63 Z2417 63),Z6402,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3689,(R Z7520 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z796 76),Z5214,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),(R Z5833 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2714 u114 114),Z6586,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3884,Z7808,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4915 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1032,(R Z5348 u117 117),Z1032,Z1032⟩,⟨Z1976,(R Z6094 u52 52),Z1976,Z1976⟩,⟨(R u28 Z3081 28),(R Z6804 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5017 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨(R u107 Z2241 107),Z6278,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3472,Z6966,Z3472,Z3472⟩⟩,⟨⟨Z623,Z5117,Z623,Z623⟩,⟨(R Z1498 u94 94),Z5615,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2487,Z6438,Z2487,Z2487⟩,⟨Z3760,Z7609,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5954,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2826,(R Z6622 u52 52),Z2826,Z2826⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1087 30),Z5379,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2044,Z6152,Z2044,Z2044⟩,⟨(R u63 Z3231 63),Z6831,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z459,(R Z5047 u117 117),Z459,Z459⟩,⟨(R u30 Z1305 30),(R Z5503 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2306,Z6322,Z2306,Z2306⟩,⟨Z3546,Z7153,Z3546,Z3546⟩⟩,⟨⟨(R u30 Z658 30),(R Z5166 u114 114),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u63 Z1566 63),Z5712,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),Z6476,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,Z7677,Z3806,Z3806⟩⟩,⟨⟨Z904,Z5274,Z904,Z904⟩,⟨(R u36 Z1833 36),Z5988,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2910,Z6656,Z2910,Z2910⟩,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5408 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6190,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3337,(R Z6861 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5073,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1388 u92 92),Z5546,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2377 126),Z6358,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),Z5190,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1623 28),Z5772,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2646,Z6516,Z2646,Z2646⟩,⟨Z3839,Z7770,Z3839,Z3839⟩⟩,⟨⟨(R u87 Z950 87),Z5304,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6024 u52 52),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6696 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4711 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1002,Z5333,Z1002,Z1002⟩,⟨Z1961,Z6068,Z1961,Z1961⟩,⟨(R u57 Z3020 57),Z6756,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4984,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u23 23),Z5438,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u107 Z2222 107),Z6236,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3424,Z6892,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z594 76),Z5100,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u30 Z1450 30),Z5601,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3710,(R Z7566 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5218 u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1706,Z5844,Z1706,Z1706⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6596 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4081,Z7823,Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4921,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1047 u23 23),Z5365,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1987 7),Z6108,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6811,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z5031,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5483,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2256 36),Z6292,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3498,Z6987,Z3498,Z3498⟩⟩,⟨⟨Z632,(R Z5123 u117 117),Z632,Z632⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5629,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2495,Z6446,Z2495,Z2495⟩,⟨Z3775,Z7624,Z3775,Z3775⟩⟩,⟨⟨Z864,(R Z5241 u114 114),Z864,Z864⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R u63 Z2836 63),Z6630,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4941,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5393 u117 117),Z1105,Z1105⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6164 u52 52),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6837 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,Z5057,Z472,Z472⟩,⟨(R Z1339 u94 94),Z5511,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6332,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3581,Z7207,Z3581,Z3581⟩⟩,⟨⟨Z679,Z5170,Z679,Z679⟩,⟨(R u87 Z1581 87),(R Z5738 u114 114),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6486 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7698,Z3823,Z3823⟩⟩,⟨⟨(R Z913 u114 114),Z5287,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6000,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2920,(R Z6666 u52 52),Z2920,Z2920⟩,Z4329⟩⟩,⟨⟨⟨Z267,Z4961,Z267,Z267⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5415,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2136,Z6202,Z2136,Z2136⟩,⟨Z3353,Z6869,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),Z5078,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1392 u92 92),(R Z5560 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3658,Z7338,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),Z5197,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5779 u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2658,Z6524,Z2658,Z2658⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩,⟨⟨(R u87 Z961 87),Z5310,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6704 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4529 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4905,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1009,Z5337,Z1009,Z1009⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨(R u57 Z3033 57),Z6760,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4988,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1213 87),Z5454,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u107 Z2233 107),Z6250,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5107,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1461,Z5605,Z1461,Z1461⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3735,Z7584,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1725 36),(R Z5854 u114 114),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6604,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4121,(R Z7835 u52 52),Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5369 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6815,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5036 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5488 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6300,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3505,Z7011,Z3505,Z3505⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5141,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5638 u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2504 u128 128),Z6458,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3782,Z7652,Z3782,Z3782⟩⟩,⟨⟨Z882,Z5245,Z882,Z882⟩,⟨(R u36 Z1819 36),Z5972,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u87 Z2858 87),Z6638,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4261⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z5398,Z1121,Z1121⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6174,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z480 76),Z5063,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1347 28),Z5516,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2330,(R Z6342 u52 52),Z2330,Z2330⟩,⟨Z3609,Z7240,Z3609,Z3609⟩⟩,⟨⟨Z689,Z5176,Z689,Z689⟩,⟨Z1606,(R Z5748 u117 117),Z1606,Z1606⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,⟨Z3827,Z7707,Z3827,Z3827⟩⟩,⟨⟨Z917,(R Z5292 u114 114),Z917,Z917⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R Z2928 u128 128),Z6676,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4369⟩⟩,⟨⟨⟨Z290,Z4966,Z290,Z290⟩,⟨(R u87 Z1177 87),Z5423,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6210,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z6876 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z535 107),(R Z5084 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1398 28),Z5564,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2393 126),Z6380,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,Z7437,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z725 7),(R Z5202 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5784 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6532,Z2663,Z2663⟩,⟨Z3863,(R Z7789 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R u28 Z972 28),Z5317,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,Z6040,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1018 u92 92),Z5344,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6774,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5008 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1221,Z5461,Z1221,Z1221⟩,⟨(R u107 Z2237 107),Z6264,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3447,Z6900,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z5111 u117 117),Z609,Z609⟩,⟨Z1490,(R Z5611 u114 114),Z1490,Z1490⟩,⟨(R (R Z2480 u46 46) u64 64),Z6430,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3754,(R Z7603 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z845 65),Z5230,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z5863 u117 117),Z1743,Z1743⟩,⟨(R u126 Z2813 126),Z6614,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4165 u114 114),(R Z7846 u52 52),(R Z4165 u114 114),(R Z4165 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4931 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z5375,Z1079,Z1079⟩,⟨(R u36 Z2035 36),Z6138,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3205 126),Z6821,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5040,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5496 u114 114),Z1288,Z1288⟩,⟨(R u76 Z2281 76),Z6314,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3521,(R Z7029 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z652,Z5150,Z652,Z652⟩,⟨(R u63 Z1557 63),(R Z5643 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),Z6466,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,Z7660,Z3789,Z3789⟩⟩,⟨⟨Z892,Z5270,Z892,Z892⟩,⟨(R u36 Z1825 36),Z5980,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6648 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4950,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1127 u94 94),(R Z5403 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩,⟨⟨Z485,Z5068,Z485,Z485⟩,⟨Z1353,Z5534,Z1353,Z1353⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩,⟨⟨(R Z702 u94 94),Z5184,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1612 28),(R Z5768 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2635 u52 52),Z6508,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3831,Z7723,Z3831,Z3831⟩⟩,⟨⟨(R Z942 u23 23),(R Z5298 u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1895,Z6016,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6686,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4972,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1197,(R Z5427 u117 117),Z1197,Z1197⟩,⟨Z2183,Z6218,Z2183,Z2183⟩,⟨Z3384,(R Z6883 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),Z5089,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1405 28),(R Z5577 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2404 63),Z6392,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3672,Z7469,Z3672,Z3672⟩⟩,⟨⟨(R Z779 u12 12),Z5206,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5826 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,Z6576,Z2699,Z2699⟩,⟨Z3880,Z7799,Z3880,Z3880⟩⟩,⟨⟨(R u28 Z978 28),Z5322,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6048,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6725,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4643⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41693 ok41693)
