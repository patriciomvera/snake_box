import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2610896 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040468655) (lf 1728595) (lf 2072827)) (node (lf 112711552868493) (lf 34638307581975) (lf 16846151899) (lf 3195173)) (node (lf 163848) (lf 12819325111) (lf 141302345474257) (lf 116557896908816)) (node (lf 6715398561535624495238) (lf 1695949) (lf 16980484301) (lf 12214689846))) (node (node (lf 1409359877) (lf 7583703081) (lf 50583239688212) (lf 139105067049149)) (node (lf 1204243) (lf 101717107974313) (lf 6510321741) (lf 3178801)) (node (lf 999903581619568790) (lf 1614019) (lf 15839543460) (lf 14227767331)) (node (lf 101716705222821) (lf 7315496973) (lf 16040911055) (lf 16107044931))) (node (node (lf 1543577607) (lf 3959873587) (lf 51682885648454) (lf 16846282943)) (node (lf 5704425491) (lf 16845873339) (lf 1135030266232520908) (lf 3244363)) (node (lf 29139809902597) (lf 6912860231) (lf 127008761233574) (lf 16912769148)) (node (lf 1532079) (lf 7449862223) (lf 132507192107185) (lf 14362173526))) (node (node (lf 2751537159) (lf 103916265447603) (lf 136903762043093) (lf 1157563659344281824)) (node (lf 5838659591) (lf 499757) (lf 14967070935) (lf 3244399)) (node (lf 30239321546759) (lf 5436399625) (lf 1007723) (lf 13087703092)) (node (lf 15906250925) (lf 7583965261) (lf 2056403) (lf 16107044971)))) (node (node (node (lf 1106053) (lf 16040583343) (lf 6107619411) (lf 2056379)) (node (lf 11745239183) (lf 34088551759894) (lf 9224371956933029675162) (lf 3162407)) (node (lf 14698111123) (lf 12819292335) (lf 141302345441441) (lf 136349106503696)) (node (lf 26940786663461) (lf 1695939) (lf 9298240007368015970476) (lf 138550679928886))) (node (node (lf 4630683653) (lf 132503030849705) (lf 121510599237829) (lf 139104127525053)) (node (lf 10403094675) (lf 101717040857256) (lf 8389369941) (lf 3309875)) (node (lf 15033704592) (lf 1613893) (lf 1892455) (lf 15033172003)) (node (lf 828755251310133384) (lf 14832738501) (lf 8855513644349823500462) (lf 16912449603))) (node (node (lf 4764917767) (lf 12550840499) (lf 122610110882003) (lf 140753462083774)) (node (lf 3556941829) (lf 12550824091) (lf 53332690001999) (lf 3211615)) (node (lf 99517413531813) (lf 56630687948871) (lf 7584161895) (lf 13087604776)) (node (lf 1417261) (lf 14027448463) (lf 1085498367919390896) (lf 138552827412566))) (node (node (lf 73733) (lf 103916265447589) (lf 136354006221012) (lf 3227907)) (node (lf 10256777044238822162438) (lf 8389107765) (lf 14967038159) (lf 3342703)) (node (lf 56628540137479) (lf 7046995977) (lf 2056427) (lf 126455917625396)) (node (lf 15906349229) (lf 6510223377) (lf 1728691) (lf 16912449643)))) (node (node (node (lf 1204359) (lf 62125695688745) (lf 14295916691) (lf 68726792364093)) (node (lf 44533509398541) (lf 101717107859607) (lf 6510321755) (lf 3309863)) (node (lf 32987093827596) (lf 507964) (lf 9445746397716005126304) (lf 12080021539)) (node (lf 468400752277372964) (lf 1053962173398220994) (lf 13503521126143666798638) (lf 14362894422))) (node (node (lf 11074084997) (lf 132503030833297) (lf 990910679573217476) (lf 1139548160517701820)) (node (lf 12013723795) (lf 1531963) (lf 139103053766869) (lf 3178821)) (node (lf 417827) (lf 11953868503918561476612) (lf 468430992672604198) (lf 1925155)) (node (lf 483373) (lf 15906480269) (lf 62129856716849) (lf 126458065109076))) (node (node (lf 13355786375) (lf 12550824083) (lf 119311441649815) (lf 17249050849)) (node (lf 117110136283283) (lf 4094124085) (lf 15101321435) (lf 3228003)) (node (lf 12148088997) (lf 118211393151111) (lf 8121098345) (lf 126455112319016)) (node (lf 7315267629) (lf 16040845519) (lf 1007715) (lf 131956428636256))) (node (node (lf 2751602697) (lf 846777897163571364) (lf 6376104027) (lf 3326211)) (node (lf 12282159239) (lf 103916332548268) (lf 53332690051153) (lf 3277179)) (node (lf 100617059377319) (lf 57179973926920) (lf 13429734148749316948012) (lf 136351522422836)) (node (lf 3288719399) (lf 123709085573265) (lf 17181909208) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 1744981) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 855785096552530070) (lf 53332555767885) (lf 3244331)) (node (lf 10805797007) (lf 565315) (lf 13060772241828601151522) (lf 548899)) (node (lf 97318121824421) (lf 7315529805) (lf 132507192058031) (lf 15436636262))) (node (node (lf 11074183301) (lf 1466419) (lf 990910679573102740) (lf 17249034431)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 139103053717709) (lf 3211591)) (node (lf 1466531) (lf 14295801989) (lf 127008828350631) (lf 16107462768)) (node (lf 1417379) (lf 6376005711) (lf 508967238281003056) (lf 136353669906516))) (node (node (lf 13355901063) (lf 32988906012692) (lf 972895731106496662) (lf 141304224751857)) (node (lf 1237015) (lf 8389107771) (lf 15101321431) (lf 3309933)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 1925227) (lf 136350717116456)) (node (lf 7315365933) (lf 6510223439) (lf 811059) (lf 15772467302))) (node (node (lf 92368171745412) (lf 846777897163456660) (lf 14967087323) (lf 3277079)) (node (lf 1543675913) (lf 1564735) (lf 6510313552) (lf 98965710602256)) (node (lf 127004935774343) (lf 745549) (lf 16175177901) (lf 116560447045686)) (node (lf 7449468967) (lf 132505178579089) (lf 2056315) (lf 7449468967))))) (node (node (node (node (lf 548869) (lf 12819226791) (lf 5839167571) (lf 16980599003)) (node (lf 112161729912964) (lf 34088551858214) (lf 14967070875) (lf 3227941)) (node (lf 1269787) (lf 12819325111) (lf 123709890896033) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 1679555) (lf 16980484269) (lf 15772074038))) (node (node (lf 2483101701) (lf 7583703057) (lf 119311307530437) (lf 141304224653533)) (node (lf 1543675923) (lf 136901614297269) (lf 8389402717) (lf 3211569)) (node (lf 999903581619536014) (lf 1630403) (lf 15168209060) (lf 14228414548)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 16040911023) (lf 16107724912))) (node (node (lf 2617319431) (lf 3691405331) (lf 51682885648406) (lf 140754267521246)) (node (lf 172037) (lf 12819325107) (lf 1135030266232471756) (lf 3260747)) (node (lf 10773096719422698307588) (lf 6912925767) (lf 130857387475110) (lf 98967321215016)) (node (lf 1925295) (lf 14027448519) (lf 141303419347121) (lf 15772336214))) (node (node (lf 73735) (lf 101716973740197) (lf 136904298930391) (lf 3162371)) (node (lf 5838921751) (lf 8389107757) (lf 14967070935) (lf 3260783)) (node (lf 56628540153895) (lf 7047012361) (lf 1941739) (lf 116560312827956)) (node (lf 12684992677) (lf 62128917192781) (lf 2056371) (lf 16108052592)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 5839151123) (lf 16846119099)) (node (lf 13892722831) (lf 105015777091763) (lf 1810525) (lf 3211559)) (node (lf 14698373275) (lf 1564855) (lf 9445746397716005191888) (lf 138548129792016)) (node (lf 26940786663433) (lf 1794255) (lf 1957999) (lf 14227767363))) (node (node (lf 4630814725) (lf 132503030849681) (lf 121510599237781) (lf 1153060609606910172)) (node (lf 12013707411) (lf 136351858475188) (lf 8389369933) (lf 3277119)) (node (lf 1335331) (lf 5704884293) (lf 61029808136231) (lf 15033720928)) (node (lf 828759099802173576) (lf 15906480325) (lf 1974385) (lf 16913031292))) (node (node (lf 4765048839) (lf 12148170899) (lf 119311441748167) (lf 137454927200446)) (node (lf 5704425477) (lf 16845856923) (lf 1576312652513886286) (lf 3277151)) (node (lf 95119098552453) (lf 56630687883271) (lf 8121032807) (lf 116559507521576)) (node (lf 3288703013) (lf 14966972615) (lf 9445818464107209818288) (lf 126458870415456))) (node (node (lf 2751537157) (lf 103916265447573) (lf 136354476007638) (lf 3252619)) (node (lf 12282159251) (lf 8389107757) (lf 1827031) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 57179973926980) (lf 1941613) (lf 12080472116)) (node (lf 15906218125) (lf 7583965201) (lf 137454121795762) (lf 16913358972)))) (node (node (node (lf 1335431) (lf 3288719377) (lf 14698602707) (lf 68727664902236)) (node (lf 44533509398537) (lf 105015642841255) (lf 68725718605909) (lf 3326247)) (node (lf 50581561622548) (lf 507952) (lf 9445746397715736690848) (lf 12080930868)) (node (lf 468396903785332744) (lf 1679437) (lf 13503516619794991923246) (lf 15033172035))) (node (node (lf 13221568645) (lf 132503030800529) (lf 990910679573217428) (lf 1153060608667254972)) (node (lf 14161207443) (lf 4228358203) (lf 123709890928845) (lf 3227973)) (node (lf 811043) (lf 14295867589) (lf 495453140528185382) (lf 1335403)) (node (lf 876603) (lf 8707854109071898083468) (lf 62129722695729) (lf 14227955796))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 118211661586583) (lf 17249018097)) (node (lf 117110136283269) (lf 499771) (lf 15101321435) (lf 3342691)) (node (lf 11342749829) (lf 127007486173319) (lf 66528037642281) (lf 11275165736)) (node (lf 4094009381) (lf 16040714383) (lf 1007699) (lf 136354475212896))) (node (node (lf 335881) (lf 846777897163571348) (lf 8255152219) (lf 3350935)) (node (lf 14429642887) (lf 138551150198964) (lf 53332622934096) (lf 9663963152)) (node (lf 127005338443943) (lf 57179973910536) (lf 13429788191944845393964) (lf 138550545711156)) (node (lf 4228259887) (lf 132505178595473) (lf 17181909176) (lf 4228259887)))) (node (node (node (lf 873787397950718084) (lf 3288702993) (lf 50583239802948) (lf 141304224768221)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 68725987057749) (lf 3260715)) (node (lf 10805764239) (lf 581699) (lf 1892579) (lf 1597475)) (node (lf 101716168335525) (lf 6241755205) (lf 16175194319) (lf 876611))) (node (node (lf 13221666949) (lf 3691421747) (lf 1761367) (lf 17248936159)) (node (lf 1220629) (lf 12819341499) (lf 9298167940976811344076) (lf 3342663)) (node (lf 1859747) (lf 954875284410613892) (lf 131407143297191) (lf 16643981347)) (node (lf 1532077) (lf 7449747535) (lf 508967238012370992) (lf 138552693194836))) (node (node (lf 13356032135) (lf 29140413874196) (lf 999917878962077846) (lf 141304224751841)) (node (lf 3691175955) (lf 4094074925) (lf 15101321423) (lf 3342701)) (node (lf 1368103) (lf 1035945575395639430) (lf 893035) (lf 138549740404776)) (node (lf 3984766962290204639244) (lf 7583965263) (lf 679987) (lf 131956831289446))) (node (node (lf 9887797121270329483268) (lf 1499191) (lf 14832853203) (lf 3244315)) (node (lf 180244) (lf 4228341815) (lf 123709890961617) (lf 100065222246416)) (node (lf 127005875364007) (lf 647235) (lf 139104396091597) (lf 117659958689846)) (node (lf 7449600047) (lf 132506252353681) (lf 8389615707) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 6107603027) (lf 16980598971)) (node (lf 9731956871) (lf 34088551858198) (lf 14698569883) (lf 3309861)) (node (lf 1270064576834265106) (lf 1564859) (lf 141302345474209) (lf 123154966773776)) (node (lf 8486322024707295297670) (lf 1794253) (lf 15906480301) (lf 131953610063926))) (node (node (lf 4630585349) (lf 91882494582086001678942224) (lf 121510330785989) (lf 141304224653501)) (node (lf 1812127763) (lf 136901614297257) (lf 68725718556749) (lf 3244337)) (node (lf 999903581216882830) (lf 1728707) (lf 129757540286628) (lf 14362001443)) (node (lf 828759099802173604) (lf 14832771277) (lf 131407143362735) (lf 16643981379))) (node (node (lf 4764803079) (lf 92484965266054652776169490) (lf 47834259308566) (lf 140754267521214)) (node (lf 434197) (lf 12819325083) (lf 1826911) (lf 3293515)) (node (lf 10773132748219717271556) (lf 5839052807) (lf 1071983720075411622) (lf 100066832859176)) (node (lf 1532067) (lf 14966989007) (lf 1153054011731837136) (lf 131955757547606))) (node (node (lf 2751537159) (lf 101716973740181) (lf 136904298930389) (lf 3187075)) (node (lf 47832446984211) (lf 1024061) (lf 1827035) (lf 3285391)) (node (lf 56627600613383) (lf 7047094341) (lf 1958123) (lf 117659824472116)) (node (lf 15906218149) (lf 53331750395921) (lf 1859795) (lf 16643981419)))) (node (node (node (lf 1335429) (lf 1450033) (lf 14430150867) (lf 2072701)) (node (lf 13892706439) (lf 101717107957927) (lf 53332555817045) (lf 3227943)) (node (lf 119859250946194) (lf 1564847) (lf 8302034753247350751392) (lf 11274616867)) (node (lf 26940786647049) (lf 1925327) (lf 62129856897103) (lf 14228676692))) (node (node (lf 9463472261) (lf 97318390276241) (lf 119311307415701) (lf 1153060609606910140)) (node (lf 14161191059) (lf 136351858475176) (lf 123709890978005) (lf 3326271)) (node (lf 303139) (lf 5167947781) (lf 495453140528414790) (lf 15435874339)) (node (lf 828759099802157192) (lf 13758931085) (lf 62129856946257) (lf 117661971955796))) (node (node (lf 10134560903) (lf 12550856883) (lf 119311441748119) (lf 17249050873)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 1576312102422495310) (lf 3318163)) (node (lf 11611218085) (lf 98531217821735768159698950) (lf 66527500754985) (lf 117659019165736)) (node (lf 4094042157) (lf 16040714439) (lf 1153054011731607728) (lf 15033262176))) (node (node (lf 2751602697) (lf 101716973625493) (lf 136354476007636) (lf 3260675)) (node (lf 14429642899) (lf 139100906021045) (lf 1827023) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 43985163288584) (lf 68727060930637) (lf 15772057652)) (node (lf 8707709976289488437388) (lf 62128917192721) (lf 2039929) (lf 136355548954736)))) (node (node (node (lf 1597575) (lf 7583703087) (lf 14430134419) (lf 68727664902204)) (node (lf 88520417992845) (lf 105015642742935) (lf 6241869909) (lf 3162411)) (node (lf 50581561622540) (lf 491568) (lf 9445746396616225063072) (lf 12214255651)) (node (lf 468400752277372936) (lf 5436448837) (lf 16175194343) (lf 15033983072))) (node (node (lf 10000375941) (lf 797232803100295312) (lf 972894631594852500) (lf 17249034479)) (node (lf 12013756563) (lf 4094124083) (lf 139103322218709) (lf 3293509)) (node (lf 1351843) (lf 117111747289221) (lf 495452590436827174) (lf 1925283)) (node (lf 10994736881380318609442) (lf 1695823) (lf 62129722499121) (lf 15772319828))) (node (node (lf 13355835527) (lf 1482805) (lf 999917878962176198) (lf 17249018081)) (node (lf 98966046916740) (lf 8389107771) (lf 123710025162959) (lf 3178861)) (node (lf 12148121765) (lf 127008023044231) (lf 7584161833) (lf 15771959336)) (node (lf 3020201997) (lf 8781650092566125265038) (lf 1007667) (lf 138553498501216))) (node (node (lf 92918464454791) (lf 828761849185206420) (lf 6376087635) (lf 3178765)) (node (lf 14429905047) (lf 138551150198956) (lf 6510329948) (lf 10939924496)) (node (lf 100616656707719) (lf 647245) (lf 16980517101) (lf 12214362166)) (node (lf 7449485359) (lf 132506252353741) (lf 140754200232120) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 7583703085) (lf 50583239802900) (lf 139105067180253)) (node (lf 7674638256168252850312) (lf 855785096552431766) (lf 6510321749) (lf 3309867)) (node (lf 14966595727) (lf 680003) (lf 15906414757) (lf 1335363)) (node (lf 101716705222823) (lf 7315497029) (lf 16175194287) (lf 1925187))) (node (node (lf 13221798021) (lf 3959857203) (lf 52232641470535) (lf 17248936127)) (node (lf 172051) (lf 12685107379) (lf 1008927827197329612) (lf 3162443)) (node (lf 1351717) (lf 1630279) (lf 130857387704518) (lf 16644333688)) (node (lf 1925293) (lf 6375989319) (lf 508966138500743216) (lf 123159664394326))) (node (node (lf 7305658333200028598407) (lf 270245118056103956) (lf 999917328870719638) (lf 141304224686305)) (node (lf 5838659603) (lf 499765) (lf 15101321423) (lf 3162479)) (node (lf 30239724216359) (lf 5436399685) (lf 909419) (lf 100067638165556)) (node (lf 11879686309) (lf 62128917192783) (lf 67076786634802) (lf 136354877866086))) (node (node (lf 95117487743109) (lf 34638307680279) (lf 16846135515) (lf 3277083)) (node (lf 1476558856) (lf 4228309039) (lf 141302345474265) (lf 9664225296)) (node (lf 127005338427527) (lf 745539) (lf 139104396091565) (lf 123157516910646)) (node (lf 11879702695) (lf 1080987069898670284) (lf 8389615675) (lf 11879702695))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 5704933395) (lf 2056411)) (node (lf 113809185431687) (lf 30239925518358) (lf 16846119067) (lf 3326245)) (node (lf 12550627475) (lf 12819292335) (lf 141302345441489) (lf 131951059927056)) (node (lf 1384489) (lf 1925325) (lf 139104127393965) (lf 136351656640566))) (node (node (lf 2483200005) (lf 97318524493969) (lf 117112149942421) (lf 141304224522429)) (node (lf 10134659219) (lf 136901614280873) (lf 6241820749) (lf 3277107)) (node (lf 15100813457) (lf 1859779) (lf 15839297700) (lf 14362632278)) (node (lf 792726454291169416) (lf 15906513101) (lf 16040714415) (lf 16644595832))) (node (node (lf 2617434119) (lf 12282405043) (lf 51682885550102) (lf 140754267390142)) (node (lf 696341) (lf 16845889723) (lf 53332690034775) (lf 3342667)) (node (lf 10773132750418740527108) (lf 6912794631) (lf 66528037642343) (lf 11274838056)) (node (lf 1053944579064430754) (lf 16040730831) (lf 1153054011731837104) (lf 136353804124246))) (node (node (lf 2751537157) (lf 99517816152213) (lf 123159866687700) (lf 3195139)) (node (lf 47832446984199) (lf 68723570810925) (lf 14967038159) (lf 3309935)) (node (lf 56628540203047) (lf 5436383241) (lf 1925347) (lf 123157382692916)) (node (lf 12684992653) (lf 7584096337) (lf 1859763) (lf 16644923512)))) (node (node (node (lf 1597573) (lf 3288719401) (lf 14698586323) (lf 68727732019261)) (node (lf 927837190414786694) (lf 105015777091751) (lf 68725987057755) (lf 3260711)) (node (lf 6241296397) (lf 4161241136) (lf 9445746397716005191840) (lf 11275624488)) (node (lf 216195324652584968) (lf 1794243) (lf 62129856897071) (lf 14362001475))) (node (node (lf 10000343173) (lf 132503030833321) (lf 121510330671253) (lf 1153060609606779068)) (node (lf 10403111059) (lf 136351858458792) (lf 139103322218715) (lf 3350935)) (node (lf 319523) (lf 5704818693) (lf 495453140528414758) (lf 15436374118)) (node (lf 385069) (lf 15906611405) (lf 62129856946225) (lf 123159530176596))) (node (node (lf 11208302727) (lf 12282388627) (lf 122610110881991) (lf 17249050865)) (node (lf 5704687637) (lf 1548349) (lf 123710025195735) (lf 3342687)) (node (lf 99517145063557) (lf 127008023109831) (lf 7047274537) (lf 123156577386536)) (node (lf 3288702989) (lf 13893165199) (lf 1153054011597390000) (lf 15772418144))) (node (node (lf 139273) (lf 103915996881045) (lf 1794139) (lf 3293443)) (node (lf 118209782145171) (lf 139100905971885) (lf 1843297) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 57179302821896) (lf 68727060930605) (lf 131953475846196)) (node (lf 1433647) (lf 132506252353743) (lf 141303956054201) (lf 138554572243056)))) (node (node (node (lf 1335443) (lf 3288703017) (lf 8043744303020015894674) (lf 68727664771132)) (node (lf 97317584773263) (lf 855785096552530086) (lf 8389369947) (lf 3195179)) (node (lf 50581561573388) (lf 1597507) (lf 1859683) (lf 12215148598)) (node (lf 468400752277356552) (lf 6241787981) (lf 132507192058063) (lf 15435874371))) (node (node (lf 13221601413) (lf 1080961229026328744) (lf 990909030104334484) (lf 17249034463)) (node (lf 14161240211) (lf 4228341811) (lf 139103322218701) (lf 3342661)) (node (lf 1368227) (lf 13758931077) (lf 131407143526599) (lf 16107044899)) (node (lf 1433773) (lf 5436465223) (lf 508967238281003088) (lf 131955623329876))) (node (node (lf 11208417415) (lf 32988906012708) (lf 999917878962176150) (lf 17248952545)) (node (lf 116558232961156) (lf 68723570860085) (lf 15101321431) (lf 3244397)) (node (lf 12148056197) (lf 963883583311200390) (lf 8121032745) (lf 131952670539816)) (node (lf 7315234853) (lf 1712209) (lf 811091) (lf 15435915366))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 8255168603) (lf 3244301)) (node (lf 118209782145159) (lf 138551150149804) (lf 6510329936) (lf 92368640737296)) (node (lf 127005875314855) (lf 630851) (lf 16175177933) (lf 13087719478)) (node (lf 4228243495) (lf 123709085556881) (lf 16711876792) (lf 4228243495)))) (node (node (node (lf 872488965) (lf 3288670225) (lf 46734747664404) (lf 139105067180221)) (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 68725987057741) (lf 3326251)) (node (lf 855771900466610318) (lf 811075) (lf 15839543492) (lf 1597603)) (node (lf 101716168335497) (lf 7315628109) (lf 132507191861423) (lf 1597547))) (node (node (lf 1105927) (lf 3557187603) (lf 52232641372183) (lf 16846282975)) (node (lf 3556941843) (lf 12685107355) (lf 1135030266232520916) (lf 3195211)) (node (lf 29140078370853) (lf 5839118407) (lf 130857387704486) (lf 16912449571)) (node (lf 1433763) (lf 7449731143) (lf 141303419363565) (lf 126458199326806))) (node (node (lf 1122313) (lf 32988905898004) (lf 123709622509781) (lf 141303956250849)) (node (lf 3691175943) (lf 8389107765) (lf 1843423) (lf 3211631)) (node (lf 56628003282983) (lf 4765294601) (lf 876643) (lf 12080144436)) (node (lf 12685025453) (lf 6510223437) (lf 2056419) (lf 138553901154406))) (node (node (lf 112709673787525) (lf 30239992635415) (lf 14832853147) (lf 3178789)) (node (lf 180232) (lf 1432179320012849198) (lf 123709890961569) (lf 13087408144)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 132507057627309) (lf 126456051843126)) (node (lf 12819243183) (lf 1080978823360118928) (lf 13946297033705294348346) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11022ffc5610bfd 0x33407d47f38686 0x1fde12382988feb 0x106a3fcc4030885) (w 0x9623fdc6130ba6 0x1ffe11d87fd819a 0xa1a400c4e708a9 0x111a401c5310bb2)) (q (w 0x19c00348058686 0x82c047480780c2 0x202e2f3853e9013 0x9da406c0e301f5) (w 0x203e2f4842702a2 0xe4404180870131 0x20462f08642810f 0x180c409c5750c55))) (q (q (w 0x205e2ed8442902b 0x18aa40cc23b0509 0x100c20e481b8c02 0x207e0628258903b) (w 0x432410c5db05ba 0x612411c24f049a 0x1a3a412c203051e 0x193440d468f8dca)) (q (w 0x20a63b88773104f 0x18ba415c6ef0d7d 0x19342f8482d8c02 0x20c63778696905f) (w 0x1034419c4eb08ad 0x16ea41ac7650ec6 0xc2c14e48378a8e 0x20ee18582989073)))) (q (q (q (w 0x18b241ec5750a3d 0x91c41d483f8c02 0x1760bc805c9083 0x71a421c6511059) (w 0x8ec12d48458292 0x122c2b58630908f 0x212e11e82fe9093 0x6b2426c5750c65)) (q (w 0x1b34362484f82a2 0x21460da837f0d3a 0x214e2b2859d038d 0x18ba42ac0d10035) (w 0x19cc34f4857859e 0xbe4189469f836a 0x216e123827290b3 0x1e9e39e87a70035))) (q (q (w 0xa7242ec57b0c65 0xc0c0e3485f82e2 0x218e32685f290c3 0x107a432c2a70be5) (w 0x17a414d48678806 0x21ae301848890d3 0x6d2436c5db083d 0x12d4421469d8d3a)) (q (w 0x6ae0bc81aa90df 0x21c623c83a90721 0x1c5a439c4a3022d 0x21d609b81390536) (w 0x128c43bc2e90c2d 0x2156069885490f3 0x10d243dc56b0a41 0x21c4219487d8672))))) (q (q (q (q (w 0x34c43e4871886a 0x103419180ed0036 0xe8c1d3851e90fb 0x10c2440c3fd10ff) (w 0x87c38048838666 0x221e11d8256910b 0x1a52444c3ab0b11 0x1ec0da86750dda)) (q (w 0x223630585ea9117 0x185a447c2e904ad 0x176c12c48918baa 0x22561f384f69127) (w 0x115c01d80a70035 0x11f424084310866 0x20ac36f4897881a 0xca41b5489986fe))) (q (q (w 0x227616e83149137 0x190a44fc23b0505 0x1bac33448a18c02 0x229600386991147) (w 0x1622453c3290a3d 0x22a628f852303ca 0x16240f081e50359 0x189421682789157)) (q (w 0x22b60a885210a46 0x22be17682ef038d 0x1b02458c33d06d5 0x228e1bf80071146) (w 0x22ce14c88230249 0x192a45ac56b0c29 0xbe414148b78bc6 0x22ee25184f89173)))) (q (q (q (w 0xa1a422c84504e9 0xce445448bd82b6 0x2306075801a917f 0x147a461c24704e9) (w 0xca420d48c58ad6 0x232612481c6918f 0x1482465c5810a41 0x19cc33848cd82a2)) (q (w 0x19ce12580b88ce3 0x148c0f085c31111 0xa9c0a88521035a 0x94c30385ea8b87) (w 0xcec00585890376 0x170c1c888a90826 0x233e05d84209113 0x184a43dc87b0c25))) (q (q (w 0x184a468c5eb0bf2 0x78c0e348d38ad6 0x1fdc13a82730602 0x9342f548d5848e) (w 0x229e453841a91af 0x110246cc24d038d 0x180c2f548db898a 0x1274067841c91bb)) (q (w 0x2386194852291bf 0xc52471c3e909f1 0x83418a48e58442 0x23a624d84f491cf) (w 0x113c23348eb898a 0xf9c27c48ed8be2 0x21ee24d887a91df 0x171c1e1857f0721)))))) (q (q (q (q (q (w 0x21ea2bfc3230b9a 0x80c2f981810336 0x23ac32186490bf2 0x14e429d805b026e) (w 0xa3c476864890f7 0x1712475c41909de 0x17ca476c5cd03c2 0x21ee29d887b11d6)) (q (w 0x17c2475c44f0c85 0x17c2478c649089e 0xb7c18848f388c2 0xa9c479876311eb) (w 0xbe4101828f0302 0x16c09b85f311e2 0xa9c47a876491ef 0xbe4101828f0302))) (q (q (w 0x17cc1ab83cb0c92 0x16c09b832311ee 0x1d74071828891ef 0x60415388f991ea) (w 0x192417c8203051e 0x4dc19183570796 0x23dc21d805b02b6 0x131422348f78be6)) (q (w 0x23f616f831491f7 0x14ec47b48ff8442 0x24061e5835691ef 0x240432449038c86) (w 0x21ee43d88f69203 0x65247bc609038d 0x1cc482c5550442 0x15541f38370920f)))) (q (q (q (w 0x111a485c0731213 0x8ec143490d81c6 0x24462b78614921f 0x652489c0c50201) (w 0x36407f49158aaa 0x24661eb84f8922f 0x1a48dc2df0ffd 0x107248ec66b0cd2)) (q (w 0xca43fd491f8bb6 0x1484291856b1243 0x249607184449247 0x104c44649278806) (w 0x24a634f86e8911b 0x15c2495c0d901f5 0xdfc35e86650daa 0x5ec46c8298925b))) (q (q (w 0x91c138492f826e 0x24ce125801a9263 0x211a49ac173038d 0x22940da4937819a) (w 0x24e60398370914b 0x148c01983ab0675 0x24ee0a885c30a42 0x63a49ec2a31185)) (q (w 0x1cc4828707043e 0x24fe4778756831f 0x8140fe8099031e 0x17ac3048653038e) (w 0x92c1c383a3075a 0x6c19d8079082a 0xf409e815102aa 0x4dc191851f0a42))))) (q (q (q (q (w 0x23420c7c05b02b6 0x55c00d84150496 0x15ac02d81370646 0x6dc3298588870f) (w 0xcec01d893d0302 0x24ec1c385230756 0x4dc191818f0ac6 0x1dba0c7c60d00b6)) (q (w 0x23821c3c073120a 0x175412c48d1827a 0x21dc16f80cd11c3 0x9624a0c74310ef) (w 0x251616f89438476 0x251e30482510bd5 0x13e24a4c49b10ed 0x25361f3894b8936))) (q (q (w 0x63c4a486530ede 0x21ec24d84190a72 0x253e1f3836a831f 0xa0a4a8c6990369) (w 0x174c30949538bb2 0x1cc1b74955883a 0x1b06360837e92af 0x9e4139814f1265)) (q (w 0x178c16088449267 0x174c30b48458ad2 0x1d5a4adc41b12b3 0x1fba4aec3e700e6) (w 0x17c24afc64d0ca6 0x1482475c60111d6 0xe440e389618b0a 0x60430386090336)))) (q (q (q (w 0x113c101828f0c86 0xc8c2f885f311e2 0x22224b1c05b026e 0x67c29085230756) (w 0x22220cfc1370336 0x148c1d5833b0066 0x251c0e348898a42 0x22240a9814d0036)) (q (w 0x5cc0cf85f70896 0x194c483875b02ee 0xc8c3f5896312be 0x14ec02d815b026e) (w 0x19344b2c34f0a72 0x14ec4b288eb0832 0x9ca0c7c18f0832 0x31c21049658072))) (q (q (w 0x25a61948967893a 0x4024b5c1e304e5 0x2d4129496d818e 0x25c6039896c92df) (w 0x18c24b9c2a31261 0x1bc37b49758b06 0x1b4080497780e6 0x25e615187f680db)) (q (w 0x107a4bdc5830a41 0x198c003497d8652 0x127420e46638cca 0xcf449287888ccb) (w 0x119c2fb497f8806 0x13bc4c1c2a31303 0x1f244bf818f0832 0x127440e497f831e))))))) (q (q (q (q (q (q (w 0x1dcc4c3c0cd130b 0x25fe0c787c912fe 0x10724c4c49d09e9 0x131427a498b818e) (w 0x263e1728618931b 0x262a47bc56911ed 0x192a4c8c4030936 0x2656303899389ca)) (q (w 0x106427782a71301 0x25fc4c889490eca 0x36c4034997831e 0x19ac33480fb0202) (w 0xb8c16a81b50d32 0x194c3e28221062a 0x7bc3e087250f1e 0x1dec4cb81810e9a))) (q (q (w 0x21ec4c8805b026e 0x13bc4c1818f12fe 0x26444a487650832 0x3fa334c18f12fe) (w 0x31c334466b81be 0x1a6605d80fa8cd3 0x100c222480781b2 0x19a6326866892ff)) (q (w 0x1ffa4c1c6010c89 0x88444e499185ba 0x266623385f0932f 0x13bc20c818f0cd2) (w 0x19a61918356831f 0x4024cdc9070f89 0x1a4080499d8192 0xd5c1e588a0933f)))) (q (q (q (w 0x23ac23349a18646 0x23ae2f8853b09de 0x16c47584611341 0x1d2a475c5f10a76) (w 0x26860ad8177120e 0x10ca475c64d11d5 0x115a4d1c0bb0916 0x38c14349a5881a)) (q (w 0x26a624584f4934f 0x92c21b80330035 0x77c13a81ad0bd2 0x26ae42a89330292) (w 0x17ac0a784110035 0x26ac464885504ea 0xe041c5838d0982 0x17dc422846106ae))) (q (q (w 0x14e40b982a71266 0xc8c09b805b10aa 0x10440ab801a908b 0x176c14349338bd6) (w 0x130421949ab888a 0x26be19c8522935b 0x7040db88eb05e9 0x26ce07189aa9363)) (q (w 0x1034438887d08ad 0x16c42a834f08c2 0x21c60e18323026e 0xf2c29d85ef0c91) (w 0x21f602d832306ae 0x9dc4dac03d0035 0x10cc21c85e90822 0x26d421b49b790aa))))) (q (q (q (q (w 0x9cc13c85e90496 0x16c42a89b710fa 0x26c41018323026e 0x13bc47584c110e2) (w 0x21c41ab838b0702 0x24ca438c05b0646 0xd5c1c681c70582 0x17dc13981e308c2)) (q (w 0x6041518247127a 0xc8c42a884510e2 0x14e402d813709de 0x194c3db485591d6) (w 0x21ec0ad890710e3 0x63c42a887d8f76 0x24ec3a5493391d6 0x1ed429c83231266))) (q (q (w 0x63c42a87bb10f6 0x26843bc485591d6 0x63c19e815b1366 0x24f6185864a9267) (w 0x24cc43849a1898a 0x23ac0c787bb10f6 0x22d616f88b490e3 0x21f60c788eb10f9)) (q (w 0x9442f585f910f1 0x17dc00d81c70896 0x22240cf8153029a 0x1ed402d81370646) (w 0x1b220cfc7bb0ca6 0x67a418c1b51062 0x21f43a5817702e6 0x21ec43887ad069e)))) (q (q (q (w 0x63c29c87bb0ec6 0x9620c7c85511d6 0xf9c45d419f9122 0x21e616f825890e3) (w 0x2226448887d818a 0x24ce16f88918946 0x21f24d8c8eb0f12 0x26de4d889b58476)) (q (w 0x131422b80d9050d 0x56c230840d112a 0x14824dcc23b031e 0x26cc3e441998332) (w 0xcf44db895f1372 0x26c64d888eb02b6 0x244a4dbc0990251 0xce421b49b980e6))) (q (q (w 0x26f619c84389377 0x23ac4dfc9b90eb5 0x220a4e0c9b102ee 0x225c1c884f50916) (w 0x115c2f584c50ad2 0x10342fb8291051a 0x4dc191834f08c2 0x26c40c7853900b6)) (q (w 0x220e02d8668851b 0xec00d80a90249 0x16c09b83230866 0x270e27784c0912f) (w 0xa3c4e188970861 0xa6244bc5f70522 0x24ac31cc5e30c72 0x18dc2f088970bde)))))) (q (q (q (q (q (w 0x220c1e7838b0702 0x23ac0c789b1051a 0xc8c19c88c08c6f 0x185c2f0848b086e) (w 0x26b244bc2df0bf2 0x2ec44b86390bde 0x220c1c0838b0c6e 0x16c09b84ef0bc2)) (q (w 0x27044d8818f11d6 0x108c4544637851a 0xa3c14985f70bd6 0x14e432986370c96) (w 0xe340c788eb0a76 0xa4e4d883cb0702 0x18de208824f0bd5 0xa4c3a18653070d))) (q (q (w 0x192a149c85502b6 0x26cc3ae4387860a 0xa4c0bb89b10eca 0xd3c42a833d02b6) (w 0x56c4d987888527 0xa944df46398f92 0x21ec2f987730c72 0x23ac19e834f0526)) (q (w 0x23cc1ab429390aa 0x23bc3b746398646 0x1dcc251865310f7 0x23ac1918357051a) (w 0x63c149863910aa 0xb242f5418f80b6 0x87c18a428d8596 0xb2e06c84448527)))) (q (q (q (w 0x13341bf882b0d91 0x604181864a8c73 0xc0e09b81c10c12 0xc521c3c609070d) (w 0x55c13a482b8446 0x6dc0e082f490ab 0xbcc0dd82f69107 0xbde478890085e7)) (q (w 0xc8c09b81810406 0x227c3b2489780b6 0x23e43bd48c191f2 0xf2c32482f91182) (w 0x1eea1abc32306ae 0x1f2423289250806 0x17c41ab87d50f12 0x16c19e815b0c02))) (q (q (w 0x63c44b88651206 0xd5e02d83230a76 0x13ac321856912c5 0x14ec29c8357069e) (w 0xd5c14782f686af 0x17cc29d805b0646 0xd5e15185f285ef 0x148c44bc13d04bd)) (q (w 0x23ae03989149183 0x1482478c0cd10cd 0x240629188f98756 0x23aa481c2e50629) (w 0x15ac2dc491582b6 0x26b6063880c92c7 0xc524d8c0730329 0x8ec40f49bf859e))))) (q (q (q (q (w 0x194c48387d0903f 0x63c17b865502b6 0x270e20684349383 0x14e419188451275) (w 0x27043a7864d0f9e 0x14e60c782f70caa 0x1f5429c89b50ecd 0x1d3c0bb877d0c9a)) (q (w 0x63c17b86551382 0xba4254861685ef 0x2116254881c8a73 0x11842fb493b819e) (w 0x11142eb852c9383 0x271e0638844938b 0x10724e4c3eb06e1 0x197c2f949cb8952))) (q (q (w 0x273e28d8540939b 0x11524e8c5a3038d 0x25944b949d389aa 0x133c22a4965848e) (w 0x137c32349d58826 0x276606389ca93af 0x14fa4edc5d70a61 0x58c29949dd8a36)) (q (w 0x27862c5853293bf 0x278e1f784d50a25 0x27960ad833d0a81 0x26924f3c9db0889) (w 0x15ac29249a588be 0x27ae2ba862c93d3 0x15124f6c0510a81 0x179c13849ef8a36)))) (q (q (q (w 0x27ce2f3827493e3 0x1a4fac3b10105 0x135c22d46718ce2 0x1c6038837293ef) (w 0x21824fcc3430889 0x81c14b49fb8612 0x1804184864513fb 0x1fdc101829a93ff)) (q (w 0x25ac13a4a01848e 0x280e26b845692d7 0x17aa502c58b0c95 0x27ec3fb4a078582) (w 0x282e0ee82369413 0x22ba46aca0111a9 0x35a506c24713fe 0x28460088a0f8012))) (q (q (w 0x10ca509c057052d 0x146c29e4a15896a 0x28661728788942f 0x1924323859d11ed) (w 0x287617287de9437 0x18ac50fc5df0a49 0x71c18286469443 0xf4c4044a2391ee)) (q (w 0x94e09c82529013 0xd622d4c5650b51 0xc9420b43598646 0xcee190833a882f) (w 0x6120c0c1370301 0x4dc0c14185826e 0xd6e191835a8307 0x5622c4c5630b11)))))))) (q (q (q (q (q (q (q (w 0x4dc4124159826a 0x25be164896e904b 0x15c22b9c55b0ae5 0x4bc0b545718ab6) (w 0x5be097816e82d7 0x9120b6c12f02d9 0xc6419842458262 0xd3618d834c8663)) (q (w 0x164a2c8c55d0b21 0x157c28c45938aba 0x50e09681428a33 0x5120a3c12d028d) (w 0xa8c4b24145825a 0x15fe0de857e92cb 0x21a455c5631155 0x8ec4254087802a))) (q (q (w 0x19be33780069097 0x1a333c667000d 0x1a540da40078cda 0x1a5634b81b48cdb) (w 0x9120dac69b0369 0x1aa412246978d4e 0x1a6e35e837e848b 0xdfa353c6bf06fd)) (q (w 0x1b141bf46a98d86 0xdfe363837e8d7b 0x146235fc6d10a31 0x1bc42ff45198da6) (w 0x1a2637686888bff 0x19b2361c6ed0db9 0x1bb434d466d8dda 0x1a0637786808d37)))) (q (q (q (w 0x1a52333c6ef0ccd 0x1bbc35346958dde 0x1a0e37586828d4f 0x1aca346c6eb0d19) (w 0x1bac35f46b38dd6 0x1b1637286e28d7f 0x6d2003c6e5000d 0x1b9435441b58dca)) (q (w 0x1ad636686b48d53 0x1af2337c6cd0cdd 0x1abc35646bd8d9a 0x1a1e35786868d5b) (w 0x6a349c6af0d25 0xc9400d43898712 0xc86190801a864b 0x6a357c71b0035))) (q (q (w 0xc5c00d46c78f3e 0xc8e191801a862f 0x6a193c3270035 0xe3c00d43838706) (w 0x1b363a4801a871f 0x6a368c78d0035 0x1e8c00d46d38f56 0x1b8e3c8801a8dbb)) (q (w 0x6a372c7770035 0x1e5400d46eb8f32 0x1bbe3b0801a8ddb 0xe4200dc6ff0035) (w 0x1c7c1c840198032 0x3e00783908de3 0x1bc200ac0150721 0x4e44b743918e6a))))) (q (q (q (q (w 0x1abe09586ae8de3 0xc5a363c7330d8d 0x4ec19343178e3a 0x14660998518864f) (w 0x1b3235fc1330d7d 0x1c8c36846cd8e1e 0x1b4e3a086d28da3 0x1b8a36ec7390db9)) (q (w 0x1c5c37246e38e4e 0x1bae39786ea8dcb 0x1bba376c72b0dd9 0x1bd400d46ef8e26) (w 0x1bd6497829c8037 0x96a043c009010d 0x8f445246ff8bb2 0x643d3471b847e))) (q (q (w 0x1c7e3f3800f002a 0xbc239ac1770a81 0x18ac2e78605045e 0x17123a4c5750c66) (w 0x18ba3b0c57707ea 0xbd4139477783d2 0x1e362f1860912d6 0x1da23c8c9fb0531)) (q (w 0xd1448e47958686 0x1e6622184470816 0x14fa3cfc2230625 0x146c2ca87a382ee) (w 0x24be01c82708f57 0x25be20384051145 0x1172512c3e706e5 0x21b412c4a27898a)))) (q (q (q (w 0x57c0b288a490db 0x28ae30086469453 0xdfa516c0db1239 0x402517c3dd07c6) (w 0x21242de4a318186 0xa040ca484989f2 0x13143214a3381fe 0x15742dc4a358b16)) (q (w 0x4b40c84a378ab6 0x3b405c4a39825e 0x19e251ec4151477 0x15ca074c0e9000e) (w 0xa1233cc6bd0db2 0x290606d8a3f8486 0x28aa521c48d0835 0x138438f4a4589d6))) (q (q (w 0x29262ed8284948f 0x20a525c6050c5d 0x58c2984a4d875a 0x3440698316949f) (w 0x294e1d7862e94a3 0x291a52ac0d30865 0x2f43374a4789d2 0x29660b0828694af)) (q (w 0x16da52dc48b0839 0xf8c27c4a5d8ad6 0x156c2ae85b694bf 0x28b606f8a2c94c3) (w 0x3fa531c07301fd 0x18543f4418b8316 0x184a532c55b0ac2 0x9042ee4a678ac2)))))) (q (q (q (q (q (w 0xb642fe861694d3 0x3b407987a685b3 0xc7418c841a94d7 0x29be05d810094db) (w 0x9e413b82470559 0x29ce33686a094e3 0x28aa53ac64f1141 0x193c5154a778616)) (q (w 0x159410388ae94f3 0x3bc3694a7b826e 0x7c41444a7d81ee 0x156c5334a7f83e6) (w 0x4bc096819294cf 0x2a0e0e686189503 0x14c2538c13d14e1 0x32c0804a858092))) (q (q (w 0xf042964a8780ce 0x11c5424a89877a 0x1a9648e86a4950b 0x64a545c5950b99) (w 0x2f448e4a8d80e6 0x103421b4a8f8d82 0x2a4e1ec83709523 0x40254ac03d0641)) (q (w 0xfa41b94a9780e6 0x2a6e030866a9533 0x2a0a54ec0270325 0x16543304a8383a2) (w 0x192a54fc6470c96 0xca45484aa18b2a 0x2a9606986d29547 0xa7a54ac1351529)))) (q (q (q (w 0x17e43254aa781ea 0x10d41d484c09553 0x2ab62cd88a09557 0x2abe177857d107d) (w 0x1fea558c64f1059 0x1a72559c3950732 0x14fa55ac20f042e 0x1b8a55bc59902f6)) (q (w 0x1f0c00c800f002a 0xbfe35582fe9573 0x191a355c5df0c95 0x18043278aaf13f6) (w 0x2af6206845c9577 0x64a55fc4050835 0x46c04c4ac182c6 0xcf422d4ac3813e))) (q (q (w 0x2b1e1c584c0958b 0x288a564c6050c59 0x2abc51588a10412 0x22bc2be862c955f) (w 0xca41b74acb838e 0x2b3e00a8a94959b 0x286a568c4a309e9 0xb9430b4ad3861a)) (q (w 0x133256bc4a315ab 0x10145214ad988e2 0x103423084329487 0x2b7607a883a95b7) (w 0xff256fc64d107d 0xf9427c4ae18786 0x4e409a827087cb 0x2b9619e845c95c7))))) (q (q (q (q (w 0x126c3c44ae781b2 0x6400a86dc95d3 0x3441914aeb8fc6 0x2bbe171831495db) (w 0x150429e82070301 0x2bce26284f695e3 0x16a2497c92f04e5 0x28ac4508af58412)) (q (w 0x294e5298ade95ef 0x2b7257cc4150649 0xc143224add848e 0x8c411588f7038e) (w 0x15ec25c881a95f7 0x1674186864495fb 0x2bee57d85cc95ff 0x164a580c6530be1))) (q (q (w 0x11ec2f54b0382c6 0x2a660378a98960b 0xf641b583bd09ed 0x2c2603180fe960f) (w 0x71a585ca6d0f15 0x17241c3822f0452 0x2c3e275864a961b 0x2c32588ca8909ed)) (q (w 0x1ad436c4b0d8b2a 0x29ce53982248db3 0xa0a589c825034d 0xa1a58ac2fd02ce) (w 0x25443378a2d02d2 0xedc2964b178d3a 0x2c4658883bb8776 0xdaa58cc3670201)))) (q (q (q (w 0x26a58dc31b0632 0xc5258ec09d005a 0x5c414b4b1f8436 0x2c8e27084549643) (w 0x14fa592c58b0a5d 0x1852593c53d05ee 0xe1425f4b2985be 0xb404144bf8986)) (q (w 0xa72016c09b013a 0x19542fa408381b2 0x130e32e862a813b 0x13c4f645f58aea) (w 0x81c29d818293db 0xf2c1ac4b2b80b6 0xd042964b2d88ae 0x152c3a84b2f8b1a))) (q (q (w 0x276e4ed87f29663 0x2cce2bc81550a41 0x14fa59ac5510ead 0x148259bc53d031e) (w 0x194c2f94b398a36 0x2cf628d851e9677 0x8244fe4b3f8ad6 0x3ac07886cc93fb)) (q (w 0x215606988549683 0x1b325a1c40d08b1 0x273a5a2c0d301a2 0x284c4bc4b4782fe) (w 0x19642f94a13848e 0x1934506862e9693 0x15c0c14b4b8c02 0x2d3e0ad829c969b))))))) (q (q (q (q (q (q (w 0x19c25a8c51b166d 0xdfc3cc80dd01c2 0xe0425e47998d82 0x2d561a1837096a7) (w 0x192432389fd11ed 0x12d43194b5793f6 0x123c26384f496b3 0x2d7624f88ee96b7)) (q (w 0x2a0e1718a830629 0x11d623884750839 0x2d7e09781310505 0xfec1b6806f0df9) (w 0xdb618c831b07ae 0x2d8618e831b1249 0xc745b1c0cd083d 0x31c20f4b658632))) (q (q (w 0x2da618c831d16cf 0x207a5b5c51b0bd5 0xec219481f85ba 0x31c07d4b6d8862) (w 0x1e2c5b8c0d916df 0x115c057831716da 0x2dce242847f0906 0x1e2c5bac31912cd)) (q (w 0x2dcc23184610f26 0x2dde4b3878a96e7 0x3ea5bcc49b14d9 0xce418b4b7b818a) (w 0x2dfe20f878a96fb 0x17725c0cb610f1d 0x2e0e18f831d0476 0x1dd25c2c58b16a1)))) (q (q (q (w 0x2dce5b98b879702 0x1922536c4a914d9 0x29b43c54b898b3a 0x2e3622f8b809717) (w 0x10c4054803b01a9 0x2e3e23f84850866 0x253a5c8c9250f1d 0x2e4e18c831b0aa2)) (q (w 0xbec0e581b50bfd 0xc4412b831505fa 0xdf43cd871905ba 0x193c31545ff8476) (w 0x1e845cbc575172b 0x1ea423f84871726 0x2e6e328862a9733 0x2e7618882f91455))) (q (q (w 0x14325cfc2cf0c4a 0x2e7c4214ba1824e 0x11fc24184871736 0x2e663d48b990f26) (w 0x1e925cdc3fb0a21 0x2e3a5b9cb731732 0x29b43c58b8d14aa 0x2dcc3ba847f090a)) (q (w 0x222a5c7c109062e 0xc5417e80918122 0x45416c8a830622 0x1e4c25182e509f2) (w 0x1e6c38c8b73171e 0x40c3ba83770006 0x2a0c04883149117 0x128c17284f9022a))))) (q (q (q (q (w 0xddc001879b0e32 0x14d455087968007 0xdec18d87a10b22 0x88c10d8929063e) (w 0x2b2a048c79b0e32 0x1e7438e864f1712 0x1654321421b8c02 0xc7418d844486ef)) (q (w 0x2a8626d86489253 0x3c18b4b738b36 0x2e661f78b8f8032 0x33c5cfc2dd04b1) (w 0x2e962ab836e9747 0x5625d3c3190636 0xc6c5274ba983ca 0x2d943af4bab863e))) (q (q (w 0x2e661fa8b98975b 0x1d1c5d3c073174d 0x19225d8c151175f 0x13b43244bb389be) (w 0x272c3c54bb58b36 0x2ede18e80bb14a2 0x280c21a80af16f9 0xc2068793171a)) (q (w 0x29b417e82fb0f16 0x26d43af8bb70622 0x2d843c7810305ca 0xab2001c7a90eea) (w 0x29b6139827702a2 0xc7422f8b670f15 0x136422b8b7d8632 0x2dc5dbcb610f1e)))) (q (q (q (w 0x29b25dcc775015e 0x29b62f68311059e 0x86c5ddcb930f41 0x1e3c53682f909d6) (w 0x1e4c083877516c2 0x2d405480031772 0x41e40f875e816b 0x2e4205ac775016a)) (q (w 0xc7418d8b6d08be 0x86c2068b808437 0xab210dc317096a 0x29b61398277029e) (w 0x2ee6245857b0c55 0x86c5decb690f15 0xe05a80030eea 0x41c10dca5114d9))) (q (q (w 0x222c08682c9057e 0x1e4c5ba878b0bda 0x1dd405a83170006 0x294c276800e8007) (w 0x6ec0e082bf1446 0x19343ce871d021a 0x1d1a05ac3170c02 0x180457f410792e2)) (q (w 0xc05a87a48593 0xc344eb40b59116 0x402536c65b0c02 0xf2c22c4bbf80de) (w 0x118422b4bc188ae 0x12dc27a87929787 0x19345154bc58916 0x2bc05b8832978f)))))) (q (q (q (q (q (w 0x11845bb8792815f 0x2e0418c80af08c6 0xc3d28775016a 0x2d61d48434815f) (w 0x103456d84611555 0x2d605a843296ef 0x2e02555caab0865 0x26d43af8a5116ee)) (q (w 0x1e9444587750f52 0x1e82445c0af0006 0x2eaa5bbc65311de 0x2de43c94bab8a9e) (w 0x222c5e5c78b1793 0x2e62057c0af0f52 0x118c5c8488b8f3a 0x2f3618e831b1733))) (q (q (w 0x17c25e7c4b30871 0x1e940578bd18caa 0x2bc3ba8bcd0006 0x144a001c0030f4a) (w 0x16422b40af824e 0xd4422d4bcd88aa 0x12dc00a8bd381e6 0x2eb64328bac97ab)) (q (w 0x11845e64bd78c9a 0x2eac3a34bd9881a 0x2eae5ec878b17ae 0x2c2a5e4c4631791) (w 0x17c432a87930936 0x1e2c5d587a91792 0x118c5e54bab97b2 0x2eae2758baa9793)))) (q (q (q (w 0x1dd25e5c65910c9 0x1d1a5d5c0031756 0x15045ebc1790aaa 0xd5432c87a10a36) (w 0x1e2c5d6810697b7 0x273a083cbdb11e6 0x2f5e3d08bd706aa 0x194c4798bc90be1)) (q (w 0x41e5eb81070f52 0x17c25e4c0f308b9 0x2f6e2318bd78cbe 0x2f2e3af8bcb0f51) (w 0x255a5eec5750a41 0x148a5efc3190636 0x2f7c3a34be18676 0x41c28d854102f2))) (q (q (w 0xc5d5879706aa 0x2eae008810c820f 0x1dd25efc58502b1 0x41c5c34be396c2) (w 0xc7418d8440820f 0x2f961348520970f 0x2f9e004801101a9 0x191a5f4c06f01fd)) (q (w 0xa1257ac64315ea 0x8cc2e64beb81c6 0xf9c2c586fd0f42 0xdac29683d707d2) (w 0x2fb618f83190636 0x20c25f7c0e301fd 0x13d408a84cd039e 0x1ea425182e5062a))))) (q (q (q (q (w 0xbf45c987a10c9e 0x1e6c38c837b05f6 0x2e4c112437d86fa 0x734120866d0d42) (w 0xc4c188828514fe 0x3fc5d3806f06fa 0x2f8c081879b0e32 0xdf608387a50eea)) (q (w 0x432266c35108b9 0x1a52243c605090e 0xc4436f85fd05c6 0xa040b385910bba) (w 0x1ea4298852d04fe 0x1e843cb864f0a96 0x103422e8b9306aa 0xdec18d8b750f16))) (q (q (w 0xc7c3cd8719063a 0x2f8c3c7837d01b2 0x1dd400181070f4a 0x9fe5f1878f09d6) (w 0xdf6242847f0865 0x1e5c3a3854b17d9 0x103422e8355174e 0x2de43c58b610f1e)) (q (w 0x2d843c780f309d6 0x1e9413f80030f52 0x121a418c775020e 0x2f143174b758022) (w 0x43427482bf002a 0x443ce84c50906 0x8cc1f980868907 0x2e4c3a387a100ea)))) (q (q (q (w 0x2340918129174e 0x5407981bb058a 0x18b423f83af021a 0x13bc008879d0c5e) (w 0x18ac2ba8bba810f 0x21c15f810d08fe 0x20c45ba84830022 0xc08387a504fe)) (q (w 0x48a043c7751702 0x5407982c5011a 0x2f5427f84b7021a 0x23600884d908fe) (w 0x18c41a885810029 0x3cc15f8b7d08b6 0x4426c8487021a 0x2f32046c79d011a))) (q (q (w 0x234242810789b2 0x17845e6408d96fa 0x2f8c046878e84ff 0x23600180870f26) (w 0x2f3215fc2e50621 0xb1626c840d08be 0xdb458d85510f41 0x5e44e7435187ae)) (q (w 0x152c3cb836d86aa 0x1e3c1628b8a88ff 0x1ea4043879316c2 0xe3ba8003011a) (w 0x21e5c68b7d08d1 0x2362ba848b0c55 0x21e3ba85ed010d 0x10ca036c0c700d9))))))))) (q (q (q (q (q (q (q (q (w 0x2d843c7840d14de 0x1e2c09386fd00de 0x120e32b8514858b 0x120a243c0151115) (w 0x2da4162435186a2 0xb16043877506a2 0x275a1a8c4d70a15 0xc4430b82f90bf2)) (q (w 0x12d43d4850505ca 0x120e162848b1616 0x2b2227fc015171d 0x1e7424345058aea) (w 0x12b4585448787de 0xe9424348318916 0x1104275878e890f 0x144c262831d0636))) (q (q (w 0x21c41884870cae 0x13fa162c483058a 0x7fc2e544838f3a 0x13fe0f58588890f) (w 0x21aa418c51b0a45 0x10345c8488b899e 0xc6c5b4878b142a 0x2b263ba8087063a)) (q (w 0x14b4400834f0f2d 0xc7c18d86190b5a 0x122c256848305ca 0x2ef42068433016a) (w 0x1ea45b0878f1636 0x154404387751592 0xdba043c2c50f42 0x2eda162c3190636)))) (q (q (q (w 0x1e3c20680fb01b2 0x2ec18e831b124a 0xc7404380bb16fe 0x1222043c7750632) (w 0x18aa241c4d10c0e 0xe8c1d384310bc2 0x24461718910874f 0x2b2604385f10f49)) (q (w 0x16ea057c4df015d 0x16221f5c22307d6 0x19545644b0b83d2 0x2f32564c0870f4a) (w 0x2e645644b758826 0xc7418d80870f4a 0x155458d40878eea 0x8842dd4ac987ce))) (q (q (w 0x21c56487929637 0x2b245d687469593 0x2f8c3c788f30f16 0x11844a6878a9593) (w 0x2db4053831696fb 0x122c22b8bcd15b6 0x103427b8b77098a 0x2df4564894d0f16)) (q (w 0x21c3c98be30f1e 0x2df612a82a896ef 0x2dda5bfc48b09f1 0x2dde043879307ce) (w 0xcec312803b04f1 0x270429185211196 0x1ea25c5c2a702a2 0x2b265648b770c9a))))) (q (q (q (q (w 0x1e2a5bbc42d04e9 0x2f8c3c788f312da 0x2b243d0865300e6 0x2de45b28bca971b) (w 0x2e4632988f2971f 0x2b243d08be30f1e 0x2e645c7878a9733 0x2b243d08b8d0e8e)) (q (w 0x27aa564c0870f26 0x7445394b8d859e 0x1bc53c87a90c2a 0xbf413e80ff09d6) (w 0xb3c188831505f2 0x8e42ea82410436 0x1e2c2d5879b0e32 0x1e943ba8ba716d2))) (q (q (w 0xce4293427d9592 0xbe4323864b0b7e 0x13ac2ee85f90622 0x1d1c0a7831f063a) (w 0x1e945b4878b174e 0x193c1644b8f9592 0x86c1678b8e8593 0x2b245b4878b04fa)) (q (w 0x1e6c38c8a728437 0x29ce3278aae8e33 0x2e5424584f5098a 0x1e4c3ce871d0aea) (w 0x2e3a557c5e3010e 0x86c55787a905ca 0xb3c188421b84fa 0xc5c1258a3a84fb)))) (q (q (q (w 0x10340018a510436 0x1e92001cb690f16 0x1e5a10dcac91762 0x69c0ad81790a62) (w 0x2a6402f86fd0466 0xc6418d847f058a 0x1e4c56487a5063e 0x2ebc10d8003010e)) (q (w 0x1dd45c08ac90f4a 0x1dd430685fe8007 0x1c640ad80908437 0x83409e81cb034a) (w 0xc5412b82f905fa 0xb7c2fe84eb0622 0xaac2d5821b0f52 0x2d843c78b830bf2))) (q (q (w 0x2b24001875f0476 0x1e945d781870eea 0x21c3c98bbb1592 0x171a001cac90f4a) (w 0x166c2e640878b3e 0x86e1ac84548123 0xb1620984e308ad 0xc4223fc41308ad)) (q (w 0x5dc0d445ff85ba 0x1dd642c864a8dfb 0x17a442cc30b053d 0x294632e884c9477) (w 0x2e5a557c239053d 0x7e42c84ac98c02 0x2e0625a843096d3 0x12d45c1c6511035)))))) (q (q (q (q (q (w 0x2e560bb829a971f 0x2ab25cbc4d70c85 0x152c2984aad89b6 0x2eb62a5852c9733) (w 0x230a5d7c2a104e5 0x148a5d8c2a102a2 0x22dc42c4bb7885a 0x14c4296815b0b16)) (q (w 0x2eee40b8286916f 0x5400780190da1 0xd5457c4bbd8f6a 0x17257cc45b08ae) (w 0x229202ec355010a 0x2c5414382fb0146 0x11c41bf48a58506 0x16542a14bc5873e))) (q (q (w 0x2f2e23285f08a87 0x5625eac0e30ff1 0x147c0f18be3807a 0x177c5f8c52117db) (w 0x19642ba884d0c56 0x14c40fc816a97e7 0x146c39a4bf58a5a 0x184c1cd836a97ef)) (q (w 0x2cba5fcc56d07c2 0x126c4ad4b2f8a92 0x12bc209888a97f7 0x152c2a887da9117) (w 0x2ffe4fd898297fb 0x205e07188170509 0x18ac0f482bb038d 0x3c5754c018c5e)))) (q (q (q (w 0x9941294aeb8fc6 0xbc0d142538156 0x1c6c12c4c038072 0x2c8e2098b228e37) (w 0x1dc0a5822d034d 0x82c1e985a8980b 0xf4e5d8870c8417 0x300a430c15510c1)) (q (w 0x1cc5404c0383be 0x301e06c8a629503 0x9f21e9c80707a6 0xf4c4bc827d85f2) (w 0x1cc40958860900f 0x2804123880704e2 0xf4e1e989790546 0x28e2403ca810e19))) (q (q (w 0x127447748618442 0x302602f81009473 0x71c13881df035a 0x1cc409581510602) (w 0x91c3fb8a010176 0xbc0d443018542 0x24ac180402f829e 0x2772180cbb10176)) (q (w 0x155c38649dd82f6 0xf4c39d83011817 0xf4c180880687a7 0xf4e2a988608603) (w 0x2d7c17c84d71455 0x30362f4827490c3 0x303e098812f050d 0x218414380e30e49))))) (q (q (q (q (w 0x1c543288131025e 0x55c19d48618602 0x4c409789a69823 0x305618087151827) (w 0x25ea60bc00f0675 0xbe45224c1982aa 0x16544c14c1b96be 0x38c60d8724983b)) (q (w 0x1c54098812f050e 0xb3c3184c1b8602 0x16f418a848b0ad6 0xfb611183ed09f2) (w 0x9e413981491191 0xb32464c7310256 0x99c35781c70152 0x1cc4095814f0292))) (q (q (w 0x1abc29d802e84cf 0x9c42f4824b08ba 0x172017c8c904ce 0x22bc017405d80ea) (w 0x14bc39685a300ba 0x1c94275864b0b16 0x1cc4095812f01c6 0xbe460780d90266)) (q (w 0x1bcc5af83d30e1a 0x1cec180871507da 0x180432787370c9a 0xbe43087291836) (w 0x99e2f5853708b9 0x100420686650e41 0x1ca405d826504ce 0x1054357427190c2)))) (q (q (q (w 0x232613b8267029e 0x1abc0e3853b1809 0x17a4125824908ba 0x17445782711192) (w 0x162c297872d0b46 0x38c39284eb0c96 0x1c341f686f3005e 0x3645af83d305f2)) (q (w 0x193439b873b181e 0x4ac097864f0c02 0xc0438a81330e62 0xbe60d88610e52) (w 0x193439b85510e75 0xbe60d802f0c9e 0x201a02ec46317a1 0xa9c386854f054e))) (q (q (w 0x1554519831284e3 0x1cc2ca87370442 0x1ca4138872d16a2 0x1c54153870d00ba) (w 0x253439042718602 0x9c4017873f1382 0x1abc59d87368d5f 0xeac19d46af84e2)) (q (w 0x1172390c0330de7 0x201e19e864b0bc2 0x272430c5e108ad 0x1abc39448c988c6) (w 0x17ca138c2711192 0x304c39246af8caa 0x9c6180871504e2 0x1654396854d0a5d))))))) (q (q (q (q (q (q (w 0x1cdc32b86490b16 0x1cec099812f07a6 0x2b9429a43d384e2 0x275c572c58b0bc2) (w 0x13ac099812f0c92 0x14c42c58806981f 0x195c39b85470a5e 0x1cec099812f181e)) (q (w 0x305a403c4eb04e2 0x54429185210756 0x117422f834f181f 0x177c2f0860708ae) (w 0x301419d4c138e62 0xa3429083ab038e 0x48440481510a46 0x14dc1aa853b0246))) (q (q (w 0x115c22e850908be 0x303a29bc7310256 0x1cc42f2840d0826 0x14dc32347318b42) (w 0x304c32585a30e62 0x1c34403872d09d6 0x305439284eb07a6 0x14842bc88f687a7)) (q (w 0x14de2ef815102e6 0x14dc3868c0b1501 0x165432585df0a7e 0x305439284eb0256) (w 0x9c439d8b5f05f2 0x1cda095c3010e2a 0xbc39f812b10e2 0x2d7c17c83d30e52)))) (q (q (q (w 0x4c4097828701b2 0x1922095c3010e2a 0x1cdc3308547164a 0x1cec0178133025e) (w 0x2b94323402f84e2 0x14de099812f0c92 0x117438685e51199 0x14d4297833d0a9a)) (q (w 0x4cc097858b0b7e 0x2e6229ac2710e76 0x192c2f0845d067a 0x4cc01785370a6a) (w 0xf4c60a872509d6 0xa1c06c8b5f05f2 0x9c439d8131025e 0x1cb2017c3010e2a))) (q (q (w 0x19a2017c02f0256 0x4be29f812b879a 0x96a099c5570325 0x38c5dd425b818a) (w 0xc062ca8b2684e3 0x297a1e9c2a50bed 0x193c4f545358932 0x1c3615285f28a6f)) (q (w 0x1c44096813104b5 0xd0c486402f805e 0x4c61a1890a825b 0x145212dc5e1086d) (w 0xf5c27b4711878a 0x1c9601e833a8e2b 0x1ca62bd83f50b9d 0x1cb6206845f1429))))) (q (q (q (q (w 0x1afa398c4c51129 0xc7c28c46bf863e 0x13fe1d884fe8a33 0x2f0a39bc2a31425) (w 0x193c60e473b881a 0xe9e1d283a68e7f 0x2052403c55b1789 0x18043c648098962)) (q (w 0x24363008a528f1b 0x2d2a33cc55b0cf1 0xe045634a138546 0x297e10e8aee94a7) (w 0x2aca486c64d1219 0x12641bf4a81894a 0x30c52b4ab3891a 0x645674a57805e))) (q (q (w 0x2b3e2ab8b30958f 0x2b960b280610325 0x2e6a577c6511141 0x8c42e74b258cae) (w 0x2d2e1d586329663 0x38c5afc07301f9 0x2e6e1d487249733 0x2f0e20580dd0889)) (q (w 0x1c643524bc58686 0xa0a352c02f044a 0x14ba15ac2b3056a 0x7d40f9871992a6) (w 0x302e1a1852c92a7 0x17aa607c0e301f9 0xbbc3194c138c02 0x175c20e4c158afa)))) (q (q (q (w 0x306e021816a982f 0x228a60ec0dd0885 0x1fe422080dd0692 0x1b2426548a3805e) (w 0x34c5764c1f8d4e 0x3086209845c95db 0x308e0728243050d 0x51a612c1cb028d)) (q (w 0x18d42f54c278cfe 0x30ae2d1864a9853 0x27462a2856513a1 0x2282388c7110a1d) (w 0x135c22e4c2d8c9a 0x7c40fc85ba985f 0x2e0622f8b809863 0x16dc2dd81d10cf1))) (q (q (w 0x2ebe1238bae9867 0x1ff261ac2e30c2d 0x194453b47fd847a 0x30e62f28436986f) (w 0x30ee27b839709e9 0x28a261ec6590be1 0xbc3314a29805e 0x1e01780068cc7)) (q (w 0x25ba333c02f0ccd 0xbc338496f805e 0x2476017891c8ce3 0x1a72337c02f0cdd) (w 0xbc34f469d805e 0x254601789508d3f 0x1a52336c02f0cd9 0xbc0da4695805e)))))) (q (q (q (q (q (w 0x3a601780e8836b 0x2ad2428c02f10a1 0xbc5474ab5805e 0x28b60178a2c951f) (w 0x1e6258bc02f162d 0xbc4524799805e 0xbe017871a914b 0x5b238dc6590e19)) (q (w 0x1a7261fc66f0d22 0xd1c2984c418cde 0x1e8e28d87a29887 0x31160a1866f0d09) (w 0x311e4a8868d02d5 0x16ea624cc2d0f11 0x543764c4b87ce 0x31363e78019001e))) (q (q (w 0x2ad2627c67106fd 0x3146188831505f6 0x314e14385d90a5d 0x3bc22b4c5582c6) (w 0xea45a54c57882a 0x24d609b89349697 0x95c12c80271889 0x6dc0e082f0988b)) (q (w 0x8c0e5802e98b3 0x3ec080825f01c2 0x6d60da82fe98b7 0x150217fc2a11261) (w 0x317e0bc8c5d86aa 0x318626484c70d81 0xa7414c817111b1 0x33c0cf48d9854a)))) (q (q (q (w 0x27ec3254c638952 0x319e1958c4e98cb 0x15125f5c23b17d5 0x126c20e4c6982b6) (w 0x14fc02d853c98d7 0x1afe35f86c098db 0xa0a5e4c3551791 0x58c0ca4c6f82c6)) (q (w 0x31be11d8c6e98e3 0x23aa639c33b0a4d 0x33407e4c7582c6 0x31e614b878298ef) (w 0x31ee5ec840d0435 0x214263ec4b51035 0x58c4874c7f8ade 0x2d3414c4c8181c6))) (q (q (w 0xd0c1b54b4d852e 0x14845f1851e9907 0x159c2b181bd17c7 0x321e0728442990b) (w 0x26862b285691341 0x2332644c3b9189d 0x1dd2466c5670ac6 0x1dd610685650ad2)) (q (w 0x38c524ca491249 0x15a417c864a9917 0x118c3344c8d8aca 0x2e062068b80991f) (w 0x324625a840d16d9 0x159c2b2805b0a7d 0x19a427587749927 0x14f21c6c38d1926))))) (q (q (q (q (w 0xe361c685670aca 0x95c11c823b18f1 0xbe4290813d0342 0x159c2b182dd061e) (w 0x135c3254775841a 0x2c3a63cc5650ad2 0x2c3e2b2856905f2 0x1db63ba88cd0ed9)) (q (w 0x1dd62b28569172d 0x97a466c2df061d 0x91c6424b9785be 0xbe406c829e990b) (w 0x1cc18980ff190a 0x32163b68755041a 0x15941fd86570b89 0xd0c4ed4c938ac6))) (q (q (w 0x1e0c0b189b093b7 0x1d542a6820d190a 0x32163b6838d0fb2 0x32561a580e713cd) (w 0x190c2e284c50e29 0x1f3c64287e70ca6 0x1db411a82371926 0x70c2b28569037a)) (q (w 0x58c4ed41bd8ac6 0x17ec24986128387 0x8de26f864a846b 0x171617c85650ad2) (w 0x2eca38ac30b13ad 0x8e412b476d85f2 0x3d4434845c8fcf 0x3216039819693b7)))) (q (q (q (w 0x20a649c247055d 0x158c0cc408385f2 0xd620ccc1bd0ace 0xb7c5fd456780b6) (w 0x32662c78850992f 0x56c106854f1361 0x1d541c681bd0fb2 0x19bc34841998332)) (q (w 0x88463a41bd97ea 0x1d56066886c871b 0x65a3ecc4c10861 0x1541ac4c75827a) (w 0x327651689509937 0x95a64fc0db01f5 0xf5c45d4ca1847a 0x6642b185650b92))) (q (q (w 0x117c2864ca38fc6 0x124c55f4ca589b2 0x329e33686d4957f 0x1f3a654c23f01d1) (w 0x171c3f18ca30cae 0x1f8c0cc85630aca 0xdcc1cd84f89947 0x193c3f14cab87be)) (q (w 0x199c3514cad8fd6 0x32be112806900c6 0x1f8c6518cad0b8d 0x6660cc85630aca) (w 0x24723f1c07306e5 0x8da0b0c95102c2 0x38c3c182378616 0x328e2b285690ff2)))))))) (q (q (q (q (q (q (q (w 0x32322e2c5c50f9d 0x11c43094c8d898a 0x123c5174cad8bf6 0x19c2658c4f509ee) (w 0x1852659c0dd01c2 0x1ed265ac5fd05ae 0x158c3288c7d1946 0x31e617c8c788f6b)) (q (w 0x1fda3dac7b50fd5 0x19443ba4c7d8542 0x1fac3e787b50f86 0x15942b482368eeb) (w 0x1f3c2e288170f06 0x171602c8668846f 0x8dc3e18c790f9d 0xb8c10e830e846f))) (q (q (w 0x8dc15f87748f6b 0x16ec0e885b6846f 0x31e619488668eeb 0x8de0cc8895046d) (w 0x15942b486510c85 0x8dc26287eb0f9e 0x1f3e0708b088acb 0x13e2584c2150d39)) (q (w 0x10c4d54ca38932 0x2a3a65bc0e3008a 0x131c264879d0ab2 0x13e22acc021046e) (w 0x32e61f1879d8942 0x3ec07f8cb70ab1 0x8dc4d0878301c6 0x15660cc85651972)))) (q (q (q (w 0x18c43c1c48b11dd 0x15a45878311059e 0x15643e181990ac6 0x2dea0ccc5650fd6) (w 0xbe4188455981c6 0x8dc64682be8ac7 0xef41b541998332 0x159619482378772)) (q (w 0xafa2b4c0f51349 0x56c29947c385f2 0xf9624f83e48fd7 0x24724d0c1fb0b75) (w 0x62444f4b0f81ce 0x5a464a4c8d861e 0x7dc0fd852e992b 0x227c0c482569977))) (q (q (w 0x126c30b4189861e 0x18407080fc861f 0xf041dc85ba997b 0x30de26f8c36997f) (w 0x1772660c6511455 0x6ce2b081b30d2e 0x192234bc4df1649 0x1cfa592c30b0cae)) (q (w 0x157c0d94cc38616 0x65c0f8816e8367 0x32cc5594cc58326 0x100c20e84c901f6) (w 0x51c0d88244998f 0x1a142398cc50bba 0x1cc19f87990d16 0x32cc333866f0a32))))) (q (q (q (q (w 0xc6c07080dd01c6 0x1c0d9839b0882 0xc6c07080dd01c6 0x21620d8ca870882) (w 0x1852122c789048e 0xd0c0d844738bfa 0x110412a841d083e 0x6c606387f90806)) (q (w 0x6cc49c83b906fd 0x38c18c8cb3000e 0xe6c543843f01ba 0x6c423a8cbd083a) (w 0x1e201841f04aa 0x2d7a0d8c5b70fc1 0xe5427c4007800e 0x1a28cc41b0367))) (q (q (w 0x30940ca4007818e 0xd7c0804a878326 0x107c664c44116bf 0xd7c07e4ccb8806) (w 0x940804ccd888a 0x100c20f8cc7199f 0x272c61b875a998f 0x38c3a28cc70e9e)) (q (w 0x1d4c3a38ccb199a 0x1e0038403083e 0x332e2018ccd083d 0x2ca2003c0c7000d) (w 0x1d9a666c55b0ac2 0x33463ae8773186e 0x21e25afcb5f083d 0x30dc41d875b0472)))) (q (q (q (w 0x332c06c80e30e8a 0x1d0c066874f055e 0x21e62f6800712e2 0x107c43c8cc71991) (w 0x1d0c3a38753019a 0x1e201800712e2 0x21e62d1830d1305 0x16da664c2d508e5)) (q (w 0x88451b4cd38ae6 0x335e0bf854099ab 0x65a54ec0211539 0x177266cc021004e) (w 0x16da66dc5610abe 0x2a1a1dfc3b7077e 0x160c2924cdd8d0a 0x33862ca8a1699bf))) (q (q (w 0x1afe19f83430d7d 0x1492650c2d71941 0x2b243b74ce38c52 0x27ec5154ce58ee6) (w 0x18ac39c87850b06 0x339e0cc86011026 0x33a6328864f0fa1 0x2882675c64f14ed)) (q (w 0x15d442682cf112e 0x33b653b877c912f 0x33be09c8137052d 0x146c678c5950a7d) (w 0x33d62ef851e99e7 0x1f8267bc58b13bd 0x168c5774cf999e6 0x28fe0728a3e99f7)))))) (q (q (q (q (q (w 0x33f63b48cf30edd 0x56267cccf90fad 0x8842de4cff8b06 0x176445c86489a03) (w 0x58c4ef85310b16 0x71e0cc81c69173 0x1bd245fc199117d 0x66446a46f58332)) (q (w 0x170e0cc85c291ab 0x27ea454c1991151 0x66445749df8332 0x27ee0cc8a22915f) (w 0x2822506c1991419 0x6643c84a098332 0x3e0cc800e8f23 0x6200ac1990029))) (q (q (w 0x66455d40198332 0x29ce0cc8a729447 0x2c3255dc1991595 0x66457d4acb8332) (w 0x284e0cc8a1295f7 0x3002586c19916ad 0x6645ff4b578332 0x2b1e0cc8ac697ff)) (q (w 0x319246cc19911b1 0x66449a4c018332 0x16f40fa85928333 0x299c3f449358b6e) (w 0x1ce4679872e98cb 0x8442de4d03826e 0x29a2682c5b70b26 0x3c3774a698bfa)))) (q (q (q (w 0x34261de8c1e9a0f 0x1b92685c2fd0d39 0x1b4a686c00f0032 0x543754d0f8032) (w 0x341a688c00f0032 0x1482683c019002a 0x149a689c14d0af2 0x132a68ac14d0af2)) (q (w 0x1b321bac37506f2 0x2e221bcc00f0032 0x34664578d17861a 0x20fa68dc30d038d) (w 0x2a145fa4d1d8b06 0x19c40228444950b 0x100c0608cb301fe 0x347e2ea825697eb))) (q (q (w 0x343a690c2a1000d 0x1a72687c00f002a 0x1dca691c2d105b6 0x3343b34d25819e) (w 0x34a636783749a4f 0x262a695c5750a4d 0x4d413a4d2d8806 0x3343b74d2f8272)) (q (w 0x30ae1868c2a9a63 0x2fd2699c58b0c91 0x34645584bf58196 0x54417f4d198c9e) (w 0x34d624e8d2c85ff 0x1e2469bcd09124d 0x34b423884a9094e 0xf0452e4d398006))))) (q (q (q (q (w 0x307c31587850772 0x1c5c25386511a32 0xc23884c50efa 0x34b42458d390c02) (w 0x29742538d3694bb 0x34d40018d2d08e2 0x346616a831094bb 0x2c8269bc1511061)) (q (w 0x36441d4b2193be 0x91c06380fb1a73 0x307a52eca5d1a42 0xc245ab4d3b88e2) (w 0x1dcc30086510c8e 0x1d7469a8767138e 0x131452e8713135a 0x71a52ecd2d0916))) (q (q (w 0x297269ac229045e 0x2d946634d3d819a 0x332a663ca5d1a7a 0x85462d4ccb81c6) (w 0x33b467482dd113a 0x332c3ea8793098a 0x297412a8cc71a4e 0x19fc0a14c5b938e)) (q (w 0x1ec109889c998f 0x41408881d5005e 0xac48e86770cf6 0x37416e87fd04be) (w 0x307c1de844501c2 0x11c42018b65083e 0x29740678c5b09de 0x20ea0eacd2d094e)))) (q (q (q (w 0x1d12109c2590472 0x107a33bc75b186e 0x100c5fa8cb3199e 0x13dc1db8ab28cf7) (w 0x1fe4220831b0cf6 0x19ee0ea840309ea 0x1df252ec1e30c65 0x2fd63fc80d91082)) (q (w 0x9467d88a30efd 0x137c20f8101115e 0x129c24a80c70c5e 0x122c3c486010ca2) (w 0x100c22080490636 0x21d42548841092b 0x34b45fa87f901b2 0x1e52253c67b03aa))) (q (q (w 0x364220883902ee 0x100c253875d0ff2 0x262a003c00703aa 0x1c5c3be8403092a) (w 0x12563fc8d21138e 0x1c24a89c719a1 0x7545ea867b03aa 0xdce1eb8372800f)) (q (w 0x125632886570fdd 0x18043e88ce91025 0x2d7c0668006894f 0x1e0ea84030882) (w 0x34320eac01506f1 0x91c5ca4379802a 0x210610a83128cf7 0x7dc0b648a385fa))))))) (q (q (q (q (q (q (w 0x28fe6118a3f1317 0x319a5afc2cd038d 0x32c3384bd5865e 0x1041b74bf58182) (w 0x15ca1a2c345088a 0x100c5b34c5b85c2 0x217e42f88ae96cf 0x319e32e83ef0a21)) (q (w 0x332e409857519e9 0xdaa667c1d30285 0x14bc3eb4397872e 0x157c2ae815b02ee) (w 0x302c69b87d699d3 0x1c3a9855f0aba 0x31c20f832912e2 0x3436003876b0806))) (q (q (w 0x8e407d80d910b1 0x3343a9878119d2 0x15842ee823b12e2 0x1c686855f0806) (w 0x4be0978540800f 0x1fc22eec65b0e19 0x1cf420188af1396 0xa5c0b882ff000e)) (q (w 0x33a606382470616 0x35c14a8c0313bd 0x5244ef4295814e 0x91c14b829512e6) (w 0x25ce42286d2852b 0x207424e86af0fa9 0x5c4422c8af108a 0x33a40638bb1052a)))) (q (q (q (w 0x304c4b942958832 0xa544b28327064a 0x33a45d880a7048e 0x29c5074295818e) (w 0xa5400680d692e7 0x10645d880a712e6 0xa6c09b8844852b 0xa5417f82471402)) (q (w 0x1d9a14ac0c719d2 0x193441648458d5e 0x207424e8844905b 0x31c14a80070ee2) (w 0x20760a6897a852b 0xa5415282a10ee1 0x166429f4295800e 0xfc41fb871e8b33))) (q (q (w 0x25ce26e871e908b 0x172a507c4dd18cd 0x22bc31482290b3e 0x2ec6272871e8c53) (w 0x1c601c9ad0f0d 0x168c5934c67852a 0x3436379852099d3 0x17cc2e187210a41)) (q (w 0x1c860a8851b1a6e 0x7a41d589cd0b11 0x27cc13c85230a42 0xec37949cd82a2) (w 0x1f7a379c5230a42 0x348605d84031396 0x2ec20189cb0f11 0x100c6908343124a))))) (q (q (q (q (w 0x196c20c8721139a 0x10642fb886508ce 0x1c8663382950876 0x71a4e5c64d10c9) (w 0x9cc13c82490292 0x319e65b80fe939b 0x34862648349088d 0x1dc263fc56d18fd)) (q (w 0x260439080070d5e 0x1c3b8843b0832 0x30c461f47218e42 0x169e2d3864a9303) (w 0x1c8414a82a71805 0xcec4544721800e 0xa544d6875c9807 0x2b4c4fd42958e42))) (q (q (w 0x2b4e1f786288e43 0x2bba458c3d71161 0x13444b94c318b42 0x34b628d8bdc92e7) (w 0x2ec269ec249038d 0x146c1804bb189da 0x71c0cc85989a7f 0x350e2ef86051a83)) (q (w 0x351625784b71a0d 0x238616f88e11651 0x1fc46a3c93b0529 0x82c3254d49800e) (w 0x5dc0974d4b8246 0x23664ef88d89a9b 0x35226a7c9910f11 0x18f44054d518caa)))) (q (q (q (w 0x202e0bb8b95053a 0x6124bec97d0a4d 0x105c5b54b9583fa 0x3ac07886d29aa7) (w 0x354446f87d49aab 0x35466a38403052a 0x302a653cca70ae1 0x20ac3844d578b16)) (q (w 0x1c7c1fa83f70fda 0x1454287871109a6 0xc1c14f471188d2 0x35661fa8514860f) (w 0x35326adc2cf0ffd 0x20343c44d5d81e2 0xa540668d470e1a 0x1f526a3cd491aa2))) (q (q (w 0xd246274d49930e 0x2240e343498696 0x8b411381c6989f 0x351c32887d29aa3) (w 0xa5420188df000e 0x35861e3871e9abf 0x358e17d82fd1881 0x2f72685c2fb1a15)) (q (w 0x71a6b2c5f50bbe 0xa7c2f3824d0b32 0xfd45634d6793be 0x1d24665860307de) (w 0x1c223a4c5f51aca 0x1c46388882b024e 0x1fb26b2c02304bd 0x10ec20c87490e22)))))) (q (q (q (q (q (w 0x296c3e982dd04aa 0x3346af8d470806 0x100c46f8007052a 0x160c4be4711852a) (w 0x100c06c88d9029a 0x196c12a8d270e56 0x3ec14a8d470e22 0x196c14a82551a4e)) (q (w 0xa523a4c7111a8e 0xa5411d8b9f019e 0x351c32d87490efa 0x261c14a47498e22) (w 0xd2c4e247498e92 0x12dc1bc48d981c2 0x33ec5ab88df895e 0x1dfc3008a2b0b42))) (q (q (w 0x183438b877d1892 0xb74194886c92fb 0x27ec2c1814d0a4e 0x33b4386871714da) (w 0x1c443a480cd098a 0x25f2436c2951a8e 0x25f6386877d09be 0x1c44201886d0fe6)) (q (w 0x2662436c7491a8e 0x10ec20c886d09de 0xde2388c7490e22 0x1c423a4c4e509da) (w 0xcea388c2951322 0x13b4450486d8012 0x19141e88a2a9333 0x4ac5784a5b8c02)))) (q (q (q (w 0x2e7e25781d494db 0x18aa5eac31917a9 0x34744fd4ced8b02 0x3476515830d115e) (w 0x33fe28f8cff0a45 0x2f72693c0570a81 0x23026a3c1350276 0x14fa460c8670652)) (q (w 0x154c3a14d5f8b46 0x177c4534d698ede 0x15d442689eb0916 0x35ae10089dc914f) (w 0x1ce26b6c581107d 0x35be2a98d479a8e 0x24de49b8ccf0ffd 0x1f4a44bc48b112d))) (q (q (w 0x333e3c38c37130a 0x357e0e381991abd 0x171a6b8c305038d 0x171a6b9c57d03be) (w 0xaa42f94d7583fa 0x35d61038d749aef 0x14825d8cbb114ed 0x346a0eecbe303ba)) (q (w 0x2d2c3924d1b860a 0x27ac2ef851f0a42 0x260a5a5c5750cb2 0x131453b49838b52) (w 0x35ee4ef86f49af3 0x29dc27284ed15d5 0x35fe27281d49afb 0x3fa6c0c2f913ad))))) (q (q (q (q (w 0x24536406180c2 0x2d442c58b1a9b07 0x31ba6c2c3e70aaa 0x8f44284d8785f2) (w 0x362e0678a969b13 0xbc24c1ca5b1305 0x264433b4d8d8576 0x362c4c3874f0c1a)) (q (w 0xc1e0bd8306930f 0x29762c18a5d12f5 0x261c6c7ca970e85 0x168c4ee4987818e) (w 0x32662c68c989b23 0x105a12bc13f04ad 0xb3405bc0b7090a 0x652242c24d11ae))) (q (q (w 0xdc526406580ca 0x30862708c20949b 0x19ea648c45f1921 0x1944556467b8542) (w 0x1ca632e8728955b 0x335234bc1270d2d 0xc744b74cd58aa6 0x29ce2758a7292df)) (q (w 0x31ea638c54d18e1 0xa944054c7b88c2 0x273657189cc9017 0x1afa46acd2f11a9) (w 0x156c63f46bf863e 0xd2618d834898ff 0x254a64cc55d1931 0x1451f495382ce)))) (q (q (q (w 0x28fe32e8ad2800b 0x1afa569c2e918c5 0xa8c43146bf8abe 0x2d5a697c98718c7) (w 0xde26c9ca2b19f6 0x24343178249160a 0x180438b88af038e 0x16842d18b990c9a)) (q (w 0x2c1628d8c19164e 0x22bc421890d173d 0x2c9c2d085a308ce 0x1c3c326851b0be2) (w 0x10ec20c8d2f160a 0xc2c5a64b05930e 0x91c151864d13fe 0x34724ffcb05130e))) (q (q (w 0xc1455d4b9f898a 0x34be26f8d1c9577 0x1c5c5cfcb9f0fe5 0x2e6432684030efe) (w 0x1d443878b9e9733 0x2c144ff864d1732 0x1d124c3c9870806 0x153c3ed49ff901a)) (q (w 0x237c5644b058aaa 0x15244be48df955a 0x119c27788df0f0a 0x106432687110be2) (w 0x177423347118876 0x10ec20c871107a6 0xa7a2eec987101a 0x33d431847118bc6)))))))))) (q (q (q (q (q (q (w 0x1cfa46fc48b0652 0x193c30088791576 0x261e2458ac892fb 0x3ec07185dd199d) (w 0x2e6631185208bbb 0x312a2eec0c70bb9 0x193468e4b9f8442 0x13b418685a6999f)) (q (w 0x1cfc1018cf28b4f 0x146c2d08b2699eb 0x14461f885109b2b 0x100c43388df0839) (w 0x151c2a6875691bf 0x1d3c2a987d09b2f 0x2cd62ab8b349b33 0xcea6b7cd6f0e1d))) (q (q (w 0xb744604d9b8746 0x35d42cc48c1819e 0x15d428d88a7115e 0x36762ab874e9aeb) (w 0xca46ce849d0835 0x1c201851b0a3e 0x1c56785750bba 0x179c14c4d9d8bba)) (q (w 0x146c5f68b389b3f 0x36862ba8acf17db 0x229c6d08d75159d 0x35bc2018d9d0cba) (w 0x1c59a85dd000e 0x15fc6af48a78bba 0x14f4272857f9a6a 0x1cfc2ca8377060a)))) (q (q (q (w 0x351c182c6010c9e 0x35d6453851b0b56 0xc5410689190b9d 0x97c09e8d2a9b3b) (w 0x237c20f82cf0652 0x237e06685750806 0x237c6d0c54b0ed1 0x237e2ee80071aea)) (q (w 0x2d9a6bac71712f9 0x237c0a88d2b0652 0x292c0e348df914e 0x4ec6784a4b915e) (w 0x9346af4b67826e 0x15443c24cf18bce 0x36962a8876e9b47 0x23042ee800711be))) (q (q (w 0x237c0038bfd0a36 0x134457548c18bba 0x230463c8d3695d7 0x17740038bfd114e) (w 0x2f2a2eec0c711be 0xcf456648a78cb6 0x237e20788d69183 0x752566c3f10a19)) (q (w 0x75263cc4b10972 0x29742c081c711be 0x36543268c790c56 0x1d2c3a286011b22) (w 0x177454b87590e1e 0xe421c48df8a36 0x1eda6d3c339135e 0x63412f4cc39986))))) (q (q (q (q (w 0x36a616e818d862a 0x35e427a4dab8202 0x18043bb881a9b5b 0x35ec6d6848b0eef) (w 0x1c3c3a280fb01b2 0x237c2f682af152e 0x131c3388a2e9b5b 0x13e403380dd1986)) (q (w 0x32f408080fb09ea 0x32f62ee878b0f66 0x131414c88230241 0x208e07d84f501b2) (w 0x7b40078ac719fd 0x22cc04a80970116 0x13bc4118d9f0252 0x13d426280fb01b2))) (q (q (w 0x12e4258830b0dea 0x122c3138623197a 0x17b407d80d9055e 0x4e409b829a812b) (w 0x18c40f18b38812f 0xc2c14c85e30b06 0x25c6d680951af6 0x17b415780fb01b2)) (q (w 0xb74109409591be 0x2543a180fb01b2 0x25646f85ed055e 0x4043ae8da90e89) (w 0x19dc3a74095812a 0x363c04a860d1b56 0x25e0458122812b 0x12dc5de412989ba)))) (q (q (q (w 0x11a428a4627895e 0x160419985248deb 0xc4417c8aae9047 0x3640bb82dd04b2) (w 0x237e04a88b381f6 0x2abe25884b90e3d 0x8e44958563053d 0x7fc0e34ac784b2)) (q (w 0x1dc41528862997b 0xde246fc09511be 0x16845ab84b10972 0x1c5c3068c491456) (w 0x12e46764c498c02 0x180443c8c490e92 0x1e1c32685dd0ef2 0xb7456348df91be))) (q (q (w 0x31262728d06958f 0x179c126881d1abd 0x146c0a989ae9987 0x3c407586ef19db) (w 0x35ec66188589af7 0x177445987630e26 0x2d5a459c09502ee 0x1cd2661c5df0276)) (q (w 0xc4a39ac3270646 0x2c2616982e11612 0x35ee16982e10d39 0x364a6c7c4b90e91) (w 0x364e300865109be 0x1de438b8da9896a 0xe6c1bf4dab8bba 0x10fc2648cb306d6)))))) (q (q (q (w 0xf9c44a806908e2 0xc3c2855111de 0x363c6614dad8f02 0xc1439f8aff06ee) (w 0x4043008dad0c9e 0x1c5c6d5877d01f6 0x237c45985dd0ef2 0x93414f4095812a)) (q (w 0x8f412c430593be 0x25640680949167 0x1a2c2058cdb0d29 0x74c159816d187e) (w 0x250c0fb8023196e 0x211c5f58287181e 0x38c13d80030476 0x97c0e5831482db))) (q (w 0x15442db42b385b6 0x5400c832091bf 0x303e19c83330722 0xdba661c0c50129) (w 0x3840304cdb872a 0x202e405870c80c3 0x258a6c7c5550fc5 0x96383f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,10847144930335655264275),(3,66527433515093),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(22,62871669684270893737582734),(23,2150098844208105591415719610859524),(46,16711950551),(48,5838807047),(50,468400752277372935),(54,5704589329),(56,468418346275381265),(65,828762947890700311),(67,9445818463005751771311),(70,1153060609606951005),(72,1153054009718333616),(74,1139537711398051860),(75,8191286718314249896081),(78,136904298922168),(87,1153045214162190481),(90,972894631594926228),(91,117661972979867),(116,25994340335139282386731012),(131,1013428677844287623),(148,8301967182756507205777),(149,131406002446470),(150,56631157776439),(151,1040455773099180166),(152,508963389251969065),(153,544958097450631176),(161,1315075283132653572),(162,1315079681179164676),(163,1315079681447600132),(172,810742502202318980),(176,17613609726801645310645872814238875652),(181,10846928735012546469894),(182,3763527634444456624148),(183,10847144912193109417990),(192,819750800968704134),(193,1035923583082487942),(194,1035927981531652230),(196,2287666511357753573417),(197,26940786663446),(198,270245117451993097),(199,1121523314164293729),(204,1040433780048076967),(207,563000534983155732),(213,8523224521153614774407),(216,8854932610720404930640),(217,53332488593477),(218,3910993502292410744876),(222,17282053276050488806794382342292029444),(225,3837386689776091324457),(227,102266259734690),(234,981897982156013608),(238,1062973768954421416),(261,131957436235919),(265,6789226060324322844692),(269,69521425955105635693084806),(282,68726725238869),(283,57180980633668),(290,9297974255951700525110),(297,837771247731761301),(299,270245118056177705),(301,1130524467044843668),(307,619042261483807790925434208406),(312,51682885427238),(318,1564861),(319,1130525566757953671),(326,124258908332187),(329,4026867729),(330,761165517469425716),(345,3557138452),(346,33539064520742),(351,1024062),(354,120411020517526),(356,16980517039),(357,83018967040070),(364,8389361723),(377,16912982196),(379,136904701436071),(383,103366375415977),(384,136905372786914),(385,8781650081018635673734),(386,6899906536868322492566),(387,1040432131183337622),(391,563017030140862524),(395,80273342496835),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(408,1459212463857246212),(413,116561924366468),(418,468422195505823751),(420,262474421489161483201370275844),(422,12027736550504854511622),(424,9445746396616225120464),(427,140754199961781),(428,126457663250566),(429,126458200121478),(438,127008022798471),(441,114905944981512),(442,192420978090061),(443,1153058959735447774),(444,981897982156128310),(446,986407079945396372),(447,15053020595190753755202),(449,923326993851793540),(451,15973728443),(452,932334193106534532),(454,62129319632937),(455,986377388634980484),(456,119860593524899),(459,468425493705179204),(467,9445872495206566863053),(477,468430992672694351),(479,508966138500735047),(489,136903694672041),(498,68725986926609),(501,62129789796369),(502,9335178463333262827537),(523,981902380739747986),(569,68726724984891),(570,52232909922324),(575,999919528296767638),(577,1013430877135978650),(578,619038331847659695132846284983),(579,77380144857966262831538351),(586,141302344679536),(595,1139533865791914080),(607,138553499295956),(609,9335178533710866424028),(614,8191322758109539254407),(639,138554573168781),(642,1153060609002537147),(648,77379554490089513927573649),(652,436899747094741069),(666,62128917225549),(667,139105000104124),(668,68727664713781),(673,132506654916774),(684,5838921781),(689,1564732),(690,108308875436111),(691,126457663250599),(692,1013431976379195575),(696,1639371844329504812),(697,1639378441399271468),(703,42540184515161070490327968352728064162),(708,1135039063399170220),(712,1648379043718479918),(713,1648378493358686254),(716,1085494518957334694),(723,16778911919),(724,1080995317645164718),(737,77682782190773638266167432),(738,117661570228375),(750,16979255381),(762,1139548160853287132),(767,507957),(787,9335065932723455115348),(788,42540427911500931567403969048862859426),(795,1126024165952250003),(796,32040039506532928642973762),(817,1751936540138848260),(818,53332018872340),(819,1769950938648330244),(820,117661570228358),(821,3691053063),(822,1751958533056086060),(823,1823994134176776196),(824,1842008532686258180),(825,7748447747163028619411),(827,1013402283457036328),(828,37480722203628425615786028),(829,1040432131384615062),(832,3219749),(833,3252517),(835,3350821),(836,3186983),(838,3252519),(839,3285287),(841,3350823),(842,1769972931565568044),(843,132506252443793),(844,1220630),(845,14352044320389790793794),(846,1819512527466643500),(847,1842030525603495980),(850,18610368442077862137924355328336510980),(851,14499618272979467206722),(852,14794766178158820032578),(853,130857119236286),(854,3350847),(855,16711950520),(857,3252549),(858,3318085),(862,14942340130748496445506),(863,445905846972022855),(864,14610298737421724516418),(865,3187055),(866,3285359),(867,80273342496875),(870,756685010740740136),(872,954843394345042004),(873,1134987379439861884),(876,2990405),(878,1080944183911415920),(881,963850593599782998),(882,819735405523927094),(885,1035908187637710950),(886,1008886589873487968),(887,810728206269186100),(888,100067639189659),(889,124259042361493),(890,633900261816956550506476077216),(894,8523224525001905701000),(895,54429382639636),(902,140754199961769),(904,1130507972356915350),(906,140754267414711),(908,4058752127206357917734),(909,1139547611097129129),(911,1117012568181407864),(912,1153054010657570978),(914,116561924366501),(916,1139543211977056432),(918,1139534415213011092),(920,14966202465),(922,69822218352273219801628804),(923,1121500773102297223),(925,1121518367436087446),(927,139104396042430),(932,122609238196278),(938,46733808074805),(944,1153054011731747021),(950,140753462108223),(954,508967238012370989),(955,140754468700333),(961,14831984737),(966,138001058799764),(968,6789226075725002719382),(970,1035926876180766772),(972,262471701406067351385574752260),(974,6510215245),(975,7583809553),(977,130857387352233),(979,1116972980930379896),(981,132506654793897),(986,68727060545581),(993,1564797),(999,712711),(1004,623989487689483388551901577412),(1009,57179973910569),(1011,98410317652004),(1013,752161617890566214),(1017,56631157776466),(1018,5704687638),(1019,855785096552554646),(1020,51682885672982),(1021,563009333223923780),(1022,46733271195701),(1023,46733271162933),(1024,972895731106570438),(1025,3837386676579804168214),(1026,56631157776406),(1027,15053034108739421585474),(1028,1153060609002791125),(1029,1121523313090568342),(1030,5838921748),(1031,7859263343236157448361),(1032,140753462083795),(1033,1153060609606951132),(1034,1153060609002799323),(1035,51682885484599),(1036,34088551882774),(1037,140754468831452),(1038,139103388934313),(1039,450613),(1040,679989),(1041,1139534964834541732),(1042,1035932930072174726),(1043,139104932954332),(1044,8707854093673298853940),(1045,7583793169),(1046,139104932823228),(1047,16980582616),(1048,15503753380),(1049,118761685926038),(1050,7969804170244597121076),(1051,4464621033075656753200),(1052,101167352037526),(1053,101167352135830),(1054,139104396001476),(1055,140754468831420),(1056,7583809583),(1057,139103322210492),(1058,9150598490336890331256),(1059,30240126828564),(1060,626473224678613069076175126576),(1061,1432179319677280302),(1062,1153060609002799292),(1063,828761849051029640),(1064,262470492037476332793191841836),(1065,1085498914319466658),(1066,959367887847833733),(1067,1153060609606778941),(1068,100617260679318),(1069,846777897297813652),(1070,9445872508950931939516),(1071,5131920104067335264631718816268438),(1072,1130525566757953686),(1073,16980582584),(1074,140754199945385),(1075,47834460618772),(1076,950360688727212182),(1077,9335052421375286984858),(1078,116561924366471),(1079,139103322153148),(1080,8389533793),(1081,563003283761954828),(1082,101166009729078),(1083,68725651447861),(1084,140754468790447),(1085,1080962873125732404),(1086,8389042226),(1087,15168315597),(1088,1080988170416955598),(1089,16912982191),(1090,954842291477291049),(1091,32989040255012),(1092,68725651243061),(1093,1139534415481462938),(1094,1017933926738911410),(1095,68723033915428),(1096,68725986787381),(1097,45633759518740),(1098,7584096350),(1099,77380587593312832791683092),(1100,13540387581146570522690),(1101,108308875313222),(1102,434224),(1103,34088551882790),(1104,140754468847838),(1105,7583752239),(1106,17614360195764021198591594200123359236),(1107,139104932864213),(1108,1135039062660972740),(1109,76171182140342292813521032),(1110,636377653089681806139644616873),(1111,1139514621721690274),(1112,114912320618564),(1113,32989308690452),(1114,130300517498933),(1115,549702808171324465044328824902),(1116,77379443278135985015545897),(1117,8389402704),(1118,91812912316438),(1119,9298240001319292731525),(1120,109414628261896),(1121,828762948898160788),(1122,15168209005),(1123,108308070047826),(1124,136904298913976),(1125,139103389196452),(1126,68723637919792),(1127,81919790981188),(1128,15167168549),(1129,130300517498972),(1130,828762948898046100),(1131,1126024165750956215),(1132,495453140528324615),(1133,122601385640006),(1134,1139534965237235890),(1135,544997684701659216),(1136,68726724927508),(1137,6510313489),(1138,7583793193),(1139,1450044),(1140,68725987065941),(1141,62125628530726),(1142,1153054011731607725),(1143,7584096348),(1144,47834460618805),(1145,140754200223957),(1146,8389115957),(1147,138000387637410),(1148,124258572869796),(1149,122601385541654),(1150,8389042224),(1151,68727060471849),(1152,15168282788),(1153,1024048),(1154,62125158744072),(1155,7583637542),(1156,508960088904769544),(1157,62128917102633),(1158,139104932700348),(1159,30240126844950),(1160,68727664943149),(1161,434184),(1162,91816804614185),(1163,1237000),(1164,14026547292),(1165,68725181440053),(1166,1787965337157812228),(1167,50583239548948),(1168,887277853317234773),(1169,1017903684128571477),(1170,47834259308599),(1171,47834460635191),(1172,5839020054),(1173,1237012),(1174,277331515939624790701357154348),(1175,846777897163571333),(1176,846777897297813668),(1177,8389402677),(1178,110620881945345169050697806),(1179,10773281375254831497220),(1180,57179973926953),(1181,68725315903541),(1182,137454927200439),(1183,1080956276055965736),(1184,6641584539998488272936),(1185,32989040254996),(1186,68723168157716),(1187,124258908332179),(1188,68725986992181),(1189,68725986992208),(1190,68727060832341),(1191,508963939007643716),(1192,1783483730447679532),(1193,468430989786751023),(1194,563009333223923732),(1195,57179302821929),(1196,68725651431484),(1197,563000536661000252),(1198,1080956276055875593),(1199,141303955292272),(1200,124258572673188),(1201,8744265654875053228079),(1202,1121499673590669445),(1203,6510256196),(1204,13221240917),(1205,828761849185280148),(1206,696328),(1207,32039670540121858879045636),(1208,696361),(1209,1117016417612955768),(1210,1139548159443697837),(1211,11275468809),(1212,1121500773102297238),(1213,139103388934308),(1214,1139543212379512994),(1215,47834460635158),(1216,18777455063624665444250617059949461508),(1217,9445872508401847091374),(1218,53332153114644),(1219,16980516957),(1220,6510329941),(1221,10847144917140509089798),(1222,14966071388),(1223,8389492828),(1224,5704704053),(1225,137454927175870),(1226,15973703870),(1227,7583735849),(1228,140754468847823),(1229,1080981564084789286),(1230,3556835333),(1231,163845),(1232,4169432579004298559535),(1233,972894631594008597),(1234,1013431976379195542),(1235,47832447205414),(1236,14831853662),(1237,391851654179504150),(1238,5839167543),(1239,124259109470341),(1240,57177826205734),(1241,47833453879334),(1242,8389058613),(1243,67707520536675951590867080),(1244,434217),(1245,990909030103941253),(1246,990910679572709509),(1247,1548336),(1248,136903627808952),(1249,972895731307806868),(1250,4058752127208035762198),(1251,8389320789),(1252,508963937195270152),(1253,139104932503721),(1254,6936804533563708219540),(1255,15503769766),(1256,69823804902881143901438114),(1257,8302007728900404797638),(1258,1013430327178879174),(1259,140754267414718),(1260,8389304402),(1261,8191322751510926254246),(1262,130857387352239),(1263,105015642783906),(1264,1076417492458979366),(1265,77380144799408473029337248),(1266,127008760193063),(1267,3837386685926659637270),(1268,124257968619629),(1269,1153060609606951100),(1270,127008760733831),(1271,130857387475110),(1272,1022420481855627428),(1273,1022418282630906004),(1274,130303671771268),(1275,1013428677844189334),(1276,56630687973398),(1277,1153043562075881634),(1278,1076461478293684399),(1279,819747496996962324),(1280,828762948898250902),(1281,1013428677844287638),(1282,137453853196399),(1283,1017928977191755954),(1284,6789226077374270161046),(1285,1080961229026295973),(1286,77380587359119061139497122),(1287,9335137992517053178016),(1288,14228299911),(1289,9335174018562809831586),(1290,9335065929974743187604),(1291,15973802182),(1292,138550679412790),(1293,9445818455308029493410),(1294,138553900974141),(1295,138004548583588),(1296,9445872506202152796324),(1297,9335137990865302495394),(1298,508963939007627272),(1299,968389381894357087),(1300,2150190453584585897409895756611588),(1301,140754468716734),(1302,1787965339640979460),(1303,123314603042287727034376258),(1304,65541),(1305,3837206524347902402568),(1306,140754266480735),(1307,62129588469808),(1308,7584096341),(1309,116010759012502),(1310,968371786755506323),(1311,5132046384833039917103665514881186),(1312,4161200147),(1313,53332421550148),(1314,140754468659390),(1315,1117015317564457080),(1316,391851654649405462),(1317,77380587498728999716487330),(1318,13221855373),(1319,3837386691973973729321),(1320,1139543211977179324),(1321,138553499295951),(1322,8117540287063797440645),(1323,222655533981702),(1324,247725470047715335),(1325,140754468593854),(1326,1153060607996166317),(1327,8389533741),(1328,62129588469840),(1329,335894),(1330,16912310332),(1331,8389484636),(1332,563003834994483255),(1333,1117010915222388856),(1334,72241841135667322746634374),(1335,1220616),(1336,9150431836806961070117),(1337,1139543211305771170),(1338,139104396099806),(1339,140754468716727),(1340,139104395968702),(1341,1139542110049312935),(1342,9298127387684947132540),(1343,30239858483222),(1344,68725181653069),(1345,8389361709),(1346,727940178971584252433408524311),(1347,88255421988844984502124548),(1348,468430992672809039),(1349,1153054011261845680),(1350,57177356419108),(1351,262470492037476332790708486148),(1352,990910129817288852),(1353,468427692862652424),(1354,108312969494662),(1355,335892),(1356,57181114761233),(1357,3691323399),(1358,468396903785209861),(1359,76171551124778208997392574),(1360,1153052361591742654),(1361,990910129816895557),(1362,76170185763930494244798588),(1363,968378385771675814),(1364,130856783429755),(1365,76170591758970140204089492),(1366,139104395993295),(1367,9335169515514951745656),(1368,139104395952316),(1369,123314344747336099095494722),(1370,1819512527466668073),(1371,1085494518957400239),(1372,981902380337037398),(1373,633901773896662835424132448418),(1374,999917329072046230),(1375,68725584339012),(1376,3837386668332527419400),(1377,7674638251220450508936),(1378,999917878961684551),(1379,100616454447124),(1380,16980517084),(1381,72846488535437772357705890),(1382,68010268698602297288294545),(1383,126455112474729),(1384,8389402718),(1385,8389304373),(1386,8389607516),(1387,8389607521),(1388,1576312102623821902),(1389,1121517267924459668),(1390,118209849516213),(1391,139104932954300),(1392,1080987069898653895),(1393,103366442524835),(1394,468430988847120391),(1395,999917328869679127),(1396,9297978721614351212598),(1397,8855450587906115731568),(1398,7859209291242790887558),(1399,139104194666718),(1400,8523413684433464918150),(1401,14966071376),(1402,9445858997602965242062),(1403,9445872508401847353550),(1404,69823657410009289765077124),(1405,9445818464105330393233),(1406,1153060609002741965),(1407,140754267545775),(1408,16712081624),(1409,110620808023233943598080039),(1410,131956831232041),(1411,57181114851396),(1412,1819516378978697277),(1413,1135039063399170237),(1414,77379443638467942919012514),(1415,119989097627488584571437060),(1416,468430992672825423),(1417,569510151105249558723380183174),(1418,56628540227631),(1419,17614360195764928077450771906454241284),(1420,5436383252),(1421,508967238012370985),(1422,7674638256168252850309),(1423,4026900497),(1424,55617340012340872215863458),(1425,120411020517574),(1426,1085498367181308087),(1427,136905171460322),(1428,68727664902197),(1429,131404995559591),(1430,69521204589670402033369222),(1431,62129319985231),(1432,9445818463005818855569),(1433,132506319233197),(1434,131952670613609),(1435,1121527164602957921),(1436,15839584420),(1437,16712081592),(1438,15839584452),(1439,15503753325),(1440,824251100920053800),(1441,972895731307823254),(1442,7859128219301800099880),(1443,127006882062471),(1444,139104932995256),(1445,1139547611097366716),(1446,69520245219352135872135336),(1447,855785096552300583),(1448,136905171460193),(1449,1008927827197329615),(1450,468430991934488584),(1451,77380587633858430155210914),(1452,9445872506202488479932),(1453,68725987041367),(1454,68727060832333),(1455,619027450555899340452879679642),(1456,5839020087),(1457,46734747664437),(1458,5704802357),(1459,16175128739),(1460,1648379043718479911),(1461,137454457340082),(1462,990910679573217413),(1463,696342),(1464,1237077),(1465,1153054010859184318),(1466,999919528296767623),(1467,65592084914379326806704292),(1468,68725986992195),(1469,434198),(1470,101717040758837),(1471,14831853648),(1472,1139534415213011140),(1473,139104060448988),(1474,136904700715105),(1475,6308945987),(1476,1153054010657718447),(1477,77682819084261787967070377),(1478,1153060609606950973),(1479,139104060448981),(1480,136905372655829),(1481,66528037576771),(1482,1035927981732978822),(1483,68723033800724),(1484,1157564207623544996),(1485,121510263562405),(1486,140754468716604),(1487,508967238012510249),(1488,8302034753247350751377),(1489,5704687666),(1490,544974042382540808),(1491,8120721449),(1492,1067452079008948356),(1493,119859250946183),(1494,544996034964373574),(1495,846777347407683732),(1496,9445872512798148714616),(1497,140753462108350),(1498,140753663287486),(1499,1017932827092877461),(1500,9445872513900143550557),(1501,423386197419933718),(1502,981901280825409620),(1503,163857),(1504,972895731106570390),(1505,5839044627),(1506,6912925715),(1507,139104932839614),(1508,1040453574143393927),(1509,140754200305877),(1510,999917878962176135),(1511,8302007727800557535380),(1512,16711950552),(1513,999917878962151559),(1514,32039855016569794759639046),(1515,136905372737752),(1516,1121518367436087431),(1517,136905372737751),(1518,139104396001444),(1519,8744680027829260558468),(1520,1017930077709828228),(1521,1062973768954380456),(1522,1062973769558466741),(1523,12080816263),(1524,180241),(1525,47832917008437),(1526,1062976518337495208),(1527,5838921736),(1528,1062973769558425768),(1529,9335174030110164943016),(1530,1842018981268070406),(1531,127006882062505),(1532,4612235519711314026566),(1533,563003285440069692),(1534,131956831363177),(1535,9445872507299181199522),(1536,9224444015624163000482),(1537,9298240001319225622660),(1538,779215655408902277),(1539,1237033),(1540,1122324),(1541,495453140528414807),(1542,950360688592978068),(1543,119861063303365),(1544,954875284410507429),(1545,139103389237426),(1546,9445872508950931742893),(1547,54432000286740),(1548,139103388999853),(1549,10846928735012546469897),(1550,51682885648403),(1551,32040076422541273222185026),(1552,120410953269398),(1553,47832447107091),(1554,1315079681783144452),(1555,1747425245675167748),(1556,1157556511042060466),(1557,137454457438383),(1558,139104932970718),(1559,1013428127752831126),(1560,1139537714419056847),(1561,2515298598550982996049172416266306),(1562,68727664771117),(1563,16980385975),(1564,1022438075987951764),(1565,6510329933),(1566,139104932995288),(1567,252559716987521837668862312452),(1568,262463237744553761983627837444),(1569,468430992672342023),(1570,163426221028544491710826299398),(1571,262460819745340580137078677510),(1572,1004415980292964404),(1573,508967238012510256),(1574,1008926177124515936),(1575,837764099563724943),(1576,1819512527600934953),(1577,4058752127205888016406),(1578,4058752127205888040982),(1579,999917878961954963),(1580,12685050031),(1581,1639378441399271485),(1582,1040455773166289031),(1583,1040455773166313607),(1584,119687567288493311217205314),(1585,139104932520117),(1586,16912310364),(1587,47832446976007),(1588,1071983720075411495),(1589,563003285440184340),(1590,130857387704455),(1591,463904850171043881),(1592,4464575966839121977352),(1593,1062966073983533188),(1594,743151116342337544),(1595,46732801130504),(1596,9335047913926496157736),(1597,9187514498681872752846),(1598,855784546662424726),(1599,309519165997544756919495245870),(1600,463918594066391081),(1601,468430991934488644),(1602,57177826205732),(1603,423386199232012307),(1604,2150170653798360943369593620054020),(1605,47833453936695),(1606,2287666511357753499685),(1607,9187491977934352736390),(1608,1139534415213011077),(1609,1116994424695840936),(1610,468430991934283783),(1611,563003285440069685),(1612,279808000370424893023302664236),(1613,126457663250575),(1614,262463237744594295481530769412),(1615,3691151379),(1616,68723436593188),(1617,53332018856013),(1618,8302025743299115614368),(1619,33853944816841031409844268),(1620,212945636025596127444004290564),(1621,57181114834952),(1622,68726725271643),(1623,2271793298505211346592742542278665),(1624,123315045795675641727402050),(1625,1842020080779714564),(1626,68726724976693),(1627,47832446869511),(1628,7584096333),(1629,468430992672546863),(1630,860289795288826018),(1631,508963938873499696),(1632,139103322226878),(1633,1139537711398051893),(1634,727940178934492589958258294790),(1635,1747420847360221188),(1636,8389492795),(1637,1153060609002799300),(1638,8389484597),(1639,1139547609822044322),(1640,810716109090504756),(1641,901257829469624507428321722412),(1642,66528037658665),(1643,1040455772025577607),(1644,468400752277233669),(1645,468418896635412488),(1646,122105344938054601393897476),(1647,1139534963693428900),(1648,16175128774),(1649,9335070436322008604836),(1650,990890882390425652),(1651,9445872498505570713654),(1652,136904701657263),(1653,139104395968695),(1654,127007888580741),(1655,104465954168995),(1656,8523220019203456442530),(1657,16175128742),(1658,139104396042415),(1659,8818012098223959105577),(1660,91266982174822),(1661,1139537714419056815),(1662,810739199908823092),(1663,9335070422577039343748),(1664,508966138500743209),(1665,10939662438),(1666,906206264896267624863316426793),(1667,981897982156111924),(1668,32040076422541273087926338),(1669,1819512527802261548),(1670,1017930077240066180),(1671,1135026966690889852),(1672,1035947774888738918),(1673,132506319167657),(1674,132504305901737),(1675,140753663410351),(1676,8389115963),(1677,12819202210),(1678,1153060607727411362),(1679,67623992074276),(1680,463924093772226582),(1681,1819512527668027438),(1682,1135006070466060309),(1683,1040455772025315463),(1684,224306815295565),(1685,139104395755684),(1686,139104396042404),(1687,1153060607928737954),(1688,1080962874132307989),(1689,140752388079727),(1690,1085469776657326242),(1691,127006747828393),(1692,101167352135703),(1693,32040076422542922489626690),(1694,815249950523097250),(1695,16712081639),(1696,72846304045459243500118178),(1697,76473819441644812828483746),(1698,9335065932723052249140),(1699,16979878000),(1700,9298167887641705095221),(1701,75566719199019676841803926),(1702,8523413693229625057414),(1703,1135007169977688117),(1704,837766848812695697),(1705,75566387103578757971460242),(1706,1135007721545826428),(1707,1076417492459208791),(1708,77380144799410672119685280),(1709,103909553528885),(1710,8523413693229625057431),(1711,8523413677835724071074),(1712,9150661540731674001528),(1713,262463237929061735117369688068),(1714,270245116042616837),(1715,72846303851796762539081878),(1716,8855247895680609230900),(1717,127005875380399),(1718,140754468577468),(1719,1139503075641204841),(1720,105015038804130),(1721,9445872508952139767981),(1722,9335137995813037711414),(1723,1153058406019793064),(1724,140754468397151),(1725,222108462850094),(1726,9445872508400102203504),(1727,1004415980292866088),(1728,140754267414591),(1729,72241841135667322746634373),(1730,1121523308392357929),(1731,860244157368016937),(1732,2150158270771006118239079124811820),(1733,5704687657),(1734,105016045502636),(1735,62127776235561),(1736,15503646895),(1737,1139537714419040418),(1738,16711999695),(1739,1080956277666685031),(1740,8855446054064213532768),(1741,116562259910788),(1742,9445818462998369108028),(1743,1022421581367271574),(1744,1035926878462746676),(1745,1080963974248079414),(1746,1080962874736451636),(1747,1017934476562047109),(1748,1139537714418983074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610896,get4 s2610896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c436f88071269 0xca420083450cce 0x11ac26484390866 0x15441f388ef112a) (w 0x30fa1a2c4ef0876 0x3fc14382fd196e 0x24d62768c2c900f 0x14a41a24dab8b42)) (q (w 0x30c05e875f0176 0x1c4c6d48767012a 0x1dbc3b885dd0ec6 0x1d9c3b787831986) (w 0x17743b187131b52 0x12e468340959986 0x2d5c27284ed068b 0x193c39f837715fe))) (q (q (w 0x1d8c04a86010e26 0x341a04accc30bba 0x1ddc4fd84e50b02 0x2bfe389860d1052) (w 0x2bfc1a2c4b10689 0x19342f68dab10f2 0x17746618763012a 0x2bfe2048442812b)) (q (w 0x1bda643c40b190d 0x29626d5c2210446 0x103c21840e781ce 0x2fb62ba8bec94b3) (w 0x1f726d6c5d70881 0x1bc3844cf599ea 0x36c620785ea9b5f 0x36ce09c813b0722)))) (q (q (q (w 0xf142be81df0b95 0x24d62cd89349b6b 0x2d5a6dbc0d5086d 0x147a6dcc601061a) (w 0x180c6074dbb8852 0x303a665c8131996 0x2cf42cb8429102a 0x205661e857516a2)) (q (w 0x22826c3cd870f95 0x2ffe2cd8bff1b6a 0x2b226dac4d106ed 0x13b468b4dbd896a) (w 0x12c425c8c4c9b7f 0x34d404381c69b83 0x15d42ef8605103a 0x351c4098ccb010f))) (q (q (w 0x32043ed4dc3896a 0x58c1a189b29903 0x371e1508a0c9b8b 0x322c4e282f91a65) (w 0x3526e4c0e31a67 0x177c5f24dcb814e 0x204c5a4884d17e6 0xe441924be58aea)) (q (w 0x1d5c2a4875097e7 0x136c6184dcd960a 0x305660a8a4a9863 0x38c6e4c8fb1b91) (w 0x2ed46df8d709b9f 0x6dc115802c9ae3 0x31466bd8c509ba3 0xc4a6e9c3df0f39))))) (q (q (q (q (w 0x314662882fd041e 0x18045da8dbf1575 0x26c0f3802c9577 0x37560ad8710805b) (w 0x10da4abc34312ad 0x191a137ca2104de 0xc4427a82f9098a 0x2b242458621059e)) (q (w 0x2aea310c575107e 0x361c5da4a218e56 0x1df4510876717da 0x129c41f8dc117fe) (w 0x1d3c39585750b56 0x8ac0e344a78c42 0x214417d87448457 0x1d5c10e83e314ee))) (q (q (w 0x18860f987470ea6 0x338a510c1fb0b71 0x3c6078019064e 0x2aee25c84b1002a) (w 0x1dba5ffc5590f09 0x2b8c3894ce3912a 0x35f66be87849b0f 0x38c5dd818b0629)) (q (w 0x1d5c40d85811afa 0x62e4d484a7059e 0x206e3b780951901 0x1f6c2c58d9718a9) (w 0x22bc18688790c92 0x35e43c280e31036 0x1d5c39c818b098a 0x87458b418b894e)))) (q (q (q (w 0x32405f82fd05f6 0x8ec5f58751062a 0x1d1c3a1809501f6 0x214243cc0e30ea6) (w 0x87431082fb0f3a 0x22bc0f783150622 0x131c53b874510f2 0x1d4c44a84c50992)) (q (w 0xb3c25387470e1e 0x62c16788e50316 0x1e1468e881a8317 0x1ce427a84c51af2) (w 0x1804317848b0eae 0x18ba310c4a70316 0x18840c586010f06 0x188611089be8317))) (q (q (w 0x62c3a784a70fa2 0x16e42c589988f3b 0x1f446cc874f0442 0x370441f856b094e) (w 0x62c3ce86010c5e 0xc4410e8d0a8317 0x258c31844a7862a 0xc5418982cf1af6)) (q (w 0x40400f81108f3b 0xf8c42441118186 0xc543ce82cf0d7a 0x454088807a9037) (w 0x19c518407b8572 0x258e66a87e090f3 0xc52044c0891ba1 0x206a4ccc2e1042e)))))) (q (q (q (q (q (w 0xcc240dc48b0922 0xf9c484836b00d6 0x164c0d786789353 0x1b7c4d483431a0a) (w 0x157434d86a70d62 0x6be5d383e71866 0x13d24d4c6630d61 0x2882518c4c70922)) (q (w 0xb4c34f86798cf2 0x28bc1ee831305c2 0x30ec27b822111ca 0xb8433c8d7a9443) (w 0xf6443c87988cf3 0x193c5c387570fc2 0x62c61d84f71462 0x32cc07f4bbb89de))) (q (q (w 0x2fae039887906fe 0x1e843ab87e11ba6 0x2eec2648a310c9e 0x2a3a5ddc4ef0316) (w 0x3ec07f8447008a 0xc4415c81111966 0x85410e8d7b10a2 0x1d4c51786bd0f3a)) (q (w 0x122c5c38cb91462 0x1e7627b83dd09ea 0x2e1c3ce89631441 0x1e762d58a310c1a) (w 0x24f46bd84a70e89 0x30cc40d858b042a 0x1af4300860d09f2 0x206e65c87470ea6)))) (q (q (q (w 0x35ec428807b0621 0x19d435e8215043a 0xc4a03dccb90d36 0x13c403d83150cf2) (w 0x1d1c3a986bd1036 0x18041f68cb90c1a 0x1e7426481af098a 0x28c45dd8cb90c02)) (q (w 0x62a0d7c5dd0c1a 0x2cd427786758c9e 0x124451741af835e 0xdfa33cc4f709ea) (w 0x1cfc3eb479d87be 0x129c4518d7a9037 0x3945874a218d7a 0x156c2ae81b081cb))) (q (q (w 0x2c3e6bd84a68363 0x27ac24582cf1b39 0x15d43008ac90c9e 0x32066dc86489777) (w 0xdc41b580250661 0x33543598c6099ab 0x341627c836b0736 0x347635e8d23094d)) (q (w 0x50a6beccb91441 0xd0c6e74d97804e 0x32405f86709b33 0x13dc1b084469b3b) (w 0x2f448e8dd318c2 0x2eec3f04db98042 0xc07f8db91b83 0x38c07d80ff196e))))) (q (q (q (q (w 0xf9c5304dd184f6 0x3fc65b8dd11b72 0x9ec00180e301f6 0xbbc59088ae9ba3) (w 0xbfc590c2470542 0xf9c1a18d049baf 0x175c21e852c9a0b 0x8540fb83129bb3)) (q (w 0x20843f94ddb82d6 0x111c0228db89043 0x1165c380ff01f6 0x122c4108ac919c5) (w 0x1ab4425482189ea 0x19e410a831104b2 0x1f6c44e82dd018a 0x13d42458b871592))) (q (q (w 0x25441087690fae 0x8c37f8a848d5b 0x3ec080843f1966 0x31841bf868d018a) (w 0x32e437fc4c70992 0x61c25086fe9043 0x1bfe3568dd1035e 0x38404980230d49)) (q (w 0xacc0f982b7047e 0x97c12c80fb0202 0x227416e80c50622 0x37645b485308127) (w 0x1bfc04984f88d4b 0x1f82049c1af030e 0x1e8237fc78119d6 0x1bfc049800319d6)))) (q (q (q (w 0x208435684c51ba2 0x6bc0c38dd10d5a 0x15742af8c0a8127 0x180450240938126) (w 0xc18f830b0a5a 0x32e461946ff8636 0x16e2410c4c70992 0x1b5403d831518b6)) (q (w 0x208427883e30d36 0x193c2c5876f07da 0xc2c53b86010c96 0x1bfc049875d0ed6) (w 0x13242628dd10c1a 0x962049c6ad098e 0x32e410e82151b12 0xf8e2dd82dd018a))) (q (q (w 0xf8c278807b1139 0x193c2c587db07da 0xc2c53b86010c96 0x1dfc3eb87690f2e) (w 0x131426484c70126 0x1ee6e880950d5a 0x2eec3c2830b18f9 0x374403d804501b2)) (q (w 0x2c845584045835e 0x11439987810fc2 0x37440d784f50916 0x1e12022c89500f6) (w 0x17743c08bbb1a0a 0x33ba049cdd1008a 0xb3c590831105f2 0x24ac3c843e38542))))))) (q (q (q (q (q (q (w 0x24c457180bb0292 0xa8412383e3175e 0x6bc03d809307c7 0x2e1c26286fe8127) (w 0x32e444c40938126 0x18c42b585b70b26 0x23bc424848b042a 0x131c264878107ce)) (q (w 0x30ac4578d750f0a 0x1ec38b8601098a 0x374402280930efe 0x1160d7807b07c6) (w 0xc743cb82cb0cf5 0x24c022831b0006 0x13d2022c1af00f6 0x152c022407b930e))) (q (q (w 0x32405f88068127 0x38c11d816d1032 0x24c001877f0ed2 0x24e0d78187012a) (w 0x18a42cd83c51141 0x351c56489eb1576 0x193c30085ab02a2 0xc6e04981af0597)) (q (w 0x17aa278cbfd0089 0x357c1768249101e 0x154439c86298c02 0x13c469b851b1832) (w 0x24c18d8045035e 0x24e0628ac6808b 0x179c6cf819b053d 0x198c3cd866c8637)))) (q (q (q (w 0x8fc07081430cfe 0xacc12f81f3047a 0xc54188825901f6 0x40234dc2dd018a) (w 0x31434d86ad9aca 0x2eec278469b85ba 0x16433d809489e3 0x1e8c5fb83cd0cd2)) (q (w 0x10ec0d7804509e2 0x6be5078c0e808b 0x2a5a278cdbd0ce9 0x188c29346758176) (w 0x65c194813d0872 0x1cc33a895708d6 0x62c3a787d10442 0x2cd4022843b0f96))) (q (q (w 0x19da0c5c5ed09e2 0x19de1a1860d1b9e 0x1ada33dc58b0ed9 0x21e407f83311966) (w 0x255c49c83950dff 0xd0c33b8ba700e6 0x62c2788b350bba 0x210a33bc18b0ca2)) (q (w 0x1e6e11084b5137e 0x1f6a403ca571af5 0x62c33b87510f36 0x176465d418b89e2) (w 0x19de61b871689e3 0x2c3a205c40b1839 0x6f2407c0fb14ae 0x370a0dec343178a))))) (q (q (q (q (w 0x35cc6c648218b56 0xa04299484b8b36 0x19744104899938a 0x22760c3869a9043) (w 0x32544d98167101d 0x1143e6879301c6 0x1f446eb877d0686 0x22743b3872b0596)) (q (w 0x2baa165c54b008a 0x1944673858109b6 0x306a4c3c4b5171e 0xf8436583710d1e) (w 0x10242988c1f0996 0xd0c40289f90bae 0xcb4034836e8d1f 0x227644e818a865b))) (q (q (w 0x307c364832d0ccd 0x10242ae83c10996 0x249400189c5088e 0xd0c13d80e3192a) (w 0x1634347432d978a 0x271418e855d0b1e 0x267a18ec34313f2 0x1a2c348866714ae)) (q (w 0x217a347cddb0997 0xb3c18882f90cee 0x320233bc2ff0542 0x1a3c32884df13c2) (w 0x38433b80030e2e 0x261c668831d01b2 0x18341a18bc5065a 0x208425a8187008a)))) (q (q (q (w 0x2ff40c5889d0596 0xb2e0c582cb1042 0x38c33bcc67101d 0x371c457877f03de) (w 0x1944421889d0ed2 0x12d439787d70f2e 0x1143e588210fb6 0x32120c5c2cb0316)) (q (w 0x19ba165c13d0442 0x1a74347ca57133e 0x18963128bf08d23 0x29c2364c0950315) (w 0x132c1838cc5115e 0x3fc05e80d901c2 0x155c29485ed152e 0x2fbc3be824700e6))) (q (q (w 0x1cac3c9818b00e6 0x19d4022874f0d92 0x34da42fc0450e9e 0x217c40e86c90c52) (w 0x62c28d80450e56 0x1146d4818a808b 0x217e05d880c8c53 0x33143428c250629)) (q (w 0x9dc265868f059e 0x2ec05e80e101c6 0x1cc54b887901fe 0x4d438e8d6f0e1e) (w 0x95429486290272 0x36ca44ec18b0d92 0x208c31486011862 0x2274364851b02a2)))))) (q (q (q (q (q (w 0x1a82022c18b008a 0x16a20c5c2250cda 0x1174103853b079a 0x191c32485e10e22) (w 0x1b262a887e08c53 0x22763f482e514c9 0x6c240dc30b1036 0x206c0d8c7e107ce)) (q (w 0x1eac2ab87529037 0x2bbc44e46c98d92 0x227626b87d70b2a 0x5444c3c2a10349) (w 0x20744ef8a2a933f 0x1dac59487e90ca2 0x1ccc2ad851b133e 0x267e0bb84d70ac2))) (q (q (w 0x206c3e6889d12c5 0x1f8240dc7810f82 0x193432987e911fe 0xc046c287e0913b) (w 0x23fe15287530a36 0x27043f489490f65 0x1f3447f89c190c6 0x25e247fc78100ba)) (q (w 0x2d4431e8c29089a 0x1f3428d85f70be6 0x1dac12382a31192 0x23fe3e0878111fe) (w 0xf9c106899f0f99 0x5dc67c8a61146e 0x1f94364881b0ea6 0x1e043e087d711fe)))) (q (q (q (w 0xcf40ad89da8d93 0x157c2ae852d0a5e 0x1f5e26b854b0f02 0x1f0440dc0f50f01) (w 0x2b5c17787e891ff 0x1ccc50481551262 0x2ca43f449798ac2 0x37024cfc5610ab6)) (q (w 0x56c04949e18a8e 0x1dac4cf89e10a5e 0x23fc2af855d12f2 0x1b243eb87cd0f02) (w 0x2b743b547d78f82 0x1f9446487cd1382 0x1f5e3e087810fae 0x22746c588f30f65))) (q (q (w 0xa9415187530ed6 0x1fa42518c64913b 0x2ac44b187529193 0xb743b548ff8542) (w 0x1f943c0848b11fe 0x14dc3f048ff859e 0xb3c30088ff11de 0x1e043e0889d1192)) (q (w 0x23427a48ff8fae 0x6c43278a79098a 0x152c47f831105f2 0x22743f288c90c02) (w 0x1f5c36487810f82 0x5400786c6811b 0x315c23f8b57096e 0x135c51586010e66))))) (q (q (q (q (w 0x56c51d8c2e913b 0x152c296852f067a 0x157c2ae84630fca 0x2272464c7cd0f02) (w 0x194451583cd0612 0xc264fb84d715de 0x1f943a9854d0a59 0x157c2ae82a30542)) (q (w 0x2274594876a913b 0x27dc19e83090fd2 0x1f342b0855b1192 0x117c22a43098f02) (w 0x206c1844561881a 0x1b243e087d7011a 0xc2632d85f0811b 0x1172364c597142d))) (q (q (w 0x303c21847d786b2 0x157c2ae8bac9037 0x1174206846c8abf 0x224c20e489d88b6) (w 0x205632c88149127 0x1fba0b0c15d02c1 0x2b32464c7d50cbe 0xe742b848ff89ba)) (q (w 0xeec1dc8dac92c7 0x14f402d818092f3 0x194457b49c18a7e 0xe2c2fa83fe93c3) (w 0x49c2858603070a 0xdc21ffc4af0a1e 0x32a24fbc0ff15ce 0x96402080690476)))) (q (q (q (w 0x1a6a502c0fb0202 0x63608082dd031a 0x2e72504c0c51409 0x215e257860310ae) (w 0x28de09c813b0bd5 0x1d9251dc05b053d 0x1b42530c7630bba 0x215a538c0450bba)) (q (w 0x35450a44d389a6 0x215e206845f1922 0x2ef2558c9770201 0xd6255dcab90bba) (w 0x320a563c3c3002a 0x11441ad4acd8a92 0x16841a7853c86b7 0x3fc01080fa95c7))) (q (q (w 0x5a41a589b28043 0x2a0c16c89508697 0xa7c0ce829895d7 0x3302590c9df01ea) (w 0x11c431c4b6989ae 0x2e3e3008630970f 0x2e76670805b19e5 0x2d212bc2e704ad)) (q (w 0x944b74bad8bd2 0x404210841d0082 0x29fc189496f81f6 0x9040218c40975f) (w 0xa14144802101fe 0x1152120ca41175e 0x2da25dec323064a 0x17743bc4bf185f2)))))))) (q (q (q (q (q (q (q (w 0x1b6c2b94c1b8ef6 0x17ec63f45738d3e 0x28d42234c1d8bfa 0x19541ab49c5938a) (w 0x36405d88d4946b 0x1bf2619c0ff0202 0xcc45546fd854a 0x175445a85269157)) (q (w 0xb7c12f8259027a 0x177402287ae916b 0x4dc09d85409883 0x139c2708d0698af) (w 0x1d940228a6098b7 0x319e326898298cb 0x4ba63ec40d146d 0x320609d81370026))) (q (q (w 0x33521cbc39b072d 0x180463e439b8b6a 0x320e26b8aee98fb 0x1862654c6071b65) (w 0x4d42904cbb8916 0x33162b58cc18276 0xeee1dd834106d5 0x149229bc6010a6d)) (q (w 0x338e09d81350aea 0x339e0b483470a65 0x19242f0859b0fad 0xf0c1ac4cf98c8e) (w 0x35964ac841c9a0b 0x240609d81351201 0x30b46b7c5210b12 0x35ce09d81350372)))) (q (q (q (w 0x35d609d813513d1 0x192433086010c95 0xbe4262858b1b13 0x367c66285b69b3f) (w 0x22541f384ef0b56 0x5c00687a70aa2 0x1af46bd4cc58026 0x35d26cfc7330e3a)) (q (w 0xf0411b85b70652 0x12846cf4d7587ce 0x11c418982151aea 0x1544188889511de) (w 0x32044fc86ea9aeb 0x28dc372840101c6 0x10ec300864d14ee 0x1314009800d002e))) (q (q (w 0x367e09a852294ef 0x2bdc1c0833b0276 0x13142d5864d18fa 0x35d439e8a770dc6) (w 0x36b6009800d002e 0x1804417844b146d 0x29dc3718dad18ae 0x1cf4009800d002e)) (q (w 0x112e1f384f71aea 0x1d0253bcdc50d99 0x35ba225c44b10e2 0x6e42d584eb178e) (w 0x331417c813b026a 0x1cbe3978c810896 0xa8c1538a770dc9 0x29de009800d002e))))) (q (q (q (q (w 0x29dc6bac2f51b0d 0x29de0e281b90e26 0x38c5ad8d211a39 0x2d74399871d05fa) (w 0x3314633874114ee 0x14a42d5844b05f2 0x33ba53bc1bf0e5e 0x1c3c53b86e5054a)) (q (w 0x3400b83431216 0x112c66282f90026 0xf346b94a778e5e 0x10342758c7b08aa) (w 0x1d044a486d108c2 0x3453b86e318ce 0xbe46628013002e 0x1cbc29485ab0896))) (q (q (w 0xa9c6ba4a77837e 0xbe463381c50372 0x6fc39785290b56 0x112c6628a770e26) (w 0x1cc1108a32837f 0x1cbc2a481bf0d9a 0x112c0098017001a 0x1b941518cee837f)) (q (w 0x331453b8713037e 0x3400b844b05f2 0x6e46b741bf8026 0x32a2225c13b026a) (w 0x1fea397c38b070a 0x21d2195c32b0ada 0x3400b86e50542 0x135c4d247fb8026)))) (q (q (q (w 0x112e2d5844a90eb 0x28ce0df872b114e 0x1b8c53bc4630be1 0x196c51987230bba) (w 0x3422581bf0e56 0xc42225c0170026 0x2d761678a3397e2 0x36c3378b090621)) (q (w 0x1b94020806917e2 0x3ec38782a10202 0x1b8c399871d152e 0x3422587a714e2) (w 0x6fc3958013002e 0x4e46c382770176 0x1b8c5ae8255026a 0x1e9c0df872b14e2))) (q (q (w 0x3400b80130896 0x1cce0638d648e3b 0x6e40e2871d05e9 0x8843fd870e9613) (w 0x3ec18a80d901c6 0x4e413b80bb05ca 0x1c743a08b09026a 0x4e405d82768ff7)) (q (w 0x3645014b5d826a 0x1cac22f840d01f6 0x1b8c5848b5d037e 0x3400b80130ff6) (w 0x1fee2548d64837f 0xb945ae81bf0e46 0x6fe38e87411612 0x4e438ec0f510b1)))))) (q (q (q (q (q (w 0x26d43724b09826e 0x5c0098a710e82 0x4dc0494b5d801a 0x1e9c0df86ef16ba) (w 0x4c00b800d0896 0x250c58486e48897 0x2c26009800d002e 0x1bbc39180cd05ba)) (q (w 0x3422586e3037e 0x2c225aec013002e 0x31f43a082df018a 0x1bbc22586e316ba) (w 0x5c0068013037e 0x112e06f8818837f 0x1b42584c4eb08b9 0x30bc2b080d916de))) (q (q (w 0x6fc192832309ae 0x1bbc1f186e496bb 0xc5c36387f50482 0xf8c06c8b0887c7) (w 0x1b3410e83250646 0xf8e0df83130442 0x3ec44a80d9144d 0xc8c1908a910176)) (q (w 0x289e3c181bf064a 0xe0c1c48b5d189a 0x1b445f8c1bf071e 0x193447943e387c6) (w 0xc8c398845c9953 0x2d7462681bf064a 0x6fc1c783830712 0xf8c47a86d2998b)))) (q (q (q (w 0x88417f86cc99df 0x1bbc1888313059e 0x32b45174cef99de 0x128c27a84f90b6a) (w 0x87418882d50d3e 0xc5c36388a30626 0x2d746268cef0dca 0x6fc1c783830712)) (q (w 0x31321f1c3e30da6 0xe0c1c48b5d10e2 0x1baa677c1bf071e 0x7644e885b90a8e) (w 0x1a7425381c9043a 0x56c02180c10cde 0xa1c01080fb01fe 0xc8c18b86c7064e))) (q (q (w 0x289c3684317837e 0x8e4124858b062e 0x2f1c2f5864b0f4e 0x36467786d30c02) (w 0xbf417d84eb08ba 0x31341928323064e 0xe3c1c1838916ba 0xc5e1f182f9037e)) (q (w 0xc5c37280f51989 0xf8e1238c12862f 0x1bbc5f887f50da1 0xc8c58480d9062e) (w 0x19ba18bc1bf064a 0x10d2363c0c10196 0x118421a49d188be 0xc9c2d588a8944f))))) (q (q (q (q (w 0x117c2184b098642 0x331669b86cc97e3 0x1baa362c6c50d95 0xc842a48555198a) (w 0x8e44d346cb837e 0x17cc372815b1852 0xc9c39a812f0a7a 0x2ae415383250646)) (q (w 0xe3c1c18389062e 0xe0c5844735837e 0x131457a49a7837e 0x269c40286010c9a) (w 0x1cd437585ab01c6 0xe0c1c483171572 0x1b4a39ac1bf071e 0xc9c60989a790e2))) (q (q (w 0x1b9412381bf064a 0x11941e94b098e6a 0x1cd43728b09189a 0xc5c55c82950da2) (w 0x6fc1c783830712 0x27239ac6cb04aa 0x3714372809d8546 0xa8c2fb4b098d9a)) (q (w 0x119458486eb15e2 0x2ae439a8323064e 0xe3c1c18389062e 0xc9c5784b09837e) (w 0x6fc39a8323198b 0x33bc1f189a699df 0x2c246268325064e 0x6fc1c783830712)))) (q (q (q (w 0x269c5aa86ea934f 0x1cc5848c4d07ce 0xe0c1c483171572 0x1b3436581bf071e) (w 0x4c455c49a78e6a 0xe3c1c18389062e 0x137c5864b09837e 0x35c4b54b0d848e)) (q (w 0x2c246268655161a 0x269c39a86cd0dd6 0xa8c1c48383071e 0x16da06bc1bf048e) (w 0x31324b5c3e7170a 0x35c59f896b146a 0xe0c1c786cb0642 0x33bc06bc1bf0712))) (q (q (w 0x1b2c6e286ea8d97 0x1cd436680d70dca 0xe0c1c483171572 0x22a206bc1bf071e) (w 0xc8419385ab0c1a 0x1b92365c1bf0706 0x1bbc43182a50ab2 0x2ae406b86cb0da6)) (q (w 0xe3c1c18389062e 0x33fc3694735837e 0xc9c06b87350d96 0x1f6206bc1bf0642) (w 0x1b44192832108d6 0x2ae45388551000e 0xe3c1c18389062e 0x1b2e06b87a7037e))))))) (q (q (q (q (q (q (w 0x1cd624582e91111 0xc8412a87d99b6e 0x154400386d1064a 0xc5c55c8a710da6) (w 0x6fc1c783830712 0x1baa444c0d70f4e 0x1b340df83211a6e 0x269e277832c92d7)) (q (w 0x2ae42a88d390639 0xe3c1c18389062e 0x1b9406b87a7037e 0x269c37282470542) (w 0x1b3444486ef12d6 0xe2418b8ab90aa2 0x1e9c0df838f0706 0xc7636584ef01ae))) (q (q (w 0x56c1858917053d 0x1e9c2a882211362 0xc74123807301ae 0x22260398bee8d97) (w 0x1b9436587d90ddd 0x1b4419283211112 0x29c43698551000e 0xe0c1c483171572)) (q (w 0x35c3d381bf071e 0x13545e640d7863a 0x1b2e2678bcc863b 0x181c304857f0a79) (w 0x195c1bb85950bbe 0x1f662e984448aff 0x1fb24b5c6071b61 0x19441ff4a358aaa)))) (q (q (q (w 0x97648f825c87ff 0x36c48fc68f161d 0x1a403181bc9613 0x6ae03a81aa837b) (w 0x13e256bc5f915ad 0x2cfe1ef8b0d893e 0x2e5a364c34f0d91 0x15dc28f4b55818a)) (q (w 0x2fbe16f8886970b 0x289a677c4c9088d 0xf2c6074a27881a 0x103457c845908f2) (w 0xf341e8845a99ff 0x2b060398ac087a3 0x3fa05cc5e30171 0x27da68ec063008e))) (q (q (w 0x349c5784d2180e6 0x274e1a789d29a4f 0x34e620684cf08ad 0x27da6acc4b31ab1) (w 0xd7e1af835d15e6 0x7660ec81d10629 0x1862335c0630cd5 0x3142175c2eb0ade)) (q (w 0x1b6c2b84c5194ae 0x35ce1ca83309adf 0x107c20e8329112d 0x35d6267847e912f) (w 0x361e1f7865f0a15 0x10ca6d6c4e3181d 0x2c9a6d8c41101a2 0x2ac1914db38a36))))) (q (q (q (q (w 0x195c5454db78072 0x2db46e58d389517 0x104c256845f0866 0x126c54084f89a73) (w 0xf141d28d069503 0x279422343c588f2 0x2f3a138c0e304e2 0x12b468349e58666)) (q (w 0xfdc1f88d06979f 0x36f614a87629b73 0x1da43ca85491389 0x1934300809501c6) (w 0x32a43b94dc18ee6 0x1d946e08ce49b87 0x212c4f54ce59b86 0xd1452d8dc10ede))) (q (q (w 0x1dcc326860119ca 0x296a425cdc30eca 0x339632683450616 0x277c5e38a5b1891) (w 0x339441487770b02 0x1c4c2f6884b0eba 0x29123bbc7730c9a 0xea4293484b8c9a)) (q (w 0x1d74185884a9893 0x61c6bb484b94c2 0x17c0048b1299cb 0x146c1d4896d0676) (w 0x1d0c2f9881d0a4e 0x19346c681df19ca 0x20a4425827b0ec6 0x1dcc3bb8adf0bda)))) (q (q (q (w 0x13846248d068753 0x19341d48bc714b6 0x17b4414877714c2 0x8244fd43a98ee6) (w 0x160c62d8bc7185a 0x298432687130b02 0x71a414c7730eee 0x30b415d884b8412)) (q (w 0xea40f184eb178e 0x2984389882915be 0x2d2a1d4c7730eee 0xd3c4004777859e) (w 0x3cc0768bbc9053 0x30fc15a4a6195f2 0xfbc1fa8d069627 0x3dc07786ee9893))) (q (q (w 0x29de53b876499cb 0x31226e0c2211205 0x143e2878515099e 0x1d0c11089030751) (w 0x17340f4884a8a2b 0x326a425c2bb0b9e 0x35645e743cf879e 0x143e22f850f13c6)) (q (w 0x118c2328dbd0ec9 0x148c1d588aa93c7 0x36b2455c1530a42 0x8642de4bcf89d2) (w 0x12042f542198aaa 0x2ae05380ab08ae 0x11f467f80b10bd5 0x10340558433086a)))))) (q (q (q (q (q (w 0x15dc59e40ab8a36 0x2e424440b1981e 0x10a460784e30212 0x357a05cc40d085a) (w 0x1bbc689847d928e 0x1d0c3b78c5f19da 0x36842ab85510a36 0x2aa240c40d0e26)) (q (w 0x316c5e640ab8016 0x20c24a3c385081a 0x1bbc19c84350072 0x103438980ab128e) (w 0x10c41d7851e8073 0x103401c8d07181e 0xe620688290a36 0x1cc485835f1449))) (q (q (w 0x1d9c240840d0e86 0x2ae3b7803908be 0x341a1afc6f10911 0x33541288393111a) (w 0x198c29f86b10332 0x237c03480630b16 0x120420c875f06e2 0xcf4050876f07ce)) (q (w 0x147c2b58831029a 0x103422e834f0172 0x117c3b384eb01da 0xe462f8ced0dde) (w 0x11f201cc0ab0a36 0x317c67686ef081a 0x1c4c28d80391a26 0x64c468836e8157)))) (q (q (q (w 0x33840ad833d00e6 0x16ac28d852919fa 0x120401c80ab0e86 0x2c8c5ba83588073) (w 0x2e607686ee8157 0x247221ac0f508b9 0x369223ec06900c6 0x122c48c482987f6)) (q (w 0x116c5b8876291a3 0x23443b384fb096a 0x237e63283c3078a 0x35144a3c4f90ecd) (w 0x237e24583d711be 0x19a245ec5db1179 0x36845b8cce1173a 0x237c25f4b7587fa))) (q (q (w 0x317e1118902897f 0x237c3b989c70ec9 0x3645f44c9b8ec6 0x1dbc624847f19db) (w 0x20a437c8c9b0aa2 0x11fe1e284bf09f6 0x11fc2568c491b49 0x237c1d284c0897f)) (q (w 0xe2c5ba44c1897e 0x120425f83a50982 0xe425d447f88fe 0x237c1d283fd0716) (w 0xa14345898a8977 0x176c2038667050e 0x3f420e893900c6 0x12b43ae8763018e))))) (q (q (q (q (w 0x341c19e80d901ea 0x1d7c4e9845508ae 0x298400e85290916 0x33b422d44bf8e26) (w 0x341c6dc83c30df2 0x12ec27d84bf0826 0x11fc1d283c507ae 0x48c17c879e8977)) (q (w 0xf2437c8be901b2 0x140c2568d071b72 0x1c3b183a5078a 0x1dbc23f84bb0eca) (w 0x12ee52983fc8793 0xf2646f83a50792 0x115419e806f06e1 0x11ec3b180070eca))) (q (q (w 0xfec62486f9095a 0x11fc1e283d709f6 0x23443b343c98792 0xd045ea43c98792) (w 0x10841b88407068e 0x1d8c063806f083a 0x312428786f908de 0x1d9c280850307f6)) (q (w 0x122c1eb876b11a2 0x11ee1e4876908fe 0xcf429680c7182d 0xb641758c991646) (w 0x11bc25687630656 0x1dbc23f848b0ebe 0x1dcc1e4876908f6 0x2044400432b91be)))) (q (q (q (w 0x341c56383c7097f 0xe941e285010656 0x11ec1d284bb0792 0x13ec25d432b91be) (w 0x237c1d2847b0656 0xf1662f86f88657 0x23443b384ad1b72 0x1c3b188df0ee6)) (q (w 0xf2623f832b0eca 0x1dbc4a384ad1891 0x1d8c24583d70792 0x11fc1958765000e) (w 0x38c185875c8657 0xf1c1e184be8793 0x1d9c27d8bd08787 0xcae468832b0ee2))) (q (q (w 0xf1e230840d08a9 0x8544a886b319a9 0x1d7c16c8c99106e 0x15bc23783d70ed6) (w 0x31ea23dc5490ada 0x296223fc38b099e 0x11ec3b884651136 0x24643b3854907ae)) (q (w 0x2c8a23dc7630656 0xcf43ca876508be 0x1d8c48c876708f6 0xdaa23dc98f0a52) (w 0xf5c23f87650f2a 0x119452c83290a52 0xff223fc5490656 0x16ac25dc3850716))))))))) (q (q (q (q (q (q (q (q (w 0x34e43b2447f88fe 0x1d8c1eb8329159a 0x9403189a8897f 0x2b341cb837119aa) (w 0x117c3b28795178a 0xf5c3af84bf0862 0x151c294840f0656 0x1d8c23d847f0ee2)) (q (w 0x12fe251876688ff 0x215a23dc47b08fe 0x2854632888b0152 0x16ac20784bb08be) (w 0x1dcc1d4877118ca 0x319223dc76308f6 0x10ca23fc7630072 0xafc17c86470a0e))) (q (q (w 0x103c008800901aa 0xe2c1fe832b0c0e 0x30a225dc3850b56 0x192c28d8bf70de2) (w 0x239417c87430c8e 0xb9425d8669057e 0x11fc3b980390716 0x103c244847b0ed2)) (q (w 0xcae19586070ec6 0x11ee25482e50e65 0x18c223fc05f01fd 0x1314245864b04fa) (w 0x9f630084f709f2 0x29d225dc4d713c1 0x142a260c59b09ce 0xd5422c44fb9892)))) (q (q (q (w 0x93c077829a8a03 0x143e57984568a07 0x2f6439d80a70645 0xe43b84667878e) (w 0x1a2e2598d068073 0xc4a05cc0f30171 0x42451e41cd839a 0xdc46b9836e8e67)) (q (w 0x149c18d851e8f3f 0x20a63038af48637 0x12fa41bc3391521 0x193c57e485789ae) (w 0x1dcc44a876f1117 0x135c62d876710ae 0x8244504857898a 0x826300864716ae))) (q (q (w 0x277c1e08d7d0eb9 0x18c42b585870b6e 0x1d7c17c8311059e 0x180424587130ed6) (w 0x1dcc44a847107ce 0x14ec6db81a691a3 0x31645f385a904ce 0x2ec07d80d908ba)) (q (w 0x2e1c11b83291522 0x16ec2b5820d171e 0x2344325858b0b6e 0x27dc02f80730e86) (w 0x1dac3af83e7112a 0x122c206843b0e26 0x18041c9838110ae 0x12043b9888b0ede))))) (q (q (q (q (w 0x19443b383a90ee2 0x122c38987730412 0x234625f826790ae 0x2db421980a716b9) (w 0x103422f8a03179a 0x2db43338ada91bf 0x2342333c40d08c2 0x122c42b876f11be)) (q (w 0x117c32b84fa91a3 0xe1425f88570916 0x822133c8d104ce 0x214c60044bf8c9e) (w 0x133607984cc89f7 0x27a429c43b0c71 0xbc40f380990232 0x12242b5810b171e))) (q (q (w 0x341c1fe85b7041a 0x214c1da83c1197e 0xfb44fb86f900be 0x12fc3b783e7112a) (w 0x124425087730c02 0x1dac3af87670946 0x199c3b88481081a 0x99c389848b10ae)) (q (w 0x1b021f6cd390233 0x12ac24b80bd08fa 0x320c3b980fb01fe 0xfb468383b5079a) (w 0x1584133876b0ebe 0x103450180d910ae 0x1a2a08cc11908be 0x2c0443d4267895a)))) (q (q (q (w 0x1a2e227864a87db 0xcea429c51b1039 0xa5a01bc037075a 0x25e242bc64b0bc6) (w 0x77c65e48d1876e 0x8c42348df8576 0x24664ce80238192 0xcf40ca815b13dd)) (q (w 0x15543f1836f0b62 0x162c63445b180e6 0x6561108b1b032a 0x75c4b186d91ae5) (w 0x175c54241d78056 0xeca36cc4470882 0x1e2a03fc33500fe 0x19ca19ac7a9008a))) (q (q (w 0x19ce12382730522 0x4428d812b0a81 0xa3c139412b882a 0x148a15dc2470576) (w 0x12143fb82691a1a 0x10442f0800b0a36 0x14fa059c0b3082a 0x2b405982bb0256)) (q (w 0x3bc33440b38a36 0x150429f829f079a 0x2cc2f582c70022 0x1bca095c51b048e) (w 0x34405387f704da 0xb04163812b0ce6 0x146c05985eb051a 0x34437940b3848e)))))) (q (q (q (q (q (w 0x55429081e904ee 0x91c28d817b038e 0x17aa095c0b3002e 0x2b415dc29f0c82) (w 0x4ac29f8247014e 0x7a413b40ad8a36 0xc1a095c1550a42 0x2b409581c701d6)) (q (w 0x91c28d80170166 0x71c20b8a06815b 0x1bcc2bc838b04ee 0x240ab85210cd2) (w 0x6fc69687388167 0xbb40e34485826a 0xcdc09582770b12 0x2cc29185210de6))) (q (q (w 0x4dc0bf832302ae 0x146c29f853d13ba 0x2d7a059c0ad048e 0x168c4ef80b7115e) (w 0x146c60c8c130c02 0x148205bc0b3048e 0xe142c488a91822 0x146c47b85eb082e)) (q (w 0x165405b80ad048e 0x1bcc09540b78166 0x19ce123851b02aa 0x17142a040b7816e) (w 0x2dc0bd85a5060e 0x2ce05982470a36 0x14a405981bf1a05 0x303c5c280148167)))) (q (q (q (w 0xa7c16385eb081e 0x91c29d866900b2 0x146c55b8b33038e 0x2de2cb80b31902) (w 0x1b343d385571519 0x56c09e8157058f 0x26bc190430782fe 0xd5c18345c58a46)) (q (w 0x5fc2e28bf70b7e 0x146c05680b70a82 0x2a5428f80b31902 0x2dc2a0817f0b8a) (w 0x2cc64080ad0a36 0xc8c0ab85c4816f 0x146c29f853d02fe 0xc1e0598c81015a))) (q (q (w 0x55c06bc0d70db9 0x109c29147e38b8a 0x277c2f581550256 0x150402c829f0c82) (w 0x91c28d87e302fe 0xc1c0598c81015a 0x1e9a059c307016e 0x56c03983570266)) (q (w 0x147c4e7853d0b7e 0x55c54a86cd0646 0x17143f1813d02a2 0x2e9205bc51b015a) (w 0x261c366413380e6 0xca41ab873d0266 0x14fc2df85c1067a 0x1ce46608c570a46))))) (q (q (q (q (w 0x3409a8137037e 0x2de28d80ad016e 0x1622183c35519ad 0x148400782ed0b2e) (w 0xec54a833704ee 0xb1a01dc51b0642 0xc5c36e85bf06ae 0x148c28f813d02ae)) (q (w 0x19cc0e3888d0076 0x14f462b815b02f6 0x2b4123854117ee 0x146c0598307016e) (w 0x166430f85888077 0x104c0e385eb02f6 0xcdc13b800f111a 0x55c29185210de6))) (q (q (w 0x2b412386730646 0xd3c28d8307016e 0x2f8201dc0b30076 0xec00681351202) (w 0x146c0598307016e 0x2b60df87388077 0x9da059c41311b9 0x5205bc15505de)) (q (w 0x1fea163c5a112d6 0x37043dd4427818e 0x17161728d648b83 0x19ce3a585dd0e99) (w 0x35a36ec15519bd 0x1b6c4b148dd968e 0x1d6c5cf87d49273 0x303c28f49478fde)))) (q (q (q (w 0x53418281c692d7 0x20e2182c8311b22 0x11a46078305055e 0x5fc1aa80590076) (w 0x178c14589d692f3 0x2c9c20b85f30576 0x146c4bc84650caa 0x1641aa80ad02fe)) (q (w 0x2cf2145c0d711ba 0x303c4bcc8311752 0xa2c23584671016 0x237402c83550076) (w 0x28d43ac428b81ae 0x1c3b248dd966a 0x1f1a4c3c7630ee2 0x25e24cec7b90bba))) (q (q (w 0x242c3db49798076 0x1c24e9c74b0f5e 0x1d9c37c855507ce 0xa4a038c76f0e86) (w 0x2d8c03849e185be 0x1ef2038c9d30806 0x1eb43b287c91292 0x19340ee809900e2)) (q (w 0x146c15785f117a2 0xeac1d183290076 0x5fc4bc8839075a 0xd5419e828b002a) (w 0x35c02a805900a2 0x7765f38bac80e3 0xa7c4ef85851679 0xec0388c0f03ba))))))) (q (q (q (q (q (q (w 0xa2c00a817f015a 0xc12038c0d700b2 0x5346af41dd981e 0xaec1d5824d0a42) (w 0x105c3d1851b060a 0xd5402c807103ba 0x35c00a817f015a 0x25ac5ef883080e3)) (q (w 0x2cf20eec51b181e 0x2142182c3b1075a 0x324c14e43ad995a 0x12cc0ea43b1853e) (w 0x87c4814979895a 0x7cc1cc8850843f 0xb6418a83110c32 0xd8427c43999506))) (q (q (w 0x21e4030891c93a7 0x2cf45cd8d2c93df 0x18246af4a078aea 0x2ee420e4a358bbe) (w 0x28dc05984010722 0x6fc39c813b0272 0x3400985dd0dc6 0x130439180c7002e)) (q (w 0x29c432786e318fa 0x4c00680170c02 0x340a09dc1bf0e72 0x1d0239cc1bf0a96) (w 0x23da3e1c13b0f86 0x7fe545837703fe 0xa16142898b050d 0x6524c5c6510411)))) (q (q (q (w 0xcf429587690a36 0x26c403983711636 0x14ac3b441958442 0x1d72295c58b0b62) (w 0x27a22d8cc7113b6 0x1b0c2c949db827a 0x2392361c1470cfe 0x16e40fc86c303a6)) (q (w 0x26c43b4851b13b6 0xcbc1948221190a 0x15441b883db06de 0xc2c42b41d380e6) (w 0x15ac2dc858b09ae 0x74c638875d0a4e 0xdbc48583290ece 0x1cc2f68419130e))) (q (q (w 0x321409e89b102b6 0x14aa0e9c2210aa2 0x14ae2dc85bd06ba 0x107a0cac5ad0329) (w 0x1aec3538bf5080a 0x13642d8441f8d72 0xf6c1ae841f069a 0x312c2dd876707c2)) (q (w 0xcf4025852b032a 0xabc4d8815b03a6 0x1c3af876b0442 0x61c2a88419130e) (w 0x14ca0cac0730bda 0x12cc38f416b82d6 0x6fc6a341d3895a 0xd365b380ac837f))))) (q (q (q (q (w 0x189a20fcce30159 0x1641ad452b896a 0x15a626c856886b7 0x4a21ffc4d107fd) (w 0x104c3654129824e 0x16c620689d08b5b 0x21a1e1c4e70785 0x156c2b94087837e)) (q (w 0x15ce2a78956837f 0x33ba2ddc8df1095 0x153c5604627867e 0x9be13786328d73) (w 0x6f235dc2fd175d 0x299c57541bd80e6 0xe6e2d9839a8d87 0xe6218cc3190dfd))) (q (q (w 0x152c3ef439994ce 0x1bfe2a5877e8d97 0x3c425c32319c1 0x270242bc019002a) (w 0x255e2e4853f03fa 0x274632b86071b69 0x276e2ee89c70f11 0x2c7a4f4c9df1435)) (q (w 0x1f0c4ef42e385c6 0x23dc0fe853e946f 0xfd442b4a3d8bbe 0x16544e888ed07de) (w 0x191a0dcc1b90cae 0x13440d381ad104a 0x2400780330c0e 0x173c1f783f50676)))) (q (q (q (w 0x8bc2bc8d15029a 0x6e632b81b9159e 0x10640dc87391a35 0x195c39c8a1b000e) (w 0x1c20c81b909be 0x4400480708373 0xe0428d8bf71a9a 0x15443f74825870a)) (q (w 0x36944638d3690af 0x2ff42f688dd15a6 0x177420188570952 0x35a0dcc0070372) (w 0x54468648c7801e 0x185a52cc51b1a6e 0x2fd2538c5fb08e2 0x2a3608080ff01be))) (q (q (w 0x3ea55bc3df1945 0x18c560ca2d151e 0x1b041bf8a8d00d2 0x327a566c499091a) (w 0x1a4031867117ea 0x16a46004a8d951a 0x1f5a575c1bb0382 0x2d623ebc01101de)) (q (w 0x366c4ab4afd8cba 0x2ce428d815702a2 0xa9c2fb4b1b967a 0x177402287b0963f) (w 0x2d660df85b69647 0x86a5aec47d12a1 0x9fe2f0838104fe 0x179c1268d13038d)))))) (q (q (q (q (q (w 0x1d6c022874a96bf 0x7dc0fd853296c7 0x14c46ea893c83ef 0x11942fb4b678b16) (w 0xa9c5bd877296eb 0x1e2402e87c901c6 0x2e1e3ad86af054a 0x2e1a5cdc3af1679)) (q (w 0x168c47b4b9f9112 0x2e7c5ed87c8974b 0x55c1544ba98fde 0x2eb62fb8a611062) (w 0x1f7c5d688c1139d 0x1364475815b02c6 0x1d045d482210aaa 0x118c039827b030e))) (q (q (w 0x23065c38b9f0f92 0xa6c0c18a1111a9 0xec12380d91402 0xa8c01d87df13f2) (w 0x23043c481870752 0x118c3e48403170e 0x2e1a5cfc4650f76 0x11943dd80cd152e)) (q (w 0x1e2404e8b9f973e 0x265c5c3409d9182 0x1e7a04ec09d0ee6 0xa8c46a48c19352) (w 0x2ea632a8714970f 0x2e7c04e88c90be1 0x58c401409d89de 0x179457848038a9a)))) (q (q (q (w 0x2740dc87f09193 0x219c1b4810095e3 0x2a3a1b4c7f1000e 0x13d402483b7091a) (w 0x110461d84f70ff2 0x1f5420187a90fd2 0x25fa1dbc0cb15e2 0x1c65980ff06c6)) (q (w 0x2acc28c837e86c7 0xedc26484c706c6 0x1ea43f483690196 0x1fc457887d50806) (w 0xda60ad8c2286c7 0x1fba1dbc33d124d 0x1f545a885950aaa 0x11061b1875b15e2))) (q (q (w 0x1d6c220854f0fbd 0x14666928a968883 0x1f7a3fccaf11a91 0x251a493c3631a7e) (w 0x1f7c4938b510b16 0x11041b18af10faa 0x1e241ab83a88883 0x16ac4af8363135a)) (q (w 0x1394323492786c6 0x95428c49478c0e 0x1f7a28cc75b124e 0xcf41a1815b139e) (w 0x1fbc110890b11d6 0x1d6c57887d50a32 0x146c4558a588a33 0x1fbc2a487df124f))))) (q (q (q (q (w 0xea415382950832 0x2cec1b185190ff2 0x1fe428c83a9054e 0x318433c429586c6) (w 0x146648e867106c7 0x1074202840717a9 0x91c14d46798842 0x257e24e87ba8ff3)) (q (w 0x26c24bfca57193d 0xeb24d6cab502c2 0x75c3b9861905aa 0x64c10b820f14ea) (w 0x1cc4d88cab0ede 0xcf4595890b0266 0x13d426283b908ba 0x1d8c206811909f2))) (q (q (w 0x1d7c3b5815b12e2 0x20e43b881870aae 0x85e06c8187055e 0x1d7406f866f1359) (w 0x2a5c01480a3042e 0x131422e833d0266 0x120454182d909ea 0x3643af876b0ee2)) (q (w 0x85e3b18119081a 0x118462d86750169 0x1d8c20682170e76 0x28bc58640b581b2) (w 0x32c426484c706fe 0xb562eb86a4842f 0x184c3ae85f91279 0xdac012839d01ca)))) (q (q (q (w 0x1a9c24f83df06e2 0x1d7c3b586df0dc2 0x39626384c9098a 0x194c41d8d13055d) (w 0x19242ef85e311ee 0x24943ae830b127a 0xd0c3b784c50e26 0xe764fc80d903de)) (q (w 0x57c14f8b5f0e85 0xe742c5853302b6 0xd0c3b7871303de 0x2d7c15741ef8a96) (w 0x14cc0ad829f1072 0x17b4389858b0b3a 0xc2c4fc80d90a96 0xe761a189250eba))) (q (q (w 0x24f42c887eb0e21 0xc2c0f7839d01ca 0x24944fc875d01b2 0x31943b9854b0ede) (w 0x132426283430876 0x11f41ef837081cb 0xb5436f86e10d4e 0x1dac26484c701ca)) (q (w 0x2f141a1854b0ebe 0xa454b86d881cb 0x1b043cc836f0d1a 0x38c46883df037a) (w 0x111c2eb840909ee 0x1d7c3b580e50fe6 0xdc2072c3430a96 0x1b84353847d19b6)))))))) (q (q (q (q (q (q (w 0x7fa0dec5910dbe 0x27443248c4911da 0x7be32b87130b2a 0x14ba0ffc3290265) (w 0x1d8a0afc58f02be 0x280a16ac49b0232 0xe76206845f122e 0x85a1d6c33f1525)) (q (w 0x210468c87b50d3e 0x85e3b5875f0752 0x120618882e50751 0x278a2c7c9d90751) (w 0x1a963b48bd10a92 0x251c683814d12c1 0x137c32a8d9513f6 0x1c4c352851b19d2))) (q (q (w 0x120628a848105f2 0x163a28ac9fd1699 0x8aa2c7c7630806 0x2f2c2c7422b8462) (w 0x29dc240876f0cbe 0x163e363869c8903 0x1d9a240c6550901 0xea21f6c48107da)) (q (w 0xb56240876705aa 0x24243b743ed87da 0x1cc24087671602 0x1a941ae84f88d4b) (w 0xea425184810ece 0x2142352c4810ece 0xbf4477849f14be 0x1dbc10b86a785f6)))) (q (q (q (w 0x38c3138b5b1602 0xea43af876b0eba 0xfb43b284810ece 0x1a96352874307a6) (w 0x1a941e98d8f0e85 0x1dbc240876707ce 0x189c5ad86a68d4b 0x1d7410bc21701c6)) (q (w 0xea43af876b0d4a 0xfb43b284810ece 0x2dc21f6cb010ede 0x357440546a59b2a) (w 0x85a36cc75d0d8f 0x1d9c1d4875f0ed6 0x36143a142178902 0xc043b782170db2))) (q (q (w 0x85e24087650ece 0x2fda36cc69f1271 0x21ea36fc80b08a2 0x1d9c10b82d50602) (w 0xf6427b42178902 0x85e28d82168dc3 0x1d9c1f388bb0751 0x298c3a143a98902)) (q (w 0xea43b786530e1a 0x345447d8a1a8f33 0x1c4c5da8947181e 0xbe452447b58ca6) (w 0x1e643ae82a90f6a 0xaa61d4876f1676 0x177c28b8d570c89 0x341c3a18b850a9e))))) (q (q (q (q (w 0x2ed44a3870d181e 0xaa407183c90eba 0x119c1d4876f0ca6 0x12041f6843b0f2a) (w 0x2cc210bc2170ed2 0x194c68b89fb0af2 0x1dbc37c871309d6 0x13e41eb83e707d2)) (q (w 0x1d9416a84810ece 0x15c411a4217842e 0x1dba154c6db06fe 0xb941874195832a) (w 0xc3e0a681a685ab 0x3394377824f053d 0x69c6788b208753 0xea40a98c0500ee))) (q (q (w 0xfac37c836d0e26 0x5dc67e87a30b16 0x36921b6c30b0a52 0xea610b877119e6) (w 0x33c437c8d51061d 0x27b416383eb049a 0x209467e8d4d0b16 0x1c4c28d87ab0f46)) (q (w 0xea41b689870a52 0x192a187c21702ee 0xdb62f0840111b6 0x274432b87611a0d) (w 0x23dc46b43a98b2a 0x7fc59e43eb838e 0xcf41b683eb0af2 0x1c4c2ca8ce113ba)))) (q (q (q (w 0x1d943b8851b0e86 0x1dba0ffc217061e 0xc3c3a181ff1b82 0x85c3b88c650ee6) (w 0x1d9c05a8a6283ff 0x2d60398419073a 0x1d8a01cc2170071 0x1d0c0ff8039032a)) (q (w 0x65610b8771061e 0x192a187c0f50c51 0x1d9a1b6c45d0a76 0x1d8c324865705aa) (w 0x192c2fc81ff0072 0x65439f87730b2a 0xe618581ff09d6 0x36820cac03703d9))) (q (q (w 0x7b610b87710072 0x2fd43a1814715c9 0xca4154831b0d0e 0x32c11a8a430ad6) (w 0x2a0c1dc896f0c72 0x23a44a5849b1502 0xe43b4875f0ed6 0x3d43b880070b56)) (q (w 0x13ac1858a790ee6 0x85c20c81ed130e 0x1c442b3845c828f 0x195c4eb8bb50bc2) (w 0xc2c27581470ece 0x7b44c380f50072 0x1a7a0a3c2170832 0x1dba0f6c2a905b2)))))) (q (q (q (q (q (w 0x9ec66881471472 0xe6427c414788f6 0xb5625182e503ff 0x225408c80e50ec9) (w 0xc6e10b877109ea 0x29e423b8ad50ee5 0x1d7c3b5830b0c72 0x23bc3b7831b098a)) (q (w 0x46427c83d907be 0x1da40a387630eca 0xd121ccc7670072 0x31821a2c4bf0982) (w 0x127c1b8839d88fa 0x1dcc1f6c8ef07ce 0x1141a180e5178a 0x1d9c2a5831b0732))) (q (q (w 0x85c3b8875f0ed6 0x51c3b180390ed2 0x18c4d48cd481cb 0x152c3af837100d2) (w 0x34ec46882170ee2 0x13bc3af876b178a 0x1d941a1839701ca 0x152c0a387630232)) (q (w 0xe43b482170ee2 0xe6625a898a8637 0x8542e88b2f1839 0x11de18a86170c32) (w 0x854428869f1a51 0x16e41f08c988903 0x183c59784810b7a 0x6d2240c5d10bf6)))) (q (q (q (w 0x15a43b2453b8ed6 0x9ec29d81f70f2a 0xe643b98a8305b2 0x51c3b180e5098a) (w 0xe43b4854b0e26 0x14ee18d82170ee2 0xcf43ca85610ec9 0xe6c35986c28c1f)) (q (w 0x15b429d8313042a 0x1dac23b84810c26 0x2a0c16c84ef0ebe 0x152c38983990ee6) (w 0xc6c10b87710ed2 0x1d8c07284c50c1e 0x14ca23bc039028e 0x307a240c1f103ea))) (q (q (w 0x15c466a8cad0772 0xb64541869f0db6 0xdd42a586c30d66 0x1d7c3b5869f0d9e) (w 0x1dc454182d909de 0x12041894375842e 0x152c1ba81f783ee 0x1dcc23b82170ee2)) (q (w 0xc6c3b487130732 0x1d8c07284c50c1e 0x1d8a18dc039028e 0x51e07281470ad2) (w 0x3641e48b671815 0xd0c3f988050bae 0x1dc401c87690a96 0x51c3b2831b042e))))) (q (q (q (w 0x338201cc0e509be 0x261c2a68769076e 0x1dc43ae87630eca 0x39601c82170e86) (w 0x1d0c10b85570ee1 0xa1c5738530828f 0xc6e2ed84010bae 0x1b621aec35d1295)) (q (w 0x174458a8613186a 0x106c1ae85310bb2 0xb643b581630636 0xe43ae87630936) (w 0x17e44698b3c8637 0x146c4e082030c96 0x1d8c20d8cfd0652 0x1da42ca80390b56))) (w 0x6bb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,10847144930335655264275),(3,66527433515093),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,180229),(17,30240126607365),(22,62871669742819887916654734),(23,2150098844208105591415719610859524),(27,14228693133),(28,12282396724),(29,15503646901),(34,139102516093015),(46,16711950551),(48,5838807047),(50,468400752277372935),(54,5704589329),(56,594281042366773543860710817924),(61,139104394944606),(63,71334740884036637108084869),(65,828762947890700311),(67,9445872514449899380905),(68,8892267504412428337297),(70,7181353014),(72,1153054009718333616),(73,12282282037),(74,139103724535895),(75,8191286718314249896081),(78,138555177050236),(85,8486502193434690511054),(86,1966243),(87,1153045214162190481),(88,8892371094902989766861),(89,1139534965237276850),(90,7933059317380172644393),(91,1139510223473844372),(92,968372886065676340),(107,131951194325124),(114,8892294530408574681140),(115,391843407506776071),(116,25994340335139282386731012),(131,1013428677844287623),(136,4026744837),(140,968391029953372212),(148,1013423728363749521),(149,1017913033534840980),(150,56631157776439),(151,1040455773099180166),(152,508963389251969065),(153,66525151658025),(157,16979878009),(161,1315075283132653572),(162,1315079681179164676),(163,98967321649204),(172,810742502202318980),(175,4169432591651031081001),(176,2150098843603716459575852614696964),(181,5963300801718105542842176212631558),(182,3763527634444456624148),(183,10847144912193109417990),(192,819750800968704134),(193,1035923583082487942),(194,1035927981531652230),(196,2287666511357753573417),(197,277330607474187983474303238160),(198,5838905364),(199,1121523314164293729),(202,71334445664062866655125668),(204,1040433780048076967),(207,563000534983155732),(213,8523224521153614848135),(215,626470505961059945455115870368),(216,131948576833633),(217,53332488593477),(218,3910993502292410744876),(220,123703179010133),(222,18611443550929551276646208151964991506),(223,4575283464424686731308),(225,3837386689776091324457),(227,102266259734690),(230,4161249325),(233,9150598491986426708088),(234,981897982156013608),(235,4132561611055247695909),(236,892973),(238,571994192466255513928947007620),(246,20771459326486016259859037246087086124),(247,8892371098751884230708),(251,57181517430831),(255,37782510945688110338949180),(260,1153060607727730850),(261,131957436235919),(265,6789226060324322844692),(267,16711581748),(268,508966136889843753),(269,69521425955105635693084806),(271,8388943889),(277,1085469776657268881),(282,68726725238869),(283,57180980633668),(288,3911007015290383204374),(290,9297974255951700525110),(297,837771247731761301),(299,562979093835259945),(301,1130524467044843668),(302,3394583748519789887508),(307,8302030245798761365556),(311,633901773380059437864664465589),(312,1040455765045469239),(318,1139541563446927440),(319,9261301474976778084557),(322,88859811125191751070040070),(325,594281042366823087304902590596),(326,124258908332187),(329,4026867729),(330,138546787311701),(340,8275532637153536919841301003255852),(345,3557138452),(346,33539064520742),(349,72241656596151948914507926),(351,1024062),(354,120411020517526),(355,72241841135666774467297415),(356,16980517039),(357,90717293445161),(362,563003285775695938),(364,8389361723),(369,8388976657),(373,68727060791341),(377,16912982196),(379,136904701436071),(383,103366375415977),(384,136905372786914),(385,8781650081018635673734),(386,15503827085),(387,1040455773166428295),(388,139104932864216),(391,9445813951710079991991),(395,968354193227153521),(396,3210111812980233805832),(397,302206469128496607340922210050601417867305),(398,8302007728900404797575),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(405,549711573842882480274083053620),(406,468430992538525751),(408,1459212463857246212),(410,558512880086581315),(413,116561924366468),(418,626470505850356960263727759412),(420,262474421489161483201370275844),(421,56630687752199),(422,1892515),(424,9445746396616225120464),(427,140754199961781),(428,126457663250566),(429,126458401448087),(430,40047496592893585859614213651919683636),(431,619037123143232545580291358899),(433,1010278759882453748156994256962),(436,91815059841043),(438,619039843300095640392799936662),(441,114905944981512),(443,1153058959735447774),(444,981897982156128310),(446,986407079945396372),(447,15053020595190753755202),(449,923326993851793540),(451,15973728443),(452,932334193106534532),(454,62129319632937),(455,986377388634980484),(456,119860593524899),(459,57180846399558),(461,97927160843884165482463281),(462,262472608284899501994368188425),(467,9445872495206566863053),(468,8892371098750810488884),(470,468427693399597064),(472,9150440845105727586454),(477,468430992672677956),(479,508966138500735047),(481,1153040266292764879),(482,810727106153422900),(483,1121518367436087494),(487,15436669071),(488,1076479072627450006),(489,136903694672041),(497,1139534964633034933),(498,68725986926609),(501,8338874177855457427618),(502,20771479608899247131786730091139579922),(511,139103322202328),(517,6308945939),(523,981902380739747986),(527,16980148387),(531,8389304380),(538,999917328870719671),(544,9297915686063578996821),(549,34088551882759),(569,68726724984891),(570,52232909922324),(573,1024085),(574,218257487446025),(575,1122326),(577,1013430877135978650),(578,16980435107),(579,77380144857966262831538351),(586,141302344679536),(595,1819516378978680887),(605,9335133491666540486862),(607,1139543211775852706),(608,139104395911375),(609,9335178533710866424028),(613,162182394429446),(614,999917328870793351),(617,140754468741339),(632,468430990323638319),(637,75566756056459235562979490),(639,138554573168781),(640,8523368657784918950023),(641,968375087236694163),(642,1153060609002537147),(647,7969961829221198995536),(648,77379554490089513927573649),(650,72241804080033096134967464),(652,2292174757820628459957757730144260),(661,1139534415615606868),(666,62128917225549),(667,16980517052),(668,68727664713781),(673,132506654916774),(684,5838921781),(687,66527634972742),(688,1013431976379195590),(689,1564732),(690,108308875436111),(691,126457663250599),(692,123709488275639),(696,1639371844329504812),(697,56630687858729),(703,8892371098751884140706),(708,1135039063399170220),(711,262468980437398880948345544710),(712,1648379043718479918),(713,1648378493358686254),(716,1085494518957334694),(723,16778911919),(724,1080995317645164718),(726,1013430327178879111),(728,1013428127954141332),(733,9445818447611515347106),(736,1135023661913899049),(737,77682782190773638266167432),(738,68725651447828),(750,16979255381),(762,1139548160853287132),(767,507957),(784,12684501033),(786,9482765988849933254824),(787,53332153065494),(795,1126024165952250003),(796,32040039506532928642973762),(817,1751936540138848260),(818,53332018872340),(819,9187478468785342161058),(820,117661570228358),(821,450567),(822,1751958533056086060),(823,1823994134176776196),(824,1842008532686258180),(825,1139528367697362984),(826,1220649),(827,34156065505706355766706198),(828,3911124121526621863942),(829,140752588759103),(832,3219749),(833,3252517),(835,3350821),(836,3186983),(837,9224444012877531635902),(838,3252519),(839,222655533957126),(840,32038969451239472898392070),(841,3350823),(842,1769972931565568044),(843,132506252443793),(844,1220630),(845,5838905384),(846,1819512527466643500),(847,1842030525603495980),(850,136905372786902),(851,2535581006945450592440358242082871),(852,14794766178158820032578),(853,130857119236286),(854,32988905766917),(855,16711950520),(857,3252549),(858,3318085),(860,56628540153892),(861,3691372566),(862,14942340130748496445506),(863,445905846972022855),(864,14610298737421724516418),(866,3006815),(867,9187519004480456024233),(868,132506655056079),(869,1135033558257049705),(870,756685010740740136),(872,954843394345042004),(873,1134987379439861884),(878,1139534963693494445),(879,9187518999532720808105),(880,6510329935),(881,963850593599782998),(882,819735405523927094),(885,1035908187637710950),(886,1008886589873487968),(888,100067639189659),(889,124259042361493),(890,633900261816956550506476077216),(894,9187518980837935972488),(895,1035927977974374454),(904,1130507972356915350),(906,140754267414711),(908,4058752127206357917734),(909,1139547611097129129),(910,118209782366374),(911,1117012568181407864),(912,1153054010657570978),(914,116561924366501),(916,1139543211977056432),(918,1139534415213011092),(919,14698586275),(920,14966202465),(921,986406527840714899),(922,14832082997),(923,1121500773102297223),(924,10939736169),(925,1121518367436087446),(927,139104396042430),(932,122609238196278),(938,46733808074805),(944,1153054011731747021),(950,140753462108223),(954,508967238012370989),(955,1139547611097366589),(961,14831984737),(966,138001058799764),(968,6789226075725002719382),(970,1035926876180766772),(973,1139534415077974057),(974,123314344747334449559617602),(975,11953958580309222031364),(977,130857387352233),(979,1116972980930379896),(993,12819128441),(999,712711),(1003,69521425950599287018021011),(1004,67625804152854),(1009,72543888064565304504762502),(1011,98410317652004),(1018,5704687638),(1019,855785096552554646),(1020,828762948898177174),(1021,68725181480980),(1022,46733271195701),(1023,46733271162933),(1024,972895731106570438),(1025,4464575975085928947734),(1027,3911007014740023222278),(1028,1153060609002791125),(1030,5838921748),(1031,34156065411124715673796614),(1032,140753462083795),(1033,1153060609606951132),(1034,9335174030110903410785),(1035,51682885484599),(1036,34088551882774),(1037,8117549295912521187534),(1038,139103388934313),(1039,450613),(1040,1139543211977121961),(1041,1139534964834541732),(1043,139104932954332),(1044,9445813956108596502734),(1045,7583793169),(1046,139104932823228),(1047,16980582616),(1048,15503753380),(1049,118761685926038),(1050,7969804170244597121076),(1051,990910129816895621),(1052,101167352037526),(1053,101167352135830),(1054,139104396001476),(1055,140754468831420),(1057,139103322210492),(1058,9150598490336890331256),(1059,30240126828564),(1060,626473224678613069076175126576),(1061,8892371064112167305348),(1062,1153060609002799292),(1063,828761849051029640),(1064,262470492037476332793191841836),(1065,139103724478633),(1066,959367887847833733),(1067,1135039055815188585),(1068,100617260679318),(1069,846777897297813652),(1070,9445872508950931939516),(1071,9999933495),(1072,1130525566757953686),(1073,16980582584),(1074,140754199945385),(1075,47834460618772),(1076,950360688727212182),(1077,9335052421375286984858),(1078,116561924366471),(1079,139103322153148),(1080,8389533793),(1081,563003283761954828),(1082,123709488275606),(1083,68725651447861),(1084,335877),(1086,8389042226),(1087,15168315597),(1088,1080988170416955598),(1089,16912982191),(1090,954842291477291049),(1091,32989040255012),(1092,5838921769),(1093,139104395894989),(1094,1017933926738911410),(1095,68723033915428),(1096,68725986787381),(1097,414377898989232148),(1098,7584096350),(1099,77380587593251809158144020),(1100,33249297426088228964261943),(1101,108308875313222),(1102,9150593988936689303702),(1103,34088551882790),(1104,140754468847838),(1105,7583752239),(1106,17614360195764021198591594200123359236),(1107,139104932864213),(1108,1135039062660972740),(1109,9298240001317346287749),(1110,636377653089681806139644616873),(1111,1139514621721690274),(1112,114912320618564),(1113,32989308690452),(1114,107760528564244),(1115,549702808171324465044328824902),(1116,77379443278135985015545897),(1117,8389402704),(1118,91814791405590),(1119,9298240001319292731525),(1120,257516918196412422182571917316),(1121,828762948898160788),(1122,15168209005),(1123,8855419053362740609158),(1124,8523346130439054360710),(1125,139103389196452),(1126,68723637919792),(1127,81919790981188),(1130,828762948898046100),(1132,495453140528324615),(1134,136355549347945),(1135,105016045478050),(1136,68726724927508),(1137,6510313489),(1138,7583793193),(1139,1450044),(1140,68725987065941),(1141,62125628530726),(1142,1153054011731607725),(1143,7584096348),(1144,47834460618805),(1145,140754200223957),(1146,8389115957),(1147,138000387637410),(1148,124258572869796),(1150,8389042224),(1151,8302025743848468381841),(1152,1679523),(1153,1024048),(1154,62125158744072),(1155,7583637542),(1157,62128917102633),(1158,139104932700348),(1159,30240126844950),(1160,68727664943149),(1161,434184),(1162,91816804614185),(1163,1237000),(1164,3691421701),(1165,68725181440053),(1166,1787965337157812228),(1167,34156065411124715673763846),(1168,887277853317234773),(1169,1017903684128571477),(1170,47834259308599),(1171,76171182113325093095907497),(1172,5839020054),(1173,1237012),(1174,277331515939624790701357154348),(1175,846777897163571333),(1176,846777897297813668),(1177,8389402677),(1178,139104932995279),(1179,10773281375254831497220),(1181,68725315903541),(1182,137454927200439),(1183,1080956276055965736),(1184,6641584539998488272936),(1185,32989040254996),(1186,68723168157716),(1187,17181663422),(1188,68725986992181),(1189,68725986992208),(1190,68727060832341),(1191,508963939007643716),(1192,1783483730447679532),(1193,468430989786751023),(1194,563009333223923732),(1195,596759038729724021500877914280),(1196,68725651431484),(1197,563000536661000252),(1198,1080956276055875593),(1199,1135023662652203101),(1200,124258572673188),(1201,1639371844329447468),(1202,1121499673590669445),(1203,6510256196),(1204,13221240917),(1205,1062973771504853198),(1206,696328),(1207,3911124121526622322708),(1208,696361),(1209,1117016417612955768),(1210,1139548159443697837),(1211,11275468809),(1212,8302030245798761267240),(1213,139103388934308),(1214,1139543212379512994),(1215,1823994136659910662),(1216,18777455063624665444250617059949461508),(1217,9445872508401847091374),(1218,53332153114644),(1220,6510329941),(1221,1139534415682830498),(1222,14966071388),(1223,8389492828),(1224,5704704053),(1225,137454927175870),(1226,15973703870),(1227,7583735849),(1228,368681),(1229,1080981564084789286),(1230,1139547059529613432),(1231,16912310325),(1232,4169432579004298559535),(1233,972894631594008597),(1234,1013431976379195542),(1235,1013367097675931703),(1236,1463706163987136516),(1237,391851654179504150),(1239,124259109470341),(1240,57177826205734),(1241,47833453879334),(1242,8389058613),(1243,67707520536675951590867080),(1244,434217),(1245,990909030103941253),(1246,990910679572709509),(1247,1548336),(1248,8781690634856698331304),(1249,972895731307806868),(1250,77380476295804113891409942),(1251,8389320789),(1252,508963937195270152),(1253,139104932503721),(1254,6936804533563708219540),(1255,15503769766),(1256,132506655138011),(1257,53332488544265),(1258,1013430327178879174),(1259,140754267414718),(1261,100061397295158),(1263,105015642783906),(1264,68723033841681),(1266,1013428677710028948),(1267,3837386685926659637270),(1268,9445818455307559731362),(1269,1153060609606951100),(1270,127008760733831),(1271,1787976885251416082),(1272,1022420481855627428),(1273,1022418282630906004),(1274,130303671771268),(1275,8191322758102626467848),(1276,56630687973398),(1277,1153043562075881634),(1279,819747496996962324),(1280,828762948898250902),(1282,387345855864545300),(1283,1139543212379840724),(1284,47283429670965),(1285,1080961229026295973),(1286,77380587359119061139497122),(1287,9335137992517053178016),(1288,14228299911),(1289,9335174018562809831586),(1290,9335065929974743187604),(1291,15973802182),(1292,138550679412790),(1293,9445818455308029493410),(1294,138553900974141),(1295,138004548583588),(1296,34156065519223753128034359),(1297,9335137990865302495394),(1298,508963939007627272),(1299,1121514519011033236),(1300,2150190453584585897409895756611588),(1301,140754468716734),(1302,1787965339640979460),(1304,6510305367),(1305,139103322169404),(1306,1130530511607111842),(1307,105015642783865),(1308,7584096341),(1309,7342659925882862485639),(1310,9261337508718981775522),(1311,5132046384833039917103665514881186),(1312,4161200147),(1314,140754468659390),(1315,1117015317564457080),(1317,77380587498728999716487330),(1318,13221855373),(1319,3837386691973973729321),(1320,1139543211977179324),(1321,138553499295951),(1322,8117540287063797440645),(1323,222655533981702),(1324,1040448074303217796),(1325,140754468593854),(1326,1153060607996166317),(1327,8389533741),(1328,8523395679932774629508),(1329,335894),(1330,16912310332),(1331,8389484636),(1332,563003834994483255),(1333,1117010915222388856),(1334,72241841135667322746634374),(1335,1220616),(1336,68725852823612),(1337,1139543211305771170),(1338,139104396099806),(1340,139104395968702),(1341,1139542110049312935),(1342,9298127387684947132540),(1343,30239858483222),(1344,68725986992205),(1345,8389361709),(1346,727940178971584252433408524311),(1347,88255421988844984502124548),(1348,468430992672809039),(1349,1085494518890496176),(1350,224855832674359),(1351,262470492037476332790708486148),(1352,990910129817288852),(1354,108312969494662),(1355,335892),(1356,57181114761233),(1357,3691323399),(1358,468396903785209861),(1359,76171551124778208997392574),(1360,1153052361591742654),(1361,990910129816895557),(1362,76170185763930494244798588),(1363,968378385771675814),(1364,130856783429755),(1365,76170591758970140204089492),(1366,139104395993295),(1367,9335169515514951745656),(1368,11275468820),(1370,1819512527466668073),(1371,6510256205),(1372,981902380337037398),(1373,9335034403677772824780),(1374,999917329072046230),(1375,68725584339012),(1376,8052379083141750634639851750735876),(1377,7674638251220450508936),(1378,999917878961684551),(1379,1035947775090065607),(1380,16980517084),(1381,72846488535437772357705890),(1382,32040113307019472607395895),(1383,126455112474729),(1384,8389402718),(1385,8389304373),(1387,16845348961),(1388,1576312102623821902),(1389,1121517267924459668),(1390,118209849516213),(1391,139104932954300),(1392,1080987069898653895),(1393,127008761372879),(1394,468430988847120391),(1396,9297978721614351212598),(1397,619042563678369201485962993826),(1398,7859209291242790887558),(1399,139104194666718),(1401,14966071376),(1402,9445858997602965242062),(1403,9445872508401847353550),(1404,69823657410009289765077124),(1405,9445818464105330393233),(1406,9335137998564702724284),(1407,51683154124822),(1408,16712081624),(1409,110620808023233943598080039),(1410,131956831232041),(1411,57181114851396),(1412,34156065411124715673804806),(1413,1135039063399170237),(1414,68725986951245),(1415,1819516378978639918),(1416,468430992672825423),(1417,16948995736338036867776265537529626628),(1418,56628540227631),(1419,17614360195764928077450771906454241284),(1420,5436383252),(1421,72846562344937013403631797),(1422,7674638256168252850309),(1423,136903694655657),(1425,1139537157682937943),(1426,1085498367181308087),(1427,136905171460322),(1428,68727664902197),(1429,131404995559591),(1430,69521204589670402033369222),(1431,62129319985231),(1433,132506319233197),(1434,131952670613609),(1435,1121527164602957921),(1436,15839584420),(1437,16712081592),(1438,15839584452),(1439,8389402701),(1440,824251100920053800),(1441,972895731307823254),(1442,7859128219301800099880),(1443,127006882062471),(1444,139104932995256),(1445,1139547611097366716),(1447,855785096552300583),(1448,136905171460193),(1449,1008927827197329615),(1450,8389042212),(1451,77380587633858430155210914),(1452,2515298598550982951010975776882732),(1453,68725987041367),(1454,32038969451239472898392073),(1456,5839020087),(1457,6198664521646495924264),(1458,5704802357),(1460,139103322169534),(1461,137454457340082),(1462,990910679573217413),(1463,696342),(1464,132506655047886),(1465,1153054010859184318),(1466,136904298897592),(1467,65592084914379326806704292),(1468,68725986992195),(1469,434198),(1470,101717040758837),(1471,14831853648),(1472,1139534415213011140),(1473,139104060448988),(1475,1121496924677128340),(1476,1153054010657718447),(1477,77682819084261787967070377),(1478,1153060609606950973),(1479,139104060407996),(1480,136905372655829),(1481,66528037576771),(1482,1035927981732978822),(1483,68723033800724),(1484,1157564207623544996),(1485,127008425746628),(1486,16175128711),(1488,8302034753247350751377),(1489,5704687666),(1490,1130534913613070498),(1491,8120721449),(1492,137455665422519),(1493,119859250946183),(1496,9445872512798148714616),(1497,140753462108350),(1498,140753663287486),(1499,1017932827092877461),(1501,16980516961),(1502,67103352950414751847989380),(1503,163857),(1504,972895731106570390),(1505,5839044627),(1506,6912925715),(1507,139104932839614),(1508,1040453574143393927),(1509,140754200305877),(1510,999917878962176135),(1511,122609976647877),(1512,16711950552),(1513,999917878962151559),(1515,136905372737752),(1516,1121518367436087431),(1517,136905372737751),(1518,139104396001444),(1521,1062973768954380456),(1522,9445872513350387859624),(1523,12080816263),(1524,180241),(1525,32039855025576994484535337),(1526,9335137995813507465384),(1527,68723168157732),(1528,8302025743299115630788),(1529,65894242622850078675615876),(1532,4612235519711314026566),(1533,563003285440069692),(1534,131956831363177),(1535,1080963973643952181),(1537,9298240001319225622660),(1539,1237033),(1540,1122324),(1541,495453140528414807),(1542,950360688592978068),(1543,119861063303365),(1546,77380587593326032837787810),(1548,139103388999853),(1549,1139528367697477686),(1551,32040076422541273222185026),(1552,120410953269398),(1554,1315079681783144452),(1555,1747425245675167748),(1556,1157556511042060466),(1557,137454457438383),(1558,139104932970718),(1559,1013428127752831126),(1560,139103724904655),(1561,101167352160264),(1562,68727664771117),(1563,16980385975),(1564,1022438075987951764),(1566,139104932995288),(1567,252559716987521837668862312452),(1568,1139533859148005463),(1569,468430992672342023),(1570,163426221028544491710826299398),(1571,262460819745340580137078677510),(1572,8892344073304956895284),(1573,508967238012510256),(1574,1008926177124515936),(1575,837764099563724943),(1576,3911007011441152794630),(1577,4058752127205888016406),(1578,4058752127205888040982),(1580,12685050031),(1582,1040455773166289031),(1583,8389533713),(1584,119687567288493311217205314),(1585,139104932520117),(1586,1139528365549494324),(1587,9335174029561080299694),(1589,563003285440184340),(1590,130857387704455),(1591,463904850171043881),(1593,1062966073983533188),(1594,743151116342337544),(1595,46732801130504),(1596,9335047913926496157736),(1597,9187514498681872752846),(1599,309519165997544756919495245870),(1600,15503900835),(1601,139104194666711),(1603,51682885427219),(1604,2150170653798360943369593620054020),(1605,47833453936695),(1606,2287666511357753499685),(1607,9187491977934352736390),(1608,1139534415213011077),(1610,468430991934283783),(1611,563003285440069685),(1612,279808000370424893023302664236),(1614,262463237744594295481530769412),(1616,68723436593188),(1618,8302025743299115614368),(1619,33853944816841031409844268),(1620,139104932782293),(1621,57181114834952),(1622,68726725271643),(1623,2271793298505211346592742542278665),(1625,1842020080779714564),(1626,68726724976693),(1627,47832446869511),(1628,7584096333),(1629,121504424362044),(1631,508963938873499696),(1632,1933475),(1633,1139537711398051893),(1634,69822771813145524778877060),(1635,1747420847360221188),(1636,8389492795),(1637,9445872508950932005070),(1638,8389484597),(1639,1139547609822044322),(1641,901257829469624507428321722412),(1642,11953958580309893677126),(1644,468400752277233669),(1646,122105344938054601393897476),(1648,16175128774),(1651,495453140528062471),(1652,136904701657263),(1653,139104395968695),(1657,16175128742),(1658,9335169526507517182054),(1659,8818012098223959105577),(1660,633898146381248673390049542278),(1661,1139537714419056815),(1662,810739199908823092),(1664,508966138500743209),(1666,126457864577158),(1668,32040076422541273087926338),(1669,1819512527802261548),(1671,1135026966690889852),(1672,1035947774888738918),(1673,132506319167657),(1675,140753663410351),(1676,8389115963),(1677,12819202210),(1678,319495),(1679,67623992074276),(1680,8191322758102626467881),(1681,1819512527668027438),(1683,8523413684433464918167),(1685,139104395755684),(1686,139104396042404),(1687,1153060607928737954),(1688,1080962874132307989),(1689,633892399334489998594207571990),(1690,1085469776657326242),(1691,127006747828393),(1694,815249950523097250),(1695,16712081639),(1696,72846304045459243500118178),(1697,76473819441644812828483746),(1701,75566719199019676841803926),(1703,1135007169977688117),(1705,75566387103578757971460242),(1706,1135007721545826428),(1709,103909553528885),(1711,8523413677835724071074),(1712,9150661540731674001528),(1713,262463237929061735117369688068),(1715,72846303851796762539081878),(1716,8855247895680609230900),(1717,127005875380399),(1718,140754468577468),(1719,1837530227933806636),(1720,1153054009650938018),(1722,1013430327178879126),(1723,1153058406019793064),(1724,140754468397151),(1725,222108462850094),(1726,34156065550755547723612215),(1727,1004415980292866088),(1728,140754267414591),(1729,72241841135667322746634373),(1730,1121523308392357929),(1731,75264524615086170844102863),(1732,9150666055327424430270),(1733,5704687657),(1734,105016045502636),(1736,15503646895),(1737,1139537714419040418),(1738,16711999695),(1739,1315075283132653589),(1740,1152978686124417079),(1742,1842008535035191302),(1743,15168209059),(1744,1035926878462746676),(1745,1080963974248079414),(1746,1080962874736451636),(1747,1017934476562047109),(1748,1139537714418983074),(1749,92368641335345),(1751,136349106503689),(1752,990910679572979859),(1753,16712057063),(1756,8302016732799110881332),(1757,1062973771706212565),(1759,140753663287471),(1760,8389533737),(1762,56630687752233),(1764,77375089842022193840971798),(1765,98966181159044),(1766,131956831748201),(1767,9445201396731224834103),(1769,794701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c1bac2fd0cd9 0xcbc4b181610daa 0x3384458895682c3 0x15ac0b085950a36) (w 0x174c2038613186a 0xc6c3b4835d0bb6 0x1d7c3b584eb028e 0x126c16c80e50b56)) (q (w 0xe43a1875d0ec6 0x193c2b18a44828f 0x1dcc300864f171a 0x3963b380e5028e) (w 0x34042c5856b04f9 0x51e11083e71896 0x1dbc0a3847b0ee5 0x3946b487630ece))) (q (q (w 0x39610b87710e86 0x164a0a3c56f0431 0x1acc3738cd50686 0x13242638c610d7a) (w 0x1b9c58182b482c3 0x86642886bd08e6 0x123c10c833f1215 0x16dc0fa816109e6)) (q (w 0x10643af876b0b7a 0xe43ae83e7028e 0x1ac64389a8828f 0xeb42648cd5196e) (w 0x128c279406b867e 0x7ec144416187ce 0x31fc108815d1896 0x10f435f843f14d2)))) (q (q (q (w 0x131c63086b319aa 0x1dac0a3806b02c2 0x1d0c3ae84190ebe 0xf9c58683e70072) (w 0xcf4670879480d7 0xe4071875c828f 0x22f467e415d8eca 0x51c0ae8803088a)) (q (w 0x3942d580b50eca 0x85c3a1875d0ee2 0x46447740b58072 0x2d43b7806b0eca) (w 0x1dba035c0e50ece 0x23bc27580b5868a 0x1dc43898c650232 0x155c0354147842e))) (q (q (w 0x1d0c07281470ee6 0x1ae10b87710ece 0x1324071833f088d 0x3963b380390eba) (w 0x8433889d31785 0x1e7407180ff196e 0x2d6c072875f0ed6 0x1dcc01c875d0ece)) (q (w 0x85c3b8843b18ca 0x1dcc251876709f2 0x85c3b8843b18ca 0x131c16a40218ece) (w 0x1d8c08c84f481cb 0x843b287671312 0x1c4c47780b4828f 0x4640a384c50ece))))) (q (q (q (q (w 0x29c205ac0210eca 0xf7c31c814705ca 0x13e41dc875f0ed6 0x46405a8773028e) (w 0x1d8c3b380210eca 0x46654181ec816b 0xbf4189854b12a5 0x1dbc56587690232)) (q (w 0x18e411a856b11de 0x2a044a583d70772 0x1d7c3b587130936 0x51c262802100d6) (w 0x1dc43b3875d016a 0x1d9a010c039042e 0x874669406b9776 0xf9c5668cbf0782))) (q (q (w 0x1ac3b78da511de 0x1dcc5468ab70db6 0x1d7c3b580b50042 0x1dc40a387670eba) (w 0x27d2010c039042e 0x205c3b2406b83d6 0xe43ae84c509ae 0x2d601081ef0042)) (q (w 0x2d408cc76d0041 0x2d601086570b2a 0x293c3b2833d185d 0xa242ec80d901c6) (w 0x153408c88110506 0x58c26f82170ee2 0x46601080390eba 0xa0c61785e11b01)))) (q (q (q (w 0x38c19e85d90eca 0x314c299852f01b2 0x58c01081190b16 0x1dc42a680390eba) (w 0x195c05a8769042e 0x27ea05ac0210e86 0x8426b86570e26 0x51e02781848233)) (q (w 0x8bc0a681a5035a 0xe410b82ab0232 0xcb208cc59d016a 0x1da401084ef1b42) (w 0x1dc401c87650eba 0x46608c815d842e 0x181c69a8c490b99 0x57426b86430c12))) (q (q (w 0x8438986570232 0x136c1d44119816a 0x1c4c05a81190afe 0x344c6a040b58042) (w 0x203a08cc51b0c16 0x1dac335815d8d76 0x38c05a876f0ebe 0x307a0b0c0390eba)) (q (w 0x16f41df844307c2 0x8742e985fb0fb2 0x1d920f6c9110ade 0x11ec195416182c2) (w 0x1dbc5f486f91b72 0x85c3b8816109ae 0x20a20f7c021016a 0x2bc01041f58716)))))) (q (q (q (q (q (w 0x11ec3b141fb83de 0x840fd845f0423 0x83458e41fb82c2 0x99c05c808b1206) (w 0x13f45b78763106a 0x7ec09381610876 0x1d8a05cc1ef0042 0x49c05c8ca516de)) (q (w 0xf140f7802102c2 0x90205cc0b50ede 0x1d7c3b5831105c2 0x2da417c80390eba) (w 0x840b080b90ee6 0x36443a82108173 0x7be05c81610042 0x228c0fdc68f1af5))) (q (q (w 0x1dcc5b482f90622 0x1dac06f80db03de 0x1dbc01c875d0ebe 0x840b080b9016a) (w 0xe612182848043 0xfbc32488df0b95 0x12dc55c84db0b36 0x17d42ba89eb095e)) (q (w 0x2ae205ac6010e4e 0x2ae205cc4af096e 0x2a920b0c4d109b6 0x36c58b41ef81a2) (w 0x16b418e80148423 0x86628d8b32842f 0x9e2133c6070c8d 0x2c9213ec9f1176e)))) (q (q (q (w 0x85449642b58b2a 0xec010431b90a2 0xcae28080d6863b 0xcbe3e482950f75) (w 0x1dea19fc4e103e9 0x37c64443459286 0x101c2028025072a 0x262407d84f90202)) (q (w 0x1274063866512ce 0xd7649987ee804b 0xe6607b80ef01ad 0x1eb43a6806d0e05) (w 0x13c026829c80db 0x1ef400387ae809b 0xea659187be809f 0x1bca1d6cc410f79))) (q (q (w 0x17dc28d8831085a 0x126c357877c876f 0x8405d877904ba 0x1194438877c84bb) (w 0xb7c59d878504ba 0x8409e85f70f12 0x54404a83b702a2 0x10ca12ec77b076e)) (q (w 0x103c5b582531976 0x1df41bc89490ef2 0x2f446ca8b270c6a 0x1e242b583ab05be) (w 0x53440e88310a42 0x842f8851b0376 0x16220ddc5f7054e 0x146c41885210666))))) (q (q (q (q (w 0x199c5f3866884a7 0x14742c483af0872 0x1e244a487790e2e 0x122c24443b78042) (w 0x25ac207828d11de 0x94c0cd89cf076e 0x1df43c489490ef2 0x28d46af8b270c76)) (q (w 0x146c5e8882f1b2a 0xa9c01085f10e2e 0x6ee3c281bb0bee 0x46420787e70bd5) (w 0x1de4290896b027a 0x2cdc4a485bf0b2e 0x197c3c4877d05be 0xa9c01081bb0cb2))) (q (q (w 0x17dc2f887170a36 0x4646e087448233 0x17c432987890f0a 0x1de44b887448377) (w 0x1e146c2877c851b 0x1d140dd86590cb6 0x1d1208cc5f10232 0x218c15381bb9b0a)) (q (w 0x1dec04a88150f0a 0x204a1dbc11908c2 0xefe4298d43140e 0x15040cd89691061) (w 0x306c3bc851b069e 0x113c4e7434f8be6 0xaf4378819910d6 0x16041bc80b30826)))) (q (q (q (w 0x46428d862f0c56 0x20ac37d40b390a6 0xd3c30080b28333 0x1e0c1db8c1b1aee) (w 0x1c5c6bb83bf0f0a 0x1e12059c64d076e 0x146c32c8b8b0376 0x6ee05983b71836)) (q (w 0x2f921a7cd850f09 0x1d141a78379940e 0xedc05981bb10ca 0x11942318c1a8167) (w 0x2ce08c80b30efa 0x4643be84650519 0x14840ab8be28377 0xe0445485890676))) (q (q (w 0x14f40db817d0cd2 0x5f628d89c10a7e 0x82146c0590245 0x22ac52c83b795a6) (w 0x2cc3c4851b0bde 0x4643be84650ef2 0x21941db43bf8376 0x2cc3c483bf078b)) (q (w 0x4643be84650ef2 0x197c1e243bf8376 0x11943bc81bb077e 0x2cc3c481190efa) (w 0x21944a480208377 0xefe0dd80b30f12 0xca40a88c970041 0x1e242df851f0a42))))))) (q (q (q (q (q (q (w 0x146c0dd8b370166 0x25243c443c5877e 0x296401081bb0793 0x146c1e285ef1156) (w 0x4640598779077e 0xf162518618877f 0x10a4211835f1851 0xf142b5851f12d6)) (q (w 0x2cc3c4802105be 0x2cdc31a863b1b2a 0x4641df81bb0a36 0x14840f4825286bf) (w 0x33a41af8151139a 0x146c2f7825d1676 0x4641df84610166 0x97616f83c484a7))) (q (q (w 0xd7e2b587890042 0x357c16382c3128d 0x273c09783cd002a 0x1484199814d0336) (w 0x17cc432835f0a3e 0x1c5c1df846104a6 0x6ec59b80b30232 0x25c43bc40b38a36)) (q (w 0x6ec180834e8233 0x2ce05987450a36 0x1ff20cdc81506f1 0x26e401041bb85a2) (w 0xb0e4dc874c84a7 0xc063a588e50f6d 0x36143a6434f8672 0x22fc19c8b9a86bf)))) (q (q (q (w 0x1eda1bcc51b1b4e 0xde43a583bf9b0a 0x844a48d3f07a6 0xb7c18043e18076) (w 0xc0601d80211292 0x100612c80bf1889 0x1c40928be706f9 0x35c5a3805500b2)) (q (w 0xf4c1f083010c6e 0x18d431e863b0076 0x17c46ca851b166e 0x36143ad43019a7e) (w 0xf4c18087ef06fb 0x77400c43019a7e 0x146c31b86071b2a 0x17bc13341dd8076))) (q (q (w 0xf86185883909ca 0x2d1c1a980590516 0x119c0ee80d702fe 0x34fc28d84ef0d8e) (w 0x63c22e417f8602 0x10542f582bb0c7e 0xc1c1cc80d7049e 0x34fc28d8b3702fe)) (q (w 0xa642f7864682ff 0x17a422684490517 0x36441f588f713be 0x25243db42bb8a36) (w 0x23f41be44058fde 0x2b415d44079b56 0x2cf42c28d3f0602 0x101a20dc17f066e))))) (q (q (q (q (w 0xec010883102a6 0x1c1a203c17f066e 0x101c3f7875713c2 0xec010883102a6) (w 0x101e0bf8d3f066e 0x26408d811d0515 0x282c2f48407013e 0x5ec1f588f713be)) (q (w 0xc420d86690a82 0x2cf4418858502a6 0xe0418283371102 0x34fc05684ef0a36) (w 0xc60bf80090602 0xdf416f8949069d 0xcc37e88bf080a 0x146c01888a9152a))) (q (q (w 0x5fc004800b1a7e 0xfaa005c03b0042 0x1b7c36340319b22 0x19ca08dc51b07a6) (w 0x78c56f411d9b0a 0x20bc15d897b0b06 0x121428d811b023a 0x362c3ab411d8016)) (q (w 0x1edc01d80210236 0xd7a08ec0b3023a 0x2c04a87c50236 0x2c08e8ca90076) (w 0x1c6c0cd411d8166 0x2cc005811d0cb2 0x1c6c5f68b4a8017 0x10545b5411d8076)))) (q (q (q (w 0x146c1838a95049e 0x17a4229829e82f7 0xfac4ef82f702ff 0x794056851b1b22) (w 0x116a0cdcb3d1062 0x17c42fb863b0522 0x146c29e85410576 0x2cf441881e50336)) (q (w 0xcdc007419b815a 0xcf448a854083c7 0x884039855506de 0x146c231874f0fa2) (w 0x148431a817a8517 0x31320bdc5f10a36 0x5ec1d58bd1058a 0x3d46d9828b07a2))) (q (q (w 0x2cc005819b0652 0x1d3c6e087d082f7 0x17c441786550faa 0x27604e87d48337) (w 0x35a145c3cd191d 0x1ebc19988bf03ba 0x8428d832911e2 0x15542dc41dd8076)) (q (w 0x2d1c0ee8b3d0ad6 0x1f443a782210b16 0x56400486688523 0xec59e883103ca) (w 0xf8460741e59b2a 0x7940ee846700b2 0x36540cd82911656 0x1c20eec51b164e)))))) (q (q (q (q (q (w 0x440048c03070a 0x146c5938d950516 0x134413341e588ca 0xa460078c028517) (w 0xaee03985550325 0xbde3db8d3110cd 0x8415d88f10e95 0x1484194813d05ee)) (q (w 0x191c47b85850a3e 0x137c32a8465015a 0x56c147828b0522 0x1abc32a81e50a82) (w 0x36546c881dd08ca 0x2c0bd819b0a36 0x2ea20eec0b30076 0x22a42c28d9111ee))) (q (q (w 0x1eb43aa8329167a 0x7743de82df08ca 0x2b401d80210a36 0x274059817b0336) (w 0x17743de419b8016 0x66c04a82c283bb 0x2cc01d802102f6 0x2f946dd811c812b)) (q (w 0x146c32c8575187a 0xec129874e823b 0x1d2a0cdc46502f7 0xec01083b71372) (w 0xee0cd811d013a 0x25401d8bd702f5 0x2cc08d800b0166 0xee1cc832a8017)))) (q (q (q (w 0x2561f38c070a1d 0x170a059c4a3131d 0x296469b8b8b0066 0xb5208dc51b10ca) (w 0x34413b411d94e2 0x2224005417b8496 0x7962638afe8337 0x10c2129c5bf0a41)) (q (w 0x9f2145c40d08c2 0x148441883331616 0x31c3db428f8a36 0xaee17d8d188523) (w 0x33a444185e704e5 0xc6a139c2a71396 0x87430c82d90ada 0xbde0a8827c8587))) (q (q (w 0x1eba180c4eb14c1 0x168455041dd83ba 0x62611d8188860b 0x5400c83171575) (w 0xc1e25b84b5001e 0x30a2081c1030229 0x20c208ac5a31a7a 0x39c6b1431791f2)) (q (w 0x8ec13d80030312 0xcae43887c481cf 0x2fca19bc64d0411 0xd34191434f801e) (w 0xede172875a86bf 0xc5447287e11569 0xf86253875687a7 0x33021e9c3d30ea6))))) (q (q (q (q (w 0x63c2f8853f0b7e 0x1bb419380d70646 0x63c06989bc831f 0x232452a418f9b62) (w 0x63c58f800b04f6 0x2c13d818f198a 0x30a20c7cdb1163e 0x17dc2f8843304ca)) (q (w 0x9b441844078a36 0xccc163426d8872 0x285c20385e904da 0x106e0c785f70a36) (w 0x103c2fb8c0f04d9 0x9b60c7841b06a6 0x9b428d84070a7d 0x2f440c7841b00b6))) (q (q (w 0x54463418f8042 0x27409e8b9884db 0x15541108dc1032e 0x146c5e887d100e6) (w 0x98c5b543538be2 0x188c59e8521084a 0x25aa203c51b0c36 0x454163840f075e)) (q (w 0xb1e28d815504c6 0x1f12059c0b306f9 0x2c059837d9112 0x29b416385210ad6) (w 0x146c056800b04f6 0x2daa059cb51080e 0x2f6420680d70496 0x2d4431d86350166)))) (q (q (q (w 0x2f445298b1f06a6 0x2ce2f8840706f2 0x122c059893f0e9d 0x17dc5808b1f17a2) (w 0x9b2059c021031e 0x360c601418f8032 0x11020bec51b02fa 0x14a43a5874d138e)) (q (w 0x3704197426d8ce6 0x8458f80b304da 0x2c7c136800b06fa 0x1f12163c0b30042) (w 0x17741df43539b0a 0x9b416381dd06a6 0x2f440108b1f0166 0x776693845a8167))) (q (q (w 0x2be40ab81e31061 0x3fa0f1cd95058a 0x7840198ac312ee 0x14844188bbd09fe) (w 0x45461481550496 0x78c1aa80d908a6 0x2c9c440863b03ba 0x2c7c05686551b2a)) (q (w 0x146c2f8800b04f6 0x2c0441780b30042 0x77628d83168167 0x5541318ba516d5) (w 0x5f41c2841703ba 0xa9c53680111902 0x5f6005827b0a36 0x160425b82690c65)))))))) (q (q (q (q (q (q (q (w 0x180c55d41dd9196 0x78e525862f0b4a 0x78c257861d1aa5 0x20c459e826304d2) (w 0x5f460c81dd0676 0x9ec53680110012 0xa9c640851b0016 0x2cc23385ef1b66)) (q (w 0x119c69f86af0042 0x25b43d7417d8166 0x8408d874f00e6 0x46e0be80b308c6) (w 0x11843de88890e9d 0x2cc08d84650016 0x350415e8b7682fb 0x86417b8d3702a2))) (q (q (w 0x840be82a70a36 0x46c23287d10e56 0x251c626417d8166 0x4f417c88cb14b6) (w 0x88428d81970626 0x17bc3a780730aaa 0x46c2328021054e 0x9f20eec17d0166)) (q (w 0x65c18a813d059e 0x1d3c03985550442 0x119401081dd02fa 0x22b20f1c0b30236) (w 0x7740f188650a36 0x776059811b0042 0x8407f805f109d 0x2c23087bd01c6)))) (q (q (q (w 0x77c059811b08ca 0x27cc6068b27022a 0x1cac13989cd02a2 0x46c059846510ca) (w 0x239c0d541158042 0x34441580d70e0a 0x84172811501a6 0x16ac059811b08ca)) (q (w 0x4560ee809d02fa 0x4540d5cdc10e9d 0x5f4059811b08ca 0x6aa08ac1dd013a) (w 0x77404e8115054e 0x8408d846502fa 0x125c42841158166 0x5441298b508237))) (q (q (w 0x8443281150a36 0x6ae00a834e82fb 0x16002847d01fd 0x38c13d80030a52) (w 0xc360868d0016 0x374c3a9800b04f6 0x38c0cd86271462 0x1f120cdc1150016)) (q (w 0x66c3a68d850d4a 0x25b43db419b822a 0x4546c280731a7e 0x7760cd80b308c2) (w 0x45424e8d3f127d 0x66c23081dd0e96 0x5f60be81158166 0x2cc0a8828f124d))))) (q (q (q (q (w 0x5f44e58021054e 0x2f1a059c021022a 0x63a08ac4c505f2 0x1934486862f08f2) (w 0x16040b0417d8c02 0x196c39388270412 0x77647787b68337 0x2e059881f0015)) (q (w 0x2ce25884b9031d 0x820efc15b0a85 0x3b422b41e3854e 0x6643c24253882a) (w 0x98e5e8874e8333 0x1d6a134c2fb06e9 0x11442f8426d8c9a 0x752136c60d04da))) (q (q (w 0x2db4366427389c2 0x17744e3875a851f 0x2c26881f4854f 0xaf65e7866683eb) (w 0x2682163c3391385 0x128c3ad42f794fe 0xd3e24e874a862f 0x821a9c4ed1afd)) (q (w 0x13b404b4375925e 0x1a406480fc812f 0x59c0b4858e86f3 0x12740d9896e82d3) (w 0x6ce3a980c712ce 0x28121bec0c31459 0x2ec576802105ba 0x28441b86cc875f)))) (q (q (q (w 0x1a4031837f0ce2 0x2a44194836f160e 0x1c3c3a98747075e 0x10ec19e83970916) (w 0x2861a7849106aa 0x1d3400384a316c5 0x28600587590142 0x1d6a1a7c2dd1411)) (q (w 0x1c3c3a3811d14e6 0x1c3c53983b6875f 0xebc05088ef0eae 0x1d1c21d834f0042) (w 0xf64477875709ea 0x2d8a1d7c0a109f2 0x6cc1d7874d01ca 0x13e41ec84f50e8e))) (q (q (w 0x28600587590142 0x130425f888b04e5 0x1c5b140e58e1e 0x259c58c84f88367) (w 0xf82139c49d018e 0x36c34784bf1af6 0xebe38787530e8e 0xebc3a2830b0761)) (q (w 0x2bb40fb80fb00b6 0x10c454884510176 0x18c1b384f90916 0x2843a885ed0e1e) (w 0xd3c01084c5067a 0x1d2c206875b0e8e 0xca40d9874d04e6 0xf9c539875684e7)))))) (q (q (q (q (q (w 0xcf4387827306e2 0x6cc1a780210e9a 0x2572139c75b0e8e 0x9cc1b7836b14e6) (w 0x1c3c3a3834f0042 0x6cc3a6875b067a 0x2624072874a84e7 0x1d5c0d9874d0eb6)) (q (w 0x9cc27a848b112a 0x1a7c6b78cac8367 0x2a0c1ec83df10a2 0x128c47784f905b2) (w 0x2843a881b303ee 0x2b443a38753067a 0x1a3400240a18366 0x237427781ed12a2))) (q (q (w 0x1d1c294800b08d6 0x1d3407187570ea6 0x1d3a002c2fd05f6 0x102454489a70d4e) (w 0xd0c4fc84470bae 0x1d1c00287511b9a 0x1d3407187570ea6 0x2d6c3a382d4800b)) (q (w 0xce436641b387ba 0x9ce26a8d8683db 0xd9e2ce84870c89 0x149a1d7c9490e95) (w 0x7240aa85711242 0xefe27587208763 0x1d1c54686db0762 0x1d1424d85ab0e1e)))) (q (q (q (w 0x8459d85770546 0x194c1c9874b075e 0x2b421d7c65311e6 0xebc3ad43b1898a) (w 0xf864a68756875f 0xebc1f044078e96 0x31ea204c74b0eb6 0x10241c0800b0e62)) (q (w 0x1d121d7c3af0eae 0xc4417c873710be 0x843a682e5168a 0x38c5c387448813) (w 0x216c3a2441781b2 0x1d5c2d484a71106 0xbe432586470ca6 0x1d4c1db878d0622))) (q (q (w 0x132435e83810016 0x13145ad87530e8e 0x1d6c1c9840915a2 0x106e1d7874d0042) (w 0x342c32981c91435 0xedc18883d305f2 0x106c15187450576 0x2b4426284c90d7a)) (q (w 0x1c3c3a9874716b6 0xe4c1d780210e9a 0x132437043d38eb6 0xb7c251819e8837) (w 0x1d6c49983d28847 0x3041a4844487a7 0x105c20e8b5b0196 0x1d441c987531282))))) (q (q (q (q (w 0x1d6c24d84030016 0xebc3a683d30e96 0x32e4c2874c8183 0xf4c3a580c10176) (w 0x194c1f040c1875e 0x139c1e88bc11022 0x1d6c49582c503aa 0x821a4c0bb0182)) (q (w 0x2f642458b45033e 0x2ec38784eb0cce 0x1d6c1a4874b05ca 0x32c204874a8693) (w 0x32e17288910176 0xc4417c865319f1 0x36400583b71422 0x1d6c065834908c2))) (q (q (w 0x101c3a5849b131a 0x1d6c065834908c2 0x752065c0bb01f6 0x1bdc57d846f0b36) (w 0x238c1eb83d90c72 0x1d1c329894b11d2 0x1d5c24d843b0e1e 0x1d6c3a58753129a)) (q (w 0xd263a580c1156e 0x2ae1c584e10155 0xebe23c84e903a9 0x1cec5ec80ed03d9) (w 0x2b6c51380c1075e 0x82065c0cb0692 0x123c27a41ed8496 0xd261d8875a8497)))) (q (q (q (w 0x190a1d7c6531769 0xec62cd865315ae 0x181c32985630c8d 0xec63ab83b103aa) (w 0xedc1d881b309f1 0x32c3a68349062e 0x82060c75b0182 0x1143d941b392ca)) (q (w 0x31415943178fd2 0x2ca40e58d1e8693 0xb6e16d81d9062a 0x37c06d801f0cdd) (w 0x129c07d8101022e 0x85415c81b4803f 0x297c00f89030622 0x8200fc2e50226))) (q (q (w 0x9d401041178292 0x9d63fb80208293 0x82151c2a30041 0x9e4010427784ee) (w 0x35612a80d484f3 0x82068c0d10041 0x34c010426b84d6 0x53e0a7802081a7)) (q (w 0x82150c2a10041 0x9541784247848e 0x986130802085e3 0x82132c2650041) (w 0xbb401042498492 0x5460a8802085db 0x820aac1550041 0x954157415782ae))))))) (q (q (q (q (q (q (w 0xaae12a82aa855f 0xbca0acc25502b1 0xbbc01042f384aa 0xec6432802085df) (w 0x821e8c9310041 0x95437843d391aa 0xd5e1ab802087c3 0x82203c8af0041)) (q (w 0x28040104409941a 0x10764f88020882f 0x82212c9f30041 0x29cc010443d9446) (w 0x110e53d80208883 0x82222ca130041 0x230c010444795ba 0x113657680208893))) (q (q (w 0x82228c25518b1 0xbfc0104245848a 0x114e51f802085ff 0x8223bcd2f0041) (w 0x25f40104479999e 0x121612a8cc28903 0x82243c2551b19 0x954312426f84de)) (q (w 0x131e60a8020891f 0x82276cc330041 0x9546e544f398c6 0xf8e1f1802089fb) (w 0x82280c7e30041 0x2ccc010412b8256 0x2de05b80208a1f 0x8212ac25517cd)))) (q (q (q (w 0x1b74010451d90aa 0x150e58d80208a77 0x822bfc7f90041 0x9f4010458f981a) (w 0x5ee0bd802084fb 0x820f7c1ef0041 0x2c3d840218432 0x4fc12f42198f72)) (q (w 0x3c407586e28b4b 0x170e47787c48b7b 0x149a2e8c4290be1 0x174e2bb85cf0746) (w 0x175e10c85dd0f7d 0x17be30482490bd5 0x182e22f840d1035 0x2ef2307c4250a45))) (q (q (w 0x324450a80a7179a 0x117c43a84d7081a 0x186e47787ec814f 0x187630384e10c85) (w 0x303a14ac5dd0529 0x117c5c08bc11aea 0xe7c2b84625881a 0x15c616f86171652)) (q (w 0x472314c269198d 0x1d3c1db84f50992 0x175430a411d8e9a 0x17640af802e8bab) (w 0x97c12c813f0282 0x57e25a83ac827f 0x6ae208840f0355 0x18ce4a385bf1325))))) (q (q (q (q (w 0x149a31ac0591475 0x97a31bc57902aa 0x108c3f8463d818a 0x146605e85188847) (w 0x37465989ef06c5 0x3ea31fccb910f2 0x18465c863f0a32 0x128c3f8451990f2)) (q (w 0x1d1c08e875a8c7f 0xc4416e8478823b 0x1d643878bc705f2 0xbc42224479808a) (w 0x6dc0e084b9121a 0x1d645e38c6706a6 0x18342ee867316c6 0xbc63a6830b0e1e))) (q (q (w 0x13bc3ad84a30239 0xbc44458352823b 0x2d8c3ac800b178e 0xc2c30685dd0ce6) (w 0x195c5e542f18e9a 0xd4c29c874a86a7 0x14542fc875b0546 0x195c32486470bc6)) (q (w 0x4743a784df056a 0x5aa222c30b05e2 0x2f40b5c8d90996 0x2b3c1a18ab103ee) (w 0x6e43a589790d2e 0x19242c584450eb2 0xad432b8751176a 0x1d34185827b0e8e)))) (q (q (q (w 0xbc408e874f09be 0x2f144d4839a856b 0xc743a888d90686 0x12ac2d985af0222) (w 0x6d416c84730572 0xc5410e82150622 0x9ec3a38753055e 0xb942b4874d0832)) (q (w 0x9d428e8b40888b 0x6d415b887d048e 0xc5410e82150622 0x9ec3a982e5088a) (w 0x30dc3ad87570616 0x2d8a15ac569056a 0x1a5c37b42b7852a 0xad43a2444585c6))) (q (q (w 0x25e42228d0b0957 0xbe4347865716e6 0x1d4c17283110f9e 0x1d3c20585ed0e8e) (w 0x2d72205c2b715a2 0x240c54180ff03e6 0x10cc24582d9057e 0x1d6c3a38753017a)) (q (w 0x117c20680bb142a 0x13644d280d901f6 0x185c2fd82c2888b 0x1d1c3a983b71206) (w 0x195c3ab42c38eb6 0x23fc289848b0586 0x1141f8812709ba 0xb0e222874d076a)))))) (q (q (q (q (q (w 0xbe4289c65716e5 0xadc62f82bf0eae 0xb0c37b84450e9a 0x41608281108587) (w 0xd0c1b583290861 0x6ac4e88751159e 0x25e41eb83f503aa 0x446222874d0586)) (q (w 0x25e408884df0a15 0x10ca088c6570586 0xdae21c83a30356 0xdac05d82b513fd) (w 0x1d3416189790bda 0x137c5d042b5888a 0x1d5c15a8c5f0dee 0xadc16189790222))) (q (q (w 0x12aa088c4450e9a 0x44418885ed000a 0x16222874d056e 0xd0c44c8bc502d5) (w 0x162c2ca8751159e 0x102c26286570c92 0xc4417c81f3000a 0x1143a383b71206)) (q (w 0x16222874d056e 0x1d3c022843b0239 0xee45684111800a 0x185c2fd84f905aa) (w 0x1d1c1db84a3023b 0x5ae30680050e9e 0x39607284c118f1 0x2ec5478565086d)))) (q (q (q (w 0x364034806301f6 0x12442628abd13ee 0x2254050848b0942 0x1d5c59a83e711de) (w 0x10343a3875301ca 0x5ac3ad81110e9a 0xa3a002c0050e9e 0x13a407980ed18f2)) (q (w 0x118420683c708b2 0x206a050c0050eb2 0x103427184e918f2 0x396002875908c2) (w 0x284072826d08ad 0x143ac8461081a 0x32c23082628143 0x28600287590142))) (q (q (w 0x143ac846517a1 0x1d6423c80c08197 0x1d3c050874d000a 0x19645f240cb8196) (w 0x44605082f081cb 0x1d44088812d0e89 0x1d3400287590016 0x28606584c50142)) (q (w 0x2840608bcb0e9d 0x1d3c32a80050eb2 0x143ac80a10182 0x2860258c46800b) (w 0x30600289890e95 0x19cc32884d70411 0x109a065c0050e1e 0x1d6c002874b076e))))) (q (q (q (q (w 0x304065c74f0196 0x126c2ca893e8183 0x446002874b0eb6 0x1d2c3ad89490639) (w 0x2aa4309412d800a 0x1d5c46e894e82d7 0x15ac28f85430652 0x2704101894902d6)) (q (w 0x14f429f833d025a 0x146c06084c50222 0x1d2c3ad849b0016 0x123c2034111800a) (w 0xf9c2db856b171e 0x168c104875711ba 0x1314387858b0b2a 0x444005851b0182))) (q (q (w 0x160c2478b8e825b 0x80c4e081c7063a 0x2b2410483031b12 0x2c06084c50e1e) (w 0x4b428d853f18da 0x16da088c4ef0222 0x444065412d87b6 0x5ae17c85fe8223)) (q (w 0xca428b88c50b6d 0x27542d6835884c7 0x734188426d88c6 0x2e8c2ed8896839b) (w 0x9fc563428f819e 0x9fe2f084550a16 0xad624684990c71 0x1d4c31c83b714e1)))) (q (q (q (w 0x1d6c540875b0e8e 0x143a5843b0182 0xadc564893e856f 0x3043a38753056a) (w 0xad6002874b0876 0x37345978263046d 0x4443a88ac90eae 0xad41ec80c10782)) (q (w 0x3044a5875a8183 0x143a582b507b2 0xa9c3a540c18196 0x306060874d000a) (w 0x9b2065c93b0529 0xa52088c00b0716 0x17143a54263938e 0x31c060848b000a))) (q (q (w 0x19e2136c0050e96 0x31c07d81010082 0xed4002874b0ea6 0x1d6c25b84af03aa) (w 0x756060848b04da 0x27ac2ba8367080d 0xf5c1f387570c9e 0x304245870f09f2)) (q (w 0x1d6c30081d50e9e 0xb7444941d584da 0x1d2c153c0cf04db 0x30424581d5000a) (w 0x10841ca896e800b 0x75646782768183 0xcfc57b8b53066d 0xc1a15ac00b0c9a))))))))) (q (q (q (q (q (q (q (q (w 0x155c03242b7895e 0xb0e25b885c80cb 0x344216ac4dd0a21 0x1a3a178c71f0016) (w 0x1144317430381b6 0x12183c6011306 0x268c30b433f8f46 0xbfe17f800486d7)) (q (w 0x28a4621438b859e 0x8f411f8141027e 0x153c12c825f0bb2 0x8fe24d8954827f) (w 0xa0c14382fd1939 0x4ae0e4812b0472 0xe8e06d80df0cc5 0x243c63b80430509))) (q (q (w 0x24dc33f86890746 0xede57487788087 0x1de21e3c4a312bd 0x8ec021440b893a) (w 0x5542de87908087 0x1c9c12383d10366 0x1f1411089bf0546 0x2d2218c2a31692)) (q (w 0xb3c29b40b58cb2 0x97e062825f0873 0x122c21488930f59 0x4f42ba80e50a4e) (w 0x17c421c80c504be 0x119a12fc1870cb2 0x15d429385f10852 0x19640c380b501ca)))) (q (q (q (w 0x2d409e86b8816b 0x1efc12f83570ef6 0x1205ac6590016 0x54605a80e582a2) (w 0x21c665425f85ba 0x97c31e44399026 0x34aa0a8c13d02a2 0x10e40a886590ba2)) (q (w 0x54605a80050cb2 0x1ffc1d8425f8eee 0x1c6c3bd86590f5a 0x97c0a880b5000a) (w 0x2d44cb87c4816b 0x10c40024151800a 0x264423b415182a2 0x1c9c0cd84b50f5a))) (q (q (w 0x5460a8877b0c9a 0xf9c189811509ed 0x5443de80050442 0x319a08ac0b50f8a) (w 0x2f1c0be800b08a2 0x5463268a5b016a 0x1dec25a89910f59 0x1c9c1868b570616)) (q (w 0x5f630081510c9a 0x122c0be88ef0f79 0x1c9c0a8830d16ae 0x193430080b50f8a) (w 0x2d608a864d0762 0xb3c09382930e05 0x45632e84b5109a 0x283c55c83f50de9))))) (q (q (q (q (w 0x2d432e88130c06 0xa3c2cf840682a3 0xfbc18a820d0b96 0x19742ba87270172) (w 0x5463d68151059e 0x2a5c05d81af04b5 0x208440980050c06 0x54632e8151096a)) (q (w 0x31c036889308a5 0x122c1678727024e 0x54425a87ad0172 0x208408a800482fb) (w 0x34d43948ab8822b 0x454093806d010e 0x5f440986030c0a 0x45632e872702a2))) (q (q (w 0x14ea0a8c12700d9 0x8ac0e3809b006e 0xa3c03680890116 0x12dc282872702a2) (w 0x2e404383ef0bbe 0x1eb432e89eb14a2 0xde2ba811515fa 0x1a036c1ad0009)) (q (w 0x153c0e140878aa6 0x4561b589428137 0x26aa0a8c1a90009 0x14f429f833d02b6) (w 0xcf40ef417d81c6 0x1aac17c8c8b0512 0x5f62ca80e302fa 0x66e27484e31899)))) (q (q (q (w 0xba0d4c0370f89 0x104188834903e6 0xb7408080fb062a 0xe5c1ce402f818a) (w 0x23bc2a8843f06e2 0xc06e83e7112a 0x1f720d6c0e30f02 0x1f2a0d7c5490aa2)) (q (w 0x197416141c3863a 0x1dec0228c1a83bf 0x1384273818e8457 0xf0410a8b5884b7) (w 0x281431c82d1197e 0x1c1f384f70566 0x23ba12fc551019a 0x287c31842c38816))) (q (q (w 0xd4632b83508693 0x1f0c289872f0721 0x35c19983530f4e 0x240419d436b8642) (w 0xdae190836b0723 0xc82125ca710495 0xe44190439d8e72 0xc4417c83ae8723)) (q (w 0xe443978c0f05ca 0x2f74369839d0e7a 0xc8454a832701ae 0x75616781d48723) (w 0x7545fd439d92b6 0x2f743a041d58936 0x9dc16783c48763 0x2ec09c856b018a)))))) (q (q (q (q (q (w 0x2a54190836b0dda 0x69a09cc3211982 0x2a5c00282331812 0x35c54c801b026e) (w 0xc841c88a950652 0xec409c836b0dda 0xc8454a832701ae 0x4e6369841f026f)) (q (w 0x4dc193883d01ad 0xa5419a43218da6 0xc5e14a8316866b 0x58209cc0170271) (w 0x19540fa416189ae 0xdae2748bd283eb 0x175a1c8c0f50b79 0x13640cd43b18752))) (q (q (w 0xf160058c7a8337 0x23fa058c3810161 0x49c16a440b824e 0x107e0058af485ab) (w 0x329a20ac4150fad 0x181c31944318ab6 0x10fe0058a9e8873 0x1402222c65108ed)) (q (w 0x7145754453815a 0x11560058d88838b 0xc6a1cdc56d0735 0x8b400241d183a2) (w 0x8be1178004845b 0x120a5c14b0009 0xa940024117822e 0x8ce1198004854b)))) (q (q (q (w 0x12114c2290009 0x6740024227844e 0x1de03b8004833b 0x1203ac0750009) (w 0xa84002414f829e 0x5c60b880048543 0x120b9c1730009 0x5dc002417982f2)) (q (w 0x5360a6800482ef 0x120a9c1530009 0x5d400241a18342 0x78e0f1800482eb) (w 0x120d2c1a50009 0x69c00241a38346 0x6060c38180800b 0x5620c1c1870305))) (q (q (w 0x61c1564159830e 0x1e60c38078834f 0x2df2156c187055d 0x15740de4187830e) (w 0xabe06a85b0837b 0x1b4218dc4eb1579 0x4f429144599236 0x11de09b83270d72)) (q (w 0x10d42628ad10335 0xc9419184770dca 0x35a23bc3210706 0x1baa23cc32319c2) (w 0x148a23bc47908ee 0x4dc569847981ca 0x11e2247c321064e 0x25ac2b5813704ba))))) (q (q (q (q (w 0xe24193848f0da2 0x1b9212ec321071e 0x66c21a82af08b2 0x11dc23c825d0dda) (w 0xc8c1908137064e 0x15020cdc383064a 0x80c0c0425d82ee 0xc9c09b84788303)) (q (w 0xd34191853c8407 0xabe19380d70b2a 0x6a1a6c9330641 0x31406b8bbf0d2e) (w 0x1bb200dc3210e6a 0x2cea00dc01b069a 0x6c101434d83c6 0x80e00586eb1b8a))) (q (q (w 0x80c372801b06ad 0x80e3d380d70ca6 0xc9c09b8d9f0335 0x80e10186e30337) (w 0x195c324859519f1 0xbe407f80d909b2 0xafc190435781ae 0x1cc23c432186ae)) (q (w 0xc8400d8327026e 0xee453881fe8643 0x13d417281ff89f2 0x4d442586ea86af) (w 0x35c23c85230a9a 0x1c00d8327026e 0xe0e0cd86e30406 0xc9c12e8c810645)))) (q (q (q (w 0x1cc18c43898336 0x15cc1b883950633 0x1cc18e86eb0686 0x6c23c83830aae) (w 0x66c3718137064e 0x4d4425438f8406 0x1b946e286eb0a46 0x66c3718479071e)) (q (w 0x35c09b83270036 0x195c1fd80ae826b 0x4de23487af0e02 0x12c1a18379187d) (w 0x8bc0a680048097 0xc9e2bc8b388337 0x1f41168077013d 0xb74356802e80fb))) (q (q (w 0x1ea43f4802f818a 0x48c03e808e86f3 0xab428383550646 0x115c21a8509079a) (w 0x10fc4eb864b07d6 0x179c2f4824f1856 0x20e414f82450e22 0xc2c005827b0e82)) (q (w 0xa64156831c80fb 0xc2c005836d0bc6 0x1252047c07d02ee 0x178421f89d7120e) (w 0x5dc0ad830b011e 0x31c00f407d80fa 0x168c22a408f8fca 0x8a40e3430d861a))))))) (q (q (q (q (q (q (w 0x1246b14229845e 0x23a024c287113e 0x9ca047c7a50952 0xccc293427388c6) (w 0x10345f843238aee 0x11e409e8b54871f 0x2ec45a43958a46 0xea4365896b1872)) (q (w 0xc8c058857701ca 0xccc1c783850702 0x11662ab854b0966 0x11428d83950fdd) (w 0x155c22c87c50fb6 0xccc1c7854b0aa2 0x4403843958966 0x15643c3825d0cd2))) (q (q (w 0x148c2aa815301ca 0xe04058851b0fda 0xccc1c787c7070a 0x116623283950966) (w 0x130c3f880bb172d 0x3944b585df1872 0x11de1918577027a 0x1f740d7854f0fda)) (q (w 0xe141c0839508b2 0xe5623284b30666 0x11663848daf1391 0xd0c22c448f908a) (w 0x1adc3cf44958fba 0x30c05e88c08957 0x1044192803f0202 0xe5420c8675086e)))) (q (q (q (w 0x1cc1a187a50e7a 0xccc1c787c70fba 0x12cc03f84650966 0x37043f8403f87ee) (w 0x15dc2c087ed00ff 0x1f1a01fc465007e 0x87c3f84325892a 0x1fb414982cf03be)) (q (w 0xe5401f8709064a 0x11942598333071e 0xe141c08476807f 0xfc23284b30666) (w 0x4f45aa80e483bf 0x1e1c1508298864b 0x3ec2f380d901c6 0xb9405d831105f2))) (q (q (w 0x47c1668c4e886f 0x2a43c3812713be 0x35427e82f3101a 0x2efc3848081086e) (w 0x179c61c80bb006a 0x1cf41928525143e 0xccc1c7803f0f8e 0x2e0c23287f10966)) (q (w 0x77c3f6848f0766 0xe3c3e387dd0686 0x11941ca84b30666 0xbfc3c34035870a) (w 0xac417d8cb505ea 0x326409640818fe2 0x87410a808110a2 0x1e943f289030622))))) (q (q (q (q (w 0x4b2040c7f105ca 0x125c04040a98b1a 0x2063f882e50c32 0x1b0435b83db19a9) (w 0x1a4031847d0ce2 0x1614232808081ab 0xe4c01a856b0b02 0x1fb401f87dd072a)) (q (w 0x23f201ac46503be 0x15404c87090446 0xe0412e866900a2 0xfaa01fc7ed0a36) (w 0x1646b581a110d2 0x5dc12e803f0cd2 0x16143f885590f0e 0x11e4291858109fe))) (q (q (w 0x1cf41c0896b10fe 0x12cc1c7851b0f8e 0x119401a83850162 0x208c03f403f8666) (w 0x1cc1108197027a 0x1fb428d8395007e 0x11941c280350162 0x121402283b0806b)) (q (w 0x365c12c403f8876 0x1a5416b823d1942 0x2ec2d840558d02 0x20647287d080ff) (w 0x26ba08fcb2d1685 0x54e28d812d82a6 0x47a0cbcb6d09f9 0x2e540a8411f881a)))) (q (q (q (w 0x5c40e341a180da 0x1e444ef824d053a 0x93c0ba820283bf 0x1122101c83b1072) (w 0xa4423422381ca 0xb5c459402b8056 0x9760bb89ce847b 0xa7614b88df0349)) (q (w 0x1f2a158c2a510c5 0xe941b342cd8a96 0x15ec6b6862b080e 0x12c43d742d78c02) (w 0x1eba179cac9051e 0xbcc626888b051e 0xa3e3ea83ad0982 0x4e600680130271))) (q (q (w 0x12179c3591139 0x131404d42f580a2 0x173204dc3431172 0x1662192c59b0786) (w 0x58c38c436782e6 0x5400c83208703 0xe3e25b84af001e 0x147c5ee87290e49)) (q (w 0x204c16085df0452 0x15d43068139109a 0xf601e81588583 0x5662bc822f0b9d) (w 0x1c2c209806f13ed 0xf5c1fa83fb1a1e 0x394293439587de 0x135c083821a8763)))))) (q (q (q (q (q (w 0x303c2bb83b08437 0x2a2c4768a3c8767 0x5344b043db8b2a 0x18240c785a3038e) (w 0x2b432382670c92 0x37143c442678a36 0x204461744378fbe 0xa2419e858b01b2)) (q (w 0x135c0b188b90702 0x5400781348893 0x4c00d400f8032 0xc9a00ac017001a) (w 0x5342904019829a 0xf42193c5830037 0x53c0a44477822e 0x1df41618784890b))) (q (q (w 0x97e23a825e891f 0x17a41e6863505e5 0xc2c22b893d08b6 0x11b4300847589d6) (w 0x17b433080f50bda 0x33412f4495891e 0x1e3c3d688950a6a 0xcd4017425f8f8a)) (q (w 0xcd60d8860d04be 0x19845fe8495075a 0x3dc2bf44958bda 0x11da07bc2a102ea) (w 0xbfa23bc2a105de 0x28dc14b8171080e 0x1254150824708ee 0x2b42f68661091e)))) (q (q (q (w 0x102620482fe892b 0x12be3bc80070ef5 0x12de003849b0b85 0xc3e275830b061d) (w 0xcd2261c48f092a 0x25243d6433597fa 0x22545e283ec89bb 0x1c3c587b10686)) (q (w 0xcd4202832f09ba 0x130c0278bfd0362 0x2b4204433597fa 0xa8422343ed8542) (w 0x111e0ad89e68813 0x1eb414b80d90686 0x12dc185883b0f62 0x130c197804f17fa))) (q (q (w 0xcd4150824707da 0x13e5fe8495091e 0x9219ac0e50345 0x13c13d81b10006) (w 0xe7c0df449597fa 0x192c2c585b70eea 0x131417c82fb05fa 0x2a41cb8638837f)) (q (w 0x18c422d856b067a 0x73412082cf01b2 0xc21d81bf0622 0x131424583e704f6) (w 0xe5e300889508e2 0x6b40aecc9502b9 0xc3dd83970f5a 0x1ad425341ad84f6))))) (q (q (q (q (w 0xef4054839b0c22 0x19846cc8639197e 0x11c40d6860d093e 0x1ec43db88ef112a) (w 0xc5fe81b1092a 0x17b4236804f04f6 0x31c58480fa835b 0x228c3e6827b0006)) (q (w 0x6b43d787d10cd6 0x126c08e404f809e 0x1a0c36b411d85be 0xca41d841438286) (w 0x2eec02741ad8ad6 0xe6e16b800e872f 0x4e432784c10156 0x218423a445b8c1a))) (q (q (w 0x11d62f680f509d6 0x2c54108c2b30421 0x33c0dd87f51232 0x8ec5b2811d0fbe) (w 0x11d426e832e819f 0x11b44cf80cf0792 0x33e1cb80070bda 0x8d208ec4090f11)) (q (w 0x6b631c8abf035a 0x2a045bc8007011a 0x126c27c84f50772 0x1fa401241bb823a) (w 0x6b211ac27b0006 0xc24d8a67000e 0x13d41dc8a8104f6 0x192a0d6c49b09f2)))) (q (q (q (w 0x177c1df8d1b0b7e 0x13ac23c83b10c6e 0x6ec0d682348567 0x7fc1c584ae8377) (w 0x1e3c474849b035a 0xe5c06781bb065e 0x131450d40cf800e 0xe940ac85bb1312)) (q (w 0x2b2429b84c1001e 0x6b605587390c9e 0xa540d6854b0f7d 0x10c20d6c9490d96) (w 0x73c1d081f30572 0x21cc18883150226 0x88c16780bb047e 0x6ee24d82a105fe))) (q (q (w 0x17a42f286f304ed 0x1a7c35d80d908ae 0xee40ff82a9059e 0x2a0454184f9098a) (w 0x126c53382d909ea 0x1b2c0dd80030dfe 0x6b407285ab08b6 0xea20ffc5ed08da)) (q (w 0xd940ea42358a96 0xc4c0f882830472 0xee4154869f05fa 0x13d45408a8309f2) (w 0x126c53382d916f2 0x8d436581bb0dfe 0x33c0d680e503fe 0x13c2d585ed08da)))))))) (q (q (q (q (q (q (w 0x6b62518356819f 0x7563dd81bb8f16 0x33e067804f1776 0x2b4c3ea864f051d) (w 0x2ec16787fa83e3 0x7fe150822305fe 0x313428b85770a41 0x229211ac3b50776)) (q (w 0x108400e81690472 0xcec16c8a83073a 0x2a341bf8393094a 0x8d41948abf0cd6) (w 0x1cac07282b30652 0x1e4c3e681ff0efa 0x1ebc2a580070f7a 0x2ac0f8845b0faa))) (q (q (w 0x152c00387bd08da 0x13c06787af0f96 0x5ac5b440078bda 0x30dc1bc404f8f12) (w 0x33e4c88007009e 0x6e406787c1005d 0x33e5698b65000e 0xc0a08eca330239)) (q (w 0x3ec0b4cb0f0cd6 0x9ec00182fd018e 0x1fba08ec11d0622 0x16da08ec11d1466) (w 0x122c063856b0182 0x210c1da858b0c5a 0x194430084bb1906 0x30417f87888183)))) (q (q (q (w 0x5ae05684448183 0x228c33580db0d21 0x31c07d82e105a6 0xb3c060827b0006) (w 0x1fba060cbfd023a 0x1fa2060c0c102d6 0x30605680c1088a 0x31c07d88a302d1)) (q (w 0x19441f684af023b 0x1f143e0878f065e 0x1c0dc8bfd0182 0xf3c61740c1819e) (w 0x135c6a581230bc2 0x30623d80c082d3 0x5a20b5c5630531 0x1c0417c812701ea))) (q (q (w 0x7c618887b71056 0x7c40ffc81f0ef1 0x19ac40741f185ba 0xbe417e816901b2) (w 0x49c3db878b0f66 0x10243bc82bf0e02 0x1edc4158a330f76 0x5a600380c103e2)) (q (w 0x1a3c11ac215161d 0x1de45208ce70b72 0xfb417c858b0ad6 0x18045b48c830c5a) (w 0x1e2c3d987bb0ca2 0x5a416782e50f6e 0x1ec45fe800703e2 0x1a6c3d641698182))))) (q (q (q (q (w 0xa5c06c844683e3 0x91c18882f904ea 0x1de211fc3430542 0x13bc11f8275865a) (w 0x1eb400381f10f62 0x8fe5fe80c102d2 0x8fc16782ff04e9 0x1ec40b487ad03e2)) (q (w 0x1c2778bfd0182 0x5a6556838e8183 0xb020f8c57b001d 0x195c365816982d2) (w 0x15c211fc0070182 0x195c0b441438286 0x144c4a3800e82d3 0xe540ac42758cae))) (q (q (w 0x195c09c83bf09ae 0x304003823f02d2 0x8fe50c87fa8273 0x174c00783ef0121) (w 0xaca048c65701ca 0x45c1178579032a 0x4e208bc2cf077e 0x30432b8117084e)) (q (w 0xc82067c0cf000e 0x33c00b800d0026 0x11ec19740cf800e 0x1c0dc80cf006e) (w 0x17e42b840378182 0x5d438840cf8daa 0xc2c07a871519f2 0x3043bc84d70cae)))) (q (q (q (w 0x82208bc007006e 0x2efc1124139871e 0x9a433586a114ae 0xafc48182fd1a16) (w 0x5a43dd83bf0392 0x30432b85ab022e 0x1e2c3d98723000e 0x14ac5644117806e)) (q (w 0x3142874169955a 0x345c4fd8bbf0bbe 0x1de409b84df0e2a 0x45c3d683431b9e) (w 0xdc39187b10a96 0x30432b84ef0bda 0x15e46394007800e 0xac0118a24806f))) (q (q (w 0xae330830e8047 0x6d42fe81431941 0x8f421888e08183 0x45c06480c0822f) (w 0x154351822507ca 0xb6c18a831103e6 0x13c40da405585be 0x101a060c23d04b2)) (q (w 0xe6414b837502e2 0xa8423b8791146e 0x31c11f40c9848e 0x340098382822f) (w 0x943c44137802e 0x8fe00187d50fd2 0xa3e24d895918d5 0x5762a380e302b9)))))) (q (q (q (q (q (w 0xa660a8805b0341 0x1c8a154c4e5001d 0x741804137826e 0x17b4236848f0086) (w 0xc0038529026e 0xae66d184ae8087 0x5b43e0825f0f79 0x10c15c80cd1236)) (q (w 0x24a021c0070a52 0xb06003825f82ee 0xc9c51b817f07d5 0x5dc4e78d910a36) (w 0x10e160804282ff 0x10c4c88ad3009d 0x13c4c882b8809f 0x2b4c07a807c809f))) (q (q (w 0x13c003813702fe 0xcba03ec04309ae 0x1c423483ff15a6 0x4bc2d080110012) (w 0x17b428d89cf0a7e 0x13c03e800702ee 0x281c56440118086 0x5dc5698d4e8087)) (q (w 0x1c008804319e6 0x13e4a4877c8023 0xf6c57183f5001d 0x195c26b83770bbe) (w 0xf9c4c0407193a2 0x1f613d80030046 0x123a097c5a318d9 0xae60088007063a)))) (q (q (q (w 0xb4e28d80e51245 0x3a181c77d076e 0x130432782d70c3a 0xc3e18e878885af) (w 0x1bcc0e382490291 0x146c01080e506ce 0xa741e84321826e 0x140c07b82af029e)) (q (w 0xc0c12382a102ee 0xae42ca82d7061e 0x53e0088007026e 0x104c2f7830d038d) (w 0x2b8c465818f09c2 0x4dc28d80e5064e 0x11e214ec0070022 0x18e411b83290a36))) (q (q (w 0x23bc44a848d0932 0x1f543f787e910ae 0x10ec0088007053a 0x8de0a7827b0006) (w 0xb4a14ec49b05a5 0x4400382b98952 0x8fa11bc2370607 0x8fe2ca82d704f6)) (q (w 0xc3e1b385df1855 0x4409b829d047d 0x53e0038237029e 0x165416b82b90fa9) (w 0x8dc09b80070022 0x28dc14b414f829e 0x91c150817708ee 0x8dc012822a846f))))) (q (q (q (w 0xa54197878f0f82 0xa740a78011000e 0x9c2012c011000e 0x124c25289251a12) (w 0x146c18e82d30efa 0x1ef41d687d50806 0x1c01287930f9a 0x4e2012c14f0022)) (q (w 0x4aa0a7c4d70ca2 0x140ad828305f6 0x1fa43c4858903c2 0x104c2f58239029e) (w 0x63c00e80330c0e 0x2b8c00183ab0676 0x39429085230de6 0x94008851b063a))) (q (q (w 0x4e200ec137000e 0x4ae26b86511862 0x94095831d022d 0x7409b80070022) (w 0xbe406c836c803b 0x17a40ad8283050e 0x9dc00282390bc6 0x7840f4833b0066)) (q (w 0x148c37983ab0b12 0x1c28d80e50a42 0x135c095801d022f 0x940088007026e) (w 0x3b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,792724804889280552),(3,126458065264680),(5,2040039),(7,14631420108),(8,954829647160713256),(10,1335349),(12,132506654711848),(13,129757540098088),(14,8855405545856822845480),(15,4612194983465571598356),(16,132506654711860),(17,4169432588349610565637),(18,1008922872884404264),(21,9298276037813631377591),(22,62871669742819887916654734),(23,7114080309),(24,8523413691030601826466),(26,1013429227465842808),(27,8892285518810803634308),(28,88859811125186252303917062),(29,594281042293027106009832898692),(30,887303695665373225),(31,1139477233024032821),(33,139104396042452),(34,139102516093015),(36,17613711158656704455845517227779571716),(37,1764745442952505436583216841670674),(38,855785096552194183),(39,8264961068879241986101),(42,37783064411064563088662568),(46,16711950551),(48,5838807047),(50,544961945942671367),(53,15905955972),(54,828759099466383400),(56,1085494518890553506),(58,79723788034088),(59,79723788017704),(60,75325540171817),(61,139104394944606),(62,18777455063629802973214156958652841990),(63,1013428127954141205),(64,1080987062314172457),(65,828762947890700311),(67,544997683157966889),(68,8892267504412428337297),(70,7181353014),(71,1116961435118608469),(72,8892344073302741254184),(73,12282282037),(74,7969961829218715967529),(75,932349587208978577),(77,9445201396731224711209),(78,138555176222816),(80,262464748901864310168371920935),(83,1139534415213011106),(84,508966138500931663),(85,126458535805143),(86,1966243),(87,1153045214162190481),(88,1085494518420775117),(89,1139542661952872654),(90,139104932773974),(91,1139508573870653492),(92,9335065932723589333078),(96,20771337627079957926961096561200037908),(100,626470203360503496344917671976),(101,5839167541),(103,14315803873432075411500),(104,117107988783156),(105,117107988668468),(106,18777495633398655883526955912766046217),(107,131951194325124),(114,11073388584),(115,2150150837689829395888759013261316),(116,25994340335139282386731012),(123,968374534258720808),(129,85218325659660),(130,10404369014527891750917),(131,1013428677844287623),(136,136904298946775),(138,534854480019374285745644036149),(139,5111761498442393972759918354530344),(140,116560446799913),(141,2535563671855190644037171483623468),(142,508965037713932343),(143,8486475169637701173382),(148,1013423728363749521),(149,1139537714418999458),(150,124259109216296),(151,127008761045127),(152,508963389251969065),(153,66525151658025),(154,9798992004),(155,1736867),(157,16979878009),(159,2292174759633242354063866572644372),(161,309521886191152702397740261380),(162,1315079681179164676),(163,1035927981531652233),(164,828760198978109492),(165,95118829854760),(166,11611185192),(168,828753601908244520),(169,127007888285736),(170,11611185204),(171,11074052148),(172,1153054009718054952),(174,36574175484941382082641975),(175,9335047914476721348704),(176,123710025072726),(180,139104395993172),(181,828762948696719420),(182,3763527634444456624148),(183,10847144912193109417990),(184,100617059360808),(185,127005338427432),(186,100616522227752),(187,127005875298344),(188,127004801294376),(189,959370085729984564),(190,1085494518688178231),(191,76473081454761885184237608),(192,860287595594170409),(193,1035923583015108649),(194,1035927981531652230),(195,101717039816745),(196,279256165937225769),(197,277330607474187983474303238160),(198,5838905364),(199,131956026753228),(202,71334445664062866655125668),(203,66498890031626626620629045),(204,1080963975791214646),(205,1085462629093277736),(206,101716705206312),(207,563000534983155732),(208,69520023849405603923410984),(209,6789194543930004275240),(210,828759099600830504),(211,136351858475049),(212,1139534415145074774),(213,117112150016204),(214,8389402690),(215,136354877808745),(216,131948576833633),(217,1121499673590276148),(218,3910993502292410744876),(220,123703179010133),(221,116556621946964),(222,2271904729733100517136004282695698),(223,5070909444198652135068690836611127),(225,1008906928690823220),(226,75566719199019677915766967),(227,102266259734690),(230,507949),(232,269902968419197943425664499761),(233,9150598491986426708088),(234,138552692973652),(235,4132561611055247695909),(236,892973),(238,1080980465311776852),(239,6789226072425796649000),(241,136901613223976),(242,53332421566486),(246,12013690932),(247,9298118361792853803060),(248,1139543212782469326),(250,136905305628891),(251,57181517430831),(253,3911007014740023197702),(255,116560447045685),(257,6789226060329155231784),(260,1153060607727730850),(261,131957436235919),(264,144296838723706290810587421937613758693380),(265,6789226060324322844692),(267,8302007728900404772999),(268,116556286443604),(269,8486515702584238031054),(271,8388943889),(273,828762946682650664),(275,97318524297256),(276,1085469776657268776),(277,1139528365683712054),(278,97318390079528),(279,132503030833192),(281,132503030603816),(282,1819516378978639921),(283,9335092933424390242344),(286,68723436593172),(288,3911007015290383204374),(290,9297906693159451541556),(291,12282388532),(292,12550823988),(293,68725987041340),(297,122060287959187),(298,10000326709),(299,562979093835259945),(301,131956362371276),(302,127006882062376),(303,127005874364456),(304,103916265431092),(305,712789),(306,101716839276596),(307,77380107932945221305221160),(308,1751958533391704108),(309,103916265185332),(310,50583239565332),(311,633901773380059437864664465460),(313,9187564039927376830671),(314,132506252312766),(315,846774597487591476),(316,846777896022474804),(318,8006846298077017702452),(319,5192918373956085552022920720220375),(322,88859811125191751070040070),(325,1121517267924459716),(326,8191250689517230866567),(327,563003285440004116),(328,131955623329813),(329,4026867729),(330,8322211925),(332,69520577260744911948415016),(336,101717106917416),(337,136901614297140),(338,136901614297128),(339,6174711861),(340,14966964428),(341,136351858475061),(342,136351857418281),(343,127003392000132),(344,139104932519976),(345,8892299025210900119592),(346,626472924366119513522418909346),(347,1139534415615606897),(349,8389091383),(350,9187469458837174001826),(351,1024062),(352,954863734437093416),(353,954863184144769078),(354,120411020517526),(355,972895731307413637),(356,16980517039),(357,90717293445161),(358,1035951067718557792),(362,1153045214430617745),(364,8389361723),(365,8389042221),(369,8388976657),(373,68727060791341),(374,139100906020916),(375,139100905906228),(376,981897982155620454),(377,614087780985317719877992235142),(378,7342596866141290815528),(379,34155991687203214269472790),(383,103366374359080),(384,1040450275608117380),(385,954831848600150056),(386,1153048513301045438),(387,77380587588827933385932853),(388,139104932864216),(390,1080990919196131503),(391,1085494518688899112),(395,68177841971287),(396,391859352170438697),(397,118211795796118),(398,15503646772),(400,8892371091602507464744),(401,132505447014564),(402,9445818452011172618416),(403,139103388934184),(405,1080981566702493782),(406,468430992538525751),(407,138552828133500),(408,1459212463857246212),(410,6789194543928124538920),(411,1139547609822363810),(413,116561924366468),(415,130857387352104),(418,7896026165962896482324),(420,9335115471768526487716),(421,56630687752199),(422,136905371320360),(423,5771903029),(424,8892344074404938571984),(425,136905372737749),(428,126457663250566),(429,126458401448087),(430,1135039055009685557),(431,1040440925128540292),(433,1010278759882453748156994256962),(435,1085494518957334568),(436,91815059841043),(437,118761685901447),(441,114905944981512),(443,1153058959735447774),(444,16912449589),(446,1787965339640979477),(447,15053020595190753755202),(448,4058752127206357917737),(451,15973728443),(452,8523220001058964144168),(454,62129319632937),(456,100615448461398),(460,1080982120351064196),(461,77380587593324935003783220),(465,1751936542622015492),(467,9445872495206566863053),(468,1139537163924217958),(471,136905372590270),(472,129755525840936),(473,72845824371577529225871400),(479,1153054010187808930),(481,1153040266292764879),(482,1121518367436087502),(483,138552692973661),(487,15436669071),(489,828762946817654836),(493,77380513806355788266602658),(496,100067571884085),(497,1139534964633034804),(502,9445872508398691844136),(512,19949489871648497523294214),(514,9298239993615932465205),(515,1139514621251829812),(517,1013430876934627473),(522,8486502191234995904659),(523,828762948495392820),(525,6510272591),(526,1022420481855488052),(527,9445859002551438655694),(529,9298275971834409558036),(530,1022418281489924148),(538,999917328870719671),(539,9298194941127789568041),(540,132507057742014),(542,9335137990865302339636),(543,9298285040065083850942),(544,1139543211305615412),(545,1139542110049198132),(546,139103321735220),(548,633893310124036406324792582185),(549,34088551882759),(550,7859209280796557885492),(552,12685008949),(553,8855455086004157857844),(554,8855509139100526166206),(556,9150233644884560773190),(569,68726724984891),(572,124257967702056),(574,218257487446025),(575,1122326),(576,1139543212379357236),(577,1013430877135978650),(578,6789203541231573303336),(579,105016045436981),(595,1819516378978680887),(597,15053011584692426702852),(607,1139543211775852706),(608,139104395911375),(611,77380587593326032367927348),(613,162182394429446),(614,999917328870793351),(617,140754468741339),(630,101167351103496),(633,139104932519988),(637,75566756056459235562979490),(638,83023128199221),(647,132506319167540),(649,132506252337342),(652,4169441595551012896809),(654,959367887646138420),(667,16980517052),(684,5838921781),(687,66527634972742),(688,1013431976379195590),(691,126457663250599),(692,123709488275639),(697,56630687858729),(708,1135039063399170220),(711,950360687451996212),(712,1648379043718479918),(713,1648378493358686254),(722,270245117720600596),(723,16778911919),(724,1080995317645164718),(736,1135023661913899049),(745,1153054009516753060),(746,68726724984883),(750,16979255381),(759,124258908332084),(762,1139548160853287132),(773,8302025744948517314766),(775,882806693041438772),(781,1117024657037074524),(784,12684501033),(786,1139534415213011094),(787,53332153065494),(788,32038858757263131979063300),(794,896320791733747847),(795,132504305901620),(796,32040039506532928642973762),(799,1135043453593067613),(817,1751936540138848260),(819,9187478468785342161058),(820,117661570228358),(821,450567),(823,1823994134176776196),(827,34156065505706355766706198),(829,140752588759103),(835,3350821),(837,9224444012877531635902),(838,3252519),(839,222655533957126),(841,3350823),(843,132506252443793),(844,1220630),(846,1819512527466643500),(852,14794766178158820032578),(853,130857119236286),(855,16711950520),(858,3318085),(860,56628540153892),(861,3691372566),(864,14610298737421724516418),(866,3006815),(868,132506655056079),(869,1135033558257049705),(889,124259042361493),(895,1035927977974374454),(904,1130507972356915350),(906,140754267414711),(910,118209782366374),(911,1117012568181407864),(918,1139534415213011092),(921,986406527840714899),(922,14832082997),(927,139104396042430),(932,122609238196278),(944,1153054011731747021),(954,508967238012370989),(961,14831984737),(973,1139534415077974057),(975,11953958580309222031364),(979,1116972980930379896),(1024,972895731106570438),(1027,3911007014740023222278),(1028,1153060609002791125),(1030,5838921748),(1031,34156065411124715673796614),(1033,1153060609606951132),(1036,34088551882774),(1037,8117549295912521187534),(1039,450613),(1041,1139534964834541732),(1043,139104932954332),(1045,7583793169),(1046,139104932823228),(1047,16980582616),(1049,118761685926038),(1051,990910129816895621),(1052,101167352037526),(1053,101167352135830),(1055,140754468831420),(1057,139103322210492),(1060,626473224678613069076175126576),(1064,262470492037476332793191841836),(1068,100617260679318),(1073,16980582584),(1077,9335052421375286984858),(1078,116561924366471),(1079,139103322153148),(1080,8389533793),(1082,123709488275606),(1083,68725651447861),(1084,335877),(1089,16912982191),(1090,954842291477291049),(1091,32989040255012),(1092,5838921769),(1093,139104395894989),(1094,1017933926738911410),(1095,68723033915428),(1097,414377898989232148),(1098,7584096350),(1100,33249297426088228964261943),(1101,108308875313222),(1103,34088551882790),(1104,140754468847838),(1105,7583752239),(1107,139104932864213),(1115,549702808171324465044328824902),(1117,8389402704),(1126,68723637919792),(1135,105016045478050),(1136,68726724927508),(1138,7583793193),(1139,1450044),(1141,62125628530726),(1142,1153054011731607725),(1143,7584096348),(1146,8389115957),(1147,138000387637410),(1153,1024048),(1154,62125158744072),(1157,62128917102633),(1160,68727664943149),(1161,434184),(1163,1237000),(1164,3691421701),(1166,1787965337157812228),(1167,34156065411124715673763846),(1172,5839020054),(1173,1237012),(1177,8389402677),(1178,139104932995279),(1182,137454927200439),(1185,32989040254996),(1186,68723168157716),(1187,17181663422),(1190,68727060832341),(1191,508963939007643716),(1192,1783483730447679532),(1193,468430989786751023),(1205,1062973771504853198),(1206,696328),(1208,696361),(1209,1117016417612955768),(1210,1139548159443697837),(1213,139103388934308),(1215,1823994136659910662),(1221,1139534415682830498),(1224,5704704053),(1226,15973703870),(1228,368681),(1229,1080981564084789286),(1230,1139547059529613432),(1231,16912310325),(1239,124259109470341),(1240,57177826205734),(1241,47833453879334),(1242,8389058613),(1243,67707520536675951590867080),(1244,434217),(1245,990909030103941253),(1247,1548336),(1249,972895731307806868),(1250,77380476295804113891409942),(1255,15503769766),(1256,132506655138011),(1261,100061397295158),(1263,105015642783906),(1266,1013428677710028948),(1268,9445818455307559731362),(1270,127008760733831),(1275,8191322758102626467848),(1277,1153043562075881634),(1284,47283429670965),(1288,14228299911),(1294,138553900974141),(1296,34156065519223753128034359),(1301,140754468716734),(1302,1787965339640979460),(1304,6510305367),(1307,105015642783865),(1308,7584096341),(1312,4161200147),(1315,1117015317564457080),(1318,13221855373),(1320,1139543211977179324),(1321,138553499295951),(1323,222655533981702),(1325,140754468593854),(1326,1153060607996166317),(1329,335894),(1330,16912310332),(1333,1117010915222388856),(1335,1220616),(1338,139104396099806),(1340,139104395968702),(1342,9298127387684947132540),(1345,8389361709),(1346,727940178971584252433408524311),(1347,88255421988844984502124548),(1352,990910129817288852),(1355,335892),(1356,57181114761233),(1357,3691323399),(1358,468396903785209861),(1361,990910129816895557),(1363,968378385771675814),(1365,76170591758970140204089492),(1366,139104395993295),(1367,9335169515514951745656),(1372,981902380337037398),(1374,999917329072046230),(1376,8052379083141750634639851750735876),(1378,999917878961684551),(1380,16980517084),(1384,8389402718),(1388,1576312102623821902),(1389,1121517267924459668),(1392,1080987069898653895),(1393,127008761372879),(1394,468430988847120391),(1399,139104194666718),(1401,14966071376),(1408,16712081624),(1410,131956831232041),(1411,57181114851396),(1413,1135039063399170237),(1415,1819516378978639918),(1416,468430992672825423),(1417,16948995736338036867776265537529626628),(1418,56628540227631),(1431,62129319985231),(1436,15839584420),(1437,16712081592),(1438,15839584452),(1439,8389402701),(1447,855785096552300583),(1453,68725987041367),(1456,5839020087),(1460,139103322169534),(1461,137454457340082),(1462,990910679573217413),(1464,132506655047886),(1466,136904298897592),(1469,434198),(1471,14831853648),(1472,1139534415213011140),(1473,139104060448988),(1476,1153054010657718447),(1479,139104060407996),(1480,136905372655829),(1481,66528037576771),(1486,16175128711),(1491,8120721449),(1493,119859250946183),(1496,9445872512798148714616),(1497,140753462108350),(1503,163857),(1504,972895731106570390),(1506,6912925715),(1508,1040453574143393927),(1509,140754200305877),(1510,999917878962176135),(1511,122609976647877),(1512,16711950552),(1516,1121518367436087431),(1517,136905372737751),(1518,139104396001444),(1524,180241),(1525,32039855025576994484535337),(1527,68723168157732),(1532,4612235519711314026566),(1534,131956831363177),(1535,1080963973643952181),(1539,1237033),(1541,495453140528414807),(1543,119861063303365),(1552,120410953269398),(1554,1315079681783144452),(1555,1747425245675167748),(1556,1157556511042060466),(1558,139104932970718),(1560,139103724904655),(1563,16980385975),(1573,508967238012510256),(1576,3911007011441152794630),(1578,4058752127205888040982),(1582,1040455773166289031),(1584,119687567288493311217205314),(1591,463904850171043881),(1594,743151116342337544),(1601,139104194666711),(1605,47833453936695),(1606,2287666511357753499685),(1608,1139534415213011077),(1616,68723436593188),(1621,57181114834952),(1623,2271793298505211346592742542278665),(1625,1842020080779714564),(1628,7584096333),(1631,508963938873499696),(1636,8389492795),(1638,8389484597),(1642,11953958580309893677126),(1644,468400752277233669),(1646,122105344938054601393897476),(1648,16175128774),(1651,495453140528062471),(1653,139104395968695),(1657,16175128742),(1658,9335169526507517182054),(1659,8818012098223959105577),(1660,633898146381248673390049542278),(1661,1139537714419056815),(1666,126457864577158),(1669,1819512527802261548),(1675,140753663410351),(1676,8389115963),(1677,12819202210),(1678,319495),(1680,8191322758102626467881),(1681,1819512527668027438),(1686,139104396042404),(1689,633892399334489998594207571990),(1701,75566719199019676841803926),(1706,1135007721545826428),(1709,103909553528885),(1712,9150661540731674001528),(1715,72846303851796762539081878),(1720,1153054009650938018),(1724,140754468397151),(1725,222108462850094),(1726,34156065550755547723612215),(1737,1139537714419040418),(1740,1152978686124417079),(1742,1842008535035191302),(1745,1080963974248079414),(1748,1139537714418983074),(1751,136349106503689),(1759,140753663287471),(1760,8389533737),(1762,56630687752233),(1764,77375089842022193840971798),(1769,794701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610896 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c104858102c1 0x4dc3288c310172 0x2e601281b9000e 0xcba09cc31d000d) (w 0x7600e80b90606 0x2e632b8aad0735 0x33cc048819d0641 0x1c00e814f93a2)) (q (w 0x13da008c0250022 0x32e451083dd0992 0x5dc679401d9462 0x4416081fe804b) (w 0x8ec314888e82c3 0x4e60b08138833b 0xf042c986c515b1 0x2e3c10a856b0b6e))) (q (q (w 0x131418684071092 0x154447788950916 0x1c294813707ce 0x443d7843b0f6e) (w 0x1ebc0ea81610c02 0x1ecc00e41b98022 0x1eb43d787b70f16 0x1c0b082370ef2)) (q (w 0x1eba0dcc0110372 0x440dc87bb0376 0x7a6516880e8373 0x4ac08b41ff92a2) (w 0x584003813709ae 0x4409c87790372 0x30c415b8d92822f 0x6e43db8007026e)))) (q (q (q (w 0xeac58541b98022 0xafc17e8676846f 0x6e43dd823f81c6 0x1de43db878b0f66) (w 0x4408b87ad0272 0x7540038043022f 0x45c0a780110f5e 0x192003c00702c2)) (q (w 0x8140c1401182ca 0x1962c08b828087 0x1a08bc5ef038d 0x1074379413992e2) (w 0x586124888c829f 0x239416783e71091 0x8843d7855302cb 0x1eec30080070f6e))) (q (q (w 0x183401541b98272 0x4e43bc85ed0372 0x11b4562890a8373 0x30dc2e042058f5e) (w 0x1c3db87790372 0x301c10241b98272 0x1c3db84eb0bda 0x19fc54342058272)) (q (w 0x9c654e83a301f2 0x162c17c83810f61 0x1eec6418b690256 0x4e43db8553026e) (w 0x370410280070372 0x4ae09c80070f6e 0x1eb43d9878b0a31 0x1ebc3db80070256))))) (q (q (q (q (w 0x296c15b412b8272 0xc4c16782f91086 0x1eec110865111ca 0x1c09c87b70256) (w 0x10e02980428257 0x1edc11089030255 0x70a029c0070272 0x9a4613412b8a9a)) (q (w 0x90c05182868373 0x33cc5ce81808387 0x81611d82568303 0x1ebc0298ceb03a9) (w 0x13ac121c1390ef2 0x162c17c838084af 0x14c0ea8a7514f2 0x6e2141c139000e))) (q (q (w 0x6e635c8a97004e 0x1ebc12b84eb0505 0x1eea12bc1390f62 0x1314029813900f6) (w 0x4e43d782430376 0x14c327809a80f7 0x1eb4003807b0f62 0x1ebc0ea813904ae)) (q (w 0x13ac450409b8272 0x10fa0ddc5950c9e 0x323417c8269019e 0x13ac5f782df040a) (w 0x14c2d581bb0f76 0x1ec04d81390f66 0xb740c440cf800e 0x33ca0c4c73f05f2)))) (q (q (q (w 0x8140a080e706d2 0x6243dd8bef05be 0x1ecc02980cf0f5a 0x1c03d809b0272) (w 0x1ec24081d480f7 0x4e43d78053026e 0x5a43dd407b8136 0x26e029807b0272)) (q (w 0x122c18a86971109 0x1c542fc80cf8c2e 0x1ec32b809b05be 0x39e09c800700a6) (w 0x2e605c84d10879 0x1c542fc82e5019d 0x2e43dd80070cae 0x4dc029807b01ce))) (q (q (w 0x1d8400740b98272 0x4e405c8778819f 0x2ecc0248cf68173 0x251417c81410386) (w 0x8ec6378bef040a 0x195c09c878b0f66 0x58c04d805300f6 0x6e2024c0070172)) (q (w 0x4dc22483bf0392 0x195c09c80490f66 0x1c05c805300f6 0x315433d82888093) (w 0x58c02487ad01c6 0x14c03d86570272 0x2eca024c0b9000e 0x1243d885950302)))))) (q (q (q (q (q (w 0x1c09c80b904f6 0x126029807b0cae 0x165432b89d1019d 0x1c2ab804880f7) (w 0x10ec046802e800f 0x84407d40498006 0x12204dc23b162a 0x9842f54049903e)) (q (w 0x110c59783350a2e 0x15ac1cf8b8f0c72 0x162c62585b7041a 0x122c1f38bfd0006) (w 0xbbc4ba40b988e2 0x17c05c864b1a36 0x225424584c513ee 0x2343bf83e711de))) (q (q (w 0x103421d87850efa 0x1c3008bfd015a 0x2a46be40b98092 0xc441678b8f0ad6) (w 0x13e42458471037e 0xf9c300860d112a 0x1a3451680388153 0x1dd468589510cde)) (q (w 0xbec17e864b0b16 0x2c4c34e403985f2 0xc4c0e6866f042a 0x1a401c8a410622) (w 0xf9c05489f700c6 0x2a63008007081a 0x17ac54882650669 0x145c1948201040e)))) (q (q (q (w 0xed45888b070b52 0x11c402f8dd30c72 0x13dc27c89f70916 0x1804001840d0876) (w 0x1f6c5fe81b1000e 0x39e56086c0819f 0xb8407380010209 0x124435488510cfa)) (q (w 0x20dc07980d68003 0x7b408680bb024a 0xa042f585ef01f6 0x103429685330a2e) (w 0x39e17c864b0b16 0xcf41b089171579 0xf342148800820b 0x188c05980e50a4a))) (q (q (w 0x41429680e70a2e 0x427a863908de 0x339c06783df07b2 0xbf4325858b0416) (w 0x103421d82f905f6 0x1f6c00386010006 0x32ba000cbfd0362 0x201c080406f80de)) (q (w 0x254c12080df00de 0x29041888313039a 0xc05487db0002 0x17b433080b90092) (w 0x62758bfd0362 0x192c2c5877503fd 0x180417c82fb05fa 0x33e27587d10f9a))))) (q (q (q (q (w 0x2904189866f0469 0x18c03480cf01cf 0x1f443e6840d13ee 0xa0440740cf89d6) (w 0x162c673810d8a66 0x180417c82fd0c96 0x4de27587d10f9a 0x90410a80df123d)) (q (w 0x4dc52081cd0626 0x1f4400380cf020a 0x1f2c067c7cd09d6 0x2e45fe80030002) (w 0x35a000c5ed0cc2 0x1e2209bc07500ee 0x2e647780b90946 0x18e435a834119a9))) (q (q (w 0x16dc3ba839f1a16 0x11c417c86490b16 0x18c0734139898a 0x1ad466a40e780d2) (w 0x244431c8d0b077a 0x191c3ef85f9167e 0x2a407382f90272 0x11c426289f70172)) (q (w 0x106447783e7112a 0xc003840d0876 0x2a65fe81b10002 0x339c34789531af5) (w 0x162c52083110626 0x2e651588a105f2 0xc5412581d10c29 0x3ec05d8277059e)))) (q (q (q (w 0x162c299828101ca 0x191c32485e30bf2 0x62a073c2f905f6 0x7dc18981cd1a32) (w 0xfa41ec810501ce 0x2e43f78b3f1176 0x1f6c3c284eb0092 0x400180070152)) (q (w 0x7a2024cbfd0362 0x1f443e689f700d2 0x41408640a997fa 0x162c48889510152) (w 0xbec32386490bf2 0x1f34275840d05f2 0x19ac3e888a3000e 0xc3e580cf0faa))) (q (q (w 0x1f5415f8bfd0efa 0x1f2c0008003019e 0x60248bfd0efa 0x24a024c81f0ef9) (w 0x10d449e83cd0ace 0x3240038601081a 0x17b40158001015a 0x2a8a000c4eb0002)) (q (w 0x24e4a782f304aa 0x12fc054c4b1001d 0x3a056c88b0982 0xb4404d40b98766) (w 0x342a04dc9191286 0xc4418a88870396 0x26c05f866f1a46 0x19ac11d8919162a))))))) (q (q (q (q (q (q (w 0x26e00187df0f12 0xb6c02a89190339 0x267c2d5809b11ea 0x1c00a80ad0092) (w 0x4ec05640158002 0x66c0e34055800e 0x192c092859d0216 0x7ec188409b8c0e)) (q (w 0x26c05c40c99482 0x16c0fb80c905f2 0x117419e83cf00a2 0x19ac3f4840d01e6) (w 0x1c36587df0f12 0xaca04dc0550006 0x3b409a80b98672 0x1c2f6809b05e6))) (q (q (w 0x29340f585c88137 0xcf41b7805f0132 0x1c2c1f9808b07aa 0x2a4411483291532) (w 0x1334529838703de 0x1b2c206809b0b36 0x400a8055000e 0x159c02b845c8137)) (q (w 0x326072800480af 0x26e00181ad0135 0xcf409a80f30635 0x122428b852d0212) (w 0x265421485210b16 0x303c30380ab0872 0x103407282b30172 0x1f543e582bf05f2)))) (q (q (q (w 0x2ae00382cd00aa 0x185c0ec839f0235 0xbec32585f90c2a 0x240c15f895305f2) (w 0x166c1da87cd05ca 0x1f2c3be87d50156 0x54001809b059a 0x4d200ac00100aa)) (q (w 0x3600b800d0026 0x102a009c81f0f11 0x5e16f81990e6a 0x192c2fc82df0229) (w 0x36400b881905f2 0xf34577801310ea 0x117c206821b0ac2 0x1c2b480070002))) (q (q (w 0xce406b40138002 0x4c22689c301da 0x21d422f81070ac2 0x34003840d0002) (w 0xf3c14683588003 0x6c4001802e8027 0x112c03e40178092 0x25aa024ca41113e)) (q (w 0xf84435818f0b02 0x146c30080b316d6 0x14840f081a480ab 0x2dac12881c7029a) (w 0x168c32082ab055e 0x56c22e853f06aa 0x17b440c889f01b2 0x146c0038153081a))))) (q (q (q (q (w 0x1984133800d05f2 0x368c28d8ae300aa 0x420685ed002e 0x54c1804017800e) (w 0x422f800d000e 0xe2200bc007002e 0x117414f8355049e 0x5a04dc1770732)) (q (w 0xac006800102fe 0xe62015c0170bda 0x4015887502a6 0x317200bc007002e) (w 0x2dac0f682af02f2 0x2b8c2918c0f0c0e 0x5c0a980e50a36 0x6003840d0002))) (q (q (w 0x49200ac00d0029 0xf3c1ad83591756 0xae4bf868e802f 0xb3405689330d95) (w 0x2ae0068001000e 0xc3c1c38019038d 0x3400a80010b2a 0x840b98116802b)) (q (w 0x33e0068cf30a36 0x1aac388812d14f9 0x7042ce817109f6 0x14b206bc00d015a) (w 0x9342c58c290a2e 0x35c47b81c70c96 0x42068a3713d2 0x6a06bc00d000e)))) (q (q (q (w 0x22dc28b80d70af2 0xc2c00080ad0fbe 0x103407a8435067a 0x50a00dc00d000e) (w 0x328411e85fd004e 0xc440f982db036a 0x16ac13d82df062a 0x10ec13d808d0002)) (q (w 0x401280150036 0x401280ab002a 0x113422e401b802a 0x96006840d07a6) (w 0x3bc09a80d30909 0x91c15080f7004a 0x5600380150036 0x190c30482290649))) (q (q (w 0x117c206821b0b36 0x1c200dc00d0cae 0x400a801b001a 0xf9c6904001800e) (w 0x6e2068785002b 0x3142012c9b90001 0x4013ca971536 0x1c0d8801b00e3)) (q (w 0x6e00085570006 0x2b43f480710f11 0x3400180070036 0x2dc51b88b68037) (w 0x3fc05d810501b2 0xf8c28b8a971a42 0xc7400a87ef0fb6 0x91c003840d00e6)))))) (q (q (q (q (q (w 0x2b9200ac0010aae 0x198c3438011184a 0xa419886b10d6e 0x3fc08280a30266) (w 0x1f7c54b8d2107be 0x2b43d48073063a 0x103420c8557002a 0x6c0068001000e)) (q (w 0x21c43c24011804a 0x6e00181ac802b 0x440008ba70359 0xae335802a8023) (w 0x1df43c987cd004d 0x3a2013c0110002 0x26c466c80a31a3a 0x1f441108a9701fe))) (q (q (w 0x4ac13d8793087a 0x64a038c00d00e6 0x4cc023847303ae 0x28c08280e9036a) (w 0x3fc43c88e5041e 0x240c4cc8a971a42 0x103420c82e5057e 0x4ac13d87930f9a)) (q (w 0x1c03887d500e6 0x10ec0008025004e 0x1fc07e40118022 0x409980730652) (w 0x158419e887501b2 0x29a000c0070022 0x13ac0004011801a 0x966078a908003)))) (q (q (q (w 0x3425f888b148d 0x11e058871e804f 0x1c628d8ae300a9 0x93c2a2844f0075) (w 0xe6431d829f0bce 0x96a01dc1770136 0x1fe41383370b02 0xed404980d916f5)) (q (w 0x13bc27b8639077a 0xf9c27587a50fca 0x1c4013843b0fda 0x1c6206802709d6) (w 0xe140358ae10131 0x5c09b8009171e 0x10541798451044e 0x3d41e785a9038a))) (q (q (w 0x180449e83cd0616 0x5c0a9803a802f 0x82403884350616 0x13bc415870909d6) (w 0x9c3f6840d05ba 0x13f44194017801a 0x103400b8b6d0866 0xc402a40178f72)) (q (w 0x146c20684eb15c6 0x6bc28d8327001a 0x1ee400b80270fda 0x122c24e84a10922) (w 0xcdc27081f0802f 0x9e00684c1104e 0x161c24340318916 0x20b4326825b060e))))) (q (q (q (q (w 0x340058827066e 0x5e00b848b0062 0x2db427e8255023d 0xc6206846115b6) (w 0xa2a01dc0170c7d 0xf1c245800d057a 0x149a00bc0170076 0x8bc2bc814d032a)) (q (w 0x11e36480468077 0x33e42f080570e21 0xc2c07a83af0c8e 0x5a02ac6530016) (w 0x13ac18640179372 0x23644a87ec80e3 0x177c5ee803d0a3d 0xc201ec5751026))) (q (q (w 0x196401e40318016 0x61c2758054807b 0xf0c13f841e80ab 0x19540fa84d70a16) (w 0x26602a8b3a8127 0x26e1f883f7001d 0x24e231800b0125 0x44400783f506a1)) (q (w 0x1ebc049846304e6 0x177c52e40938062 0x196401e857d0c56 0x84a01ec2dd0102) (w 0xa944a1877d01ea 0x27401e89430efa 0x33424584a905ba 0x118c184809c807b)))) (q (q (q (w 0x122c04984a9007a 0x344c5403d802e 0x21d40cb84328103 0x12a43dc840d08be) (w 0x122c26c80810fe2 0x5e01e80170fa6 0x1fa01ec2e70b49 0x1354305407f801a)) (q (w 0x186c3e94081899e 0x224c3dc4093802e 0x13ac0568422814f 0x1ee2055c00d018a) (w 0x44a055c0ab1322 0x5c21d80e9014a 0x40402080690f4a 0x2ac06282dd01f6))) (q (q (w 0xa7a020c0930fa6 0xf3c21a85e90086 0x24e00681c68087 0x101a052c00d13bd) (w 0x344fd40ab801a 0x2c6006844c815b 0x111205bc00d1acd 0x346d440cd801a)) (q (w 0x39e00684c681af 0x822076c00d1a35 0x3446f40ef801a 0x3de006866681e7) (w 0xcda082c00d077d 0x3415a4107801a 0x4360068d708213 0xaca089c00d0451)))))))) (q (q (q (q (q (q (q (w 0x341ed4115801a 0x46e00681de822f 0x2e208fc00d0881 0x13f4312400d801a) (w 0x5c053872d1922 0x10616e80c50082 0x5c020819f0fe1 0x206a020c2dd018a)) (q (w 0x10345e082c50166 0x2e60218122814f 0x1eba095c2a703b9 0x5c062812b04da) (w 0x4ae020846308c2 0x2e2096c01711dd 0x160c07640b981ea 0x4ac4178040826f))) (q (q (w 0x3dc52983c48273 0x4b4277840509d6 0xf1207bc0410272 0x1040188a5309d6) (w 0x104095813917a2 0x2f4443b87ae8063 0x5c09c809d0062 0x5e07b812b0082)) (q (w 0x135404084b3001d 0x6940a3806c8063 0x4146ad803a8103 0x1de4027878881ef) (w 0x1f2c2b4877e809f 0x308400483588257 0x3ec25e833b01b2 0x8bc0a685d30a4e)))) (q (q (q (w 0x3142ba84c1020a 0x13bc329800b004e 0xb3c20040279722 0x41411d81c90076) (w 0xc013804f0cd6 0x13bc3298b3b054a 0x10400b80991722 0xa9407b877c804f)) (q (w 0x2f6c3d78b3b0ca6 0x9c5c88b3b00aa 0x279200bc041002e 0x15643c34027806a) (w 0xd8a01dc0170f8e 0x404034847d1966 0x3145bd84a101ba 0x1f1c3f287a50083))) (q (q (w 0x13e3f688ef002e 0xdfc23e8d9d0201 0x1565ad84c918c2 0x12d4077806512e5) (w 0x1a602787d30ca2 0x8841568b4f11d5 0x48c042866904ba 0x20ac38481270252)) (q (w 0x1fc416f80170fda 0x137c01d830b00d2 0x2dec06c804f0fa6 0xd428640698fba) (w 0x74c303809b0e3e 0x137c09381291a96 0xec1858b7b01b2 0x6bc3e3834308b2))))) (q (q (q (q (w 0x1fb400b80690a52 0x1ee201ac04f0fa6 0x5c3e380350196 0x173c1d38d60806b) (w 0x2ec201dc8090b8e 0x2674027c64f1116 0x2dec0718787006a 0x31421180170f8e)) (q (w 0x74c23440698fa6 0x1a5c057830b012e 0x3ec3c380d9024e 0x5c3e380c5101a) (w 0x195c4898daf07f6 0x2da01ac069006a 0x42c049406982ee 0x6144368526812f))) (q (q (w 0x2660cd814d0af2 0x17ca01bc5d3006d 0x239415840b7854a 0x10447740f785ba) (w 0x3de07b877c8083 0x2bcc1f38b7f020d 0xd405a8bff07ce 0x296c0594107802e)) (q (w 0x35e2059c30b060e 0xd41f384f70c9a 0x2cc3db4123820e 0x193400581070246) (w 0x5c01a80b50bba 0x193407189c48167 0x2c3e583430c02 0x1f443e5854901ee)))) (q (q (q (w 0x2c00b80b50166 0x21c43e440b3806a 0x10207bc0170f8a 0xf9c45d87a90fd2) (w 0x3de05980f706ba 0x8b40a5807700d9 0x2394152811b0406 0x2dec5df80d90e0a)) (q (w 0x1df417487d1018a 0x1ef4059809d0ab2 0x1b607b8035002e 0x374659891d06c5) (w 0x2dd203bccb901c2 0x26c05740b3854a 0xd1204dc65503ea 0x2be06282dd002e))) (q (q (w 0x1de437d84650135 0xb74065880d1056 0x1b40578035018a 0x26c5ff87c48137) (w 0xa94357409b802e 0x2be01a82dd11ca 0x2a5c06580b30f6d 0x31404d80af0f8a)) (q (w 0x1b60368035002e 0x4d204dc0b50f91 0x2822057c20301e2 0xd404d82df0f1e) (w 0x2ce2ac8017802e 0x30b4077859b0151 0x222c3a480b59116 0xd43bc806d0f12)))))) (q (q (q (q (q (w 0x2cfc02a40ef8166 0x31407d80dd01c2 0x2b443c08003002e 0x156059877d01de) (w 0x2cc3bc8bcb0069 0x15601a80b700aa 0x194c02a80cb002d 0x5e4dc806d006a)) (q (w 0x29201accb30955 0x156289859b11da 0xaa2036c8e70b9d 0x194c44580b5126a) (w 0xf5c44d85268167 0xd0c0ac814d0af2 0x1e843f0802e816b 0x32e0318370816f))) (q (q (w 0x3863e68793005d 0x225433584c50071 0x8c30083e71726 0x8ac00b85510092) (w 0x32a011c0170002 0xa1c17b807d0096 0x1240b680e3017e 0x8c3c487c90476)) (q (w 0xf9c5c985510002 0x97c1d44023802e 0x15440d880230002 0x2e4c0204023802e) (w 0x401187c9002e 0x24cc00b85510362 0x1f1401f835c8047 0x8e00b80010046)))) (q (q (q (w 0x8a01cc3a90fbd 0x6c401740239372 0x5c011854b1726 0x1f1402287ee8047) (w 0x5c00080530046 0x1e5a011c0e11266 0x106017800304be 0x12629680a10a5d)) (q (w 0x4fa025c0d506e1 0x1f2201ec03d05d2 0x1f600b800101ae 0x8e442c81530721) (w 0x1dec0bb82df04b2 0x28600b8001136a 0x1dec15682df0425 0x1cc07e80d9136a))) (q (q (w 0x1f400085ed0142 0x314011801700a6 0x1f600b80010f7e 0xb3c4a18c370ef5) (w 0x5c00087c910de 0x8542d780488143 0x15bc2ec80c1119a 0xb7c4a288e104b2)) (q (w 0x8f400087c10aa2 0xf400b80530142 0x1f0402980230142 0x5c03e80010f1e) (w 0xfc1bc4023818a 0x3140c68022807b 0x12659c877e8047 0x2da01ac0f90069))))) (q (q (q (q (w 0x43df40238046 0x1f6000877a80a7 0x1f02050c797069d 0x5c02080b78002) (w 0x30600087c8817f 0x1a2065c0c502d9 0x9742cb866900b2 0x640658789067e)) (q (w 0xfc00b843b0072 0x6600b80bf0046 0x4cc0ad833d139d 0x2cf409e83290326) (w 0x1cc2ab85751a5a 0x28400b80190046 0x6600b803d06f2 0xf65d38ccd005d))) (q (q (w 0x10201fc0010f79 0x6401e8019199a 0x43c74019802e 0x1e2201ec017069e) (w 0x157c01740418456 0x1e7a017c0170686 0x1a1433186b500c6 0x1ba42c840598cfe)) (q (w 0x14c454281f90d26 0xc7c5b089291816 0xf41a1802f06f6 0x642a580230b56) (w 0x5e0628a97002e 0x60200cc4b90151 0x2dc41f7830500aa 0x43e240238cae)))) (q (q (q (w 0xf60528aa6805f 0x1f0202acbc10031 0x4ac3d84063862e 0x45c1bb40698f7e) (w 0x195c03d83ef09b6 0x2ac6df801880f7 0x28632785371592 0x11542f785a10355)) (q (w 0x25d42c080ed0126 0x131418680ab171e 0x146c30084ef011a 0x5c0b0408d802e) (w 0x11e460780930153 0x146c01086c906ce 0x7940de40bf802e 0x322c17e8899178a))) (q (q (w 0x38c313854b0686 0x33c208835e818b 0x5c5ce8ce102a6 0x33841e5817c8197) (w 0x1ea4062803916e2 0x3162d580c10876 0x91c41d851d1aa9 0x32ac18c40cf802e)) (q (w 0x33c15080730266 0xc7401c86cb0686 0x10ec20c80c50082 0x72062c0170182) (w 0x1fbc06087e90f52 0x56c122401d818a 0x4f40ab81911aaa 0x19c03b40d5802e))))))) (q (q (q (q (q (q (w 0x9dc05d80fb0202 0x239411082cf01aa 0x91c36580cf0542 0x1fbc00e8041063a) (w 0x1ea4060843b018a 0x366200ec0170fd2 0x195c03d80390d96 0x30421d801d0faa)) (q (w 0x1fa43d4815c803b 0x5e44f6800480cf 0x7840bd845300ef 0x11e41d585891616) (w 0x19c01c851b1672 0x10ec072801d0fde 0x38c53180170182 0x5d4041401d8182))) (q (q (w 0x2ec0f7831101f6 0x19e17f8223059e 0x10ec00e80410542 0xd2062c0170182) (w 0x2a5c1a180ff0052 0x314014c0730ae6 0x10418e80390d96 0x1064060843b003a)) (q (w 0x9da00ec0170f52 0x187c5b54035885e 0x18c201cc1ed02f6 0xe201ac017006a) (w 0x1ad45874039802e 0x32fc1de821519aa 0x22542388cb91442 0x30620c88ef07ce)))) (q (q (q (w 0x179c01a82c90155 0x15d45ee83b10bbe 0xd600b801d01ca 0x1544022878f0181) (w 0x3c16a87028183 0x19416784d31056 0x1ef40af886f0ca2 0xd402287c50182)) (q (w 0x3e0008063003a 0x5c4188808301f5 0x88c16780ab0176 0x3c02082a105fe) (w 0x3e00b801d0002 0x60c0fe8a4d136d 0x10c31a8d0500f2 0xce45e784350172))) (q (q (w 0xf405280f5081a 0x2f3201ac017048e 0x4d4206842d179e 0xf600b80d101a6) (w 0x4d400c842b06d5 0x6600b80d101a6 0x10654b827114c5 0x10e00b80a10039)) (q (w 0x18042a9822102c9 0x11400780430f8a 0x6a2021c001003a 0x11402187bd0f36) (w 0x3e0078001003a 0x7600b81e30bed 0x103458080950fdd 0x1fc4230801d013a))))) (q (q (q (q (w 0x118400e4043801e 0x11408f87ec808b 0x34c1634063802e 0x5c0538a6b0107) (w 0x28ac09b883e812b 0x80417a831a8143 0x192c53587a700ae 0x24c07688370b4e)) (q (w 0x39420685830c46 0x15e00b8601008a 0x15c2928429171d 0x208c12d80950142) (w 0x16ac13b85e70492 0x11403180e502f6 0x8044db4057802e 0x14457080130b52))) (q (q (w 0x1ac076868b079e 0xd244ba831b0b02 0xf400c8a6b099a 0x34c3d384eb012a) (w 0x394206817b00ae 0x18c30085ab09de 0x5c00780450086 0xbcc02889b68027)) (q (w 0x29ac1fe831b1a96 0x2a4441b8385149a 0x82c022800f004a 0x6627580ed0c96) (w 0x1e9c0d180750e11 0x344069826b1056 0x2abc22182010032 0x13ac07685a70c96)))) (q (q (q (w 0x4c16782ef0156 0x18c2d584ef01ca 0x10c022800f0c02 0x4bc3d34013802e) (w 0x17bc4bd80390126 0x4c28d8b3902a6 0x394021840d001e 0x85a009c017008a)) (q (w 0x2e0406887a70666 0x1f4c3968c9108be 0x103400780450026 0x10a009c0170086) (w 0xb2a00cc017023e 0x188413b40258aaa 0xe343c38247004a 0x5c3ee8a970176))) (q (q (w 0x5c63a8278804b 0xe403880aa8073 0xc740d38a970176 0x1fb41108555004a) (w 0x1cc02184ef0032 0x6600b8013001e 0x3c00c80110fa5 0x15456d40118086)) (q (w 0x40453180bb01b2 0x44230840d00e6 0x44a008c0130086 0x193c29b803b05da) (w 0x10ca009c0170aea 0x169c05540198f06 0x103c13b88230e3e 0x180400c85e90bca)))))) (q (q (q (q (q (w 0xa840574019802e 0x344069880d0f0e 0x1fb407280190176 0x13bc23580170026) (w 0x3c3f880110f8e 0x6bc1a18d328027 0x1e1c67d80e30fba 0x2ac1f687ed12e6)) (q (w 0x21bc3288ac900ca 0x1f1c00987d3096a 0x5c00787f10022 0x2ac6e28cf48027) (w 0x5c02785370f0e 0x1f743c1808c8033 0x1f1c00c87ed0262 0x4c00787f10022))) (q (q (w 0x167c47385ca8033 0x180c1378c0f07de 0x17d407382cf0bc2 0x12d42ba865d14a2) (w 0x3c3f880190fa6 0x1e6c3f64025802e 0x4c00c87d3004a 0x19a007c00f0fe2)) (q (w 0x542009c01703c6 0x26cc1b8815b00be 0x1fbc1f385490686 0x27400587df1676) (w 0x1e2400b81e301ca 0x3c008809b0026 0x10dc15180ce8027 0x3c00580110136)))) (q (q (q (w 0x218a009c0170026 0x5c6e2801983c6 0x6600b8018804b 0x6427981310f09) (w 0x26c00980b3004a 0x6600b800f0022 0x3714012c1e30be5 0x6432684f30efa)) (q (w 0x4404d8013114e 0x9200cc017001e 0x38c5318025802e 0x6432684f30efe) (w 0x3c005809b0026 0x1cca007c0170022 0x8dc291401183da 0x394007860d1672))) (q (q (w 0x9ec00d4013802e 0x5c0ab89ae8033 0xe61a18dc88037 0xee0f680d10291) (w 0xfc00cc019001d 0xb3419687ca807b 0xf400c87d10196 0x9ec001823e8087)) (q (w 0x64007803d0f9a 0x1a5c38140198086 0xb8c541848b0002 0x2fa41be8bbe8003) (w 0x9a44a886a1044a 0xc440f982fb0002 0x1834172890314ca 0xbc007827b0006))))) (q (q (q (q (w 0x5c04140018032 0x10e2a5832c807b 0x132c0ec85d50509 0x3fc35d866b00de) (w 0x20341728903017a 0x10c071827b0006 0x64000800f09de 0x299401584a68003)) (q (w 0x9ec001860d05ca 0x40a000c001001e 0xbe46858125039e 0xb9425183111206) (w 0x37c22e868f079e 0x9ec00180d901b6 0x291c05f840d0fca 0x43f680e50646))) (q (q (w 0x5ea00cc017001e 0x16c3d381851106 0x18340068a6b08ba 0x291c05f840d04f6) (w 0x3c00080e50646 0x8cc064400d802e 0xae00b805f1b5e 0x34015801901fd)) (q (w 0x43e980010fda 0x400787d310e2 0xf45358874801b 0x1f1c006801988be) (w 0xac07f400d8002 0xd0c07189b302b6 0x343f680cb0fba 0xe43ee402b8002)))) (q (q (q (w 0x1dc3d34039835e 0xeac2c4817b03c2 0x2ce40a9801308f2 0x16ac33080390a36) (w 0x394007860d0056 0x5c000800d01c6 0xe600b803a8057 0xc8c15f82f904e9)) (q (w 0x5c01580e5001e 0x15bc08781da8057 0x1a740a2821d05d6 0x20340618a570d0a) (w 0xd0c4d9816705ca 0x9ec00187dd0696 0xac15d87ed0fca 0x5c006800f0002))) (q (q (w 0x5e423f80048003 0x16240bd81e108a6 0x2ce400984790756 0x3c30680010a36) (w 0xac00680e301ca 0x58c0294001802e 0x1cc54b80ff04e2 0x5c13d80030aae)) (q (w 0x9c40ad8cf2800b 0x155c0398a9701fe 0x5c13d8003000a 0x40078dc1005e) (w 0x402002c0011112 0x1cc13d800304e2 0x3fc00b854f02c6 0x4d2006c00100e6))))))))) (q (q (q (q (q (q (w 0x2f2422e80b10022 0x11c00d84e314d6 0x186c00b851b081a 0x343ee800f0946) (w 0x1f4a006c0050f8e 0x143e3800d0032 0x144448000800b 0xc0d6800e8003)) (q (w 0x1f2002c0010efa 0x25c241400d8002 0x2445c481ab095a 0x83417c84df021a) (w 0xc8c0078903057e 0x1ec3bf80b501ca 0x12a008c0170cae 0x33245fc84970b6a))) (q (q (w 0x2f140da85fd05b2 0xafc3c080030686 0x4e4818215043a 0x1242b58cc90369) (w 0xafc10e82150026 0x1e143c084191206 0x5c00780e50022 0x368c03d86fe8023)) (q (w 0x14000800d0022 0x8c014877e8023 0x4e21d80030832 0x4c00ccdc10f09) (w 0x3400880050002 0x160088557001e 0x6940a880f30099 0x3600b81750542)))) (q (q (q (w 0x4d40ba892b0535 0x91c28e80e50072 0x5c15082230176 0xd1c02c8a868023) (w 0x21e403480e91a3a 0x2a5c07f80a3035a 0x106400b8ba700e6 0x14008831d001e)) (q (w 0x3372009c0170002 0x21e452b820f02de 0x37450e83150996 0x2a5c03080ff0052) (w 0x5c5d380730c1a 0xc7400784190026 0x5c00080050022 0x1600280110aae))) (q (q (w 0xe428e800d0f4d 0x91c07282a105fe 0x5c00280010f0e 0x6dc01a8a90801b) (w 0xd64058818314a6 0xc2c38e831b0c6a 0xc74007860d01ea 0x143c38569048e)) (q (w 0x1f1c00680170002 0x2d6c5f54013800a 0x106c3f287a5167e 0x14009800d001e) (w 0x4a4085871e8027 0x24c4b981270242 0x26ec03c401b814a 0x22c04f81d30356))))) (q (q (q (q (w 0x9dc01681e7010a 0x22400d81550462 0x143c38247004e 0x5c09383fb0002) (w 0x1c2407f80d914de 0x34039800f043e 0x600280130fa6 0x3c0008dc10fd9)) (q (w 0x4d2000c005001a 0x4440188bd904a6 0x2ec1628aaa800b 0x1cc531810101b2) (w 0x1184022840d0c1a 0xf4002800f0002 0x2002c00108c2 0x2c04000400d803a))) (q (q (w 0x1dec00681631336 0x400580050f7e 0x5c1a680008027 0xccc58585208037) (w 0x3c306860f084a 0x6c1954023802e 0x4c23287bd001e 0x173a009c0050002)) (q (w 0x18dc118832906e6 0x1b2013c0170af2 0x251c55c83f90aee 0x1c0c01380ed021a) (w 0x3c32982e50526 0x400587bf0a9e 0xac48287c48057 0x1efc009816300e6)))) (q (q (q (w 0x400580050ef6 0x6c34c8022800b 0x39413e800501c6 0x5c00081e3001a) (w 0x1df400d80148027 0x3c00684650026 0x38c531800d8002 0x9c0564005800a)) (q (w 0x87c26286fb1a2e 0xd4c329877d15a2 0x3400780730a9e 0x400580050efe) (w 0x3c00680050032 0xa8c03984ec800b 0x140088001002e 0xa3a002c0070003))) (q (q (w 0x47c3e3400d85ca 0x43dc82950fe2 0x43dc800d002e 0x43dc80c70fda) (w 0x43dc8a39000a 0x53c13c400d800a 0x4600b834c801f 0x173c22e80091a09)) (q (w 0xa2410680d9006e 0x179432382f90626 0x5542bc850f0bbe 0x1eb42758653020a) (w 0x8640088dc502c6 0x5c00085ed0016 0x464b880108013 0x32004c00d0012)))))) (q (q (q (q (q (w 0x462009c017069a 0x2600480130002 0x163a009c0010521 0x68414c845d1422) (w 0x3ec08080d900be 0x17dc23384eb0026 0x2c27780e503c6 0x5c00680090002)) (q (w 0x2c140b180408027 0x1e1400587db0026 0x5c0048003001a 0x5c000800e8013) (w 0x4e5bf807e801f 0x5c07281e3001d 0x5614a809a801f 0x218c44188e70101))) (q (q (w 0x3940f1800f059e 0x3e00b800d0016 0x16ac0058b051361 0x3400781630442) (w 0x4c00a400f8012 0x1ec41f3894d0fbe 0x340058001001e 0x22005c0090b56)) (q (w 0x26000800b0586 0xf4a005c017048d 0x5c0d9400d802e 0x4e00b8416801f) (w 0xc7200ac0170199 0x5c0104019802e 0x8600b82a28037 0x392011c01703c5)))) (q (q (q (w 0x5c1504027802e 0xb600b82fe8057 0x452018c0170445 0x443d74017802e) (w 0x143e987d10002 0x98c3d740118012 0x174c0198098806b 0x5c68b822f006e)) (q (w 0x135c0138001020a 0x5e00885290cae 0x24c2bb80a905e1 0x6c36483671672) (w 0x1c01387dd0a36 0x445ed8001002e 0x144b887b8802f 0x440008bdb002e))) (q (q (w 0x6e32f8024802f 0x1f1a012c2630431 0x400d87b904c6 0x44b687ac804f) (w 0x3714012403380e6 0x5c00280270066 0x72002c0110002 0x25c400e401788c6)) (q (w 0x10ec01787ed08c6 0x400287b70022 0x413187b68023 0x1600280110f8a) (w 0x1c3c389710035 0x143bc87850efa 0x1ef2002c0090002 0x2743f84011806a))))) (q (q (q (q (w 0x7600387b88037 0x1f1a012c03f0fa5 0x2dc08e4007800e 0x400e80050006) (w 0x7e254801e804f 0x2400180150036 0x7406387e5000a 0x2401280270002)) (q (w 0x4131801c8037 0x31c00f401b8036 0x1f543e680050006 0x1ebc00d802310c6) (w 0x8c35780010012 0x37043ea40038036 0x6c00285ab0212 0xc00484eb0002))) (q (q (w 0x4200fc01b00ba 0x4600f80090002 0x2400a8dc10139 0x1400d80030022) (w 0x1e1c21d807c8007 0xc004877d002e 0xc000877912e2 0x1de44ed877a800b)) (q (w 0xe0018001000a 0x2c07d80d902d5 0xc405d802d059e 0x72002c0030056) (w 0x3d400640098002 0x240108a970176 0x144b88003000a 0x60c0008a108017)))) (q (q (w 0x3600688390026 0x840008b3b0f6d 0x2cec3e240118006 0x1a009c0030042) (w 0x32003c00b0002 0xc01080050032 0x2c0098006801b 0x15343c580288017)) (q (w 0x43dc80190f62 0x98c00280030016 0x2c13180110016 0xa54043808e8003) (w 0x400280070012 0x4d44df800e800f 0x88400680f101d6 0x40018007000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h116 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610896 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1159 85),Z2064,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z289,Z1358,(R u101 Z2316 101),Z3489⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u79 Z1591 79),Z2475,Z3907⟩,⟨Z983,(R u101 Z1889 101),(R u114 Z2796 114),Z4059⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1200 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3194⟩,⟨Z406,Z1422,(R u14 Z2344 14),Z3545⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1692 65) 101),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3995⟩,⟨Z1026,(R u37 Z1915 37),(R u127 Z2849 127),Z4095⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3252 127)⟩,⟨(R u12 Z463 12),(R u85 Z1482 85),(R Z2379 u78 78),Z3665⟩,⟨Z897,(R u36 Z1771 36),(R (R Z2644 u116 116) u123 123),Z4014⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),Z2889,Z4127⟩⟩,⟨⟨(R u12 Z149 12),Z1315,Z2252,(R Z3316 u96 96)⟩,⟨(R u12 Z521 12),(R u32 (R u14 Z1514 14) 32),(R u127 Z2420 127),Z3821⟩,⟨Z944,(R u36 Z1825 36),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨(R u85 Z1106 85),(R u36 Z2023 36),(R u121 Z2940 121),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R u57 Z2076 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2325,Z3498⟩,⟨(R u79 Z657 79),(R u127 Z1597 127),Z2480,Z3915⟩,⟨Z990,(R u101 Z1894 101),Z2803,Z4063⟩⟩,⟨⟨(R u1 Z44 1),Z1215,Z2154,Z3204⟩,⟨(R u65 Z437 65),(R (R Z1441 u76 76) u96 96),(R u14 Z2348 14),Z3560⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1712,Z2594,Z3999⟩,⟨(R Z1039 u116 116),(R u101 Z1936 101),Z2855,Z4099⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2197,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),Z2387,Z3752⟩,⟨Z920,Z1782,(R u36 Z2653 36),Z4021⟩,⟨Z1076,(R u101 Z1988 101),(R Z2908 u116 116),Z4131⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1325,(R (R Z2273 u76 76) u100 100),Z3321⟩,⟨(R Z538 u15 15),(R u14 Z1519 14),(R u79 Z2426 79),Z3825⟩,⟨Z956,(R u36 Z1834 36),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨(R u85 Z1111 85),(R u36 Z2029 36),(R u121 Z2944 121),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1189,(R u121 Z2100 121),Z3178⟩,⟨Z369,Z1375,(R u14 Z2333 14),Z3505⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2485,Z3983⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R Z2830 u63 63),Z4084⟩⟩,⟨⟨(R u65 Z64 65),Z1224,(R Z2164 u122 122),(R Z3209 u122 122)⟩,⟨(R u65 Z446 65),Z1447,Z2361,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1737 u50 50),(R (R Z2618 u59 59) u179 179),Z4006⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),Z2869,Z4117⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1280 121),Z2205,(R u127 Z3293 127)⟩,⟨Z495,(R u32 Z1501 32),(R u127 Z2411 127),Z3769⟩,⟨(R u114 Z924 114),Z1809,(R u36 Z2664 36),Z4027⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R u57 Z2923 57),Z4137⟩⟩,⟨⟨(R u36 Z160 36),(R Z1336 u122 122),(R u37 Z2278 37),Z3327⟩,⟨(R u79 Z555 79),(R (R Z1547 u78 78) u96 96),Z2437,Z3870⟩,⟨Z967,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2776 u50 50),Z4047⟩,⟨(R u21 Z1130 21),Z2046,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1195,Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z402,(R Z1390 u123 123),Z2340,Z3521⟩,⟨(R u79 Z752 79),(R u37 (R u1 Z1666 1) 37),(R Z2511 u50 50),Z3989⟩,⟨Z1016,(R u37 Z1908 37),Z2839,Z4090⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R Z2169 u122 122),(R u127 Z3241 127)⟩,⟨Z455,(R u21 Z1461 21),Z2372,Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1758 114),Z2636,Z4010⟩,⟨(R u85 Z1061 85),(R u37 Z1960 37),(R (R Z2881 u64 64) u184 184),Z4121⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2220 u123 123),Z3301⟩,⟨Z512,(R u14 Z1510 14),(R u79 Z2415 79),Z3816⟩,⟨Z930,(R Z1814 u100 100),Z2700,Z4031⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),(R u57 Z2927 57),Z4149⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1340 u122 122),(R u101 Z2304 101),Z3427⟩,⟨(R u12 Z567 12),Z1553,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3901⟩,⟨Z972,(R u37 Z1875 37),(R u114 Z2792 114),Z4054⟩,⟨(R u21 Z1142 21),Z2053,Z3105,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1166 85),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3491⟩,⟨Z618,(R u127 Z1592 127),Z2476,Z3908⟩,⟨Z985,(R u101 Z1890 101),(R u114 Z2797 114),Z4060⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1202 32),Z2145,Z3198⟩,⟨(R u1 Z408 1),Z1424,(R u14 Z2345 14),Z3546⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1698 65) 101),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3996⟩,⟨Z1036,(R u101 Z1932 101),(R u127 Z2850 127),Z4096⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u85 Z1484 85),(R Z2381 u78 78),Z3666⟩,⟨(R Z906 u50 50),(R u36 Z1773 36),(R (R Z2645 u116 116) u123 123),Z4017⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),Z2900,Z4128⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1316,Z2255,Z3317⟩,⟨(R u12 Z522 12),(R u32 Z1515 32),(R u79 Z2421 79),Z3822⟩,⟨Z945,(R u36 Z1828 36),(R u101 (R u85 Z2736 85) 101),Z4039⟩,⟨(R u85 Z1107 85),Z2025,(R u121 Z2941 121),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨(R u79 Z335 79),Z1368,Z2329,Z3500⟩,⟨(R u79 Z660 79),(R u127 (R u79 Z1598 79) 127),Z2482,Z3916⟩,⟨Z995,(R u101 Z1895 101),Z2806,Z4081⟩⟩,⟨⟨(R u1 Z45 1),Z1218,Z2156,(R Z3205 u122 122)⟩,⟨(R u65 Z440 65),(R (R Z1443 u76 76) u96 96),(R u14 Z2349 14),Z3610⟩,⟨Z830,(R u36 Z1723 36),Z2613,Z4000⟩,⟨(R Z1040 u116 116),(R u101 Z1937 101),Z2859,Z4100⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2198,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u12 Z474 12),(R u85 Z1493 85),(R (R Z2406 u15 15) u63 63),Z3754⟩,⟨Z921,Z1785,(R u36 Z2655 36),Z4023⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z2909,Z4134⟩⟩,⟨⟨(R u36 Z157 36),Z1326,(R (R Z2274 u76 76) u100 100),Z3322⟩,⟨(R u79 Z550 79),(R u14 Z1520 14),(R u127 (R u79 Z2427 79) 127),Z3854⟩,⟨Z957,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2753,Z4044⟩,⟨(R u85 Z1112 85),(R u36 Z2030 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z372,Z1378,Z2335,Z3506⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2486,Z3984⟩,⟨(R (R Z1013 u28 28) u148 148),Z1905,(R Z2832 u63 63),Z4085⟩⟩,⟨⟨(R u65 Z65 65),Z1227,(R Z2166 u122 122),(R Z3210 u122 122)⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),Z2366,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1755 114),(R (R Z2619 u59 59) u179 179),Z4007⟩,⟨(R u21 Z1057 21),Z1957,Z2872,Z4118⟩⟩,⟨⟨(R u65 Z126 65),Z1282,Z2211,(R u127 Z3295 127)⟩,⟨Z505,(R u32 (R u14 Z1503 14) 32),(R u79 Z2412 79),Z3774⟩,⟨(R u114 Z925 114),Z1810,Z2665,Z4028⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R u57 Z2924 57),Z4138⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1337 u122 122),(R u37 Z2284 37),Z3328⟩,⟨(R u79 Z556 79),(R (R Z1549 u78 78) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3898⟩,⟨Z969,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2778 u50 50),Z4048⟩,⟨(R u21 Z1131 21),Z2047,(R (R (R Z3100 u116 116) u122 122) u123 123),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1196 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3187⟩,⟨Z403,(R Z1391 u123 123),Z2341,Z3522⟩,⟨(R u79 Z755 79),(R u37 (R u1 Z1672 1) 37),(R u121 (R u114 Z2516 114) 121),Z3990⟩,⟨Z1017,(R u37 Z1910 37),(R u127 Z2840 127),Z4091⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2170,(R u127 Z3245 127)⟩,⟨Z459,(R u85 Z1475 85),Z2376,Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u100 100),Z2639,Z4011⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),(R (R Z2884 u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2221 u123 123),Z3302⟩,⟨(R u12 Z515 12),(R u32 Z1511 32),(R u127 Z2416 127),Z3817⟩,⟨Z936,(R Z1815 u100 100),(R u37 (R u21 Z2710 21) 37),Z4032⟩,⟨(R Z1102 u150 150),(R u36 Z2017 36),(R u57 Z2928 57),Z4150⟩⟩,⟨⟨(R Z270 u5 5),Z1341,(R u101 Z2307 101),Z3445⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1554 32),Z2472,Z3902⟩,⟨Z980,(R u37 Z1878 37),Z2793,Z4055⟩,⟨(R u21 Z1144 21),Z2057,(R u57 Z3111 57),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨(R u79 Z331 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3495⟩,⟨(R (R Z644 u5 5) u15 15),(R u127 (R u79 Z1595 79) 127),Z2477,Z3909⟩,⟨Z988,(R u101 Z1891 101),(R u114 Z2798 114),Z4061⟩⟩,⟨⟨(R u1 Z39 1),Z1205,Z2148,Z3199⟩,⟨(R u1 Z417 1),Z1429,Z2346,Z3547⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2592 114) u122 122),Z3997⟩,⟨(R Z1037 u116 116),(R u101 Z1933 101),Z2851,Z4097⟩⟩,⟨⟨(R u1 Z92 1),Z1256,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u85 Z1487 85),Z2382,Z3668⟩,⟨(R Z907 u50 50),(R u36 Z1774 36),(R Z2646 u123 123),Z4018⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R Z2906 u116 116),Z4129⟩⟩,⟨⟨(R u36 Z151 36),Z1317,Z2261,Z3318⟩,⟨Z528,(R u32 (R u14 Z1516 14) 32),(R u127 (R u79 Z2424 79) 127),Z3823⟩,⟨Z946,(R u36 Z1830 36),(R u101 (R u85 Z2742 85) 101),Z4040⟩,⟨(R u85 Z1109 85),Z2026,(R u121 Z2942 121),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1182,(R u121 Z2093 121),Z3158⟩,⟨(R u79 Z344 79),Z1369,Z2330,Z3501⟩,⟨(R (R Z669 u69 69) u78 78),(R u127 (R u79 Z1599 79) 127),Z2483,Z3981⟩,⟨Z1001,(R u101 Z1896 101),Z2812,Z4082⟩⟩,⟨⟨(R u65 Z62 65),Z1220,Z2158,(R Z3206 u122 122)⟩,⟨(R u65 Z441 65),(R (R Z1445 u76 76) u96 96),Z2356,Z3612⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1725 36),(R (R Z2615 u59 59) u179 179),Z4003⟩,⟨(R Z1041 u116 116),(R u101 Z1938 101),Z2862,Z4114⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),Z2200,(R u127 Z3291 127)⟩,⟨(R u12 Z475 12),Z1496,(R (R Z2408 u15 15) u63 63),Z3756⟩,⟨(R u114 Z922 114),Z1791,Z2656,Z4024⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R Z2910 u116 116),Z4135⟩⟩,⟨⟨(R u12 Z158 12),Z1328,(R (R Z2275 u76 76) u100 100),Z3323⟩,⟨(R u79 Z551 79),Z1533,(R u127 (R u79 Z2428 79) 127),Z3866⟩,⟨Z959,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2767,Z4045⟩,⟨Z1128,Z2031,Z3052,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1191 32),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z381,Z1384,(R u14 Z2336 14),Z3517⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2487,Z3985⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),(R u127 Z2837 127),Z4086⟩⟩,⟨⟨(R u65 Z66 65),(R Z1229 u96 96),(R Z2167 u122 122),(R u127 Z3239 127)⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),Z2367,Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,(R (R Z2620 u59 59) u179 179),Z4008⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,Z2875,Z4119⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R Z2217 u123 123),(R u127 Z3296 127)⟩,⟨(R (R Z506 u76 76) u78 78),(R u32 Z1504 32),Z2413,Z3810⟩,⟨(R u114 Z927 114),Z1811,(R u36 Z2666 36),Z4029⟩,⟨(R u21 Z1082 21),Z2009,(R u57 Z2925 57),Z4139⟩⟩,⟨⟨Z173,(R Z1338 u122 122),(R u37 Z2287 37),Z3372⟩,⟨(R u79 Z557 79),(R (R Z1550 u78 78) u96 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3899⟩,⟨Z970,(R u37 Z1873 37),(R u114 Z2790 114),Z4051⟩,⟨(R u21 Z1133 21),Z2051,(R (R Z3101 u122 122) u123 123),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1197 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3192⟩,⟨Z404,(R Z1392 u123 123),(R u14 Z2342 14),Z3524⟩,⟨(R u79 Z759 79),(R u37 (R u1 Z1677 1) 37),(R u114 Z2586 114),Z3991⟩,⟨Z1020,(R u37 Z1911 37),(R u127 Z2841 127),Z4092⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2181,(R u127 Z3246 127)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1478 85),(R Z2377 u78 78),Z3661⟩,⟨Z883,Z1765,(R (R Z2641 u116 116) u123 123),Z4012⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R (R Z2885 u64 64) u184 184),Z4124⟩⟩,⟨⟨Z139,(R (R Z1313 u58 58) u154 154),(R Z2222 u123 123),Z3304⟩,⟨(R u12 Z516 12),(R u32 (R u14 Z1512 14) 32),(R u79 Z2417 79),Z3818⟩,⟨Z941,(R u36 Z1819 36),(R u37 (R u21 Z2716 21) 37),Z4034⟩,⟨(R u85 Z1103 85),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4151⟩⟩,⟨⟨Z285,Z1353,(R u101 Z2310 101),Z3446⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1558 32),Z2473,Z3904⟩,⟨Z981,(R u37 Z1882 37),Z2794,Z4056⟩,⟨(R u85 Z1156 85),(R Z2058 u100 100),(R u57 Z3112 57),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),(R u57 Z2074 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z333,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3496⟩,⟨(R u79 Z656 79),(R u79 Z1596 79),Z2478,Z3914⟩,⟨Z989,(R u101 Z1892 101),Z2799,Z4062⟩⟩,⟨⟨(R u1 Z43 1),Z1214,Z2152,Z3200⟩,⟨(R u65 Z434 65),Z1435,(R u14 Z2347 14),Z3559⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1704 65) 101),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3998⟩,⟨(R Z1038 u116 116),(R u101 Z1934 101),(R u127 Z2852 127),Z4098⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u85 Z1488 85),Z2383,Z3670⟩,⟨(R Z908 u50 50),(R u36 Z1775 36),Z2652,Z4020⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R Z2907 u116 116),Z4130⟩⟩,⟨⟨(R u12 Z155 12),Z1322,(R (R Z2271 u76 76) u100 100),Z3319⟩,⟨Z532,Z1518,(R u127 Z2425 127),Z3824⟩,⟨Z954,(R u36 Z1831 36),(R u101 (R u85 Z2745 85) 101),Z4041⟩,⟨(R u85 Z1110 85),(R u36 Z2028 36),(R u121 Z2943 121),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1187 32),(R u121 Z2096 121),Z3167⟩,⟨(R Z349 u69 69),Z1372,Z2332,Z3503⟩,⟨(R u14 Z689 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2484,Z3982⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1898 101),Z2813,Z4083⟩⟩,⟨⟨(R u65 Z63 65),Z1221,Z2161,(R Z3207 u122 122)⟩,⟨(R u65 Z443 65),(R (R Z1446 u76 76) u96 96),Z2358,Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1727 36),(R (R Z2616 u59 59) u179 179),Z4004⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),Z2863,Z4115⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),Z2201,(R u127 Z3292 127)⟩,⟨(R u14 Z478 14),Z1500,Z2409,Z3757⟩,⟨Z923,Z1808,(R u36 Z2657 36),Z4025⟩,⟨(R u21 Z1079 21),(R u101 Z1997 101),(R Z2911 u116 116),Z4136⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1331,Z2276,Z3325⟩,⟨Z554,Z1544,Z2435,Z3868⟩,⟨Z962,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2768,Z4046⟩,⟨Z1129,Z2045,Z3097,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1193 32),Z2112,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z387,(R Z1389 u123 123),(R u14 Z2339 14),Z3519⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),Z1659,Z2488,Z3986⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),Z2838,Z4089⟩⟩,⟨⟨(R u65 Z68 65),(R Z1230 u96 96),(R Z2168 u122 122),(R u127 Z3240 127)⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),Z2369,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 Z1757 114),Z2632,Z4009⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R (R Z2880 u64 64) u184 184),Z4120⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2219 u123 123),(R u127 Z3298 127)⟩,⟨(R (R Z507 u76 76) u78 78),Z1507,(R u127 Z2414 127),Z3813⟩,⟨(R u114 Z929 114),(R Z1813 u100 100),(R u36 Z2667 36),Z4030⟩,⟨(R u21 Z1083 21),Z2011,(R u57 Z2926 57),Z4148⟩⟩,⟨⟨Z179,(R Z1339 u122 122),(R u37 Z2290 37),Z3375⟩,⟨Z558,(R (R Z1552 u78 78) u96 96),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3900⟩,⟨Z971,(R u37 Z1874 37),(R u114 Z2791 114),Z4052⟩,⟨(R u21 Z1140 21),Z2052,(R (R (R Z3102 u116 116) u122 122) u123 123),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1199 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3193⟩,⟨Z405,(R Z1393 u123 123),Z2343,Z3525⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1678 1) 37),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3992⟩,⟨Z1023,(R u37 Z1913 37),Z2842,Z4093⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2188,(R u127 Z3251 127)⟩,⟨(R u12 Z462 12),(R u85 Z1481 85),(R Z2378 u78 78),Z3663⟩,⟨Z894,(R u36 Z1770 36),(R (R Z2642 u116 116) u123 123),Z4013⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),Z2887,Z4126⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2250,Z3307⟩,⟨(R u12 Z520 12),(R u32 Z1513 32),(R u127 (R u79 Z2418 79) 127),Z3820⟩,⟨Z943,(R u36 Z1822 36),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨(R u85 Z1104 85),(R u36 Z2022 36),(R u121 Z2939 121),Z4152⟩⟩,⟨⟨Z286,Z1355,(R u101 Z2311 101),Z3488⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u63 63),Z2474,Z3905⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),Z2795,Z4058⟩,⟨(R u85 Z1157 85),(R Z2060 u100 100),(R Z3129 u63 63),(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
