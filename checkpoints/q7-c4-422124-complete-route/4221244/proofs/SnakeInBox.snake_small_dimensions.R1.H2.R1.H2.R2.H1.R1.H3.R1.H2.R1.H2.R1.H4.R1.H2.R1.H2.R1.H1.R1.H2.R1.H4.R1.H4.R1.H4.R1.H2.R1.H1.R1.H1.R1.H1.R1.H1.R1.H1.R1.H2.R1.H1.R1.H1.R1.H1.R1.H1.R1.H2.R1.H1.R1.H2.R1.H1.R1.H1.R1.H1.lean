import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2060716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 56628003266567) (lf 1468229558850871302) (lf 1941613)) (node (node (lf 110512261111941) (lf 1638507) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 6376005711) (lf 2023639)) (node (lf 1237015) (lf 483379) (lf 123709622509721) (lf 3293463)) (node (lf 104464343285902) (lf 16980091067) (lf 1876069) (lf 3342673))) (node (node (node (lf 4630814725) (lf 13423149096) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 114912455614601) (lf 1135037413930401964)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 53331750412305) (lf 68726792364093)) (node (lf 1253401) (lf 9002857885867424759956) (lf 14832853147) (lf 3326245)) (node (lf 12953329817) (lf 12953575611) (lf 9003074083391570215076) (lf 3195245))) (node (node (node (lf 2617434119) (lf 125356405981236) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 876623) (lf 508967238281003056)) (node (node (lf 2951695242168969052172) (lf 15435956326) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622121) (lf 1728595) (lf 17248936127)) (node (lf 7969822190145161576596) (lf 105565532881064) (lf 139103322218701) (lf 3178813)) (node (lf 417827) (lf 35738154827808) (lf 9076870068535266394278) (lf 83572547584016))) (node (node (node (lf 22541129293829) (lf 138551351017536) (lf 22541129293829) (lf 22541129293829)) (lf 483363) (lf 6241755205) (lf 2056439)) (node (lf 369322658980085779) (lf 91882494649641645491191824) (lf 1761367) (lf 3252619)) (node (lf 14832328845) (lf 35738222026805) (lf 53332622835744) (lf 3342661)) (node (lf 99517145063557) (lf 1613893) (lf 128108608659625) (lf 10200834072)))) (node (node (node (node (lf 286739) (lf 688163) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 127008023060679) (lf 68727060930637)) (node (node (lf 110512261243017) (lf 14362001492) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 7449862223) (lf 8389615675)) (node (lf 47830433718279) (lf 12550824083) (lf 123159866687640) (lf 3277083)) (node (lf 53328528744465) (lf 12953559213) (lf 57731139018789) (lf 3277149))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 128107668906181) (lf 13503521126143666995278)) (node (node (lf 96216999387271) (lf 126458870415456) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 62128917192721) (lf 68726725247036)) (node (lf 17593863946248) (lf 4228276263) (lf 53332555817045) (lf 3326247)) (node (lf 15101075617) (lf 1581247) (lf 61029808365607) (lf 3342701))) (node (node (node (lf 10134560903) (lf 12080513076) (lf 10134560903) (lf 10134560903)) (lf 128105521160329) (lf 1679555) (lf 1007715)) (node (node (lf 114910844559503) (lf 16912449643) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446959) (lf 6107619411) (lf 140754267521214)) (node (lf 155037179535378) (lf 1531963) (lf 1135030266232520908) (lf 3309885)) (node (lf 55528357437477) (lf 141300197695665) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925293) (lf 14832771277) (lf 2056419)) (node (lf 12013723795) (lf 106114751766697) (lf 47834259308566) (lf 3326211)) (node (lf 990879889287708812) (lf 68723839311925) (lf 141302345441441) (lf 3342663)) (node (lf 125906229502117) (lf 1459221259950268420) (lf 128108541542568) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 126455515512999) (lf 118211393151111) (lf 110016382146554406048989228)) (node (node (lf 1207006484530044932) (lf 876628) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 15906349229) (lf 16040730831) (lf 16980598971)) (node (lf 10256777027746147745798) (lf 4026966066) (lf 6376104027) (lf 3211553)) (node (lf 1297089471455625232) (lf 139100905971885) (lf 468429893160960036) (lf 3211615))) (node (node (node (lf 11074183301) (lf 11275206696) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 8560226109437932765320) (lf 16040911055)) (node (node (lf 11745222791) (lf 138553498501216) (lf 11745222791) (lf 11745222791)) (lf 12819226791) (lf 114912858284177) (lf 141304224522429)) (node (lf 119307280507029) (lf 4161159206) (lf 68725987057749) (lf 3260715)) (node (lf 12953329809) (lf 35738356260913) (lf 495453140528414758) (lf 3309935))) (node (node (node (lf 13355835527) (lf 12885590080) (lf 13355835527) (lf 13355835527)) (lf 8560118005452542083208) (lf 1925327) (lf 811059)) (node (lf 7674638247921714299016) (lf 62125695672361) (lf 14430134419) (lf 17249050817)) (node (lf 1794203) (lf 4228341787) (lf 1576312102422495310) (lf 3277119)) (node (lf 55528894341157) (lf 9445602264933595545760) (lf 7584161895) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 128655344124076) (lf 15906480325) (lf 1859763)) (node (lf 10268876947) (lf 7084346957107568115856) (lf 119311441649815) (lf 3293449)) (node (lf 12819112087) (lf 11658900736126696767532) (lf 1153045214430691488) (lf 3260747)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 893035) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 16912449571) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 8486430125394151096454) (lf 139104127590573)) (node (node (lf 13758505101) (lf 123159664394326) (lf 13758505101) (lf 13758505101)) (lf 3288719399) (lf 16040714383) (lf 2072701)) (node (lf 14429659287) (lf 101716973740181) (lf 8255168603) (lf 3326241)) (node (lf 1319057) (lf 1564735) (lf 9003074085041039229124) (lf 3228003))) (node (node (node (lf 1105927) (lf 13423247412) (lf 1105927) (lf 1105927)) (lf 101716705222821) (lf 647245) (lf 62129856946225)) (node (node (lf 44532435656713) (lf 15301738596) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 123709085556881) (lf 9445872513899808129212)) (node (lf 119307280490633) (lf 106115288703145) (lf 12839492372788973043788) (lf 3211569)) (node (lf 123708011454617) (lf 35738289143856) (lf 131407143526599) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 1679437) (lf 2056437)) (node (lf 1204243) (lf 62126769446953) (lf 50583239802948) (lf 3162371)) (node (lf 10403094669) (lf 12685107355) (lf 53332689952801) (lf 3195205)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 62129454227497) (lf 9664552976))) (node (node (node (lf 92918464454789) (lf 14362935382) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 15906480269) (lf 16980549813)) (node (lf 12147957909) (lf 1466419) (lf 9076770979996205891734) (lf 3244301)) (node (lf 855771900466610318) (lf 12953559227) (lf 1859683) (lf 3211601)) (node (lf 2751782919) (lf 56630687948871) (lf 1941739) (lf 15771828248))))) (node (node (node (node (node (lf 155653) (lf 12885426211) (lf 155653) (lf 155653)) (lf 6912532487) (lf 1468229559387742214) (lf 68727060930661)) (node (node (lf 92919001391241) (lf 1925320) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 7449747535) (lf 16577781975)) (node (lf 1677910035) (lf 417811) (lf 119311441666201) (lf 3326231)) (node (lf 104463940632718) (lf 106115557138605) (lf 59930162520133) (lf 3162451))) (node (node (node (lf 306264566675865605) (lf 11274977320) (lf 306264566675865605) (lf 306264566675865605)) (lf 468400752277372964) (lf 128107668906183) (lf 1957999)) (node (node (lf 1215997189231337478) (lf 14362214486) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 7449468967) (lf 62128917192781) (lf 68727664902236)) (node (lf 18143619768329) (lf 9002839869819446395028) (lf 14698569883) (lf 3162407)) (node (lf 15100813465) (lf 12953575611) (lf 9003074085041038983332) (lf 3244397))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 101716705222793) (lf 876635) (lf 508967238280806448)) (node (node (lf 114908697059469) (lf 138553901154406) (lf 114908697059469) (lf 114908697059469)) (lf 26941189333009) (lf 5839167571) (lf 140754267586798)) (node (lf 7969822186296669536392) (lf 105565532881048) (lf 15101305037) (lf 3195197)) (node (lf 811043) (lf 141300197728441) (lf 9076843046387410583718) (lf 9663963152))) (node (node (node (lf 22541666164741) (lf 1638595) (lf 22541666164741) (lf 22541666164741)) (lf 876603) (lf 7315497029) (lf 2023651)) (node (lf 10134659219) (lf 106114751783081) (lf 52232641372183) (lf 3260675)) (node (lf 14832279693) (lf 68723839311931) (lf 53332488618016) (lf 3211591)) (node (lf 125906229469349) (lf 55531042086981) (lf 128108608430249) (lf 92369177608216)))) (node (node (node (node (lf 1161947396767268868) (lf 14362001443) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127004935774343) (lf 118210990497927) (lf 68727060930605)) (node (node (lf 7379454313395251101828) (lf 15033172052) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 6375989263) (lf 13946297033705294348346)) (node (lf 5838675991) (lf 102266662445202) (lf 119311374549144) (lf 3293467)) (node (lf 53330676293657) (lf 139101174472877) (lf 59930162274341) (lf 3293533))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 128107668971721) (lf 13503521126143666995246)) (node (node (lf 113809185431687) (lf 15033262176) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 12396644407632502292496) (lf 141304224719069)) (node (lf 2147688456) (lf 4228276247) (lf 68725987057755) (lf 3162411)) (node (lf 10805780625) (lf 1564859) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 1925325) (lf 1007699)) (node (node (lf 114910844559501) (lf 16913358972) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 5839151123) (lf 140753999085758)) (node (lf 155037179789339) (lf 4228358203) (lf 53332690034775) (lf 3326269)) (node (lf 29139809902597) (lf 141300197630113) (lf 62129454243941) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 15302418532) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 15906513101) (lf 2056403)) (node (lf 12013756563) (lf 97318390276241) (lf 51682885550102) (lf 3350935)) (node (lf 990895282853200020) (lf 68723839311917) (lf 141302345375905) (lf 3162443)) (node (lf 125906229436549) (lf 125907840344261) (lf 128108541313192) (lf 13423018008)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 127007486173319) (lf 110016824881924623630434348)) (node (node (lf 9731940485) (lf 1925204) (lf 9731940485) (lf 9731940485)) (lf 15906218125) (lf 14027448463) (lf 2056411)) (node (lf 10268893331) (lf 3557179428) (lf 8255152219) (lf 3244321)) (node (lf 1297089473536073752) (lf 16980091061) (lf 486445941139210276) (lf 3318163))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 8560262138234951729288) (lf 16040911023)) (node (node (lf 13892968591) (lf 126459138850916) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 123709085573265) (lf 9445872513900345131228)) (node (lf 101715094462601) (lf 4161159190) (lf 68725987057741) (lf 3309867)) (node (lf 15100813457) (lf 35738356260897) (lf 468430992672604198) (lf 3342703))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 1794243) (lf 679987)) (node (lf 7674638256168252850316) (lf 35737416605713) (lf 14698569875) (lf 17248821441)) (node (lf 14698111123) (lf 8254906427) (lf 1843297) (lf 3326271)) (node (lf 55528894275589) (lf 9445602264933595480224) (lf 62129454243881) (lf 123154966773776))) (node (node (node (lf 110511187370119) (lf 1597552) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 13758931085) (lf 1728691)) (node (lf 99516071190675) (lf 864788446912544936) (lf 1108004270019068102) (lf 3326217)) (node (lf 10403111055) (lf 11658900734477227950124) (lf 1153045214430625952) (lf 3293515)) (node (lf 1368103) (lf 918844288368394372) (lf 909419) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 119310502125765) (lf 130307497500845)) (node (node (lf 11610988677) (lf 125358687682646) (lf 11610988677) (lf 11610988677)) (lf 4228259887) (lf 1071971074416623758) (lf 68727732019293)) (node (lf 118207768879239) (lf 99517816152213) (lf 6376087579) (lf 3178789)) (node (lf 1581217) (lf 4362592315) (lf 9003074085041039229092) (lf 3309923))) (node (node (node (lf 1543577607) (lf 12080283700) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 745549) (lf 62129856716849)) (node (node (lf 44533509398537) (lf 138553766936676) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 123709085524113) (lf 9335178535360133824700)) (node (lf 119309428007061) (lf 106115288703129) (lf 139103322218715) (lf 3244337)) (node (lf 123708011454609) (lf 35738289143840) (lf 131407143297191) (lf 3277179))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 876589) (lf 5436448837) (lf 2007267)) (node (lf 1812127763) (lf 62125695639569) (lf 6174711890) (lf 3187075)) (node (lf 12684845205) (lf 12550824091) (lf 53332555735073) (lf 3227973)) (node (lf 99517413531813) (lf 1630403) (lf 7047258153) (lf 15771762704))) (node (node (node (lf 110510650499205) (lf 15034024032) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 8707854109071898083468) (lf 16443547829)) (node (lf 99516071190661) (lf 434227) (lf 1108004270018969750) (lf 3211535)) (node (lf 87971266216078) (lf 139101174472891) (lf 6913040483) (lf 3244369)) (node (lf 6912548903) (lf 56630151012359) (lf 1958123) (lf 10201464856))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 118211393167559) (lf 62129722662989)) (node (node (lf 110511187435657) (lf 1638512) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 6375989319) (lf 2056315)) (node (lf 47830433718291) (lf 12550840499) (lf 123709622395033) (lf 3162395)) (node (lf 1318945) (lf 12953559221) (lf 59930162520101) (lf 3178845))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 119310502125705) (lf 62129856897103)) (node (node (lf 1216014783430647814) (lf 138552827412566) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 53331750395921) (lf 68727664902204)) (node (lf 2147688470) (lf 9002857884217955877012) (lf 1126020867820241050) (lf 3211559)) (node (lf 12953329809) (lf 12953575599) (lf 1892455) (lf 3260781))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 128105521225897) (lf 1486246157188972620) (lf 508967238012370992)) (node (node (lf 97316511015049) (lf 917611) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688745) (lf 6107603027) (lf 1153058960071049406)) (node (lf 7969822190145161576584) (lf 101716906541208) (lf 16980386013) (lf 3244349)) (node (lf 1351717) (lf 106115557105825) (lf 9076870068535266164902) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 1597524) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 7315628109) (lf 2023635)) (node (lf 10403094675) (lf 97318524493969) (lf 51682885648454) (lf 3293443)) (node (lf 14832607373) (lf 68723570860085) (lf 141302345474265) (lf 3227975)) (node (lf 125905424130181) (lf 55531042021381) (lf 128108474212521) (lf 98966247473176)))) (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 127007083520135) (lf 68726792429645)) (node (node (lf 7379454317793297612932) (lf 15301640276) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 4058707078566841466894) (lf 2072827)) (node (lf 5838659603) (lf 1482805) (lf 123159866572952) (lf 3326235)) (node (lf 53330676293649) (lf 16980123837) (lf 486445941139456068) (lf 3342685))) (node (node (node (lf 11074117765) (lf 11275165736) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 8560262142083443769540) (lf 13503521126143666798638)) (node (node (lf 11745239183) (lf 15772418144) (lf 11745239183) (lf 11745239183)) (lf 11879702671) (lf 12396716465226540220432) (lf 141304224653533)) (node (lf 88520954929301) (lf 3422871575) (lf 68725718605909) (lf 3195179)) (node (lf 12953329817) (lf 1564847) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 1695939) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 16912449648) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 12470404365078758055954) (lf 137455464202430)) (node (lf 1269907) (lf 4094124083) (lf 53332690001999) (lf 3211583)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 7047274597) (lf 13422952464))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 14027432077) (lf 2056371)) (node (lf 14161240211) (lf 106114751766673) (lf 119311441748167) (lf 3178761)) (node (lf 990895282853200012) (lf 68723570810925) (lf 1153045214430691536) (lf 3195211)) (node (lf 810742502202318980) (lf 112713432342661) (lf 128108407095464) (lf 10201235480)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 126455515504774) (lf 127008023044231) (lf 110016824868412175078228012)) (node (node (lf 95117487743109) (lf 917588) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 16040714439) (lf 2056379)) (node (lf 118207768879251) (lf 4026966052) (lf 6241869851) (lf 3277089)) (node (lf 1297089473536073744) (lf 16980091053) (lf 130307497681061) (lf 3342687))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 8560262142083443769480) (lf 16040714415)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 123709085556937) (lf 9445872513900345131196)) (node (lf 119309428007063) (lf 3355754518) (lf 68725718556749) (lf 3326251)) (node (lf 15101075617) (lf 35738356162593) (lf 495453140528185382) (lf 3252619))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 1925339) (lf 67076786634802)) (node (lf 7674638256168252850312) (lf 62126769446957) (lf 981902380672499858) (lf 141304224555201)) (node (lf 10805797013) (lf 4501284810151336230938) (lf 53332690051153) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 7047274537) (lf 125353990062096))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 15906611405) (lf 9224480056518695862450)) (node (lf 12147925139) (lf 797232803100295312) (lf 972895731106496662) (lf 3178765)) (node (lf 12819062935) (lf 11658900736126696718380) (lf 1153045214162190496) (lf 3342667)) (node (lf 3154452519) (lf 1026932878448541828) (lf 876643) (lf 126454038577176)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 57727112241189) (lf 110514274869385) (lf 139104127393965)) (node (node (lf 13758472325) (lf 126458199326806) (lf 13758472325) (lf 13758472325)) (lf 3288719375) (lf 1712209) (lf 68727732019261)) (node (lf 14429642899) (lf 6936804533563976614036) (lf 14832853203) (lf 3227941)) (node (lf 1843361) (lf 4362592303) (lf 8707908163813707907236) (lf 3342691))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 128104984289445) (lf 876621) (lf 62129722499121)) (node (node (lf 1771031555610981269512) (lf 15435915366) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8781505959783715618958) (lf 1008921229322191048) (lf 9445872510601273245884)) (node (lf 6789122479188201341064) (lf 101716973658265) (lf 15101305051) (lf 3309873)) (node (lf 303139) (lf 292768064666468384) (lf 135805189808295) (lf 3309947))) (node (node (node (lf 22541666164743) (lf 15772155968) (lf 22541666164743) (lf 22541666164743)) (lf 385059) (lf 6241787981) (lf 2007251)) (node (lf 3422740499) (lf 62126769446929) (lf 5704925252) (lf 3195139)) (node (lf 14832328853) (lf 9224227824150620029082) (lf 53332622934096) (lf 3260741)) (node (lf 95119098552453) (lf 1728707) (lf 7584161833) (lf 9664593936))) (node (node (node (lf 92919001325701) (lf 15302459492) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 1695823) (lf 138554908639412)) (node (lf 12147925125) (lf 3959857203) (lf 1108003719927611542) (lf 3244303)) (node (lf 104464343318678) (lf 12685107381) (lf 13060772241828668530722) (lf 3260753)) (node (lf 56627600613383) (lf 56630687883271) (lf 1925347) (lf 138548666662936))))) (node (node (node (node (node (lf 286727) (lf 1638435) (lf 286727) (lf 286727)) (lf 96218610196615) (lf 127007486189767) (lf 62129722662957)) (node (node (lf 110512261177481) (lf 16913072252) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 7449731143) (lf 8389615707)) (node (lf 1677910023) (lf 12148170899) (lf 123159866687688) (lf 3244315)) (node (lf 35736342700049) (lf 139101174472885) (lf 55531981545509) (lf 3244381))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 128106595147913) (lf 62129856897071)) (node (node (lf 9731956871) (lf 125359358771296) (lf 9731956871) (lf 9731956871)) (lf 4058562945784431820814) (lf 62127843418129) (lf 68727664771132)) (node (lf 1677901832) (lf 9002857885867424645268) (lf 1810525) (lf 3309863)) (node (lf 15100813457) (lf 12953575599) (lf 57731273252903) (lf 3309933))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 128104984289417) (lf 1695949) (lf 508966138500743216)) (node (node (lf 114908697059465) (lf 1925232) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622097) (lf 5704933395) (lf 140754267586750)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 16980353229) (lf 3277117)) (node (lf 29140078370853) (lf 141300197728433) (lf 9076870067985174806694) (lf 98965710602256))) (node (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532077) (lf 14027432133) (lf 2023603)) (node (lf 10403111059) (lf 106114751783057) (lf 51682885648406) (lf 3318163)) (node (lf 846764701211852940) (lf 35738221977645) (lf 141302345441489) (lf 3293511)) (node (lf 99517413499013) (lf 1459212463857246212) (lf 128108541542600) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 95668787273862) (lf 127008023109831) (lf 68726792429613)) (node (node (lf 1207006484530069517) (lf 15435874388) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12684992653) (lf 14027448519) (lf 16980599003)) (node (lf 5838659591) (lf 32988906012708) (lf 1794139) (lf 3178785)) (node (lf 1297071879269580816) (lf 12685058221) (lf 486445941139456036) (lf 3162463))) (node (node (node (lf 13221601413) (lf 15771959336) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 7969930299079227113608) (lf 13503516619794991923246)) (node (node (lf 13892722831) (lf 15033303136) (lf 13892722831) (lf 13892722831)) (lf 16040468655) (lf 123709085573321) (lf 141304224653501)) (node (lf 101715094462613) (lf 4228177943) (lf 53332555767885) (lf 3244331)) (node (lf 15100813465) (lf 1581121) (lf 495453140528414790) (lf 3285391))) (node (node (node (lf 11208351879) (lf 13423345728) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 1794255) (lf 811091)) (node (lf 7674566190327676371080) (lf 26941055115281) (lf 14698602707) (lf 17249050849)) (node (lf 1532059) (lf 8254890043) (lf 1576312652513886286) (lf 3244351)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 57731273498665) (lf 9664364560))) (node (node (node (lf 110510650499207) (lf 1597547) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 14832738501) (lf 1859795)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 135804250415303) (lf 3211529)) (node (lf 990895282853150860) (lf 11658630518499585720364) (lf 1013430876934635680) (lf 3244363)) (node (lf 1026915284316102788) (lf 125907571875973) (lf 1925227) (lf 117657945423896)))) (node (node (node (node (lf 106662426886276) (lf 917539) (lf 106662426886276) (lf 106662426886276)) (lf 1384489) (lf 7896134315035445444742) (lf 139104127590605)) (node (node (lf 11611021453) (lf 16912449620) (lf 11611021453) (lf 11611021453)) (lf 1433647) (lf 13893165199) (lf 16846119099)) (node (lf 10268893319) (lf 101716973740197) (lf 6376087635) (lf 3293473)) (node (lf 1319065) (lf 9298023808194401697964) (lf 130307766132933) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 8560262142083443753096) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 114912724066449) (lf 9445872513900345000124)) (node (lf 101715094446217) (lf 4161060886) (lf 12839492374438441861196) (lf 3178801)) (node (lf 106113677861009) (lf 35738221944865) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 1053962173398220994) (lf 2023669)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 51132995625029) (lf 141304157438144)) (node (lf 10805797005) (lf 12819341499) (lf 53332690051105) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 7584161893) (lf 126453501706256))) (node (node (node (lf 84122371432581) (lf 1638484) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 14832738445) (lf 16980549861)) (node (lf 10268876933) (lf 864788446912544912) (lf 1108004270019068054) (lf 3195149)) (node (lf 12819062927) (lf 106115557187765) (lf 9445746396616225063072) (lf 3178833)) (node (lf 56628003282983) (lf 1630279) (lf 1007723) (lf 10201423896)))) (node (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 119311039013063) (lf 1067481769849749676)) (node (node (lf 13758734477) (lf 14362173526) (lf 13758734477) (lf 13758734477)) (lf 7449485359) (lf 62128917192783) (lf 68727731888189)) (node (lf 14429642887) (lf 9002857885867424759972) (lf 16846135515) (lf 3309861)) (node (lf 10805780625) (lf 1432179870104240174) (lf 9003056068993060733092) (lf 3178861))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 128105521160357) (lf 745551) (lf 508967238281003088)) (node (node (lf 2951623176328392572936) (lf 15772467302) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450033) (lf 1008921229322190992) (lf 17249034479)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 16980353243) (lf 3326257)) (node (lf 319523) (lf 35738289045536) (lf 9076870068535266394310) (lf 3342715))) (node (node (node (lf 13745036271621) (lf 12885819456) (lf 13745036271621) (lf 13745036271621)) (lf 483375) (lf 7315529805) (lf 2007219)) (node (lf 5570224147) (lf 91882494582086001678942224) (lf 6174711876) (lf 3227907)) (node (lf 12684845197) (lf 1548349) (lf 53332622934048) (lf 3293509)) (node (lf 125905692598437) (lf 1859779) (lf 128108608659657) (lf 138548129792016))) (node (node (node (lf 110511187370117) (lf 15436677222) (lf 110511187370117) (lf 110511187370117)) (lf 4094009357) (lf 5436465223) (lf 2023655)) (node (lf 810731505810817156) (lf 3557187603) (lf 123709622509769) (lf 3211543)) (node (lf 104464343318670) (lf 139100906021045) (lf 15504023779) (lf 3293521)) (node (lf 6912598055) (lf 1468220762757849094) (lf 2056427) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a467c42b0979 0x1534272468b8bee 0x197c19348d187f2 0x79c1c7831d863a) (w 0x78418e48d381fa 0x130c27348d581fa 0x3dc07c81ec91af 0x1a8c32584d891b3)) (q (w 0xe8c1d3827091b7 0x237e2f1843091bb 0x1ae22bbc6d30aed 0xc4235cc6bd0cb2) (w 0xcec19046bd85f6 0x1a0427948e1870a 0x16cc328833491c7 0x174031800a91cb))) (q (q (w 0x167432d85a291cf 0x168e0fa83308b3b 0x1702474c2bb0169 0x492475c6670ce2) (w 0x19ac36148ed8216 0x194c27348ef8cca 0x23ce17d833291e3 0x13da47ac4c309b5)) (q (w 0x23e608c88f78d02 0x23ee0a680f502cd 0x23f60898117002d 0x13d627a866509f5) (w 0xac410a48ff880a 0x22c40d488609203 0x24160d181449207 0x241e19e833b1039)))) (q (q (q (w 0x16ba484c1a10289 0xcfc484490b8af6 0x1a3436886b6921b 0x24463dc876c921f) (w 0x1ada3d2c7af0f49 0x19e448749138d1a 0x1b4c2b84915870e 0x1ada48cc1a9122f)) (q (w 0x246e367868d0722 0x2476445850510ed 0x226248fc5d10c89 0x21e2490c87b0a06) (w 0x248649085010a0a 0x68c413890d10a9 0x102c02c490d828a 0x24961d486c69247))) (q (q (w 0x170a493c5e50fe5 0x102427c49298812 0x1f8c19c87e69257 0x141442a492d920e) (w 0x1a3435a492f909e 0x1a0420584fa9263 0x78c45b827089f7 0x82c02c493383b6)) (q (w 0x244e3678912926b 0x44249bc6670641 0xba413849398dfe 0x24f60cb817a9277) (w 0x1aea49fc2fb0625 0x1c024a0c5270c02 0x7cc19846e78dce 0x20d419f881a8e03))))) (q (q (q (q (w 0x1e4c3b94907920e 0x250e13284450e66 0x5a4a2c3070641 0x76c18e49478816) (w 0x6841d483d49293 0x99437587349297 0x25361d481808e6b 0x253e1c986790d6d)) (q (w 0x20ea4a8c399077d 0x119c21a495381f2 0x1bac38149558866 0x255e14182708e07) (w 0x1fca4acc4c309b9 0x253a4adc7fb0bae 0x6e441a494f8d1a 0xf6c4a3495d907e))) (q (q (w 0x222c0dc8850928f 0x6bc0d6885492bf 0x258e30086b892c3 0x4f24b2c68f0a49) (w 0x194c26e49678342 0x1cce399826492d3 0x94a4b5c1a30ae9 0x5ea4b6c5e30416)) (q (w 0x54c292496f82a2 0x6a44a6415389a6 0x46443388fc929b 0x23f643288fc92e3) (w 0x25ce0d6838d07ad 0x25d6207840710f1 0x10da4bbc085027d 0xf024bcc49d00b6)))) (q (q (q (w 0x3dc0a3497b85ba 0x25fe0ac80cc92fb 0x1eaa4c0c67306b9 0x88a4c1c4451222) (w 0x1a343614985838a 0x26263da86de930f 0x18824c5c00b0e5e 0x26362cc859f051a)) (q (w 0xdfe1bf839104e1 0x111400589890edd 0x263e17d830e9313 0x163a4c8c7b50edd) (w 0x14fc29249938c92 0xc14138499582a2 0x266630b8598932f 0x166a1dec35f0779))) (q (q (w 0x1a4433a499b8c2e 0xbec198499d8612 0xe041ca8270933f 0xe5637586e88703) (w 0x1632374c6930ce9 0x1662375c4d90c9e 0x268e26c89a187c2 0x88a4a2c0f51289)) (q (w 0x269e2ec89a5839a 0x19d24d4c64f09b9 0x130c27249ab8d1e 0x26be34a8270935b) (w 0x1a924d8c3690781 0xe2446e49b38c16 0x26d60cd83d707aa 0x158a4dbc4a90ac1)))))) (q (q (q (q (q (w 0x1b7c00549b9893a 0x194c26d49bb8dc2 0x5f24dfc313137b 0xd7c35349c1829e) (w 0x21f430188849387 0x271e0328128938b 0x1a8a4e4c3690d4d 0x82413849cb88c6)) (q (w 0x273e0a7816c939b 0xc424c5c98b04c9 0x27264e483690c9a 0x9924e8c81d1036) (w 0x1944198472f8e5e 0x136c32586a293a7 0x275e324858c93ab 0x9c23b7c76f0889))) (q (q (w 0xdf413849d986ee 0x276e42e837d871e 0x277626c864b0d4d 0x277e34981510a49) (w 0x2324f0c4d11339 0x3ac18549e38052 0x279604b82948617 0x5ba4f3c4a90f99)) (q (w 0x1b7c47349e98126 0x18642cd46df8dc2 0x239e29489888dc3 0x1b6636d86d90015) (w 0xf3236dc14d02f9 0x42c27449eb86be 0x26be2ff89ae93db 0x27be0de81c10625)))) (q (q (q (w 0x19d24f8c6930d99 0x1943e849f389a6 0x27de1f084d893eb 0xf324fcc1070251) (w 0x54422b49fb834a 0x27fe34686c493fb 0xcd2500c399066d 0x194c19a4a0385f6)) (q (w 0x34a503c4e9140b 0x19343534a09812e 0x1edc3824a0b8622 0x283608081808e0b) (w 0x33a507c3ab0d99 0x40409e4a1180ee 0x28560a8816a9427 0x1a9250bc6030d45))) (q (q (w 0x1e4250cc60b06da 0x24462a884451222 0xe5a508c0931421 0x1a54507435986b2) (w 0xace15980b4872f 0xf02507c089028d 0xe0c4ec4a1b85ae 0x5f424b89fc93b3)) (q (w 0x163a4fec3db0302 0x16ba50ec3130ca2 0x28862748a1f8c9e 0x1ad43368283063d) (w 0x2cc0bf4a23850e 0x289604b816e8167 0x13ca513c63304e1 0xa0c18e4a29899e))))) (q (q (q (q (w 0x232c4ec4a2b87ae 0xe241384a2d870e 0xf842d04a2f86f2 0x1d663dc87589463) (w 0x7bc18f4a338ef2 0xc7251ac267060a 0x193c2d94a37838a 0x28ee29e85709473)) (q (w 0x1a9251ec07f12f9 0x188c3614a3f8c06 0x51401381409483 0x291607c831c9487) (w 0x291e0f983f70b85 0xd7251cca3909d1 0xa418e4a49829e 0x16ec3664a4b804e))) (q (q (w 0x293e0a7816a949b 0x83a528c6d307a1 0x255a158c2b100a6 0x1342e149578556) (w 0xc9c182895694a7 0x1b12193c3d70642 0x295633f85c70cd2 0x295e32d8671063d)) (q (w 0xc8a52cc67f0b85 0x2a52dc65b0ce2 0x19fc2e04395872a 0x17742ed88b894bb) (w 0x298605380d494bf 0x298e33d81eb0645 0x10d2532c57b0b61 0xd7c51b4a67881a)))) (q (q (q (w 0x29a631186cc946f 0xb5c3ee4a6b8732 0xb40b74a6d85b2 0x29c62bd85b294df) (w 0x29ce3e082db0ff5 0x233253ac0af0935 0x225253bc7df05b6 0x33253cc7cf05b6)) (q (w 0x1f3253dc04b009e 0x26ba53ec88505b6 0xb6c42f4a7f855e 0x26443ad4a818f92) (w 0x2a0e1f48991888a 0x2212542c6030c12 0xeac3634a878bba 0x1ad2544c9af04e2))) (q (q (w 0xc84193866d0bf2 0x1b2a193c38707a2 0x7ba364c6c90cc2 0x23a2365c02d0516) (w 0x13c15948e98932 0x18de2fd86368567 0x105a20cc3db0831 0xf7426a441787b6)) (q (w 0xfd61ec83f489ab 0x23fa1f9c3d907e5 0x17e430f48ff89fe 0x18862fc86208c3f) (w 0x2382185c35b0615 0x17c430a435b81f2 0x184e2f886128c2b 0x812308c5f10c21))))))) (q (q (q (q (q (q (w 0x6f40ea4205837e 0x18b62f9862c83ab 0x18a2317c5f30c5d 0x17cc31546298be6) (w 0x15f62fa857c8c57 0x7620ebc1bd03ad 0x19e448d41d9837a 0x246e08f84fa91c3)) (q (w 0x266a4b6c07512d9 0x19dc370499b8cee 0x28460d58a108dc3 0x27f2511c3911445) (w 0x17c454249fd833a 0x1b96372800a950b 0x2a36ec6dd0015 0x1cac132400b8dc6))) (q (q (w 0x1cae39682648dc7 0x1112132c73104c9 0x1db4222472d8ed6 0x1dae3b884448e63) (w 0x11123b6c7730889 0x1e0c26644458eea 0x1dc63cc857c899b 0x15f23b9c79d0af9)) (q (w 0x1e5c2be47758f36 0x1e0e3dd868a8afb 0x1a2a3cbc7bf0d15 0x1edc391468b8f7a) (w 0x1e3e3db878e8e47 0x1cb2371c7b70dc5 0x1edc266472d8f6e 0x15f63db857c899b)))) (q (q (q (w 0x1d0a37bc7b90ded 0x1ee43d047438f72 0x1b763dc86dc8f33 0x1cc2395c7b90e55) (w 0x1ed438e47318f72 0x1d6e3da875a8e3b 0x1dc23b2c7b50ec9 0x1ebc3ae47718f6a)) (q (w 0x1df63d7877c8ebb 0x992005c7af0015 0x1ebc3b542658f5e 0x1bc63c986f08ed7) (w 0x1c5a385c7930e15 0x1e4c3af47178f26 0x1d9e3c987668ebf 0x1e2a3bfc7930efd))) (q (q (w 0x1e4c372478b8f26 0x1db63c9876c8dcb 0x1c823a9c7550ea5 0x1d5438647218eaa) (w 0x1ca63aa87288e1b 0x1d2a379c7550de5 0x1d5438c474b8eaa 0x1cfe3aa873e8e33)) (q (w 0x5a3aac871002d 0xf7400b444d889a 0xf661ec801687bb 0x5a3c9c805002d) (w 0xf6c00b479b90de 0xf7e1ef801687b7 0x5a224c449002d 0x207c00b445388a6))))) (q (q (q (q (w 0x1e8643580168f3b 0x5a3d7c863002d 0x213400b47b590ca 0x1ee643a80168f6f) (w 0x5a3ddc873002d 0x21b400b47bd90ce 0x1fa63f480168f7f 0x5a402c869002d)) (q (w 0x1f2c00b481f906e 0x5600a8456802f 0x115a007c00f08ad 0x70c3b940138026) (w 0x1dce0e1877488af 0x1dc22bec1c30af9 0x19e451147718386 0x1f2e0e68a1c8eeb))) (q (q (w 0x20de17f82fd1315 0x213630f82910d6d 0x25b4128828303e1 0xefa431c20b0bc6) (w 0x175c420486585ba 0x175c43e48679092 0x22ec2eb88cc90d3 0x22342eb889490d7)) (q (w 0x17342eb88c090db 0x213642686b290df 0x29fa438c0650451 0x1b1c142c6c9050a) (w 0x1a041d483d507a2 0x21c616d887090e7 0x21d604c84b701ad 0x28d41828031063d)))) (q (q (q (w 0xf443ba82ab04e2 0xf9a155c32707ae 0x1b2c0b743278eae 0x19243514775863a) (w 0x13144c4496d8b1e 0x128c2b14989898e 0x288e1a58942943b 0xc7c23a828d0c3d)) (q (w 0x198433386b50d6e 0x29fe4b48310946b 0x1902545c68d0d8d 0x27fc3008a8d8c46) (w 0xe641af8a351262 0x62c16c83bf0782 0xaaa51ac86d0cf2 0x1f3a155c3870cf2))) (q (q (w 0x6142b184a9034a 0xc414681ee951f 0x1adc336831f0642 0xaac54785270d72) (w 0x85c51a8851070e 0x88a0f7c8930cf2 0xdca146c1c503e6 0x181c51ac6e30e82)) (q (w 0xe7436686230c82 0xe641a586810d1a 0x62c16c83bf0782 0x22444048699061a) (w 0xbb41738270951f 0x2a4e08189ba9523 0x2a3c54ac6d110a1 0x7be436888d03de)))))) (q (q (q (q (q (w 0x2a3e2e384090bd9 0x2a5e24f84a30889 0x2a66113832f024d 0x52254dc0f50f69) (w 0x181431f40db81b6 0x49c10f8336953b 0x2a860fd8a64953f 0x25062b189410c8d)) (q (w 0x48454a83af068d 0x2a5644481ef042e 0x1a44551c3051491 0xea4552c3d31522) (w 0x4a41978226954f 0x180452086409553 0x19e4340868d1262 0x2a3c2e04aab90da))) (q (q (w 0x7cc10c858f0af2 0xc044c54a8f842e 0x262e1128331039e 0x1a0c3118639151d) (w 0x223443681fb111e 0x262c110858e951f 0xcc408381030ca2 0x21b431c8a8f066e)) (q (w 0xb144488809111a 0xea41e94a8f85a2 0x29e40d282bf155b 0x48454a83471556) (w 0x7be44481ef042e 0x7ba54ac2d90781 0x262426d41ef8726 0x2aae2ad849f0946)))) (q (q (q (w 0x1902557c06300ba 0x88a558c5f10be6 0x2652559c1bf037a 0x3ba4cac68f099e) (w 0x53418384d1023a 0x24c3d080ef81ea 0x2a665578a98956b 0x18ba55bc4090b8d)) (q (w 0x88c3b681fb0f62 0x137426d858b0a52 0x1e9c30a4ab99312 0x262426c4abb8eda) (w 0x89c0e7858b03f2 0x40c0924abd8452 0x18c02e8394957f 0x2b0e55f812b1583))) (q (q (w 0xe5418081030665 0x7240fc81f50e6a 0x2b161148227039e 0x40c563c3030665) (w 0x2b245608ac49593 0xdd40a483549583 0x1c2421f86530c96 0x18bc26e87490e66)) (q (w 0x7e40fa86e50016 0x89c0e7858b03f6 0x2b2434c830d0452 0x13620a4cac10f66) (w 0x1a0454547098a52 0x191c30089309583 0x2b2e1cc8ac0958b 0x158c323852712c5))))) (q (q (q (q (w 0x2b3e01084de959b 0x8a411381f91556 0x2b14568c55b155e 0x131426d4ac58cf2) (w 0x2a5c56ac52915a7 0x2b3456ccac315af 0xe643644ac5958a 0x2acc5588ac4959b)) (q (w 0x2b162ee86d103de 0x191256dc4750c3d 0x2a6456ec6cd0c46 0x194c1994a998732) (w 0x48c29384db15bf 0x180430381490d76 0x2a6456886470c8a 0x1a040c5868d0cf2))) (q (q (w 0x5260c5885310ae 0x250254cc5830ca9 0x19e4346814915b2 0x7bc5588ab3158a) (w 0x29c0c041498bba 0x28762978a1c958b 0x1b4456cc3a91581 0x163c0e783e695c3)) (q (w 0x6643e44ae38b1a 0x2aa436f872e95cb 0x7ec2d946df873a 0x1ada574c57b15cf) (w 0x10144714aeb88ea 0x4c00a87b695db 0x162c3234aef801e 0x5261c9814895e3)))) (q (q (q (w 0x1efc579c09301ad 0x102c20f84250fae 0x48c1124af58812 0x7040de833515ef) (w 0x7e419a4af9837e 0x24c03d80d695f7 0x1edc5258af295fb 0x2a2c36887c9068e)) (q (w 0x85c07784fd023e 0x1b445454aff857e 0x2164581c6811603 0x1a0c2048afe960b) (w 0x130426d4b07960a 0xb640908b071613 0x61416d855b093a 0x2c1e2ee863b1542))) (q (q (w 0x41c26f83e51555 0x2c0c4274aab8ab6 0x2aac54f8399160e 0x2aae2ee8af905b2) (w 0xfdc2048ae91609 0x1edc25b800e9607 0x17ec248811f0f92 0x2a2c36684fd0da2)) (q (w 0x3bc4ca8aff0d1a 0x29860378a6095ff 0x1aec582c52709b5 0x130431f8601160f) (w 0x1a043668aff0c46 0xb6c33c8b030d1a 0x29c4914aff85b2 0x234c27e83dd00de)))))))) (q (q (q (q (q (q (q (w 0xd1c42c82710812 0xeb41d587c910ba 0x85c07786810752 0x2c0e300863e9247) (w 0x262c0f981fb1245 0x2a7c08081070246 0x48457f83991592 0xb4416282d90bba)) (q (w 0x2a9a491c18505b6 0x213c53e88830da2 0x61416c8aab1246 0x2ab2491c5dd15f2) (w 0x29f642d898b8da2 0x29f44918ae110ad 0x248e0c282d9057e 0x1ec00784b101ad))) (q (q (w 0x47c5624a7d8126 0x29c04b80cc954f 0x248c4c588529557 0x7bc0a482d9057e) (w 0x262a491c393030a 0xf940114aff857e 0x18fa585c1cf00c6 0x203a586c5f10be6)) (q (w 0x2c3e0de81c30b1e 0x1804588c4890c7d 0x14bc29486bb088a 0x2b5c2b185610a4e) (w 0x200c42d868d1586 0x177416c867915c2 0x7be49181ef0292 0x69416c8aff10a5)))) (q (q (q (w 0xb6c0f788530fa2 0x5261c9814905b2 0xcd40f7c1071525 0x248c19581269247) (w 0x1632491c225039e 0x14c42b14a938c06 0x17dc35288c895af 0x1d041b74aff8be2)) (q (w 0xd3c58ac6e31627 0x14c435486a3162f 0x1cd454b4b198c06 0x1a8c2b18687069e) (w 0x14c44b64b1b8d52 0x6c453b4b1d8c06 0x203c58e8818963f 0x5cc0b34b21837a))) (q (q (w 0x1ec07e8093019a 0x2c8e077811f0f72 0x1ee400784b715f9 0x5f405380af02a2) (w 0xea40778b230302 0xafc465888714ee 0x192c26d4b25830a 0x14c430189d4964f)) (q (w 0x2c561a58b149653 0x2a7e54f8b270d4e 0x79c595c4750529 0x9c400780fd02de) (w 0x5440a787a1156a 0x5f405380af015a 0x2cb607788b70302 0x2cb445a8101153d))))) (q (q (q (q (w 0x14c459487d50752 0xafc1868185164a 0xb4416282d905b6 0x29c3dc4b259642) (w 0x2bf41d480ef0302 0x158c24e8b1f1646 0xa52597ca77057e 0x1ee4138809303ce)) (q (w 0x5f405380ad029e 0x3bc59186010302 0x1584244863f0752 0x14a42228b1f152e) (w 0x221c53b8b2f0a5e 0x29de15f88c91196 0x1a8c2fb8687152d 0x29dc29885630c7a))) (q (q (w 0xe145908b251586 0x1cbc491833094ef 0xd3c58fc2210432 0x1aa4351896d0c9a) (w 0x1a1458a8a3e9643 0x18fc3118a8f0d9a 0x17741d48b210ab6 0x202416882c505b2)) (q (w 0x1a0444686031122 0x1a2458f858e962b 0x288a58fc64d0c92 0x158431f8a8f0912) (w 0x202416882c50bba 0x87c0954a239122 0xc041a58a8f8662 0x28fc5118a970e6a)))) (q (q (q (w 0x2c6c299852b163e 0x20244488603162a 0xc3453b8897111a 0x52416882c50bba) (w 0x216c58c88509447 0x288c43088571006 0xc3416c82c505a2 0x17455c4a238292)) (q (w 0x15742448abd00c6 0x18145588ab30c8a 0x127c5578abc94ef 0xcda557c6051566) (w 0x7d41528abd0246 0x19142ae8a770912 0x2ac45598605155e 0x2acc568864694ef))) (q (q (w 0x2ba457a4aaf9562 0x2c8c27b84fd07ee 0xe5c3668a910cd6 0x29dc2ad86450c46) (w 0x3bc34083a9155e 0x232c44387df070a 0x29de0c481851176 0x1a1c1a7872d1625)) (q (w 0x1aa4351849f0946 0x2c7430181c90c8e 0x332557c5311562 0x59c19281730052) (w 0x47c3d08ab501fa 0x2a4432c866d165a 0x3bc45b83970d9a 0x2ad61d48681070a)))))) (q (q (q (q (q (w 0xd2c1cf82650ea1 0x2ba659386a69573 0x188c3228ab315a1 0x29dc55787d5156a) (w 0x2ac418681850312 0x1cca53bc3af0bba 0x88c32a81f50602 0x1364372858b0b06)) (q (w 0x131428c806300ba 0x158c24f8a97157a 0x181c50e8ab30abe 0x19142448560956b) (w 0x2af65588a97088a 0x2acc50e8ac315aa 0x1774511814914ee 0x1a1c4c88ae294ef))) (q (q (w 0x97c31749918c92 0x7cc11181c906de 0x223c34184090b8e 0x1eac57185790af6) (w 0x1cb4398874b0eae 0x28fc351852b152e 0x127c25186231322 0x180c323864110ee)) (q (w 0xebc53b8897111a 0x288c5588149061a 0x2ad45464a778bba 0x2b0c55e85290d92) (w 0xefc50e8399157e 0x2acc45d88610316 0x2abc42b4ab59562 0xa9458d4ad18316)))) (q (q (q (w 0x2abc0e48641077e 0x14c45588b1d0c06 0xdac55f86de95ab 0x215c1e083bf06c6) (w 0xc3455a8ad115aa 0x2af236fcab11566 0xa9439a8b1b0a56 0x19041b1836b0946)) (q (w 0x62c1e083bf0c8e 0x225c44688510c06 0x2ac453b86d70dbe 0x5242a98a231566) (w 0x17dc58b46df8bba 0x1a8a511c6a90d46 0x1a1c4884a778bee 0x18c1f34ab58d4e))) (q (q (w 0xdba568c2290b26 0x18bc12f82a5077e 0x2b8c2bd8ad10392 0x1cc43a587570f56) (w 0x14ac2ad8abd0e5a 0x128c4c88a3f0d46 0x180c3238641093e 0xc0432a49919562)) (q (w 0x2bd634486a6957b 0x222258ac6810d99 0xb141688a230a62 0x180c405830d05b2) (w 0x62c5574b179136 0x229458b899115aa 0xc3436f880b1136 0x24c20a4c1490bba))))) (q (q (q (q (w 0xe4c33c86010da2 0x1cb236fc18b10be 0x1204309879f15a6 0x17c42b1855f08be) (w 0x264436f88cc9323 0xe4c4c546df84f2 0x26460c5885f030a 0xafc1c9819b1315)) (q (w 0x2abe56187809317 0xb5c42d8ac30889 0xc72557caaf095a 0x1041124ad5868e) (w 0x2aba58bc05d0252 0xf8c587898b15a6 0x157c24086df0dd6 0x52415f89910ac6))) (q (q (w 0x262e0cd8aac8dbf 0x1b7e0a486df1199 0xb8430987990e71 0x2646570884e8f33) (w 0x2ab6396879f0c25 0xa64557c0630449 0x1cfc3af82e107ce 0x118c30987a90f4e)) (q (w 0x2ab239fc2790b16 0x2c6613c8aad8be2 0x2c6e17086e30e6d 0x1b7c590c1491129) (w 0x2c8e39687768dbf 0x164c32882190661 0x9e43094b258b1a 0x4a410f8334965b)))) (q (q (q (w 0x2cc6031812a965f 0x2cce36e87910aa1 0xcda59ac5f50b1d 0x2a7c59bc29b0532) (w 0x1ce414c82e0953f 0xf942c586dd044a 0x48c081810709be 0x27542f88279153e)) (q (w 0x6240c5830d15f2 0x41c01189ba953f 0x23c2c185850246 0xd3437b86550666) (w 0x2c6c56487390e76 0x8e13c8ab905c2 0x41c00581cf0449 0x2b2419b87470246))) (q (q (w 0x97c14d829906de 0x2ad434385170046 0x2be413c860d1222 0x86414d8330811f) (w 0x25b413b864d163e 0x13322c2c6a90d46 0x1a9c0118ab91592 0xb8458d87370d12)) (q (w 0x1d12011c60d04f2 0x1a9c0e7836f1376 0x48c083864d044a 0xa6456483370662) (w 0x8c266c25f0536 0x161413c808f087e 0x17c453b408f95f2 0x62454f808e8b0b))))))) (q (q (q (q (q (q (w 0x23e2c2830d0316 0x1bde0df81bd0449 0x1dfc351860d0959 0xb8458d873d0d12) (w 0x1aa253bc4810b0a 0x2ce63078b1f84ee 0xdbc3a3877d0959 0x158c2408585156a)) (q (w 0x18341f186ea9677 0x29dc12f8b3a967b 0x29de59e85631672 0x1cf459dc77f0959) (w 0x2ce453b825d05c2 0x29de59e85630902 0x2ad41b18b3b0e65 0x2bd255ac4810b0a))) (q (q (w 0x2ad42b14af586c6 0x2ce453b82c1102e 0xcb432a4a77967a 0x13642c58583044a) (w 0x24445118687098a 0xb5c16181290dee 0x161459e8a7700ca 0x29de2b184811672)) (q (w 0x183422d89d70d45 0x28ce51984ac956b 0xc340478a771129 0x8a047c6df0292) (w 0x1cf43bf84ad087e 0x2ce42c282e11446 0x8c59c84cc8047 0x2be455a81890316)))) (q (q (q (w 0x23c2af855d153e 0x8e0a4830d0dbe 0x2992047c0430b65 0x2cba266c29f0532) (w 0x1ce418086dd020e 0x163a36fc2e11636 0xf8c4c4473d8af6 0x16ba53bc4db09be)) (q (w 0x2b8a54fc4850912 0xe543b087a9165a 0x1cfc2c84ae3839e 0x41c3288ae30b1e) (w 0xa6456483370662 0x884095473f8536 0x23e020808e95c7 0xf9a57ccb2d0b1d))) (q (q (w 0xe641984b3988b6 0x2cfe2bd858c9677 0x1e7c36c8ae3155d 0x10fc21d84ac955f) (w 0x118423285929683 0x1e6613c87989687 0x41c5a2c1030db9 0x2c662328b18968f)) (q (w 0x2d26464891510b5 0x2b8a5a5c6d110bd 0x2d1439c4b4d8aae 0xe7c1984b4f85c2) (w 0x96408189bb0e9e 0x163c3288b2f169e 0x18c032821f0f32 0x2d0c2ab8b170256))))) (q (q (q (q (w 0x2abc57c4b2f969a 0xa641988ac90ca2 0x2c5c5a18b2f0536 0x2be640b8557169a) (w 0x144c180892306a9 0x1d0c39883750a2a 0x2c6c17087390e76 0x6242938b49061a)) (q (w 0xdd610c822104ea 0x2b2408388e70e7d 0x2d241ba829b166e 0xdd60e781890a4e) (w 0xc0439c8b470669 0x123228acb1b05c2 0xa7c1ba84038806 0xe543b484cd053a))) (q (q (w 0x2cdc083829b1592 0x62413a82190a2a 0x73c2ad85271692 0x11842328b24853b) (w 0x73c28a829b053a 0x149c5a482750432 0x87c093429d8312 0x14a41f34375866a)) (q (w 0x26ec1ca876f0ec2 0x7c585889487cf 0xdd4081810707ce 0x164c5a185271692) (w 0x233200fc58f0ca2 0x2c6400f43e79696 0x100a00fc8950a52 0x1eb43b480a30c56)))) (q (q (q (w 0x41c4dd83950dfa 0xf9432883750206 0x1e642c9858f0e7a 0x2bdc59b40a39686) (w 0x225400f80a30532 0x2be40c4855b053a 0x163200fc1490046 0x96436f40a388ca)) (q (w 0x1944198829b073e 0x2abc3a88b2d0b1e 0x18c032821f0016 0x2d0c09281030256) (w 0x2d2400f8ae3162e 0x7e0a480230a4e 0x7c40c89151005 0x16fa00fc0230a4e))) (q (q (w 0x15ec047429d8812 0x1ccc1cd8a8e86eb 0x2cb42c786510bea 0xb041ca86e50f52) (w 0x40c5988b43059a 0x5245718b17024a 0x205c00f818b0046 0x17c459a401f8292)) (q (w 0x123601a83d88807 0x8c00f85311129 0x66406b401f8292 0x145602e89f88047) (w 0x3c00a80130f41 0x1b7e13c8b1e8c57 0x7e0a4801f1171 0x23dc27e84090a19)))))) (q (q (q (q (q (w 0x1b5c36346fd8cd6 0x73c03182288e73 0x14445a085608e7f 0x11742a885608ea3) (w 0x1e2c3a885390872 0x1d1c3a4878f0efa 0xcd229cc3730e82 0xc0c08187518436)) (q (w 0x1ccc3ab86e515a2 0x224439f8ab30dc6 0x1d8629986a106d6 0x724111832f0249) (w 0x1943b085390efb 0xc3428a8aa9073a 0x14e61e083bf0696 0x2c3a3877d06e5))) (q (q (w 0x14e42988abf0a2a 0xefc559834b0e7e 0x7c0a4830d0782 0x14e633c88968017) (w 0x149c43083e7129d 0xe1448788cc8ec3 0x1df433c88cc8efb 0x2c8429887610efb)) (q (w 0x2e29381490016 0x1df43b0c18b10bd 0x149c0058b210a62 0x2174577400b8292) (w 0x116c22f86ea8efb 0x1e661a583328f17 0x26ec140874506de 0x192c26386a30d4e)))) (q (q (q (w 0x17409184db0ca6 0x1eb639f818b061a 0x7d4511858b09bd 0x1eb411481c9044e) (w 0x239e55483be8f5b 0x248e59c845b1465 0x12b43bc8b450249 0x40c599494f8902)) (q (w 0x164c328821b066a 0x253c21d845f0b1a 0x194491805d1566 0x163221dc73f0902) (w 0x4aa491c5f10bea 0x5242b1855f0876 0x2f221dc00b003e 0x7240fa80a50122))) (q (q (w 0x1bd40328229044e 0x1b7436c84ad0df6 0x2b0c28a8abf0f02 0x157c3c584811662) (w 0x7c0a48ab30ac6 0x2332052c43b0016 0x5243b040bd95b2 0x1eb444a443b814a)) (q (w 0x62c0058149061a 0x2e00f8ab3014a 0x52400583e70179 0x2e21d80a50316) (w 0x22e200fc01507b5 0x236a005c00b0292 0x157a052c45b08be 0x297c00540bd8a62))))) (q (q (q (q (w 0x10ee34386a68017 0x1bd616082cd0e65 0x5400780130f79 0x2c45146fb9142) (w 0x19a4366400b8292 0x1d8626284d88293 0x1b223c0c6910d75 0x121c2d9478b8752)) (q (w 0x7ec2bd85cf1542 0x253e3b483fe8f5b 0x12324fcc4810abd 0x19a42df4a338026) (w 0x13143844a8f8d86 0x2abe31786408e13 0x1b32561c6030c8d 0x12942b14ad1892a))) (q (q (w 0x17ec2ff86c295b3 0x2bbe336832295c7 0x2bde08083f709f9 0x2be627e866f0b85) (w 0x2c2e29886030dd5 0x7e202840b003d 0x231c00a80130f75 0x2c6e34386a2962f)) (q (w 0x59a58fc36b0781 0x102427a4b2182a2 0x25541fa8432964b 0x16fc15a820e965b) (w 0xac2164b2f8b86 0xfd42164b33886a 0x2d060fd8222966b 0xae431b4b43838a)))) (q (q (q (w 0x2d1e5608987168b 0x1ec1f684b7085d 0x2d3626883dc9697 0xc925a7c0a70199) (w 0x14c44114b51860e 0x2d5659b83be96a7 0x2d5e0df81c10669 0x13361ce84cd077d)) (q (w 0x15825acc1c5049d 0x1d7c3d34a9f953e 0x2d763088b5b87d2 0x2d7e30683e311b5) (w 0xcc24fcc9f90ac5 0xcd25b0c39d03fe 0x1b940f78b638406 0xffa5b2c7330e5e))) (q (q (w 0x16ba5b3c5af0406 0x2a7c5b4c48308fe 0x29c04987b6953f 0xf025b5c0d501ae) (w 0x80c2d94b6d85a6 0x9f40ea4b6f87f6 0x2dce0f0825496e3 0x16c25bac3e509bd)) (q (w 0x19243668b778c46 0x1a925bcc6a70d0a 0x3e41904b7b86d2 0x2dfe257857496fb) (w 0x5f40bd82b70169 0x2e0e039879c9703 0x2e1603f80fb028d 0x1b4c46e83831455))))))))) (q (q (q (q (q (q (q (q (w 0x2e1e26a86749457 0x2e26280811909ed 0x294a5c5c6010b39 0x175c4184a538096) (w 0x1b444ff4b8d9052 0x2e462548646971f 0x158a5c9c07307b9 0x45c0a24b958952)) (q (w 0xbd25cbc06b033e 0x12742184b99855e 0x1b643ab83e89737 0x2e7e30c86ba973b) (w 0x1e725d0c0b50301 0x4f25d1c0f101ee 0x1e725d2c0f700ee 0x15ec5494ba781ea))) (q (q (w 0x1b241578a2e9753 0x26d40cd83a907a2 0x69454883cc936b 0x2eb60e2896c9757) (w 0x163a531c0fd14c5 0x2e9a5d7c57b0b96 0x1b7c1e04ba781fa 0x145c26d4bb186d6)) (q (w 0x70419845178a22 0x1f44be4bb3837e 0xc84183848c92fb 0x62c092448d863a) (w 0x1b2415d8180976b 0x1e0e1328782976f 0x19fc31884070b7d 0xcf40f1831c9773)))) (q (q (q (w 0x2ef61a78abc9777 0x17025dfc6830539 0x15fc5974bc18456 0x1ae25e1c6830812) (w 0x2240a14bc5871a 0x24ae341892a978f 0x1ad259acb331669 0x186433b868d0716)) (q (w 0x2f2e2a289129793 0x9409f4bcd8726 0x25da5e7c0f702de 0xeb40c04bd1833e) (w 0x67c041813c97a7 0x2f5e16b83be97ab 0x15d25ecc39907a9 0x15427b4bdb834e))) (q (q (w 0x11c430f4bdd89e6 0x104620884f497bf 0x13f25f0c3690d79 0x2d143634be3823e) (w 0x6244db4b458d86 0x2f963268332936f 0x2f4a5f3c2fb0ca9 0x29625e9c1a3022e)) (q (w 0x2fa6206857f0416 0x2fae330866b17b9 0x2fb636a81b90ae1 0x13ea5f7c4ff1235) (w 0x2fc628284fb8236 0x4aa5f9c4b50add 0x46c2084bf580ca 0x2fde14986208823))))) (q (q (q (q (w 0x1b225fcc57f0b3d 0x1a3435d4bfb8922 0x2ffe03f842e97fb 0x15ba4d9c36b1365) (w 0x300e2a18c01833a 0x2f72602c2910c41 0xb643224c07899e 0x302e1b4830e9813)) (q (w 0xcca495c4d11255 0x25e42b14c0d8202 0x7142ce49798256 0x3046039813e981f) (w 0x13da609c1010669 0x7cc1134c15899e 0x30660c68864982f 0x191a60dc0730289))) (q (q (w 0xe641dc4c1d8c02 0x3086151862c983f 0xc8a611c4d111ed 0x309633d81e301e6) (w 0x7b2613c0890289 0xda41dd428b8516 0x30ae03d842e9853 0x1ed2616c8f10669)) (q (w 0x224c009800f002a 0x2a8e1d58aa2985f 0x13d427b84151699 0x29c49a4b4d8d06) (w 0x3dc3da4935882a 0xc1418f4c3181e2 0xb8c49d4c3383c6 0x30d626184e89277)))) (q (q (q (w 0x111261bc67f0b7d 0x171261cc4650a22 0xd40f645c58cfe 0x29d62588a749877) (w 0x30f636981a910e5 0x1e0613883810f01 0x1fa24eec53113b9 0x1fe40078013002a)) (q (w 0x199436786c6987f 0x12d40094c418cd6 0x23c41994c43895e 0xd5c13848f18216) (w 0x1adc359829106af 0x231c0078b16988b 0xb4012824a962f 0x20de41b8310804b))) (q (q (w 0x141a623c6811451 0x312609e8141010a 0x1e40ee82eb049d 0x186e30d85a083bb) (w 0x1c740878afb03ad 0x312e399872f0dca 0x1e0a626c27d0d51 0x1464188836706d2)) (q (w 0x30d426185ab0caa 0x126431b451991ae 0x313418742bb8576 0x11427445ab86da) (w 0x10023c1c10f066a 0xc1c3c94c4d88fe 0x31463b6868a989f 0x2aca629c3f709d5)))))) (q (q (q (q (q (w 0x180c5874c5585b2 0x316616d8ab298af 0x316e07980fb0f25 0x94262ec0fd0f25) (w 0x25b262fc1e1004e 0x177462a4c618c06 0x20445e1880e98ab 0x1ffc2ea85db100e)) (q (w 0x2b2c5d94bc38b92 0x318e33983229597 0x404401805b1211 0x1ffc19a8c550dee) (w 0x2412632c1c1037e 0x22419a8c678202 0x6fc40b8c65100e 0x1bda632c5c90382))) (q (q (w 0x1ffc5ab8c6700b6 0x68c62d814098d3 0x2d5c0808c6700e2 0x316c2464c6798d2) (w 0x175c40b448d86fe 0x82c2464c5b98ce 0x15fc128859f0412 0x174440388110112)) (q (w 0x316c40781e3102e 0x319c6328679102a 0x1ffc2ee8816891b 0x205a246cc67091a) (w 0x1ffc4018c5b98aa 0x1236246833d0676 0x12362468505100d 0x2b2c19a810b1015)))) (q (q (q (w 0x1f8436781c1037e 0x7a4370448d891a 0x31961cc8bb29597 0x1adc29388f51011) (w 0x19e4560880b0726 0x2b065d9868d0732 0x149c300835f0d75 0x6342b186470782)) (q (w 0x2f52633c2dd0952 0x1ffc5ab810101f2 0x205c63387c318aa 0x2b0434686d11006) (w 0x31a633c848d101a 0xc7419081db132d 0x3941ae4997902a 0x76c18d879304e2))) (q (q (w 0x317a635c81503c2 0x13f43c985b70b76 0x31ac18f8673060e 0x1b449a4997932e) (w 0x24d41bf8996926b 0x188c2d888110c66 0x42c40586810d9a 0x20540df8c690fc2)) (q (w 0xe645ab81010386 0x1f0c5d98c550ffe 0x1b44401881718ce 0x12344068ac10d1a) (w 0x16e427e49978cf2 0x134462e45b98cea 0xc6633c83190b72 0x16e40f084d10f25))))) (q (q (q (q (w 0x16ec0ee45b9864a 0x13f43c982710b6e 0x16e43398307060a 0x18cc49a837f0632) (w 0x1b3431185b11022 0x1f84085880b0d02 0x319c3e18997067a 0x2ecc62a83990ffe)) (q (w 0x200c40b8b570202 0x20540df86d10d1a 0x123440686790386 0x42c5ab41dd9582) (w 0xa72246c7e10633 0x824475429d8afe 0x30cc18f82710c66 0x1e4a2dcc1e3102a))) (q (q (w 0x102407785c30416 0xcf43f0810b1016 0x1abc1f783350b72 0x78c2cd859f0dc2) (w 0x2044407867f0afe 0x17442eb87ff100e 0x7742e488170bba 0x2b0433c81c1037e)) (q (w 0x16e631186c883bb 0x13f249ac47107e5 0x2b0636689978cd6 0x19ac27b4c5587ee) (w 0x704261865498bb 0x16c5cd4c5f8386 0x31a629888f49737 0x317c4044c6b9012)))) (q (q (q (w 0x31b619e8bd498bf 0x2062637c1970279 0x1e4a635c1dd18d6 0xcf409e807d00e2) (w 0x31c633f86c68f27 0x316c3ff814d0f25 0x4041cc81a302fa 0x7040df83351766)) (q (w 0x123407c8c6b101a 0x16cc3118c54891b 0x6fc40b85d10b62 0x201a3c9c6810386) (w 0x10244034c5589fe 0x316c62a84f498b7 0x123440587931022 0x1b5c37e86c68f27))) (q (q (w 0x202c34083af03ba 0x2ecc1cc8793091a 0x7040df83350202 0x17445bb86c88dfb) (w 0x70c0df88170dae 0xe643c983af03ba 0x6fc19a81011766 0x1bf440847938382)) (q (w 0x174440b46fd8f26 0x1a0456047939022 0x4041cc862307ee 0xcd45d985b10b66) (w 0x7040df88110f26 0x1e4e246880b0386 0x157c2b184810aa1 0x195435384c50766))))))) (q (q (q (q (q (q (w 0x1e5429887390d0a 0xe6408887031012 0x6fc40683351766 0x70c00480070382) (w 0x4840ee8819075e 0x202c3c986830dfa 0x16c1124009891a 0xcf409f87ff1786)) (q (w 0x2d3420a8a4301f6 0x6fc0d1811909ea 0x202c2808793037a 0x2600486fd091a) (w 0x276418f8a4b189d 0x93412a820b0412 0x244018339102a 0x200c0cd83cc837b))) (q (q (w 0x40427e448d8012 0x203c2eb8c568aa3 0x188237ec1dd1032 0x167c0de83eb05d2) (w 0x19ec2bf81e30b36 0x7742f188170dfa 0x6f640380091006 0xe643e181a50301)) (q (w 0x14c0278bb318b2 0x15fc2ef85c3165e 0x200c40b85dd0dfa 0x201c20486830012) (w 0x2cba0dec1bd0ffe 0x1cc59747038cfe 0x50409e84250112 0x19fc0d0833b01f2)))) (q (q (q (w 0xcd4080810b0fc2 0x200c0e081bf0bbe 0x15fc0de880b0012 0x6f640388170dfa) (w 0xce433d83771865 0x200c1c2848c86ef 0x24ec19c8c650012 0x2054004880306ee)) (q (w 0xf340d287c2884b 0x2acc37b82bf00ca 0x20442ea80091006 0x2b40c0448d837a) (w 0x1bdc03287c3034a 0x2d5c246810113b2 0x17540048803102a 0x10943ff81bd1022))) (q (q (w 0x200c07c8966891b 0x1bdc02d81010012 0x10943ff85d516ae 0x123237bc1bd1022) (w 0x123637b87e118ca 0xffc3b48753073d 0x2ecc2d885b3090e 0x9740e18007037e)) (q (w 0xcec3f0831904c2 0x17540048803091a 0x6f440884250ffe 0x1a1c26286548013) (w 0x20241ff87630e62 0x204c00381c109c2 0x77440c8b0f0c1a 0x70c2d985b1090e))))) (q (q (q (q (w 0x2044004880f0b9a 0x18b2003c1bf037a 0x204c12e86871306 0x206458786030c1a) (w 0x16cc2d8848703ba 0x2440785cd0386 0x317c0df81bd1022 0x170a003c0071016)) (q (w 0x1662004c20b081a 0x27bc40041bd88d6 0x149c4fb4007800e 0x7061af8962837f) (w 0x70e23c82930c3d 0x141a0eec505141d 0x9760a0813d0112 0x4fa130c1a30ae1))) (q (q (w 0x62c1e043198112 0x12361fb8432884b 0xf4a306c1151255 0x65c18c462d835a) (w 0x6cc25d8afc8def 0x1e4e23c8bf68dfb 0x18323cac6d11791 0x1734538460d8a06)) (q (w 0x1f862e68a648f87 0x30e21bac5cd06e9 0x19ec61947ff8be2 0x200e19e8c249003) (w 0x2d7a403c5cd0e79 0x140c27d48098a6a 0x202e006886289f7 0x2d1a406c5f11575)))) (q (q (q (w 0x175c549480f8d02 0x204e16a8b1e9023 0x1ce240ac19916d5 0x66c55247398cfe) (w 0x200e1838802902f 0x202a40cc5cf1541 0x14d459e480b80ea 0x24ae22e8ab490c7)) (q (w 0x205a052c5350149 0xcc5964817871a 0x176c45949638866 0x73449f49678baa) (w 0x14a4297844493df 0x283e00a8a3293ef 0xc4a519c1c302dd 0x1c5ce4a7183a6))) (q (q (w 0x2a8636789869527 0x13a23bfc77f0f4d 0xcc23d3c4cb020a 0x16c2552c34b069a) (w 0x42c09349d393a6 0x1a343688c709567 0x18ae45b862a956b 0x2df255dc6d11789)) (q (w 0x1e442a74b0f867a 0x18142c64b1f8e62 0x1a0426784fc967b 0x2d5e0cb8180968f) (w 0x2a4c222852d09b1 0xcd25afc007072a 0x13625b5c10d0606 0x18ba5bbc5351396)))))) (q (q (q (q (q (w 0xcf412e4b7d8546 0x2ece13a81d8973b 0x2f0e08a80f30281 0x22125e2c10b1859) (w 0x18cc2e24bc990d2 0x309631986cc97ef 0x289a4c9c993147d 0x289e33f85c70bf6)) (q (w 0x5a619c4a91109 0x1f6c009800f002a 0x30e62a286ba802f 0x1912627c68109f9) (w 0x15ca62ac2990546 0x9e44064c57895e 0x2db262cc63f0c8a 0xeb40594b6d830e))) (q (q (w 0xadc14783568167 0x5f449e816902d6 0xcc40208110851f 0x13427a42b78666) (w 0x181c4a143578092 0x1c2c8858f08c6 0x1a0c2048a2898b7 0x31960d3817a98bf)) (q (w 0x15ba635c7690801 0xbf41884c71960a 0x12e4259800e98e7 0x158422e855e98eb) (w 0x31e62e686ea98ef 0x1b7236cc0070db1 0x1c4c446dd800e 0xe5600383949313)))) (q (q (q (w 0x1b924ddc0071375 0x1c39946e5800e 0x1cd600387348e67 0x1b8a397c0070e5d) (w 0x1c39546e3800e 0x99600382648e57 0x288a53bc00714ed 0x1c4a14a23800e)) (q (w 0x1bd600386f49287 0x2ae251ac0071469 0x1c0f74ab9800e 0x2d960038b6483df) (w 0x20da28cc0070a31 0x1c6254837800e 0x1b943938204800f 0xa762ef829c9897))) (q (q (w 0x1bb263dc6e50e65 0x31f603486ed8db2 0x31fe1898a71039a 0x32060eb86e50e3d) (w 0xc4c63f82210036 0x29dc2898c508443 0x4c4024c518caa 0x31fe4568015001e)) (q (w 0x1bd2641c3950889 0x32161dd83c10736 0x16c2643c52711e9 0x1fb2644c3350ca2) (w 0x245434087ef190e 0x1fd2645c3a91602 0x7341894c8d9032 0xa4c148816e991f))))) (q (q (q (q (w 0x46c1ab813e8527 0x2d3420c84f49923 0x325619d8b849927 0x1a0c10584150b85) (w 0x25de2818976992f 0x32662a6854b0edd 0xbec64dc10b0665 0x327e0e689be993b)) (q (w 0x1ad2650c5d7118d 0x328e2fc85ff0cee 0x136a652c1f30b8d 0x180c3e54ca78a62) (w 0x267c10d893e9953 0xc7c17c8c9a9957 0x17ec11e8bc09937 0x15c2df4bc18bfa))) (q (q (w 0x17f42fd80578b82 0x32be07c87f8995b 0x32c63b787650801 0x17e42ff86790d69) (w 0x32d60fd82269967 0x32de17d81fb0661 0x32e60a280e3028d 0x13f265dc5d1118d)) (q (w 0x327c3154cbd8cba 0x112c35c8ca30a4e 0x327e2fc845508a2 0x328e2fd85ff0d99) (w 0x1d5265fc3a90cae 0x330665c81450236 0x16cc1ca8625129d 0x137432784c70b62)))) (q (q (q (w 0x1bec6608c3f00ba 0x1154228844b12b2 0xfbc44985d300b6 0x20bc2d285eb0852) (w 0x166c2d083e1118e 0x88c11381c50036 0x231c2e985fd0bf2 0x7ec417494f905e)) (q (w 0x2c8e59184aa9983 0x32fc4a7ccc1129d 0xf2c1e488b7057e 0x32fe2fd86c88797) (w 0xf2e1e58cc18752 0xcec661c0f90645 0x88c0e281cd108e 0xc7c4234cc5857e))) (q (q (w 0x7ec11181c5039a 0x331e2e786570cce 0x1b32664c1fb1789 0x20bc1e382bf198e) (w 0xf2c2ff85fb0752 0x211a1e5ccc10792 0x327e6598893193e 0x1ad2663c1170ea9)) (q (w 0x1b445c78657071a 0x17fc2fd83a90bf2 0x33363018b909997 0x232c51686d11965) (w 0x14c44494ccf84da 0x114463f855d19a3 0x1af2669c4550896 0x2c3c4238cd586ca)))))))) (q (q (q (q (q (q (q (w 0x1b344a186570cce 0x189c3128cd30a96 0x191c48f86090c16 0x12a42ff85fb0bde) (w 0x5c65f86d318fe 0x334e225845508a2 0x335e2fd85ff1629 0x334e66b8cd31141)) (q (w 0x30fc0c48cd10ac5 0x1b4c63f84a919a6 0x5c15f8cbf078e 0x112c22a845105de) (w 0xea465d83cb118e 0x5c66588ca802f 0xf2e33f86c4802f 0x13e02780530301))) (q (q (w 0xf2a635c39518d5 0x22fc1d485fb0bfe 0x178c4414ccb802e 0x334e00b88bf19a3) (w 0x2c8a66ccc351125 0x27542f7852d0a62 0x202432386410906 0x224c591c8cb0c06)) (q (w 0x23d40054cdb8cf2 0x1b5435d8c7f0a4e 0x1154228844b0bfe 0x18ac66d8b230bf2) (w 0x2c8e228844b08aa 0x18ac0e688471126 0x336e228844b08aa 0x224c49f8b23108d)))) (q (q (q (w 0xf1c15f85df19b6 0x172400b88bf118e 0x112c2288455187e 0x9a417a80b7105e) (w 0x334c4418ccb04da 0x231c301864085eb 0x32b410743c79196 0xcd432989ec9647)) (q (w 0xfdc0858cd89997 0x17f45df88a10b7e 0x220c33f8cd38bf6 0x30fc00b88bf05ea) (w 0xbd6225845108aa 0x16742cc86571781 0x13725e0c5fd0bf2 0x22fc4498bc107c2))) (q (q (w 0x2efc4414bc1802e 0x22dc32b859a99b7 0x7cc0e281cd0b82 0x17e42fd82270452) (w 0x30ec2cc4cdd8bfa 0x17e41348c3b8b36 0x17f452e4cdf8bfa 0x5c45f8ce18bf6)) (q (w 0x166c32b8b2299c7 0x2c8c2e04ce5916e 0x2f0426188a09647 0x20bc5e0c893177e) (w 0x32842ee8883116e 0x17ec2fe8017117e 0x339e26188929943 0x22fc2fe85fb1781))))) (q (q (q (q (w 0x1d525e0c883002e 0x5e409e80e501ee 0xbec19a81010342 0x202c05a8ce103e6) (w 0xcfc5e088830112 0xbd41d4826d05de 0xc342288017117e 0x269c0e28ce481cb)) (q (w 0x17e413681f30446 0x33625e0c5fd105e 0x17141fb8cab065e 0x17f42e086831142) (w 0x337c3158cc50bf6 0x2f042e088eb0cae 0x3284072882f19ba 0x112c2fd82bf118e))) (q (q (w 0x22fc2fe845508a2 0x39618682f5002e 0x220a22ac5c91951 0x232c22a88b70bbe) (w 0x17ec463867f171e 0x39400b88bf0752 0x3dc09e4455905e 0x2f0608684e691d7)) (q (w 0x22fc0728cd108a9 0x283427440e5802e 0xbbc15988930986 0x16fc65683f7041e) (w 0x17f40d0826d0b82 0x5c45f85fb08a2 0x1d5222ac2f50752 0x2d5a506c0f301f6)))) (q (q (q (w 0x502650c05500a2 0x2e141ed80f30226 0x102422a88a09953 0x5c45f8ce30b7a) (w 0x83c1778ba088ab 0x338c22a84170232 0x6841d4845104da 0x3e409e445585ea)) (q (w 0x60405a80c50b7b 0x6841d4845104da 0xbd408c82f50676 0x105c2118ca8818b) (w 0x114419d8455018a 0x211a062c2f50342 0x3282062c0c501ca 0x31606282f50752))) (q (q (w 0xbd407280f9108d 0x4f41e2831c88ab 0x20bc11181c508aa 0x83c029804b0b92) (w 0x171c2df81f30466 0x394423833b0cfe 0xafc2fe826d0bf6 0x31400b88bf05ea)) (q (w 0x9a42f182f2802f 0x2c8a062c01704da 0x19fc13685fd0bf6 0x3dc07883da81cb) (w 0x232a17ac1ab027e 0x31444143c58726 0x1b32072c0e5018b 0xafc2ff867f12a2)))))) (q (q (q (q (q (w 0x115600b885d0bf6 0x211c08080f918d9 0xe640f9899f066e 0x17fc33f86cd0b82) (w 0x1fe42dfc5fd0bf6 0x11540c6818b0fb6 0x314072801710ba 0x24cc2cd4455915a)) (q (w 0x17e4137826d116e 0x3d43aa49518bfa 0xee41af831d01fa 0x17fc33f86cd0732) (w 0x5c42e82bf0bf6 0x394115822f0416 0x42c56f89ec81cb 0x17ec0728a5c95bf))) (q (q (w 0x195c61c40e58bfa 0xda40f988cb0b82 0x17fc1dc899f06be 0xafc2fe85f90bf6) (w 0x1b3252ec01710ba 0x17ec2ff83990cfe 0x39452e88469647 0x3160628b2308aa)) (q (w 0x1fe2072c35f161d 0xecc072845591da 0x27b252ec01710ba 0x193432583350b5a) (w 0x232c3018a3f0c82 0x22b436488c70d9e 0xafc2fd810b0316 0x31445f801710ba)))) (q (q (q (w 0x201c30188c69743 0x220c0448251038a 0x1fe419e80c5117e 0x297415f83c11742) (w 0x25442e683990cce 0x1a04450801710ba 0x32a606288bf0cae 0x231c0e2854b18b5)) (q (w 0x2243678251115a 0x30d41fc88830d92 0x17ec65488cb11ae 0xe741cd857b0bde) (w 0x2e843fc8893067a 0x31445f85cd0732 0xafc4a88a5d0782 0x2284333801710ba))) (q (q (w 0x16f2654c6570d02 0x40444185bd8112 0x2e843fc833d1952 0xe6452e83c1030a) (w 0x1a044508667057e 0x25442e6801710ba 0x32a606288bf0cae 0x22b42d68c39078d)) (q (w 0x2b7c085818b066e 0xee41af80e50ff2 0x25442e68ca9077e 0x22fc15f85f90bfe) (w 0x1a044508667018a 0xf1e00b885d0cae 0x217415f8ba10781 0x321c35d4ba1802e))))) (q (q (q (q (w 0x232c654c893190f 0x17fc35e835f06d2 0x32ae00b885d0bf2 0x22841e38cc5908e) (w 0x1aea1e3c6570d02 0x19dc2618599037e 0xd7c1b488cb1126 0x6fe2fe85f90bfe)) (q (w 0x224a66cc1c5131d 0x224a66ec3e112b2 0x33642ce83e114fe 0x149c26f4cd98bf2) (w 0x19dc2cc86bb07c2 0xd7c1b488cb1126 0x17f42fc85ff19b2 0x231a66cc01710ba))) (q (q (w 0xafc24e8ce18c8e 0x1fe40c5897899c7 0x26224bcc4370112 0x62c0928a9f06ea) (w 0x25e42818ce58ff2 0x136c4df858b19c6 0xf841f283e31106 0x22fc2bd85cd0bde)) (q (w 0x1aec2938893018a 0xda44658c39115a 0x21742ff835f0bf2 0x1aec29384df002e) (w 0xd7c45b85f90bfe 0x217444983691196 0x33944564979802e 0x21742f784ff0a06)))) (q (q (q (w 0x22fc2bd85cd002e 0x23e43fc4ce5818a 0x5c42e8a9f0316 0x2992674c0c5117e) (w 0x262455686270402 0x80626285ef1286 0x80467486cf1159 0x119435c888319ca)) (q (w 0x74c26e84df0a4e 0x17342fc85910b1a 0xd7c06288bf0af6 0xda4465836106ce) (w 0x80600b885d1126 0xbdc25d8087086d 0x5c136826909fe 0x316c29489be99d3))) (q (q (w 0x247c2c586250c4e 0x21c21b849d19c6 0x9b413488c705ee 0x173400b82bf0bde) (w 0xf8406288bf0af6 0xe744a14c5b9106 0xefc54f84db0a52 0x140c3fc818b19ca)) (q (w 0x220c67488ad18b6 0x8041f083e507c6 0xd8444989790cba 0x217415f85ef06ce) (w 0x22dc2bd85cd002e 0x338e06288bf19b2 0xee4672c3991945 0xf1c15f8ce319d3))))))) (q (q (q (q (q (q (w 0x1b32671c01710ba 0x1b3c35c4ceb8732 0xd7c1b488cb0a8a 0xafc2fc8ce50772) (w 0x26ea676c01710ba 0x1e0c397810d14e2 0x130c17d8b610666 0xee41b383611126)) (q (w 0x31445f82bf0bde 0x2284672801710ba 0x338c1e38cd9116e 0x338e0f0875499b3) (w 0xf1c6514cef8226 0x5c42e82bf183e 0x22dc33d8950983f 0x1f0c271833692a3))) (q (q (w 0x14c4296854e99e3 0xcb427484db07f2 0x33ce06288bf0caa 0x31e42c783e503a9) (w 0x1e44679869d0d3e 0x7fc397872b0e3a 0x17342bd85ef19e2 0xd8c1b580c5117e)) (q (w 0x16f263cc01710ba 0x4043fc8883067a 0x61463c84e711e2 0x211c10b82bf077e) (w 0x17fc675801710ba 0x339c46588930bf6 0x20422dec8470cf2 0x231c21888cb07c2)))) (q (q (q (w 0x220c04384bb1542 0x62c1fb87db115a 0x1fe41df8adf030e 0xafc2fd80e514ba) (w 0x31445f89510af6 0x942072c01710ba 0x1fe419e813d0636 0xccc0c281010216)) (q (w 0x5c42e82bf077e 0x307c2de80e505f2 0x336442388a112a2 0xc6e1e38ce5078e) (w 0x90c52580750ea9 0xd7c07283070636 0x22844a88c1f0b7a 0x220c66c8847078e))) (q (q (w 0x9ec140858e81cb 0x297608c813c8637 0x12aa60fc33d01f2 0x307c3fc818b030e) (w 0x6144238a351256 0xc6c2f7872b0ef2 0x190432386270c4a 0x232c46383630c06)) (q (w 0x1fe40c588ad1542 0x217415f85fb183e 0x17342bd8847002e 0x31e60c280c5117e) (w 0x217415f8ce5077e 0xafc67283b9002e 0x25441e3801710ba 0x3960728cd9108e))))) (q (q (q (q (w 0x1fe403681870fb5 0xc7407a80f90eaa 0xee41df835f1496 0x394121823b19ca) (w 0xafc1e38cd9108e 0x3392072c01710ba 0x22444142438d02 0xafc12183be878f)) (q (w 0x1b0a66cc01710ba 0x17ec2ff8ce78d02 0xd841b3873499d7 0xd8c1b5894299e7) (w 0x24e636e893899eb 0x4043fc80f912ed 0xcdc0c2818b108e 0xafc12183bf133e))) (q (q (w 0x19a67bc01710ba 0x62c08786ed8dda 0x28e267cc3bf066e 0xf0251cc3fd021e) (w 0x1bb4397818b04f6 0xe6c1ce8a391376 0x33dc4508b6b19f2 0x22fc05b82bf0bde)) (q (w 0x220c00b885d018a 0x2f44494cf78036 0x9a407282f299f3 0xefa072c01704da) (w 0x33dc1114cfb8316 0x85c17881fb196a 0x5c15f826d04d2 0x3942e480c5117e)))) (q (q (q (w 0x330c66288a085e3 0x2b8c32b86670d02 0xafc1df818b0ff2 0x5c42e8245047a) (w 0xe64178882f01ca 0xd7c5d08cae998b 0x32ac423831f0646 0x195c33386811142)) (q (w 0x179445b8cc50d8a 0x8f42e485fb0bfe 0x394178882f048a 0x2e862a588a085e3) (w 0x1d52178c2f11105 0xafc1df4cab81e2 0x33de00b885d198b 0x32e45cb897d0ea9))) (q (q (w 0x3c40898bd492fb 0x4f40ac893c99fb 0x33fe0538117019e 0x5a40b386b10dad) (w 0x24c07b8bd502e6 0x33f467f87551422 0x62c3fc897d119e 0x2174228844b030a)) (q (w 0x5cc5ea46b18aa6 0x284404980f702ce 0x33fc1e0875506be 0x112c4be8cfd119e) (w 0x154c42e82bf08a2 0xbcc12382450d62 0x39417882f70356 0x2f56134826d002e)))))) (q (q (q (q (w 0x1fe412188ed1141 0x9143588cf717aa 0x9b417b82f3048e 0x5c07282f104d2) (w 0xbc638e872e848f 0x14b435146b183aa 0x2ce659c8bd58d0e 0x12ac3bc87590e62)) (q (w 0x191c010845b16d2 0xafc2f7858f0b1a 0x180c06288bf0af6 0x2dc2e485e5116e) (w 0xbdc17988831196 0x9b413486cf118e 0x91c45680e5002e 0x3942f288828eb3))) (q (q (w 0x2b362fd8acc8ef3 0x9b4134877905e5 0x9a41794779802e 0x16f25b4c01704da) (w 0x3e43fc8c9b0cae 0xd7c1b48847063a 0x217456682bf0772 0x2da4122823d002e)) (q (w 0x1d6467588a101ca 0x211a072c779116e 0x1ad4659865719da 0x17e42ff83b906be) (w 0x5c42e8acd057e 0x232c12388ad0eb2 0x46427a40e581ca 0x22b40c587f8847b)))) (q (q (q (w 0x84a123c4ff0a06 0x166a025c04b0462 0x17f42fc82330456 0x1cd43d9421381ca) (w 0x8cc115859c8463 0x1d6628288828b7b 0x9a43bcc21705e5 0x33a2566c01704da)) (q (w 0x195c33b88cb06d2 0x8cc4a88213108e 0x217415f8acd105e 0x2b3645b80e5002e) (w 0xbcc25d82330869 0x12c00b826905ee 0x22fc3e183f704da 0x220c07281f3018a))) (q (w 0x2b36566875916d3 0xda44238c7912a1 0xbcc1df82330772 0x328c36783991196) (w 0x9a4285868119d6 0x9b4072804b057e 0x5c42e8acd018a 0x159b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17614299400529598587940015374877212676),(4,74357498236005667703169159),(5,8412530502476195242009),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,15772164273),(15,70730204196258027646017668),(17,936845489248239752),(18,6789194545579405975685),(37,1035925232752582793),(39,104464813129863),(43,9076870068535266394247),(71,468430992672219143),(81,3837377684776262672452),(82,68725181653069),(89,113811198836890),(94,563003286044188704),(98,15772475569),(109,155037179535383),(114,15772033190),(119,14429888659),(164,135255903985854),(169,137453719216275),(222,73753035317191154398240964),(223,71032952222981813032165429),(224,1153060607592603709),(225,15906668685),(234,10773132750418941878276),(235,10773348923201055662084),(236,10773348927599370608644),(238,68009493773195773224362132),(247,218254736023556),(256,581896805975362719142686203957),(258,10847144907794660253702),(265,1099007517064044713),(272,131236757544974579507809820678),(280,1652879341253935148),(286,118761685827737),(289,15772344383),(291,8670947113973618057249),(302,554661821920362761248994148500),(304,1153045214430691481),(306,1806001728584532012),(322,1153059506068365489),(325,810740302977540228),(326,752191854459879465),(327,70730277735508851966525588),(329,1067474069577007252),(334,9076870067985376272585),(341,5192923326925279062998908862267552),(344,105014636109975),(345,113260906021007),(347,10256777048638680662034),(349,16040902799),(376,1319612968828518444),(378,65289336752464527927345286),(389,12081062043),(396,65289410611503914898604180),(397,468429893160902701),(398,846777897163456660),(403,1747442840008957956),(427,118761685328007),(428,9298023808193998979227),(429,1098984424098644121),(442,56631627014151),(443,1031430430090764457),(446,128655545508014),(447,1139539361270243502),(448,139103925936302),(458,224851335888900),(459,16510730427),(478,851216067862069280),(482,129205301321852),(483,129203958915209),(485,1153058959534121150),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(499,141295566585920),(505,112163609419908),(506,125358017388676),(513,58830852235300),(520,972895730904801415),(523,963883583378350214),(524,1035941177416278150),(530,436884902009765913),(541,68725651497020),(546,1837526928123871308),(548,112709740839044),(550,113809252466820),(553,120406322233476),(554,129202817523744),(555,224307217989731),(582,8560262138234817019975),(614,3837386693622905561120),(618,119861130453138),(634,118761685827734),(637,118210990121095),(650,22542136057863),(651,6376087637),(652,144296839149703744271892941365660069715990),(668,134702322122836),(680,1108003719927611415),(699,8302025743848535761056),(702,213861857525859),(706,8389484636),(718,1062977070777794724),(721,34088216289321),(725,563000534513369133),(732,17181425775),(734,8707894634869595381927),(735,8671014676761974874257),(738,1071984270166769830),(774,1040449724912705683),(776,13429734148748914294828),(777,13429788193594314162220),(778,13429788191944442740780),(781,73752924623204367514050724),(783,130307430383788),(784,138554371571884),(788,1648379043718676558),(789,1026940575633997924),(790,9445602264933595480217),(791,1648378493358686254),(795,131407076245678),(837,1819522427433730106),(856,262460819671553603842240454660),(860,1153060608667254972),(862,491573),(868,17181819070),(869,125355601207437),(876,213856219611140),(877,104464343285907),(878,216055242866692),(879,68725651152941),(880,9335097462319832473764),(881,1751958533056086060),(882,222652312633348),(883,3318039),(884,9076897086833690296498),(885,3984965149814021595204),(886,885524789128048197636),(888,3318025),(889,3350793),(890,14905446628855839596585),(891,7969898756286629200020),(893,981902380337037398),(894,1013420428889301125),(896,11207688242),(897,8560329705973257404550),(898,3186971),(900,53332421550148),(901,3318043),(902,3350811),(907,3318049),(908,3350817),(910,3252517),(912,3350821),(913,3186983),(916,3350823),(917,1769972931565568044),(918,1751958535203831884),(919,1783483730447679532),(920,1769972933713313868),(921,1819512527466643500),(922,1842030525603495980),(924,9298285040065083605182),(926,486445941273698340),(927,3837377657284981891077),(929,3219773),(933,3350845),(936,225202523840102409),(937,3350847),(938,129202415255684),(940,129207717535897),(941,3252549),(942,3285317),(943,3318085),(944,50583642480708),(946,3252551),(947,3318087),(949,1806001730732277836),(950,1824016129241759820),(951,1783483732595425356),(952,218259904036963),(953,222108194734179),(954,564567155771016743521914978452),(956,864788446912544809),(958,981897982156210240),(959,2990417),(960,76473561164711435246616748),(961,47834259144711),(965,17181819073),(967,3187039),(969,16913375373),(970,139103590424749),(971,1837536825943212090),(972,33539064479766),(973,80273342496875),(974,756685010740740136),(976,1026900988382969956),(978,3285357),(979,47833453633555),(982,56631627472937),(983,109960961769604),(986,80273342496852),(987,864771401797632064),(988,1134987379439861884),(989,80273342496880),(990,963850593599782998),(991,1035908187637710950),(993,56631627399206),(997,486445941139087401),(1008,60480052568102),(1012,684627416702812184),(1023,1837528577726980174),(1024,8449455565305607004329),(1025,1031423831812808851),(1026,1008886589873487968),(1027,59380540940324),(1028,68726255427661),(1029,69823878703367138647023751),(1030,37480722248671019093557292),(1031,1153060608264560846),(1032,563012082607079492),(1033,563012080190726176),(1034,62871226962398830050476096),(1035,77380587561785992643256465),(1036,60480052568105),(1039,810728206269186100),(1051,32038748067792590246821892),(1062,77380587633871626778149068),(1073,563007134804648013),(1074,508942496181780497),(1075,125356406022196),(1076,125357748265065),(1077,138553766936681),(1078,15301681236),(1079,15435898981),(1080,4169432557562009690129),(1081,1153039715060351136),(1082,7564070390513779482760),(1127,8597191663976221098188),(1128,463924093772251215),(1129,101167217877125),(1130,846777897163497605),(1131,51682885672982),(1132,774711505958674581),(1133,563009333223923780),(1134,128655814025388),(1135,69823140833611887920095368),(1136,1139534415548293293),(1137,118761685926086),(1138,468430990793293846),(1139,31434469602905265033912328),(1140,131401304367238),(1141,6789122479188201242757),(1142,5838733337),(1143,17181819091),(1144,51682885484569),(1145,4161183766),(1146,6174728277),(1147,118761685926038),(1148,118761685926041),(1149,846776246486589580),(1150,84122774044756),(1151,1013428127551529110),(1152,126456656355462),(1153,1134995625105686592),(1154,8302007711854148894856),(1155,833250047998459944),(1156,7969862735735947444360),(1157,495453140528439366),(1158,534845713204365852970920181800),(1159,1139544860908855484),(1160,3911137635074820390988),(1161,1139544861244620988),(1162,139102986444981),(1163,1013430876934512800),(1164,123709823844545),(1165,118761685852295),(1166,119307280056404),(1167,508967237945262128),(1168,119307280056406),(1169,58830852235332),(1170,140754267586753),(1171,8597088054792686436376),(1172,74357498236005668642955430),(1173,563007134804615245),(1174,833265441161150488),(1175,977386682524106816),(1176,1153060609204256956),(1177,6863004042621361627236),(1178,130305551278212),(1179,9113790554088039424148),(1180,3172948079714691497988),(1181,1053948428160475305),(1182,84672664223886),(1183,434212),(1184,42041906573270440252408935167459459104),(1185,32039854985043497118449708),(1186,1098981675520925843),(1187,968384434159108228),(1188,6936804533563641110676),(1189,1153027619828400281),(1190,123708011364494),(1191,604185772012605474074912415792),(1192,1058473467928977508),(1193,84122639433780),(1194,8560262140434176327816),(1195,1053947328648847525),(1196,5839167556),(1197,125354526973976),(1198,6641553030194527731764),(1199,725163659089313856),(1200,88520954478656),(1201,70126110225834137407889544),(1202,1139531666702352538),(1203,126459138875433),(1204,5704810547),(1205,1153045214162190489),(1206,4612172464368527310884),(1207,120407261888654),(1208,84122774044758),(1209,9445872482560236716185),(1210,127007486173270),(1211,64987179116064012466552977),(1212,4949489845235581933489673596280885),(1213,508942496047562769),(1214,581897107247550934611362193544),(1215,53198639719287136334233736),(1216,9224322400842373619866),(1217,1652879343401680972),(1218,743151116342337574),(1219,140754468913390),(1220,32039670540121858879045636),(1221,140750441906352),(1222,623995532908949338447685451972),(1223,4026966052),(1224,139102650957888),(1225,37783101313563761207377956),(1226,16980336855),(1227,1130538760830238870),(1228,76473561146694288360972484),(1229,9335097462319832735908),(1230,76473634987712128386293907),(1231,4161183782),(1232,9003074085041039228997),(1233,604186074354943536038968729682),(1234,3837377660034230853670),(1235,4169419053361002782758),(1236,6644473924),(1237,76473634987712128990462130),(1238,51682885673030),(1239,16845750444),(1240,562985691106377760),(1241,563017031214440493),(1242,140753193410744),(1243,508960090515251217),(1244,114905475416096),(1245,218254266122244),(1246,6174711859),(1247,50583239565348),(1248,104466155307158),(1249,103912238432348),(1250,125357748363373),(1251,184665178586136593),(1252,68725651284021),(1253,563017029805252677),(1254,8634116660276118233255),(1255,990895284665188492),(1256,7084360464604760604712),(1257,495453140528119846),(1258,68726725247061),(1259,554002134774620228),(1260,1053948428361834670),(1261,864795044452089920),(1262,563003285440069692),(1263,14765744338),(1264,76473634987712128721838227),(1265,7379454324941129851014),(1266,8707709976289488437393),(1267,900799097895395409),(1268,8117414157133011886213),(1269,7121298997547969544253),(1270,47834259308569),(1271,6778429481),(1272,135255903920318),(1273,75566940623001157109170323),(1274,7895855029175781105673),(1275,15053020599040051159118),(1276,53332488609824),(1277,7121298999747529801873),(1278,8634089648575770771606),(1279,1153060609338491070),(1280,12818104342),(1281,3557081110),(1282,5570347030),(1283,47833453740054),(1284,7674638263316085088398),(1285,68725651243061),(1286,1058445428503257222),(1287,8634058124478226407589),(1288,936832844864536709),(1289,6789122479188067024919),(1290,990912327162527892),(1291,563017031214735452),(1292,563017031214342189),(1293,292766963879641105),(1294,508960089911697440),(1295,495453140528291910),(1296,4058752127208035762198),(1297,37782916774043436552929324),(1298,8117414164280642797713),(1299,8523413684433733386406),(1300,1108005919353659590),(1301,579423947584214792691799818388),(1302,869298644079460476),(1303,128655814009006),(1304,9003074083391569952837),(1305,8744783632612264771732),(1306,37480611392548597437677612),(1307,828761847171096613),(1308,468430991934144519),(1309,1153045214363582624),(1310,7969898764533436194949),(1311,563017031214735420),(1312,140754267586671),(1313,7969822190145161576581),(1314,846777897163456665),(1315,9076843046387409543207),(1316,1126004373065261234),(1317,846777897163235461),(1318,9224480049370058178727),(1319,990895284665188500),(1320,8301904132363603345568),(1321,9076843046387410083975),(1322,9445804949457486725286),(1323,1022420481855627428),(1324,1044962122311188646),(1325,1022418282630906004),(1326,7932928701997742456968),(1327,15301681193),(1328,7674750854956036792455),(1329,1031425481885761669),(1330,495453140528439334),(1331,70126220906302428157116551),(1332,137455463809135),(1333,137455463161919),(1334,79169199677481),(1335,8117414159882596286597),(1336,55528894382085),(1337,684626311486185496),(1338,1071970524258156689),(1339,32040260876468462655946756),(1340,79170474745897),(1341,6494006103054195196039),(1342,579421832369903868309172002949),(1343,46733808074805),(1344,864770297587703849),(1345,32040223973969267557703684),(1346,37783101318059662709923844),(1347,13422633001),(1348,1153056760241963180),(1349,140754468913342),(1350,1076422440597127216),(1351,9445840982105078423750),(1352,1053948428160475281),(1353,3689691126247949647876),(1354,508942496047636512),(1355,15053052129185513554001),(1356,4501496501875354673202),(1357,815233455163998292),(1358,4169459613798752714829),(1359,3837386691975785865248),(1360,139104731644129),(1361,137451571470517),(1362,4094124070),(1363,968378384227901575),(1364,31434395815928970195705864),(1365,6494033124651959386247),(1366,37480832969667857997201452),(1367,906206264896267624863181963310),(1368,62129588469808),(1369,5838675976),(1370,139103724642494),(1371,74357719596934553157574822),(1372,3910998008641286946860),(1373,139104060408001),(1374,67076786634811),(1375,2147688467),(1376,9076870059187202670742),(1377,4612194982366664065072),(1378,855771900198133895),(1379,4160929811),(1380,4160954387),(1381,9335097462319832539309),(1382,1058469622054453425),(1383,50583239434245),(1384,1126035160666005694),(1385,6174761045),(1386,58035376132517817715196052),(1387,563003285440167968),(1388,436899746557460497),(1389,130307430523052),(1390,75566940379744647105871920),(1391,47833453936665),(1392,16980304065),(1393,17181884651),(1394,105563921317904),(1395,468430992672604201),(1396,68725651447868),(1397,77380587633871627382005948),(1398,972895731106570441),(1399,9261364504478491115668),(1400,34155991781788153232621605),(1401,7674638256168252801157),(1402,68725651284027),(1403,1108003719926571031),(1404,74357498235999620187865238),(1405,27490542338055),(1406,7674750854956036792453),(1407,16912310332),(1408,139104731275454),(1409,1067415241476603984),(1410,14831755346),(1411,76473782561670214143615058),(1412,14160724053),(1413,37783101295547713162223684),(1414,62129588469840),(1415,9002857884217955917977),(1416,4169450606599095320655),(1417,14314961665113761153068),(1418,137454927143102),(1419,119860593524848),(1420,37480832969669508069965873),(1421,68726725247067),(1422,37783101295547713162223652),(1423,3911142141423495266380),(1424,986391683225780364),(1425,15772475455),(1426,1040450275608436886),(1427,8255144021),(1428,563012082607071317),(1429,66800715545551981398753420),(1430,70126110225834137407783044),(1431,74357498236005667501834374),(1432,22542136057861),(1433,8560262142083443769477),(1434,70126110225837986101665990),(1435,3288719382),(1436,97927603561242183510564868),(1437,12818202662),(1438,4169432590551519699012),(1439,486445941273698372),(1440,468430989316923428),(1441,743151120033382441),(1442,1153058960070983886),(1443,120410953269398),(1444,990891432146198592),(1445,7969916788280344584325),(1446,1040450275608019076),(1447,6493974569610130817159),(1448,9002857884217016221843),(1449,756673463385301032),(1450,292768063793922070),(1451,104463873523854),(1452,8560081976655522889765),(1453,1643868844672458756),(1454,33853944789819434383802372),(1455,20771337617170998147547140217255280644),(1456,56629211316271),(1457,56628204453895),(1458,2150190451166439119284305637031940),(1459,807170154911494033511581073447),(1460,1058469621987156069),(1461,5838782483),(1462,292766964148019217),(1463,468430992672677895),(1464,10773389459995748507652),(1465,70124486754715918167769221),(1466,55531511914501),(1467,563017029335531597),(1468,609123927916993239555825434662),(1469,563017030878896181),(1470,1648378493358686247),(1471,9445746394416597770400),(1472,7600779218981177393286),(1473,60754721230774898969837608),(1474,65289410679069454651039877),(1475,619044377583625478490983645330),(1476,1108009217821393049),(1477,1044961020786016365),(1478,125355600715816),(1479,1139545961628442814),(1480,4169450606599229276177),(1481,7785431306752970793092),(1482,508960090381090833),(1483,972878684850626695),(1484,1076457629264707728),(1485,8560194582591138570249),(1486,554661821809682296806736838804),(1487,76473782561666368001245357),(1488,1058463566686576731),(1489,756688860038086696),(1490,6789122479188201316485),(1491,815243901531111464),(1492,4612194982366798454852),(1493,70729281746455554384396433),(1494,6087988553658181394524),(1495,508966138433806372),(1496,563000535318634528),(1497,10773348927599706152964),(1498,53330676228118),(1499,1153025969956847766),(1500,1044962122311262409),(1501,8449455562006065258644),(1502,53881573187643),(1503,8781695141208057897161),(1504,51682885648403),(1505,65289927187903518518485139),(1506,51682885287961),(1507,65289410679062857111486612),(1508,15302459497),(1509,139104597319868),(1510,139104597319861),(1511,66498889919009148279898245),(1512,7969898747490334834833),(1513,1013406133694611591),(1514,68726725238869),(1515,292768063391268881),(1516,9445602261634255159359),(1517,1153045214162190481),(1518,1108004270019068039),(1519,130307430326444),(1520,8389140533),(1521,1108003719927611527),(1522,8254898198),(1523,67076786634805),(1524,8560329707622726180999),(1525,138003206561927),(1526,9335065932173967630489),(1527,123709488177287),(1528,1013428127148482695),(1529,8302025743848334500000),(1530,22542136057873),(1531,1044962120431952038),(1532,9003056070092773687460),(1533,140751515803838),(1534,1139544861982818492),(1535,65289669010057028514816133),(1536,123709823844560),(1537,123709555343565),(1538,138554371571901),(1539,1108005919353659527),(1540,4169459613797343305769),(1541,562985691106394148),(1542,10133946418),(1543,1062977070777794597),(1544,65289410570967669760229511),(1545,10133848102),(1546,1108005919353659542),(1547,752158315597078536),(1548,508960088569397265),(1549,65289410679057909309161607),(1550,1067415241073754160),(1551,7932915196147132473480),(1552,1648379043718479911),(1553,118761685434515),(1554,1126035162276544687),(1555,65289410679062857581273238),(1556,562985691710398496),(1557,65289669010057028514750597),(1558,51682885287958),(1559,119860593524820),(1560,84122639843412),(1561,109957673000977),(1562,47834460635158),(1563,1071984270166999238),(1564,9335178535360133865660),(1565,604186074354943536044875022504),(1566,123709488111800),(1567,981897982155882520),(1568,139103322136766),(1569,8634089656273023344775),(1570,633901773896676369865131942062),(1571,120411020517574),(1572,554661821920322225003855773841),(1573,30829305680793252013326340),(1574,1468229559052197894),(1575,118211594469526),(1576,1382790498815964446084036298700988040253325316),(1577,109407715909654),(1578,508963937866604583),(1579,9445746396615621025952),(1580,2515298598550983041090666382344268),(1581,319903976898998674459396735497400507383861),(1582,1130538760897486998),(1583,1040451924943102153),(1584,4612194982366664163364),(1585,9002961468658854166676),(1586,1013394588621217934),(1587,626473226744648405331644784657),(1588,68725987008597),(1589,3763487110841554223108),(1590,6678482547142590365841),(1591,828746454143238280),(1592,8302007725048757657682),(1593,4027015221),(1594,8634089656273022886021),(1595,53332622811168),(1597,32038674249289996760563716),(1598,1475820599486753849348),(1599,1008926177124515936),(1600,30224768984008543076139012),(1601,32039854985043494433767428),(1602,14905446628855973748768),(1603,76473782561670214143631445),(1604,495453140527923222),(1605,1139516820744765464),(1606,8486186881529671917592),(1607,55528894382121),(1608,7969961801733610045575),(1609,65289927286993155009855620),(1610,65289410719601851297374341),(1611,8560329705974398263431),(1612,14610298741271156154444),(1614,47832916992025),(1615,1153060608599883817),(1616,109414158901383),(1617,16510705854),(1618,9076870067985174806567),(1619,68725986992210),(1620,76473782561670217298575447),(1621,1058430035071910020),(1622,1108014716520554631),(1623,129204764188696),(1624,32040297760945562395926534),(1626,468430989316923400),(1627,56629010014249),(1628,7969822190145161552008),(1629,15771443303),(1630,1108020212937572502),(1631,17181794494),(1632,17181794497),(1633,9002839869819446395033),(1634,97311141642272),(1635,1058430035206226052),(1636,463922444504473625),(1637,391851653038546966),(1638,37783101295547713161920529),(1639,129205569757308),(1640,129208254521513),(1641,9076856557736384077849),(1642,8389091381),(1643,15772344510),(1644,129207046119456),(1645,8781708652557031456983),(1646,15772196951),(1647,9003069581441411481768),(1648,1058405293039943728),(1649,8670784959095850025094),(1650,16510705727),(1651,140754267521239),(1653,17181794519),(1655,71031070384913203875471494),(1656,3800484194979173351462),(1657,15089914069593136472110),(1658,309517049676330112222369390638),(1660,1058414638419132448),(1661,436884902143983641),(1662,828755250437578897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060716,get4 s2060716 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060716 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3942fc8cdd0b79 0x5c136826905e6 0x31e656684ff1142 0x9b4134823305e5) (w 0x85264dc0e5002e 0x12ec21883f5001a 0x1f0c1fb8c9b05ee 0x9a45668c79116e)) (q (w 0x39402581f30896 0x22b406288bf04da 0x2da445642f7802e 0xda453f42f785ee) (w 0x211c33b83e11196 0xbcc4a882130b7a 0x21742fc826d04d2 0x22dc44980e5002e))) (q (q (w 0x217217bcc9b05ee 0x224c29880171392 0x26142cd4acd85ee 0x17e44a8867b105e) (w 0x3940f982bf0bfa 0x84c66f49858b02 0x211c56688cb0cee 0x27724c2cc9b130a)) (q (w 0x19dc1f088cb06d2 0x254410985bd108e 0x326c4c285d5105e 0x22fc07285f90b02) (w 0x217417b8893018a 0x25644504213802e 0x84c45b88930402 0x173415f8ce08403)))) (q (q (q (w 0x31445f8213116e 0x189c4a145bd893a 0x2ab62f78aad130b 0x158c2ae82471741) (w 0x12742de8aad0a52 0xf841f18c5b0862 0x12c18d83610402 0x121c2bd889304da)) (q (w 0x17343e183f714ca 0x22dc00b885d05ee 0x3940f980c5117e 0xc3433e86990cba) (w 0x2282100c6bd0426 0xda44bc88cb190e 0x17fc10086bd06be 0x5c42e88930bf2))) (q (q (w 0x20bc11988830426 0x3940f982bf134a 0x22fc10988b70b9a 0x14c3aa4201818a) (w 0x33f407c8037173a 0x91c3ed87f90196 0x154c0c2818d0316 0x220c2188433045e)) (q (w 0xbdc3e183f70456 0x84c45b801710ba 0x12c11981f3117e 0xf8413680c501ca) (w 0x14a42988aac92f3 0xefc2b1831b0696 0x10c424e89790782 0x164423183e11106))))) (q (q (q (q (w 0x9b402582bf100e 0x2994243857b1126 0xbdc2e687c307ee 0x84c45b801710ba) (w 0x211c0f980c5117e 0x269607282330402 0xf842c585bd0861 0x1f0c1fb826d0096)) (q (w 0x31445f8213116e 0x16f6072823303e6 0x2564450824719b1 0x9b402589630b7a) (w 0x21743e183f71126 0x22fc10988b7002e 0x269411981f3018a 0x8ac1008847063a))) (q (q (w 0x12e44180e5045e 0xf044bc89dd0789 0x224c15f804b06be 0x211c00b885d05ee) (w 0x31413682110402 0x62c657401781ca 0x31629889c88097 0x39630181cd175d)) (q (w 0x25f2100c2a11285 0x6343fc87db0106 0x250a108c1850316 0x2d32109c6070c0a) (w 0x8ae0d181191486 0x1062117c73f1375 0x2544417423380a2 0x16445b8858c848f)))) (q (q (q (w 0xf16053875485ef 0x1d822c6c3010661 0xb3411445bd8a5a 0x73418a46058392) (w 0x3bc423496386d2 0x2bf45f7875512c6 0x61c3ed8185002e 0x73c1f2859092c7)) (q (w 0x7f41fe87c292f3 0x25f6151873483fb 0x30e24d2c4ff0add 0x17e42ff86790726) (w 0x1b541c68c9e94cb 0x2b360328194955b 0x22845b4c3e112b1 0x177c5df859916e3))) (q (q (w 0x220c2fe85f90bf6 0x250a61cc8931743 0x15ba62dc5ef0a2e 0x7e44dd4c798976) (w 0xb641dc4c878e5e 0x32fc42e83991937 0x1b3c64f835f155a 0x235a556c82f118e)) (q (w 0x32be4508c9f8216 0x2e8445f4cb38d02 0x211c33d8347129e 0xefc1dc818506d2) (w 0x328c369839910ba 0x32cc64f88a119d6 0x2e8655688cb0ff2 0x21743698ceb195d)))))) (q (q (q (q (q (w 0x20bc3fc8ba105b2 0x2dac5af4ba1918e 0x32d40fd83fd00c6 0x17bc33f88bf13da) (w 0x315419b4b5f8986 0x1824305810b18b6 0xee41b186450912 0x20bc46385dd0732)) (q (w 0x12245af86cd0ff2 0x180c2fd85ff0c8a 0x20bc2ee87f90c12 0x1a8447a4c55918e) (w 0x2d7c36683990772 0x17ec2ff8c550902 0x17743fc86090c06 0x2b7a62ac8c7105e))) (q (q (w 0x1b0c1cc8b5f090a 0x315442e86d3197e 0x1fe430485fb0bfe 0x22dc5d0882f0bba) (w 0x231c55688cb0c06 0x253c61c88be96bf 0xda4423867b068e 0x21741df83b9030a)) (q (w 0x33ac65186d30732 0x22dc5af88a10d02 0x231c55688cb0c06 0x2d7e3698cc0929f) (w 0x20bc4a782d910ba 0x332445f494f918e 0x228261ccce50cfe 0x30e61cc8c3919ae)))) (q (q (q (w 0xe640fd83cb117d 0x17ec2ff88f1185a 0x7ec45f4c558216 0x224a651c33718b7) (w 0x30e43fc494f929e 0x31544504c39905e 0x32be3698ceb18ab 0x22dc45089631105)) (q (w 0x191c24e8ba1193e 0x1774657885d129e 0x20bc4638aad1196 0x30e41df88930ff2) (w 0x20bc4568caf10ba 0x32bc42e82d90ff2 0x231c45687f9105e 0x1a1c28886a292c7))) (q (q (w 0x1cc405288929743 0x2e842f7854f0f22 0x177432084890c8e 0x2ab4465894f105e) (w 0x1e464568963118e 0x253e33f810b1945 0x1b2436188a10732 0xb6442e86d319d6)) (q (w 0x17ec2ff88ad0f22 0x1e463fc882f118e 0xd9c4d385290401 0x19e445b88471126) (w 0xd7c1a586bb0cee 0xf0463b8527093e 0x17fc0c5855f0ac2 0x20bc3fc85f90bde))))) (q (q (q (q (w 0x3152100c8c70f22 0x21743688b8f0d02 0x20bc3fc85fb0402 0x2c5445042018732) (w 0x17ec2ff853111ea 0x15842958a9692c7 0x258c44949a78abe 0xe6410088cb12c7)) (q (w 0xea41e742018f22 0x333c3688345071a 0xe521e7c0171196 0x258a556c1050212) (w 0x21741e7c3cf0752 0x1e443fc820119f6 0xa9413e87328403 0xc0454b85b10c8e))) (q (q (w 0xcd437283950ca2 0x18c02e822316d6 0x152c0858cb503f6 0x1a0433f88a1117e) (w 0x17ec2ff83990d9a 0x20bc2ee87f90bde 0x80610088c70f22 0x17fc1d4894f0d99)) (q (w 0xea4366494f8bf6 0x315645086811873 0x80467d885d129e 0x20bc3fc85fb0bfe) (w 0xd9435242018f22 0x127c4a1494f8d12 0x21741e787909947 0x231c417820105b2)))) (q (q (q (w 0x1fe464f88928403 0x1e463678cea879f 0x22b41e78caf9142 0x90c4504cb39196) (w 0x178c6694cbf879e 0x8043fc88831983 0x5a40bb80cc9993 0xfcc01780330056)) (q (w 0x1f6c33d85e50b42 0x149c45b89511266 0x28fc4238185030e 0x9b435e83bb0d4e) (w 0x17f42fc844b04de 0x1fe44638201002e 0x1cb45b786d882ef 0x1a8c0ea852d0e36))) (q (q (w 0x180c43188070af6 0x78412785e5116e 0x8543aa80190102 0x5c2f784ff1236) (w 0x22fc1368201042e 0x33ac369885d1366 0x16824a8c847118e 0x22dc4998b6f8cf6)) (q (w 0x3bc4a888829267 0x2b240bb8369108e 0x21743fc88931992 0x1a0467586d319ae) (w 0x254616a83b882ef 0x78c5b74ccf86d6 0xf9449f88b7108e 0x2d9426e83e10042))))))) (q (q (q (q (q (q (w 0x1934325868916c2 0x8042fe85f90bde 0x17440bb4b6f8ff2 0x332445f8ccf16de) (w 0x1a04369885d1126 0x32cc4568ac919d6 0x1fe41e788a1118e 0x2efc45f4cb3997e)) (q (w 0x17f42fd85c90ba2 0x191413c863e99a7 0x337e33c884699b3 0x17fc34086d10d89) (w 0xf3c4504ce18bf6 0x1aec1b08cde879f 0x14a424f835f1286 0xeec16a82c90a4e))) (q (q (w 0x33ec2af856118ee 0x17e42f785ff0316 0x232c3fc8cb3118e 0x338265fc893197e) (w 0x32fc42e8cdf8752 0x30a21e7c8cb079e 0xea442e4c298316 0x32cc4b18cf90316)) (q (w 0x14da1e7c3cf0ff2 0x11843b5c76b0f12 0x145c4ac88f5090a 0x42c1e785ef186a) (w 0x232c65788930ff2 0x2bf41e24963915a 0x21c077819901aa 0x149c2b1849d1106)))) (q (q (q (w 0x19e463387db0d76 0x80400b85f90bfe 0x231c12183bb06be 0x8821e2c7f90316) (w 0x267c092812b0082 0xf14432884705f6 0x90c1df8ac905aa 0x1fe40c584551142)) (q (w 0x5840bd4221918e 0x29c036811f019a 0x3bc35d88d50eaa 0x17e42ff86790672) (w 0x5861c68201002e 0x17f42fc86770b41 0x18fc2448910878b 0xf1445b83e30b16))) (q (q (w 0x145c26f81c507c2 0x22840b08847127e 0x15642ab87db11ea 0xf3c2f781850312) (w 0x88442e88c70ff2 0x22820b0c8cb12c6 0x21740b0845519be 0x5864b188cb0442)) (q (w 0x42c01f803d1995 0x149c1c986ba8443 0x17fc251856308ab 0x58444949638bf2) (w 0x334c5b8889282c3 0x22dc44186770b32 0x232c0b085c90bae 0x58646385fd0bf2))))) (q (q (q (q (w 0x24ca5b8c5ef163d 0x2e843b0860307c2 0x17e4137826d0a22 0x5841e782010bfa) (w 0xd440a54933918e 0x2b2418180e1195f 0x32ce222870d072a 0x2acc29a8221003a)) (q (w 0x27b4242895911ea 0x130c1e785ef0216 0x1fe445081611266 0x1cac3924933908e) (w 0x12142448a20997f 0x28865918b71117e 0x582499c9331125 0x18fa5b8c93317c2))) (q (q (w 0x337e30486a308ba 0x32741cc86d30d91 0x22b42fd8b7110ba 0x24ce49987f91142) (w 0x5da5b8c6831991 0x2dc445f889316de 0x1fe41218ccf1592 0x24cc45688c702c2)) (q (w 0x21743698cea82ef 0x5de49988ad02ee 0x812499c6030c7d 0x337c4a14b6f997e) (w 0x155c4e183cc96e3 0x1fe400b8125030a 0xf3c36486d70672 0x1a640bb85530bf6)))) (q (q (q (w 0x18fa4e1c20102c2 0x1d4c3988a970c12 0xa842d6839f0e9a 0x192c344833513da) (w 0x22fc1d789c30c9a 0x1b34364867f0dae 0x17bc2fd85ff0732 0x231c0b085530d32)) (q (w 0x5dc085854b0a9a 0x2dc265fc7f9079e 0x21742d681ff1366 0x7cc51383a9117e) (w 0xcdc1fb89c30602 0x32fc56f8be50666 0x9a42a6854b0216 0xf3c2fe85ef04de))) (q (q (w 0x231c0b087f902ee 0x2dc658e88929387 0x1b0c36683a90dad 0x17fc4e188a10d02) (w 0x5dc2a986990bf6 0x2ae435e46c382c2 0xebc2f78a191387 0x1a642a986c90dae)) (q (w 0x42c17d83350542 0xe6436686811142 0x1b0c42385fb0bfe 0x5dc46381610ff2) (w 0x1cac29985aa997f 0x1a241cf874d0e62 0x152c19a82a1197e 0xebc17d810b0a9a)))))) (q (q (q (q (q (w 0x1b2434086d71142 0x17ec2ff83990d9a 0x154c34c83cf0bde 0x211c0b087f902ee) (w 0x327462a43cf8d86 0x211c1e78c2910ba 0x17ec2ff81770d86 0x26820b0c1610ff2)) (q (w 0x224c66089590cae 0x22dc4418cd31142 0x17242e885d7117e 0x1fe42fe85f902c2) (w 0x2dda0b0c8c70402 0x3e40b041778986 0x290c1ab87548403 0x16721e7c161028a))) (q (q (w 0x231a20ec427083a 0x16c11386c385b2 0x5823fcc82f03e6 0x1d640b049a18346) (w 0x289c21385c096ef 0x1f6c16b8cb5117e 0x9bc2fd8269010a 0x30a602d81610bfa)) (q (w 0x19fc16b8cb5117d 0x220c0428c290fb6 0x21740b0805b0ff2 0x68c09f47f9905e) (w 0x1fe610081610ff2 0xac419b85c718b5 0x17ec2ff86cd0732 0x30a6080882f0bfa)))) (q (q (q (w 0x136c0bb852d1441 0x7ec19b83350c9a 0xfdc614867f117e 0x20bc26188d7186a) (w 0x232c3fc88930202 0x5de4568b7714ca 0x5dc19e81dd1105 0x22b40b082011342)) (q (w 0xcec369894a82ef 0x58400b81770ff3 0x1d644564177915a 0x15142b8475982c2) (w 0x58436781af1343 0x299635e88469443 0x217451088cb06d2 0x22b40bb8759108e))) (q (q (w 0x1d520bbc8ad16be 0x324409f83250052 0x1b0c1dc835f01f2 0x13441e7833d105e) (w 0x68c47c865d0ce6 0xe640b085010232 0x33ac369885d19ae 0xf3c5f08846879f)) (q (w 0x1b4c42e87911196 0x22b40bb88a119d6 0x175c2ee824682ef 0x91e0bb85c9118e) (w 0x267a1e7ccbb02ed 0x7cc12388471646 0x22fc2fe867f0b82 0x5dc2e485fb079e))))) (q (q (q (q (w 0x91e07c8b9c82ef 0xf121e7c19702c1 0x58413488d919ba 0xc945a188be878b) (w 0x1b34361c6670cfe 0x17ec2ff804b0726 0x1d66423867902ee 0x250c45f827b1681)) (q (w 0x127c2af854b1646 0xd7c35d89410a4e 0xe743ac83c112c6 0x17bc2ff83990736) (w 0x211c33c81770bf2 0xd7c654475985b2 0x17fc16c87590772 0x231c42386790bf2))) (q (q (w 0xd7c0c68c848eb3 0x6c19286e50dda 0x32d45b58223038a 0x195c33381fb1472) (w 0x17fc1e586c5117e 0x58409085ef0bf6 0x195c361479182ee 0xe641dc835f15c6)) (q (w 0x231c36b82d90f22 0x5dc42e82010aa6 0xcbc6298a268d87 0x17f4137826903e6) (w 0x33f446a8cc68f23 0x5dc0258c6d0726 0x157a025c161067a 0x19e42fc85ff08aa)))) (q (q (q (w 0x152c4a1445582ee 0xb541cd84550a9a 0x17bc1e083bb0536 0x11560bb867912c6) (w 0x28346368cef0639 0x158c24e80d5014e 0x11541af86bb0a4e 0xcf40cf80830096)) (q (w 0x1d64633882f0fb6 0x5c2fc85ff0cf2 0x12e0bb884702c2 0x24c12a88cf01ad) (w 0x31b408b875503c2 0x8443ed8cfd0106 0x11442258185031a 0xcf40bb8553002e))) (q (q (w 0x338c661421182c2 0x195c3338113022e 0xe643ed86c518da 0x17fc1e083bb05ba) (w 0xcf442e82010bf6 0x7145b8444b82c2 0xd7c5dd831d116e 0x20bc19e82110896)) (q (w 0x232c36186d70402 0x154c0b088c70096 0x12e0bb885d108e 0x1912100c53315b1) (w 0xe141e64211854a 0xcec00b83a90342 0x12e423804b02c2 0x112e0fd8791117d)))))))) (q (q (q (q (q (q (q (w 0x20bc1e289ef116d 0x115635e804a878b 0x5841d98c0d1891 0x6343ed82fb0aa6) (w 0x13841e2845502ee 0x12c1e7830d0682 0xda422a43c590ba 0xf3e42e804b1196)) (q (w 0x157c2b0849f13ed 0x1112361c1770bde 0x2874361854d0a96 0xd841ce88930e6a) (w 0xf141e083bf06ce 0x17bc42e82d9079e 0x5dc463882f0096 0x1b441c683d2878b))) (q (q (w 0x43c4dd43cf802e 0x1d665b58c2d0d87 0x48432284a90dd9 0x88c0e5817702c2) (w 0xb14152810f044e 0x112c55c8b6b185a 0x8a2225c04b0bde 0x63c0e582db00c2)) (q (w 0x1cac39987110dca 0xcc4087810d03ea 0xd941b6844b0666 0x58409085ef08aa) (w 0xc42388c04b05f6 0x16d415287919572 0x32dc0fd833509c6 0x1b342d5867f117e)))) (q (q (q (w 0x17ec2ff87110aae 0x5dc02582fb0bde 0x112c2d187348e23 0x127c222836506da) (w 0x158463b84550a56 0x12c17d85ef0abe 0x28643c8444b82ee 0x16cc2da8649054a)) (q (w 0x32dc0fd833509c6 0x112c366867f117e 0x6841e788cb0e22 0x231c1e283af0752) (w 0x5842f785fb0bfe 0xf16025882f05f6 0x1cd41e7c9f709b5 0x5dc2f78b6111a2))) (q (q (w 0x512225c4c305f6 0x8d411b85e30a0e 0x112c45f8a27186e 0x235c0cb83f70202) (w 0xd9c1b08893135a 0x9bc2fd826908aa 0x13842a981610bfa 0x8de1e281770096)) (q (w 0x11541af81ad0799 0x8dc42e83a9067e 0x8de1e28161002e 0x250a137c2031471) (w 0x17bc1ce83b3143a 0x33442e0471182ee 0x7cc22588bf0cfe 0x17f42fd8711133e))))) (q (q (q (q (w 0xd9c0bb854b0a9a 0x1154463889306c2 0x8dc1e2804b10ba 0xf341af8310846f) (w 0x8dc1d4833f0342 0x5c02582fb078a 0x864187404b82c2 0x8de17d83b9133e)) (q (w 0x1f6c0418c1f14c9 0x5841dd8185031a 0x12c450824302ee 0x112e2818bc6878b) (w 0x2ada22ac5310d4d 0x7cc0fd88bf0d06 0x2c1a388c5fd0bf6 0x17e42ff865d0982))) (q (q (w 0x102c34084f88bf3 0x1d5444181610a06 0x58407b80f10bf2 0x232c1af804b1142) (w 0x17e642e889306d2 0x17fe0b085030ded 0x23ca37bc07d0279 0x191a3c8c1010486)) (q (w 0x140c61348ad8502 0x19442d988be9197 0x13d419883f70812 0x22840b085030e22) (w 0x228412188830096 0x32aa388c82f0096 0x2f5a467c16101ee 0x112c44148d9831a)))) (q (q (q (w 0x258e0b0833d01f2 0x26b6388804b1142 0x65c44185030631 0x26b442383c50bf2) (w 0x1c4402588a102c2 0x7cc4cf43c590ba 0x7141e6824b0732 0xbec188893f06be)) (q (w 0xcfc00b88cf00e2 0x220a2fcc161035a 0x2284465c1ad1196 0x5841e2833f0096) (w 0x22840b081190e22 0x1774463404b8096 0x1c46025882f078b 0xc442c481bf116d))) (q (q (w 0x137442382fb127e 0x12c2e4816101f2 0x6fc18748b78986 0x240412781c503e2) (w 0x5345c0817d0b7e 0x5c22882690eaa 0x211c17d804b0b92 0x6fe0b081970e22)) (q (w 0x16fc0f8ccbb117d 0x584388804b0b92 0xa641b08c7a84d3 0xefc1dd810d05a6) (w 0x2d5c1cc88f30662 0x9a43ed80b5031a 0x114413681bf0032 0x130c17d87830bde)))))) (q (q (q (q (q (w 0x5840448177108e 0x22dc5ce88830e22 0x22842a98161032e 0x32b205ac71102ee) (w 0x7c402585c90cfe 0x2d6205ac04b016a 0x5c467893f00e2 0x17fc02585c902c2)) (q (w 0x211c121899f03e6 0x220c38880b512c6 0x6fe1e2804a816b 0x5dc2a9824702c1) (w 0x211c2fc825c83e3 0x5dc2a981ad03e2 0x5840df882f067e 0x22fa0bbc0b510ba))) (q (q (w 0x17f42fd85d519b6 0x232a0dfc04b0b92 0x5840df882f067e 0x2d605a885d02ee) (w 0x94c12a805319dd 0x17240b08017067a 0x5de38880b50096 0xe6c1ce8519117d)) (q (w 0xbec4798c37066a 0x17bc2fd8c3507ee 0x40402585c90bfa 0xf1c0bb41f1816a) (w 0x1c440b081f1108e 0x13a41fb8c3682ef 0x17ec1298053042a 0x172400b85fd04da)))) (q (q (q (w 0x130c05a81010096 0x5840bb885d067e 0x58438883c70e22 0x5c19e8b7282ef) (w 0x1d5403e804b0b92 0x20bc05a811b022a 0x5840bb88a1037e 0x5dc3c888a0802f)) (q (w 0x224c00b8847016a 0x12e2438644802f 0x1b743b18c4d0802 0x235c27281050212) (w 0x72439940b58986 0x11411341058eda 0x13a40b0c401007e 0x1cc42228763155a))) (q (q (w 0x1224240864482ef 0x5de28b8177037f 0x2d20f8c18710c9 0x136c26e846102ee) (w 0x8a205acab10986 0x313402541778042 0x10c1ca876902c2 0x12e26188d709ca)) (q (w 0x2d2121c35f1225 0x130c26e8ab3003a 0x235c086804a816b 0x43408783948097) (w 0x1dbc3b28161186a 0x12c28b81bf088a 0x2ac405a87f307ca 0x136c26e846105b2))))) (q (q (q (q (w 0x1b3c54540b58986 0xf8c05184d884d3 0x9b621f85368147 0x10ea169c6f300d1) (w 0x14a43b743c58a5a 0x139463b855f08fe 0x2f321e3c4c30ac2 0x17cc641443b8cf2)) (q (w 0x11460fd881916d6 0x1d8c10d84030e61 0x1144635840116d6 0x145c23083e50442) (w 0x121426d84dd1566 0x42c46b84c313da 0x1aec581885e8a33 0x243c2dfc6790d1a))) (q (q (w 0x23a22f7c3930cf2 0x1b240a884bb1886 0x1b4c4a6817d0ae6 0x1df22fcc0170352) (w 0x29422fdc53d0a86 0x17f645883851206 0x15340928aad13ed 0x17fe26184db0aae)) (q (w 0x892388c05d024d 0x1d341cf4755808a 0x88465947918e56 0x2acc28b846107ca) (w 0x27b424284db09ba 0x1f6e08588d70986 0x285a417c3a91569 0x20b43ed48478a62)))) (q (q (q (w 0x1e1429b45198a32 0x217634486a48f0b 0x12ac441c63f1189 0x17c42f9875b0ef6) (w 0x1942ab8a8307d2 0x49c092848500c6 0x145c230810b09d2 0x146426184db09ba)) (q (w 0x2ecc113477b993e 0x14c45a44893844a 0xe7a450c52713ee 0x74549439f854a) (w 0x121400e8a82916f 0x4aa45fc4e9024e 0x17fc2ab88c7803a 0x17fe26184dd09b6))) (q (q (w 0x327c28b810b117d 0x1374230882d0a32 0x14663bd84c309b6 0x22fa3bdc14f02f1) (w 0x137423088d70a2e 0x42c45fc4c309b6 0x1b245cc83d29197 0xe143688795102e)) (q (w 0x233e00b819b0752 0x216a480c6a10629 0x240e2f885f716f6 0x9961b882650e8d) (w 0x243a3a3c0631565 0x26b633b8963871a 0xc52506c18b0ac5 0x1eda510c36703a2))))))) (q (q (q (q (q (q (w 0x5bc03986cb16a2 0x19e41c98bcf027e 0x218449781af01f2 0x1ff2365c855109e) (w 0x29463f287f10876 0x88c0e483730771 0x195419583010dea 0x31ac3a4857b03f6)) (q (w 0x404365810d0dca 0x160427280430a4e 0x1b3c13046cb94a2 0x20e4425850504c3) (w 0x29443658749907e 0x130c21f85130a5a 0xf9429388d70a32 0x18cc1d689fe887f))) (q (q (w 0x4341ca46cb8cfe 0x1fea4ffc043088a 0x1f9c4ff83f9016a 0x139423088d70a32) (w 0x137421f83e50b02 0x98205ac4c309b6 0x1b643c24261925e 0xf940218461021a)) (q (w 0x235c26d84dd087e 0x21223c2c4c309ca 0x11fc24389ff9812 0x54425a8b1694cb) (w 0x3e4282828f0ade 0x121c49988850346 0xe54222847d08fe 0x11842938101021a)))) (q (q (q (w 0x235c26184e50086 0x32c255ac01707ca 0x2ad441a8a6508a2 0x130c272804308c2) (w 0x299621f83e511ae 0x2ad602183f908a1 0x11fc2438933115d 0x1e145328ab51962)) (q (w 0x136c230843f016a 0xf9446b84e50086 0x1ff205ac4c309ba 0x1ee221fc7e51916) (w 0x2454458478580e6 0x2ad61d485f894cb 0x1dd255bc7eb0fe2 0xcec56cc0f9070a))) (q (q (w 0xcec4b08ad895c7 0x141448b4ad9875e 0x20fc583c83912ba 0x2d41d78ab715b2) (w 0x149c46b81010a32 0x2d6261858109b6 0x195406e845118d5 0x17dc22084430bea)) (q (w 0x137423083e5016a 0x130c272804309b6 0x43454940b591ae 0x1fea591c043156f) (w 0x74010822905b2 0x118427288d71646 0x2c8e26184db09ba 0x6a42fc850b0ae1))))) (q (q (q (q (w 0x1f9c2fcc6d30752 0x40427087f11646 0x130c26d852711ae 0x10c2308ab69647) (w 0x98613088609683 0x12ec4b54b4390aa 0x1b3c4428a6d0a0a 0x22bc16c88cd05b2)) (q (w 0x841148b4305b2 0x149c46b8b41003a 0x21725a0c4c309ca 0x841124b4386c6) (w 0x2d4645b81fb1526 0x11fc2438a810c89 0x24bc658885f17a2 0x2d6641a80f9109e))) (q (q (w 0x29b407c850517a1 0x22bc4248101110a 0x121c1148b591812 0x2a4c658802108fe) (w 0x14b408688b716a2 0x137423081011682 0x130c272804309b6 0x146405a8b2311ae)) (q (w 0x29963fc8a649683 0x29662ef857f14b1 0x2b643fc887b1152 0x1fe626184e507ee) (w 0x1fe441f8ab51071 0x8a411282bf03e6 0x4345a88a930042 0x10c23085270202)))) (q (q (q (w 0x1fe646b84c309ca 0x2d043fc810d116d 0x137423085191646 0x130c272804309b6) (w 0x2ac23fcc0b511ae 0x2b664628ab585b2 0xbe456c835b10b5 0x211445a86550cf6)) (q (w 0x1fe42fb85f50fee 0x2d62618519016a 0x16fe43083930b7d 0xcc432482190b1d) (w 0xed41db830106aa 0xd3c32a43558dea 0xcb42c387330772 0x89c11481f5065e))) (q (q (w 0xd56302861306aa 0xf1c604818d0dda 0x11fc24380db0b7e 0x1b943d489f70e0e) (w 0x149c08683951376 0x130c272804308c2 0xf94298852911ae 0x184e16c88488c0b)) (q (w 0x634033804b06a9 0xf1c37788d101b6 0x1b943d489f70e0e 0x4341ca89bb0dba) (w 0xf9430288350c26 0x139402184610a32 0x14c429488d70986 0x11fc2438b028097)))))) (q (q (q (q (q (w 0x1a3465886bb10be 0xe4c33d810d16a2 0x10c41a885710c2 0x221452c88c081b7) (w 0x30240f983559172 0x8423f8487044a 0x2d4445b8a931962 0x10c1fb8461021a)) (q (w 0x149c02580db0a52 0x235c26184e508c2 0x2b8a025c5310a52 0x18fc42440db835a) (w 0xe544fb847f090e 0x212c55d8601021a 0x16041f2843f01b6 0x139402185270a32))) (q (q (w 0x12c29888d70986 0x18543d287148c0b 0xb6c168863f031e 0x15840c283d707ce) (w 0x11fc2438229057e 0x22dc5498cb10042 0xe1419d810d16a2 0x139402184610a32)) (q (w 0x14c429488d70986 0x26b44204613875e 0x181421f86131096 0x14c429385190096) (w 0x100c45b82248097 0x374192832d038a 0x19e407c839305f2 0x1fdc42288c90caa)))) (q (q (q (w 0x14c402585f70bea 0x13942308043016a 0x130c46b84db09ba 0x36c21f404b8a32) (w 0x17dc2fa8654816b 0x11fc243863e81b7 0xb0e161872e81bb 0x18160e383670629)) (q (w 0x8a4060c0c10dd9 0x9fe13b827f0c27 0xfa2383c0a700b1 0x118429b87890eba) (w 0x1d5c1fc857c8a6f 0x1a7c32a83e91506 0x18522bec4610a6e 0x14b43b7471588ca))) (q (q (w 0xb3c16147578a6a 0xb3e2a2887a8587 0xb0c14c86ed0449 0x9b23aec9bb0e5e) (w 0x2fc170426d8872 0x3060608226817f 0xb8611181f50e5d 0x136c26e84611525)) (q (w 0x144c1a787968f13 0x215413087e68a27 0x98642a88610a8a 0x24fa170c75d05c1) (w 0x27bc3c447978396 0x2fa3d2c7970986 0x1e9205fc613043e 0x2492309c10f021a))))) (q (q (q (q (w 0xa9c39747a58cfe 0x1fe6180832b065a 0xd4e19883530ca9 0x1e924d6cb491089) (w 0x193435147a58da6 0x2b8e369857294b3 0x12e46b86130095 0x22ba309c33b0639)) (q (w 0xfc3aa4b238d9e 0x2d0604f816e8eab 0x13a4020803b0449 0xb414547558eaa) (w 0x1b3c42a428b8b42 0x4340704b498da2 0x14dc2a68a8296b3 0x136c26e851708c2))) (q (q (w 0x130c17d80db0f2e 0x2c7a29bc9ef0096 0x2d7e29a85110a62 0x1a9430887710f45) (w 0x2adc27447a38caa 0xc4429885350afa 0x1e5c26d84dd0a2e 0x130c17d878301b6)) (q (w 0x2dc60fd85b4956f 0x27bc29b8ab70095 0x215448a883e8a6f 0x1d7c38f4ab79162) (w 0x10444983e916e7 0x424284e90076 0x3072000c0011506 0xb642b986b3093a)))) (q (q (q (w 0x20fc424868d0d9e 0x149c0d188410cee 0x224e26184db107e 0x2fb45bbc5051071) (w 0x1f9444988351767 0x130c26d8527107e 0x19fc3198aa09127 0x23045e6c37f178f)) (q (w 0x5c33c868d0d6e 0x6fa591cb23115e 0x12245b88b2305b2 0x2b6458f4b23890a) (w 0x4345634b239646 0x244c5e68858958f 0x2f3600b8679122a 0x2dc45e6891510a9))) (q (q (w 0x26b458f84850912 0x8400e8224979f 0x2f3a5ebcb6b072a 0x149c28b88931646) (w 0x130c26d84dd08c2 0xf441568a2c9127 0x299419d83a9129a 0x233460488610da6)) (q (w 0x120424484e90202 0x68c4648b1f090a 0x212c3fe8a659162 0x145c29384611126) (w 0x224e26184db09ba 0xcec0dc8a2b07a1 0x18640f64a2b802e 0x2c8e16c864683db))))))))) (q (q (q (q (q (q (q (q (w 0x188c3288b3b0d91 0x2f3e0fd8b710b66 0x146402585371125 0x237600b88dc97db) (w 0xe02138c01704e1 0x5c1be4381802e 0x263600b898c86fb 0x28ba4ecc01713b1)) (q (w 0x5c4fe4a2f802e 0x255e00b895693fb 0x2a221bfc01706fd 0x5c0074a89802e) (w 0xaae00b82aa801f 0x2a4240bc017102d 0x5c0094a91802e 0x5600b80148027))) (q (q (w 0x7a53ec01714f9 0x5c5d5401f802e 0x26d600b89b49757 0x24ea606c0171889) (w 0x5c621493b802e 0x1e0600b8780983b 0xa3a60fc01718e9 0x5c507428f802e)) (q (w 0x5e00b89cc941f 0x12c29b86991125 0xd4a4e6c2170a32 0x20bc42143538602) (w 0x2df42f7882f906a 0x27dc3d88bd703f6 0x14bc4d6876d0002 0x136c26e85270aaa)))) (q (q (q (w 0x153434c85370986 0x85c02589cd0a96 0xefc19486548bdf 0x2f5c5de86f50d16) (w 0x1db40008773190a 0x13742ab852f13ee 0x14dc2618ad909b6 0x12c2a5854d0d32)) (q (w 0x17be4e685ef042e 0x136c26e852f16a1 0x17bc0fd8b6b1472 0x23222f7c4c3139a) (w 0x9f40ec468b8b0a 0x23345be8c588ee7 0x28e620084e8939b 0x13a45a8c485163d))) (q (q (w 0x30a63b98222984f 0x1b241e886331459 0x1ee2516c6d30752 0x1a2455e4c2d8226) (w 0x6840d487f0957b 0x24bc25a8c709887 0xa3c0a8877d109e 0x11f424284e90202)) (q (w 0x12c28b885b163e 0x3e442a85350a4e 0x14c44b08537106a 0x17bc43084c309b6) (w 0x24be10b85190fce 0xea411482bf0799 0x16c3c48021070a 0x6b419d84dd027a))))) (q (q (q (q (w 0x13a4080810d01f2 0x14dc0008b1f090a 0x14d4025851709ba 0x85c26184db18d2) (w 0x1b4c4da4961925e 0x31a44b088ab136b 0x29024b0c92f0676 0x263434986450cc6)) (q (w 0x12ec2158c3f14e6 0x12742858c57096a 0x6d43fd85730ae2 0x1fc43f986d30cf6) (w 0x85c28c84e112c2 0x149c634892f0bde 0x130c26e83e109b6 0x142e007881e8857))) (q (q (w 0x1f924b0cb770ae1 0x149c215883f160e 0x14dc2618c6909b6 0x10ae49782170a32) (w 0x7ec5be8c5907cd 0x1db45eb83d10f62 0x14bc4fb83850002 0xea426d84dd0aaa)) (q (w 0xcec2a6854b0342 0x232442587fd1126 0x14dc02584c30856 0x24bc2f782170a32) (w 0x224e0fb82228857 0x1a7c39787710ca9 0x1c5c37a492f86c6 0x1e8c1dd86890322)))) (q (q (q (w 0x1e8e196832f125e 0x1e22497c39d0e65 0x13a408685370002 0x145c26e8b1f090a) (w 0x12c26d853518d2 0x1e8a583c4c3042e 0x89416082cd05ae 0x2c1c010801d0452)) (q (w 0x12242748b711812 0x137458f84850902 0x136c29a8c690a2e 0x1464025842b0986) (w 0x2c45e942c1842e 0x7a40f582710f36 0x5ac0a7814d064a 0x19ec1af80f9035e))) (q (q (w 0x22d44558aff05f2 0xb043fb884501b6 0x130c26d8c690a4e 0x85c2f785190a6e) (w 0x1ec40fd89cc8583 0x2f5a215c8c90eda 0x27dc21584dd0002 0x152c47a85550a5e)) (q (w 0xb044648bed0a9a 0x14dc02584c30bde 0x28dc3544001842e 0xdba160c60312da) (w 0xec113442b8636 0x1e8e34d8a988bdf 0xf424e6c6e31625 0x7142014a37870a)))))) (q (q (q (q (q (w 0x100e07c8385063a 0x218c261810d184d 0x12c28885310002 0x1d743fc4a99842e) (w 0x160c30787a3157a 0x2fc552475d9376 0x9fc1b7809104be 0x1cec37c863f0d4a)) (q (w 0x163c32489bb0e8a 0x122427481930eba 0x1d5c24284810916 0x130c3aa89bb0e26) (w 0x14dc29888630096 0x23d454c82170a32 0x1a9205fc00107ca 0x30414d83310c9a))) (q (q (w 0x120424581f50326 0x1d5c39780910856 0x26ec37c87130e8a 0x14dc29888630096) (w 0x23d454c82170a32 0x2af42c581c907ca 0x130c00080bf0b0e 0x2fe0878c268123)) (q (w 0x443184c30122 0x12c47a85110a62 0x24626184dd042e 0x160c3078abd05c1) (w 0x26ec17040c19376 0x216c19d84028327 0x146404887f7108a 0x24600082170a6e)))) (q (q (q (w 0x3062c587550181 0x1a941b1836b0325 0x64e3aa858f0c92 0x12240fa839d054d) (w 0x1d5c39786f50916 0x2af405f89bb0dca 0x3040c981c90b0e 0x218c28c84c307ca)) (q (w 0x144429880910002 0x23d454c82170096 0x24456c84c309ba 0x4342288a388123) (w 0xa6c3994005800a 0xc0419b81c902c2 0x7e43aa81fd09d2 0x144dd810f0f06))) (q (q (w 0x152c64c876d0eca 0x2d242fe40058a9a 0x2fe1c2833b07a2 0x2fc060c82f1095) (w 0xe641308a511886 0x2fe5b58ac703f6 0x7ec1a9839f19e1 0x230a0c9c57b1032)) (q (w 0xaaa13fc8b1145a 0x310c19d827f1692 0x64c13080c1087e 0x9862c082170986) (w 0x1d34130427f8e9e 0x12140b0829b0e56 0x13a418083370392 0x1e0c0fc875503fa))))) (q (q (q (q (w 0x9fc3b289bb021e 0xf8c1f28005017e 0x24400084c309b2 0x85c28c804b0a6e) (w 0x18a41628940817f 0x19e41c9868d0c5e 0x30405a88610b7e 0x1db43a987b10326)) (q (w 0x15542ab852f13ee 0x146429b84c30a9a 0x144429380910b02 0x410b804b017e) (w 0x42c080b48183 0x24405f85270a32 0x212a05ac2170a6e 0x146421f80b51766))) (q (q (w 0x2fc29380c1156e 0x2d610b85370122 0x7f4051897908a1 0x4261857b0f5a) (w 0x20d45e688608147 0x24429b8ab7016a 0x144405180c10a4e 0x2d610b804b017e)) (q (w 0x1aec23c82930c3d 0xf8c00240bf82de 0x12c26184d907ca 0x12060c2170002) (w 0x85c02584c307ca 0x16060852f0002 0x1372060c28106e5 0x1372002c4c3000a)))) (q (q (q (w 0x4261876b07c6 0x12c28880050122 0x10e45324161842e 0x23d4293851102c2) (w 0x12c261884b0ffa 0x85c04885190a6e 0x188c6464161800a 0x2a2c364867f0327)) (q (w 0x1a3433c80be83fb 0x14144d040bf8726 0x4c3df42618346 0x2fa13fc00f002a) (w 0x149c153c0f9032e 0x2a22170c7f1107e 0x238433f81fd075a 0x7f63f287f50d9e))) (q (q (w 0x68c2b9846b1099 0x1a3433c86cf0d66 0x160400282e103fa 0x23d429385110146) (w 0x14dc025800102c2 0x27fa1a9c2170a32 0x15cc550849d0c46 0x210c36781a30cfe)) (q (w 0x28c17081fd06a6 0x58447a85270a22 0x160402585370a32 0x1410b80b50002) (w 0x1b440d082aa800b 0x2b6442d404b8676 0x1fdc00085810096 0x85c29b88450a32))))))) (q (q (q (q (q (q (w 0x604880051192 0x1600085190fc5 0x10ba025c19b10bd 0x66c5724091810e) (w 0x1b4c1d48a368147 0x5860ce80b58672 0x13a20fec6d3115d 0xbec3c142ab87ee)) (q (w 0x2c7c2408b1085c3 0x23721a9c6031742 0xe7e1ea83d70706 0x2764201c8dd07a1) (w 0xe7e1cf82e305d2 0x142a215c6891399 0x190221cc0150026 0xafc12282391716))) (q (q (w 0xf5c17488dc88a3 0x23a4366447987a2 0x5fc1ae81170cce 0x24ec4d7814f02fa) (w 0xf3417182ef05d2 0x122e1d481ad067e 0x1c4c39782cb031d 0x237449d83cc831f)) (q (w 0x11e41bd893a8a17 0x1b4428cc1a11296 0x543ce4537867e 0x24ec1ea4583801e) (w 0xe2c1bd85bf91ba 0x2ef21bdc6d108f2 0x195c49b438b8b52 0x17f604980368b53)))) (q (q (q (w 0xc3a307c3690d51 0x141441046298c9a 0x2fe237cc1410d67 0x141418c473b8bc2) (w 0xd841b387328633 0x1d3e0d781dc8e9b 0x1d4e2c586290d4d 0x16423aacc670f81)) (q (w 0xaec0c0475d8af6 0x9c433f83ab0d92 0xeb45db47a39512 0x25c04c861e8f5b) (w 0x13a230fc16f0d76 0x4d60808135091a 0x123633f83ad1849 0x1fe61d683ab04e1))) (q (q (w 0x9723d1c7ad0f45 0x2eec1534819832e 0xa9e48a8393103a 0x1f9a417c5ff0ff9) (w 0xe2c198484d8bfe 0xc041cd862f0776 0xb5430087350c7e 0xe4c4a086bb0592)) (q (w 0x245442685ff0ff6 0x130c417868d0cf2 0x155c2aa85310a4e 0x15343b687b113ee) (w 0xe2e47a852f0a22 0x5fc15682b30049 0x57c04983ad0166 0x78446a803706fa))))) (q (q (q (q (w 0x44c08b87b900fa 0xcf407c8197173a 0x3e415340259066 0xe6c38082bc8167) (w 0x188c1d680ad0602 0xafc16487c50e6a 0x319c16a863f04e2 0x2eec418814f1282)) (q (w 0x5ac05f86010526 0xe4c07c81970d76 0x9405986790d1a 0x27dc26e83e10716) (w 0x149c00084c309c2 0x1554298854d0aa6 0x27b2012c8f50aae 0x277c61f415f8986))) (q (q (w 0x16742cd83eb0cde 0x180433d81e30bca 0x1fec1a9863f0fe6 0x149c26189ed0fd6) (w 0x1224240847d000a 0x14d42888b1f090a 0x6d41cf42a791ea 0x118426e438b8da6)) (q (w 0x1214380c76b073f 0xa9c3fe876b82be 0xa9e47a85110986 0x1444261876b14a1) (w 0xa9c34c802511ea 0xcf40ee42a7804a 0x1dae41988b1110e 0x130c1cfc39f163d)))) (q (q (q (w 0x1ec601288f50a22 0x1e72417cb9d104d 0x15bc09f8c1d00fe 0x5340a888210a0a) (w 0x149c000884d851e 0x24de2428c350202 0x1c43d7814d1701 0x77409e807d0106)) (q (w 0x3e44178937067a 0x11f40cb800109c2 0x1ec42428c350202 0x96153802511ea) (w 0xa9e33d81e30e75 0x50a3d8c1011869 0x23d2417c0890a0a 0x57c242893796be))) (q (q (w 0x25e42ff870092f3 0x130c3f2815f090a 0x57e01288f50a22 0x11e41bc83890b7d) (w 0x77441c43798da6 0x20fc0d780011036 0x207a1c4c8f50a62 0x16fe07b80f1022e)) (q (w 0x1c42df8b770289 0xe2407880f7103e 0x57c0d780011036 0x9447a8531107e) (w 0x130c0808c268713 0x23d429885350a22 0x206c18c88388b7f 0x14c441f81af0bff)))))) (q (q (q (q (q (w 0x57c2df800111ea 0x25fc6324701804a 0x114416e87c7014e 0xd4c24481bf1082) (w 0xf84424883f163e 0x3dc09b84dd103e 0x241c2df870101e2 0x14d441f81af0712)) (q (w 0x23d428884c30a62 0x57c00080251036 0x191c1cd80c08713 0x30616e88650782) (w 0x5cc1c082e50199 0x1146049816902de 0x11443e380c11091 0x45c40f807d08a3))) (q (q (w 0x155c2aa85270226 0x15340cb89f70e96 0x440d8537106a 0x20fc0af83891096) (w 0x138412e88f5004a 0x57c0cb80011036 0x331406645bf804a 0x24f40c081590732)) (q (w 0x212406087c7014e 0x3dc40f8071022e 0x1d2c2ab855501e2 0x20d40cb854d13ee) (w 0x212c000881b0a6e 0x23d4012815f0712 0x45c228881e8e03 0x155429381330226)))) (q (q (q (w 0x15344fb874b0aae 0x206c29b8835032e 0x57c1c4884b0002 0x20fc38085bf11ea) (w 0x2b40664451804a 0x5bc01b83810472 0x212406087c70126 0x130c03e84dd07c2)) (q (w 0x1d2c2ab85550a4e 0x20d40cb854d13ee 0x212c000881b0a6e 0x16fc47a815f0712) (w 0x8e6012883f0e02 0x9c22dfc0251091 0x6041d68381144a 0x16fc06087c7014e))) (q (q (w 0x53c0a68239103e 0x20d43808451051e 0x27dc29b874b032e 0x20fc2a685550aae) (w 0x440d88f50a4e 0x941c4884b02be 0x1b3c0d189608183 0x57c1c4884b0182)) (q (w 0x9601288f50a4e 0x23d429889790fe1 0x3c407b88048183 0x2c437b880482bf) (w 0x604517814d02b6 0x122c08083a902fa 0xcfc49b848509d2 0x65c00088270986))))) (q (q (q (q (w 0x30647a85310182 0x14c40608be110a9 0x2d62060c02511ea 0x844dd8ac7195e) (w 0xb8417d831309ba 0x27dc11cc70d0986 0x14442a6852f1932 0x232a1c4c02511ea)) (q (w 0xd8462844518fb6 0x15ec4dd82ff0622 0x9c2245c4dd07ca 0x5ac04b85bf829e) (w 0xe7a37bc38102de 0x8e43c3439f8a22 0x14441cf826d0f1a 0x3041c482398986))) (q (q (w 0xde2060c02511ea 0x1a8435e426d833a 0x1b2424e86230c7e 0x6d41d487fb0ae6) (w 0xe2629387e70da6 0x207436986b30ae1 0xe240d785270002 0x30447a802512f2)) (q (w 0x841a98a92873f 0xcfc49f84dd10be 0x154c0448505028a 0x213c19f837886a7) (w 0x404086835306f3 0x144458f848509d2 0x14d426182e10aa6 0x944bc8389035e)))) (q (q (q (w 0x2f841cf80c111ea 0x154c47a8239004a 0x1f9a012c0250182 0x122c49340c1887e) (w 0xf843f58cb1085a 0xf1c24e847f12b2 0x154c27085090ac2 0x14a426184e507ee)) (q (w 0x2bc43fd42398a5e 0x21c21985e50fe6 0x197c524435387c2 0xe341e986b71276) (w 0x14c43fe868d0da2 0xea40cd88f50a4e 0xe2664f80050fce 0x16b41f287590edd))) (q (q (w 0x18fc3f987f50c4a 0x10cc24e85e50bc6 0xf843f58087085e 0x319c30087c112b2) (w 0x19e43fd83930d76 0x14c429787fd0d1a 0x1f9447a85270a52 0x154c2708509000a)) (q (w 0xe2427283f7193e 0x1faa1cfc0250986 0x63424e87c10122 0x13642af855d07c2) (w 0x154c27085090986 0xd4c3f5409187ee 0x24fc35e8959076e 0x8e42ad818d0f82)))))))) (q (q (q (q (q (w 0xfdc1cf80910a62 0xe2446b810f09ca 0x13840028509193e 0x2462a980250986) (w 0x2e3c31186411061 0x243c30082bf0cae 0x1b441c68abb07a6 0x23d429385311066)) (q (w 0x440e83a90342 0x144c32a42398122 0x1e241a9c3950b0e 0x24fc35e84dd0042) (w 0x91c425838985f6 0x43408785370342 0x130c27088d70202 0x8e447a85310aa6))) (q (q (w 0x2ca11cc0250122 0x4341c440b38002 0x130c17088d70713 0x14c443080b3106a) (w 0x24447a80250a4e 0x29c41a940b38472 0x8e626e83130622 0x212c123c197048d)) (q (w 0xd4e08084e11066 0xeb43e280ad16ad 0x20c40a7827118ce 0x3e435d816b0526) (w 0x206c0cb86790726 0x154c123439f8d1a 0x210c468876e887f 0x16041f2880b1376)))) (q (q (q (w 0x54449e448b8986 0x12c425b80a70026 0x179463384310f8e 0x212424588410cee) (w 0x207c1f080711072 0x97407b80f109ba 0x130c272804307ee 0x1a34086852f0a52)) (q (w 0xd4c1cf843f032e 0x14c427081010aa6 0x235c00088f50a4e 0x122e04880250166) (w 0xd4c1cf843f1091 0x149c00085310aa6 0x9446b810111ea 0x14de27080910166))) (q (q (w 0x1622d6c197051d 0x1aea359c2070162 0x1acc1c082710526 0x1ace0a7814d103e) (w 0x12dc53e8013103d 0x237c15f814d02a2 0x1f1c42186450b5a 0x63423e88d1090e)) (q (w 0xe541e3876f152e 0x14bc02183f71376 0x20e404483e1032e 0x1394294810d09ba) (w 0xe7c270843f0986 0x149c298855306a6 0x446b810111ea 0x19dc35985ac878f))))) (q (q (w 0xf1c00c83e51082 0x2240cb868d07ee 0x130c27284dd1072 0xd4c1cf84e1087e) (w 0x23d429385310aa6 0xf1e00088d70202 0x1640c680a70f8d 0x207c24e82350ac2)) (q (w 0x3dc078842f0866 0x20e41e380890276 0x122c29b84dd07c2 0x13941fb84e1087e) (w 0x154c1a9839f0986 0x40447a85270a62 0x244059802511ae 0x918002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57180443811881),(2,756688307261988949),(3,17614299400529598587940015374877212676),(4,74357498236005667703169159),(5,8412530502476195242009),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1040433780048076967),(15,8043748802220925706372),(17,936845489248239752),(18,477438741481971797),(37,10805444672),(39,104464813129863),(43,9076870068535266394247),(71,468430992672219143),(72,3911178171319824588852),(81,10805051408),(82,68725181653069),(90,1013416031178530976),(94,563003286044188704),(95,9335079442970500661396),(96,684615317376630808),(98,563003285440045109),(109,7181320242),(110,508966138500735047),(114,4612194981816908029993),(119,14429888659),(130,2150185509078721687464053985058853),(154,4706016739187171406784139084095570),(164,135255903985854),(169,137453719216275),(175,1008890439170834528),(176,123708011618473),(187,3837233542096905895941),(199,8032114009533835648090066039087128),(201,8818579578717122928664),(222,73753035317191154398240964),(223,508963938873499696),(224,1153060607592603709),(225,15906668685),(234,10773132750418941878276),(235,10773348923201055662084),(236,10773348927599370608644),(238,68009493773195773224362132),(246,76473302878739515617616004),(247,218254736023556),(248,508942496181723153),(254,141300197097568),(256,563003284902903825),(258,10847144907794660253702),(264,4169432579004298559535),(265,279807396018245097444260397102),(272,47830433603591),(277,8523409190731656921241),(279,982955826990360416841556443142),(280,1652879341253935148),(281,1035941177416278159),(283,292768064666509353),(284,2515268882851404401241957576359942),(286,118761685827737),(289,1139544861244620861),(291,8265105214859281375382),(302,554661821920362761248994148500),(304,1153060607928901785),(306,37480611406061045989883948),(308,139104731537598),(310,123708011643049),(311,57181517570055),(312,12483674284),(319,1035947774888738918),(322,1153059506068365489),(325,604186074244249544311061151885),(326,752191854459879465),(327,8117288053045246214292),(329,1067474069577007252),(334,9076870067985376272585),(339,1040457421158785193),(341,109407246106646),(344,105014636109975),(345,113260906021007),(347,10256777048638680662034),(349,16040902799),(352,455616643811156761033868877916),(353,14610298719827592028177),(359,139103053611104),(361,15089616805076205092868),(368,47834259169287),(376,1319612968828518444),(378,65289336752464527927345286),(379,722988418740655753939327975428),(389,12081062043),(396,68009493705636830541693076),(397,468429893160902701),(398,846777897163456660),(403,1747442840008957956),(426,891803993201492068),(427,118761685328007),(428,9298023808193998979227),(429,1098984424098644121),(442,56631627014151),(443,1031430430090764457),(444,8301935646014243545152),(445,1139516820946231456),(446,12685058222),(447,139100905971886),(448,16980091054),(452,307037240478196668180616896518),(453,1013416031379955881),(458,224851335888900),(459,16510730427),(478,851216067862069280),(482,68725584339004),(485,1153058959534121150),(487,15053020599039514263630),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(499,141295566585920),(505,112163609419908),(506,125358017388676),(513,9445602263833815384224),(520,972895730904801415),(523,963883583378350214),(524,1035941177416278150),(526,8707894637619850805385),(530,436884902009765913),(533,309522188201296226113074610220),(540,981897982156111924),(541,16980385973),(546,1837526928123871308),(548,112709740839044),(549,64987179224159199817810068),(550,113809252466820),(552,58279955439641),(553,120406322233476),(554,563017030140862524),(555,224307217989731),(572,9445602263833815359648),(582,16779108527),(614,3837386693622905561120),(618,119861130453138),(634,118761685827734),(637,118210990121095),(645,58337607609948269775757472),(649,1837536825943236669),(650,22542136057863),(651,6376087637),(652,9445872482560236658841),(668,134702322122836),(680,1108003719927611415),(699,8302025743848535761056),(702,1182075624421513838254412732019336950382477316),(705,8043708269822064246824),(706,8389484636),(710,4161232934),(718,1062977070777794724),(721,34088216289321),(724,1112492474403037332),(725,563000534513369133),(732,17181425775),(734,68725584339012),(735,11678351515),(738,1071984270166769830),(759,3837138962656239214599),(764,8302025742748017164438),(765,1013431426019229760),(766,7231862348606625349765),(767,557127425243951018820816502824),(770,35737685041193),(774,1040449724912705683),(775,563009333223759925),(776,13429734148748914294828),(777,7121289988698641997972),(778,13429788191944442740780),(781,73752924623204367514050724),(783,5132068673496403010081378203238545),(784,138554371571884),(788,67623992074276),(789,1026940575633997924),(790,9445602264933595480217),(791,1648378493358686254),(795,131407076245678),(837,16912310364),(856,262460819671553603842240454660),(860,1153060608667254972),(862,491573),(865,1787976882365546500),(868,17181819070),(869,140754468790447),(876,213856219611140),(877,104464343285907),(878,216055242866692),(879,68725651152941),(880,9335097462319832473764),(881,1751958533056086060),(882,222652312633348),(883,3318039),(884,9076897086833690296498),(885,3984965149814021595204),(886,885524789128048197636),(888,3318025),(889,3350793),(890,14905446628855839596585),(891,9335043388883304874129),(892,557128634464950065476138074152),(893,981902380337037398),(894,1013420428889301125),(897,8560329705973257404550),(898,3186971),(899,7305658333200229924999),(900,53332421550148),(901,3318043),(904,22541666271239),(906,13429788191944442880044),(907,3318049),(908,3350817),(910,3252517),(912,3350821),(913,3186983),(916,3350823),(917,1769972931565568044),(918,1751958535203831884),(919,1783483730447679532),(920,1769972933713313868),(921,1819512527466643500),(922,1842030525603495980),(924,9298285040065083605182),(925,9003051565391419875492),(926,486445941273698340),(927,3837377657284981891077),(929,3219773),(931,47831507476485),(932,8117378124486091210804),(933,3350845),(934,14905446628856040955950),(935,8301940157860812103828),(936,225202523840102409),(937,37782953708079374922121269),(938,42041906573259561063771072320957325336),(939,14610384314611744284750),(941,3252549),(942,468430992873914404),(943,3318085),(944,50583642480708),(946,3252551),(947,3318087),(949,623976489596816456221541007400),(950,1824016129241759820),(951,1783483732595425356),(952,218259904036963),(953,10773389486384832880644),(954,564567155771016743521914978452),(956,864788446912544809),(957,855786744276238478),(958,981897982156210240),(959,2990417),(960,9335151509363248971948),(961,47834259144711),(962,76169742915970285777748092),(964,3689731665791421562884),(965,17181819073),(967,3187039),(968,3910998008641085620268),(969,16913375373),(970,139103590424749),(971,3557105669),(972,33539064479766),(973,80273342496875),(974,756685010740740136),(976,1026900988382969956),(977,140749032390806),(978,137454457462977),(979,47833453633555),(982,140749233717398),(983,109960961769604),(984,83018967064646),(986,80273342496852),(987,864771401797632064),(988,1134987379439861884),(989,80273342496880),(990,963850593599782998),(991,1035908187637710950),(993,56631627399206),(997,486445941139087401),(1008,60480052568102),(1012,684627416702812184),(1020,1564844),(1023,1837528577726980174),(1024,8449455565305607004329),(1025,1031423831812808851),(1026,1008886589873487968),(1027,59380540940324),(1028,68726255427661),(1030,37480722248671019093557292),(1031,1153060608264560846),(1032,563012082607079492),(1033,563012080190726176),(1034,62871226962398830050476096),(1035,9445872482560639410321),(1036,67707741933638031909240980),(1039,810728206269186100),(1047,68009493773195772754575508),(1051,32038748067792590246821892),(1059,4612235519711112863829),(1062,557139514797326597138710429736),(1070,68726724984891),(1073,563007134804648013),(1075,125356406022196),(1076,125357748265065),(1077,138553766936681),(1078,15301681236),(1079,15435898981),(1080,4169432557562009690129),(1081,1153039715060351136),(1082,7564070390513779482760),(1089,495455339820154960),(1097,3837386664484639416356),(1104,123317111758947155528237120),(1110,4169432579004164341805),(1115,3689691126247949672454),(1119,3911160151423622258710),(1123,37935298846725),(1127,1139536612759609512),(1129,101167217877125),(1130,846777897163497605),(1131,51682885672982),(1132,436884902143926289),(1133,563009333223923780),(1134,12953575596),(1135,69823140833611887920095368),(1136,1139534415548293293),(1137,118761685926086),(1138,468430990793293846),(1139,31434469602905265033912328),(1140,131401304367238),(1141,6789122479188201242757),(1142,5838733337),(1143,17181819091),(1144,51682885484569),(1145,4161183766),(1146,6174728277),(1147,118761685926038),(1148,118761685926041),(1149,846776246486589580),(1150,84122774044756),(1151,1013428127551529110),(1152,563009883046584356),(1153,105561505751093),(1154,8302007711854148894856),(1156,7969862735735947444360),(1157,495453140528439366),(1158,534845713204365852970920181800),(1159,1139544860908855484),(1160,3911137635074820390988),(1161,1139544861244620988),(1162,139102986444981),(1163,1013430876934512800),(1164,123709823844545),(1165,118761685852295),(1166,119307280056404),(1167,508967237945262128),(1168,119307280056406),(1169,58830852235332),(1170,140754267586753),(1172,74357498236005668642955430),(1173,563007134804615245),(1174,833265441161150488),(1175,14905446628856175214636),(1176,1153060609204256956),(1177,4612194985665400447056),(1178,130305551278212),(1180,3172948079714691497988),(1181,106115355779241),(1183,434212),(1184,42041906573270440252408935167459459104),(1185,32039854985043497118449708),(1186,1098981675520925843),(1187,968384434159108228),(1188,6936804533563641110676),(1189,1153027619828400281),(1190,123708011364494),(1191,68726724976693),(1192,508942496182009901),(1193,84122639433780),(1194,8560262140434176327816),(1195,105015844151461),(1196,5839167556),(1197,125354526973976),(1198,6641553030194527731764),(1199,725163659089313856),(1201,139104597278913),(1202,1139531666702352538),(1203,126459138875433),(1204,5704810547),(1205,1153045214162190489),(1206,4612172464368527310884),(1207,120407261888654),(1208,84122774044758),(1209,9445872482560236716185),(1210,127007486173270),(1211,64987179116064012466552977),(1213,508942496047562769),(1214,15089936610131060293671),(1216,9224322400842373619866),(1217,1652879343401680972),(1218,2292187139941694766760776815820844),(1219,140754468913390),(1220,32039670540121858879045636),(1221,140750441906352),(1222,76171329691790631067287748),(1223,4026966052),(1224,139102650957888),(1225,37783101313563761207377956),(1226,16980336855),(1227,1130538760830238870),(1228,76473561146694288360972484),(1229,9335097462319832735908),(1230,76473634987712128386293907),(1231,4161183782),(1233,604186074354943536038968729682),(1234,8302025743298780012704),(1235,123315045795675641727402016),(1236,6644473924),(1237,76473634987712128990462130),(1238,990860094923604020),(1239,16845750444),(1240,562985691106377760),(1241,563017031214440493),(1242,15101075640),(1243,508960090515251217),(1244,114905475416096),(1245,218254266122244),(1246,6174711859),(1247,50583239565348),(1248,104466155307158),(1249,3910998008640750075948),(1250,125357748363373),(1251,184665178586136593),(1252,68725651284021),(1253,563017029805252677),(1254,32038895677780574549164076),(1255,990895284665188492),(1256,7084360464604760604712),(1257,495453140528119846),(1258,68726725247061),(1259,554002134774620228),(1260,106115557138606),(1261,864795044452089920),(1262,563003285440069692),(1263,14765744338),(1264,76473634987712128721838227),(1265,7379454324941129851014),(1266,8707709976289488437393),(1267,900799097895395409),(1268,8117414157133011886213),(1269,7121298997547969544253),(1270,47834259308569),(1271,6778429481),(1272,135255903920318),(1273,75566940623001157109170323),(1274,7895855029175781105673),(1275,15053020599040051159118),(1276,53332488609824),(1277,7121298999747529801873),(1278,1013422079700615318),(1280,12818104342),(1281,3557081110),(1282,5570347030),(1283,47833453740054),(1284,7674638263316085088398),(1285,68725651243061),(1286,436899746759057433),(1287,981897982156251301),(1288,936832844864536709),(1289,6789122479188067024919),(1290,990912327162527892),(1291,563017031214735452),(1292,563017031214342189),(1293,292766963879641105),(1294,508960089911697440),(1295,495453140528291910),(1296,55529699713069),(1297,37782916774043436552929324),(1298,8117414164280642797713),(1299,8523413684433733386406),(1300,1108005919353659590),(1301,77379554359467530802897044),(1303,12953559214),(1304,9003074083391569952837),(1305,8744783632612264771732),(1306,37480611392548597437677612),(1309,1153045214363582624),(1310,7969898764533436194949),(1311,563017031214735420),(1312,140754267586671),(1313,7969822190145161576581),(1314,846777897163456665),(1315,9076843046387409543207),(1316,1126004373065261234),(1317,846777897163235461),(1318,9224480049370058178727),(1319,990895284665188500),(1320,684615319524114456),(1321,9076843046387410083975),(1322,9445804949457486725286),(1323,1022420481855627428),(1324,68726725247027),(1325,1022418282630906004),(1326,7932928701997742456968),(1327,15301681193),(1328,7674750854956036792455),(1329,1031425481885761669),(1331,70126220906302428157116551),(1332,137455463809135),(1333,137455463161919),(1334,79169199677481),(1335,8117414159882596286597),(1336,55528894382085),(1337,684626311486185496),(1338,1071970524258156689),(1339,32040260876468462655946756),(1340,79170474745897),(1341,6494006103054195196039),(1343,46733808074805),(1344,864770297587703849),(1345,32040223973969267557703684),(1346,37783101318059662709923844),(1347,13422633001),(1348,140753998561452),(1349,140754468913342),(1350,1076422440597127216),(1351,9445840982105078423750),(1352,106115355779217),(1353,3689691126247949647876),(1354,508942496047636512),(1355,15053052129185513554001),(1357,815233455163998292),(1358,4169459613798752714829),(1359,3837386691975785865248),(1360,139104731644129),(1361,137451571470517),(1362,4094124070),(1363,968378384227901575),(1364,31434395815928970195705864),(1365,6494033124651959386247),(1366,1842020078028251140),(1367,906206264896267624863181963310),(1368,62129588469808),(1369,5838675976),(1370,508965588744806441),(1372,3910998008641286946860),(1375,2147688467),(1376,9076870059187202670742),(1377,4612194982366664065072),(1378,855771900198133895),(1379,5838979091),(1380,4160954387),(1381,9335097462319832539309),(1382,87046201075368371167633417),(1383,50583239434245),(1384,1126035160666005694),(1385,6174761045),(1386,58035376132517817715196052),(1387,563003285440167968),(1389,130307430523052),(1390,75566940379744647105871920),(1391,47833453936665),(1392,16980304065),(1393,1013430876397641888),(1395,468430992672604201),(1396,68725651447868),(1397,77380587633871627382005948),(1398,972895731106570441),(1399,9261364504478491115668),(1401,7674638256168252801157),(1402,68725651284027),(1403,1108003719926571031),(1404,74357498235999620187865238),(1405,27490542338055),(1406,7674750854956036792453),(1407,16912310332),(1408,139104731275454),(1409,1067415241476603984),(1410,14831755346),(1412,14160724053),(1413,37783101295547713162223684),(1414,62129588469840),(1415,9002857884217955917977),(1417,14314961665113761153068),(1418,137454927143102),(1419,119860593524848),(1420,37480832969669508069965873),(1421,68726725247067),(1422,37783101295547713162223652),(1423,3911142141423495266380),(1424,986391683225780364),(1425,4169450606598088564777),(1426,1040450275608436886),(1427,8255144021),(1428,563012082607071317),(1429,66800715545551981398753420),(1430,70126110225834137407783044),(1431,74357498236005667501834374),(1432,22542136057861),(1433,8560262142083443769477),(1434,70126110225837986101665990),(1435,3288719382),(1436,97927603561242183510564868),(1437,12818202662),(1438,4169432590551519699012),(1439,486445941273698372),(1440,8117490733721517818004),(1441,68726725025851),(1442,1153058960070983886),(1443,120410953269398),(1445,7969916788280344584325),(1446,1040450275608019076),(1447,6493974569610130817159),(1448,3911142141423495249991),(1449,756673463385301032),(1450,292768063793922070),(1452,391858250913628179),(1453,1643868844672458756),(1454,33853944789819434383802372),(1456,56629211316271),(1457,56628204453895),(1458,2150190451166439119284305637031940),(1459,807170154911494033511581073447),(1460,13221158997),(1461,5838782483),(1462,292766964148019217),(1463,262474118076930293647676858374),(1464,495453140528185385),(1465,2662693),(1466,55531511914501),(1467,1013429225250824244),(1468,609123927916993239555825434662),(1469,563017030878896181),(1471,9445746394416597770400),(1473,60754721230774898969837608),(1474,65289410679069454651039877),(1475,619044377583625478490983645330),(1476,1108009217821393049),(1478,125355600715816),(1480,4169450606599229276177),(1481,7785431306752970793092),(1482,508960090381090833),(1483,972878684850626695),(1484,1076457629264707728),(1485,8560194582591138570249),(1487,76473782561666368001245357),(1489,756688860038086696),(1490,6789122479188201316485),(1491,815243901531111464),(1492,4612194982366798454852),(1493,7121298999747664085137),(1494,6087988553658181394524),(1495,508966138433806372),(1496,563000535318634528),(1498,53330676228118),(1500,1044962122311262409),(1502,53881573187643),(1503,8781695141208057897161),(1504,51682885648403),(1505,65289927187903518518485139),(1506,51682885287961),(1507,139103724904623),(1508,15302459497),(1509,139104597319868),(1511,1152978686124277801),(1512,7969898747490334834833),(1514,68726725238869),(1516,9445602261634255159359),(1517,1153045214162190481),(1518,1108004270019068039),(1519,130307430326444),(1520,8389140533),(1521,1108003719927611527),(1522,8254898198),(1523,67076786634805),(1524,8560329707622726180999),(1525,138003206561927),(1527,123709488177287),(1528,1013428127148482695),(1529,8302025743848334500000),(1530,22542136057873),(1531,1044962120431952038),(1532,9003056070092773687460),(1533,140751515803838),(1534,1139544861982818492),(1535,65289669010057028514816133),(1536,123709823844560),(1537,123709555343565),(1538,138554371571901),(1539,1108005919353659527),(1540,4169459613797343305769),(1541,562985691106394148),(1542,77380587633871626241040558),(1543,1062977070777794597),(1544,65289410570967669760229511),(1545,10133848102),(1546,1108005919353659542),(1547,752158315597078536),(1548,508960088569397265),(1549,65289410679057909309161607),(1550,1013429776953188487),(1551,1013429776952729733),(1552,1648379043718479911),(1553,118761685434515),(1554,1126035162276544687),(1556,5922733506630612869701197491388420),(1557,65289669010057028514750597),(1558,9297848146914723266684),(1559,119860593524820),(1560,84122639843412),(1561,109957673000977),(1562,47834460635158),(1563,1071984270166999238),(1564,137455464202433),(1565,604186074354943536044875022504),(1566,123709488111800),(1567,981897982155882520),(1568,139103322136766),(1571,120411020517574),(1573,30829305680793252013326340),(1575,118211594469526),(1579,9445746396615621025952),(1582,1130538760897486998),(1583,1040451924943102153),(1584,4612194982366664163364),(1585,9002961468658854166676),(1587,626473226744648405331644784657),(1588,68725987008597),(1589,3763487110841554223108),(1590,6678482547142590365841),(1591,828746454143238280),(1593,4027015221),(1596,8302025743848065728657),(1597,32038674249289996760563716),(1598,1475820599486753849348),(1599,1008926177124515936),(1600,30224768984008543076139012),(1601,32039854985043494433767428),(1603,262460819450183666109136388100),(1604,495453140527923222),(1607,55528894382121),(1608,7969961801733610045575),(1609,65289927286993155009855620),(1610,65289410719601851297374341),(1611,8560329705974398263431),(1612,14610298741271156154444),(1613,508942496182009897),(1614,47832916992025),(1615,51682885672985),(1616,109414158901383),(1617,2292174757820739162945698367127596),(1618,9076870067985174806567),(1619,68725986992210),(1624,32040297760945562395926534),(1626,468430989316923400),(1627,56629010014249),(1628,7969822190145161552008),(1630,1108020212937572502),(1637,391851653038546966),(1638,37783101295547713161920529),(1639,563012080190865453),(1642,8389091381),(1644,508967238012370989),(1651,140754267521239),(1657,15089914069593136472110),(1658,309517049676330112222369390638),(1661,436884902143983641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2060716 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235c02185310711 0x23d404884c309ca 0x7142c74091804a 0x8d60a6828e8167) (w 0x1fa21a9c4871265 0xd4a1c4c0f501fa 0xf944dd875708fe 0x112403a843086a7)) (q (w 0x5a4310814d08d6 0x17942ce87930526 0x1d460e8430873f 0xe7c337838913be) (w 0x19ec0f180190b3e 0x1fac3f987890bca 0x1fec26e83e106a6 0x1a6447a8527033a))) (q (q (w 0x43c08687e5000a 0x24464f87f111ae 0x9426184e507ee 0x2440128c9f14a2) (w 0x13841238826800b 0x407c86f8848f 0x8d43d74389832e 0x4f4038807d105e)) (q (w 0xe2407c85270202 0x21321c4c1970202 0x65c1c4833d01f2 0x235c0808001048e) (w 0x207a1c4c8f50a4e 0xa3c03e8071029a 0x1414482428f827a 0x3dc40f80711072)))) (q (q (q (w 0xa3e0d7828f01e2 0xe7e0d780010bfd 0x10cc1a985e51081 0x13741f088391092) (w 0xa3c1cf81370276 0xe2440d883f021a 0xfdc02188f50a4e 0x130c46b810109ca)) (q (w 0x40412341378002 0x1daa123c00111ae 0xa3e07c81a30002 0x1b3c47081a30f45) (w 0x91c46b8101051e 0x940488005026e 0x149c3a488f50a4e 0x94002813711ea))) (q (q (w 0x843c440058122 0x19542c3857c826f 0x1394010869f0a5a 0x24fc18884db09ba) (w 0xd9c0e8830e848f 0x53c49d83d2851f 0x6bc1bc4353945e 0x130c17d824686f3)) (q (w 0x2460028091004a 0x8413d82391901 0x24fc18884db09ba 0xbec17088d7021a) (w 0x9400084c30122 0x4c2c14005800a 0x24605680ce804b 0xefa11cc6270c89))))) (q (q (q (q (w 0x9c2123c39d0592 0x8121c4c381149e 0x53c285439f8542 0x28221fc16b078f) (w 0x59c1e6847705de 0x2861e388dd087e 0x9521e3c35d04e1 0x78c1bb85e51276)) (q (w 0x1c408b813c86ef 0x8d60898234887f 0xc9223bc5051821 0x78c5fc448786fa) (w 0x142e13e830e8917 0x75a29bc1af0631 0x3e43a7457d84f6 0x153c3c787768b07))) (q (q (w 0x18fc16e85550956 0x11042f888c51562 0x23d42f98443087a 0x14da221c005087b) (w 0x1a8c29888ab01f2 0x231229bc5f70be2 0xe2c455454f9562 0x17dc2f886a30a62)) (q (w 0xe2c58289ac8717 0x20b4261844310b6 0xe2e00288450002 0xe2c19c843d10b5) (w 0x14000882d108a 0x22d433c848a8717 0x178c29b83e51192 0xf8445e888118d6)))) (q (q (q (w 0xcb427284dd0b62 0x404086810f0caa 0x11042fb84c311ae 0x327c3fb85f50be6) (w 0x1441688450716 0x130c5f340018002 0x400285f50bee 0x161f084308003)) (q (w 0x16741c5c793006d 0x110e15d817e887b 0x1b82245c09b02cd 0x2524050453783be) (w 0x2a8a2d6c38511aa 0x15ca2ffc271135e 0x1b455546b388d6 0x1c061c98a448df3))) (q (q (w 0x9c2386c61904e1 0xdfc4008a570dc2 0x179412882550552 0x285a370c1e30112) (w 0xdf418e474993ae 0xcc49a474f81f2 0x9c2019c59f0b36 0xc8418e830503b6)) (q (w 0xbac37c475786fa 0x189c0ff85b08df3 0x14f42a180148eb3 0x1e1e1c688348ed7) (w 0x1e3651e8cb9103d 0x1e3e32384830c81 0x1b323edc01d09b9 0xfcc4c6480b8c6a)))))) (q (q (q (q (q (w 0x213615c8380905f 0x2196318867f1541 0x232e29d85410871 0x1b32468c1171859) (w 0x167246ac1810576 0x23862f281e507de 0xe2e0f283ef0716 0x852482c02114fd)) (q (w 0x7cc19a49078552 0x24ce15f8644924f 0x24d629a852d1285 0x2ae249bc58709b9) (w 0x252619a893d8542 0x2e524b0c7170e65 0xeac4e049798312 0x25ee0c3897a92ff))) (q (q (w 0x11e21a9c35302fd 0xf524d0c1ad145e 0x26864d083a705c6 0x26824d6c69f09b5) (w 0x9ec55c49a1835a 0xff41fc8c829383 0x275e254864487fb 0xc4c3c4802109b9)) (q (w 0x28b62f28be893ff 0x14a40a587050e35 0x3841b3836103ae 0xc4c26d8003021a) (w 0x130c17d89ff0622 0xc4c1b381d68e0b 0xbc40eb4a378622 0xe6c1ce8c7a9473)))) (q (q (q (w 0x293e16e8b90948b 0x244a497c39b125d 0x5ba489c5450702 0x4dc18a4a5186be) (w 0x9ec132413794fe 0xaec171835294af 0x1b240cd838d07a6 0xd4e1d48b010cfe)) (q (w 0x29960e283e10e75 0xc2e185814d170d 0x11e253ec10b1769 0x6244e344798336) (w 0x2a6654883d2938f 0x2372551c18917e9 0x25cc49883d1050e 0x9c24b9c38d035a))) (q (q (w 0x6144764aab9492 0x32741af839907a2 0x5ba558c2fb0622 0x167c2cc802d0d5a) (w 0xb633b83ef01ee 0x19dc2cc81ed0b3d 0xfbc0f5859e83db 0x2aee02985c2956f)) (q (w 0x1e563ca88dd1515 0x19fc3fd85d70fe6 0x2e3255ec0010fea 0x2a1c4104a5f94be) (w 0x2b6633f8794950f 0x175c4534ae594be 0xcfc28c4af1915e 0x2c1e31985c08a33))))) (q (q (q (q (w 0x2302572c51915c9 0xcfc4d04b118bba 0x2af45728b111056 0x17743fd49a18002) (w 0x177440d4abd8fc6 0x2c444154ae59092 0xfbc0f2873a9623 0x268636889a09693)) (q (w 0xf9c3fd85191061 0x1a6400085d50ba2 0x2b6445c45199342 0x17742ed82171622) (w 0x1eba4d0c0010baa 0x2b6600a800f0026 0x15f649f857d0d79 0x2d5e49f858912b1))) (q (q (w 0x17dc2fa8be71089 0x2ac22fbc4c308a2 0x2684090881b068a 0x245228cc3530a32) (w 0x146628c84c3160a 0x268645c85d11165 0x217a28cc6d10a31 0x2d5c0004ab18bba)) (q (w 0x2564532893e960b 0x9c400b8b0694cb 0xfac4cc4b078cfe 0x19d4269877d1333) (w 0x14dc5dc8b070612 0x19fc2bf8b490f6e 0x215c42c8677145a 0x1a3442f85d70ba2)))) (q (q (q (w 0x1724558881d109e 0x1ada269c5190002 0x173c39e45198a7e 0x30ec141859a8b9f) (w 0x1a3c29f86ba8e7b 0x2d5e25880ce9563 0x35c06782ad05e5 0x1a46348870c96bf)) (q (w 0x1ae217ec2fd1285 0x1a461c086b70d22 0xe04138861d0d71 0x146e28d814a8e1b) (w 0x2612348c5450d21 0x26423d49858c4a 0x185c1f58547096e 0xc3e0e3830e96fb))) (q (q (w 0x13524f4c0f713d1 0x2f2a076c0ed0a46 0x13fc62f44d58cee 0xa76341829c8a47) (w 0x2492289c69f0a25 0x177455a49258da6 0x160e19e8582956b 0x32d255bc67b156d)) (q (w 0x1a0c57c4b818baa 0x2d661818b5895f3 0x17fa1bbc33906ed 0xcf437045ff86fa) (w 0xe2e040838a8dc3 0x28aa348c6770d21 0xce42d64a2b8da6 0x25ce36889728b5b))))))) (q (q (q (q (q (q (w 0xd4a109c5f10425 0x17cc4c243538da2 0xd4e1a988ce930b 0x4d2050c19b0141) (w 0xe4c4a241338266 0xfc45b41358cf2 0x233e2658b58916f 0x8aa37cc1990df1)) (q (w 0x3c411a422b8a02 0x16b60cd85ac846b 0x3032160c5d70581 0x16a24a2ca8b178e) (w 0xc2a5acc39301f2 0x12bc007430b82a2 0x2bac4984b87896a 0x2bae3188a749263))) (q (q (w 0x88a5c5c27b1469 0x8c43174b8d8ba6 0x19c41828b068463 0xe4c3808b0f03b6) (w 0x5440be4b0f8cf2 0x2e760e58312971f 0x202a5d0c1870251 0x1dc09f480b875a)) (q (w 0x2d5e0578b569767 0x17344154bb7812e 0x20c24b3c9671052 0x22ba5ddc5d10baa) (w 0x2f364138bc78bba 0xd04565848d0bfd 0x2eec588857f075e 0x434685c914be)))) (q (q (q (w 0x17744624bd389a6 0x1ab44d14bd7905a 0x2a22356c6770a4e 0x2eec588867f0d96) (w 0x2da40f649a38002 0x18644d186af005a 0x2af40cb8a870b92 0x2eec588857f14fa)) (q (w 0xb600084d314be 0x30ec50782891561 0x266401685990b36 0x15fc2e48bb90cee) (w 0x2a1c52f8bbb1622 0x1b2c489402d8002 0x2eec5888a5f0cee 0xb45e686cf0002))) (q (q (w 0x10341ed402d8002 0x4d42ff8633186e 0x15fc55b8acb17a6 0x2c442e48a8714be) (w 0xb6000802d1776 0x1d5a0f6c51317cd 0x3c1ef428981f2 0x134a357c013002a)) (q (w 0x1d5e000895b14fa 0x1ada489c86f1341 0x17da4d0c6690cb6 0x1d5c578895b0876) (w 0xb84382443b8002 0xaaa382c4c3160a 0xf844ff8433021a 0x130c4ac8b0505c2))))) (q (q (q (q (w 0x141417d80010b92 0x85c433870515e2 0x10ec0168bc90112 0x2c3a155c4d30002) (w 0xaac19e89130b92 0xaae000802d0876 0x10ee42485d11085 0x1c1645485d1115d)) (q (w 0x523abc3e90ec1 0x28b440f830913e6 0x2c1c5a489991772 0x19dc41c868d0cfe) (w 0xaac016857f0a6e 0xb453280010b92 0x24ba4d1c2ab0cee 0x118456383e90ebe))) (q (q (w 0x136c4ff802106ce 0xb844ac893f0d7a 0x10ec26182fb01b6 0xaac2c080011346) (w 0x2da415344d389a6 0xb415584d31347 0x114437087fa93e7 0xaac01688c5110a)) (q (w 0x1b843fa4a2d89a6 0x174445e887f08a2 0xb415584d3145a 0x21fa016c00113e6) (w 0x20da155c8850ba2 0x134e510831503a6 0x33a2edc5db0f95 0x5ce0a88173183e)))) (q (q (q (w 0x1f3a370c0af0301 0x6740b947cb98ce 0x1d3426941738126 0x27ce00e859089a7) (w 0x1a3433f86cf1289 0x132c06d872a928b 0xd2c1028c4b0e4a 0xa8400d822104f6)) (q (w 0x327419a8ab30d7a 0x36e08582fb127e 0x42c17d893f0ea2 0x884016883a8443) (w 0xf02110c5a51566 0x1c961b3831504ea 0x43c19a804509d5 0xb411087ec8ea3))) (q (q (w 0x28b60c583ba8443 0xbec0e681c7000d 0x299625c8c2e800f 0xb9405683ad0579) (w 0x66437b86330412 0x292430e82709563 0xbc01580ce9597 0x132626484e6960b)) (q (w 0x1bda587c4cb1781 0xb743e246f78332 0x29c0674bc185b2 0x119c2488012979b) (w 0x43e0878afa97a7 0x64221fc33f087d 0x180451847198e32 0x2bee0fd83349463)))))) (q (q (q (q (q (w 0x2fb60858be985f6 0x30324e3c10b138d 0x170a5fcc68d075a 0xe9c3644c11924e) (w 0x7ec0858cca984f 0x309e31a8c26985b 0x1f8261dc4af0ad9 0x18b210cc5cf0432)) (q (w 0xe4c3c3462d8752 0x1f8630085988f0f 0x24ba621c01b03b1 0x31161e083bb05aa) (w 0x66457e8a610f39 0x3126035813c94c3 0x2312625c0631559 0x132c2744ab5956a))) (q (q (w 0x92556caad072a 0x1662626c4b70962 0x7cc5004c518bbe 0x314e15f83c09403) (w 0x220a361c10d0d85 0x1e2a441c5f10be6 0x138c6084c558da2 0x19a42e344e387ee)) (q (w 0x1db43a68c449823 0x1c9e3b3872698b3 0x316e03a80810f75 0x27ce09581d313e5) (w 0x164e00d801d0b25 0x317e3fa85d10ff5 0x319642c85cd10ad 0x31ae42f85d110b1)))) (q (q (q (w 0x31c642f85d710ad 0x2fe63678bf91881 0x2cba620c1b318f1 0x27ea63ac6670ce2) (w 0xc6c51a4c7785de 0x19942f1800898f3 0x11c435d46658cde 0x1cde371873698f7)) (q (w 0x170a640c4ff09e5 0x16ba641c4090bc6 0x19742794c858baa 0x323600d82229917) (w 0x2dea643c1f5190d 0x17643204ca98c02 0x199c5244cab8c06 0x198c4c64cad8cc2))) (q (q (w 0x1b3c4074caf8cae 0x14ec0ce8570901f 0x2fe632e8bf89967 0x1a3c29d81510a4a) (w 0x32ee32b8924996b 0x303265fc6811249 0xbfc09b4cc18cba 0xb441e41378ca6)) (q (w 0xb43da42ff9076 0x13fc20284f29987 0x331e27f8b7e998b 0x332637d802d185d) (w 0x1a0c279866f0b8d 0x33463408aa09997 0x334e24780130831 0x335e1ed83dd09e5))))) (q (q (q (q (w 0x3202645c6571915 0x1a0c2794c818d02 0x17942ce4cdb89fe 0x18c42078c3699bb) (w 0x2ec457a872e99bf 0x9a6340826899c3 0x494095803b14ed 0xac1274ce396ea)) (q (w 0x20e2672c1e50b3e 0xc3a674c7c7010a 0x744c4430f86da 0x4ac26f84db0076) (w 0xfc2d94ceb824a 0xdd61ba8129007a 0x33b6333867309e5 0x10ae354842b0d45))) (q (q (w 0x33be54383eb14bd 0x33c6428800110a5 0x33de39a87a90c29 0x18fa54ec4a31539) (w 0x28bc1e84cf9930a 0x32a42ce4cfd836a 0xc5418881c50c9a 0xb44454ca986d2)) (q (w 0x34061b483b899ff 0x1ed2681c5010ae9 0xb646554d058002 0x342630b85a09a0f) (w 0x28ca5f9c54317e5 0x28ce2a386bb0c2e 0x1a0424b84991581 0x136a685c1811583)))) (q (q (q (w 0x123c20c4d0d898e 0x340e3698d029a1f 0x16c2102c03d0409 0x14ac58d4b6796ce) (w 0x193434f83109637 0x344e29889d49a23 0x336a68ac1a90ae9 0x61c5fa4cdb8812)) (q (w 0x1e4c52886a497eb 0x140411e4d178c02 0x238c27f87ae9a33 0x34761ee83db1a37) (w 0x1a041ee83db09f9 0x31fc0c58c3f12e2 0x112422684531a3a 0x346c63f4d1f89c2))) (q (q (w 0x1fa42a881249a37 0xf6c56c84f30a06 0x113468f868107ba 0x1a8a2a8c4530892) (w 0x170c3df47e98c12 0xf6c1ef85c90ba2 0x1dbc3b28b668f7f 0x175c4c6862a8ecb)) (q (w 0x19ec3154d1f8b92 0x492690c5d71a3e 0x16ac4a44d238202 0xbec692c6bd11e6) (w 0x131c02e8a929a4f 0x137c3ce860900c6 0x17944ea812709b6 0x349c40f867b131a)))))))) (q (q (q (q (q (q (q (w 0x1e6c1ef85310a1a 0x160408084f307b2 0x2b843dc81210aa6 0x114c22685510efa) (w 0xf741ed84fd0892 0x30fa3cdc7b50d02 0x1134270879b12e2 0xf6c27e844908a6)) (q (w 0x112468d868107ba 0xf741ed8453089a 0x180c68987b48f37 0x347463f8ae10f72) (w 0x114c22685510efa 0x1e6e3cd87a10892 0x176a61fc09702cd 0x15344a14c7f8c06))) (q (q (w 0x18a268dc5330a56 0x18a650c836d03a2 0xbec3c18b6b13fd 0x32bc00087bf03e6) (w 0x1ed426183d90c56 0x114c3cd8cc90df6 0x347a3dfc44d0892 0xf641ef80010cfa)) (q (w 0x1e6c66487b50df6 0x1604226844908a6 0x233ec30d0f7e 0x1e6c37d867d0b92) (w 0x1ed4224844d08a6 0x330c6908d048cfb 0x1e6c37d83d907be 0x207c224844d08a6)))) (q (q (q (w 0x18842d043d98cfa 0xa7c1db842a87bf 0x1a7431f86470dbe 0x10ae0dc8916853f) (w 0x2632226c6cf1965 0x31ea0dec42d037a 0x114e32d866908de 0x19f607980fb0f79)) (q (w 0x1a76038807d0f79 0x286a36fc06f1799 0xe6c68d479b831a 0xeec2b185610536) (w 0x14cc2b147b58782 0x35c24980cc8f7f 0x2e3248bc1b10927 0xb646804a1985b2))) (q (q (w 0x25264a488f29437 0x13d25c6c64d147d 0x2aec5974bcd892a 0x112e19e844a9577) (w 0x31ee14082790781 0x38e07180e702cd 0xb7e16f839b0e6d 0x8d239bc2fb1815)) (q (w 0xd640b74235832e 0x304c09f416982d2 0x158a1acc05b0436 0x13e2661c531014a) (w 0x33a43f24d01822a 0x3a682c18d0316 0x5a00fc01f080a 0x14dc641881f13c2))))) (q (q (q (q (w 0x15fc5a48c970d06 0x219c572843b0cee 0x291c27540178b92 0x10e2275c10b178a) (w 0x4fa29bc4b90966 0x5c42ba486781ee 0x287454f876493c3 0x47c08e8cd68ecb)) (q (w 0x14c441d4a47969a 0x325e1ab83dc9907 0x1b9266bc301190d 0x127c4884d1b8042) (w 0x311c60384189a3f 0x20f4000883a9a43 0x20e2694c5011a4f 0xe6460c87c70962))) (q (q (w 0x1b443668849106a 0x1a0424889870d1a 0x334441f4d2b85fe 0x34ae17f84911a56) (w 0x10e2696cae11069 0x34ae69584690a7e 0x26e641f85271371 0x136c1278653124d)) (q (w 0x38c0b380ff0062 0x31c0568101145e 0xea40bf817d0186 0x62c41a85c905de) (w 0x6143f281890f8e 0x11a42a485211372 0x20fc69585271076 0x102421d40c395ca)))) (q (q (q (w 0x30c41c8503188e 0x30e69584690a92 0x149c06188f51079 0x14f421c40c39076) (w 0x30c23480c7895e 0x148c21c40c39072 0x238442040e3895e 0x18fc1a286010c06)) (q (w 0x28bc31180c9079a 0xea424686cd02fe 0x47c1ec81b1093a 0x148428f884b023a) (w 0x1474279850309fa 0x113c25f86830812 0x20f40718d2b0a92 0x30c424883b0002))) (q (q (w 0x158c0c5883508d2 0x147427985030fca 0x38c204883f0a92 0x20ec000883d0d06) (w 0x34ac2348527093a 0x113c2a440c98186 0x131c64383348a93 0x32441c49278ca6)) (q (w 0x26e650688348193 0x147408c850311ed 0x140c11e8469003e 0x110e22186cc8a3b) (w 0x147c29086810752 0x6143e384b10872 0x12742b189b912f2 0x14743f284690a4e)))))) (q (q (q (q (q (w 0x20fa064c0c91092 0x20e423480c9018e 0x32647788e2818f 0x30e06180c71a4d) (w 0x31e248848f0191 0x207a047c08f16c5 0x5c17f40c9823a 0x193c2bc86ac802f)) (q (w 0xa36146859a8a3b 0xbfa28fc8c71505 0x1e52356c83515c2 0x4741ec47958d02) (w 0x10d459984f500de 0x1b443ca48c785fe 0x31d45a483d88f2b 0x2d1c33a805301d2))) (q (q (w 0x18c44cc8439099e 0xa742bf85df0b86 0x1a0442486770812 0x2352074c68d05fe) (w 0xcc408083990332 0x7cc2d88651066a 0x1a3463387c70d02 0x1ab400b84ff107e)) (q (w 0x19dc07488431092 0x147c26e48e385fe 0x28746758a1d0a52 0x10e4260847d0a3f) (w 0x16044228b4709fa 0x1a0441d87e50316 0x266442484ff107e 0xbfc28186ad0cee)))) (q (q (q (w 0x20fc3f2818b1a46 0x1ab417f850309fe 0xf6c672881a91df 0x190407582bf05b2) (w 0x19d428e86010a4a 0x7c2d78b450b32 0x1014205841b09da 0x266447188ef07ee)) (q (w 0x1ab400b883b0cee 0x1a3417f86811092 0x147a075c0e91086 0x15e43b28a9f098a) (w 0x20ec2c084e1108a 0x13fc41f87e50316 0x1ab400b82ff0a06 0x13b607488431092))) (q (q (w 0x168467b81c51125 0xefc1a5860118f6 0x206c16c8a950c82 0x13b407585e50852) (w 0x160442280e91086 0x62c00b8a1d0cee 0x212435685030fca 0xbfc27f883f1076)) (q (w 0x14a448840eb8d32 0x18ec4dc85610853 0x1894366839919f6 0xa7442186810d1a) (w 0x62c50e80eb0c46 0x140c41f883b0fca 0xbfc270884509fe 0x3ae42486ad075e))))) (q (q (q (q (w 0x15842b18a1d0851 0xe641df863b1076 0x1a0427088450d9a 0x1a34668883f0c4a) (w 0xbfc311829d1086 0x13d2214c8490d5a 0x4645be84ed803e 0x10a40c587e5132a)) (q (w 0x3ac33b8c670f8e 0x188c668883f0d1a 0x2124356801705fe 0x14fc5be84388853) (w 0x1a3433b8c670f8e 0x2bb400b88490d5a 0xcca28ec0eb05fe 0xe641fb85af0ca2))) (q (q (w 0x23dc36684f30202 0xbfc340842901d6 0x5c07488430d1a 0x10e400f8a748a3f) (w 0x1a3433b8c670f8e 0x133c00b88490d5a 0x1f1c5be82ff0a3e 0x1ab4346867718ce)) (q (w 0x1f1a28fc0171092 0x1ec64b463b96fa 0xf8431d801f085e 0x147426084d109b2) (w 0xbfc29380c30a7e 0x319c3e3883b01d6 0x2124356868d0cee 0xb64473451d802e)))) (q (q (q (w 0x21c674881b0fca 0x319c3e3805b1a0a 0x2124356868d0cee 0x31ec406463b802e) (w 0x1904251849f030a 0xabc16c8c0901aa 0x179431b850f1036 0x10bc21b8405003e)) (q (w 0x1f1c21480eb0b02 0x1ab4346867718ce 0x147c15d80171092 0x1a6417f863b01d2) (w 0x7c26789de81d3 0x2ff2214c2ff0a3a 0x3a446383810b2e 0x311c21c84b10c6a))) (q (q (w 0x1f1c17f80eb0852 0x1ab4346867718ce 0x147428f80171092 0x19dc63387c716fa) (w 0x5c42486ad0d1a 0x1b3c15c869081d3 0x3a441f8cd104d2 0x1cc21740e985fe)) (q (w 0x10c40618ab081d7 0xf6412a8031006a 0x21c08f811d0686 0xb643e3881b0bc6) (w 0x10241d782bf05ba 0x181c51a403585fe 0x188c0c586410782 0xe7413486cd107e))))))) (q (q (q (q (q (q (w 0x210442283990736 0x3a434682ff0d02 0x2f6a214c699002e 0x20fc27f86cf0976) (w 0x33ec28ec7c70a1f 0x1f9417f842903e2 0xd617f8119006a 0x1f92214c11905fd)) (q (w 0x143a28fc4291a46 0xb743e3851f0316 0x143e21487e505fe 0xbfc0c581870a39) (w 0x13341a58c788a3b 0x143c28e83bf0782 0x210c2bd84290fca 0x210400b8845006a))) (q (q (w 0x190201ac69901d2 0x10a6340860714d2 0x10e2287c8451469 0x19743188bfd0a8e) (w 0x190430084fd0d9a 0x10245a3850f054a 0x10a41af834b0d02 0xd41e083bf0732)) (q (w 0x5c07488410d1a 0x143a28fc69905fe 0x10a428f8843099a 0xefc1e083990696) (w 0x3a434682ff1082 0x93a214c699002e 0x242c0f986390166 0x1024421857b0b66)))) (q (q (q (w 0x23dc27e842307ee 0x1a040748841002e 0x21c15f803505fe 0xb743e382d91036) (w 0xf9431c8b3e8167 0x195426289890eca 0xdd451a834f069a 0x1384422857b153e)) (q (w 0x3a441d884105fe 0xb2416a8699002e 0x203c41f42d58852 0x2cc214434f85aa) (w 0xbfc2d2834e8a1f 0xf721a7c459088e 0x102433288df07da 0x21c25b834f1086))) (q (q (w 0xb743e382d91036 0xbfc28784d10852 0x178c3188bbe869f 0x20fc50e82d51086) (w 0x133c1a7843911fe 0x20ec17f850f0cde 0x10a416c881b006a 0x25c0ab83c685ab)) (q (w 0x18d406880d50702 0x133c21c84b11582 0x1a0405986cd0ce6 0x21c15f80350d1a) (w 0xb743e382d91036 0x26401140b385fe 0x210a011c4b7010e 0x8c05940d19216))))) (q (q (q (q (w 0x206c16a83bb0732 0xafc16e82d90f8e 0x1fc5c940238852 0xfdc20480d08167) (w 0x210400b862309ea 0xd417f850301d2 0xb741de894081a3 0xbd43e340e98952)) (q (w 0xe6420580b301d2 0x1b3427a865d09a2 0x1a34340801709ee 0x34401a82ff0a06) (w 0x330200bc0230fca 0x23fc47b88cb0572 0x20fc66882690d9e 0x8c3f28503002e))) (q (q (w 0x5e01a868d05fe 0x1344059886707b1 0x1f9428188f91236 0xd400b81850a3a) (w 0x212417f8d2d05fe 0x8e03c8af2802f 0xd62ba80c30ae1 0x1f1c08f83a91589)) (q (w 0xd2059c1850312 0xc6c35840d18da6 0x32608f80c881d3 0x273a0abc277077d) (w 0xb561738a91145e 0x261a1a7c6931689 0x1a343638c0d0572 0xef627786cc8573)))) (q (q (q (w 0xf1e19f81a104b9 0xbe017847307e5 0x10a641c80f90fd5 0x24fa239c1191211) (w 0x1b7a277c12b0036 0xe843bd450f896e 0x11ea28ec1991522 0x2b4420b428b8516)) (q (w 0x165e1ec87ba8a3f 0x3422303c4cf1355 0x19ec0f5800f07e2 0x18e607e80368c6f) (w 0x19ec0f483910649 0x18ee34a8a268723 0x186e33d81e90c35 0x199607a80fd0b2d))) (q (q (w 0x1a46411802d1049 0x250a356ca6d1501 0xeec354829b08be 0x1ac65d88af50782) (w 0x1d9601f803d140d 0x1c9e2008727073d 0x1dee0d0833b0799 0x1eee3348695160d)) (q (w 0xf6208bc1171891 0x19ec0f58321060e 0x308448543d9863a 0xe7c19a48938f86) (w 0x106427c439f8666 0x232e0a7817e918f 0x309a471cbbb1621 0x6ac4f448e78da6)))))) (q (q (q (q (q (w 0x242633b899891df 0x340a21fc1a1087d 0x13fc61d49418372 0x26ae2688d009333) (w 0x2992386c5470e19 0x17c467b49b98966 0x27a63418a46939f 0x18ea071c4b501c5)) (q (w 0x114393463b8cd2 0x281e3468a328e4f 0x2d5216ac1b105a9 0x16146704a0d873a) (w 0xdd62e683749467 0x1ac214fcb0d053d 0xcfc13646b18b0a 0x20cc2ee88cc84db))) (q (q (w 0x1ec61fb87b0948f 0x1ec409f84210aed 0x10342cb80f10ed6 0x238c0dc8505080e) (w 0x1c0a210c26d0002 0x297c2bf85c90022 0x10aa381c00111c6 0x1cc21a8c1d0a7a)) (q (w 0x172421087030b2e 0x108613680010a0a 0x263465786591249 0x1fc1f78437096a) (w 0x297c471857f0842 0x42e4802d04da 0x1744461426d8a0a 0x49c45b8c348843)))) (q (q (q (w 0x256426184db08c2 0x2b1c1b6893c8e07 0x1e0c4ff86bd16d6 0x256c3f2858105f6) (w 0x130c01687f70ffa 0x9b40b085f70002 0x11443fe4161875e 0x121454145f7805a)) (q (w 0x30d438188d70006 0x24fc10e80da8f07 0x42c00082fb066a 0x118429687828f63) (w 0x42c26184dd09b6 0x291c1368abd0b02 0x58452f8bd7005a 0x177440e41618002))) (q (q (w 0x2da4654426d90be 0x1c0a45bc0010b92 0x27b433f84e30606 0x1724261810b193e) (w 0x297c471857f0b02 0x6bc5f947038002 0x19ec4ac83e1131a 0x15fc01685c915ca)) (q (w 0x2af42828a5f11c6 0x5a2381c0010e06 0x1c0a0b4c7930526 0x297c523826d116e) (w 0x9b601681610002 0x77418c8b690265 0x9b400085c90986 0x77621088cc8267))))) (q (q (q (q (w 0x31ac21d8913116e 0x165c1f08433081a 0x4cc07880f712b2 0x58400085c90b06) (w 0x9b40448505005a 0x23242fb41338346 0x1f9a210c02d0633 0x10842d288b70f62)) (q (w 0x31aa2c1c1610266 0x10840008583116e 0x1e0a2c1c1610266 0x11842c481370212) (w 0x2bfc18a831112b2 0x256c1b489c9078a 0xb4000858318e2 0x4260b081330842))) (q (q (w 0x237c65884bb0fb1 0x49402d803f030e 0xf84230852d024e 0x1084261895909b6) (w 0xfdc48985a518e2 0x42c61a88d7090a 0x4136813312b6 0x160445f403f82c2)) (q (w 0x1f920b0c10b007e 0x4cc0008c5f1346 0x108601f810904da 0x78c45e8b690e75) (w 0x231442285d10cf6 0x42401f842102c2 0x2db201fc00104da 0xaa42e0410986d6)))) (q (q (q (w 0x58633f8669135e 0x15cc36988b7109d 0x1fac0d7854308d6 0x20e42d288870f62) (w 0x2a1c5e482ab054e 0x9b6000802d007e 0x16740e28c0b06f1 0xbec3d887eb04da)) (q (w 0x221c2d282a71072 0x2a1c5e482ab005a 0x2da4000803f0b92 0x4c028896e84db) (w 0x19ec2434051882e 0x165c41c82f901fa 0x7cc0a6899f0662 0x125c20985c102f6))) (q (q (w 0xeb40ef80510c62 0x6744fe83990ff2 0x15fc1fb8c350202 0x2f24155826d0cfe) (w 0xfc27085c9150e 0x3c2cb40518002 0xde60a8814d054f 0x19ec209c665090d)) (q (w 0x267c198883905f2 0x77c1bc817d0732 0x2a1c2e4897f160e 0x105e1558bc90afe) (w 0x20e433d81e30825 0x2f2454382f905f6 0x67408084168827 0x8243188413066a))))))))) (q (q (q (q (q (q (q (q (w 0x170c61b81f30416 0x15fc33f826d00a2 0x17245438bc90556 0x1a9a028c03f0002) (w 0x27a2136c6870a22 0x148c27f8d15170e 0x1b3c64582b88827 0x226c016888c882f)) (q (w 0x9d613a858e8843 0x121e428805110a5 0x160e2ef83ef0b3d 0x24a21a6c34d0f31) (w 0x17de341857f0bbe 0x2b62287c0990a1d 0x5b2381c4b30972 0xe9446e8a2f012e))) (q (q (w 0x1cee0318126874b 0x290c0a2804d1925 0x46468c85010346 0x2274016888e8f07) (w 0x13cc25a84188f33 0x1984223856d17d6 0x111c40746618cd6 0x31c2b647b18f32)) (q (w 0x151465987b104fe 0x21fa13fc6cf0f32 0x9fe13f879909fe 0xbca3d8c33918ed) (w 0x16d2133c26704d6 0x2e3a135c2a1054a 0x138c27442f3832e 0x13a631989ae89c7)))) (q (q (q (w 0x2cd22dac07f10cd 0x2c12216c42d08de 0x7ec4724867815e 0x2fcc00f48b78baa) (w 0x54429e8524917f 0x235e0c487de8a4b 0x2c9228fc51f144d 0x24a608c88df8a06)) (q (w 0x2daa18cc1210631 0xb8412889ff03e6 0x175c49f8089038a 0x172426188cd110e) (w 0xbec18c87fd0002 0x24f407c884a927b 0x2c3a49ec3190ffa 0x1c7429786d91932))) (q (q (w 0x8451b84db0e36 0x256417d82e10b12 0xcf4430884b127e 0x130c464893d067e) (w 0x1ff400080511162 0x27fa49ec2170632 0x130c49f89590b12 0xb8458782fb0002)) (q (w 0x1ff419e884b0986 0xe541e745898632 0xb842c4854d1192 0xc643fe833d1096) (w 0xb8626180511162 0x1c9a1e7c02112b1 0x2dac5638c350b4e 0xf3c1708001021a))))) (q (q (q (q (w 0x212c2c4854d127e 0x1ff402888b1067a 0x2170c2170632 0x138440c43cf90d6) (w 0xb8449e83190ffa 0xe2c44342e180a2 0x1ff41e782e111a2 0x4523893d0632)) (q (w 0x1a4c0a8844285c3 0xf3e03f87848633 0x1d92221c6930d8d 0xb8444b45898076) (w 0x6141e045a7914a 0x45e0cf81168e4f 0x225c17081191149 0x229408c844a8ecb))) (q (q (w 0x112e07c889705c2 0x318a3c2c65915dd 0x112c44348198cba 0x46c2818c1a8897) (w 0x23445e187b891a3 0x2294281833b192a 0x230a3dcc89705c2 0xf3c16b860d1702)) (q (w 0x25dc09f87df00b6 0x1ee4430876501f2 0xb8445288870a06 0xb5e22588971066) (w 0x14041e7c1151845 0xb5e0cb82d68897 0x4aa3b2c5cd167d 0x1efa3dcc1251896)))) (q (q (q (w 0x15342a58445152e 0x25f43d947bf934e 0x140c468878c8f67 0xd23c6c83919d2) (w 0x14441d40358346 0x1064514493d907a 0x257406844198872 0x20e24acc83f106a)) (q (w 0x25be425895d802e 0x163a193c72d064d 0x192434382a5020a 0x120c42e8a3f0772) (w 0x2c8c49582d91956 0x3002082c5d90c06 0x14c441f80e309fe 0x332a2c7cd270a4e))) (q (q (w 0x10bc311805b182e 0x176437583e11956 0x13fc20482d90c06 0x20e42c78d2701c6) (w 0x2902324c5d912de 0x1b5c50b8cab0d0a 0x20ec41c858f0c92 0x210c34c85d90cfe)) (q (w 0x192616c896f075e 0x191a375c18b15ad 0xb143968cab0906 0x1a241b789cd0e82) (w 0x25b450b86a90392 0x20245ea88390b1e 0x210c30185d9108a 0xdbe41d896f0c92)))))) (q (q (q (q (q (w 0x20fa2c7cd290855 0x149c2c786499906 0x32aa2c7c96f0bb2 0x20ea10cc6030432) (w 0x1a1c344898507c6 0x7243b2858f142e 0xdbc10c8603175e 0x2f5441d458f92de)) (q (w 0x2c8c10c892b130a 0x2114082836306d6 0x20d41b786030bb2 0x165a2c7c96f0b1e) (w 0x51451e8cb900aa 0x250c3af8b388e83 0x16c242ec45b0e66 0x2a5a0fbc62703ee))) (q (q (w 0x288a4b6c6031636 0x1a24423497d8a66 0x1b4c3c54847864e 0x2c6c42389428f17) (w 0x180c422897d0c06 0x211c3c5883e908f 0x7240e786230c4a 0x1d945d781f70432)) (q (w 0x15ec30185d9075e 0x2c8a0e7c96f06de 0x4141b1836b10ba 0x189430185d90eca) (w 0xb6439f88450c4e 0x17641b7858f0fca 0x32ac4b781cf106a 0x73c41a82d912de)))) (q (q (q (w 0x12cc6038418820b 0x16720e7c5370972 0x62c05e421988d6 0x102c04282f486df) (w 0x111c2a442f589ea 0x11143088bd48833 0x19dc5cf44b98f52 0x152631982bc8a6f)) (q (w 0x1b5a2c7ca4d09f9 0x140c17a45d98d1a 0x1cfe07b8bb285eb 0xb52358c6b10ac5) (w 0x1e2e06680cf0186 0x193c19a8af70b65 0x1b8a2d9c6530982 0x1e343f24847873a))) (q (q (w 0x1e360c2818b031a 0x204c39a8517152d 0x204e123855f0ac6 0x212c2988af50f1a) (w 0x20fc424884512ba 0x20ec6938341106a 0x131c15b478d95ca 0x2dcc3b9485d8ca6)) (q (w 0x88c3b0801b07d2 0x7d40df8911044e 0x1a8c1408ab9058a 0x408288450d4e) (w 0x20e400b884b0a62 0x5de00e81768ec3 0x7cc0fd85f71085 0x25f64de833092bb))))) (q (q (q (q (w 0xebc5728b270ec2 0x257400b884b0a62 0x212408288411072 0xa7c35447619036) (w 0x330c05286090d46 0x1d7c3ab429f8a62 0x1dcc38d871f0e5a 0x18f411382230036)) (q (w 0x1d842ae849f13aa 0x212c298895d053e 0x21044228839002e 0x206c4248ae5020a) (w 0x20ec5728d270f1a 0x19244254105907e 0x20ea14fc4e105fe 0x207a14fc29f11ea))) (q (q (w 0x2c2447c42ff8db6 0x5c42585310a06 0xa7c41e883b107e 0x20f2324c839002f) (w 0xbfa3abc29f15c2 0xbbc01182ff8192 0x2cc24e87c70752 0x2f42ae81850312)) (q (w 0x20ec3ab884b0a62 0xa7c41e8105107e 0x25ba3afc6490fca 0x20d441d818b017a) (w 0x20fc32487e50ebe 0x1d7e2408cea8c93 0x14c466187618dd6 0x1f940c58649108a)))) (q (q (q (w 0x25bc41f88351076 0x330c3af8ad68f1b 0x14c43f28649108a 0x1e3441d87571096) (w 0x344c4254649907e 0x20fc3c6883b0eae 0xa7c17f883c8ebf 0xa542df816c85ff)) (q (w 0x30c3c580ad145e 0x1e40f280230126 0x1804301884105fe 0x61405983a90ebe) (w 0x25e43e382ef0c92 0x212c29887e5020a 0xa7c41e883b0eae 0x5c424883f0f1a))) (q (q (w 0x4641d48d0a802f 0x5e00b88388047 0x24ec1a240b396ee 0x24941e983d10d2a) (w 0x24f400b41058752 0xa7c0718838853f 0x2cc01a40e3802e 0x12ec0e74035802e)) (q (w 0x73e14f8681002e 0x1fe440d81df0b41 0x10e446a81fb08ce 0x19ac32e866f11ca) (w 0x21041fb848f182a 0x180c68c81191712 0x1f1c16e86470c02 0x256401a856b039e))))))) (q (q (q (q (q (q (w 0x1a0400b85530166 0x10ec421849d053e 0x10e201ac84901c6 0x12d4257819d0632) (w 0x20d40f888390732 0xa7c34080171232 0xd43f288490186 0xd607181cf0f8e)) (q (w 0xd4059c4ff1071 0xd3a01ac29f002e 0x2cc14f40c3889e 0x5c5ed80b3802e) (w 0x30ac40f40e3806a 0x69c14f8bef117e 0xf840e7c839002e 0x130426884cf09b2))) (q (q (w 0x15942938035053e 0x73a17fc01701c6 0x10e20e7c0170a7a 0x150c29e81cf10ce) (w 0xbfc47b811d0192 0x159401a81a7053e 0x32641d801701c6 0x324071c9a51071)) (q (w 0xd400b829f034e 0xd40ce80e28193 0x346201ac017053e 0xd42a1853d003e) (w 0x49201ac29f002e 0x3243e380e3830e 0x1f9401a88388193 0x2cc06840358192)))) (q (q (q (w 0x5c01a8835036a 0x67400b403592de 0x32627f88be8167 0x13fc60a88bf09e9) (w 0x1a0400b80b31072 0x5e01a8101053e 0x315a01ac4970465 0x195c12140b38a8a)) (q (w 0x14ec2d280c30622 0x73e3d2889c81a3 0x245400b82fb01a2 0x1a3405986fb0a76) (w 0x150425a85728167 0x276400b40b38166 0x14ec2a086fa81a3 0x90e1c380168467))) (q (q (w 0x2d9214fc4611395 0x105451342ff8206 0xe0c17683d2869f 0x10e633f8442870f) (w 0x18d415e80cb0935 0x10ee1848a488197 0x54c18481651491 0x18ac13887a10d2e)) (q (w 0x25c05780ad014e 0x32a0b2c0930132 0x18ac3d0805500a6 0x6040a8814d04e2) (w 0x6640b2817f1196 0x1fe40498099012e 0x2b5400b40cb812e 0x110e1818cd682cb))))) (q (q (q (q (w 0xffa089c1130b2d 0x2dfc58b44618ece 0x125e2a1853d091f 0x7f42d98ca71129) (w 0x1a045708873119a 0x66c5f688a303f6 0xc341a2883111c6 0x165a26cc8c10242)) (q (w 0x13bc0f7456597de 0x16fe01688948ad7 0x16fc315cae11145 0x54e0a989468c6b) (w 0xf842c58cdd1171 0x27540e2860109be 0x19264668531127e 0x13fc0da84970ae1))) (q (q (w 0x225432488af03fa 0x270435e44978c6a 0x327419a81ff127e 0x136424b88a30216) (w 0x231444283af1182 0x31a444a41ff85f6 0x192444a4497919a 0x7cc1aa89ef1062)) (q (w 0x102417d85a5066a 0x13046534355910a 0x40444a84d989fa 0x125c451840906aa) (w 0xd5633f8885119a 0xc341aa82210c55 0x22521aac1ff0242 0x104c24bc8a300a2)))) (q (q (q (w 0x22141aa88af03fa 0xa8452b41ff83fe 0xd5619a8333069a 0x233444a85311415) (w 0x15c660886cc8827 0x137c325829f07d1 0xb0c0e5875b194e 0x23040fd8b81044a)) (q (w 0x1cc3ee85970c1a 0x16d409f897700b6 0xd944f78531110a 0x89600088a3118a) (w 0x7cc0fd85f71181 0x228c1128101066a 0x22e417d88850002 0x87449f422593de))) (q (q (w 0x2c5a10ec2fb066a 0x4041d482f31772 0x1724471857f043a 0x6b44428225043b) (w 0x22e410b81ff0ff6 0x2334209889513de 0x228c10e8000844b 0x27bc45c82250a06)) (q (w 0x7fc3fd8885042e 0x1924418421d912a 0x87644a8885043a 0x842c580391525) (w 0x137c2cb84c708c6 0x3dc49f8ca713aa 0x2d72112c53101e2 0x275426f80210b16)))))) (q (q (q (q (q (w 0x89410e8459127e 0x104c1b688950a62 0x8760ff87fb119a 0x183420480eb0b2d) (w 0x1cc2cb40eb8a06 0x305214fc5b5027e 0x18d410e42c38d02 0x12d40618b16843b)) (q (w 0x22bc4a0868103fa 0x2252209c409080a 0x22bc20988a30266 0xfc62388a28267) (w 0x104e3fd8505112a 0x7f44a084b5091d 0x14140dc803f1146 0x22bc3fd81330826))) (q (q (w 0x22140ff821d112a 0x2f0c46885968267 0x1b4c2ba41fd970a 0x331c58b41ff896a) (w 0x125c0ff86d31476 0x125a0ffc1a9110a 0x7fe44281ff09fe 0x228c2df8c691199)) (q (w 0x104e0ff88af043b 0x7841e3843f0225 0x104c44a41138c26 0x140c0d081fc878f) (w 0x27e467144138676 0x10fc29883e6887f 0x1be446e43e7918a 0xf9c0c487dd0f62)))) (q (q (q (w 0x199462d83771172 0xe1419c85ad08f2 0x1fec44a80ef075e 0x7fc45788850826) (w 0xf9e1e38133002e 0x58c0ac83a502f1 0x1bc053851d019a 0x1994551811f0fba)) (q (w 0x6020acc4130ff6 0x1474066809711ba 0x58e08f806f014e 0xfbc0f5807b0bf9) (w 0x58e07781630b2e 0x58c0bccaa30fb9 0xf9c418800b02b2 0xebc20987fb0096))) (q (q (w 0x22bc0998017110a 0x12e1e384e103fe 0x9c446e89af06b9 0x56604483768267) (w 0x23320b1c8e30001 0x18044ea41ff8b7e 0x1fb401f87ee86ef 0xe961f08c0e807f)) (q (w 0x14461743c78c02 0x14444743e78df6 0x1dfc3084459913a 0x1ff222fc45f095a) (w 0x4445446385ae 0x123e00f84fc88f3 0x31ca24bccff1131 0xfbc0de44ad86c2))))) (q (q (q (q (w 0x22520dec57f0812 0x12f228ec8cd018a 0xfc400745bf8922 0x18463268b7a87e3) (w 0x1cd2315c5450d71 0x1844188463586d6 0x19263dc87be8c23 0x264a005c00b002d)) (q (w 0x151c61746978c06 0x3f454d46f98a7e 0x1d5e05289428df7 0x1d6e0168c6905c1) (w 0x1d22264c54b0991 0xd7c62247498c06 0x17145e984348ebf 0x46c2cb44358866))) (q (q (w 0x1e2e1ce82308eff 0x110e1998443066d 0x23a23c6c6310d91 0x27a40c0800d0e7e) (w 0x1544664473f8232 0x15040078013002a 0x1e963bf8b4c8aa3 0x1e963d281151699)) (q (w 0x299a203c40715d5 0xeb40bf47b194a6 0xdf461f47b9815a 0x3d40a687b90bfe) (w 0x59c04b85fe81eb 0x2e1c59947c78f72 0x103452984328fcb 0x12402984349037)))) (q (q (q (w 0xa9e00982a6886b 0x1dae2a1876b0a7a 0x214a153c015054d 0x261a40fc851005a) (w 0x30cc3ee48358c62 0x14fc2a382a69073 0x20ee1b08b6e8a7f 0x2c8225ac4b5054d)) (q (w 0x142c352483d8336 0x27845e6450b86da 0x20fe4078cd1018e 0x261206ec0dd1215) (w 0x2106320864708ba 0xc42421c3e11951 0x47c3db4845971a 0x7ec50c47b7823a))) (q (q (w 0x211e1cd88469093 0x5a425c6810185 0xe845244867870a 0x2ea21d0c385060a) (w 0x2b8434848738b96 0xbe40808d24917f 0xe84524897f002e 0x23744d788230a62)) (q (w 0xb9c1768a91145e 0x1f140d8809901ae 0xebc416849d0952 0xe8645f88331062) (w 0xe5c21885bb0bed 0x172452f88e319de 0x2a4446e89af15ba 0x35c15f82e705da)))))))) (q (q (q (q (q (q (q (w 0xb9e34081b10132 0x1f14176cb5312f1 0xb9e41982e70b77 0xe8417384b70b75) (w 0xb9e45f88331062 0xe861d4811d0db5 0x6c4037807b0f3a 0x20c417382ed0f8a)) (q (w 0xe82173c8bf1066 0x1af400b42ed8336 0xd122ddc35f070a 0xb541e6816f0cca) (w 0xb9c41042d58336 0x1f1404982d485cf 0x106429885bb12f2 0xe8408f879d1046))) (q (q (w 0x154c1d4819b1a16 0x9445f88330242 0x252435e42d59062 0x275400b86530c16) (w 0x24c0b38665194e 0x5fc2dd879d11d2 0x149c1d08101023e 0x2e3c0a886cd1046)) (q (w 0x1a4c1d489df0336 0x20b417382d5099e 0x1a0445f8833075e 0x140c41042d59062) (w 0x1a0436688d50e7e 0x1f8c0d683a90232 0x71449f42e785aa 0x1e741f885a10db7)))) (q (q (q (w 0x5c65088290c02 0xd6c27e8a170d46 0x19a4335866d0d0a 0xbcc29882e70cb2) (w 0x8c08c83a11046 0x1a0445f88330752 0xb543f181ad1062 0x20943ad88228047)) (q (w 0x2cdc10840238046 0xb5602888228423 0xe141a242e7904a 0x1daa1adc3d307aa) (w 0x1b4c2ba891917f6 0xd6a1c2c3a9036a 0x13fc2808a871266 0x1b2431182e7036a))) (q (q (w 0x209c1c286d30752 0xa0c19242e78046 0x9c40ae86590cda 0x32fc340898b020a) (w 0x28bc465817f1a32 0x239c24c8495104a 0x15cc411876b00a2 0xea436482e7093a)) (q (w 0x8c41386d3036a 0x101411e40239062 0x57648d879c820b 0xc4a173c92d002d) (w 0xd6e328864f126e 0x2824066804d1a1d 0x921c2c035012e 0xb4a1d0c99516fa))))) (q (q (q (q (w 0x51a169ca970952 0x14441243d58682 0x1cfe011881c87e3 0x60207cc0f9002d) (w 0x13b20aac18302aa 0x67c5d94183982a 0x2bb4335880a89db 0x23962278d20917f)) (q (w 0xc42183c307002d 0xf0414d872505fa 0xcec00b42fd8776 0x1c6638c84448677) (w 0x15140d386cf0ae5 0x5445fc896491cf 0x239e2a288e71372 0x31a23dc61d08f5))) (q (q (w 0x5a063c9410da6 0x79c00b438f871e 0x76e0ed801683cf 0x5a18fc31f002d) (w 0x234c00b43238646 0xc86190801691a7 0x5a1c1c383002d 0xc7400b4325864a)) (q (w 0x23ee47d8016863b 0x5a07fc30d01fd 0x3cc00b40fd81fa 0x3ee07d801681e7) (w 0x5a33cc679002d 0xce400b467b8cf6 0xcf619e80168673 0x5a0f0c1e1002d)))) (q (q (q (w 0xc1400b4317862e 0x78e0f18016860b 0x5a0f4c1e9002d 0xc341a241eb83d6) (w 0xd0e1868342868b 0x5a1a0c30d0681 0xc344e843938726 0x24b64ed8016922b)) (q (w 0x5a1bec37d002d 0xdfc00b49339496 0x24de52d801686ff 0x5a077c0ef002d) (w 0x14e400b4817902e 0x1dd63ba80168a73 0x5a49ecba7002d 0x200400b495994c6))) (q (q (w 0x200e40180169003 0x5a4aecc6d002d 0x228400b49659786 0xd4e1a980169143) (w 0x5a4b7ca2b002d 0x17fc00b42c18582 0x2d605a80168bff 0x5a05fc0bf002d)) (q (w 0x16b400b45a98b52 0x1d3e3a780168b5b 0x1cf2380c701002d 0x2d6400b473d861a) (w 0x4d609a801692ef 0x8824c3cab7002d 0x184c00b4221861a 0x1dee3bd80168c27)))))) (q (q (q (q (q (w 0x5a31cc639002d 0x18dc00b461b8c36 0xa2e186828a8c6f 0x5a1c8c391002d) (w 0xf6400b46658cca 0x5a6186816887b3 0x5a16bc2d7002d 0x206400b47858f0a)) (q (w 0xc2e186830a9033 0x5a089c113002d 0x7f400b446388c6 0x104e209801683fb) (w 0x5a33ec67d002d 0xe1c00b42898512 0x1bee37d8016870f 0x5a0acc159002d))) (q (q (w 0x1f1c00b40f581ea 0xc3618683d4802f 0xf561f2896914e1 0x6c26e86530625) (w 0x140447247c7803a 0x1c46083871092d3 0x2ca2c1c57f0b05 0x2ce0d488790daa)) (q (w 0x252436ac1010f45 0x1b4c1d483d305d2 0xbec35e835f06da 0x2cc2d3889f075e) (w 0x2d60d480b50352 0x1b520bbc1771509 0x19ec2bf85a103d2 0x180c45149498da6)))) (q (q (q (w 0x169c1f089491136 0x137c30081a90166 0x2a9451181fb113a 0x96412f8365069a) (w 0x222405985a7075e 0x273212cc0b5104a 0xa0412c889f075e 0x97e05a882503ea)) (q (w 0x24fc42e81cb03dd 0x1cbc444825f09b6 0x20940fa87330dce 0x964140889f016a) (w 0x97c47989cc84bf 0x209444f83af03ea 0x25f41408259016a 0x7ec0e742599112))) (q (q (w 0x1a8c52c86850662 0x209405985a704b2 0x4042fc41cf816a 0x97e07c896e84b3) (w 0x115c37f885d0ca9 0xd942ed87350e56 0x964090825f0a16 0x149c1af889f065a)) (q (w 0x169c0e786a10d3e 0x7d40fd88890166 0x1e3a196c0b5104a 0xe5422288a30bba) (w 0x27343f782770e76 0xccc1a6825f0606 0x7e40fa832d11e6 0x2d4412889f075e))))) (q (q (q (q (w 0x1a8429a852d06be 0x222405985a7039e 0xcdc12f8258865b 0x73c293832d133e) (w 0x12643b541cf86be 0xea40c086c904b2 0x97c08086d30352 0x182c451425990ce)) (q (w 0x97c3f7873b0886 0x9645f286a510ce 0x169c44f81cf0d7a 0x73e05a88250166) (w 0x49c09287131599 0x96639d84c71376 0xe5439a835101c1 0x182c12c865508ae))) (q (q (w 0x38639d86a5147e 0x1a1434d8a8d0795 0x227445185dd01c2 0x7e40fd82a10652) (w 0xafc1cc889f075e 0x177451f8c2881c3 0x1c6c02e86d884b3 0x228c2ee8259044e)) (q (w 0xcd432683030d4a 0x1fbc15f873b01c2 0x154c433825f07a6 0x22240d480b30b4e) (w 0xe6436980b5104a 0x2cc2d38ae9039e 0x2f9a070c6bd1112 0x1dc40e58927135a)))) (q (q (q (w 0xdb439789ef127e 0x108c0b0425983f6 0x15dc3628a5510f2 0x1904139849d0c46) (w 0x149c35089cd0c8e 0x2cc2d3889f075e 0x177433f82bf0696 0x2d441283d31146)) (q (w 0x6a40e7839906be 0xa044ea41618da6 0x227412c8161139a 0xebc0f981fb0542) (w 0x222405985a7113e 0x3841a580b5104a 0x1b6458940b3839e 0x89c111805d04f6))) (q (q (w 0x1fbc39d88a30bba 0xcd417d83030676 0xf441e982bf0166 0xebc070835f0696) (w 0x1b4c05a88250352 0x27d2059c1cf0732 0x177436a8227070e 0x2cc19780b5104a)) (q (w 0xcec3f783d3057e 0x6a40e7839907a2 0x38643388a30da6 0x25fc4748a2f1531) (w 0xe44a686c90f5a 0xf420b0c1010da6 0x96609085bb068a 0x136c29389211231))))))) (q (q (q (q (q (w 0x9643f7855301be 0x73c1cc80e10166 0x22240d480b50da6 0x37c3cb893881bf) (w 0x2cc070816104b2 0x209436981cf0732 0xc52059c1a9016a 0x3dc2fe40b5920a)) (q (w 0x1b342ec86c881bf 0x13fc41f40e18cfe 0x19d20b0c2690d9e 0x12d20e7c695060a) (w 0x149c5d64259895e 0x1a5a12fc775063a 0x97e301825f06be 0xa94241892b1285))) (q (q (w 0xca63018d071646 0x24d44a183e30e91 0x17fa196c60317aa 0x15921a6c37d144a) (w 0x19c41ef435181de 0x25640f588d307de 0x19ec0ce835117e6 0x148c425438789fe)) (q (w 0x167a1e5c57504b2 0xd8c31a43df926e 0x10245ff80ea88af 0x332c15886cc81d7) (w 0x13d45dc86310bc6 0x1a0c279866f0cd6 0x1ee41be42b18812 0xbc43b94017802e)))) (q (q (q (w 0x2aea178c6030c16 0x217a241c57f0cfe 0x150400f44998096 0x9e413a44b58a76) (w 0x9e601682e084eb 0xb8632b86670645 0x131c19a808f1271 0x11a4215450b8ca6)) (q (w 0x46427e442b9282 0x15407385968acb 0x4fa2bac431027a 0x15de03985030236) (w 0x112607b80f10891 0x8a22ecc74b0f51 0x18ac45245db80ba 0x2bea2fcc35f06d2))) (q (q (w 0x17f2315c82505f2 0x3e4190463587c2 0x193c28546558726 0xa8c152899e8a17) (w 0x229411280a08547 0x180c44d88e11112 0x22944518b910c02 0x2b0c44d40a190f2)) (q (w 0x1f4425480a11002 0xbbc174893b1132 0xf441e686d3057e 0x22941d488a3145e) (w 0x180c51c40a186f6 0x1a9c2d586a90d12 0x1a6e1af86bc8ceb 0x28417185bb0799))))) (q (q (q (w 0xe2c4b840a18752 0x2cc44c822504ba 0x21e444d81591112 0x229445180a10bae) (w 0x292454840a186f6 0x1cf43e886bf0cbe 0x28bc30084a907a2 0x188c31986410c8a)) (q (w 0x19fc2ef857f0b82 0x280c0f981fb113a 0x17741d4813d0202 0x10720acc2bf104a) (w 0x177c2bf85c30c02 0x22740e28b910cfe 0x2e0411487d103e6 0x56402d8085044e))) (w 0x226441285dd044a 0x28443c82bf0166 0x2b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(2,8560226109437932273733),(3,2150150837085292667578302660231172),(4,74357498236005667703169159),(5,8412152194057900466201),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,720660612707917876),(15,981902929958609095),(17,12953387048),(18,981897982156013608),(22,16979255381),(23,13423386765),(25,73753035317191153793925269),(26,126457260597391),(31,1013427577392660504),(37,1581168),(39,104464813129863),(40,15100207189),(43,9076870068535266394247),(71,468430992672440327),(72,7674633752568625463432),(80,64684652621350363641094230),(81,10805051408),(82,68725181653069),(89,123709421002838),(90,46733271146501),(94,563003286044188704),(95,9335079442969091276852),(96,684615317376630808),(97,140753999020251),(98,563003285440045109),(99,8302007728900203356313),(100,8302016736099055493280),(101,125354057506916),(104,106115557081140),(109,459414994304696345),(110,34156213174255431560503375),(111,7231862351355404419205),(112,1071983719941144766),(113,35735805804561),(114,4612194981816908029993),(116,144297005587189137069596036043523271991300),(117,69823436044572959950012569),(118,14363025563),(119,14429610036),(121,84122639949876),(122,87970796412980),(124,10268876852),(125,84122639835188),(126,10000310324),(127,684629066775560245),(130,972895730905194649),(132,562985690569318417),(135,47832111587335),(137,554661822252489727916488425524),(139,828746454008995975),(153,7121289987050045800602),(154,139100570148916),(155,3689731653699142836230),(164,135255903985854),(169,75565981279713285006483588),(170,104463672189070),(171,292768064733552672),(172,2553726639009198472987868317120451727525060661),(174,65289927264457564418506792),(175,1008890439170834528),(176,1139537164663185609),(177,126455112196181),(178,58035376073968822730784820),(180,76171071383310058210361397),(185,8301732974134400450693),(187,2535581007852403211568362258038825),(188,648579925502402585),(193,9076770979995803263126),(199,8032114009533835648090066039087128),(201,8818579578717122928664),(222,5111771404985613177262480396198021),(223,508963938873499696),(224,1153060607592603709),(225,15906668685),(231,9076897086833086128180),(234,10773132750418941878276),(235,10773348923201055662084),(236,10773348927599370608644),(237,95119098552372),(238,138553901154409),(240,92919806599220),(241,125905424130100),(243,95118829854772),(244,125905692565556),(245,125905155432500),(246,15052984568043270545461),(247,218254736023556),(248,508942496181723153),(251,4169432591651031081001),(254,65289927264466361451225140),(255,8322416727),(256,563003284902903825),(258,10847144907794660253705),(264,4169432579004298551318),(265,34156176249234388490338350),(268,8560320689428623818916),(270,117655261159509),(272,1139537709519003701),(277,1040455223410622617),(279,982955826990360416841556443142),(280,33551602663459632861003820),(281,9335065932723589333078),(282,14765203603),(283,292768064666509353),(284,4169432591649823129647),(286,118761685827737),(289,139101174472756),(291,62126769430560),(300,123709689569481),(303,310368094283639930704593903174911120539684),(304,1153060607928901785),(306,37480611406061045989883948),(307,105565667074216),(308,139103322169534),(309,468430990793498671),(310,68725852823612),(311,57181517570055),(312,12483674284),(314,468429893160804397),(316,8322211925),(319,139103657795686),(322,1153059506068365489),(324,9002839865970551627828),(325,40546241087151246336802813209816137781),(326,4949492321115697447272464794386473),(327,454899300049502253),(329,1067474069577007252),(334,1071983720276877513),(335,65289410570967669760229522),(337,7449518127),(339,14631420108),(341,15436677225),(344,1040450275608486089),(345,113260906021007),(347,10256777048638680662034),(348,1153060609338540252),(349,16040902799),(352,55616048501530842670792756),(353,120411020517526),(359,139103053611104),(361,2292174757820739162925903869165572),(362,123706333126696),(363,138548733771828),(367,2271892338544684667293055712559120),(368,1112490274037334068),(371,833201118925619224),(374,14429986963),(376,2535581007852476854415173825634308),(377,120409275179158),(378,968384431072133265),(379,722988418740655753939327975428),(382,262470492037476332243570303008),(383,2150190451166439119284305637072900),(386,12550823988),(387,12013690932),(389,75566940623001156773437493),(390,534848131609452449786168934453),(391,562979093835259945),(395,101716839407668),(396,1108011966868734112),(397,468429893160902701),(398,846777896022474804),(399,9002857885867223318580),(400,9002857885867223187508),(401,9002839868169239298100),(402,9002857882567748780084),(403,32039855012066195602448388),(404,170159960956102633712338145997466888405033),(406,20771479608899247279315641735934492716),(412,106115288604724),(413,106115288473652),(414,101716168220724),(416,105565532782645),(417,105565532651573),(418,101716101103669),(422,8117351106738228699188),(423,69823804979442337566736519),(424,1013428127148310580),(425,139103590424628),(426,37480611406061045452939286),(427,118761685328007),(428,534838459649439110713926000649),(429,55531981676597),(439,4612122919273994133529),(442,3800484196624749502471),(443,130300517253205),(444,113263389139078),(446,12685000756),(447,139100905914420),(448,16980091054),(449,106115557072948),(450,69520614221783755847368849),(451,76170776257935524129865780),(452,9335043388884110278804),(455,12684992564),(456,9335083923479846879284),(457,16980090932),(458,224851335888900),(459,16510730427),(463,10847144909993683369990),(464,626466878814603160349748371496),(466,1062977070776754213),(478,9224444012877531635902),(482,68725584339004),(483,1044961014946766885),(485,9445746394417134641312),(487,118761685459091),(490,55531041890309),(492,69217939977452939333476404),(493,109411205955716),(494,116008275722372),(495,604184865318294815094921658420),(499,1013429777288773836),(504,1013427575177519144),(505,112163609419908),(506,125358017388676),(510,262474421489161483201370275844),(513,9445602263833815384224),(515,127007486189713),(520,972895730904801415),(521,968384433756512308),(523,76473634902140437334253766),(524,138553499295951),(528,139103523487844),(530,436884902009765913),(532,109961162424344),(533,8302007728900069138585),(534,70126110248360382553465030),(538,574474001738252496559116836999),(540,140752992297150),(541,1126004373065261203),(542,623991905946860888497117528197),(543,32040260898990309553471513),(545,3910988990995329368068),(546,1837526928123871308),(548,112710210723974),(549,123709487784083),(550,139103322202328),(552,58279955439641),(553,1139535514053419196),(554,563017030140862524),(555,15089999660526313381934),(556,126458938441830),(559,33853944789822183766851600),(560,1824005133320118278),(561,138546787024920),(569,7969961819877632319624),(571,68009493665100585403318407),(572,123152282419287),(573,76472675594879163092541580),(577,8560329707622524846231),(579,123709420994624),(581,6936754982421592703109),(582,16779108527),(583,74356981655105213906362518),(585,7637744768020833730696),(587,139103255052384),(588,917568),(598,4362559541),(602,9335065932723656401095),(604,8275532637153536987399143838810156),(612,53332421566486),(614,3837386693622905561120),(617,122105418945720473119735814),(618,139103590686908),(620,74356870898046587332468821),(625,4990047236500343779694527425953814),(628,138004750196908),(629,74357498236005660521848857),(630,7969682573058819367045),(631,29139205824517),(634,118761685827734),(637,118210990121095),(645,257522661184437006158918778884),(647,923348435268149383),(649,224308627218493),(650,22542136057863),(651,6376087637),(652,9445872513900344991932),(653,155037515333659),(654,1134968685258612789),(655,340323245367605081652670162113281276559494),(657,1040455223679312073),(658,137454054760658),(667,9335178527112722612397),(668,134698496589876),(671,16980353230),(676,8523251542751781896334),(679,7181500464),(680,9335065932723857768513),(690,1108003719927611545),(693,1787958191271911447),(696,9076870067983295692966),(698,315816600507770960352584117480000062554244),(699,7933005263191407755399),(702,1315106070330671108),(705,9003051565391755378821),(706,8389484636),(708,5838544903),(710,4161232934),(711,619044377103960588578977013910),(713,486445941138726917),(715,9798992004),(718,1062977070777794724),(721,34088216289321),(723,16913186940),(724,1112492474402766900),(725,563000534513369133),(726,106114214690868),(729,9076766415366501589030),(730,7969898751338826875013),(732,17181425775),(734,68725584339012),(735,1076483470271283400),(738,1071984270166769830),(743,486445391383175204),(748,2990397),(749,3837138962656105013255),(759,3837138962656239214599),(763,1040457422434017446),(764,633896635039470614642577350709),(765,1013431426019229760),(766,7231862348606625349765),(767,11678351412),(770,35737685041193),(771,76473634987712128990503090),(774,1040449724912705683),(775,563009333223759925),(776,563009331411779637),(777,7121289979352054923316),(778,13429788191944442740780),(781,8449626711987856973876),(783,5132068673496403010081378203238545),(784,138554371571884),(788,563012082606710829),(789,7896012700246877061142),(790,1153027620096835737),(791,1648378493358686254),(794,6051198668645304672325),(795,76473007717344430653481012),(796,7231862344207974834228),(797,1130530513351966886),(804,309519165886895822620753920025),(810,9335151480773127905332),(816,633901168695811223512392851661),(818,10000318516),(826,170159960956072910758540519196124294455300),(828,16980549684),(829,16443547700),(830,7895895596213285339188),(837,16912310364),(840,139102583586856),(843,4612194982366663901220),(845,1548341),(846,7895967656007152246870),(854,105562780344361),(855,124809201172684),(856,309514329667076999896604573728),(857,9445800442560800989344),(860,1153060608667254972),(862,491573),(865,218258896773124),(868,17181819070),(869,140754468790447),(876,213856219611140),(877,1351733),(878,216055242866692),(879,7674750846158937096327),(880,932349587208978577),(881,1751958533056086060),(882,222652312633348),(883,3318039),(884,9076897086833690296498),(885,4612122914325856264217),(886,885524789128048197636),(888,3318025),(889,3350793),(890,14905446628855839596585),(891,1139531663681945745),(892,139103053660244),(893,81922609545268),(894,1013420428889301125),(896,1139511871801598004),(897,1013429776953180305),(898,126458870440032),(899,7305658333200229924999),(900,53332421550148),(901,3318043),(902,1153060606586601646),(904,2751668231),(906,13429788191944442880044),(907,3318049),(908,262472305868936625201118117904),(910,3252517),(912,3350821),(913,3186983),(914,35737685041184),(915,88515048603696),(916,3350823),(918,1751958535203831884),(919,1783483730447679532),(920,1769972933713313868),(921,1819512527466643500),(922,1842030525603495980),(923,68723839246372),(924,9298285040065083605182),(927,11274813480),(928,65289410746625098329038984),(929,3219773),(931,47831507476485),(934,14905446628856040955950),(935,828757999954894900),(936,51682885386247),(937,37782953708079374922121269),(938,42041906573259561063771072320957325336),(939,2535563670948754556267826742935596),(940,508963939410526255),(941,6510272597),(942,468430992873914404),(943,14905820454016411770912),(944,20771337609746380595350301815534256153),(946,59380540940356),(947,3318087),(949,15101305038),(950,1824016129241759820),(951,1783483732595425356),(956,864788446912544809),(957,7121298999746992742452),(958,981897982156210240),(959,968358042658816132),(960,9335151509363248971948),(961,8302003220352303825049),(962,1130504672546816052),(963,139100905013300),(964,3689731665791421562884),(965,274854729019061316246774956076),(966,140752992198846),(967,508966138500735024),(968,3910998008641085620268),(969,16913375373),(970,139103590604993),(971,3557105669),(972,139103657705574),(973,436884902009708561),(974,756685010740740136),(976,1026900988382969956),(977,140749032390806),(978,1040450275608043652),(979,47833453633555),(982,140749233717398),(983,109960961769604),(984,609136625549358438073316745351),(985,13540410107939457957927),(986,2535563673064448523058976318128160),(987,968379483135443008),(989,1130531065322373289),(990,963850593599782998),(991,123315045795675641727344672),(993,56631627399206),(995,46732801024005),(997,5132068673493303475145651153174593),(1005,46734747181061),(1008,9003056068993060733037),(1010,70125999554385140944257157),(1012,563017031214661709),(1020,1564844),(1023,1837528577726980174),(1025,1031417233669251124),(1026,1008886589873487968),(1027,59380540940324),(1028,68726255427661),(1029,137455463948463),(1030,37480722248671019093557292),(1031,1139537164663185614),(1032,563012082607079492),(1033,2535581006945450601451405720371232),(1034,62871226962398830050476096),(1035,9445872482560639115316),(1036,950360687451996212),(1037,609136625549358438072846942343),(1039,139102583783488),(1047,623995532835148849703221264516),(1050,1153060609338433743),(1051,32038748067792590246821892),(1052,900799097828286545),(1053,17614339910880350967769306588158156806),(1054,986394433883897996),(1056,2292179711696996158189207577559084),(1057,8560320643240007573557),(1058,563012082606768181),(1059,1751958533525987372),(1060,508963387104108580),(1061,140752925188311),(1062,139104261497021),(1073,563007134804648013),(1074,139103724904655),(1075,12953559092),(1076,125357748265065),(1077,138553766936681),(1078,15301681236),(1079,15435898981),(1080,4169432557562009690129),(1081,563012082741321796),(1082,7564070390513779482760),(1089,7181500496),(1097,110620845033842073299173446),(1104,123314012687923975297695796),(1110,4169432579004164341805),(1115,56629546786838),(1119,9076770979996004589743),(1123,4990042280206309504228332823298182),(1125,104466155307150),(1127,5838684179),(1128,7933005276386017091719),(1129,101166680678452),(1130,9224480048819698139286),(1131,9297807599672186118169),(1132,436884902143926289),(1133,563009333223923780),(1134,12953575596),(1135,1040449724912705686),(1137,15436415081),(1138,9076834032590415126728),(1139,139103321595988),(1140,131401304367238),(1141,6789122479188201242757),(1142,5838733337),(1143,990895282383364229),(1144,51682885484569),(1145,4161183766),(1146,6174728277),(1147,118761685926038),(1148,118761685926041),(1149,846764700742025268),(1150,84122774044756),(1151,1013428127551529110),(1152,563009883046584356),(1153,105561505751093),(1155,126455716831366),(1156,9335097462319832735945),(1157,495453140528439366),(1158,534845713204365852970920181800),(1159,1139544860908855484),(1160,3911137635074820390988),(1161,15436906601),(1162,7084306397767517249576),(1163,7637821338010592051336),(1165,118761685852295),(1166,119307280056404),(1167,508967237945262128),(1168,119307280056406),(1169,58830852235332),(1170,137455464095937),(1172,127008023060633),(1174,864795043981426740),(1175,1819512527936544812),(1176,9445872513900344877244),(1177,846777894210412596),(1179,1022418281489924148),(1180,3172948079714691497988),(1181,106115355779241),(1182,756686660007526440),(1183,434212),(1185,32039854985043497118449708),(1186,1139544861647315164),(1187,968384434159108228),(1189,1153027619828400281),(1191,68726724976693),(1192,508942496182009901),(1193,84122639433780),(1194,8560262140434176327816),(1195,105015844151461),(1196,1031425481684066356),(1197,125354526973976),(1198,6235688630130121515060),(1199,725163659089313856),(1200,1301598570319036460),(1201,139104597278913),(1202,65289927187891973176582196),(1203,126459139391593),(1204,74357424422003927749820569),(1205,1153045214162190489),(1206,123315045795675641995862097),(1207,8301904131261742612532),(1208,84122774044758),(1209,1139544859096842393),(1210,127007486173270),(1211,1139546507760050228),(1212,508960090381033489),(1213,508942496047505425),(1215,12550668438),(1216,9224322400842373619866),(1217,1652879343401680972),(1218,34156250045217882449068076),(1219,8560320698774203703348),(1220,32039670540121858879045636),(1221,140750441906352),(1222,76171329691790631067287748),(1223,4026966052),(1224,139102650957888),(1226,16980336855),(1227,1130538760830238870),(1228,9445746396616157946057),(1229,9335097462319832735908),(1230,76473634987712128386293907),(1231,4161183782),(1232,1153060608063275196),(1234,8302025743298780012704),(1236,6644473924),(1237,9076770979995400216723),(1239,16845750444),(1240,562985691106377760),(1241,563017031214440493),(1242,15101075640),(1243,508960090515251217),(1244,1013429776952729684),(1245,218254266122244),(1247,50583239565348),(1249,3910998008640750075948),(1250,125357748363373),(1251,436896995362414609),(1252,68725651284021),(1254,32038895677780574549164076),(1255,37480722248663321169739820),(1257,495453140528119846),(1258,68726725247061),(1259,4169459613798484017169),(1262,563003285440069692),(1263,14765744338),(1265,7379454324941129851014),(1266,8707709976289488437393),(1267,900799097895395409),(1268,127008090284164),(1269,7121298997547969544253),(1270,47834259308569),(1271,6778429481),(1272,135255903920318),(1273,31435797993665150559920133),(1275,15053020599040051159118),(1277,7121298999747529801873),(1278,1013422079700615318),(1280,12819161110),(1281,3557081110),(1282,5570347030),(1283,9335151492318671143060),(1284,7674638263316085088398),(1286,35737282281494),(1287,981897982156251301),(1288,936832844864536709),(1289,6789122479188067024919),(1290,990912327162527892),(1291,563017031214735452),(1293,4612194960923569856553),(1294,508960089911697440),(1295,495453140528291910),(1296,55529699713069),(1297,37782916774043436552929324),(1299,8523413684433733386406),(1302,436884902144081945),(1303,12953559214),(1304,9003042556540749717573),(1305,14610384306913283522592),(1306,37480611392548597437677612),(1307,88255274473445787856863236),(1308,262473513614020486333089488900),(1310,7969898764533436194949),(1311,563017031214735420),(1313,7969822190145161576581),(1314,32038932580268222359584772),(1319,4169450606599229415441),(1320,990879888884990013),(1324,68726725247027),(1326,7932928701997742456968),(1327,15302197353),(1328,62871559003804251517493288),(1333,137455463161919),(1335,8117414159882596286597),(1336,55528894382085),(1337,684626311486185496),(1339,32040260876468462655946756),(1340,79170474745897),(1341,6494006103054195196039),(1342,53332152950809),(1343,46733808074805),(1346,37783101318059662709923844),(1348,140753998561452),(1349,140754468913342),(1350,1076422440597127216),(1351,9445840982105078423750),(1352,106115355779217),(1353,3689691126247949647876),(1354,508942496047636512),(1355,15053052129185513554001),(1358,4169459613798752854093),(1359,3837386691975785865248),(1360,139104731644129),(1361,53329065615377),(1362,4094124070),(1363,968378384227901575),(1364,31434395815928970195705864),(1365,9224227824150016016556),(1366,15089828503946579197956),(1367,906206264896267624863181963310),(1369,5838675976),(1370,7181180969),(1372,3910998008641286946860),(1373,74357498236005667501834391),(1375,2147688467),(1377,4612194982366664065072),(1378,855771900198133895),(1379,5838979091),(1380,4160954387),(1381,626473226486808366750536974510),(1383,50583239434245),(1385,6174761045),(1389,130307430523052),(1390,75566940379744647105871920),(1391,47833453936665),(1392,16980304065),(1393,1013430876397641888),(1395,468430992672604201),(1400,125359358812256),(1402,68725651284027),(1404,8560329699925943435414),(1406,7674750854956036792453),(1408,139104731275454),(1409,1067415241476603984),(1411,8560329705972452130985),(1413,37783101295547713162223684),(1415,6308945939),(1418,137454927143102),(1420,37480832969669508069965873),(1421,68726725288027),(1422,37783101295547713162223652),(1423,3911142141423495266380),(1425,4169450606598088564777),(1428,563012082607071317),(1429,66800715545551981398753420),(1430,70126110225834137407783044),(1431,74357498236005667501834374),(1432,22542136057861),(1433,8560262142083443769477),(1437,12818202662),(1438,4169432590551519699012),(1440,8117490733721517818004),(1441,68726725025851),(1442,1153058960070983886),(1443,120410953269398),(1445,7969916788280344584325),(1447,6493974569610130817159),(1448,3911142141423495249991),(1451,7637857358011517993096),(1453,1643868844672458756),(1455,515041091128496350622567727240),(1456,56629211316271),(1458,2150190451166439119284305637031940),(1459,98531513050719486512644174),(1461,5838782483),(1462,292766964148019217),(1464,495453140528185385),(1465,2662693),(1466,55531511914501),(1468,609123927916993239555825434662),(1470,1139536613565079697),(1472,56628070391816),(1473,60754721230774898969837608),(1476,1108009217821393049),(1477,37480611392548597437677605),(1479,120409275236502),(1482,508960090381090833),(1483,972878684850626695),(1484,1076457629264707728),(1485,8560194582591138570249),(1486,29140413915141),(1488,292747721150963720),(1489,756688860038086696),(1490,6789122479188201316485),(1493,7121298999747664085137),(1495,508966138433806372),(1496,563000535318634528),(1498,53330676228118),(1499,7637857365159350247560),(1500,1044962122311262409),(1502,53881573187643),(1503,8781695141208057897161),(1504,756683909819277361),(1506,51682885287961),(1507,123152349528105),(1508,15302459497),(1509,139104597319868),(1511,1152978686124277801),(1512,7969898747490334834833),(1513,1076480171736342663),(1514,68726725238869),(1516,9445602261634255159359),(1518,1108004270019068039),(1519,130307430326444),(1520,8389140533),(1521,1108003719927611527),(1523,67076786634805),(1524,56628405936150),(1526,463918593932075033),(1527,123709488177287),(1528,1013428127148482695),(1529,1013428677173125280),(1530,35736879570961),(1531,1044962120431952038),(1532,139103322210515),(1534,1139544861982818492),(1535,65289669010057028514816133),(1536,123709823844560),(1537,123709555343565),(1538,138554371571901),(1540,4169459613797343305769),(1545,10133848102),(1548,508960088569397265),(1551,1013429776952729733),(1554,1126035162276544687),(1558,463918595072925721),(1560,84122639843412),(1562,47834460635158),(1564,137455464202433),(1566,123709488111800),(1568,1013430876934578321),(1569,10773348927599370608649),(1570,14905478176593689411616),(1571,120411020517574),(1574,8043721778971679006760),(1575,118211594469526),(1576,73753182900152593737654468),(1577,97311141625888),(1578,16980492481),(1580,2292174755704676234238282495803424),(1582,1130538760897486998),(1583,126454038601752),(1584,4612194982366664163364),(1586,1035953271506542656),(1587,626473226744648405331644784657),(1588,68725987008597),(1589,126456722956352),(1591,828746454143238280),(1592,125357211328576),(1596,2515281265576933626857288125284398),(1597,59927746158624),(1598,1475820599486753849348),(1599,563012082606710825),(1600,1013428127752855750),(1602,495452590436827177),(1603,32038674240281149647765508),(1604,495453140527923222),(1605,134704671678662),(1606,3837138962656239099909),(1607,55528894382121),(1608,7969961801733610045575),(1612,14610298741271156154444),(1613,508942496182009897),(1614,47832916992025),(1617,2292174757820739162945698367127596),(1618,9076870067985174806567),(1619,68725986992210),(1621,4612194985665198686249),(1622,135802438254779),(1624,32040297760945562395926534),(1626,16980386011),(1627,56629010014249),(1629,137455396987073),(1630,1108020212937572502),(1631,137454054727873),(1633,563003285440143392),(1634,9076811512392852299977),(1638,37783101295547713161920529),(1639,563012080190865453),(1640,139104194666711),(1641,8486484173537817460935),(1642,8389091381),(1644,508967238012370989),(1645,1040455223410835657),(1647,1044962122311327951),(1651,140754267521239),(1653,32039928803546090067722265),(1654,118761685827763),(1656,117660629925952),(1657,15089914069593136472110),(1658,309517049676330112222369390638),(1660,2292179711696996144672912345350188),(1661,436884902143983641),(1662,9445746381771073061038),(1667,4612194985665198825513),(1669,968387732090126486),(1670,6174711827),(1672,68727731888181),(1673,68726725288021),(1675,76171071383292465218822266),(1677,1823995784719384582),(1678,1013428123457339524),(1679,279806488991811971548380274764),(1680,74357424394980680718205128),(1681,10133700633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2060716 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea40ac869b0799 0xb14151864482b3 0x56444442258bba 0x2844128c8f1136) (w 0x1a6c1e8415985f6 0x228c0ac88a50da2 0xc1451341598752 0x19ec2bf80550642)) (q (w 0x97c44d405587b2 0x7ec09e889d00aa 0x8a4111805b03e6 0xafc0e28283114a) (w 0xf441e686130da2 0x209445185dd0752 0x2840ac80f910ce 0x286183832080ab))) (q (q (w 0x31ba0acc0f9028d 0xc1c4b887bd00e6 0x3e418e832103d6 0x25c2039c35f0cf6) (w 0x1cc43c425d83d6 0xdee16e88a280e7 0x1f440f98c1312b9 0x1a7415f837b0496)) (q (w 0x3e419182f91006 0x1b321bdc1e30cf6 0x7cc1258289055e 0x4041dc83350732) (w 0x1e14401869d00e6 0x3e419182f905c2 0xa261bd81e30cf6 0xdec14487270279)))) (q (q (q (w 0x200c34e807301f2 0xdee00689708513 0xc141cc838f0a3d 0xcd40f9862b113a) (w 0x22742c1833305f2 0xc7408087bd0c56 0xbe449b82e10f0a 0xa241bd867d0646)) (q (w 0x19f419183070cf6 0x97612e867b06f6 0x20940398a951145 0x3e408b437b8512) (w 0x4f40428878822f 0x19f21c5c25d030a 0x45e1bd838b022e 0x1e6c07c89210281))) (q (q (w 0xdec0c281170fa2 0x974144882500e6 0x1cc02a885280e7 0x1ce03988530342) (w 0x1ff208bc2c50471 0x198c0a4423991ae 0x15841008c988293 0x592144c9bb04bb)) (q (w 0x120a0b2c595180a 0x287c272437b8bbe 0xe2e2a6862507f2 0xc921e8c4b1054d) (w 0xc921fcc38f03ce 0x9642b6441d83d2 0x46417a88208907 0x8c40e818d0f8a))))) (q (q (q (q (w 0x208c2d28163104a 0x140c08c818289cb 0x1e743af88ee8307 0x1f1417a811b022a) (w 0x14a424f84a90eda 0x28742af85611042 0x8c40e882d09ca 0x16940b188251062)) (q (w 0x62c69144e59046 0x4d228fc81d0fc6 0x20b41a3824718b2 0x2d7a2b6c023103a) (w 0x1656049807b0332 0x13722b6c56d0f39 0x1a400e848f0982 0xe42058b470256))) (q (q (w 0x1bcc41086811046 0xd7c17e83928b77 0x15b430c859485fb 0x147c2dd82fd17fa) (w 0x20cc54b867716fa 0x2084294849d093e 0x157c2b080bd0f8a 0x1f8c0c589b7143a)) (q (w 0x20c40b1882509ca 0x20742d28823105a 0x1a0415c41638046 0xbf634886770d9e) (w 0x1984272c4ff1041 0x16942238681168a 0x944cc88208a3f 0x1a042d2851f0186)))) (q (q (q (w 0x6745f988208187 0x13960b1882709ca 0xee42cd83990291 0xaec15f8283050e) (w 0x207406780d716be 0x16740b481648a3f 0x278c01580270b3e 0x19bc27e4027811a)) (q (w 0x34024804d105e 0x255c1de4027804e 0x16bc06a862304ce 0x1262d283f7006a) (w 0x13f408f811d0f39 0x19a433785790092 0x24c3c9898d0b3a 0x17ac013851f005e))) (q (q (w 0x484340856f09fe 0x20744bd87c50366 0x169417e883111c6 0x12cc4728024804f) (w 0x1f1401385670976 0x20c4340881d12f6 0xe1a013c0c30b4a 0x9c1b48821068e)) (q (w 0xbf4419881d0242 0x25a4669823c804f 0x14040d7856f0306 0x169427280270fc6) (w 0x58c41386810046 0x2e2407187e2804f 0x208427f88f70202 0x3102017c65d0d02)))))) (q (q (q (q (q (w 0x210c53f404989fe 0x1f1402485eb06d2 0x208c013867b005e 0x20cc011881d0b4a) (w 0xfc40b1882705fa 0x9e4118163104e 0xbe34984cf0a49 0x23604980fd02dd)) (q (w 0x209a061c36f1045 0x9e42618051194e 0x5964118163904a 0x13fc12c87b1165d) (w 0x1a0c2ef857f0a46 0x4459741698812 0x86425f40118d06 0x10cc62684910052))) (q (q (w 0x1ec20c1c3ef1666 0x60c3ce881b17a6 0x1a0c2ef857f0022 0x460b48409053a) (w 0x60e4848cdf0049 0x140c3f180c31066 0x209c40e857f0022 0x177c011816502d2)) (q (w 0x46013882b1042 0x44061c37b168d 0x20ac41081650812 0x10240614011804e) (w 0x177c2bf8182804f 0x2aec26c4027804e 0x5a441380271066 0x1a0c2bf85df0812)))) (q (q (q (w 0x24044df40279046 0x30641cc80e08187 0x9c41041698aa6 0x60e51884de804f) (w 0xbd20abc1570775 0x6343f187c50232 0x29ac1df42198316 0x2f04413818d123e)) (q (w 0x127462682590f8a 0xa2c31b42679062 0x300c36b428b8c2e 0x101400f8b450516) (w 0x197413383ef0cde 0x8c40e866b099e 0xa2e013882b0d02 0x1ec3f18ba10f89))) (q (q (w 0x10bc080805b00fe 0xfbc133828b09ea 0x19ac011881d0d02 0x99e013882b099e) (w 0x1344133891b07b9 0xdc21383de84cf 0xfbc33d81eb127a 0xdc04e801e806f)) (q (w 0x99c2798bdd13be 0x20744198be10d02 0x2f7408e879d068e 0x8c13388f70d02) (w 0xbf45da8826806f 0x40440e87e3006e 0x23e4133802311ee 0x11f41d0403784ce))))) (q (q (q (q (w 0xa2e4168cea84cf 0x128c41842fd9046 0x20740c5855505fa 0x13fc41387e30046) (w 0xbf600880370a06 0x158c294852f1221 0x1384008882d05fa 0x207427f88270316)) (q (w 0x208c28187e30046 0x2f040df42fd806e 0x20cc133883111c6 0x9c41184810dd6) (w 0x209c3f18023103a 0x4401b850309fe 0x208c0b1882105fa 0x267c02088f28023))) (q (q (w 0x137c22d8cea804f 0x3bc2bb879c806f 0x65c28185b501f2 0x23d441240418232) (w 0x2084020816484cf 0xbf6240803682cb 0x5943f1818b0abe 0x208c0088527105a)) (q (w 0x158c10c826682cb 0x2084008852702ca 0x31413c41659046 0x594411882504cf) (w 0x13d42a3801e86df 0x140c08c88330586 0x4429387e31392 0xdc1b781651042)))) (q (q (q (w 0x20b410c85630902 0x208c41080110a4e 0x8642af416586de 0x44293836f02ca) (w 0x209a0b2c73f1042 0xd1a10cc16505aa 0x14f401242d58046 0x59441380110a86)) (q (w 0x13fc08e815c804b 0x5944138219104a 0x23fc67689591042 0x150c29e8025003e) (w 0x209427f801105aa 0x20840b288270432 0x20cc0118914823b 0x209c00885270a8a))) (q (q (w 0x2ffa08ec11d02ca 0x23fc08a879d07de 0x14f4012801f095e 0x13fc08e84fb0a86) (w 0x5944138219104a 0x1e72008c0111042 0x140c08c85b50896 0x2fa012cbf1035e)) (q (w 0x140c07b8a3d0682 0x26ac5c18b2c817f 0x1e7208ac5030022 0x2fc08a840b079e) (w 0x140c41486031066 0x17a441880230d02 0xc3205fc9290022 0x214219840b1746))))))) (q (q (q (q (q (q (w 0x1d9452783e10f8a 0x209c28180111052 0x20ac05f881d004a 0x17a4418802312ce) (w 0x9602089290022 0xda4307875313b9 0x65c01240bf8a62 0x20cc301860e804b)) (q (w 0x20a402081050a7e 0x9429385030022 0x10b2012c73f1062 0x1dac00f82b10bd2) (w 0x13fc00885430a7a 0x2b0a020c4ff1802 0x113441588330b96 0x12ec12c8bc10a46))) (q (q (w 0x20a427f8041093a 0x8c40e88310022 0xa941a582128083 0xf043238645037e) (w 0x4560c5856119f6 0x4545e089951899 0x158c29885291066 0x20c4008882914be)) (q (w 0x209c011881d0316 0x943f188230082 0x2874145411d893a 0x1f8c40e818b1046) (w 0x55c5de8a3482bb 0x123c1978c450982 0x134c1ff81010f86 0x1cc43b68763024a)))) (q (q (q (w 0x13341ba815d0a52 0x44414882d0af6 0x62c4118a1d09c2 0x111c34c87e3103a) (w 0x1f120abc47d089e 0x18c40b4849b015e 0x47434081571056 0x209c418801114be)) (q (w 0x94011881d0082 0x1af41c94157880a 0x36463e415d86be 0xafc5e082dd14c2) (w 0xec29482d3022a 0x4944f9812b087e 0x44414882d06b6 0x1cc206cc18b1046))) (q (q (w 0x1bbc2b0863f0912 0x164c294806905a6 0x494095843f0076 0x319c35d8601143a) (w 0x55c29f815d0cf2 0x62c414882d0d1a 0x4452f80d91046 0x20740208827023a)) (q (w 0x943f188310046 0x2f458d8d1e81b3 0x62c50e86030dd6 0x45406c8832822b) (w 0x8c40e8041104e 0x208c0088829105a 0x20c401287e309c2 0x9a442686b88023))))) (q (q (q (q (w 0x8e2a286cf19a2 0xf02008c0111041 0x137a012c0b90176 0x440b140418d42) (w 0x113424140119046 0x154206cc4ff0d9e 0x32ec4b141158a76 0x4208ec68d0a8a)) (q (w 0x1a0c41a4157867e 0x150435986b882bb 0xce40f0831c82c7 0xe4c33c8bca82cb) (w 0x58e0b182a682d3 0x84e35a8adb0d6d 0x1faa10cc3691089 0x11f43f8876b0092))) (q (q (w 0x1f0439a8943152e 0x190431f82dd0592 0x2b72024c7f7130a 0xddc2ce428b935e) (w 0x29cc4eb42a587de 0x10ea169c7fb0f82 0xb5646e8b070f76 0xc3608181070db1)) (q (w 0x280c093803d073d 0x15f438d8723061a 0x1f4219fc2fb007b 0x9921b7c7cf005a) (w 0x1e640fb81fb154a 0x136c545864f0cfe 0x71c33b890f0a4e 0x1af449f83a90842)))) (q (q (q (w 0x1b4434c889f13de 0x228c2ee8889071a 0x6b442941f7875e 0x214c19d805484cb) (w 0xdde1d7826584ca 0x3ec19d81ad028d 0x95612a801086f7 0xcec1bd88671265)) (q (w 0x25942cb437b9242 0xe1e280833b0372 0x90e33c82430641 0xe1c402892112c9) (w 0x68419d837706f6 0x196c338832086f7 0xcec468887a870f 0x78e0f18010873f))) (q (q (w 0xddc1bd81a1073d 0x14041ab8144873f 0xdec08d839f0372 0xc820dcc3770676) (w 0xf321abc65d0ce6 0xcec0d088670752 0x219c309437b857e 0xe860e280f3073f)) (q (w 0x23521cfc0f9073d 0xe0c06888dd091a 0x3ec49982e10f0a 0xe0e08c81a10676) (w 0xcec170881909f9 0x4e411e43bd8232 0xe0c045804d077a 0x1ac1d087ae8117)))))) (q (q (q (q (q (w 0x71420983830116 0x16c1bb837b0452 0xc1c191406b8022 0x177424c408b81e6) (w 0x1ae00883af00d6 0x1f3c53c8ccd1119 0xc8e4a384f48273 0xcec1bdc50308e5)) (q (w 0x29721c1c06b06ee 0x279c41c43a18676 0x6140db8563077b 0x3e443b85310742) (w 0x6e41bb806b0706 0xb5c33c897280d7 0x1dfa035c33b00d6 0x1a541ae813d01ce))) (q (q (w 0xf3449d823b060a 0xe7c0b281db11ba 0xcec07c8867035a 0x282035c37700d6) (w 0x251c27c40a181e6 0x1fc40c88c681cf 0x3ec00681430052 0x1341ab84f880ff)) (q (w 0x44a026c11b0286 0xc82079c06b09c2 0x97a089c6590cda 0x71419d85d70b5a) (w 0x243d0411b835a 0x297c0ed816505aa 0x42e489131792 0x46c0254009911a)))) (q (q (q (w 0x184c1c385a90012 0xc8433d824305ae 0x11e2004c06b0676 0x16a461c406b8bba) (w 0x2e6208dc33b0226 0xea43bd8bab0506 0x184c4b7833b01e6 0x2608d8009060a)) (q (w 0x3222079c5dd0001 0x219c004411b83f6 0x50e2e880008013 0x42004c0f90011) (w 0x944008407180e2 0x6de306859682cb 0x339a0dcc0fd0649 0x41c63e423b8d1a))) (q (q (w 0x90e092812b0206 0x35c2908469001d 0xf240b78167122e 0x31a0b3c0930786) (w 0x19940b740c78a02 0x149c246834c84a3 0x180c51f86a90d0a 0x1f4402887ce84bf)) (q (w 0xc8625d870285ab 0xcee3e0818b0fa5 0xd5e0c3818d0fe1 0x2b8a1aec68d1261) (w 0x14c426f41a98352 0xe0e340856486ef 0xcea082c5030209 0x6ac5d2433b86ae))))) (q (q (q (q (w 0xe860cc850e873f 0xf2a03bc07701bd 0x19e432a40df89fe 0xf2e280842a8787) (w 0x22fa0fec50303f9 0x17cc11843cf8d02 0x3ae28180ea8463 0x105a08bc5d3022d)) (q (w 0x17cc3c543df8d02 0x104e1b4861087e3 0x224a178c5f105e1 0x19fc2c744178b9a) (w 0x6f62ef81bc884f 0xd3200bc199002d 0x175c630434d8332 0x1e0e580068857))) (q (q (w 0x345a1bac57b06e9 0xba4008442d8d32 0xbae175801085d3 0x420edc1db0021) (w 0xbbc00842e385c6 0x10be2f0801085df 0x42223c5e50021 0xce4008445b8bc6)) (q (w 0xb9617280108673 0x42122c2450021 0x21c00840838106 0x2260448010810f) (w 0x4203ec07d0021 0x1b4008407980f2 0x1d603a801080db 0x420f0c1e10021)))) (q (q (q (w 0x8fc00842498492 0x81e1038010847f 0x42104c2090021 0x77c008420b8416) (w 0x7960f2801083bf 0x42040c0810021 0x8b400842418482 0xcf619e8010845b)) (q (w 0x42126c24d0021 0x94c008424b8496 0x46127801084a7 0xd1a107c217041d) (w 0x85c2f6424f842e 0xd1610b8344868f 0x167a10bc2170681 0x10ca1a0c67b03c6))) (q (q (w 0x252a219c5030112 0x10453f447382ae 0x1ac2020c0c30b16 0x30e2b1848104da) (w 0x157a136cb1b1221 0x6c18940c38186 0xcec0954127824e 0xbac03c80d68907)) (q (w 0x3f41fc4095812a 0x3821fcc66d0cb2 0x122a24dc3ad0c66 0x5c43fc8175071e) (w 0x202c2ff417581fa 0x12be68686e48917 0x12ce27e841b09ed 0x12fe347838d0a31)))))))) (q (q (q (q (q (q (q (w 0x44438d800303ad 0xd841b386e70dc6 0x80c18883130e9a 0xe17d83310666) (w 0x60433580350ac9 0x464340811191aa 0x85c0444203832e 0x10f20a0c141027e)) (q (w 0x291221ec1e507de 0x10e19a899f0086 0x11e06b804701a5 0x34e36484e90d8d) (w 0x88627082210f31 0x1e0226cc36712a1 0x19dc30b899b03be 0x13a608088f289cb))) (q (q (w 0xf040c281190f45 0x2ff227cc8af05b2 0x189419644fb8a7e 0x180c2e785b10392) (w 0xe742e981fb0af6 0x19ac46a450f8736 0x194459d8b148a33 0x7ec5b88ae70c46)) (q (w 0x4b433980e68a3f 0x28418e831f01f6 0x3ec0f0831c81cf 0x14862688946825b) (w 0x150e12a890702c9 0x9c22a8c45d163d 0x2f1c113455585c6 0x15d418481328acb)))) (q (q (q (w 0x59422d85068267 0xc26486893f038a 0x24fa283c08910f5 0x404184456d8042) (w 0x55c2708009075e 0x253c3c843098a0e 0x222a2b7c6030c52 0x15fc2e183f7186a)) (q (w 0x11e22bac67f085e 0xc26184857515e2 0x4040d0815f0279 0xc240f9820b1406) (w 0x57e00481570a0e 0x24fc35e8365000d 0x22bc035815e8613 0x165a0afc4790e0a))) (q (q (w 0x1c403e82410116 0x1bd4497858c8117 0x2f844584241859a 0x21542708497059b) (w 0xe3c18e450782be 0x9322bac1e3067a 0xabc15a824b0116 0x15d43fc82710d8a)) (q (w 0xb843c28937039e 0x1b5c0f1833d1032 0x57c07c84e1092e 0x22e45385070cf6) (w 0x57e1b189610321 0x1ae457806b0115 0x9bc3b28d1b100d 0x2b1c320878f0462))))) (q (q (q (q (w 0xdac1d983b70e66 0x22e30185d71686 0x22bc03585d708f1 0xb860368b4e80d7) (w 0x223a1dbcae1092d 0x105431d44798236 0x7ec4e94507841a 0x4c00a8d1c8aeb)) (q (w 0x3e2a0853b001e 0x13d2009c11d10a1 0x36425a84ff02e2 0x105a00ac0df04d2) (w 0x5c63e1890b0f66 0x105e42583cb054d 0x1a5431982e904e1 0x12d636386c907a6))) (q (q (w 0xf2c15383a90871 0x31c20b43cb818e 0x1e3421c82a68a77 0x25c17582948873) (w 0x166a2bbc1df0a83 0x15f633b861903be 0x1c6038807d0b2d 0x22622c6c00110f1)) (q (w 0x1634444406b80d6 0x163c00088768b1f 0x20ec1dd458f8556 0xe6426c899f004e) (w 0x9e46082470406 0x20c26cc5e70021 0xafc3e68581038a 0x306400181f3127e)))) (q (q (q (w 0x80c1cc899f077e 0x4840138b61110a 0x9e44084e105f6 0x20c175858109b1) (w 0x21fc3e68b610006 0x267c0f9893f038a 0x63446a83990ff2 0x48408c8027030a)) (q (w 0x220434084e105f6 0x9dc45640278d1a 0x9e013884e84ef 0x80a26cc0c5110d) (w 0x2f8444b42038732 0x9c42784d90b2b 0xaac2c6402790f6 0x9e013858e8b1b))) (q (q (w 0x4640cf80f90279 0x19e463387cd0106 0x21e4442833d0d1a 0x4f22c7c2ab0002) (w 0xef4041819f0852 0x10a619e81210ac6 0x1eb42d4c1db0e9d 0x46421481850f46)) (q (w 0x163c36b82d70a62 0xcf4155800110f2 0x21ec427802710ee 0x4941b382fe804f) (w 0x1af40c584ad09de 0xbec43f87eb16c2 0x9c427888105ff 0xe143fc442990f6)))))) (q (q (q (q (q (w 0xe1634084f511aa 0x165c17c81e10649 0x40408f83330cca 0x16fc067458f81de) (w 0x165c02d8a070126 0x40408f81290cca 0x1a3436688d50576 0x3bc1c986810cf2)) (q (w 0x1a1422a45ad8332 0x16d61cc83b30d8e 0x1fe42c782eb0709 0x1f342d681990732) (w 0x1a3433c839318ce 0xe16155818b110a 0x221c29887610179 0x21e40c58a1d070a))) (q (q (w 0x143400088850fd6 0xaac01388810852 0xe16242890a804f 0x336423289cf1286) (w 0xe7436686230c7e 0x10a628883990736 0x9e427802710ed 0x12740498079019d)) (q (w 0xaec08f86450b2e 0xed436688d50c46 0xed60c286810732 0x30a013c02710f5) (w 0xa9a061c3690a62 0x2322232cd0b171e 0xf8426f45119206 0x29622dfc5310b77)))) (q (q (q (w 0xb1c14c833108be 0x12e439a839d077e 0x330c5d885630902 0x14c42c28af50abe) (w 0x344c1e384de8533 0x15ca163c531137e 0x203c66885450922 0xb3c1ef43c78d9e)) (q (w 0x334424a85531242 0x14443c8887101e 0x1f340d983c6859f 0x213c16787eb03e2) (w 0x221c1348399110a 0x16ba0d9c05110f2 0x194409b898507f6 0xc5429a827d150a))) (q (q (w 0x272453f84130622 0x221410c80b5095a 0x21fc1558369078a 0x4de013884f0366) (w 0x169a0d9c33d00e5 0x1f468e42cf82d2 0x3e40d78c91028e 0x5ea03ec33d0a02)) (q (w 0x19940ad80b1023e 0x2ac15340b186fa 0x2ae02380d50132 0xd4627415b8642) (w 0x1a0446a81810cd6 0x25c0548270806b 0x34842b3804701aa 0x1b40ad844f1096))))) (q (q (q (q (w 0x1e40b940478d02 0x3bc08f8d1d002e 0x56e08f80348153 0xd20b9c665033a) (w 0x307c04a40a98152 0x5cc054417b8a7a 0x5ec68e40a9833a 0x11a0b9c09704a2)) (q (w 0x1fe41d5817305d6 0x11e0ce80ef0152 0x165a0b9cbd51081 0x4643c18a430822) (w 0x2484225833d0346 0x1fe2188c8790aa6 0x1f3402380a9071e 0x4dc18887eb12f6))) (q (q (w 0x14443c8885109e 0x112c03e40a9804e 0xecc691803480fb 0x67402888790732) (w 0x7c402387cc8623 0xd7c03e87eb0622 0x213c44288790152 0x21dc0138051026e)) (q (w 0x11e00782b8804f 0x1f619e85a90bfd 0x6b4054c2e90805 0x1b440ab8473071a) (w 0x9360f9824c826f 0xea40d081190221 0xae601381118d02 0xafc17482e30515)))) (q (q (q (w 0x2b84458428b879a 0xba417185fe8623 0x219c1d4819b079a 0x2b8444343ab8672) (w 0x2a4a1fdc02707bf 0x18242b6864f011e 0x343426f84db0082 0x1264201c53113aa)) (q (w 0xf32208c2fb10f6 0x1f3405182ef10ce 0x1fac29889790752 0x104419c887b0932) (w 0xae41fd887f075e 0xf5a155c0270556 0x1b4c0da88670152 0xba42aa40a98672))) (q (q (w 0xea436383d30d2a 0xf5e19c8c3c8573 0x1af41af81b50571 0x1a041eb82b98da6) (w 0x2c52013c2ab004e 0x1a8467c42ab8c46 0x13ca1ebc52b0a66 0x9c43b43fb8cd6)) (q (w 0x1560d68054804f 0x9c2c6441182ae 0x237467e402790ee 0x1b4c4a582e905c6) (w 0x3dc191444f82ae 0x3de281812f01e2 0x5041618449054d 0x140c082891b0232))))))) (q (q (q (q (q (q (w 0x9c191c197025f 0x46416182a688bf 0x275a161c503020a 0x27dc53b447385ba) (w 0x28dc2bd808f153e 0x273c024449585f6 0x12542b683d50e12 0xd84679872f0e3a)) (q (w 0x1fdc06286bd0e4a 0x12650e82fb16c2 0x15ec26381ed1a19 0x1b9c0f6c003056e) (w 0x1243a68cf30766 0x1fdc3fa8b610d7a 0x12617d84e10ff6 0x1cbc24a82471181))) (q (q (w 0x293c46242b78e4a 0x1c6c1ca82b70be2 0xc3401d810303de 0x12b409581250486) (w 0x126024818b09de 0x22f449742b798be 0x28dc15f85cd077e 0x16c38d86e504aa)) (q (w 0xc340e281070206 0x24fc09287250256 0x172415b818b09de 0x1261a182fb0092) (w 0x27dc244838503ad 0xe544bc89b70e36 0xec0818243061a 0x9ec095812509de)))) (q (q (q (w 0x92a15bc6bd127e 0x1fe44cf82eb03e6 0x40446a424b8732 0x1a643468355061b) (w 0x12e420188608973 0x6243e480870496 0xbec42f82b7030a 0x71435e885b10b2)) (q (w 0x1243f38c6b127e 0x1261a18681004e 0xc32201c56b0249 0xecc04388f30496) (w 0x1cbc20181850676 0x22c41b381c50d1a 0x2f8435e893f095a 0x22a442a87f116c2))) (q (q (w 0xbec1a180491156 0x126340802708be 0x4ba00ac6cf0029 0x4be0138049035e) (w 0x162c1f48b7303ad 0xc5453f853504fa 0xda44e48413016a 0xbc12c89a48497)) (q (w 0x149c18ac19d04fb 0xda439b80b50cea 0x1fd43fd87fd16c2 0x13a205ac2fb002a) (w 0x32420184f50766 0x2d840ce802f0e5e 0x1af425688c306ce 0x144417d80b517c2))))) (q (q (q (q (w 0x12409784ff002a 0x130466240b5804e 0x4be29385fb09b6 0x9c05a8681062a) (w 0x3dc0a040498092 0x4640cb8503028a 0x100c39740b58112 0x1af41b3836101ef)) (q (w 0x2d43f6818b048e 0x21444488027112a 0x165205ac0491116 0x1244288027002a) (w 0x210426f4015816a 0x74c2b689cf0e12 0x1cbc38e893f092a 0x12650e82fb16c2))) (q (q (w 0x1240e983b10005 0xda4000893f092a 0x2d84397871d19e6 0xe1b0836705f6) (w 0x1b9c00183b303d9 0xbec5b0874d19e6 0x1af4000889f0242 0x1fbc0c582b68007)) (q (w 0x228c44e889f0006 0x228a001c0011132 0x230a024c8af04ce 0x17444548799018a) (w 0x22c2001c0030092 0xa024c4970496 0x9644b54003802a 0x13542d340b5889a)))) (q (q (q (w 0x1af40a0c35f06d2 0x9a0a2c0511136 0x2f9a0f6c6cf04c2 0x2d942578513098e) (w 0x23c3ac84d319e6 0x12b451082fb0d7a 0x15ec2d381ed0fde 0x11640a2821907aa)) (q (w 0x51602888a3113e 0x5140f6c5d11145 0x54001845900a2 0x319416385a68007) (w 0x33c440f88550b92 0xe00a8003090e 0x67c17986e1054d 0x1fe430c8540828b))) (q (q (w 0x71400c88fd028a 0xbec446893f146e 0x99e30c857684c3 0xd84397871d04c1) (w 0x2df435e835f06ce 0xbec5b0888d1122 0x9c44a8c670f9e 0x223433b868d111e)) (q (w 0x13240a54261912e 0x29c437286c3119e 0x1d34397870b05f6 0x2d8444886bd06c2) (w 0x98417d828f04de 0x22245f0888b111e 0x52e001801510a2 0x1fb40c588ed1111)))))) (q (q (q (q (q (w 0xc428888b0296 0x9642b94015802a 0x151465a819d0297 0x214401385950d9e) (w 0x225200ac0150006 0xc44780150ba2 0x594154837e8007 0x111c0f1825501ce)) (q (w 0xcf428180890cf2 0x17fc40582a6802b 0xe4c5be8267132a 0xde212cc68d0d02) (w 0x3540bf84b1096e 0x2c5446a82bb023e 0xeec1e08399057e 0x1d92130c1990d02))) (q (q (w 0x1482179cb1909ae 0x46411e88f900fe 0x1fe2818681020a 0xc0138105867a) (w 0xc562058be2847b 0xc7c18e86730cca 0x1d741f28242863b 0x4ac00d82428763)) (q (w 0x13f40a9848e8777 0x7429384dd0982 0x4ac1218ceb0032 0x1f0412c87f282a7) (w 0x54c30b8bfc87cb 0x49467581010a4e 0x744d48a9e82a7 0x19e4095824302a6)))) (q (q (q (w 0x19920a9c393003b 0x2d5c1538a070742 0x1f5406580870332 0x54a065c3930cf2) (w 0xf94065818b143a 0x1a346338681132a 0xf841a041538cf2 0x165c08f84b287cb)) (q (w 0xc1c1a0c341130e 0xfa622386710ce6 0x251a1d8c3bb0761 0x13044c484fd0032) (w 0xc045de858f011e 0x2a7c1308c790736 0x19e43468681143a 0x3bc1c9857b0eb2))) (q (q (w 0x1874153408f810e 0x25c14a8b570777 0x23543fc81db05d6 0x23c1dac3b50b1e) (w 0x1a3434080870332 0x265407783930cf2 0xcec1d887c0811f 0x8f40138153011e)) (q (w 0xc33c868d18ce 0xcbc1b98a2c811f 0x62c3b18743024a 0x17d43fb85b116ce) (w 0x1104131825b0be6 0x14a440641538002 0x25e44bd86250502 0x1fe212dc473149e))))) (q (q (q (q (w 0x6643638b45176e 0x19a4335834084c7 0x1f7c043834184c6 0x1a0445d844704b6) (w 0x31e212dc0ef08c6 0x104e4bd81f10736 0x287412d857b0762 0x118c36b818b048e)) (q (w 0xc0138153011e 0xa044e7408f847a 0x188c48f8641094e 0x91c1cc839b162a) (w 0xd5c4bd81f105ba 0x54c12c87d282a7 0x1fc4458868d114e 0x15ec3ac841282a7))) (q (q (w 0x151c04c847a84b7 0x12cc24787f9083e 0x130446a84fd09ee 0x31e41cd8bbd0b1e) (w 0xe4c4ca819904c2 0x21c33c868d0d02 0x15ec45588b106af 0x26541da44138fa6)) (q (w 0x104c0c280f50726 0x1d6412d87d3010e 0x1a3433c81530af6 0x23c45588b10fe2) (w 0x8f43408003004e 0x4ac3ed8242811f 0x96406583570c9e 0x62c3eb8247132a)))) (q (q (q (w 0x1fd4346867918ce 0x23c45488bd1186 0x23e0018027047a 0x54e19e819703f9) (w 0x204a11ec18d1729 0x14c457a86990d16 0xddc33483e484b7 0x1fcc043844704c6)) (q (w 0x1a0412d818b0676 0x1d64074437782a6 0x3a62bd88110042 0x62c38e82471465) (w 0x841b587f503aa 0x180c35480e91616 0x2bd40a98377163a 0xdde34c85310d16))) (q (q (w 0x199415d811f02a9 0xd7c1cc83250d92 0xd020aac97b03e2 0x21c223868101de) (w 0xfa40aa87d30683 0x78c33d81050fe2 0x1a6436b83770d02 0x1f4c043826282ab)) (q (w 0x1a140a987f112f6 0x2d0c5d780e9147e 0x22a40aa88a70c06 0x1a6436b83771156) (w 0x1a040018027011e 0xcf400a81fc811f 0x13f42608788802b 0x17e08f810300be))))))))) (q (q (q (q (q (q (q (q (w 0x2ed409580390816 0xfa419287dd0cca 0x62c0a9c39304b2 0x22e40f180150ff6) (w 0x5646686810cf2 0x17fc300880b09f5 0x1a340e281db100e 0x5c20aac3930cf2)) (q (w 0x2db41cd892f08c2 0xbcc21f4171945a 0xe6c5de8cfb098a 0x1f740b8826398f2) (w 0x13341ba8a9f06ae 0x15ec08287fb0316 0x5400088c1118a 0x2a7c266826285e7))) (q (q (w 0xb7a131c57b0316 0xf04516817104ea 0x13341ba8a9f04c6 0x2324231857b0316) (w 0x400a82f31186 0x6141af8c52802b 0xcf40fe80e704aa 0x19ec073c0890a06)) (q (w 0x22e43fd844703c6 0xbf405e41718d02 0x1a2c0b8818b0dd6 0x1fea0b8c6990a62) (w 0x27431c4105820a 0x10c44a3801f03c2 0x4140c5843e803f 0x1a64298868b02e2)))) (q (q (q (w 0x9c04788af002a 0xb9c03f40158006 0x2ff2047c0c100ff 0x14a448884891606) (w 0x12a44db809d8a4e 0x450e801d12f2 0x216c42a87870cf2 0x62412c87c8803b)) (q (w 0x21543468681003a 0x26dc2c98068803b 0x2444379812b0c02 0x149c29488a117fa) (w 0x28743c386790002 0x7a034c85b10aa 0x21c00fc815048a 0x137c3e4849d07c2))) (q (q (w 0xc7403489790ac6 0x2a7c4ca80ef02aa 0x1e1c33c868106ea 0x7442b857b10aa) (w 0x191c15f82e080d3 0x187c30081c30cca 0x19e4293855b17fa 0xf8400f4105830a)) (q (w 0x1c842ae82f7093a 0x21c42d84451222 0xf8c59e401f81de 0x18941c2855c82e3) (w 0x2b4c0b8801f093e 0x55418e810516ea 0x1a40c487c9132a 0x1e1c00e88570af6))))) (q (q (q (q (w 0x21843468679011e 0x215442c86810002 0x7e03f87e6803b 0x25e43e4834110ad) (w 0x1a2407440698a62 0x2c743018a170d52 0x14c436b801f00d2 0x216442d801d0d32)) (q (w 0x9c00a885f10aa 0x25dc0aa40158006 0x226c00ec33d0e02 0x169a00fc0010366) (w 0x6cc44d801f1652 0xc9200fc0011132 0x81c36686650cce 0x17fc1728011056a))) (q (q (w 0x111c0f182670ff2 0x21c1c986790d1a 0x1a41d8889a80d3 0x1a3433c8c670fa2) (w 0x169a034c0010316 0x1fbc0c5806904b6 0x33c40018027003e 0x540008899113a)) (q (w 0x5600080151146 0x10f200fc161004d 0x2fbc1a886650102 0x14b4350884080d3) (w 0x1e3c3ab864680ff 0x16ec2ce408f97aa 0x1a62238068820b 0x1fc04786010209)))) (q (q (q (w 0x25ec16e810906c6 0xdf4192407f848e 0x7846458ced079e 0xd4433280c9054e) (w 0x6745f98bef005e 0xc013810589fe 0x6bc0ac4155802a 0x5662828089067a)) (q (w 0x25c06a82e50bfd 0x35604386df014e 0x19940b0c43d0b2d 0x111c04380f501aa) (w 0x1fe0c3807e82e3 0x1fc16a84bb02e1 0x227c0ce844703c6 0x165a03fc5a70002))) (q (q (w 0x3d406a86650bfa 0x25ec16a84bb010e 0x2d0c1f081c501d2 0x226c3018873175e) (w 0x5a42d3819d00fe 0x228c00087ef113e 0x554678889d02b2 0xc0138001002a)) (q (w 0x17240738026802b 0x19ec0f18c6b0d02 0x1fe00180151226 0x4ac4a3803900bd) (w 0x1f5c07e8665176a 0x78c1c98259064a 0xfa4077818b0cf6 0x25e43eb405f8d02)))))) (q (q (q (q (q (w 0x77436b85310682 0x244c63585d700be 0x1fc62f85d11152 0x17e00a8003004e) (w 0x1fe00a807f18bd 0x1a0414c815303b9 0x19ec0f1818b10de 0x1fc63588af1226)) (q (w 0x54001802700be 0xc034891280bf 0x17c00f8027002a 0x5941038542803f) (w 0x17e044833d0e9e 0x1a601681ed0f31 0x22a403fcc691139 0x228c462845081cf))) (q (q (w 0x17c62f80e70ba2 0x169c48981e30b92 0x54001802700d2 0x1d6c42a40e7803e) (w 0x7b422c415390a6 0x5400f80e700a2 0x319c12c87ce802b 0x25ea00fc67b0d1a)) (q (w 0x1f3c52789790d42 0x7c44b86d70682 0x111c0f1805f0fda 0x22542e88003004e) (w 0x54428888b111e 0x2840268596803f 0x140c19e80f9025a 0x1f3a026c3930cf2)))) (q (q (q (w 0x1fb4633818b06ae 0x1a643468679009a 0x1a044488003004e 0x17442bd88510eb2) (w 0x13600a888f112a 0x28619e81ab03f9 0x62c51f868504c1 0x21c05087ed01d2)) (q (w 0x293c5d78b430f9e 0x223402688970c06 0x21440018027003e 0x223c44a85d11122) (w 0x9c08280151116 0x78c02f401f8006 0x64193404d888e 0x204447e852b0a66))) (q (q (w 0x65c44b813d0582 0x222c44a8891003a 0xe2c2bd80f9067a 0x9c044804d111a) (w 0x22542e888890006 0x7c00a888b111e 0x13653e87ec803b 0x2224428888b003a)) (q (w 0x58200ec015003e 0x239c06a86fb01ea 0x61c3e784bb010e 0x111c0ac87ed030a) (w 0x17e0ac87ed11da 0x165c40881e10c69 0x35407a88970df6 0x1f3c25d808711ce))))) (q (q (q (q (w 0x15ec4768185030e 0x17c44681590fda 0x21440018027003a 0x223c44a801f1112) (w 0x7cc0084003802a 0x55c044837a802b 0x1540138003003b 0xc0ab804b0286)) (q (w 0x743ad889c803f 0xc013801f1152 0x14429d80b2803f 0x7e001801f0da6) (w 0x77c4c788dd13d5 0xe5a02ac255038a 0xb8c13888cb0576 0xea40cd805505d2))) (q (q (w 0xbb42cb405f8d02 0x39e03a80810143 0x4202fc44700be 0x251c0c081e50566) (w 0xfac218843709e2 0x165a074c447054e 0x342c218811f07de 0x3a622380e9080a)) (q (w 0x7944c780ff14a1 0x11b4234859d038a 0x167a07fc46708d6 0x5240f283ef0cb2) (w 0x47c24885970d9a 0x1a0407f8465054e 0x2ac2cb40ff888e 0x2a22055c2ef15fa)))) (q (q (q (w 0x3a417482e30792 0xbb418c80ff0156 0x17c34083a90336 0x39c0138003003e) (w 0x124a02fc0270006 0x25c38682a7010e 0xf4c46e83a3074e 0xe3436882ef0362)) (q (w 0x1ff459487f281cf 0x344c02087d481d3 0x220a07fc2390312 0xadc27782430952) (w 0x2ac25b83d0820b 0x3a408280ff010e 0xea40cd82ed0632 0x244c340804b15c2))) (q (q (w 0x2b8459488c28157 0x2ae02580ab1166 0x180c196862501b9 0xc6c3ac831106ca) (w 0x22a445386bd06b6 0x244c02580ab1156 0x7c013800300be 0x2ae4327875880bf)) (q (w 0x7cc2d3899f194e 0x21c4c580110da2 0x7140c487d105de 0x24fc082835f04f6) (w 0x1fbc44f889d0d7a 0xc02583af0002 0x2ae02f801f004e 0x1744034807f03b9))))))) (q (q (q (q (q (q (w 0x17c001804b0156 0x22a40a1889880d3 0x1b441b285a680ff 0xbbc564898b16ca) (w 0x6243ac87d11572 0xd6c1ea831b06be 0x227444d86bd020a 0x111c00087ef113e)) (q (w 0xbec03f80690b92 0xc02583af00be 0x37a00fc01f004e 0x1b4c02880b3036a) (w 0x7e0018027003e 0x2ca02fc2ef13f5 0x21c12a406980a2 0xeaa059c2ef0157))) (q (q (w 0x15200fc003003e 0x111c17780870362 0x12a4277824281bb 0x33541b683d70ab6) (w 0x119207fc5d10d7a 0x6c404b809911ba 0x1e5407f8896820b 0x7c44780030096)) (q (w 0x604053821482ab 0x280c55c8101052e 0x441d481f3133e 0xebc35e893f038a) (w 0xc177801f1122 0x1f3c0d88027010e 0x1fb40aa89790b56 0x111c3ca8897003a)))) (q (q (q (w 0x12c00f82fb1116 0x1f3a0aac0270006 0x149c3f680e712f2 0x19dc4b18137097e) (w 0x9c001804b0da2 0x32b456e40e7803e 0x23744d78a2f04e2 0xafc17482e30952)) (q (w 0x6b406e80550f9e 0x1744223808902ae 0x9c001804b111e 0x16ac4e14055803e) (w 0x327419a82a101fe 0x225c02a87ed0216 0xbec44883af01ce 0xc025801f111e))) (q (q (w 0x7c44581551112 0x376227800280ab 0x24fc66a836d1471 0x49c15080e78d7a) (w 0x22240858c9d066a 0x3743f681b501be 0x1604013889105f6 0x15400988970da6)) (q (w 0x4e00f8003075e 0x1cbc361856f0665 0x180c314856d129e 0x4dc44488971022) (w 0xbec44883af003a 0x4c446857b0eb2 0x9c001804b0ba2 0x2d9200ec01f111e))))) (q (q (q (q (w 0x180c2b7894f1592 0x195c545402785f6 0xe344c582e90426 0x225c34686d10752) (w 0x24fc0e881d3004e 0x15ec44883af0eb2 0x743f68013111a 0x223c001804b0ba2)) (q (w 0xd7c1454013803e 0x4c1d5401d8d52 0x23ac1ed40038006 0xe0c11a841500e2) (w 0x65c08c865d0d56 0x7e07885968027 0xe7c04b813d05c2 0x158a013c1970106))) (q (q (w 0x15650e8561013a 0x1543e6818d109d 0x1c61de888109c2 0x4c01388850702) (w 0x12340cb897f04e2 0x21ec36b868d0232 0xa5423584bc804f 0x27604b80d70926)) (q (w 0x15840df839b07e1 0x63416e8c1908e6 0x221442780dd8f9a 0x9c4139809d077a) (w 0x4640cb838112fe 0x3c634685a5091a 0x21ea07fc66f0705 0x9c11f824901e2)))) (q (q (q (w 0xd72078c5c90dae 0x1af432e82a706be 0x8ec2db8383168e 0x213a093c11902ba) (w 0x22c20aac12709b2 0x229c4578219024e 0x10bc078815510aa 0x1c4175827081e3)) (q (w 0x65c009838112fe 0x1fac24d86d70232 0x3c41228155110a 0x4e43d85c90fd6) (w 0x14fc4ca84e5054d 0x126c42780c5110e 0xc009857f19be 0x197409d88f880e3))) (q (q (w 0x27c0138bfd02de 0x14fc153870d0c3a 0x25fc1388381132a 0x2f243f58119032e) (w 0x25d407f40278936 0x37204fc4e119be 0x27c01382eb077a 0xa3c0cb897f04e2)) (q (w 0xbec062887d110e 0x2f2424d87eb0232 0x221442780030b4a 0x21ec001801300e2) (w 0x23dc2608be68027 0x40408383950a26 0x62c5da8abf087e 0x1c600c89e8804f)))))) (q (q (q (q (q (w 0x22041ad80270d79 0x4842868071067e 0x213c43d80030b4a 0x9e443c40138026) (w 0x1c600980c5004f 0x1c406ec06b0fe1 0x36c43c40718026 0x1694009884f00e2)) (q (w 0xbac04e40138006 0xbc0ce816280e3 0xd7c44386cf10ca 0x4c00186bd17c2) (w 0x4c0288879109e 0x2d1c17c8c128027 0x242433b82a70c0e 0x10cc1f781b6813b))) (q (q (w 0x17dc105840908b6 0x31404e87fc81e3 0x7942c1409d8fe2 0x9c4267899d0b2e) (w 0x242433b857d054e 0x824105857f08b6 0x6c09540ff8bee 0x22c449f833f0316)) (q (w 0x3c404e80ff0496 0x15fc2fb8bb903e6 0x116c33f85a50b02 0x2554153409d8812) (w 0x2242818c470562 0x2b2a078c40908b6 0x19c44d086bb0d82 0x19fc2e185c50cb6)))) (q (q (q (w 0x1aea093c3810d1a 0x109c32e86731596 0x267c50183990202 0x14fc153812703e6) (w 0x49e4ca83810d1a 0x337c203865b0ea9 0x3a4346849b024e 0x116c3f887fb12b6)) (q (w 0x4ee04e80f10812 0x55602d80870905 0xecc201854f0e5d 0x7cc15f899f073a) (w 0x7140aa816504aa 0x12b435e893f04f6 0x2314497415d88b6 0x1b9419f899f0bae))) (q (q (w 0x40c08387c703e6 0x714092812b02ca 0x24fc0c5815504f6 0x4ec0ae8af10d7a) (w 0x116c2d2809d0686 0x3fc430409d81e2 0x19fc2bf82c71772 0x2043db413b88b6)) (q (w 0x102422d816515f2 0x1904020837082ab 0x7bc151829b0e8a 0x267c5018aa51572) (w 0x215c538815503e6 0x9ec0e2813b18e2 0xd0c17d86bd127e 0x3c43f3885f10b6))))) (q (q (q (q (w 0xc009809d10aa 0x19cc1c08aaa8083 0xa9c4ef849b0ff2 0x1a342be89090a7e) (w 0x15fc0628bb90b4e 0x4c024800308b6 0x7c37b409d8082 0x11cc1c087d111de)) (q (w 0x14fc20686230c66 0x19fc5dc85c30b82 0xe2200fc8a308b6 0x35c22482e505d6) (w 0x1abc25b80990742 0x1f44203853f13be 0x22432d866f18ce 0x4ee0cb868d1146))) (q (q (w 0xa9c2248b410711 0xe041cc8101171e 0x82c104899f1406 0x2ee400f853f03e6) (w 0x3142d381970276 0x7e001845b0002 0x228a09dc75b1135 0x4ec2eb80bf03fe)) (q (w 0x400f87ee817f 0xa3c12380f6803f 0x226c17d818b095a 0x444f88a3003e) (w 0x4c024809d017e 0x7e02081530082 0x1f94268843507b9 0x148c2048cdb09ea)))) (q (q (q (w 0x2f842d3404189fe 0x2fe4292814a8093 0x1a344328115033a 0x10412585a70d9e) (w 0x7c001801308b6 0x116c00f8041090e 0x1b32009c0030026 0x55c1e682e9135e)) (q (w 0x19fc2e08209145e 0xf7c009401f835a 0x9c408c897e813b 0x18cc51783cd05d2) (w 0x2fe0d68157003e 0x267c17481df0499 0x2fc07bc39911ba 0xcfa05fc57f02ae))) (q (q (w 0xef208ac313159e 0x18cc517828b00be 0x6b40ab867f003e 0x10bc07b842f0afe) (w 0x2714689401f82ae 0x3de08a87ea80bf 0x169402f8581003e 0x7e442853105f6)) (q (w 0x21a42eb80bf01ed 0x14c4442801f0b92 0x4c00185a5013a 0x28200fc87b05f6) (w 0x1ff419f805f8032 0x16042fb87950416 0x7c07880130b4a 0x2a941b8409d8006)))))))) (q (q (q (q (q (q (w 0x7bc57c874503e6 0xf541aa827b0202 0x1ff445d86bd0626 0x27457082fb1192) (w 0x4c22d8409075e 0x276001801f01e2 0xa92050c56d0079 0x116c176859703ca)) (q (w 0x2fe29885f70416 0x344c26f86030141 0x3a4050c2fb0a62 0x169404e8699017e) (w 0x7c07880130096 0x82c02f409d8006 0x16942c085f7007a 0x135c5f3403d85f6))) (q (q (w 0xd6c4ea88111a22 0xc4401e88a70c06 0x3c4025809d0fe2 0x7e0098003003e) (w 0x169c01ec3a91601 0x7c00980030cfe 0x28bc21d859680bf 0x79420689af04e2)) (q (w 0x5942e182e905c6 0x2762bf867f04a6 0x1ae035875b0821 0x1d6c45180a10fdd) (w 0x1fc406d88988143 0x7c02f806b0142 0x7e00980030b4a 0x10202fc6d30795)))) (q (q (q (w 0x19fc15c406b88b6 0x4e0018013003e 0x76c116834f0b2d 0x1c040968387060a) (w 0xe4c07c83c3026a 0x18cc02b401f867a 0xc140ed859704e2 0x4d4380812d070e)) (q (w 0x19fc1c980f90786 0x2ee407f40a1867a 0x2fe22d867f0afe 0x14fc10586650699) (w 0x2efc5dc85c30c66 0x3a6204845b0cfe 0x167c30083e111b5 0x78c33d80f78b36))) (q (q (w 0x7c16b40ff8afe 0x28200fc0030026 0xb5c00f80030026 0x260c317401f8026) (w 0x1e403885fe822b 0x6644f4849b03c2 0x1a3463387cd0726 0x22142e480718cf2)) (q (w 0x1e6443887b109e 0x133c0e7849b04e1 0x15f466f899b054e 0x19e433f857f03c6) (w 0x2f240388884825b 0x1e4096887b109e 0xc009801f0a1a 0x26540654071910e))))) (q (q (q (q (w 0x12dc4ca82a680f3 0x7140dc40cb8962 0xf84229859107ea 0x19c42bc80cb0862) (w 0x102422d808701d2 0xc03880bf0cf2 0x165a065c0130726 0x2a9203ac0750102)) (q (w 0x1ca40958c45040a 0x1c2454b876d1286 0x9cc03a843107c2 0x127c077849b0bfe) (w 0x91c50e8055093a 0xe4c06587c10676 0x102422d84e10b4a 0x19e43468c6700f2))) (q (q (w 0x7c0388003017e 0x21c21840818026 0x248c3ec849d07c2 0x319c03c80811106) (w 0x19e4346840908b6 0xc03880bf0026 0xa9c30e85fe8103 0x265424d8bfd08fa)) (q (w 0xd7c29385291222 0x25ec4bc89b7143a 0x256c45a80790316 0x19e427080810bae) (w 0xc03880bf0026 0x2ec1df4079803e 0x12843b6812b125e 0x11f41dd40818316)))) (q (q (q (w 0x14a405dc91117fa 0x12742b185610a4e 0x3a61f083e30862 0x1584293852f0175) (w 0xbac06b40bb8ac6 0x202096c199012e 0x127409687dd094a 0x9cc07487090176)) (q (w 0x265424d80750bfe 0x1fec0c5839301de 0x138403c88c51172 0x19e4204845b003e) (w 0xc03880bf0026 0x624254805480f3 0x31c43c380cb0f92 0x216c42f80c110ae))) (q (q (w 0x19e400f84e100f2 0xc03880bf0026 0x91c1cd8a3480f3 0xcec139897b03e2) (w 0x4c06585ff0fa6 0x2bc424d88a7115e 0x7c3f88071017e 0xc03c88551156)) (q (w 0x160c1058596803f 0x279203cc5f70cf6 0xb7431f87df0c02 0x24440df8489057e) (w 0x23242b185610a52 0x4b43ef4081943a 0x21ac040849d0952 0x2a2403a81db00f2)))))) (w 0x62c24d80ef06fa 0x118c43088b1119a 0x19fc038801f0dae 0x7e27080130006))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,1884200),(2,8560226109437932273733),(3,262469584605138265085242023954),(4,12953264180),(5,8412152194057900466201),(7,1139534415615680718),(8,8560081975006121230376),(9,5704687656),(10,8560081973904729767975),(11,84672328638516),(14,2743254388979426870340106634191361494512959528),(15,8265109724503202242600),(17,139104060448983),(18,364827307971584009),(19,117661166960725),(22,16979255381),(23,15101288663),(25,73753035317191153793925269),(26,8486470657790193172630),(27,32039928803547739469381657),(30,16980558017),(31,1013427577392660504),(32,1044962122244219081),(33,2150111225119655737751154788024324),(35,77380587615857228067299534),(36,138552826929205),(37,1581168),(38,684600475513421889),(39,104464813129863),(40,15100207189),(42,344406300591233976934822783931951700639776),(43,9076870068535266394247),(47,1040455223410696345),(52,123709421002837),(53,1040455223410761768),(54,79723788034088),(57,8449572657244570042420),(58,110510717607976),(59,882795697186939013),(60,571997517086023889913607782440),(62,95667779698728),(63,8486511197878252994645),(65,84122371432488),(67,110510650499112),(68,110511187370024),(69,2535581006945598152875001875120161),(70,8117414157132810461236),(71,20771479613851612010047423596588285996),(72,7674633752568625463432),(74,7674624745369370665000),(78,38552297681418297486517135130303201320),(79,1044962121573064857),(80,9335097463414444163112),(81,10805051408),(82,68725181653069),(84,123708010561576),(85,70125113957525222839164968),(88,968377834472120372),(89,70125113998062017532010536),(90,9445872500154570449049),(94,563003286044188704),(95,9335092958719467135016),(96,684615317376630808),(97,4612122914324849532960),(98,563003285440045109),(99,1013428127551463577),(100,8302016736099055493280),(104,106115557081140),(105,1153056760040767660),(106,62871558931734012356886568),(108,1139534415548571849),(109,459414994304696345),(110,123159664394264),(111,1153045214095024288),(112,1071983719941144766),(113,35735805804561),(114,4612194981816908029993),(115,37782843023089891017031684),(117,8523364150336397279385),(118,14363025563),(119,14429610036),(120,1040449724912705576),(121,62128246136873),(122,87970796412980),(123,604184865318429912086008791125),(124,10268876852),(125,84122639835188),(126,10000310324),(127,574474002143670978683668430888),(130,968380032824254605),(132,562985690569318417),(135,47832111587335),(136,1035946125218554009),(137,1130506872912248884),(138,33551602663466231273193518),(139,508963388110790697),(141,495453140527947798),(142,16980385985),(147,626467786099304216827773960245),(150,936843839980765224),(151,609134509560189683154757001280),(153,11651576007591641965542399065692101146550727784549346339520644),(154,139100570148916),(155,139101174177832),(156,564544183855834514370685730857),(157,1026938369496326229),(160,8449622213327239749685),(161,62129319895125),(162,918838787857105041),(164,15973769406),(171,106115288473640),(172,1013420427345035304),(173,8486470657790193172615),(175,20771337607261432429258640997132468240),(178,8560118003803140194344),(179,636359517689497831742335156357),(180,16980385844),(185,20771479613851007510280171775678873644),(186,105013494980660),(187,2535581007852403211568362258038825),(188,648579925502402585),(189,68010231593414176896229416),(193,73752924623181821686546517),(199,8032114009533835648090066039087128),(201,8818579578717122928664),(212,123709823779009),(222,623995532798255356058982228101),(223,508963938873499696),(224,1153060607592603709),(234,10773132750418941878276),(235,10773348923201055662084),(236,10773348927599370608644),(237,95118829191208),(240,90718635196456),(241,125905154768936),(242,125905155432488),(243,95118829854772),(244,125905692565556),(245,125905155432500),(247,218254736023556),(251,9335016377725934280745),(256,563003284902903825),(257,1035946125218226239),(260,127005338427432),(261,127004801294376),(263,95668719894569),(264,4169432579004298551318),(267,105565531840553),(270,117655261159509),(272,1139494275454263349),(274,508950741915131945),(277,1040455223410622617),(279,982955826990360416841556443142),(280,4095636594410358423596),(281,9335065932723589333078),(283,292768064666509353),(284,9297843639466133823521),(286,508960090381361169),(287,128105521127464),(288,14905446628855235551270),(291,62126769430560),(295,105565532651561),(296,8117414157132474925108),(297,8560118009300832550952),(301,4612194978517299503136),(302,980486293957030775506220613649),(303,4685632803991712634154520607686708),(306,963854438668697652),(308,139103322169534),(309,468430990793498671),(310,309517654729621308735352324172),(311,57181517570055),(312,12483674284),(315,508963937866719277),(316,8322211925),(318,1013430876867469472),(319,139103657795686),(322,1153059506068365489),(324,20771337609743962300750492118846324740),(326,4949492321115697447272464794386473),(329,1067474069577007252),(334,1071983720276877513),(335,65289410570967669760229522),(339,14631420108),(341,137453383434351),(344,1040450275608486089),(352,55616048501530842670792756),(353,118211191840921),(358,1135030257842659381),(359,123709420437556),(361,45944494303102277114994712),(362,123709420601360),(363,138548733771828),(368,6493974569610130808872),(369,106114751782952),(370,97318524297256),(372,106114751766568),(373,97318390079528),(374,14429986963),(375,106114751537192),(376,309519165997400627436425879556),(378,968384431072133265),(383,69520614010076085352931381),(386,12550823988),(387,12013690932),(388,37782842964543095861223442),(389,75566940623001156773437493),(390,9224480048819698139159),(391,562979093835259945),(392,1008924526984003680),(394,1108003719927636103),(395,101716839407668),(397,468429893160902701),(398,609140251736408866216677244980),(399,9002857885867223318580),(400,123709689569425),(401,968384433689403445),(402,9002857882567748780084),(404,170159960956102633712338145997466888405033),(412,106115287646248),(413,1008889889078911009),(414,101715093651496),(417,105565532651573),(418,101715026550825),(419,128108407095337),(422,990887585466425396),(424,1013428127148310580),(425,139103590424628),(426,37480611406061045452939286),(428,534838459649439110713926000649),(439,139102583390224),(444,113263389139078),(446,12685000756),(447,139100905914420),(448,16980091054),(449,118211594469529),(455,12684992564),(456,9335083923479846879284),(457,16980090932),(458,224851335888900),(464,112713431916679),(466,1062977070776754213),(469,12952436776),(475,139103254880352),(477,1139541012484047021),(482,68725584339004),(483,1139537164663185568),(492,69217939977452939333476404),(494,116008275722372),(499,1013429777288773836),(504,33551454981413505637761068),(505,112163609419908),(508,138000320208948),(509,1130538760897487046),(510,262474421489161483201370275844),(515,127007486189713),(523,77379738971038301059293337),(524,138553499295951),(526,73752924452052736723288116),(528,139103523487844),(530,436884902009765913),(531,75566387090065758589608086),(532,2787928008270704205566145613729444440492744767),(533,563012082607030308),(534,8744747570827212333178),(535,128108608659496),(540,140752992174270),(545,3910988990995329368068),(548,112710210723974),(549,123709487784083),(554,563017030140862524),(555,15089999660526313381934),(556,126458938441830),(557,128108608430120),(562,968386082822684822),(569,4169459613798484156433),(571,68009493665100585403318407),(572,8485997727045646622742),(579,123709420994624),(581,1126035160665784372),(582,16779108527),(587,139103255052384),(588,917568),(589,127008626966703),(598,4362559541),(599,1824008432324231172),(601,9076766473647195463830),(602,633899657575286061690713800744),(612,53332421566486),(625,4990047236500343779694527425953814),(629,74357498236005660521848857),(630,7969682573058819367045),(631,29139205824517),(634,118761685827734),(636,5192851520658536652244849271472169),(643,9261305974725362942087),(645,257522661184437006158918778884),(647,2535581006945672002912686881366057),(650,22542136057863),(651,6376087637),(652,9076834028190623334550),(653,155037515333659),(654,1134968685258612789),(655,9224340367956177895465),(657,1040455223679312073),(667,9335178527112722612397),(668,134698496589876),(671,16980353230),(676,8523251542751781896334),(680,32040076422542923294974030),(690,8264573716977137532936),(695,309519165886913824376356249646),(696,9076870067983295692966),(698,495453140528119849),(702,9335097462319832473640),(706,8389484636),(708,5838544903),(714,138544102776885),(715,9798992004),(721,34088216289321),(723,16913186940),(726,42041500875568929106988448753213767705),(729,9076766415366501589030),(730,633899653664143914767445647393),(732,17181425775),(733,13221199957),(734,68725584339012),(735,108310284738645),(748,2990397),(749,3837138962656105013255),(759,3837138962656239214599),(763,1040457422434017446),(764,633896635039470614642577350709),(767,11678351412),(770,35737685041193),(778,13429788191944442740780),(781,8449626711987856973876),(784,138554371571884),(790,1153027620096835737),(804,309519165886895822620753920025),(818,10000318516),(828,16980549684),(829,16443547700),(837,16912310364),(843,4612194982366663901220),(845,1548341),(854,105562780344361),(862,491573),(865,218258896773124),(868,17181819070),(869,140754468790447),(877,1351733),(878,216055242866692),(879,7674750846158937096327),(880,932349587208978577),(881,1751958533056086060),(882,222652312633348),(884,9076897086833690296498),(885,4612122914325856264217),(886,885524789128048197636),(888,3318025),(891,1139531663681945745),(892,139103053660244),(894,1013420428889301125),(899,7305658333200229924999),(900,53332421550148),(901,3318043),(904,2751668231),(906,13429788191944442880044),(907,3318049),(908,262472305868936625201118117904),(910,3252517),(918,1751958535203831884),(919,1783483730447679532),(921,1819512527466643500),(923,68723839246372),(924,9298285040065083605182),(928,65289410746625098329038984),(931,47831507476485),(936,51682885386247),(941,6510272597),(947,3318087),(949,15101305038),(951,1783483732595425356),(956,864788446912544809),(958,981897982156210240),(962,1130504672546816052),(963,139100905013300),(964,3689731665791421562884),(967,508966138500735024),(968,3910998008641085620268),(969,16913375373),(970,139103590604993),(971,3557105669),(972,139103657705574),(978,1040450275608043652),(979,47833453633555),(986,2535563673064448523058976318128160),(991,123315045795675641727344672),(997,5132068673493303475145651153174593),(1008,9003056068993060733037),(1012,563017031214661709),(1020,1564844),(1023,1837528577726980174),(1028,68726255427661),(1029,137455463948463),(1030,37480722248671019093557292),(1035,9445872482560639115316),(1051,32038748067792590246821892),(1054,986394433883897996),(1056,2292179711696996158189207577559084),(1059,1751958533525987372),(1060,508963387104108580),(1073,563007134804648013),(1074,139103724904655),(1075,12953559092),(1078,15301681236),(1080,4169432557562009690129),(1082,7564070390513779482760),(1115,56629546786838),(1127,5838684179),(1129,101166680678452),(1130,9224480048819698139286),(1132,436884902143926289),(1134,12953575596),(1135,1040449724912705686),(1140,131401304367238),(1142,5838733337),(1143,990895282383364229),(1144,51682885484569),(1145,4161183766),(1147,118761685926038),(1148,118761685926041),(1149,846764700742025268),(1150,84122774044756),(1156,9335097462319832735945),(1160,3911137635074820390988),(1165,118761685852295),(1166,119307280056404),(1167,508967237945262128),(1168,119307280056406),(1170,137455464095937),(1172,127008023060633),(1174,864795043981426740),(1175,1819512527936544812),(1180,3172948079714691497988),(1183,434212),(1186,1139544861647315164),(1187,968384434159108228),(1189,1153027619828400281),(1193,84122639433780),(1197,125354526973976),(1199,725163659089313856),(1205,1153045214162190489),(1206,123315045795675641995862097),(1208,84122774044758),(1212,508960090381033489),(1213,508942496047505425),(1215,12550668438),(1216,9224322400842373619866),(1219,8560320698774203703348),(1221,140750441906352),(1224,139102650957888),(1226,16980336855),(1227,1130538760830238870),(1231,4161183782),(1239,16845750444),(1240,562985691106377760),(1241,563017031214440493),(1242,15101075640),(1243,508960090515251217),(1244,1013429776952729684),(1250,125357748363373),(1251,436896995362414609),(1254,32038895677780574549164076),(1263,14765744338),(1268,127008090284164),(1270,47834259308569),(1271,6778429481),(1272,135255903920318),(1278,1013422079700615318),(1280,12819161110),(1281,3557081110),(1282,5570347030),(1283,9335151492318671143060),(1284,7674638263316085088398),(1286,35737282281494),(1287,981897982156251301),(1288,936832844864536709),(1289,6789122479188067024919),(1290,990912327162527892),(1291,563017031214735452),(1293,4612194960923569856553),(1294,508960089911697440),(1297,37782916774043436552929324),(1303,12953559214),(1306,37480611392548597437677612),(1319,4169450606599229415441),(1324,68726725247027),(1326,7932928701997742456968),(1335,8117414159882596286597),(1336,55528894382085),(1340,79170474745897),(1341,6494006103054195196039),(1348,140753998561452),(1349,140754468913342),(1350,1076422440597127216),(1351,9445840982105078423750),(1352,106115355779217),(1353,3689691126247949647876),(1354,508942496047636512),(1355,15053052129185513554001),(1358,4169459613798752854093),(1360,139104731644129),(1361,53329065615377),(1362,4094124070),(1363,968378384227901575),(1364,31434395815928970195705864),(1366,15089828503946579197956),(1367,906206264896267624863181963310),(1369,5838675976),(1370,7181180969),(1372,3910998008641286946860),(1377,4612194982366664065072),(1378,855771900198133895),(1379,5838979091),(1380,4160954387),(1391,47833453936665),(1392,16980304065),(1400,125359358812256),(1402,68725651284027),(1406,7674750854956036792453),(1413,37783101295547713162223684),(1415,6308945939),(1418,137454927143102),(1421,68726725288027),(1422,37783101295547713162223652),(1425,4169450606598088564777),(1428,563012082607071317),(1429,66800715545551981398753420),(1432,22542136057861),(1441,68726725025851),(1445,7969916788280344584325),(1448,3911142141423495249991),(1451,7637857358011517993096),(1453,1643868844672458756),(1456,56629211316271),(1461,5838782483),(1468,609123927916993239555825434662),(1470,1139536613565079697),(1472,56628070391816),(1477,37480611392548597437677605),(1479,120409275236502),(1483,972878684850626695),(1485,8560194582591138570249),(1486,29140413915141),(1493,7121298999747664085137),(1500,1044962122311262409),(1503,8781695141208057897161),(1506,51682885287961),(1508,15302459497),(1511,1152978686124277801),(1512,7969898747490334834833),(1514,68726725238869),(1516,9445602261634255159359),(1518,1108004270019068039),(1519,130307430326444),(1520,8389140533),(1521,1108003719927611527),(1524,56628405936150),(1526,463918593932075033),(1529,1013428677173125280),(1530,35736879570961),(1531,1044962120431952038),(1534,1139544861982818492),(1538,138554371571901),(1540,4169459613797343305769),(1548,508960088569397265),(1554,1126035162276544687),(1558,463918595072925721),(1560,84122639843412),(1566,123709488111800),(1569,10773348927599370608649),(1571,120411020517574),(1575,118211594469526),(1576,73753182900152593737654468),(1578,16980492481),(1582,1130538760897486998),(1587,626473226744648405331644784657),(1597,59927746158624),(1599,563012082606710825),(1600,1013428127752855750),(1602,495452590436827177),(1603,32038674240281149647765508),(1605,134704671678662),(1606,3837138962656239099909),(1608,7969961801733610045575),(1612,14610298741271156154444),(1613,508942496182009897),(1614,47832916992025),(1617,2292174757820739162945698367127596),(1618,9076870067985174806567),(1619,68725986992210),(1621,4612194985665198686249),(1622,135802438254779),(1624,32040297760945562395926534),(1627,56629010014249),(1630,1108020212937572502),(1631,137454054727873),(1633,563003285440143392),(1639,563012080190865453),(1640,139104194666711),(1642,8389091381),(1645,1040455223410835657),(1653,32039928803546090067722265),(1657,15089914069593136472110),(1658,309517049676330112222369390638),(1661,436884902143983641),(1667,4612194985665198825513),(1669,968387732090126486),(1670,6174711827),(1673,68726725288021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2060716 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2972038c42f01fd 0xb043ea80830356 0x14c411e833d01f2 0x127c4e2826c8103) (w 0x62c37580bd1986 0x1a2c27080810fd6 0x20644286990a62 0x1cb437182c90f1d)) (q (w 0x1aa418d81d50e36 0x180c2c3802117aa 0x256c4318b1d1616 0x14c43458af50fe6) (w 0x127c01b40218d32 0x1a2c010818b0dd6 0x16f2010c6990a62 0x3bc4888075000a))) (q (q (w 0x1bac05e849d0902 0x22e43fd88090316 0x116c20480f10042 0xc34580710102) (w 0x14c434c84e10026 0x1c45948856800b 0xc298800510be 0x21ec002c01f0026)) (q (w 0xde07780788043 0x1f4a040c67f151d 0x190424e82dd025a 0x1d404086230c7e) (w 0x229c578860301de 0x126c54481db006e 0x22bc010845b0812 0x1a6436b800510aa)))) (q (q (q (w 0x4c001867f003e 0x7e22d80a0800b 0x15f43fc8c250bfd 0x116c346867f0afe) (w 0x14fc5ef8bfc8043 0x21c203812d086e 0x319c02a87d1093a 0xe4c010889b0bae)) (q (w 0x7c28487ef0316 0x1a3433c802708b6 0x169c4518853113e 0x14009800304f2) (w 0x4ec594821c803f 0xc00f853100e2 0x13aa00fc0050026 0x14b429a89ed16a2))) (q (q (w 0x1724578857f00e2 0x37445880010986 0x7c4558899092e 0x1400980030cfe) (w 0x11a000c0130756 0x19fc367867910ca 0x1b408f8706800b 0x17fa00fc4150416)) (q (w 0x234c3c28021891a 0x140358886804f 0xde00180130002 0xcd41cc8101084d) (w 0x19b433981f30662 0xac192801105f2 0x1884143829107e6 0x166c2cf803308e2))))) (q (q (q (q (w 0x15fc21781e30cf6 0xcf411540118006 0x19b411f83248057 0x12340a485c10cb2) (w 0x17fc3fc86330412 0x91c04740478cfe 0x2d0c16e8109030e 0x97c1af804680db)) (q (w 0x19940f08027012a 0x1f34190801f0b2e 0x67401780ef00da 0x22143f5887d138a) (w 0x2f24440802b109e 0x1401b801100d6 0x4009800300d6 0x219411989448023))) (q (q (w 0x14400980030cf2 0x2ee415340278002 0xa4c0b6803302a2 0x18840388527033a) (w 0x167c3c98471180a 0x10bc0f1867b0b36 0x169c00980030afe 0x1bf2015c001004e)) (q (w 0x4b42cb85ff05ca 0x3d425d808701aa 0xfc036819d05aa 0x227c009887902b2) (w 0xac44d86030bae 0x121c01385a71146 0x4600080510022 0x4419c8c3d00d1)))) (q (q (q (w 0x21da000c0130002 0x444b8003017e 0x4e00088768023 0x2ee4203865b0f95) (w 0x116c204849b024e 0x225444580030026 0x21b444b868d10a2 0x1f3a008c0010022)) (q (w 0x10944bd82bf0156 0x116c07887ed0686 0xda439b81c510ee 0x225444580030022) (w 0x23ba008c00110a2 0xe0405788fd0df2 0x67c24d817f02fa 0x2e5c6188146804f))) (q (q (w 0x9c40a780268057 0xfc2013c49b0ff2 0x15840df839b18f6 0x12a460c8a4f08e6) (w 0x30c2019c18d05ba 0x1bdc175809705c2 0x1be40cb849b004e 0x16941108013080e)) (q (w 0xc00080111112 0x8c43ff8642804f 0xe6c1b38cf30a9a 0x91c1e085610ac6) (w 0x63416e84a91832 0xc2d280270f9e 0x4444488951122 0x12400088511116)))))) (q (q (q (q (q (w 0x4600088510022 0x4dc008402795c2 0xc0788876806f 0x63c561403f8002) (w 0x335438f827b03ae 0x2c3c372893f0d7a 0x8442b780e6808f 0x72036c6c311e6)) (q (w 0x7664c85570c12 0x97400e8751008d 0x12a417d83af00da 0x82c04e888c803b) (w 0x23f409e8c3114e2 0x19fc1d4801d0032 0xbec0ab81211122 0x224001845b035a))) (q (q (w 0x2ca00ec00110ee 0x55c00e87cf0db6 0x443b800308b6 0x280c6188a12803b) (w 0x4ca023c1f30416 0x9c451785971862 0x10343a0841f0836 0x170c17482e303ca)) (q (w 0x15fc023825302ca 0x116c044801d10da 0xfc44481ad10ee 0x19fc0ab8037112e) (w 0x444a888b0006 0x180c073401d8022 0x12240df863f0596 0x26dc100852b1222)))) (q (q (q (w 0x22440c484a912f2 0xde44b84e1112a 0x20f450180310029 0x11941538a2f0202) (w 0x2bf406684b7015a 0x7c20385970126 0x66c1d4845b05de 0xda00ac2ed00ea)) (q (w 0x543e7818909de 0x9c00880030026 0x4445801d0fda 0x544748180804f) (w 0x267c08083990336 0x17dc0f9820b1406 0x21b42bf8877177e 0x4400180270b92))) (q (q (w 0x36c44440118002 0x743f68011002b 0x4600080030b4a 0x154c43b891d0169) (w 0x4008801d8d9e 0x1b2c1dd8a88804f 0x8844448023132a 0x16943678865004e)) (q (w 0x400880030cfe 0x252c14284b48047 0x1b4c33f83a9124a 0x1654428895f02ae) (w 0x8c00885530006 0x1ac43b40238002 0x40088003004f 0x169401187ed002a))))) (q (q (q (q (w 0x1f2008c0010006 0xebc00880030936 0x199437c86f6802b 0x1f3c24d8407003e) (w 0x21dc05f886d18ce 0x44001868d0cf2 0x444583af112a 0x2d0c651863e803f)) (q (w 0x188c3018a9d1636 0x1e4040888d10da 0x76c009845b0812 0x126c07785ff04e6) (w 0x7c36b8897048e 0xebc00a87ed0316 0x225400888910006 0x214200ac0011116))) (q (q (w 0xeac428401f95c2 0x400880150047 0x44050804c802b 0x21dc001845b0002) (w 0x444580151112 0xdc01e8850806f 0xde00080030cfe 0xeb405682e50579)) (q (w 0x1efa01ec6330412 0x62c3da8a0d08ae 0x4b43f6849d0216 0xf42ff807d04e6) (w 0x444488003010e 0x152c67a403f8002 0x91c2b083c10a9a 0x63416e84a90402)))) (q (q (q (w 0x224443b803f0f9e 0x54444888b112a 0x8c0008037112e 0x9c00ac0110002) (w 0x165a011c0010006 0x25c170825102f6 0x3d42ff837d05d6 0x9e3e7803d034e)) (q (w 0x1fb4013810b01c5 0x44001801302b2 0x40118889002a 0xc05488508007) (w 0x60088001002a 0x40446a819705fd 0x1a3465b8be90732 0xe340887f156a))) (q (q (w 0x1e7c29487151081 0x72c02188471a1a 0x212428f839b038e 0xbec0fd89ef196e) (w 0x177416c868d0d32 0x1814123872e8023 0x62c0928b3103de 0xc8c3fa4013895a)) (q (w 0x4c1d780030022 0x19a001c001156a 0x19dc4978c670de2 0x10840e381cb0076) (w 0x32dc5f488491702 0x4c001879913de 0x1a3455a82d90bba 0x5e43fd40038002))))))) (q (q (q (q (q (q (w 0x40446a81970332 0x32dc5f486810732 0x400188c11146 0x1fc2001c02d0d1a) (w 0x1cbc0f788d5032e 0xe6c08081c70396 0x2fa442486810732 0x22bc24b8b61196e)) (q (w 0xbec34680031152 0x1b1a001c001156a 0xe6408083f7132e 0x1a0465b8be9179e) (w 0x286c2da8a948023 0x1a0400888c306d2 0x17741d780030dae 0x3142d340158002))) (q (q (w 0x233200ac003002a 0xb340018015018a 0xe9426f40038006 0x7dc42940158626) (w 0x1f9c55180a28047 0x404427832311aa 0x216465b8be90732 0xb401186810d1a)) (q (w 0x8c57080010006 0x9e0008003005a 0x42016c51911f1 0x80c65b40378dae) (w 0x1a040d0802c807b 0x19ac1fb851e805b 0xfe34084f709ea 0xe6401e85030059)))) (q (q (q (w 0xb65f48101196e 0x2e7408181070f11 0x16cc65382fb0ffa 0x7ec4f78be90d02) (w 0x17740138037005a 0x140c62e402d8002 0x1a0408c811111aa 0x2a4a01bc19b0752)) (q (w 0x137c686803d8c12 0x344c5ce89ef0e22 0x216429880370fea 0x9c001802d1186) (w 0x142a016c2fb0002 0x7ec49f8ca70396 0x137a021c5dd01e6 0x344c5ce8107007a))) (q (q (w 0x3945f48d0d0086 0xb42d3889d0a62 0x9c00080f305f6 0x2152013c0030932) (w 0x11fc1ff402d876e 0xe5408b826b0ed2 0x2e7408181071572 0xc3c01b87f10d7a)) (q (w 0xbec65b8be90622 0x21542ea814300fe 0x9c45588a9115e 0x105a001c0010006) (w 0xd2013c0c70da6 0x40401f84ff0ad2 0x32dc5f480110732 0x4600085d50006))))) (q (q (q (q (w 0x2fa401ac101007d 0x9fc5f088c2806f 0x9e0138859007b 0xd1401e8c3d10b1) (w 0xc0008011004e 0x326c30085f88023 0x2a2c31183990c82 0x9e36782d91542)) (q (w 0x6c0e38141106d 0x2e04424889b0076 0xbec5f489ef16c2 0x228c44f885305b2) (w 0x144008806908b2 0x1bda001c0010006 0x4629f81450892 0x19dc01ec9ef10f9))) (q (q (w 0x14fc153861d0d76 0x19bc652899e8087 0x103c68583830732 0x25fc13880430c62) (w 0x126c4ca81970702 0xebc001867f11be 0x10e08c868d0002 0xebc0218323110d)) (q (w 0x11e46f887a8087 0x1b5c2da832310f5 0x10c34c8a1b1362 0xb641d780030cfe) (w 0x1e5401e40438002 0xc4948001109e 0x9dc55c403d8086 0x46446f888680cf)))) (q (q (q (w 0x115201ec003007a 0x17ba035c3650d12 0x280c3c88939058a 0x34340358c87133e) (w 0xf418785310b0a 0xbec09085dd09c2 0xf600087970086 0xf4021c119008d)) (q (w 0x2e6c322403d8006 0x101c0934047844e 0x1fac036c4090bbe 0x123433b8c670f82) (w 0x2ad400989ef0fe6 0xf400085dd0006 0x2df43be40718d1a 0x215c4ca8991080e))) (q (q (w 0x1f9c55189ef0f92 0x4001807115c2 0x25fc5d54071807a 0x28c3ef81010752) (w 0x2a8c1aa886106be 0x232449f80130d7a 0xd1417d80710ffa 0x16d2009c001007a)) (q (w 0x1a641d780c30dae 0x1bb40918cea80e3 0x127c25184a90076 0x1e441628225044e) (w 0x321c4cf8a0300e2 0x1ac18785851a1a 0xc33f80130a62 0x43cb82fb0bba)))))) (q (q (q (q (q (w 0x101c5be82a68027 0x2fd43e9899510f6 0xee4f788a7005a 0x11c02983eb08c9) (w 0x188c31981f3041e 0x102414e85f70bbe 0x66c1e682bf10f6 0x22c45f088550752)) (q (w 0x27bc1af88a70076 0xd1400987f10d7a 0xc00085dd007a 0xebc19188848027) (w 0x221201dc0130932 0x2a8c3ee848d00da 0xec3fd89ef1172 0xc00088cd0d1a))) (q (q (w 0x126201dc013115e 0x22bc01d86990a3a 0x177c02040138026 0x17c10b822a8077) (w 0xf600080130006 0xb6464d81c10c81 0x11c08e884e808f 0x3c311839901b2)) (q (w 0x1b3c4328cd104d2 0x42ee80130006 0x22ec01d8886808f 0x4c001804713de) (w 0x9f201dcbe10002 0x30f40ce884f025e 0x401e83450076 0xee00980030cfe)))) (q (q (q (w 0x219400780d91109 0x2f8461e885e801f 0x3c466803d068a 0xc00080130076) (w 0x15fc2ef8908801f 0x1fe44c082708027 0x14fc153853713be 0xe0443c84070026)) (q (w 0x319c1b781f70936 0x401185dd0cee 0x19dc185868d1132 0x1a344f7889b0afe) (w 0x3cc00780030cfe 0x177c43c40138002 0x180444d8653002a 0x14c46898c7f194e))) (q (q (w 0xc44c80130b4e 0x4e007800101e6 0x214c2ee867f004d 0x12400080f300d2) (w 0x4c03488530006 0xe000800f01e6 0x9e445780c50931 0x3c00188a300a2)) (q (w 0x2a943138a348007 0x6141cc88d4801f 0x1f32009ca951936 0x1a341cc88d5033e) (w 0x7ec0078574802b 0x23543fc827310fe 0x4c00a83bf030a 0x2ad416c86810232))))) (q (q (q (q (w 0x19e400085dd18ce 0x3e00182d70d1a 0xf743eb80fb09d9 0x23e448d803f09a2) (w 0x319c00785030232 0x177416b86790d1a 0xfa007c0010006 0x3c45481191242)) (q (w 0x3e00085dd09c2 0xe0c1a386730721 0x17fc153840f013e 0x65c07c8995140e) (w 0xdfc08c88df0cf2 0xb5c00780090936 0xaaa007c0010006 0x7ec19b811b0732))) (q (q (w 0xfc281884e8027 0x42ee88590232 0x560018009001e 0xac46238b4b054d) (w 0x8e20485030f4a 0x9e08c88df109d 0xc004800f002a 0x33ec1cc85ac801f)) (q (w 0xb643f587cd0316 0x1774346867918ce 0x560008003001e 0xa0430a85d906e5) (w 0xd2c58a86230c82 0x2a5450e83bf0732 0x714424403b85b2 0x1fd41c9803d863a)))) (q (q (q (w 0x19e41d7818b049e 0x2c540058192808f 0xefc01d83990b02 0x1a042708015008e) (w 0x42ee82d9001e 0xf200ac68d0006 0x1a041c9887b049e 0x19e400083af001e)) (q (w 0x5600a88a90006 0x203430a8b5b0e11 0x247c320849f0502 0x160450e83990b72) (w 0x62c2128cfb1662 0x1ff446186d70016 0xebc16c80151162 0x42ee84e10006))) (q (q (w 0x1ec2cb4015801e 0x17fc04b8b570dbe 0x2df4153880b0077 0x12a442787c90146) (w 0x1540778995093a 0x19e434685dd0d02 0x216c00084e10016 0x213a01ec0030f0e)) (q (w 0x12c401d4047802a 0x1a345be82a71016 0x3bc4ca80470077 0xf40c281890f92) (w 0x138400587950d02 0xc000800f0182 0x11e00a802d002a 0x126340830d0025)))))))) (q (q (q (q (q (q (q (w 0x2cc409281030f11 0x251c5f140538a2a 0x1ec0b340558b2e 0x221c02a80fd00bf) (w 0x7ec2d9805280d7 0x160446185dd0d02 0x138402388b10016 0x400780150182)) (q (w 0xc0c3c440538006 0x18c02e8123066a 0x262a02ec1fb1702 0x1a545d58a9100d6) (w 0x219c17680490cd6 0x14c0c282390752 0x177400780030d02 0x218446188b10002))) (q (q (w 0x1aea00ac015008e 0x18c432086010a7e 0xd7c1cc80e10c46 0xebc00a8a95077e) (w 0x19e400085dd05b2 0xa9a023c68d0006 0x1434029c3a1080e 0x17fc46989e90b2e)) (q (w 0x93c24d80ef132a 0x41d780470676 0x11e00a800f0006 0x17fc28688d313d1) (w 0x1f2424d89950076 0xf409a81850312 0x3040058795049e 0x13840018001008e)))) (q (q (q (w 0xee00a800f0d02 0xb601d80470059 0x28d439c8273135d 0x91c1cc834b0936) (w 0xb640c58cfb084a 0x22c40018015075e 0x3c01687fd1192 0x13c107403b8002)) (q (w 0xf614e85f70c66 0x2c1d4819b110e 0x1ff401d886109c2 0x3c00a802d1162) (w 0x23a007c0010006 0x189c00d801585e2 0xb642ba88491702 0x21fc016c5dd199e))) (q (q (w 0x16d4298858515ea 0xebc36b825b0d02 0x4001800f0d32 0x46401687d705ea) (w 0x6342988af50b0a 0x1b5c12d86810b6a 0xc0078699075e 0xb43fa403b8002)) (q (w 0x161434085b50076 0x96c0c5853115ea 0x3c34c83af0dae 0x329a01dc0030002) (w 0x2164023c1fb0b66 0x177434080030012 0xee01d800f0002 0x3212023c5dd008d))))) (q (q (q (q (w 0x193c4888625090a 0x344c65385170c12 0x1640828a7a809f 0x251c08f806f014e) (w 0x2eac4c5805f0b2e 0x3bc00b814f1522 0x11c3fa405990ce 0x6402a405f8d02)) (q (w 0x1824260887f1526 0x329c68684df0e22 0x2c2c085311a26 0x1a0402380ef09c2) (w 0xc007803b00be 0x8c3e4403b8002 0x96c2b184a9109e 0x3c29880030012))) (q (q (w 0x18f40bb40238076 0x17742988d1309be 0x15fc33d8c50808f 0xf8430086030fe6) (w 0x1fac48885bd17aa 0x157c2b184810946 0x8c29884e10fee 0x8e001800f0076)) (q (w 0x127c251858519d5 0x3c29880230ac6 0x182428b89108047 0x3024591855d0912) (w 0x1314023405f8a62 0x17c023c49f194e 0x14c42ee858509c2 0x14c40c18d1280bf)))) (q (q (q (w 0x17c004802680d7 0xec00780010006 0x27a418e850c804f 0x17fc49688d303d2) (w 0x93c005867b0936 0x1a0427080010fce 0xb4c553820e80db 0x17dc14e86230c66)) (q (w 0x1b41d481850fd6 0xec011802700be 0x3c00085dd0006 0x1a2416289cc80df) (w 0x285c56186a90392 0x1bc3f986030856 0x17c29885dd0b0a 0x4001800f004e))) (q (q (w 0x11e000800f008e 0x106400b847506f1 0x7ac04680fd0b42 0x16fc4f48867001a) (w 0x15fc34c850d0f9a 0xea401e80030cf6 0x3c02f806d030a 0x8c0c4803b004e)) (q (w 0x427080470016 0xd8c00a400d8006 0x177454a824706d6 0xd8c016401585b2) (w 0x5cc5bc40239936 0xe7427c82f104e6 0x8c1cc83b30736 0x21245c0801b002a)))))) (q (q (q (q (q (w 0x215436b82d903f6 0x22ac34c86810012 0x5442440278bba 0x3f45378324805b) (w 0x1542868bdc8077 0x285c45340478b2e 0xec192852703d6 0x19b4342804701fa)) (q (w 0x12407786590cd6 0x219c0cd803b8752 0x22ac598802d10aa 0x9c3f885dd0d02) (w 0x3c00080031152 0x143c02e4055801a 0xea02fc2d90046 0x61402f885510ce))) (q (q (w 0x1fc40fd85b300aa 0x1a0400188a9004e 0x22ac00780010bba 0x340218027801a) (w 0x23c35084ae8077 0xefc1b58363125e 0x145416c8247152a 0xa9a021c5dd1662)) (q (w 0x20f40b783c91656 0x66c04d80fd11a6 0x344138863103ce 0x123458a86c7008e) (w 0x19b43398305060e 0x1561d486810006 0x19423283a10fa5 0x1994095811f10f6)))) (q (q (q (w 0x40465e832480db 0x1944388129038a 0x1a0420480590fa6 0x17741d4806d10ce) (w 0x1fc40cd887b0002 0xc021885500aa 0x401388ab001e 0x156006803b0fe2)) (q (w 0x165c28684cf00a5 0x2a2446989e9008e 0x93c19d80ef0936 0xc00088550dae) (w 0x171a029c6990d02 0x19ac3408b151402 0x188c2b8406d8cde 0x7cc2fb88a71956))) (q (q (w 0x1a0416d80650aca 0xe8423240658812 0x16602c8665023e 0xc43d80650fa6) (w 0x14c1d481850fe2 0x34013803b00aa 0x3202006c001001e 0x22dc00983f70cd6)) (q (w 0x21fa007c03f0202 0x42ee8119007e 0xdf2013c00d0a02 0x19cc0148325091a) (w 0x23dc09f866b0cba 0x140407c8c910b2e 0xc01381190896 0x2fcc1614027801a))))) (q (q (q (q (w 0x68c0068501004e 0xe3c20e4027801a 0x32464040298cf6 0x34a01dc66b0d26) (w 0xac4153403f91ba 0x14e27f8bf30a46 0xd4415388d30915 0x1faa02ac24f005e)) (q (w 0x16cc02f4065804e 0x221c021887f03f6 0x17743408003156a 0x19400683c70002) (w 0xfe42ff405f909e 0x56c36482af0b2e 0x3bc65f83a91316 0xc02f86d310ce))) (q (q (w 0x1b4c02a405f801a 0x13fc06f8bf30076 0x9c340800300be 0xf6201dc001001a) (w 0x7ac2cb40558cca 0x2c424687850a0e 0x17e077838f06fa 0xc01d8005110d)) (q (w 0xa0c504406f801a 0x197433987f9063e 0x10540538c4f0302 0x44c469802080e3) (w 0x1c2010c6650b2e 0x1c60778021023e 0x2c402f825f10f9 0xbc190807106be)))) (q (q (q (w 0x1bc02181870f9a 0xec0068003156a 0x1940008027049e 0x47c6274027909e) (w 0x19ac1fc8597082a 0x1b4c01f80ef197e 0x3401d8681004e 0xec00680530006)) (q (w 0x4a006c00d033a 0x140c013c5d5006a 0xfea01ac68d110a 0x1a045e7802707ee) (w 0x1b5c44285030baa 0x2212013c8c1006a 0x340138929001a 0xfb415340278002))) (q (q (w 0xac407587a5188e 0x88a01ac5030812 0x40c0e286e50482 0x1a341c98013063a) (w 0x4e0fd85d50d02 0x22140098ca71199 0x1a042ea81fb0b66 0x62c28a8b31049e)) (q (w 0xc270800b0cf6 0x401387fb115e 0x4e00688c510be 0x234c18f8673008d) (w 0x126c2ff837d03d2 0x19ec07780131182 0x9c3fd824f0016 0x1a0427080030002))))))) (q (q (q (q (q (q (w 0x34025800d115e 0x175427f800e8027 0xa9a013c8c1110a 0x221427f82b117e6) (w 0x4013802f033a 0x512006c00d0026 0xcc419a83990202 0x319c19287d105f2)) (q (w 0x1a3433c8393140e 0x1aa2009c19701f2 0x2bd41d9839d05e2 0x6c29880150046) (w 0x5642482d91702 0x7140fd80130fdd 0x3cc44c85dd1092 0x91c5528b8a8027))) (q (q (w 0x169c009818b084a 0xc16c8849002a 0x3cc0068899113e 0x157a009c00103f6) (w 0x14c400080f3009e 0x1740918a04802b 0x1572013c1fb1702 0xb44511863d009e)) (q (w 0x14c400a8027058a 0x2c2c083530b4e 0x4c42982650fde 0x226444f8003113a) (w 0x4e00080f3001a 0x14fc00aca15054d 0x319c3e88879080e 0x1a3433c8393140e)))) (q (q (q (w 0x65c00180f90026 0x407988990bba 0x1f84320402f801a 0x17042e186230836) (w 0x3da01dc5df0afe 0xec0f98223038a 0x177c4c3897117a2 0x1774079867b0afe)) (q (w 0x72419485a28077 0x2c6c3548a5908ae 0x180c561896d0856 0x1f4443c803b1136) (w 0x169c298823d15ea 0x227c00180f9005e 0x177416c80130cfe 0x3cc00687ef1132))) (q (q (w 0x8345fb402f8002 0x21e42ff85df081a 0xd2c02a8a3504e6 0x93c123804306be) (w 0x2c0c5842519f6 0xebc16c802f0242 0x3444c889f0006 0xbe009800101e6)) (q (w 0x165c014c3070051 0x18cc20685ff0cca 0x261c33f85c10b86 0x1aa01dc57f0bbe) (w 0x1662025c223038a 0xb4451186010b76 0xec0f9804b058a 0x169c29888790bbe))))) (q (q (q (q (w 0x2c33d857f06a6 0xbc42982650fde 0x177400188990026 0x4e006800101e6) (w 0x21245c0801b0059 0x177c146402d85b2 0xbe2bf88790076 0x226c33d802d113a)) (q (w 0xd8c04786010c06 0x227c12383c106d6 0x3cc034885305b2 0x5a42d380010bba) (w 0xb600680030026 0x1e3c05280250e31 0xecc17883c51646 0x8c00d839b073a))) (q (q (w 0x177416c88491702 0x89c6218222804b 0x23c3b781f50e3a 0x2e3a01dcbd50f1e) (w 0x2ee44c383e712e2 0x1a5a025c57f0bbe 0x12c44d83290392 0xf141cc839b17e6)) (q (w 0x17740d1889f1936 0x4079806910a6 0x283a025c1690b4e 0x166418b83eb0dd2) (w 0x5ac3c980ed0b36 0x177c5dc876b02de 0x5a433d80730afe 0x12aa027c67f01f2)))) (q (q (q (w 0x7d43bb82270172 0x2c8c3c7808f0e5a 0x226c301886317aa 0xd7c1b58363009e) (w 0x227443c89210096 0x5a42d3802d004a 0x68c2a9889f0006 0x214c16c85dd0fde)) (q (w 0x34079801300d2 0x143c01340258002 0x452013c04305b2 0x2c8c3c78641014a) (w 0x19ec017402d85b2 0xbe30086031136 0xe74013889d005a 0xb3c16c8c9b078a))) (q (q (w 0x214c0128003113e 0x42ee80f300d2 0xea013c00d0026 0x1e3c052876f045e) (w 0xbc16c8bd51646 0x2b2444e80210072 0xecc1b583630046 0xb5407a802706be)) (q (w 0xb3c0218185030e 0xb640128121049e 0x227c009806910a6 0xc00085dd01e6) (w 0x1d6c4574003801a 0x3400188a300a2 0xebc19188768007 0xbd443b400d8006)))))) (q (q (q (q (q (w 0x177463387cf0232 0x225c3468001112a 0xc445800d0a72 0x1cbc0f78124801b) (w 0x18c31186410502 0xe6c1ce8aa90d9a 0x62c21283bf0732 0x225c346800d0fda)) (q (w 0x222c34085dd1122 0x4001889505b2 0x21dc281829e801b 0x2f840cb80f901de) (w 0x21da009c0030232 0x1b1c02a866b062a 0x26c41af83990016 0x93c0c5842519f6))) (q (q (w 0x1a6436b80130fda 0x22541d782d9001a 0x222c000868109c2 0xc00f800b8006) (w 0xa9c25b8138801b 0x1e946458c47037a 0x223c01a84090562 0x140c44b8895006e)) (q (w 0x2144445800910ee 0x22542ee800d0016 0x21da009c0010006 0x11d4216401f8006) (w 0x108c2cf85990062 0x119425984fd008e 0x1964334866b0d0a 0x2fa401b80490202)))) (q (q (q (w 0xea42ee8681111e 0x444a82ed0336 0x214400688970026 0xf400f80030016) (w 0x2144000819b0752 0x3600f80030016 0x34010c9ef1119 0x162006c0030002)) (q (w 0xea455187cf034a 0x222c00987ed001a 0x7c00588510002 0x177c010400b8006) (w 0x13fc007888f0082 0x22542ee800b10ee 0x223a006c0030002 0x1431183990aea))) (q (q (w 0x177444b8cd104d2 0x2c0008003112a 0x1ab45464005801a 0x32fc5a5806d0c06) (w 0x19ac1538101111a 0xac44f484f50bbe 0x10240208cdb0a46 0x21dc27f800f111e)) (q (w 0x2254002800b0bba 0x42002c0010006 0xe8404c84b70122 0x67c3708085028a) (w 0x158432b84288017 0xcc63388d9047a 0x1a342ee818d0952 0x7d41b08006801b))))) (q (q (q (q (w 0x2b1c4cf8237127e 0x2224448800b0732 0x1e0018001000a 0x2d5c37c848d0ded) (w 0x4c45f48093111e 0xac003810111fa 0x21dc00687cf010a 0x22441d78217032e)) (q (w 0x1a34000888b112a 0x3152003c003112e 0x29e425486450c46 0x222c44a85dd0f9e) (w 0x2a2a005c0030002 0xe344c58a91195a 0x214400583a90da2 0x1e0018897000e))) (q (q (w 0x177465b80670d79 0x7cc5b583088017 0x19fc2bf85df0b82 0x894448800b111e) (w 0x1774322862310ee 0x144448001112a 0x29e409c84a90006 0x1c5f085dd0f9e)) (q (w 0x400188951116 0x88c0e586ec8017 0x2fa40fd8b81021a 0x21d2006c2fb021e) (w 0x15c153820f0552 0x15fc2ef89f10b82 0x2b0c322888d0c46 0x138a007c4070cfe)))) (q (q (q (w 0x177c0868b0f0996 0x73444683090afe 0x89a008c2fb1122 0x440fa8b6b0dda) (w 0x223c33f893f0396 0x43c44a85dd001a 0x14444800105f6 0xc22006c00310ee)) (q (w 0x24fa009cbe9021a 0x4c447867f0022 0x2dc43b800d058a 0x222409080070016) (w 0x44488895000a 0x2b42a440078006 0xd245488bab145e 0xc3c0c588510f22))) (q (q (w 0x7cc0fa88970c92 0x280c44782210f9e 0x42c5f689c70732 0x1c3f68345193a) (w 0x444a889105f6 0x14001888b1112 0x2dac00d86ec800f 0x7ec13788491702)) (q (w 0x52005c5dd05b2 0x223c43b84070df2 0x254c1c98a070016 0x1a3463387cf032e) (w 0x222c44488970a72 0x1c00488510242 0xc44a85dd000a 0x12a4144400d8002))))))))) (q (q (q (q (q (q (w 0x2c5b5801b031a 0x7ec13788491702 0x165a005c5dd05b2 0xd3447d846f00ee) (w 0x35c06782ad06fa 0x65c07c80990742 0x54400b4011810a 0xab414187788027)) (q (w 0x12dc06b80cf0022 0x101c00982a70132 0x223c01987cf010a 0x3e40cb88770016) (w 0x4840048851001a 0x444a85dd1122 0x14001888b1112 0x222c026800b800e))) (q (q (w 0x3600180051112 0x214436883a9102d 0x225c4e387cf001a 0x1fb4003888b1112) (w 0x400180050016 0x360c58648800f 0xff432685570fd1 0x2dac19a8063024a)) (q (w 0x7ec5c08c2d178a 0x2aca008c10b0992 0x222400587ed0436 0x560018001000a) (w 0x89c2ac805b001d 0xea443b8015178a 0x1f3c0068851034a 0x4444785dd138e)))) (q (q (q (w 0x2c3f6800711da 0x225400288891116 0x5600080031122 0x128c54b8cb11559) (w 0x18c43b800f093e 0x5411485db00b6 0x42c2648011111e 0x3442881a50752)) (q (w 0x271c3e78891000e 0x2c3f688950bba 0x444580051112 0xc043c8400f8006) (w 0x2aca008c337066a 0xb141688011043e 0x1c006810b001e 0x2244445800b0fda))) (q (q (w 0x144448001112a 0xc00e80078006 0x22245f682208017 0x2c3f68001000a) (w 0x1c44b81690006 0x24744b5400b8006 0x1b243118645093a 0x2f8442886d30752)) (q (w 0x2c2a985dd0fda 0x40018895000e 0x2f844da8850801b 0x2c0068121068a) (w 0x360008003000e 0x1b4c15f869b0c59 0x225400682d910a2 0x3e00380030002))))) (q (q (q (q (w 0x1fb41a28bd91939 0x21440dd86d3001e 0x3415f82d914f2 0x22540028889000e) (w 0xd62006c0010006 0xcac1138223123a 0x23f44fe400f865e 0x15fc2ef80190b86)) (q (w 0xfc2008c88d03b2 0x443018d070f1e 0x7cc0fd888f0cfe 0x211c38d839b05b2) (w 0x4600488511122 0x89c2c480610dc9 0x1774497801116d6 0x21dc2a9891d17e6))) (q (q (w 0x21440d182d91122 0x2224005800d0012 0xc0008895000a 0x15442734011800e) (w 0x1a1c591878f0d52 0xdac4d9860b0c96 0x146c467401585b2 0x7e403086e5161e)) (q (w 0x4438582230452 0xe6c0078015125e 0x68c2a985dd1122 0x2442882d912a6) (w 0x1444480070016 0x1fb40068001112a 0x11dc43b400f8006 0x4fa008c0190b2e)))) (q (q (q (w 0x5e113805b123a 0x5f40a68011190e 0x68c2a985dd1122 0x23f400c84428037) (w 0x2b1c1b1801b0202 0x22440078ccf0772 0x2442882d912a6 0x1444480070016)) (q (w 0x1fb40068001112a 0xa4446400f8006 0x7d4643808b0022 0xd8c4a981a31122) (w 0x177400b800910a2 0xb644a981a30aa6 0x23f2008c00910a2 0xee4563801102ea))) (q (q (w 0xe643fc8ccf077e 0x2442882d9001e 0x1c005800d0fda 0x444a80051112) (w 0x3234113400f8006 0x5e19780118d86 0x6647e8ac50b2d 0x284404680af0ed5)) (q (w 0x2a544dc835f0032 0x254c0c880f50026 0x244288553112a 0x1c3c3e787ed0346) (w 0x1c0008891108e 0x244288399001e 0x4e00187ed001a 0x1aa400b845d0edd)))))) (q (q (q (q (w 0x543438b230f1e 0x4c1b589b30c16 0xb642a985dd1122 0x343f6800910a2) (w 0x1444480070016 0x4e0008003112a 0x7d43898011066d 0xefc1dc815f0322)) (q (w 0xb640078013199e 0x22443f6800910a2 0x1c00585530bba 0xc44a80051112) (w 0x1002004c00d0002 0x321c58787a7037e 0xe6c16c81fb03f2 0x42c00a892f0ece))) (q (q (w 0x89c2c486e4801f 0x54497800f16d6 0x177416c87470216 0x177400a87470886) (w 0x11bc30d400f8216 0x10e42bf81a9007e 0x11e4446849d0cfe 0x1b243118cab0c8a)) (q (w 0x1b4c085800d0bba 0x2c004800f10a2 0x225400288890aa6 0x1c00180011122) (w 0x1eac55740118732 0x1b7412b860b03f6 0x110c19b8485008a 0x4456f88f11592)))) (q (q (w 0x2c2ee88910e8e 0x22240858001112a 0x460048003000a 0x341cc886707a5) (w 0x29e40dd82bf0da6 0x2400788510022 0x1444485530016 0xc0008891112a)) (q (w 0x1c5c0ca400d800e 0xccc18081250e66 0xb1416d82d1001a 0x24085800f0022) (w 0x1c00585531122 0xc44a80051112 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h27 h28 h33 h36 h44 h58 h60 h64 h78 h79 h81 h91 h106 h111 h120 h127 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2060716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,Z955,(R (R Z1788 u33 33) u36 36),Z2753⟩,⟨⟨Z183,(R Z4108 u36 36),Z183,Z183⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z512,(R u57 (R u27 Z1248 27) 57),Z2256,Z3428⟩,⟨(R (R u79 Z775 79) u111 111),(R u78 Z1536 78),Z2541,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4022 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1851,(R Z2803 u120 120)⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),Z2020,Z3178⟩,⟨Z565,Z1337,(R u101 Z2311 101),Z3496⟩,⟨(R u79 Z809 79),(R u79 Z1582 79),Z2592,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u37 Z1880 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z377 u136 136),(R Z4150 u120 120),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1187,Z2064,(R u127 Z3246 127)⟩,⟨Z614,(R (R Z1442 u91 91) u124 124),Z2369,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2642,Z3895⟩⟩,⟨⟨⟨Z153,Z4077,Z153,Z153⟩,(R u21 Z1053 21),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨(R (R Z429 u10 10) u137 137),Z1206,Z2170,Z3322⟩,⟨(R u78 Z706 78),Z1501,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨Z923,Z1712,Z2677,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3995 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,Z1799,Z2767⟩,⟨⟨Z187,(R Z4114 u106 106),Z187,Z187⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨Z521,(R u121 Z1280 121),(R (R Z2272 u106 106) u124 124),Z3446⟩,⟨Z795,(R u78 Z1540 78),Z2557,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u148 148),Z1858,(R Z2827 u63 63)⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,(R u85 Z1156 85),Z2031,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u27 Z1352 27),Z2330,Z3506⟩,⟨(R u79 Z813 79),(R u127 (R u79 Z1589 79) 127),Z2607,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1035,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z389,Z4158,Z389,Z389⟩,Z1191,(R u57 Z2076 57),(R u127 (R Z3261 u111 111) 127)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1447,(R Z2376 u106 106),Z3603⟩,⟨Z896,Z1650,Z2647,Z3903⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2939 121)⟩,⟨(R u65 Z446 65),Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u78 Z719 78),Z1513,Z2480,Z3651⟩,⟨Z927,(R (R Z1735 u33 33) u36 36),(R (R Z2695 u120 120) u124 124),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z984 u81 81) u91 91),Z1809,Z2776⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4118 u106 106),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨(R Z534 u15 15),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3470⟩,⟨(R (R Z799 u14 14) u15 15),Z1544,(R (R Z2565 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,Z1867,(R u127 Z2849 127)⟩,⟨⟨(R u79 Z343 79),Z4139,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1166 85),Z2044,Z3200⟩,⟨Z595,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2341,Z3522⟩,⟨(R u78 Z817 78),Z1608,(R (R Z2616 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨Z402,Z1195,(R u121 Z2106 121),(R u127 Z3294 127)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1461 21),(R (R Z2408 u15 15) u63 63),Z3610⟩,⟨Z901,Z1655,(R u60 Z2652 60),Z3908⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨(R u78 Z486 78),Z1229,Z2205,Z3357⟩,⟨(R u79 Z756 79),(R Z1524 u14 14),(R Z2484 u111 111),Z3666⟩,⟨(R Z934 u81 81),Z1757,(R u37 (R u21 Z2710 21) 37),Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z4013,Z35,Z35⟩,Z990,Z1814,Z2797⟩,⟨⟨(R u78 Z288 78),Z4124,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z3158⟩,⟨(R u79 Z545 79),Z1317,(R u37 Z2290 37),Z3475⟩,⟨(R u79 (R u78 Z805 78) 79),Z1553,Z2588,Z3769⟩⟩,⟨⟨⟨Z88,(R Z4038 u36 36),Z88,Z88⟩,Z1026,(R u37 Z1873 37),Z2863⟩,⟨⟨Z371,(R Z4144 u120 120),Z371,Z371⟩,(R u85 Z1170 85),Z2052,Z3208⟩,⟨Z606,Z1431,(R Z2354 u14 14),Z3546⟩,⟨Z822,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2632,Z3868⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,(R u21 Z1046 21),Z1905,(R u121 Z2931 121)⟩,⟨Z406,Z1200,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u78 Z702 78),(R u85 Z1481 85),Z2444,Z3633⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),Z2660,Z3912⟩⟩,⟨⟨⟨Z179,(R Z4104 u36 36),Z179,Z179⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨(R u78 Z497 78),Z1235,Z2220,Z3375⟩,⟨(R u79 Z771 79),(R u78 Z1529 78),Z2488,Z3690⟩,⟨(R u27 Z944 27),Z1782,(R u101 (R u85 Z2736 85) 101),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3987,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z956 27),(R (R Z1789 u33 33) u36 36),Z2764⟩,⟨⟨Z184,(R Z4109 u36 36),Z184,Z184⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨(R u27 Z515 27),(R u57 (R u27 Z1251 27) 57),Z2258,Z3430⟩,⟨(R (R u79 Z776 79) u111 111),Z1537,Z2547,Z3697⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z4023 u106 106),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R (R Z1011 u28 28) u148 148),Z1852,Z2806⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4129 u120 120),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1142 21),Z2025,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z570,Z1338,(R u101 Z2320 101),Z3498⟩,⟨(R u79 Z810 79),(R u127 Z1583 127),Z2593,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u37 Z1885 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z383,Z4152,Z383,Z383⟩,Z1188,(R u57 Z2067 57),(R u127 (R Z3258 u111 111) 127)⟩,⟨Z615,(R (R Z1443 u91 91) u124 124),(R u78 Z2370 78),Z3599⟩,⟨(R u21 (R u1 Z849 1) 21),Z1645,Z2644,Z3898⟩⟩,⟨⟨⟨Z155,(R Z4080 u36 36),Z155,Z155⟩,(R u21 Z1057 21),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨(R u65 Z434 65),Z1213,Z2188,Z3323⟩,⟨(R u78 Z715 78),Z1504,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨Z924,Z1729,Z2683,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3997,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z972,Z1800,Z2768⟩,⟨⟨Z190,(R Z4115 u106 106),Z190,Z190⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R Z3129 u63 63)⟩,⟨(R u27 Z522 27),(R (R Z1282 u81 81) u91 91),(R (R Z2273 u106 106) u124 124),Z3447⟩,⟨Z796,Z1541,Z2560,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z1861,(R Z2828 u63 63)⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,(R u85 Z1157 85),(R Z2033 u36 36),Z3196⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u27 Z1353 27),Z2332,Z3517⟩,⟨(R u78 Z814 78),(R u127 (R u79 Z1595 79) 127),Z2610,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨Z395,Z4159,Z395,Z395⟩,Z1192,(R u57 Z2080 57),(R u127 (R Z3262 u111 111) 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1449 21),Z2383,Z3604⟩,⟨Z897,Z1652,Z2648,Z3905⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨(R u65 Z449 65),Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u78 Z720 78),Z1515,Z2481,Z3661⟩,⟨Z929,Z1750,(R (R Z2698 u120 120) u124 124),(R Z3928 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z985 u81 81),Z1810,Z2777⟩,⟨⟨(R u78 Z284 78),(R Z4119 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z539 79),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3471⟩,⟨(R (R Z800 u14 14) u15 15),(R u78 Z1545 78),(R (R Z2567 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z1868,(R u127 Z2850 127)⟩,⟨⟨(R u79 Z346 79),Z4141,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),Z2046,Z3205⟩,⟨Z599,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2343,Z3524⟩,⟨(R u78 Z818 78),Z1609,(R (R Z2618 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨Z403,Z1196,(R u121 Z2109 121),(R u127 Z3300 127)⟩,⟨(R u78 Z651 78),(R u21 Z1462 21),Z2435,Z3612⟩,⟨Z903,Z1656,Z2654,Z3909⟩⟩,⟨⟨⟨Z176,(R Z4096 u120 120),Z176,Z176⟩,Z1076,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨Z488,(R Z1230 u120 120),(R Z2217 u111 111),Z3359⟩,⟨(R u79 Z761 79),(R Z1525 u14 14),(R Z2485 u111 111),Z3668⟩,⟨Z936,(R Z1760 u106 106),(R u37 (R u21 Z2716 21) 37),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,Z1846,Z2798⟩,⟨⟨(R u78 Z290 78),Z4125,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1131 21),(R Z2009 u111 111),Z3166⟩,⟨Z547,Z1322,(R u37 Z2291 37),Z3488⟩,⟨(R u79 (R u78 Z806 78) 79),(R u27 Z1554 27),Z2589,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4039 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u37 Z1875 37),Z2869⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,(R u85 Z1171 85),Z2055,Z3209⟩,⟨Z607,Z1432,Z2358,Z3547⟩,⟨Z823,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2639,Z3870⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R u21 Z1048 21),(R u37 Z1906 37),(R u121 Z2932 121)⟩,⟨(R u1 Z417 1),Z1201,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3318⟩,⟨(R u78 Z703 78),(R u85 Z1490 85),Z2450,Z3635⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R u60 Z2662 60),Z3913⟩⟩,⟨⟨⟨Z180,(R Z4105 u36 36),Z180,Z180⟩,(R u21 Z1081 21),Z1957,(R u121 Z2981 121)⟩,⟨Z499,(R u57 (R u27 Z1239 27) 57),(R Z2221 u111 111),Z3384⟩,⟨(R (R u79 Z772 79) u111 111),Z1530,(R u57 Z2490 57),Z3691⟩,⟨(R u27 Z945 27),Z1784,(R u101 (R u85 Z2742 85) 101),(R Z3936 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,Z1796,Z2765⟩,⟨⟨Z185,(R (R Z4110 u36 36) u120 120),Z185,Z185⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z3105⟩,⟨Z516,(R u121 Z1268 121),Z2267,Z3441⟩,⟨Z777,(R u78 Z1538 78),Z2548,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1013 u28 28) u148 148),Z1853,Z2812⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4131,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),Z2026,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1339,(R Z2325 u111 111),Z3500⟩,⟨(R u79 Z811 79),(R u79 Z1587 79),Z2594,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1033,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z385,(R Z4154 u120 120),Z385,Z385⟩,Z1189,(R u57 Z2070 57),(R u127 Z3259 127)⟩,⟨Z616,(R (R Z1444 u91 91) u124 124),(R u78 Z2371 78),Z3601⟩,⟨Z883,Z1646,Z2645,Z3900⟩⟩,⟨⟨⟨Z158,(R Z4082 u106 106),Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨(R u65 Z437 65),Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u78 Z717 78),Z1507,Z2473,Z3645⟩,⟨Z925,Z1732,Z2689,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,Z1801,Z2770⟩,⟨⟨Z191,(R Z4116 u106 106),Z191,Z191⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u27 Z528 27),Z1288,(R (R Z2275 u106 106) u124 124),Z3449⟩,⟨Z797,(R u78 Z1542 78),(R (R Z2562 u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,Z1865,(R Z2830 u63 63)⟩,⟨⟨(R u79 Z334 79),Z4136,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1158 85),(R Z2034 u36 36),Z3198⟩,⟨Z592,(R u27 Z1355 27),Z2335,Z3519⟩,⟨(R u78 Z815 78),(R u127 (R u79 Z1599 79) 127),Z2613,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z400,(R Z4163 u120 120),Z400,Z400⟩,Z1193,(R Z2086 u33 33),(R u127 (R Z3263 u111 111) 127)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1452 21),Z2387,Z3608⟩,⟨Z898,Z1653,(R u60 Z2649 60),(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R u85 Z1068 85),(R u101 Z1935 101),(R u121 Z2941 121)⟩,⟨(R u65 Z450 65),Z1222,Z2198,Z3351⟩,⟨(R u78 Z721 78),Z1518,(R Z2482 u111 111),Z3663⟩,⟨(R Z930 u81 81),Z1751,(R (R Z2699 u120 120) u124 124),(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z988 u81 81) u91 91),Z1811,Z2778⟩,⟨⟨Z285,(R (R Z4120 u106 106) u120 120),Z285,Z285⟩,Z1128,(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z542,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3472⟩,⟨(R (R Z801 u14 14) u15 15),(R u78 Z1546 78),Z2574,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,Z1869,(R u127 Z2852 127)⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2048,Z3206⟩,⟨Z601,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2346,Z3525⟩,⟨(R u78 Z819 78),Z1614,(R (R Z2619 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z404,Z1197,(R Z2112 u106 106),Z3306⟩,⟨(R u78 Z698 78),(R Z1470 u157 157),Z2437,Z3613⟩,⟨Z904,Z1657,(R u60 Z2656 60),Z3910⟩⟩,⟨⟨⟨Z177,Z4100,Z177,Z177⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R u121 Z2945 121)⟩,⟨(R u78 Z491 78),(R Z1231 u120 120),(R Z2218 u111 111),Z3372⟩,⟨(R u79 Z762 79),(R Z1526 u14 14),(R Z2486 u111 111),Z3670⟩,⟨(R u27 Z941 27),(R Z1763 u106 106),(R u37 (R u21 Z2719 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,Z993,Z1848,Z2799⟩,⟨⟨(R u78 Z291 78),Z4126,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1132 21),Z2011,Z3167⟩,⟨(R u79 Z551 79),Z1335,(R u101 Z2307 101),Z3491⟩,⟨(R u79 (R u78 Z807 78) 79),(R u27 Z1558 27),Z2590,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1028,(R u37 Z1876 37),Z2875⟩,⟨⟨(R Z374 u136 136),Z4148,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1180,(R Z2058 u120 120),Z3210⟩,⟨Z612,Z1434,(R u78 Z2359 78),Z3550⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1630 u64 64) u160 160),Z2640,Z3871⟩⟩,⟨⟨⟨Z149,Z4074,Z149,Z149⟩,(R u21 Z1049 21),(R u37 Z1907 37),(R u121 Z2933 121)⟩,⟨(R u1 Z420 1),Z1202,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u78 Z704 78),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3637⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R u60 Z2665 60),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z181,(R Z4106 u36 36),Z181,Z181⟩,(R u21 Z1083 21),Z1958,(R (R Z2998 u106 106) u124 124)⟩,⟨(R u78 Z502 78),(R u57 Z1242 57),(R Z2222 u111 111),Z3385⟩,⟨(R (R u79 Z773 79) u111 111),(R u78 Z1532 78),(R Z2511 u33 33),Z3692⟩,⟨Z946,Z1785,(R u101 (R u85 Z2745 85) 101),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3993 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,Z968,Z1797,Z2766⟩,⟨⟨Z186,(R Z4112 u36 36),Z186,Z186⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨(R u27 Z520 27),(R u121 Z1271 121),(R (R Z2270 u106 106) u124 124),Z3445⟩,⟨Z794,Z1539,Z2551,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u148 148),Z1854,Z2813⟩,⟨⟨(R u79 Z331 79),Z4133,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1154 u151 151),Z2027,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1340,Z2329,Z3505⟩,⟨(R u79 Z812 79),(R u127 Z1588 127),Z2604,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1034,(R u101 Z1889 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z386,(R Z4155 u120 120),Z386,Z386⟩,Z1190,(R u57 Z2074 57),(R u127 (R Z3260 u111 111) 127)⟩,⟨Z617,(R (R Z1445 u91 91) u124 124),(R u78 Z2375 78),Z3602⟩,⟨Z894,Z1647,Z2646,Z3901⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4084,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨(R u65 Z443 65),Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u78 Z718 78),Z1511,Z2478,Z3649⟩,⟨Z926,(R (R Z1734 u33 33) u36 36),(R (R Z2694 u120 120) u124 124),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z983 u81 81) u91 91),Z1808,Z2771⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z4117 u106 106),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨(R u27 Z532 27),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3469⟩,⟨(R (R Z798 u14 14) u15 15),(R u78 Z1543 78),(R (R Z2563 u58 58) u178 178),Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,Z1866,(R Z2832 u63 63)⟩,⟨⟨(R u79 Z335 79),(R Z4137 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1159 85),Z2042,Z3199⟩,⟨Z594,(R u27 Z1358 27),Z2340,Z3521⟩,⟨(R u78 Z816 78),Z1606,(R (R Z2615 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4067 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨Z401,Z1194,(R u121 Z2102 121),(R u127 Z3293 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1456 21),(R (R Z2406 u15 15) u63 63),Z3609⟩,⟨Z899,Z1654,Z2651,(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,(R u85 Z1073 85),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨Z455,Z1225,Z2204,Z3352⟩,⟨(R u78 Z723 78),(R Z1521 u14 14),(R Z2483 u111 111),Z3665⟩,⟨(R Z932 u81 81),Z1754,Z2700,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4009 u120 120),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z989,Z1813,Z2796⟩,⟨⟨(R u78 Z287 78),(R Z4122 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1129,(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨(R u79 Z543 79),Z1316,(R u37 Z2287 37),Z3473⟩,⟨(R u79 (R u78 Z804 78) 79),Z1548,Z2579,Z3765⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z1025,Z1870,(R Z2855 u120 120)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u85 Z1169 85),Z2050,Z3207⟩,⟨Z605,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3545⟩,⟨Z820,Z1620,Z2626,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121)⟩,⟨Z405,Z1199,Z2122,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u78 Z699 78),(R u85 Z1475 85),Z2439,Z3632⟩,⟨Z906,Z1658,(R u60 Z2658 60),Z3911⟩⟩,⟨⟨⟨Z178,(R (R Z4103 u36 36) u106 106),Z178,Z178⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u121 Z2977 121)⟩,⟨(R u78 Z496 78),(R Z1232 u120 120),(R Z2219 u111 111),Z3373⟩,⟨(R u79 Z764 79),Z1527,Z2487,Z3689⟩,⟨Z943,Z1765,(R u37 (R u21 Z2720 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4021,(R u1 Z42 1),(R u1 Z42 1)⟩,Z995,Z1849,(R Z2802 u120 120)⟩,⟨⟨(R u78 Z293 78),Z4127,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1133 21),Z2019,Z3168⟩,⟨(R u79 Z556 79),Z1336,(R u101 Z2310 101),Z3495⟩,⟨(R u79 Z808 79),(R (R Z1577 u15 15) u63 63),Z2591,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1030,(R u37 Z1879 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z375 u136 136),Z4149,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1182,(R Z2061 u120 120),(R u127 Z3239 127)⟩,⟨Z613,Z1437,(R u78 Z2365 78),Z3551⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2641,Z3872⟩⟩,⟨⟨⟨Z152,(R Z4075 u120 120),Z152,Z152⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u121 Z2934 121)⟩,⟨(R u1 Z421 1),Z1205,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3321⟩,⟨(R u78 Z705 78),Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2676,Z3916⟩⟩,⟨⟨⟨Z182,(R Z4107 u36 36),Z182,Z182⟩,(R u21 Z1084 21),(R u37 Z1959 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R Z509 u106 106),(R u57 Z1245 57),Z2254,Z3424⟩,⟨(R (R u79 Z774 79) u111 111),Z1533,(R u121 Z2516 121),Z3694⟩,⟨(R u27 Z954 27),(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
