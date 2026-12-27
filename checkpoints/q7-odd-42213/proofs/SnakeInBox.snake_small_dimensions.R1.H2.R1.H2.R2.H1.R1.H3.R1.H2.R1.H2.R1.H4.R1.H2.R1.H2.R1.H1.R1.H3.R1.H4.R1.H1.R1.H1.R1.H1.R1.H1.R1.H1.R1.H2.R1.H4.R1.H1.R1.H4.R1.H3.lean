import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s2752404 : Store4 := (node (node (node (node (node (lf 57349) (lf 29140480991253) (lf 69825364451415) (lf 3244349)) (node (lf 14161207443) (lf 69823216672815) (lf 8121032807) (lf 12080021532)) (node (lf 29140078370853) (lf 57179973926980) (lf 2007267) (lf 15772074038)) (node (lf 876603) (lf 50583239802948) (lf 69826371108926) (lf 876603))) (node (node (lf 1409359877) (lf 30239992635415) (lf 6510329936) (lf 3342667)) (node (lf 14295408773) (lf 35738289143856) (lf 16712016041) (lf 12215148598)) (node (lf 125906229502117) (lf 5436448837) (lf 16712114357) (lf 14362001475)) (node (lf 11879686309) (lf 51682885550102) (lf 3252619) (lf 11879686309))) (node (node (lf 2617434119) (lf 8254906427) (lf 128108474179749) (lf 3178861)) (node (lf 14429642887) (lf 6778626117) (lf 15906676909) (lf 11274813480)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 141303956185305) (lf 126458065109076)) (node (lf 12819226791) (lf 6241869907) (lf 3277079) (lf 12819226791))) (node (node (lf 9740061023700435124228) (lf 35738221912093) (lf 495453140528185382) (lf 12080021520)) (node (lf 12550627475) (lf 5302181895) (lf 17248936113) (lf 12080382004)) (node (lf 26940786663433) (lf 6107603027) (lf 1144052309766652090) (lf 16643981408)) (node (lf 3959857203) (lf 6510321749) (lf 3309863) (lf 3959857203)))) (node (node (node (lf 548871) (lf 29140413874196) (lf 12913288357932668993614) (lf 3244351)) (node (lf 46731190509587) (lf 11732696719620923899950) (lf 66527500738601) (lf 1597468)) (node (lf 55528088969221) (lf 647245) (lf 2023651) (lf 1597504)) (node (lf 1532077) (lf 9003002018649834406084) (lf 9445881521099734106334) (lf 1532077))) (node (node (lf 2483200005) (lf 30239925518358) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 1237015) (lf 4362567728) (lf 909419) (lf 14228414548)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 17114800375) (lf 15301640259)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 3326211) (lf 15906218149))) (node (node (lf 11208302727) (lf 16845873339) (lf 8707908163813707907236) (lf 3342701)) (node (lf 12282159239) (lf 6778560517) (lf 69826438291535) (lf 117659019165736)) (node (lf 100616656707719) (lf 14027448519) (lf 1121531563521933528) (lf 139652204838996)) (node (lf 35737416622121) (lf 4501428942933745877018) (lf 3277083) (lf 35737416622121))) (node (node (lf 44533509398537) (lf 4094074925) (lf 127008828350631) (lf 1597456)) (node (lf 1826971) (lf 56630687948871) (lf 1071986469257216176) (lf 15772057652)) (node (lf 468400752277372936) (lf 102157552558725185994768402) (lf 7315628093) (lf 15772450916)) (node (lf 3959840787) (lf 6510321693) (lf 3244331) (lf 3959840787)))) (node (node (node (lf 1335429) (lf 1098981675319574692) (lf 17114587355) (lf 3227973)) (node (lf 46732801187861) (lf 17114325179) (lf 136904835916005) (lf 15301640220)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 2056403) (lf 15301640256)) (node (lf 1053944579064430754) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 1107989974220161174) (lf 59930162520133) (lf 3277151)) (node (lf 1252047976952643590) (lf 680003) (lf 1958123) (lf 15302156388)) (node (lf 56628003282983) (lf 15906480325) (lf 17114783975) (lf 1925315)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 3260685) (lf 4228259887))) (node (node (lf 11208417415) (lf 35738222026805) (lf 1892455) (lf 3342703)) (node (lf 1237141) (lf 125908377247941) (lf 17114718439) (lf 15771959336)) (node (lf 127005875298439) (lf 6510223439) (lf 1040507) (lf 14362173526)) (node (lf 26941055115281) (lf 1810525) (lf 3195173) (lf 26941055115281))) (node (node (lf 3422724115) (lf 12685099180) (lf 8781695141208057757862) (lf 15301640208)) (node (lf 319523) (lf 127008023044231) (lf 1007699) (lf 12214362166)) (node (lf 1044931881915957412) (lf 14698602707) (lf 67077457805372) (lf 15772467302)) (node (lf 12148170899) (lf 105180088500219139439820828) (lf 3178801) (lf 12148170899)))) (node (node (node (lf 1597575) (lf 1098981675319459988) (lf 17114587343) (lf 3195211)) (node (lf 12147925139) (lf 17114325167) (lf 136904835915945) (lf 16643981340)) (node (lf 99517145063557) (lf 1925327) (lf 1728691) (lf 16643981376)) (node (lf 7315267629) (lf 52232641372183) (lf 3162371) (lf 7315267629))) (node (node (lf 1105927) (lf 1531963) (lf 486445941139456068) (lf 3162467)) (node (lf 1237127) (lf 1728707) (lf 7315693645) (lf 16644333688)) (node (lf 56628540203047) (lf 7449747535) (lf 16577781943) (lf 17047249022)) (node (lf 7449600047) (lf 16711885015) (lf 3293461) (lf 7449600047))) (node (node (lf 22541129293831) (lf 4094124061) (lf 61029808136231) (lf 229392)) (node (lf 14563844233) (lf 1026932878448541828) (lf 140203773452495) (lf 12080144436)) (node (lf 8486322024707295297670) (lf 6510223377) (lf 8523833403) (lf 15301640288)) (node (lf 11879702697) (lf 6241869909) (lf 3326245) (lf 11879702697))) (node (node (lf 10134659219) (lf 35738356211759) (lf 1908841) (lf 17046683664)) (node (lf 1368227) (lf 7047012421) (lf 679987) (lf 12214599734)) (node (lf 1044931881915941000) (lf 51132995625029) (lf 69826438225983) (lf 17046683755)) (node (lf 6863008549520194945170) (lf 69825498701915) (lf 3227955) (lf 6863008549520194945170))))) (node (node (node (node (lf 155653) (lf 33538661720085) (lf 69825364418639) (lf 3309885)) (node (lf 7748434236364146507923) (lf 11732417495893935570990) (lf 66527500754985) (lf 12214255644)) (node (lf 55528357437477) (lf 57179302821896) (lf 2007251) (lf 136351656640566)) (node (lf 10994736881380318609442) (lf 50583239802900) (lf 141304358756543) (lf 10994736881380318609442))) (node (node (lf 2483101701) (lf 34638307581975) (lf 6510313552) (lf 3178833)) (node (lf 14295670933) (lf 4362584124) (lf 1117020816129425576) (lf 1335360)) (node (lf 125906229436549) (lf 6241787981) (lf 16443547861) (lf 14362894422)) (node (lf 12685025453) (lf 122610110881991) (lf 3260675) (lf 12685025453))) (node (node (lf 4764917767) (lf 4501284810151336230938) (lf 130307497435301) (lf 3195245)) (node (lf 14429905047) (lf 5167947781) (lf 130307497500845) (lf 11274838056)) (node (lf 100617059377319) (lf 6375989263) (lf 9445854497302812360920) (lf 14227955796)) (node (lf 16040452263) (lf 8255152219) (lf 3293463) (lf 16040452263))) (node (node (lf 11342520455) (lf 4362575917) (lf 495452590436827174) (lf 12214255632)) (node (lf 119859250946194) (lf 6912925767) (lf 17248919729) (lf 125356405981236)) (node (lf 26940786647049) (lf 5704933395) (lf 8255283293) (lf 17046683744)) (node (lf 3557187603) (lf 53332555767837) (lf 3326247) (lf 3557187603)))) (node (node (node (lf 9518817198302440767492) (lf 32988905898004) (lf 12913288357382577635406) (lf 3277119)) (node (lf 46732801122323) (lf 11732696719070832541742) (lf 7047258153) (lf 14227767324)) (node (lf 29140078338053) (lf 745549) (lf 2023635) (lf 14227767360)) (node (lf 1925295) (lf 8117540287063797563540) (lf 9445881521099734106302) (lf 1925295))) (node (node (lf 4630683653) (lf 34088551759894) (lf 15504023779) (lf 3178845)) (node (lf 47832446984211) (lf 1597507) (lf 876643) (lf 14362632278)) (node (lf 1368103) (lf 7315628109) (lf 16712130791) (lf 15302418532)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 3350935) (lf 15906349229))) (node (node (lf 13355786375) (lf 12819325083) (lf 9003056068993060733092) (lf 3211631)) (node (lf 14429642887) (lf 55531042086981) (lf 69826438291503) (lf 11275075624)) (node (lf 127005875314855) (lf 14966972615) (lf 1153058410315186392) (lf 14362083414)) (node (lf 26941189333009) (lf 14967087323) (lf 3293467) (lf 26941189333009))) (node (node (lf 360297316978098184) (lf 4094074909) (lf 131407143297191) (lf 14227767312)) (node (lf 1827007) (lf 56630151012359) (lf 1153052362329948336) (lf 136351522422836)) (node (lf 468400752277356552) (lf 14430150867) (lf 8188166236) (lf 136354743648356)) (node (lf 92484965266054652776169490) (lf 6241820749) (lf 3260715) (lf 92484965266054652776169490)))) (node (node (node (lf 1597573) (lf 1098981675319574676) (lf 140202699579599) (lf 3293509)) (node (lf 46732801122309) (lf 12819292335) (lf 128108608659625) (lf 15435874332)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 2056371) (lf 15435874368)) (node (lf 1417261) (lf 9003002018649834291348) (lf 9408965512754617893054) (lf 1417261))) (node (node (lf 11074183301) (lf 1107986125593821334) (lf 59930162520101) (lf 3293535)) (node (lf 1237139) (lf 811075) (lf 1925347) (lf 15436374118)) (node (lf 30239321546759) (lf 1695823) (lf 17114783959) (lf 16643981379)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 3178773) (lf 7449485359))) (node (node (lf 13355901063) (lf 35738222026781) (lf 61029808365639) (lf 3252619)) (node (lf 10134659209) (lf 125907840311429) (lf 16040911055) (lf 139649252048936)) (node (lf 6715398561535624495238) (lf 53331750412305) (lf 1007707) (lf 15772336214)) (node (lf 35737416605713) (lf 53332555817045) (lf 3227941) (lf 35737416605713))) (node (node (lf 5570207763) (lf 1564735) (lf 9076843046387410583718) (lf 15435874320)) (node (lf 417827) (lf 963883583311200390) (lf 1007667) (lf 13087719478)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 7248511036) (lf 136354877866086)) (node (lf 12550856883) (lf 14832845004) (lf 3260721) (lf 12550856883)))) (node (node (node (lf 1335443) (lf 1499191) (lf 53332690051153) (lf 3244363)) (node (lf 14295408787) (lf 1144019321196298414) (lf 16712016101) (lf 17046683676)) (node (lf 125906229469349) (lf 1794243) (lf 9224480056518695862450) (lf 17046683712)) (node (lf 4094009381) (lf 51682885648454) (lf 3187075) (lf 4094009381))) (node (node (lf 1543577607) (lf 4228358203) (lf 486445941139456036) (lf 3228003)) (node (lf 1499287) (lf 1859779) (lf 7315693613) (lf 17046986878)) (node (lf 56628540137479) (lf 6375989319) (lf 16577650871) (lf 117661971955796)) (node (lf 4058562945784431820814) (lf 16711885013) (lf 3326229) (lf 4058562945784431820814))) (node (node (lf 2751537159) (lf 35738221977645) (lf 495453140528414790) (lf 286736)) (node (lf 118757323341960) (lf 1630279) (lf 140203773452463) (lf 13087703092)) (node (lf 1384489) (lf 12396644407632502292496) (lf 17114816731) (lf 15435874400)) (node (lf 11879686313) (lf 51133398294557) (lf 3211559) (lf 11879686313))) (node (node (lf 12013707411) (lf 69823350956087) (lf 66527500755045) (lf 286748)) (node (lf 1466531) (lf 4765294601) (lf 67076786634802) (lf 125356540198966)) (node (lf 385069) (lf 51132995624981) (lf 69827176546398) (lf 17047576702)) (node (lf 1482805) (lf 53332690001999) (lf 3277107) (lf 1482805))))) (node (node (node (node (lf 548869) (lf 32988906012708) (lf 12913153249393756520526) (lf 3326269)) (node (lf 1220629) (lf 11732696719620923932726) (lf 7047274537) (lf 524316)) (node (lf 29139809902597) (lf 57179973926920) (lf 2007219) (lf 139650191573046)) (node (lf 1433773) (lf 46734747664404) (lf 140204578824415) (lf 1433773))) (node (node (lf 4630585349) (lf 34088551858214) (lf 1859683) (lf 3211601)) (node (lf 117110136283269) (lf 35738289143856) (lf 1925227) (lf 1335363)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 16443547829) (lf 786499)) (node (lf 15906250925) (lf 119311441649815) (lf 3293443) (lf 15906250925))) (node (node (lf 4765048839) (lf 12819341499) (lf 9003074085041039229124) (lf 3244397)) (node (lf 14429642899) (lf 6778691653) (lf 1067481769849749676) (lf 13087604776)) (node (lf 96218610196615) (lf 7449731087) (lf 1153058410315284712) (lf 15772319828)) (node (lf 16040583343) (lf 6376087635) (lf 3326231) (lf 16040583343))) (node (node (lf 11342520453) (lf 4362575901) (lf 135805726957799) (lf 524304)) (node (lf 33537051025429) (lf 5839052807) (lf 1153052362330144976) (lf 126455917625396)) (node (lf 468400752277372964) (lf 6107619411) (lf 8255283261) (lf 126459138850916)) (node (lf 3959873587) (lf 6510321741) (lf 3162411) (lf 3959873587)))) (node (node (node (lf 1106053) (lf 103915996881045) (lf 140202699612375) (lf 3326271)) (node (lf 29139004465157) (lf 12819325111) (lf 8121032745) (lf 14362001436)) (node (lf 55528894341157) (lf 745551) (lf 2023603) (lf 14362001472)) (node (lf 1532067) (lf 9003002018649834406036) (lf 9445881521099733975230) (lf 1532067))) (node (node (lf 4630814725) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3211615)) (node (lf 47832446984199) (lf 565315) (lf 1007723) (lf 786467)) (node (lf 30239724216359) (lf 14027432133) (lf 16712130775) (lf 15435874371)) (node (lf 1433647) (lf 9076798002144061571222) (lf 3211529) (lf 1433647))) (node (node (lf 11208351879) (lf 16845889723) (lf 9003074083391570215076) (lf 3285391)) (node (lf 14429905047) (lf 55531042021381) (lf 13503516619794991923246) (lf 126455112319016)) (node (lf 127004935774343) (lf 16040714439) (lf 1153058410180968664) (lf 125358687682646)) (node (lf 35737416622097) (lf 16846135515) (lf 3326235) (lf 35737416622097))) (node (node (lf 1543675923) (lf 4094009373) (lf 9076870068535266394310) (lf 14362001424)) (node (lf 999903581216882830) (lf 56630687883271) (lf 1153052362061512880) (lf 139650057355316)) (node (lf 92919941079177) (lf 14698586323) (lf 8188166204) (lf 139653278580836)) (node (lf 12282405043) (lf 51132995575837) (lf 3309867) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 1098977826827436180) (lf 14967038159) (lf 3342661)) (node (lf 10182836931262867980292) (lf 140200551833775) (lf 16712016103) (lf 876572)) (node (lf 99517413531813) (lf 1794253) (lf 1859795) (lf 876608)) (node (lf 3288703013) (lf 1761367) (lf 17249067257) (lf 3288703013))) (node (node (lf 13221666949) (lf 1107989974220062870) (lf 55531981545509) (lf 3318163)) (node (lf 12282159251) (lf 1614019) (lf 2056427) (lf 1335403)) (node (lf 56628540153895) (lf 5436465223) (lf 17114783927) (lf 16644595832)) (node (lf 4228243495) (lf 136903762043093) (lf 3227925) (lf 4228243495))) (node (node (lf 13356032135) (lf 4362575931) (lf 61029808365607) (lf 3187075)) (node (lf 14563860617) (lf 125908377182341) (lf 16040911023) (lf 100067638165556)) (node (lf 8486322024707362447522) (lf 6510223437) (lf 1007675) (lf 136353804124246)) (node (lf 35737416572945) (lf 6510321755) (lf 3260709) (lf 35737416572945))) (node (node (lf 1812127763) (lf 35738356244535) (lf 9076870068535266164902) (lf 1925136)) (node (lf 811043) (lf 1035941177349128326) (lf 811091) (lf 116560447045686)) (node (lf 1044928033423917192) (lf 8043744303020015894674) (lf 2089087) (lf 139653412798566)) (node (lf 12282388627) (lf 1826911) (lf 3326257) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 34638307680295) (lf 53332622934096) (lf 3260747)) (node (lf 117110136283283) (lf 35738356260913) (lf 15638241449) (lf 11275624488)) (node (lf 125905424130181) (lf 1925339) (lf 16712114405) (lf 14227767363)) (node (lf 7315234853) (lf 51682885648406) (lf 3195139) (lf 7315234853))) (node (node (lf 2617319431) (lf 4094124083) (lf 468429893160960036) (lf 3309923)) (node (lf 1761431) (lf 1613893) (lf 13429720636300764741676) (lf 98967321215016)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 2039929) (lf 14227865684)) (node (lf 11879702695) (lf 136354006221012) (lf 3211543) (lf 11879702695))) (node (node (lf 2751537157) (lf 35738221977629) (lf 495453140528414758) (lf 1335312)) (node (lf 1270046982634954770) (lf 5839118407) (lf 9372022478413690945710) (lf 116560312827956)) (node (lf 26940786663461) (lf 1728595) (lf 17114816699) (lf 876640)) (node (lf 1466419) (lf 6241869853) (lf 3227943) (lf 1466419))) (node (node (lf 14161191059) (lf 69823350956079) (lf 7047274597) (lf 1335324)) (node (lf 1859747) (lf 7047094341) (lf 2023669) (lf 126456051843126)) (node (lf 483373) (lf 46734814781461) (lf 69827176546366) (lf 139654620758136)) (node (lf 33538661834789) (lf 69825498701911) (lf 3309875) (lf 33538661834789))))) (node (node (node (node (lf 155655) (lf 32988906012692) (lf 12913288357932669026382) (lf 3211583)) (node (lf 29139004465171) (lf 11732696719620923932718) (lf 8121032805) (lf 548892)) (node (lf 55528894308389) (lf 57179973910536) (lf 2056439) (lf 548928)) (node (lf 1417379) (lf 50583239688212) (lf 140204578824383) (lf 1417379))) (node (node (lf 1409392645) (lf 34088551858198) (lf 6913040483) (lf 3277139)) (node (lf 954862087049461892) (lf 4362584112) (lf 893035) (lf 1597603)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 16443416757) (lf 1597536)) (node (lf 12684992677) (lf 122609976631495) (lf 3318163) (lf 12684992677))) (node (node (lf 10134560903) (lf 12685107355) (lf 9003074085041039229092) (lf 3309933)) (node (lf 118209782145171) (lf 5704818693) (lf 1957999) (lf 116559507521576)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 1153058410315284696) (lf 136353669906516)) (node (lf 1450033) (lf 8255168603) (lf 3195163) (lf 1450033))) (node (node (lf 9887797121271134789636) (lf 33538661785629) (lf 128108608413863) (lf 548880)) (node (lf 51131384569877) (lf 6912794631) (lf 1153052362330144944) (lf 12080472116)) (node (lf 468396903785332744) (lf 5839151123) (lf 8255152189) (lf 15301697636)) (node (lf 3691405331) (lf 53332555702301) (lf 3195179) (lf 3691405331)))) (node (node (node (lf 1204357) (lf 846776247694688404) (lf 14967070935) (lf 3350935)) (node (lf 46731190509573) (lf 140200551866551) (lf 15638257893) (lf 786460)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 2056419) (lf 786496)) (node (lf 1925307) (lf 9002984002601856041108) (lf 9445881521099197104318) (lf 1925307))) (node (node (lf 11074084997) (lf 1107989974220161190) (lf 1876069) (lf 3244383)) (node (lf 1252030384766599174) (lf 581699) (lf 1941739) (lf 1335392)) (node (lf 25841275035655) (lf 14832738501) (lf 16712130743) (lf 1925187)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 3293449) (lf 3288719399))) (node (node (lf 13355835527) (lf 1548349) (lf 9003074085041038983332) (lf 3309935)) (node (lf 118209782145159) (lf 97926681115943859833552900) (lf 13503584176538449985582) (lf 11275165736)) (node (lf 127005875364007) (lf 1712209) (lf 2056315) (lf 126458199326806)) (node (lf 35737416605737) (lf 16846151899) (lf 3178789) (lf 35737416605737))) (node (node (lf 1812111379) (lf 95507501207548606221221916) (lf 9076870068535266394278) (lf 786448)) (node (lf 303139) (lf 127008023109831) (lf 1007715) (lf 12214337590)) (node (lf 792726454291169416) (lf 14295916691) (lf 8188035132) (lf 15435915366)) (node (lf 12550840499) (lf 6241820701) (lf 3326251) (lf 12550840499)))) (node (node (node (lf 1335431) (lf 9002857884217955877012) (lf 17114587351) (lf 3162443)) (node (lf 10182981046450943836164) (lf 17114325175) (lf 15638257833) (lf 1925148)) (node (lf 125905692598437) (lf 1794255) (lf 1859763) (lf 1925184)) (node (lf 4094042157) (lf 52232641470487) (lf 17249059064) (lf 4094042157))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 59930162274341) (lf 3342687)) (node (lf 14429642899) (lf 1630403) (lf 1941613) (lf 1925283)) (node (lf 56627600613383) (lf 6376005711) (lf 16577781975) (lf 17046683715)) (node (lf 7449468967) (lf 14564384981) (lf 3277077) (lf 7449468967))) (node (node (lf 1122313) (lf 4094124085) (lf 56631493189671) (lf 3219847)) (node (lf 1777813) (lf 954875284410613892) (lf 17114718383) (lf 12080119860)) (node (lf 8486285992611741450374) (lf 53331750395921) (lf 8523833435) (lf 139652339056726)) (node (lf 11215908654132681342992) (lf 53332555816989) (lf 3309861) (lf 11215908654132681342992))) (node (node (lf 3422740499) (lf 69823350956091) (lf 9076870067985174806694) (lf 16643981328)) (node (lf 1351843) (lf 5436399685) (lf 811059) (lf 117659958689846)) (node (lf 1044931881915957384) (lf 1744981) (lf 69827243532351) (lf 16644923512)) (node (lf 12550824083) (lf 53332690034775) (lf 3162419) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 34638307680279) (lf 6510329948) (lf 3293515)) (node (lf 12147925125) (lf 35738289143856) (lf 136904835899561) (lf 12080930868)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 16712114389) (lf 14228676692)) (node (lf 7315365933) (lf 47834259308566) (lf 3227907) (lf 7315365933))) (node (node (lf 4764803079) (lf 4228341811) (lf 486445941139210276) (lf 3342691)) (node (lf 12282159239) (lf 5704884293) (lf 15906676941) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 141303956300009) (lf 125358553464916)) (node (lf 12819243183) (lf 6376104027) (lf 3227927) (lf 12819243183))) (node (node (lf 2751602697) (lf 4362575925) (lf 468430992672604198) (lf 11274616848)) (node (lf 1270064574820999186) (lf 6912860231) (lf 17248936173) (lf 117659824472116)) (node (lf 22542605918217) (lf 5839167571) (lf 16846119099) (lf 1925216)) (node (lf 3691421747) (lf 53332555767885) (lf 3260711) (lf 3691421747))) (node (node (lf 12013723795) (lf 69823216705591) (lf 57731273498665) (lf 11274616860)) (node (lf 1351717) (lf 5436383241) (lf 2056437) (lf 12214689846)) (node (lf 483375) (lf 51132995510293) (lf 69827176415294) (lf 483375)) (node (lf 33538661834773) (lf 69825498701903) (lf 3178813) (lf 33538661834773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8d23bfc2e30735 0x862116c22d0a1a 0x8c2107c20f0a0a 0x15442bf423583da) (w 0x1e0e1af839c8f03 0x1e162b584f10701 0xe823c3c4f10afd 0xf9420f478985c6)) (q (w 0x1124280844e8f17 0x143428b846e8893 0x1e362798226889f 0xe2a3c7c4f90739) (w 0x89a1c5c3930a06 0xd7c1c1439383be 0x1e4e29983ac8f23 0x27c00f4795817a))) (q (q (w 0x14dc17a47978132 0x7a3ccc3ab075a 0xec23cdc0b30172 0x177a1d5c3ab0a16) (w 0x109c22d43b18c9a 0x1e76051838c8bbf 0x152a3cfc35f0735 0x18622a6c54d09fa)) (q (w 0x147c2a147a18cae 0x1e9614b822c8f47 0x8c23d3c4f50879 0x1c423d4c535052e) (w 0x1eae3608719093e 0xe6c3d6c4f10af5 0x1e76293879c8f5f 0x45408d87690321)))) (q (q (q (w 0x9ec2bf47b181ee 0x1ed60a281908f67 0x2ba2e3c6570b8d 0x28c34547b78b7a) (w 0x16f405847b98d02 0x1ef60ef82088f77 0x1efe294852d0ead 0x170a3e0c52f0a91)) (q (w 0x18d430f45a78b4e 0x170e0c1830f0bda 0x1f0e25884d70321 0x84a3e2c52f0a8d) (w 0x1eba3e3c09d03e2 0x17ba19fc33f068a 0xeba1a2c1830b56 0xdac1c645ef8a06))) (q (q (w 0x1f2629a82308f5f 0x10f23e5c1490459 0x105c3ca47cd89ee 0x16fe32985be8f2b) (w 0x84a3e7c5050465 0x1f4e29387d183da 0x6422e2c5ab0b89 0x1cd400f47d58342)) (q (w 0xa3c0c847358d72 0x142c28c82328faf 0x1f6e29a82328fb3 0x60a3eec4f90709) (w 0xcbc18f45ed8bda 0x1c8c3cd47df8796 0x8ca3cdc0bd0d56 0x3ec35087e18a76))))) (q (q (q (q (w 0x2d400f47e381f2 0x1f9639c8705017e 0x15ba3f3c25d040d 0x1fae1f487e984d6) (w 0x81a3f6c5950ead 0xfa42b747ef83be 0x1fce26284e88fe3 0x1fd6050809b003d)) (q (w 0x1fb62b785510fd9 0x1fd41c787df0719 0x1fd62a8856e8fbf 0xeb23fbc5950e91) (w 0x8923efc36b0fbe 0xf8438547f984f6 0x97c3fa47fb8ade 0x1ffe04280da8ffb))) (q (q (w 0x8122afc55f0a35 0x13cc2b7480184d6 0x201627c82069007 0x192a403c3fd0735) (w 0x1334404c30f0f42 0x150e2ca85429017 0x1fe43d9c4f30f65 0x974154480d87fa)) (q (w 0x2046329859e901f 0x186a409c00b0bd2 0x2046187800b1022 0x164a40ac4b70ad9) (w 0x77c10248178a26 0x206e0f682149033 0xf8440ec2c50701 0x20861af8806903f)))) (q (q (q (w 0x892411c24f0425 0x41c21e482583be 0x16a62d585a8904f 0x5e22d5c1f10105) (w 0x138e08d844709c6 0x10e2414c085070d 0x642415c38109ea 0x854109828d034e)) (q (w 0x592416c1ed046a 0x7cc0c8482f820e 0xe0c03780dc9063 0x37613d882480df) (w 0xe0a419c4f50709 0x89241ac3e30122 0xf843fa483789e6 0x20ee07f82089073))) (q (q (w 0x15ba41ec1c70551 0x122c21e483f84be 0xb143884841820e 0x211625f84449087) (w 0x69627681a509c9 0x153427f83a30b11 0x69426243a38a8a 0x15740c841a589ca)) (q (w 0x139612f82a8898b 0x1512276c5510ad5 0xf8441f48478a42 0x2a425c5511093) (w 0xe0a2cfc5a10b3e 0x147422245a189f2 0x213e1628386909b 0x1e122d0c5a10411)))))) (q (q (q (q (q (w 0x111c22584b7057a 0x214e162830290a3 0x157a42ac0a90455 0xb14371455f86e2) (w 0x21661a2865090af 0x15aa42dc2c50df5 0x20c4118485d8652 0x84242fc0f9029e)) (q (w 0x7c400f486183da 0x204e409818290c7 0x112c018833105ad 0x148408d84e3088e) (w 0x21962a7856a89c7 0x146a433c3590845 0x165437641f783ee 0x17a62f4818290d3))) (q (q (w 0x15aa435c4f70449 0x15aa436c38309e2 0x13bc21c486f89e6 0x186e30d830e90e3) (w 0x864109811910c5 0x218e278856e8433 0x1f7410448738702 0x21de019821290eb)) (q (w 0x15fa43cc1a70425 0xf7c1c0487b89e6 0x166c2cc800a90fb 0x166e1f1841e8b33) (w 0x164a43fc0a90741 0x220e1fa8881852e 0x107a262c4b50989 0xd7c1cf488587ea)))) (q (q (q (w 0x133413b8858910f 0x21662bd857f0372 0x112a444c1df0451 0x48c3f9488b85aa) (w 0x84c10781f1003e 0xff420f47f38a42 0x223e2ca8749111b 0x81a40ac25f1029)) (q (w 0x77410348919006 0x225627c88069127 0x8c244bc5510fd5 0xd64210489983ba) (w 0x227614885929137 0x227e377814b0d81 0x22861dd851f0a91 0xbca451c3b90a91))) (q (q (w 0x1532452c5890696 0x24410348a78772 0x9ac3fd48a984d6 0x1a6a3fdc51f0d0a) (w 0xf842b748ab9152 0x97c3f8868a915b 0x1fc628f87fb1092 0x13cc2a888ab0e91)) (q (w 0xe023f8c51f0fe2 0x1fa434647fb9086 0x119c29585490772 0xb6c41083e10fe2) (w 0xfa420f47e98aa2 0x2284455c68b1093 0x22be3f484670a56 0x1f7a458c36b0759))))) (q (q (q (q (w 0x22823efc2b705de 0x1cea459c4670a56 0x22bc1fe88b31146 0x1fc4233852b0fd2) (w 0x22be0ea82a88fd3 0x1d5c1af88350d35 0x22842a483b90e92 0x119c29587f10fd2)) (q (w 0xc3c3d0862c8fd3 0x2272205c40b0f43 0x2a41cf47f18aba 0x22ce1358684913b) (w 0x1ea245ac4f10735 0x205e05d8297102e 0x15223f4c5950fd1 0x22143cc48b78a42))) (q (q (w 0xadc2a48503017a 0x1e661dc83e100aa 0x1b7428f80bd0fbd 0xbbc45b86e90f32) (w 0x15429580f90772 0x21a23ccc7e908ce 0x228436e82db1042 0x1e6436f852b08ce)) (q (w 0x201c38d46df8fd2 0x69c13847df86be 0x1a2c1f4888e8fd3 0x119c45087990e76) (w 0x6f43f948698a56 0x7b400f8153023e 0x864107821303e2 0x15ca08fc52101f2)))) (q (q (q (w 0x93c2748219896e 0x47c43483e1037a 0xbcc18c83110692 0x1b7c07c87970f32) (w 0xadc02a846708d6 0x1fb61f087ec8fe7 0x146c42f808106e9 0x69c0c88249048a)) (q (w 0x14ac07c81ed1036 0x69e2908469056e 0xd7c410881d0ed9 0x138c1f085950fda) (w 0x21a43f981a702a6 0xc5c1a4811f049e 0x1e5c17983190622 0x3e43cc88a10dbe))) (q (q (w 0x15415b82db0a56 0x47e235846908ce 0xc6418883490349 0x152c28e83b905e6) (w 0x15415b852b0a8a 0x47e08f846b08ce 0x22920d2c3bb0f45 0xadc2a283a309fe)) (q (w 0x119c29580550ec6 0x111a0d3c11f08d6 0x119e22583a38662 0x1d8a234c2bd0715) (w 0x69e0d38595023e 0x15ba271c0bb0461 0x13dc21d454b87de 0xfbc3c846df8412))))))) (q (q (q (q (q (q (w 0x15223ccc0910f2f 0x116a3d1c51f076a 0x15123f6c39f09ea 0xfbc1c147f38936) (w 0x1244215847290d3 0x21dc430488f8a56 0x15442a5487783da 0x14c02a8232914b)) (q (w 0x132426585c29173 0x22f627a845e9177 0x55a45fc42b08dd 0x8cc11888b90382) (w 0x1f8a460c0c3075e 0x230646088c38186 0x231626382db08ed 0xe32463c2730f01))) (q (q (w 0xf441c548c98142 0x233628e85489197 0x1fa2467c52b0922 0x1fa610a8213048a) (w 0x234616283ef0701 0x1d3a469c8bd073d 0xe7a46ac74106be 0x6fc3ea48d785c6)) (q (w 0x21443486988fab 0x236e025847291b3 0x162a46ec0a3071d 0x145c10a48df8a1e) (w 0x14dc23b48e18a02 0x149c1b588dc91c7 0x16a62d4800a91cb 0xc1a473c53108dd)))) (q (q (q (w 0x54411948e980be 0x23b6171846091d7 0x85214ac2950fad 0x8ba3ebc5250246) (w 0x70411948ef8386 0x1172478c1ed046a 0x14e411a48f3884e 0x21e643c821491eb)) (q (w 0x1c4a47bc2490a35 0xa5411a48f985c6 0x23f6213845e91f7 0x23c441648ff85c6) (w 0x23ee29a88fa905b 0x8ba480c2e3110d 0x86c461490380a2 0x241e0488868920b))) (q (q (w 0x15f2484c42b08d9 0x994341490b8aa2 0x163426b84c4921b 0x2ec3d444d78b22) (w 0xa442c6490f83da 0x1642488c4c50322 0x5522c7c58f0a0e 0x3ec0fc415581f2)) (q (w 0x158625a856083f3 0xbd226ec4b109b9 0xaec21642f5856e 0xbce15b82f2885b) (w 0xb5a1bac2b906e9 0xad416c42d7856a 0x54e07c815285b3 0x55a0acc0f902b1))))) (q (q (q (q (w 0x3dc093415781f2 0x49607b8124824f 0x2182094c0f70251 0x14bc11a45918a42) (w 0x206e290881a9227 0x1e8a423c52f108d 0xedc47247a38a5a 0x1f5607b87d491cb)) (q (w 0x4f225ec4a70979 0x3c40a0413d81e2 0x3c6078813e8283 0xda2079c0f303d5) (w 0xab4167413f8562 0xb3e25484ce83d7 0x10a21b4c4a90999 0x3bc08844298956))) (q (q (w 0x3be07781128223 0x138a089c6bb0fc9 0x148c44544cd8a5e 0x138e29388dc899f) (w 0x217a3f2c47d11fd 0x100c19f485f8a72 0x222e25488ba867f 0x2a45dc21b1181)) (q (w 0x167400545a58b4a 0x2e2d1800a8b3b 0x60a2d1c5e50305 0x17ac0c145e58bce) (w 0x179e2fc80f28307 0x3ca2f5c5fb01e5 0x17dc07945f98bfa 0x17de30b830e81e7)))) (q (q (q (w 0xc3a2fdc619061d 0x187c18745fd8c3a 0xc3e310830e8c2f 0x4fa30cc629027d) (w 0x18ec214413f8c4e 0x187e31f84288c3b 0x10a2310c63d0851 0x19542d144298c72)) (q (w 0x3ce32a80f28b47 0x10a22fbc6550bed 0x195c2e844298caa 0x189e32b86428ba3) (w 0x17922cec6570b39 0x195c2fd45e58cae 0x16d632985b48bf7 0x17722e9c6530ba5))) (q (q (w 0x194c30845dd8ca6 0x179e32985e68c23 0x175230ec6530c39 0x19342d845d58c9a) (w 0x17ce32685f28b63 0x60a005c64d0015 0x19342fe41838c9a 0x16be31a85ae8bfb)) (q (w 0x172a2dcc6350b71 0x18d430945cb8c6a 0x18a631a86328c27 0x185a2d2c6350b49) (w 0x18d430c46178c6a 0x1836307860c8c33 0x17322ecc60f0bb1 0x183c2f145cd8c1e)))))) (q (q (q (q (q (w 0x16ee30785ba8bc7 0x17d2302c60f0c09 0x1cc400f45f58c1e 0xae615c801e8c1f) (w 0x7a15ac2b5003d 0xadc00f42ab8556 0xaee15d801e856f 0x7a189c313003d)) (q (w 0x1b1400f431b8636 0x18d6395801e8c67 0x7a31cc71f003d 0x1ce400f463b8e12) (w 0x18fe391801e8c7b 0x7a321c6f3003d 0x1b6c00f464d8e4e 0x1956334801e8ca7))) (q (q (w 0xc7a00fc689003d 0x1a9c18f401d803a 0x4e009831e8caf 0x195a00cc019063d) (w 0x1adc307431f8d6e 0x10b607e842c8c1f 0xaea155c6a50555 0x148443b42bb81fa)) (q (w 0x187e07a861e8caf 0x10a2310c0f50c41 0x3d430e442981ea 0x187634e863281eb) (w 0x18e2319c6b10c69 0x1a8c31d46358d52 0x18ee35d863c8c73 0x190a31ec6ab0c7d)))) (q (q (q (w 0x1abc326463f8d42 0x193634f86528c87 0x7a329c65d0ca9 0x217c116401f8cfa) (w 0x197629d88ba8cab 0x18e2334c1070dbd 0x1132344c0bf016a 0x812353c573096e)) (q (w 0x204a35bc1070f9a 0x414362c1e303c2 0x1cd236dc20b040e 0x1ddc0098019003a) (w 0x2fc05a87348dbf 0x1c2629c84728de7 0x1304138471f8296 0x1c8e10a844703de))) (q (q (w 0x46c29288e1041e 0x9c41094727893a 0x1cae289855d10f2 0x1cc608d81f10429) (w 0x1b9239cc2950f91 0xb143b647c985c6 0x217e243876c8f9b 0x1a02395c4ff0e55)) (q (w 0x11ba43bc25f04ca 0x230626888bb8296 0x15aa46ec2bd0721 0x204248ac43b09de) (w 0x10f2408c36306c2 0x21427a820f01fe 0x81a48bc3870702 0xed42a349198fba))))) (q (q (q (q (w 0x204a48dc52d0a3e 0x59248ec131026e 0x117248fc0ff0256 0x1d406f4921826a) (w 0x248e09a88f280eb 0x13ea492c1e7044d 0x2141c249278862 0x24ae1e983809253)) (q (w 0xf4c496c3f9083d 0x24be0a0816487a7 0xa16142817f0511 0x1b7a144c3d1083d) (w 0x13e411346df881a 0x24b61eb892c9263 0xe32499c13508bd 0x7431c4935814a))) (q (q (w 0x18ea49bc0130032 0x24e63bd80130032 0x24ee25384ad0ad9 0x182a2ffc5ff04dd) (w 0x24f611d82870306 0x13ea49fc4ad0ad5 0x15542b7494183ca 0x164a4a2c2591287)) (q (w 0x32c39a49478a66 0x6cc2be4949818a 0xab41c0494b8362 0x20dc4a5494d8562) (w 0x17c241bc1b1035e 0x10fa2f8c1d70b46 0x17dc311494f8056 0x2546255843a8c47)))) (q (q (q (w 0x254e11f85e70bd1 0x117a4aac3690af9 0x6bc115495789ee 0x6c411249598362) (w 0x24fe253893e92b7 0x20aa0cbc1970ae5 0x250a415c4b90596 0x10cc27d495d84aa)) (q (w 0x258620b871a92bf 0x23ca4b1c04308bd 0x10ea479c1b3035e 0xd0422d4965884e) (w 0x1044b149678676 0x906120828692c7 0x253a4b4c4270871 0xcac21f494f8212))) (q (q (w 0x33411b496b864e 0x15ea4b7c53b12db 0x15fa4b8c4ad0952 0x10e24b9c2770ab2) (w 0x109c4b149758656 0x25e625d843e92ef 0xffc21083390af5 0x2546253895092f7)) (q (w 0x257a4bec2770545 0x21c42b6497f8ac6 0x260601b82b490e3 0x59a4c1c569087d) (w 0xca418749858052 0x65e0cc8196930f 0x26024c4c4d10b25 0xfd41d5498181ee)))))))) (q (q (q (q (q (q (q (w 0x24de38b89369317 0x1c1a4c6c3ff0afd 0x12ac21c498f854e 0x15642be4991894e) (w 0x265606f82429327 0x265e30b86470979 0x19441b44999833e 0x204e13188129337)) (q (w 0x11ba4cec5530add 0x9544be499f89a2 0x7240e785ec92fb 0x268e13e82a69343) (w 0x269626a814f08dd 0xa2a4d3c28b0545 0xd5421149a98c16 0x26b613c82a69357))) (q (q (w 0x26be12a82750545 0x170a4d8c50f0b25 0x3941e449b392e6 0x26d61b0838081cb) (w 0x10f23d9c7b3044d 0x193c1b449b7884e 0x26ee192856a9373 0x11fc491833d08bd)) (q (w 0xb62491c135084e 0xb661c6838f065e 0x1e024dec00f013a 0x40c4bc49bf84f6) (w 0x2706097816892f3 0x13442c4850f08dd 0x11b24e1c4950b2a 0x134408f85890a1e)))) (q (q (q (w 0x270e2ca84951386 0x15ba26bc29909ad 0x185a4e2c3e904ca 0x1fe24e3c3ff07f2) (w 0xd4421049c989e6 0x24ae1b0892a9397 0x26aa4e6c1e50449 0x7449c43df87be)) (q (w 0xed41c649398ef6 0x15444e249cf86d6 0x274e20b873693a3 0x24da4eac3e1083d) (w 0x1ea24ebc40f082a 0xd342c949d9819a 0xd5e1ab842293b7 0x277607d80f70421))) (q (q (w 0x277e05482db0765 0x278648b824f10e5 0xa8a4f1c0a5003d 0x154c2b549e584ca) (w 0x278e04e89e293cf 0x54a3d9c27b0f65 0x70e239846d0386 0xeaa216c4b30859)) (q (w 0xf342b0485590aa 0x27ae1b982b893d3 0x27624f6c5510af5 0x14a42a149d983da) (w 0x27be13182a88a87 0x10e24f8c8f3054d 0x164a160c2c10972 0xb7c18049f3882e))))) (q (q (q (q (w 0x27de4b3842093eb 0x1e12309c6130c8d 0x8924fcc4b90596 0x8a24fdc2790272) (w 0xcd422d49fd8276 0x27de4fb89ff8672 0xc02500c64b059d 0xaa2501c2af055a)) (q (w 0x4ec22f4a0583a6 0xb1443942eb85d6 0x282620683a8940f 0x1172460c4971181) (w 0x153c2778593098e 0x69c2374a0b8ade 0x14a42ba846d034f 0x283e12f856c941b))) (q (q (w 0x151a508c34d05e9 0x12f2509c52d0772 0x147c1c74a158c82 0x28661fa857e942f) (w 0x1b3250dc3f50735 0x14e447546cd85c6 0x236e02488da91d7 0x153250ec0c30759)) (q (w 0x1f641d74a1f8b2a 0xfd420e47d98186 0xeb41a582f49443 0x28961b983af1447) (w 0x11040934a278a5a 0x126c4504a29806e 0x28b6470844a9457 0x28be10a8879024d)))) (q (q (q (w 0x1dfa518c5270425 0x8b40958a33917a 0x1e043c482730152 0x111a51ac2e30902) (w 0x151251bc4c10242 0x12542a24a398a56 0x47c2374a3b8a56 0xa4c2664a3d88da)) (q (w 0x29062158446947f 0xc3a521c2e31041 0x1fca522c3510b76 0xd7c3bf47f38b2a) (w 0x1244215884c948f 0x23be0e288ee9493 0x244a525c36b075d 0x240e0f6852f1206))) (q (q (w 0x1fca526c34f09d5 0x28f23f9c5290a3a 0x293e29584910856 0x294629584910a89) (w 0x131219fc33f068d 0xa542c7858d11de 0x23be43c8a28868f 0x109c23e82c50879)) (q (w 0x294e0678a4a9453 0x295613181970551 0xf161df83c50705 0x295e28e842b0a35) (w 0x232252cc55109f5 0x4d411448c98a3e 0x297613288a494b7 0x1b0a52fc3e11299)))))) (q (q (q (q (q (w 0x1254250872d1266 0x298615982af08f2 0x1cda531ca5f0e39 0xff42cd4a658b2a) (w 0x2626298898894cf 0x83a534c4890879 0xabc4034a6b8236 0x97c1514a6d8562)) (q (w 0xdac1db879494df 0x29c61db8a628f2b 0xacc15881df09f5 0xac4157839e94e7) (w 0x29de24686c294eb 0x1cc23f3c0910fcd 0x14dc1d74a798a4a 0xab40838a6894f7))) (q (q (w 0xe7c3904a698566 0xabc05480bd14fb 0x298c3924a7f8562 0x2a0e47e872c9503) (w 0x2a1615982ad104d 0xeba543c27b0541 0xeb2544c3ad0696 0x1c92545c52d076a)) (q (w 0x9ec1514a8d94da 0xe34197838e951f 0x2a460ea82a6865f 0x29ca549c5210425) (w 0x12843614a958aa2 0xeb2542c729150a 0x1bc254bc3a900a6 0xed454b4a6194c2)))) (q (q (q (w 0x274a54cc52d06d6 0xb5c2254a9b8fea 0x270e29589c2953b 0x2832546ca8d0e41) (w 0x15142808a0d89a2 0x29b45324a9f892a 0x4d44064a658e42 0x2a861ac8666901b)) (q (w 0x280a551c3fd137d 0x9ac1034aa19542 0x274e4e98720954b 0x141e2838511152d) (w 0x1cda552c1df1549 0x46c10a4a95952a 0x7c41b98082954f 0x112a554c0b70132))) (q (q (w 0xabc1814aab8856 0x9ec1134aad855a 0x2a5e1b88a96955f 0x812558c4990a91) (w 0x165454a4ab384be 0x1bc429688b70db2 0x15343928a6514c2 0xeec5314a6194c2)) (q (w 0x1802530ca610e4a 0x88c2314a658b6a 0x1344383872d14de 0xacc1578593098e) (w 0xaaa231c3f50de2 0xea254ac06300ca 0x1cc454a4ab585ea 0x2ade08d852502f2))))) (q (q (q (q (w 0x2ae653084870e65 0x7bc0ba87b50555 0x8540d18a95099e 0x29ac55b873111c2) (w 0x149c55c87290236 0x1a9452f871d0146 0x29dc23c87250e5e 0x1c92398ca610e66)) (q (w 0xf841c047b59542 0x2a8613c82a294ef 0x274a398c7310f69 0x9cc23185930736) (w 0x11bc09588250452 0x10ac39b853109a2 0x1cb4394854f0aa2 0xabc240848714e6))) (q (q (w 0x1cc436c81df0562 0x11e453087330de2 0xedc3d744638f6a 0xdc41d646f18146) (w 0x8b40f987d48e63 0x52c0ba81770466 0x1204246872d0d86 0x2a6a3d7c4630e5e)) (q (w 0xe2434383d104d6 0x239429183ad0db2 0x118c061853b06d6 0xac43ff83848f6b) (w 0x30c3da871d055a 0xbc15547b588c6 0x145c0fa80490896 0x118c118822d0a0a)))) (q (q (q (w 0x1ffe0fa82328557 0x1cb4361814b152a 0x274e2318481091a 0x1ed402b80c3155a) (w 0x118c29d88cd0e66 0x112c042883a8f6b 0x774282851701b6 0x14d414b87a90556)) (q (w 0xe7c40380a90e6e 0x1c8423182b1055e 0x243c39b42ab8f6a 0x1b641cd846307fa) (w 0x1c8415882af0556 0x2332155c7250f6a 0x17c33347b58a5e 0x11e424e86c3155a))) (q (q (w 0x30c53e42ab8556 0x199e15882af0152 0x195241dc2730541 0x118c39786a5052a) (w 0x298626084488cab 0x1fc4260814f0321 0x148c268844508de 0x14e439786a5077a)) (q (w 0x123c29e842b08c6 0x29ce1fa83950556 0xe6a53eca710555 0xabc53e872114e6) (w 0x112a539c7250562 0x124452486550352 0x29fc53987330a3a 0x29c439041a98856))))))) (q (q (q (q (q (q (w 0x6a439b82ab14da 0x19564e987ae8353 0x263a0d4c1a90e49 0x1ebe231822d04e6) (w 0x4f403085af0bc1 0x24002816100d2 0x1ebc002c4630436 0x116c501812b036e)) (q (w 0xacc1578aad08be 0x14d444040098902 0x164c26f844480d3 0x144c28285170b1a) (w 0xfd429a82970f52 0xabc403839b0e6e 0x222d7c4630562 0x6a60d4872d14fe))) (q (q (w 0x1c94390849b0b5d 0x29fc0d487330772 0x52c54141a98556 0x134440b42ab8256) (w 0x14e41fa83fd0e6e 0x16be396839b08c6 0x1e923d7c2b1055e 0x205e39b80a90256)) (q (w 0xabc403839f11fa 0x1ebc23d84630562 0x147c1dd85468f5f 0xe7c40b845e9103) (w 0xacc15882af100e 0x298a40bc47d08c6 0x205c39684951142 0x118c3d787330a5e)))) (q (q (q (w 0x1a1a0d4c1a90e52 0xdac1d683f51092 0xedc231853b0186 0x6a653181a90e42) (w 0x1c92343c4791509 0x52c11941a98352 0x28c2938214902f 0xc401a80da91fb)) (q (w 0x12402587d88063 0x14bc45047d98a76 0x14bc34388a0931f 0x10bc2318a690e66) (w 0x14bc25088a08d0f 0x1441d822c93a7 0x117c501812b036e 0x125c3968aad08b6))) (q (q (w 0x118c15982af08f2 0x118c15782aa9077 0x9cc0e382a08557 0x3fc155822d02e2) (w 0x118c15982ad087a 0x274c399883b090e 0xaae23186870d86 0x1ccc39087af0e49)) (q (w 0x49c41689d30a76 0x149c47e8879006e 0xaac36c81ed0146 0x118c39786a50e0e) (w 0x22c2093c42f0352 0x1ee43e941a98a76 0x118c12f82650db2 0x1c1c155c24f06ee))))) (q (q (q (q (w 0x14bc5154127824e 0x280c0d980048d0f 0x2ab4154845f08b6 0xabc23c848f0e5a) (w 0x49c39482ab0566 0x1b644498230800b 0xa8c04280a304e6 0x118c556805701b6)) (q (w 0x1c8400485ae8e5b 0xac415783b70e4a 0x49c39486870e66 0x1ccc32a872d08c6) (w 0x1ca415584630d0e 0x1cda002c005024e 0x1429a853b151a 0x118c333870708c6))) (q (q (w 0x2619684e8800b 0x49e0f685250429 0x85214fc1d5053d 0xaae292811b0132) (w 0x116a002c0051501 0x130422345af8902 0x199e08d81268cab 0x1a1e04c809f0c69)) (q (w 0xeac1d682f113d5 0xee446647298a6e 0x8ba396c53b0936 0x14c423647338a72) (w 0x11c429b82f28e6f 0xefc18747af88de 0x14c423a47d38656 0xa042e1483b89a2)))) (q (q (q (w 0xdc092489384fe 0x117c0db813c9163 0x10ac38f49d388b6 0x22c04985a893d7) (w 0x28ae1f088729407 0x298e1b7809d0b55 0x81a534c0bb0459 0xdc450446c58d8a)) (q (w 0x9a42b743718a66 0xe6c17b841c9413 0x27ae24989ea94db 0x9a4102819d0ae5) (w 0x8a4022839e94e3 0xff43c14a73815a 0x1f5e04f87d694fb 0xa8a53fc1a302dd))) (q (q (w 0xf443fa4a8184e6 0x84c12783911507 0x8ca542c5270146 0xd7c52c4a8d819a) (w 0x22fe0a788be952b 0x8523d6c7ad0739 0xca41804a9b8a32 0x2ade2908a12955b)) (q (w 0x128455cc5950a89 0x2af619882d69577 0x2afe2c985110765 0x2b062a883fd0af5) (w 0xd64561c3e90845 0x196e32d867b158b 0x15b233dc3e10f21 0x196c3564ac7897a)))))) (q (q (q (q (q (w 0xb1424389e08cb7 0x2b2640482ce8d5b 0x11bc565c34d05e5 0x227616d889c959b) (w 0x2b3e29584951141 0x1512568c3e10705 0x2142344ad38a5e 0x155e2ab84fa88d3)) (q (w 0x2a7a45fc539117d 0x12545064a9f8b2a 0x140c282865c941b 0x188615986208cbb) (w 0x187a07ac2b301e9 0xacc214461f8566 0x10a628f89ce8567 0x1a1a4e7c36b1515))) (q (q (w 0x149c37846878146 0x2a2e2988a9e8de3 0x28f24bbc47b12ed 0x14c44604a3d8a56) (w 0x295e2958a569183 0x24d2529c53b14a5 0x129c3e949358a4e 0x259623d89648fa7)) (q (w 0x27e24dec5271379 0x5451349f987d6 0xd1e29a8346944f 0x11c6238850908e9) (w 0x26f2155c1f10555 0xfac415447586de 0x209e21388269057 0x23cc0b249bd88f6)))) (q (q (q (w 0x16a430f84fa953f 0xb9417180ab043e 0x118c1cd839d0f02 0xb14163865b0436) (w 0x87e1af838106be 0x207256ac10f0411 0x4d43f24ad786be 0x138c47788fc95b3)) (q (w 0x28c2a3850b0a1a 0x128456944e38776 0x8ec11e822491df 0x21ae435845c847b) (w 0x116a569c1b30362 0x2b762138adb85c6 0xe6c180835d11b9 0x2b7e01e813c91bb))) (q (q (w 0x29e00a800d014d 0x2b862fd862d080d 0x8a2071c0e301d9 0xe02076c0ab03ce) (w 0x204a42ec3eb10ba 0xe0c1c0856f0056 0x16cc04a48138cb6 0xc12571c65b0b32)) (q (w 0x2b9616e879f066e 0xd6a573c19501dd 0x173c07741d183a2 0x2bae1fe878895d3) (w 0x190a576c4db0b25 0x205a577c0b90166 0x1072578c50509fa 0x2b45714af387c2))))) (q (q (q (q (w 0x98c2b74af58156 0x89402080b095ef 0x1541d54af9844e 0x1e342be4afb80a2) (w 0x100420185c28f1b 0x196c42c4afd8cb6 0x222e32d888a90b3 0x247236dc65b0db5)) (q (w 0x196c2cc491d8cb6 0x2e32d800a8b33 0x20422cec65b0b39 0x196c2d448118cb6) (w 0x167e32d859e8b53 0x17b22d2c65b0b49 0x196c1a245ed8cb6 0x17a632d85e8868b))) (q (q (w 0x17922d1c65b0b45 0x196c0c145e58cb6 0x26ce32d89b28307 0x254a2e1c65b0b85) (w 0x196c4d049538cb6 0x17c632d85f09343 0x224a49ec65b1279 0x196c36248938cb6)) (q (w 0x196e32d8a028d8b 0x1f02501c3510b85 0xedc3aa4aff893e 0xee439d4b018776) (w 0x16942f080f09607 0x2c1e2d285ec960b 0x258c2d285e10279 0xb9c22f4b0980da)))) (q (q (q (w 0x14f45808b029617 0x2bc424c87c09607 0x2c3e2278232961b 0x175a26ec4dd09d1) (w 0x23ba588c1110b4a 0x177409e4b138a3a 0x14ac3ba413d8bd2 0x643214b158a52)) (q (w 0x2c5e3af801d0026 0x268258cc5a9061d 0x2c6e15182a904ea 0xbe0bb802f02e1) (w 0xfc20d4c0c30351 0xeaa1f8c5f70c56 0x2c42315c72905ea 0x2c4610282070052))) (q (q (w 0x121c1c28203087d 0xb741cd4b1d858a 0x196c30f4b1f8806 0x1eda590c2e305ca) (w 0x60c4d447b78b3a 0x2c8e08682049353 0x14dc0a682f108e5 0x2c9e0368ae2964b)) (q (w 0x2ca61fd83f70c35 0x20c2595c1b306d1 0x8b411888318286 0x20c439c4b2d8a5e) (w 0x2444484831845a 0x2c62598c3ef165f 0x23c0448b33857e 0xb741af87970702))))))))) (q (q (q (q (q (q (q (q (w 0x14e440b4b3585ca 0x82427b8840902f 0x2cde1fe87809083 0xbca578c0c315e1) (w 0x14e445d404b8096 0x2ce6247846e9177 0x12c4237805508d9 0xb141c24b3b8966)) (q (w 0x2cfe56c8700967b 0x89222ac4550449 0xff410f4b41826a 0x4d40b4421f8aa2) (w 0x2d060ef8b409687 0x14b454c836b1569 0x2d16298858a956b 0x21fa5a3c3451335))) (q (q (w 0xb5a43fc23705b6 0x22c42224b49806a 0x3d427d48b1888e 0x2d36055839c9697) (w 0x2d3e29c80bb0469 0x54029804f01c5 0x14402680e2809f 0x26c06d404d802a)) (q (w 0x12d44414051816e 0x1edc1cf40e38962 0x2d460838ab29107 0x99434b4b5383be) (w 0x1da43d8844696ab 0x12cc257818f0316 0x12cc25888ba8f63 0x21ee43d82249177)))) (q (q (q (w 0x1c5a5abc27314d1 0x20f438b4b5596aa 0x9ec4f9877a907b 0x1da429287b096b3) (w 0x2d6e1cc822a8f63 0x2d6241ecb551079 0x2d5625884b504e6 0x2d5413d85330ef5)) (q (w 0x2d6614b8a6896ab 0x1dfa5aec0cd0459 0x97c5434b5f8f0e 0x2d8605d8232950f) (w 0x842543c1c7150d 0x148c2234b6384e2 0x2d9e082820496cb 0x255c3fc4b6984be))) (q (q (w 0xb144134b6b826a 0x1eee2ce87ba96db 0x2dbe13980a9046d 0x234a519c2e31465) (w 0x28ca5b8c2ed015a 0xf642b54b73826a 0x255c1124b758aa6 0x13e41cd4957826a)) (q (w 0x9ec5ae870096ef 0x14341084b5d84e6 0x22c3db4b7989fa 0x2dac5ad887a96f7) (w 0x294a5adc13504f6 0x5560ab815500aa 0x8120abc05505e9 0x97c5154a5381fe))))) (q (q (q (q (w 0x2dfe1f08ad696fb 0x15b20aac3b502a9 0x12c42734b818aa2 0x228a273c83d095e) (w 0x165427348a38a5a 0x263c4df870089cf 0x228c3a983fd0e2e 0x2e0e273877b0a42)) (q (w 0xd3c5c18af30e89 0x12bc258883d09d2 0x1484451875307fa 0x1d12579c4e70ef6) (w 0x26fc380898f1486 0x1c5c451875307fa 0x12cc2588a3d0ee2 0x1d12451c4e70ef6))) (q (q (w 0x97c451851f1072 0x1ba4273877b0e2e 0x812273c75f15e6 0x22043a248a3820e) (w 0xb1441386d095e7 0x1dc427384790942 0x2e161af83809707 0x2e1e27384a10da1)) (q (w 0x2cfa5c4c4f90efd 0x12d4294858b052e 0x126c3b48b870962 0x139c24a87710ea6) (w 0x10741f08af28b17 0x20341fe87010a5e 0x2e1c38b858b0ef6 0x12bc25884eb069e)))) (q (q (q (w 0x12543b88753107a 0x1ba2275c75f09ce 0x1d1424a8ab71706 0x126c3b484eb1236) (w 0xfa434b44eb89ce 0x1d7c1fe841f0ebe 0x13ac2ca858b8ef6 0x2ad45ae8a18907b)) (q (w 0x1c5c18c818b02aa 0x12542a08b8702b6 0x16543bd855109ce 0x55641e875309d6) (w 0x22e414dc29b009d 0xeb41d5851905ea 0x63c0c583f5017a 0x1d1248dc31d0632))) (q (q (w 0x246c0aa8a1993aa 0x16543af883d0ea6 0x1254275853f0a82 0xaf4465415589ce) (w 0x13ae3d886d089cf 0x28d229fc3e10d59 0x784102454187fa 0xffc264857a8f63)) (q (w 0xb141ec89b4907b 0xd94200839a9197 0x168c320491b85c6 0x28d648e845e936b) (w 0x15ea311c62306b5 0x10f255ac339066e 0x167a579c109059a 0x15aa59fc5e90266)))))) (q (q (q (q (q (w 0x38a5aec553077e 0x38e1fe877b0a6a 0x2e0e13e82770bd9 0x5a405680230b3d) (w 0x21725c3c0ed02ca 0xb1c2d44b8b86be 0x2e3e29c8236971b 0x1ddc246848709d5)) (q (w 0x1dda275c47902aa 0x19d25c8c155091a 0x9cc5af4b9386b2 0x2e5e16286b6972b) (w 0x1a5c33a81d5101d 0x2e6e277845c9733 0x167412d810b0409 0x116407885db0bca))) (q (q (w 0x1e1c2c08807036e 0x37413d80ab015a 0x1cbc25281df0f66 0x1ece3af83fd12e6) (w 0x1eda5cec13501d9 0x78c5bb878f05ca 0x41c35b82050592 0x1d7c071821b0e5e)) (q (w 0xd9c5b387b68f1f 0x1e24519813709f2 0x38c10d872f0efe 0x2cec1794b678ebe) (w 0x1dc42478b3b88da 0x97c3c7876916ce 0x243c37484b30da2 0xe5418c84b10a6a)))) (q (q (q (w 0x2d623c7c7170b16 0x23043b88a330256 0x162c07184b30f1e 0xf5450140e38ebe) (w 0x1e3e1f289aa8b17 0x1d7a460c3f70b85 0xf941ab49ab9136 0x74c13a85c286af)) (q (w 0x129415482a30362 0x280e07187010e5e 0x98c1a281cd1359 0xd5c1878a0304aa) (w 0x19d44d583fb07ee 0x1d7c39784a50e2e 0x167a071c0e30e02 0x9d42f444a5815a))) (q (q (w 0x125c2988b3a8ceb 0x1cbe25983190962 0x2dc24d5c2230545 0x654154413b8276) (w 0x6d40dc845c935b 0x30c54082349407 0x2cee07187530a76 0x2d6659d8b990dd1)) (q (w 0x1b42585c1371615 0x28625acc71716b2 0x21403280db076e 0x7d40a482070c1e) (w 0x2d64118822d03ba 0x1d4c29d80c30ebe 0x9cc59d86e901c6 0x12d44f9460f8e2e))))) (q (q (q (q (w 0x1e043bd44b58962 0x1d4c29d84b513e7 0x27ca25ac60f01c6 0x12d630784b5052e) (w 0x183e57c800b0b81 0x38c3a98b550545 0x12d638b84b50e02 0xa9a4eac9d50ebd)) (q (w 0xa2437849f382c2 0x38c3a989d50e8a 0x2102144c6e90ebe 0x12d2420c107058a) (w 0xa2638b828904be 0x1e9a25ac2c7070d 0x108a3d3c81d058a 0x1d7c34b83e31726))) (q (q (w 0xa6c18c82f48d2f 0xeac1d687930a6e 0x1d141b583b70352 0xc740c7818b0d2e) (w 0xa241fa80e30ea6 0x38e0718753017a 0x62e0ef825f040d 0x38a0c7c0930b3d)) (q (w 0x1ecc3bd42899722 0x1c0427586e90e5e 0x1dc414486d11176 0x1d4c07184790902) (w 0xa6e38b81550eee 0x111c4c0816d00a1 0x121c3b48523088a 0xa6c59283b70f5e)))) (q (q (q (w 0x12043b882890da2 0x38c23c86970e8a 0x12bc25981550eee 0x2c9a028c4b10632) (w 0x1e0c1cd80e38086 0x5aa0aac00506be 0x5aa144c0210212 0xcec1cf429b805a)) (q (w 0xc76099859c8633 0xbb40b4803b110d 0x25d41c043ab826e 0xf0c27d44af8596) (w 0x100c59589928963 0x13ae2f484b39706 0x2cac25784ef0af9 0x17ea34bc651061e))) (q (q (w 0x90c32584f7095e 0x37c4c9855906d2 0x37e34b85cd068a 0x2b821b4c3d91339) (w 0x232c18740df81be 0x1a5e25d856c895f 0x59c0b581af0281 0x1ba619d85f68da3)) (q (w 0xa1a380c04502cd 0x155456347178c0e 0x17dc2e186410e5f 0x15542b6474587b2) (w 0x5a40bd81408ea7 0x5ee3688ae701de 0x1cba3afc0750485 0xc84211472f84aa))))))) (q (q (q (q (q (q (w 0x1dc613d857c8ed3 0x16942ed85d702f5 0xafc18747778b3a 0x9ec3c684a90ef7) (w 0xe7c19d8a750802 0x2b9c0b447af86be 0x14d43ba47b382ce 0x1c5245dc2330a72)) (q (w 0x25d625384ad141e 0xc3a2fcc5a50bf1 0x100420185511716 0x176c22d86d09327) (w 0x6bc2e185e50682 0x82a4cec16702d6 0x1a5a4eac25b021a 0x243c3b1469784c6))) (q (q (w 0xd7c59e4a198df2 0x173c2ee817a94eb 0x1eca563c5f70c36 0x5ea592c4fb0442) (w 0xacc30f85cf0bc6 0x13ec1e18ac69677 0x2b1e3bb80771676 0x187c2eb83c31649)) (q (w 0x2ac2d485a5061e 0xb7417d82e3158e 0x10c193800506be 0xd7c1cd8783058e) (w 0x170c12a87448787 0x9543a94ac787b2 0x189c39785e4964b 0xba436885db0c4f)))) (q (q (q (w 0x59c0d781cf158e 0xc9c012802d02d6 0xb1c16e8b188e5f 0xe0c1e1838496ab) (w 0x1a521e1ca7506be 0x170a1e1c3c30f2e 0xa6a53ac2e90262 0xbec0b3429b804a)) (q (w 0x2d9e0a8847296b3 0x23c1ed83ed1631 0x2616010898487db 0x2c66010802902d5) (w 0x13ea5bbc1ed0fb5 0xe025c8c4ad0956 0x96c1054b9385f6 0x24c5bd4b998202))) (q (q (w 0x143db4b7b800a 0x2d545908556973f 0x22c1af82c5057e 0xac16287768aaf) (w 0xbec17186d08eef 0x29d42ee86d09743 0x15fa5d1c1670bd2 0x1cda2acc5590476)) (q (w 0x123c5d2c4d10856 0x141ec8b54974f 0x10c1c18385064e 0x2ea63c1835f0736) (w 0xb7417186170c41 0x159c5d6c4fb1757 0xd7c1ec8baf864e 0x8241038107000a))))) (q (q (q (q (w 0xe0c1c28ba903c6 0xf0c4ba835f0736 0xfac1ec861a9753 0x1ec612b87b09763) (w 0x1dde17182fb0eed 0x2ece2aa82590ae1 0x2e7a5dac06b03ad 0xe6c0218bb780da)) (q (w 0x2ed25dcc78306be 0x178c0a04bbb82c6 0x50616e82e3061e 0xe040d783eb07b2) (w 0xa458c875d02ce 0x145dc80210056 0xd7c1cd80431752 0x18842584ba98f06))) (q (q (w 0xe14083832716aa 0x77c5c887bd0706 0x1ef2258c2e306be 0x12c25dcc093020a) (w 0xe02258cbb90b4a 0x2ec42a98bbd8ef6 0x77c5c88b2109f6 0x20725dfc2dd06be)) (q (w 0x2e4416e8bbf1762 0x167c2d4835f03be 0x2ac05684b11772 0x2efe19485728963) (w 0x392258c0050961 0xfbc1af83690aa6 0x5541f7893f166a 0xd7c1cd84b10786)))) (q (q (q (w 0x3965d48783000a 0x18942aa81d10689 0x3d418785fb09f6 0xc1c1918bb107b2) (w 0xe0458c800505ba 0x2e4409a812d0056 0xa401081670442 0xe6c25883c301ca)) (q (w 0x5561af8ba90f06 0x15a42e185cd0ebd 0xe0416e88cb095e 0x25ac277819906be) (w 0x2e440aa8af3129e 0xe0409682230442 0xa458c808f02ce 0xf0c07280210056))) (q (q (w 0x2ea43c1839b0962 0xf84072c00506be 0xd7c536838082ab 0x3960aa80e503a3) (w 0xe041cd802b01c5 0x38e002835f0f06 0x2d520aac03b0609 0x1c021e1c2bf05ca)) (q (w 0xec0b344af807e 0x12be257839f0082 0x99e08082670415 0xb343e981e30b51) (w 0xe0c1c286690412 0xcec44144b1820e 0x12c416681e30b9b 0x141af83850412)))))) (q (q (q (q (q (w 0x2ac1cf44b1820e 0x11840dc82ce8cd3 0x2c8431081351682 0x77c18683c709f6) (w 0xe02186c65106be 0x166450a4701857e 0x78c10581051732 0x26844e0475f840e)) (q (w 0x25ae30b85c300b6 0x5a432081c90b45 0xe7c01d8041097a 0x1d7c4b5c96b0676) (w 0x24ec27981e10ada 0x1d7e12f8b99040e 0x78c3ae8b551105 0x1182441c00506be))) (q (q (w 0x18b409884071116 0x186c2fd85c301ea 0x11840af83049383 0x57c0dd4a158c3e) (w 0xd14142830502c6 0xd042018a150c1a 0x13ec4e083370686 0x40412b8567175e)) (q (w 0x220c5c88209040e 0xe0c1f5875f07c2 0xd7c0028385078a 0x5a40e5835a8377) (w 0x16c312812f060a 0xd6e2fd85c305ca 0x189619b8155073d 0x24ec1ad875f8676)))) (q (q (q (w 0x40400281e103fa 0x18941ad41fd895e 0x2e441038257175e 0x6ec257810103fa) (w 0xf141c183eb07c2 0x6ee1af8005070a 0x6bc3ae8ba31339 0x5ac27b81e104d2)) (q (w 0x94104820b02ce 0xfac0dd8001020a 0xe0c1c283c507c2 0xe7a0ddc35f000a) (w 0x16742ed87b71742 0x24c1af8201095e 0x2ec20fec0050116 0xd7c257859f0b9a))) (q (q (w 0x826002808b0126 0x7fc0fe83811276 0x7f60dd835f0402 0x15cc1adc3290979) (w 0x18961e384fa8b9b 0x1edc1cf83c31642 0x2e440458093000a 0x134459c488386be)) (q (w 0x220a4cec5310856 0x25aa441c1bb03fa 0x25741b485730652 0x12f42b9496b86be) (w 0x2c863af8ae094db 0x2efc1af8b91000a 0x12bc10187f506d2 0xd7c0fe837f1106))))) (q (q (q (q (w 0x265a59ac0e50376 0xfec1fb85730652 0x12bc0808203166a 0x6ec002837f1106) (w 0xd7c07281fd1722 0xcec057839e9107 0x2c18785c1166b 0x24c002835f0cb6)) (q (w 0x16c1814b398116 0x7243a24ba185ca 0x2e0c203474587d6 0x17ec31687450542) (w 0xfac1df83e10c2e 0x60c30589a68e8b 0x12f407a8644934f 0x26525d1c4fb0ada))) (q (q (w 0x2e8459c4285850a 0x220c1c083bf07d6 0x3940dd81fd1722 0x82440e41bb86be) (w 0x41c4a884af0962 0x6ee072835f0376 0xcdc1a085a91429 0x13ec1cf89c10156)) (q (w 0x40412b8567175e 0xf1410383e107d6 0x2ee41c183850f7a 0xd7c0ef8a731722) (w 0x82609a846083fb 0x2ec419d83370601 0x22c2cf8b9106fe 0xd7c0ef8a7303fa)))) (q (q (q (w 0xc32258cbb9000a 0x264c5dc808b0b4a 0x2e4453981fd0cb6 0x101a186c35f03be) (w 0x18dc002830f0ed2 0x8140808a6c8c6f 0x592441c30903be 0x17b409688250362)) (q (w 0x1554441820304d2 0xd04104861f09f6 0xe0418686370676 0x169432489930962) (w 0x140fe808b0cb6 0x29cc5c88bb901ca 0x7f60dd835f03be 0x4b441781b11049))) (q (q (w 0x95c13485a50bda 0x41c3de82050116 0x2ee45c88a7303fa 0x141af81bb03be) (w 0x235c17d817a8377 0x16a403b817b873e 0xc361d886d083fb 0xe7a1d8c0bf0c85)) (q (w 0x12c602d87b30082 0x1d7c30b85d705ca 0x17840bd46378002 0xe7a0bdc06d0bae) (w 0x141af87b70eee 0x185c0bd87778056 0xd7c01582bf0c6e 0x3fc257417b800a)))))))) (q (q (q (q (q (q (q (w 0x1d9c03885f9024e 0x21400281811722 0xfb604483ec8303 0x13ea2fcc90f0e35) (w 0x123c222482f8aee 0x249605589249107 0x2e34417c1e7105e 0x59a4a8c35f0c42)) (q (w 0x3b42d4802d004a 0x265409a8950932b 0xe7c01f87b292a3 0x17442ce80ad0266) (w 0x8ac09985a8942b 0x1ebe13d89250f5e 0x2cac27584ad0af9 0x169415381c9039e))) (q (q (w 0x192c3d780ad0b3e 0x141af802b142a 0x2d6c13d89250806 0x39e07382a289d7) (w 0x6423d7c42b1105 0x144416419180a2 0x1f5602887d4905b 0x244214ac0510529)) (q (w 0x14447d488380a2 0x1ce6028873891f7 0x62009c0510025 0x14400e401980a2) (w 0xd1e0288346803b 0x20c2488c0511659 0xc8c180405180a2 0x90612084fa8647)))) (q (q (q (w 0xb3c27b81b90449 0x20c609a820908be 0x29b607689850129 0x142d48769061d) (w 0x9044924b2d8056 0x26542d4812d00e2 0x3d431b860d0056 0xff41fd830f1652)) (q (w 0x3941af82bf07ee 0xdfc49f80050376 0x16dc2ea80ee8483 0x24fc120817a932b) (w 0x3941fb83fb0376 0x674077424186fe 0xd7c1208a76971b 0xec605a83b08483))) (q (q (w 0x25425e8bb30bd5 0xacc2dc864909f6 0x175c2ec85d5032a 0x1043d981690b9e) (w 0x1c172805b073e 0x5ea159c02b095e 0x1d7c15984ad078e 0xdfc0dd80e506be)) (q (w 0x13ec17d8b3a8567 0x1ddc0368071073e 0xf1c01581bb06be 0xacc0dd80e502f6) (w 0x1b9c0c086fe8bd7 0x17ac5db83188303 0xac0c080e50566 0xace15f835f0376))))) (q (q (q (q (w 0x1ac435d899d0d65 0xcec258431981f2 0x16cc2db85f70baa 0x1c00080950302) (w 0x296457044b1800a 0xe7c038833b1756 0x17ae0028bb715c6 0x17842fd85a71669)) (q (w 0x8401486d10bb6 0x12c400285eb0006 0x2ec29c882c8b4f 0x1d9c37f876f0a4a) (w 0x2142d386b50dce 0xe041f783bf07d6 0x3940dd835f0566 0xb941cf45eb8482))) (q (q (w 0x12f2172c35f015a 0xf1c2b58369033e 0x16a4324830f01ca 0x19ba3afc00505ca) (w 0x2243af8ae500be 0xac1bf85eb0482 0x8ec25e85708ebf 0x1834322828702fa)) (q (w 0xf1c27d861f01ea 0x67c449417d95c2 0x5f420087f509da 0x1c40768925025a) (w 0xe7c19d82e515c6 0x3941af875f15ea 0x17ac12080050376 0xdfc49f802b06fe)))) (q (q (q (w 0x26743ad417d857e 0x7742928822850f 0x2e443b3857105cb 0x15c625384ad0dce) (w 0xefc00283eb15c1 0x2c64595857c8c1b 0x20bc27d8ae3043a 0x185c07a81330c9e)) (q (w 0xfac5d885bb14da 0xd7c4c9855107de 0x3941df80050376 0x904072860d0c8b) (w 0xd7c2f5817d0702 0xcdc0be83008483 0x5f607282410676 0x5f2120c5551281))) (q (q (w 0x9b425e417d8e2a 0x258c277856b0ade 0x17dc2d488d70c82 0x140448769061e) (w 0xf8407283f707f6 0x17ae1af8a770056 0x16ec46b806d0129 0x18360158005061e)) (q (w 0x12bc1d585d515cd 0xd7c04a8ae30b6e 0x18321d5c0050376 0x29dc2b885eb0ed2) (w 0x2140dd835f07c2 0x3941fb83fb02fa 0x17562fc86ee8ae3 0x15c62b881bb0dc2)))))) (q (q (q (q (q (w 0x15c4200840302f5 0x3941af83ef0702 0x20c22b8c6850376 0x192c17182090682) (w 0x3942d48993142a 0x2dc40dd8005130a 0x15c40be813501da 0x1a120bec71506be)) (q (w 0x5f42b8c35f10d2 0x17ae1fe870e82fb 0x25422fcca190dc1 0xd7c4c986170c6e) (w 0x100c20080050376 0x5ea306c3eb01ca 0x3941fb83fb0376 0xd7c53b83e1127e))) (q (q (w 0x2cb452a896a8ebf 0xfec002808904ca 0xf8449f80e507ee 0x1ece1af8a7702fa) (w 0x2cb2411cb9d0755 0x4ce492822b0266 0x98c0b58b8d0ae5 0x170c2e989a105f6)) (q (w 0xfdc1fd8b290c2e 0x4cc13c876912ba 0x1d7c3d98af5073e 0xf8453b893f0056) (w 0x3941af83fb07ee 0x4ce0be80050376 0x15cc19486370eed 0x9940c0838106d2)))) (q (q (q (w 0xd7c044808f07de 0x5f400281bb01ca 0x12bc4ca80948ebf 0x1b446b4769800e) (w 0xac3af82b30756 0x2b82159c35f0702 0x2c9c1d5c39f0676 0x4cc00281bb06be)) (q (w 0x1dde1f580e5077e 0x189e05786270b79 0x73c563833b073e 0x1ddc0018b190392) (w 0xacc1df83eb0962 0x140dd80e506be 0x24ea159c75f02fa 0x1b9c5c8876705ca))) (q (q (w 0x2140dd835f0566 0xa9c11181648567 0xe7c2e789a1171a 0x29cc19d85990b4a) (w 0x15cc31684f3080e 0x99450a83690ade 0x22404783ef128a 0x140dd80e506be)) (q (w 0xb96159813302fa 0x18c407a8625080d 0x3b409681830bd2 0xcec3b48ae300e2) (w 0x3d60028af5073e 0xda42b9832915c1 0x257409980f504c6 0x2bd41cf833b1046))))) (q (q (q (q (w 0xb940dd83810056 0xd7c0be82b3000a 0x2bd41d540f581ca 0x4cc00281bb06be) (w 0x3941df82e50566 0x17a2172c0f507d6 0x189612a85671696 0x88611082230546)) (q (w 0x4d4563833b073e 0x2c644c281c9039e 0xd7c07a83eb05ca 0xacc0be800501ca) (w 0x235a07ac1330eba 0x2e2c2d384b1164e 0x1004099875f0aa2 0x1407a835f0376))) (q (q (w 0x73c563413381ca 0xe040998b190392 0x140dd835f02f6 0x2e2c07284030802) (w 0x4ce0be80f50aa2 0x24ec485829d1631 0xd7c09984a90302 0x4ce07a817d0376)) (q (w 0x15f41c084a90c89 0x4cc13d84eb16b6 0xd7c07a84030aa2 0x3d60be81bb01ca) (w 0x3bc0b281b5054d 0x189430f81c90bb2 0x4ce2b384fb04c6 0x182c14589f30609)))) (q (q (q (w 0x4cc23081310306 0xd041cf87b700ee 0x18dc570833b066e 0x4ce1318255000a) (w 0x155415481c9134d 0x584154417b9746 0x5ee0bd8461060a 0x5ec0c0c1cf0551)) (q (w 0xd041cf87b700ee 0x18dc570833b066e 0xf140dd8133000a 0xe0c1f5867b01ca) (w 0x4ce0be835f01ea 0xe7c0e481cf0c4d 0xb4012872f02d6 0xfac1c286370006))) (q (q (w 0x5f407a83c50706 0xd7c00280e50376 0x95413189c082f7 0x60c0c087448307) (w 0x178c0fe84fb1756 0x100c2a889930bb2 0x6ec31b817b0266 0x3941e28385000a)) (q (w 0x3d41c183eb0cf6 0x1e5c34a817d06be 0x9e42f6413381ea 0x2c6c153826302f7) (w 0x169431082411342 0xd0410481bb0c6e 0x2b8419d839f0156 0x19ec1e283850c1a))))))) (q (q (q (q (q (q (w 0x1407a838307d6 0x4cc1af817d01ca 0x7240e782208307 0xb4012816b02ce) (w 0xd041cf82090306 0xe143068ae10676 0xe0c1f5867b078a 0x3d40be813306be)) (q (w 0x19ec3ae800501ca 0xec1cf40f581ea 0x207407a413382d2 0x2dfc07a417d86be) (w 0x7f653a8a9e8307 0x24ba104c00515c1 0xefc10441d783ae 0x19c0bf8bb48413))) (q (q (w 0x25fc2d885f301e6 0x12bc0b485b30b6e 0x2edc020803b012a 0xcdc1a1839f00da) (w 0x3ce25d82090676 0x171c2f286090509 0x6bc36885db0bba 0x2bcc4c284f7084e)) (q (w 0x401080290512 0x158c25d80f30006 0x3941df835f10e2 0x3d41f083ef07d6) (w 0xe0be837f0376 0xd7c079c06d0755 0xfac07283bf000a 0x5a2104c17d07c2)))) (q (q (q (w 0x5fc5dd80410076 0xd0c033826f073e 0x17cc301833b066e 0x16dc2dc85f70b62) (w 0x82404a8ae30b66 0x15a44a7843f0206 0xefc002835f0006 0x3d41f783eb01ca)) (q (w 0xe0be837f0376 0x5940db81b51215 0x75c033c5511296 0x12ec4bf86d100be) (w 0x8ec4aa41d790e2 0x10fc081826f02fe 0x13ec21381d70ad2 0x193c2a8800700e2))) (q (q (w 0x109c36841d78c2e 0x4010802915e6 0x17d40eb8209812a 0x264c2f185bb0c0a) (w 0x141af80030806 0xfbc1f580e5077e 0x5f41bf81bb01ea 0x7a40fe85ec8007)) (q (w 0x10ec2b184bb09f6 0x158c49341d7884e 0x7f62d185fe83d3 0x3d41af80031679) (w 0x4bc09940038e2a 0x17dc2d189a10676 0x25457185b30b72 0xb1407a412f800a))))) (q (q (q (q (w 0x75c4bf84388267 0x6d40a041d7884e 0x3ca0a0c1650542 0x177410440f3877e) (w 0xc342e042098b6a 0x12bc57180af0042 0x254c1514221800a 0x5fc12a887112fe)) (q (w 0x8840148103025e 0xcec1a0839f0bbe 0xe1407982091762 0x140dd835f0266) (w 0xefc0c180f51056 0x3ce072800302fa 0x15a457e84b30281 0x193c21f80670976))) (q (q (w 0x19e1df84030c2e 0x21c412a89a1054d 0x19c081897f1706 0x1b4038839f03ae) (w 0xd7c0038133070a 0x3d441584030c2e 0x14079817d077e 0x179a033c00301ca)) (q (w 0x10dc27d856d04aa 0xb342cf84af086a 0x186c0338209070a 0xefc07984030aa2) (w 0x6ec072835f02fa 0xc07a882b000a 0xe07a835f11a2 0xc49f83ef0d29)))) (q (q (q (w 0x19e4498ae08007 0xe7c19d82c512f2 0x141af80ab124a 0xf8407a80031056) (w 0x37a079c0e5077e 0x14072835f00ce 0x19e07a80031056 0x2ed2035c06b0be1)) (q (w 0x90c03a85c90be6 0xd0c1cf822300d6 0x4b4033833b066e 0x840138289130a) (w 0x15a427b842715c6 0x10f425785630976 0xf8400281bb087e 0x5f407980e5077e))) (q (q (w 0xc1af8133070a 0x1ba42d9402781ea 0xa457a8095073e 0x3cc0998385004e) (w 0x3941af817d077e 0xc41580050376 0x3d41af88d101ea 0x26ac1cf40278e2a)) (q (w 0x26140e480670676 0x12bc2138ae30512 0x9c00281bb087a 0xfbc07283bf07c2) (w 0xd7c099838501e6 0x15a407a84bb0006 0x794097406782fa 0x12ec033802912fe)))))) (q (q (q (q (q (w 0xefc013882b0376 0x5f407983ef01ca 0xc1af8133070a 0x98c097400381ea) (w 0xc438894f04aa 0xfbc0798133070a 0x3941af817d077e 0x9c07a882b0376)) (q (w 0xc16289908007 0xfb41c2400381ea 0x224176859e804f 0xe0c30d839f011e) (w 0x29ca033c35f1056 0x210c53b406b83be 0x37e035865a80eb 0x28b2072c0850f21))) (q (q (w 0x3ce08d849d0a4a 0x3d624e81170ca9 0x4be24e811714c1 0x83c470824f0d4d) (w 0x142099c11b0a4a 0x50605d8051852e 0x1bbc035865b0ef5 0x1a8c383835f0282)) (q (w 0x21415e81330dae 0x16320a0c6c10e22 0x2ec14b87a90a26 0x4bc0a0417d8a6a) (w 0xfec1fb8a77057a 0x1c4400186c106be 0xe0c38d8ad70e1e 0xa640c8414186be)))) (q (q (q (w 0x60e054890082ff 0x144c0f787c30b25 0x37e1af80de8377 0xa9c2cf80ad12b1) (w 0x17b20ebc279124a 0x1122104c95d14aa 0x15bc25b84f314a6 0x75e0eb82088443)) (q (w 0x75c42d42438d7e 0xaf4042824301e6 0x258c4e942438056 0x185c4878242850b) (w 0xfec00183211652 0xe044a6879107ee 0x90e0a0842306be 0x174c144c4370221))) (q (q (w 0x13cc594820514e2 0x97c2b9856f0652 0x6c415142b38d7a 0x97c104c2090552) (w 0x25340eb86d5059b 0x1e441af83810056 0x52c50586e485cb 0xa5c3d288770256)) (q (w 0xb34176c5350176 0xc84594861705ca 0xacc1fb83fb07ea 0xe044a687910056) (w 0x15ca159c00306be 0xc3636a82e584be 0x50412182b30845 0xace09986fa8487))))) (q (q (q (q (w 0x75a1a1c4f30409 0xfdc1fd8b290c2e 0x4cc3b643ab8056 0x253404283ab0596) (w 0x1b4c1af8381057a 0x37c4c382e48267 0x90c38281330dda 0xd7c1c087910006)) (q (w 0x5041fd83f7129a 0x19c4bb8b2c81bf 0x205c3ba869b0112 0x1b4c33380bb0eda) (w 0x21400181ed0486 0x25341af83810f22 0x19e06f83fb07ee 0x19c12182cd0dd9))) (q (q (w 0xca417240df8282 0x90c06f86ed0c2e 0xfdc1c0894d00ce 0x19e0a0835f07f6) (w 0xc35f82c50565 0xe0415e8791010a 0x169410440df86be 0x1b457a80ad04ca)) (q (w 0x7ec099c33b073e 0x1e441af83810056 0x168c13c822a8413 0x25457185b3008a) (w 0x115c1a2861e8487 0x3b427d82790862 0xe7c1218071124a 0xda457b826515ea)))) (q (q (q (w 0x1c657083c716ba 0x5044ae80df0412 0xac0fd846300ce 0x37e3c8835f0702) (w 0x101c317862903ad 0xe0418583090056 0xd7c38041d786be 0x124c55540df81be)) (q (w 0x116c24986fc8413 0x1bec19d83410892 0x81407f843715c2 0x15bc1b484f309de) (w 0x1b54186825f096e 0x118c03380030d7e 0x50406f8381057a 0x10dc588424386be))) (q (q (w 0xb9412f8a71040a 0xe0c045806b03be 0x4ca159c35f0702 0x90c159807106be) (w 0xac23180670006 0x25741af83830702 0x75c186402b8282 0x118c033802b0652)) (q (w 0x50406f83810706 0x654150402b86be 0x3c2038c2051622 0x99433f40df88ae) (w 0xc48786d28267 0x243c3b641d78056 0x2140eb866715ae 0x15ba0ebc02b0f22)))))))))) (q (q (w 0x2c8459c42438686 0xb9412f832906d2 0x253410d86bd0597 0x1e441af838103ae) (w 0xc0a080670056 0xfd417686ec859b 0xac166814103ae 0x1e441c0894d0596)) (w 0x86c033814106be 0x2b8056 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,67),(4,8781713156154913759408),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(19,2150165700527083429826656962060294),(21,311997463817137342027762688085),(23,1044931881915957381),(24,118760477474949),(37,117661570228361),(38,8191336257911895941255),(39,8191336262859966857351),(40,9408663730893022838934),(52,1148555359906676919),(53,391858251249393671),(55,85232664866591971570057243),(56,16616688747296235092697038377055305734),(58,1026874047059345472),(83,116560313360519),(110,571992890495377446),(111,88859700516782703827542022),(113,28413151353713248478396437),(114,81919790997589),(115,418870503634346005),(118,47832447107091),(119,10773348927599370608644),(120,10847144907794660253702),(121,1031432078955454612),(122,1099004218327802025),(136,10773348923201055662084),(137,1143997327339405366),(143,1121523314164293729),(146,810742502202318980),(147,1031424932129833108),(148,1026919682631049348),(151,125907236135081),(153,92363339309096),(157,468430991934283783),(158,262460819745340580137078677510),(159,14757800630218742456338),(169,819750800968704134),(170,468418346409451527),(171,126457663250599),(172,1035927981531652230),(189,122105418783589787358388268),(190,140754602934455),(191,1148522920823586978),(192,35738154803241),(193,83020040822869),(197,35737819324436),(199,119989023840511190087385094),(200,102266259734690),(203,6174416941),(210,1153058410315186389),(211,616568497283720817802066059390),(212,999917878962200759),(221,631423777164660392066855305378),(225,609136625549358428175966994566),(232,436900847076171861),(244,4021845122763840856114),(245,11953940565911115702276),(251,75566940623001156505264275),(252,837769598330101906),(254,262462633392378466706752110620),(260,9003051565391419875492),(263,103366241058964),(268,15905554492),(271,4685909894469455093815),(272,70126147029199707630436405),(278,104465886920854),(282,1107989974220185750),(286,33539064520742),(288,53881573171255),(289,50581561843748),(307,238715522013962260),(322,727940178971584252433408524311),(323,1148543810201763936),(324,88255606532848564664836100),(330,1148522920622260386),(333,468412297619251205),(335,292768064666411025),(341,125906229469331),(345,227807264501330354609838268456),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(352,57181383442509),(359,1648386740299874350),(363,116561924366468),(364,73752887684684622807072900),(370,59379802447925),(373,3837386691974577709063),(377,117661570228358),(378,126457663250566),(391,15053020595190753755202),(393,923326993851793540),(396,89618654216292),(397,986377388634980484),(398,118779396995075568186834948),(399,119860593524899),(401,468425493705179204),(407,9002984002601856114836),(415,38387453479846891496267846),(417,67623992074276),(418,1842030525603495980),(419,77380661294713593589498018),(427,6510190609),(429,1639370194458026028),(436,6107603004),(440,1148538315999994054),(442,981902380739747986),(453,990910679573102740),(457,34088551882774),(465,73753035317191154129739940),(472,100615448461408),(481,262470492369558261266127536146),(489,69825498669141),(495,6510256205),(502,262471398990104467994314973190),(504,2150173130585465956269840052797468),(517,311992929939422362203222278210),(532,1121517267924459668),(534,15436906723),(548,1062977070777794724),(551,1071984270166614182),(554,4095641109555126394930),(561,1491011),(563,9003056068993060806820),(564,990910679572062229),(568,1071984270166769830),(570,1026939476591943827),(594,119989097627488584571437060),(602,50583239294981),(606,1639370194458083372),(610,1148555905367113890),(614,136901949841586),(615,8560320698775009263749),(619,77380661402821424921804962),(622,628944875140655635248625090734),(625,77380440032891391016607912),(626,4362510384),(627,972894627433259077),(630,8523710556),(643,1130525566757953671),(671,815218059786330197),(672,6752080354657738432599),(673,1148554810553598168),(677,67075914039325),(678,140754200363224),(683,172881056431560996360063363657586268348422),(684,69825297096763),(687,74357940935341591244529842),(688,139654822838458),(696,47834460586004),(709,2150175606465212449601667782262828),(711,1153061708313116862),(712,1121499673590669476),(716,1751936540138848260),(717,53332622876701),(718,1769950938648330244),(719,1787965337157812228),(720,414377898519330836),(721,1751958533056086060),(722,1823994134176776196),(724,1842008532686258180),(725,7748447747163028619411),(727,544996034964373574),(732,3318037),(733,3350805),(735,3252503),(737,262470492037476332793191841836),(738,3350807),(741,3318043),(742,13429680096205456506924),(744,3219749),(745,3252517),(746,99514258554934),(748,3350821),(750,3252519),(753,3350823),(754,1769972931565568044),(756,1783483730447679532),(757,69825364418624),(758,1819512527466643500),(759,9076901584935490994326),(760,32038895664264827462058000),(764,69275675443252),(765,14499618272979467206722),(766,14794766178158820032578),(775,212945636320753039272520499204),(776,3252549),(777,2990405),(779,14942340130748496445506),(780,14942268070955837972498),(781,14610298737421724516418),(782,756685010740740136),(783,224307217989731),(784,222108194734179),(785,262472305868950137102397882384),(788,3318111),(789,549710667369995814319500083332),(793,1026900988382969956),(794,954843394345042004),(796,80273342496832),(797,1143994578694602878),(798,963850593599782998),(799,819735405523927094),(801,80273342496864),(806,810728206269186100),(809,80273342496784),(811,1121499673590669445),(813,15089819494550180372486),(814,9039940542793661210792),(819,1031424932129874068),(820,391858252256043027),(826,119687567144360528807575596),(829,53332153114644),(835,99515802632276),(836,100615448461376),(843,67076987822125),(854,815218059786289237),(859,3837377668281373466665),(866,2150098844208105591415719610859524),(870,1035920279111000104),(877,2150098844208105591415721020260358),(879,77078171589914098054824056),(888,120960709206197),(889,1116993323036344440),(900,8560329705973257527462),(907,14462814842529937571886),(911,8560329705973257527465),(913,604184865318429925833662824596),(915,125906229469332),(916,69823657410009289765077124),(917,140204578349204),(918,136904567349431),(920,9076798003793396162710),(921,1040435979809603750),(922,1116972980930379896),(923,9408911461862038323398),(924,9408663734191759048854),(937,7248248891),(952,572024230267854903),(959,56631157776466),(960,8523595838),(961,51682885672982),(962,59379802611780),(963,69825297276990),(964,56631157776406),(965,6510329933),(966,572017629976780822),(967,794701),(968,50583374045204),(969,9408839395470833500310),(970,17114521813),(971,47834460299284),(972,47834460495901),(973,10134519894),(974,990910679573217461),(975,51682885673030),(976,12950091770787864870978),(977,136904768676053),(978,140200014823574),(979,468429892758446116),(980,140200014921878),(981,1049404690586402856),(982,572017632124526614),(983,1099008066954502340),(984,3959857188),(986,1121523865933775031),(988,81919253839900),(989,3173137230899041058820),(990,30240126828564),(991,136905774579798),(992,1121530463204868279),(994,1153058410180837559),(995,1098995419684708499),(996,1035926876180766772),(997,855784545856962695),(998,1144039658134085701),(999,1108020210789826710),(1000,1098981675453816980),(1001,15053034108739421585474),(1002,105015844151461),(1003,125906229543045),(1004,972895729294057607),(1005,1148518522240155798),(1006,46733808001044),(1007,9371382886442767794240),(1008,968374537145335958),(1009,118208439959606),(1010,56631627538470),(1011,382841706011574301),(1012,1098983324587016340),(1013,67076719288349),(1014,4058752127208035762198),(1015,32989040254996),(1016,1148553160883421371),(1017,17114800357),(1018,8523579452),(1019,1157562007659987028),(1020,571992890495352870),(1021,1026871298280276032),(1022,69825162911797),(1023,1107986124788383891),(1024,29140413874205),(1025,6174507059),(1026,45633759518740),(1027,572010484829143110),(1028,13540387581146570522690),(1029,274854729019115366590001463342),(1030,38387195238940657437827113),(1031,35737685065757),(1032,262468981064678267941168398340),(1033,166075409194554278433489542603624016920582),(1034,130300315705397),(1035,1040432131183288470),(1036,32989040255012),(1037,1121496924677243028),(1038,55531511914578),(1039,55531847458898),(1040,572010484829167686),(1042,34088551882790),(1043,3837386693623106936873),(1044,81919790981188),(1045,57181383336013),(1046,74357940741665912989597844),(1049,54431530385428),(1050,436895898602479645),(1051,69822679752751),(1052,69825498619964),(1053,1148545463832068262),(1054,572024229798355023),(1055,67076383842357),(1056,454910295165706260),(1057,125350030385216),(1058,9003056068993060806852),(1059,1153058409375260853),(1060,6510329885),(1061,572010484694786101),(1062,9187541525778134745284),(1063,55531511914516),(1064,73753035317191151377416277),(1065,468429892288561160),(1066,67103352950434537419497510),(1067,1026919676791791668),(1068,314473646127153998484904353836),(1069,1026920776303419446),(1070,67075914219597),(1071,1144039658134380649),(1072,1098981675453816996),(1073,6174695484),(1074,16845209692),(1075,6510313489),(1076,46734747344916),(1077,4058752127206357917734),(1078,59379802611732),(1079,7248511027),(1080,486445941139210300),(1081,50583239688252),(1082,382843355278901268),(1084,1098977826827509908),(1085,572008833883758630),(1086,436895898602676292),(1087,609126650398519927660924878935),(1088,140754200477909),(1089,77380661402821424854696098),(1090,14966071388),(1091,47834460635158),(1092,30240126844950),(1093,314470321470415540720478142508),(1094,69825498677335),(1095,1121523316177813670),(1096,50581561843732),(1097,2576128490155799620174094440783916),(1098,572010484829044787),(1099,69825498357789),(1100,1107989974219931699),(1101,6510329873),(1102,109411541114962),(1103,1040423327438913576),(1104,136905708339413),(1105,454896551270432809),(1106,69824693108765),(1107,140754200363223),(1108,46732801359901),(1109,116554742874196),(1110,67076719550524),(1111,35738154770449),(1112,604186074354943536044875022504),(1113,4295467061),(1114,67626274054214),(1115,1121531562716496053),(1116,1107994922022486151),(1117,6752310062980900307046),(1118,468430991665971238),(1119,8781695141208258961583),(1120,17614238573116594006839822205619388460),(1121,118209782243382),(1122,9076838540034976899143),(1123,12818833502),(1124,9187469459386929922181),(1125,6778740821),(1126,1121531562716602584),(1127,136904701681880),(1129,3837386685926659637270),(1130,1035945576267300947),(1131,56630687973398),(1132,1116974629257912402),(1133,9076843046387410083975),(1134,4949452701289053749914950640992326),(1135,9445881518900173889726),(1136,124806717800596),(1137,8781690634858913120422),(1138,118211795779765),(1139,9408911461862038323366),(1140,468418346275381265),(1141,1040432131183132807),(1142,495453140528324646),(1143,1153058410180567209),(1144,1107986125795221654),(1145,468430992873758767),(1146,1040435979809628310),(1147,74357940935336641697374386),(1148,126449676247104),(1149,9408663735841026490518),(1150,117110136520868),(1151,468430992874070054),(1152,56630687997974),(1153,1121500773102297223),(1154,14429905059),(1155,46734747541533),(1156,9076870068535266418886),(1157,8523726910),(1158,100059920703542),(1159,17114259637),(1160,75262642858011976906588310),(1161,1121500773102297238),(1162,486445941139406884),(1163,56826191711672146827321412),(1164,382843355748802580),(1165,69825901322327),(1166,2150190453584585897409895756611588),(1167,752191854459879465),(1168,4058752127208773836841),(1169,463926292258414633),(1170,47832917008403),(1172,81919321194564),(1173,53332421550148),(1174,69825498669085),(1176,45633893752854),(1177,3837386691973973729321),(1178,8117540287063797440645),(1179,119860593524800),(1180,1144034165945630846),(1181,876604),(1182,38085074315869460290191404),(1183,876636),(1185,6174507067),(1187,9408965508355497582782),(1188,1117010915222388856),(1189,69827176046639),(1195,3837386676580274069545),(1197,247725470584791078),(1198,6174548027),(1199,4501496501875354517541),(1200,122609975935040),(1201,468430992672219143),(1202,544994935452770340),(1203,468430992672809039),(1204,486445941273698372),(1206,9076766462650871070886),(1207,968378385771675814),(1208,8523702366),(1209,69825297129531),(1210,876597),(1213,69827176439887),(1214,8523358267),(1215,4021845122763840700453),(1216,108312969494662),(1217,3837377682025805750308),(1220,1148555359436914878),(1221,972895730300797023),(1222,572024229395554366),(1223,136904768659639),(1224,58830852235332),(1227,269902968788186869195566759980),(1228,269902968788186869195566759997),(1229,1837529677708247086),(1230,140203236565158),(1231,9408947490659057287334),(1232,14905446628855839596585),(1233,69823350833199),(1234,9076843046387410460847),(1236,38085074311363111413989420),(1238,35738154803237),(1239,4362559543),(1240,9408947493957323702462),(1241,21103644601263457654040081686669410348),(1242,1643872141999194156),(1243,468430992873914404),(1244,1819515279198765102),(1245,67076383973453),(1246,4464575992129231691817),(1247,69825297129527),(1249,1148554809681100897),(1250,67076719386653),(1251,122408425186410819356295234),(1252,572024777003687974),(1253,6510329935),(1254,34088820334630),(1255,1121518367436087446),(1256,69825498456093),(1257,727940178971584252433408524294),(1258,454899300049461268),(1259,122609976574016),(1260,140202162446517),(1261,77078245480477032680317118),(1262,134153036538019),(1263,9076798001593969074199),(1264,6678189784575616131140),(1265,959366236432547868),(1266,4362584093),(1267,7248511067),(1268,139654822863034),(1269,1040457421293019305),(1270,8523726942),(1271,4362469421),(1272,3837386693622905684015),(1274,468430991464718404),(1275,468430992672825423),(1276,6778691661),(1277,463906499438460975),(1278,463901001544548359),(1279,468430992672694351),(1280,1765480330611507246),(1281,468430992672546863),(1282,35738154803217),(1283,55531511914556),(1284,67076383744045),(1285,5172623582532897584992720542728230),(1286,140204444541154),(1287,67077457584181),(1288,131407076188294),(1289,140754200461527),(1291,9187451443338951557268),(1293,122601385640006),(1294,9076798002144061571255),(1295,140204444549336),(1296,122602056810576),(1297,609136020532996765652402487430),(1298,74357424381469327717720198),(1299,9187514495383337353363),(1300,56631627522084),(1301,53332018757692),(1303,73752887527039391577047172),(1304,959370086871089300),(1305,468430992404308006),(1306,144297005627753958997277645950011090026500),(1307,9003056068993060610221),(1308,1153058410180968679),(1309,140754200461543),(1310,9187550532977523703905),(1311,136901480038575),(1312,9003074085041173471396),(1313,572013784035156053),(1314,83722024154955344087973954),(1315,56631157776469),(1316,1121526065091354820),(1317,9076770979996407218326),(1318,1153052362329686097),(1319,1121527164602982497),(1320,1153058410180960485),(1322,6174548013),(1323,9224493560170953719986),(1325,463901001544704022),(1326,69824693149725),(1327,6510256195),(1329,959366236768223379),(1330,2597141),(1331,572010484829167645),(1332,12752183462),(1333,1031427680908943508),(1335,4362584117),(1336,50581092057133),(1337,391858251249369095),(1340,1031423831812767891),(1341,8523368657784919343254),(1342,572010484829167638),(1343,6973648475517619568776),(1344,12818325564),(1345,14832099388),(1346,7859258839086304477311),(1347,797206957395468341),(1348,9076770979996205965462),(1349,17114800359),(1350,1108003718115508390),(1351,69823350931511),(1352,35738288988177),(1353,1121499673456427156),(1354,572011034584981554),(1355,9076798003793396162695),(1356,1121518367436087431),(1357,1098994319703179412),(1358,604184865318429938479590047876),(1360,35738154885167),(1361,572010484829003831),(1362,30240126771220),(1363,9003042531802678108308),(1364,118209647952019),(1366,490949539357368390),(1367,571992890495352854),(1368,9187586568371612352681),(1369,35737685082148),(1370,69827176308815),(1371,140754200223925),(1372,1148554810687914216),(1373,1148554810687914153),(1374,130306356584580),(1375,631423777755100336306609701014),(1376,69826371133527),(1377,6510215197),(1378,6509797393),(1379,17614299415393040341799765633659158572),(1380,311994441502525245713119985710),(1381,131406002446470),(1382,609136625549358436973200851078),(1383,16711999701),(1384,53332018872340),(1385,3837386668333064380454),(1386,454892702778163205),(1387,55531511930965),(1388,463926292795285545),(1389,495453140528414807),(1390,495453140528439383),(1391,10846928735012546469897),(1393,19949194611137382822494212),(1396,14315123789751604518916),(1397,572013784035155990),(1398,77078245480481981489201327),(1399,10134519904),(1400,1103508916728684713),(1401,3837377684775725506565),(1402,215421516141055859897210675204),(1403,67076383842349),(1404,10256777048639016419346),(1405,999917878961823879),(1406,2576128491667288936085707345477676),(1407,9187577552925013500073),(1408,119311306784854),(1409,136903760986196),(1410,252559716987521837668862312452),(1411,262463237744553761983627837444),(1412,141574580437395697157872690368336248348676),(1413,468430992672366599),(1414,9187518998980817395862),(1415,74357719601440899416244374),(1416,2028404386586195586886435954900998),(1417,1153058409173934249),(1418,136905774579814),(1419,119860593524832),(1420,468400752277233669),(1422,36573990994972750910038069),(1423,69824827506767),(1425,454896551270432813),(1426,7248289851),(1427,19949194611138482535448580),(1428,119687567288493311217205314),(1429,1648378493358686257),(1431,414377898989232157),(1432,46733271146525),(1433,2150158272886700103058918511525892),(1435,69825498636350),(1439,17613609726801645310645872814238875652),(1440,463904850171043881),(1441,3837386668332997222408),(1442,9445881521099197178046),(1443,33551602663459632861003820),(1444,116561924366485),(1446,423386199232012307),(1447,127006345191605),(1448,454899300049502249),(1449,454899300183744553),(1450,17614096576441723279861470218716069894),(1451,12282282047),(1452,3837242560841032974372),(1454,7248535643),(1455,572013783833829438),(1456,135252212596902),(1457,9002848877018701201572),(1458,8707908163813708046500),(1459,74357498236005667501957255),(1460,292763116192997381),(1461,38387232159441056772317225),(1462,3837386693624247787561),(1463,9076622340864583655447),(1465,3837386689776091324457),(1466,7248502869),(1467,1148518522441482390),(1468,135802303979684),(1469,3136189716049103593478),(1470,436895897663053877),(1471,55531847475285),(1472,8523710524),(1473,14905541226988472623148),(1474,50583374045252),(1475,8052374130474456311964522525278231),(1476,56631157776435),(1477,67076048461901),(1479,8523251546600273920150),(1480,7181320242),(1481,414377900465774601),(1482,860257354729111639),(1483,3837377677627222302761),(1484,292763115857453076),(1485,554003234286264358),(1487,243207025469734916),(1488,468422194566078471),(1490,1148545463832322246),(1491,140203236565190),(1494,20272877118753166036968185995280793650),(1496,14610298739071461736514),(1499,243207025671061508),(1500,382836208453361669),(1502,1010191111985696372254583668802),(1503,50582702825532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752404,get4 s2752404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e07d80f70429 0x506298829915d9 0xaa0ebc0ad11ad 0xac1f7868f07c2) (w 0xa6612a82a28057 0x826292811b0411 0x1f22165c2bd1086 0x1f2a166c2db13d6)) (q (w 0xfbc34742ed817e 0xc2e2e781108613 0x218206fc0df09f5 0x642186c5250236) (w 0x274a146c293051a 0x2a43c14293884e 0xeae00186c08677 0xf162088419126d))) (q (q (w 0x74601583e103a1 0x1d621e3c04316f5 0x1a12203c6e10cce 0xb2c47c441187de) (w 0xb2e1af83810736 0x1a8220cc1d10e1d 0x10c607d80f90fb6 0x2d52152c8f30549)) (q (w 0x15cc2b783290aa6 0xe0403680e304ca 0xe6c02180050706 0x38e184878306be) (w 0x3ce15e80f310b5 0xd7c16e83c3004d 0x38c20c402787b6 0xf0a071c1d10056)))) (q (q (q (w 0xd7c103838503c6 0xb745d8441986d2 0x24c2cf8b7b0566 0x1c9412f841900da) (w 0xd7c1cd80430006 0x38c015870f0f06 0x96c591402b83a2 0x7461f1869a81c7)) (q (w 0x3c2159c1ed102d 0x52c39943e3836a 0x15dc14080de8833 0x188206fc2270452) (w 0x8fc0f484fb08a6 0x15442bd85590ea6 0xfb42d48bbc83d3 0xfb62f5802a847f))) (q (q (w 0x23e0478089047d 0x185c17181b91371 0xf641cd8b1f13da 0x15443c082cb1716) (w 0xac1f6800506be 0x1b2a11fc6d70756 0xb2e001802b07fa 0x3c607885e31335)) (q (w 0x8ac22c81b7008a 0x100c1af839f0f1a 0xeae001802b04f6 0xb1c1c280210605) (w 0x10d61638b3287db 0x1e0413988f50d99 0x6dc078443f8d7e 0x160443d833d08b2))))) (q (q (q (q (w 0xe6c021800304f6 0x3c6015878306be 0x1e0c1cd80a9087e 0x8fc001835f0596) (w 0x132c56342cb8056 0x13b416284bc887f 0x185c323837f15ee 0x1a3a229c5511716)) (q (w 0x114c1c083ef07fa 0x14201840106be 0x3ca229c02b047e 0x114c1c282c5080e) (w 0xb2c01583fd06be 0x64c162843e81e7 0x9cc14686930afa 0x7c05d82ed0566))) (q (q (w 0x15443cb86830cfa 0xd7c1c28327000a 0x27c21fc02b0f22 0x8fc07980850132) (w 0x3ce165802b0806 0xfb41c2808f15e9 0x9ec492835f086a 0xe64056823f0056)) (q (w 0x14079808f8756 0xac11f84010806 0x16fc5d8881281e7 0x15443c080af04fa) (w 0xe6c02182af12e6 0x1b4015878306be 0xac1af8b1f0f06 0x2eb2057c23f01e6)))) (q (q (q (w 0xabc1af855107b2 0x108420386f8855f 0x2bc1c282c505ee 0xb2c079835f0736) (w 0x26458f843e815f 0xac1af8085013e 0x3c4165823f015e 0x1b82057c23f01e6)) (q (w 0x3ce01580af07fa 0x10f413984ef0afd 0x52c3718029045a 0x9c3e482cd164e) (w 0x2bc36a86bd0db2 0xe041cd80430152 0x1e0c1af838500da 0x9e001802b01e6))) (q (q (w 0xd7c1cd82cd10ad 0x9c00186bd0daa 0x23a013c0af01e6 0x9c07884010806) (w 0xac11f80af0db2 0x23e048868e804f 0xa82057c19d0409 0xa82078c57d1656)) (q (w 0x241c34740f39296 0x9c165c35f047f 0xaba166c02b07fa 0xb1415683c303c6) (w 0x6740168288855b 0xa2612f856d0416 0x22c049859f1761 0xa0a157c3850702)))))) (q (q (q (q (q (w 0x174c30381e90512 0xf645d885fb0c2e 0x6e42a88b8b06fe 0x10c4f6833d055e) (w 0x7a61af80050736 0x15640458093160d 0x7a43fa83831412 0xe6c4f680430372)) (q (w 0x15443c080050f06 0x9c015800306be 0x205c35941e9859a 0xf64156428381f6) (w 0x2c7c2a88b8b055e 0x2c8a144c02b06be 0x1f4c27d861f163a 0x6d42bb827f0bca))) (q (q (w 0x8a411385db0bc6 0xd7c1cc82e301be 0x100c10d846303be 0x10d4191830e81bf) (w 0xe7c1f680ab0b52 0xd7c035800301be 0x9c0f4821b08c6 0x37e01584030802)) (q (w 0xd7c03582890f3d 0x7a410d8463004e 0x155c3cf40df81be 0x37c1c08383059a) (w 0x118c1af806b03be 0x7a4013802b0436 0x1dbc1398418804f 0x12a42568adb0afa)))) (q (q (q (w 0x11743b7402b8956 0x12ac254812b0296 0x1d9c162843881bf 0x129c56d876f13d6) (w 0x9c36784ab0952 0xa5c11741e98006 0xb1410487668513 0x12ac2548adb0ede)) (q (w 0xaf400180270d9e 0x1d9c0428aa68413 0x1d9a156c991070a 0x8244c882ad0a4a) (w 0x12ac25684fb03ba 0x1b9c1af80030d9e 0x227445d4209804e 0x12a40158adb03d2))) (q (q (w 0x77c37f80df03ba 0x12ac1af84ad09f6 0x9c00186cf0412 0x9e29a82888007) (w 0x1ae2015c1df1721 0x37e07b869f1036 0x14840f4c0bb1059 0x37c3b086e10a5e)) (q (w 0xa2656684728413 0x21410442ad8932 0xa52104c3fd0006 0x14d4117816f0346) (w 0xb36487877c855f 0x21410d81131059 0xbdc2ca834685ef 0x148440d88790232))))) (q (q (q (q (w 0xc0f682cd0a5e 0x5f21a3c3f5010a 0xd1c37586ed0b2a 0x21406f83f50412) (w 0x1dfc3b942098006 0xc1af80bb0566 0xcec41642b38412 0x37c159852f0a42)) (q (w 0xace1048003010a 0x1b8219dc8c70461 0xace159868114ce 0xae21a3c6f311f5) (w 0x52c216851b0102 0x23ec14a8903045e 0x21e408c82f70e56 0xb3429785211036))) (q (q (w 0x21400181ed0cce 0x1a042cd86e0859b 0x37c10482b3059a 0x7f2104c003010a) (w 0xf8444641fd833e 0xc3cb86988567 0x45453f8b78859b 0xb3610482cc85ef)) (q (w 0x27c04c8a5d003d 0x8cc07c8149105a 0x148429781ed0176 0xae428d4399859a) (w 0x2d405f872b0576 0x4640f6821b0226 0x37c29785211036 0xabc31d40df8006)))) (q (q (q (w 0x1e40f6809f01a6 0x45414a40d3841a 0x34c32b85910c76 0x1e429781ed045e) (w 0xd7c434869a81a7 0xd7c43486928227 0x52c054835f11ae 0xe6410480df01a6)) (q (w 0x9c44ee40d3859a 0x2fc0698187031a 0x44a069c2cd0a42 0xe640698913052e) (w 0x8242b88209059a 0x37e56886e081a7 0x6440ed804b02ed 0x113c38f81c5069a))) (q (q (w 0x7cc28b822d0932 0x37a025c52f0466 0x34e069820906be 0x11ba06fc4991471) (w 0xfbc56b411389aa 0x1c9a0e2c0030d32 0xc3b5835f11b2 0x83619283008413)) (q (w 0x5e20e2c1c50411 0x2cc31f4209893a 0xb361f089e0855f 0x10bc069885b0df2) (w 0x87e1f0821e869b 0x1d8c1ccc5291575 0xeae1af881f0a42 0x87c3478a5d0e1d))))))) (q (q (q (q (q (q (w 0xf0c1d581c48787 0x2384391434d869a 0x46c24f852114d6 0xeac04288688757) (w 0xf0e1af86fb0d06 0x1d6410f8abb0ed9 0x148410a83ab0a1a 0x87c1cc876c8757)) (q (w 0x1a3a1f6c5210eb2 0x2b44203c35f10d2 0xf0c1af83ab010a 0xeae06981c5069a) (w 0xf0c1d5811b07d9 0x7161a681c501a6 0x2af21a6c52b1561 0xd62258447006a))) (q (q (w 0xeae284850d042a 0x7143718b7f0dc1 0xab400681288787 0x13f40ba81770342) (w 0x1fcc37641298a02 0x34c36a86e1043e 0xc0e286eb0786 0x68626b888281a7)) (q (w 0x10f20e2c42b1419 0x109c27d83850402 0x80616280d306be 0x3ca1e1c1df155d) (w 0x131c23840f384fa 0x10660a5804a87db 0xf0c05680ab00e1 0x10b60ef825f04f6)))) (q (q (q (w 0x2442156c14b0559 0xb448c4435851a 0xabe05c82ae8873 0xb9221ec2c51455) (w 0x97c5158205086e 0x1daa21fc1df07c2 0x1d84069825f087a 0xb8c3b944538006)) (q (w 0x2a41cf82db174a 0x28aa22bc49d06be 0x4be0978459857a 0x14600186b900a2) (w 0x1c0c0ef88a90d31 0x97c229845700a2 0x34c00187610b2e 0x1be41e1876280a3))) (q (q (w 0x115e3fa870488a7 0x87c257c43d0ed9 0x115e1f0825f08ae 0x20e43b6843f0e09) (w 0x165405d845304be 0x10fe02880a901a6 0x1544100c2010eb5 0x1abc3ac87630832)) (q (w 0x212c2574453872a 0x34c12f8453095f 0x814219856c88a7 0x1d8c0ef855109f6) (w 0x97c1af86f90eb2 0x10cc22b80d28867 0x10fc02880d308a6 0x1d8a219c0510b2a))))) (q (q (q (q (w 0x22e415b443f8b2a 0x115e16580d288a7 0x1fcc35d812f0869 0x14421980bb04be) (w 0x4be06984571096 0x10bc21f815b0859 0x10cc02886f901a6 0x562219c12f08c6)) (q (w 0x212c3824159837a 0x2a8c4338678886b 0x165421ac3e1086a 0x144097843301a6) (w 0x170a097c70f00a3 0x23321ecc3eb07b2 0x6d449e4433893e 0xc0288718887f))) (q (q (w 0x12c64da84bc88af 0xe0c5bd80431041 0x34c10d83e106be 0x87c37744b38e36) (w 0x14438d8a7d0966 0x14622b8595025e 0x34c00187990d31 0xab629782ac825f)) (q (w 0x236c09440c98192 0x1404297814b055a 0x37e589849901be 0x34c2a8884b0401) (w 0x4a45bf87628253 0x80614b84cc8253 0x7ec1ca80df0252 0x144477850501a6)))) (q (q (q (w 0x8043b640df825e 0x141406f87591096 0x4bc58980d311de 0x1d438740df80a2) (w 0x4bc589835f01be 0x23c1c2407580a2 0x37e069835f058a 0x34c094c25f0879)) (q (w 0x10b43b140df81be 0x127c28e85450a52 0x118c0ad87590df2 0x10b621a80d2855b) (w 0x4bc21687f30d21 0xab4069835f106a 0x34c028812f01be 0x2dfc38740d380ea))) (q (q (w 0x1c6a156c0d301bf 0x14742a28529043e 0xc15687ab0e22 0x1bbc097805102b6) (w 0x146069870f00ea 0x1d637e8a8b0e09 0x34e14285dd1651 0x4be07b80f902e1)) (q (w 0xfb2156c21f0df5 0x9d40bd43ed85b6 0x10b6089819082f7 0x23a221ac0910d35) (w 0x126c3b2445786b2 0x2b2c0e144b3892a 0x99e13386da8387 0x1bfa26bc2c51251)))))) (q (q (q (q (q (w 0x12145b6402b8056 0x1516240871289d7 0x24e22abc48d0005 0x2c3a2acc4d109a6) (w 0x9ec5a045638a72 0xfb609583ec8acf 0x13dc0f181e11469 0x5fe148817e83c7)) (q (w 0x642148c48b172d 0x123c52044f7934a 0xd4e1a984208ad3 0x13322b8c1e10b85) (w 0x15de146819103e6 0x81226dc4db117d 0x16c0b445a78202 0x6a61db81a88b63))) (q (q (w 0xaba2dac1ed0fad 0x11fc41342af8176 0x170629c89a48b6f 0x2b8a158c2b11021) (w 0x147c27145c7800a 0x17262418b4289c7 0x20b22e7c005164d 0x14340dd406780ce)) (q (w 0xeae27e83aa8377 0x216209cc13915a5 0x11f456e45dd92e2 0x179e1358b308bbf) (w 0x28ca0ddc0fb0375 0x9cc5a045eb8256 0x17d605d80668be7 0x7b42da8879068d)))) (q (q (q (w 0x24434143478d72 0x21ec1f685808bef 0xb5a1f6c3fd100e 0x11ec3ba45ff865a) (w 0x12043b246038eda 0x8dc13985808c0b 0x11cc2388517098e 0x201c1ce82db0152)) (q (w 0x1d6a304c3fd0a72 0x120437e460b8902 0x187e24387588c1b 0x239a302c4870c09) (w 0x3e407e86bb09a2 0x82c08786c48c43 0xcc1c5462593aa 0x3ec07c82328067))) (q (q (w 0x81c13988988c4f 0x7244d1462d8546 0x1144141804a8c5f 0x6fc0c8404b8296) (w 0x11c4227887e837f 0x1e1c2bd8273098e 0x14e41fe860909e2 0xaec15b871e8507)) (q (w 0x94c13085ec8577 0x11c60f0820684a7 0x9cc23b85170e65 0x1eb43c382db098e) (w 0x182629c839d0742 0x18c612d89ad0415 0xfb61fe878707d9 0x2b411480450741))))) (q (q (q (q (w 0x6400e82b4808b 0xb4616a82d1063e 0x25a18fc3650739 0x18de00285990b66) (w 0x191631b80290409 0xe72323c3671699 0xe7631b8bb706ce 0x1e1c2c088c50735)) (q (w 0x26c05086428b03 0x1adc234820a8c9f 0x2342d24469820e 0x199e0ef88a28cab) (w 0x2b52271c4e30a99 0x13d41cd454d811a 0x1a8e2428b728d43 0x1dfa271c3bb09c5))) (q (q (w 0xeec3e246a786ca 0x1b3613f85ec8d7b 0x108a367c4c70bbd 0x8da1f3c35507ce) (w 0x191c31b46d1855e 0x1b5e4ee869e8dab 0x7a236cc0a30721 0x9840c041e98146)) (q (w 0xfdc1eb841e8303 0xf5e32287ee84c3 0x1dba252c0ab0949 0x2802322c4a90bbe) (w 0x1f9436dc5fb036e 0x7aa322c6450bbe 0x1b8e1828301004a 0x2ca2372c2750bc9)))) (q (q (q (w 0x19a2374c6e30c22 0x4ec31b866986ce 0x19a42ce46eb85c6 0xc1401280610b5a) (w 0x14171813b0602 0x16b6042862c80c3 0x1dd21ebc1df07ad 0xd9c5cf462d8902)) (q (w 0x235a334c77f0f12 0x12944fe46ed9262 0x9d40bd85e90b4a 0x1c8e13e82a08e03) (w 0x2d7a393c06d0c6d 0x1d0a397c3fd04f6 0xf441f086e70de2 0x12b4253893f141e))) (q (q (w 0x1b9e3ae87150ea2 0x14ec1dc85ef0f81 0x1d160ab822c8bdf 0x12ac254848308b9) (w 0x1da626989088ebf 0x12ae25584a90b5d 0x5922d7c8050705 0x4b459f476f8046)) (q (w 0x2ec41ee86368eef 0x18de002859f0c36 0x1a864ff83370d41 0xa340f682f70465) (w 0x29e1768149014e 0x1d02176c8970e79 0xff405d8b0d16be 0x18c513863485ef)))))))) (q (q (q (q (q (q (q (w 0x105417a477b80ca 0xbb436e4787875e 0x36c05386870d16 0xbdc39d877b014f) (w 0x2ec586873d0d52 0x1aa405d80a685db 0x1ea42828398814f 0x29e05387490176)) (q (w 0x13343a4827305d9 0x18c31a81f50f52 0x29e05d80a700ca 0xbca176c4a1143d) (w 0x8cc26983a51172 0x54a17bc46f08e6 0x1dee237846d00aa 0x1e363f2812b0465))) (q (q (w 0x1e4607d80fd0a35 0x24f23cbc9050d55 0x1cda3ccc26504da 0x27ba26cc4d905de) (w 0x12442364737839e 0x26723cfc52b0856 0x169a3d4cba700aa 0x1b541ce45a784d2)) (q (w 0x3860708270873b 0xc3a123c24704e1 0xae41d446d587aa 0x15f431d47ab856e) (w 0x1c323d6c4c709a2 0x1ee410947b38006 0x7ee0fd824f04ca 0x244c34380eb15f5)))) (q (q (q (w 0x14bc0f680c30466 0x1cec58180c3105a 0x1ede290852f0d52 0x13323e1c1ed0401) (w 0xff40f68741172a 0x1f0c3db873d0e92 0x19c0a886868f6f 0x1edc0f680bb0466)) (q (w 0x1d22343c52f0a42 0x124422547b79516 0x47e08f87ce8f87 0x154438589c50d15) (w 0x1ede39e87b70f93 0x1f2e51e84c71581 0xfd41fe817d0e91 0x19aa0bec3fd0fee))) (q (q (w 0x5f4210466b86b2 0x1a2a0bec73d0cd6 0x1654335c749112e 0x1cf436e865d1426) (w 0x2c0c39d86870f6e 0x5f458180a702fa 0xbc0ed828c814f 0xc4419684dc805f)) (q (w 0x3e407e847282fb 0x1376250812e865b 0x197607e80f911c5 0x3ec0c3852116c5) (w 0x18ca343c18d01ee 0xbb43f9861d1146 0x97c00b80110036 0x1a1c31f864d03be))))) (q (q (q (q (w 0x441dc8639120a 0x187236ec01b002e 0x9ec3d647b78ace 0x154400b80110036) (w 0x3e4359846f0d66 0x1eb635d852d01fa 0x4d434e8a8709b9 0x2f43f187ad01ba)) (q (w 0x6c31c88b70c9a 0xee429680170022 0x18fa06ec6dd0d76 0x5c008801b1186) (w 0x6c25087b689bb 0x1aca3d6c0170022 0x1a7a3d6c7ad092a 0x18e406e87ad0d0e))) (q (q (w 0x1aec00b80110036 0x1aba06ec4dd0dba 0xabc31344dd8e5e 0x4400d863f0a5e) (w 0x18e435d84dd002e 0x4400b80dd0d56 0x259c3bf44dd8036 0x14435b861c8c4f)) (q (w 0x2204354847d058a 0x4400b864d04be 0x1ade2ca85290036 0x137236ec25f1031) (w 0x37435586390d6e 0x6c00880170d0e 0x14ac24a828889bb 0x3f407c84dd0d66)))) (q (q (q (w 0x37600b86b901ba 0xcc400888a105ad 0x3dc24d844b088e 0x1aea26ec0fd0a3a) (w 0x97c26e85291702 0x147424d8447096e 0x3f407b80dd0d62 0x1ae4343864d0c72)) (q (w 0x37600d8011002e 0x25b431f827b0c41 0x4407d801b04e6 0x137607c8537002e) (w 0x11bc263890b0c41 0x137407c80fd0a6e 0x5c14444dd8d66 0x1aba144c0fd01f2))) (q (q (w 0x1aec31f827b07da 0x1aac14485310a72 0x44359863909ba 0x1aba1f6c01b002e) (w 0x85a26ec78107fa 0x99434f87b90a4e 0x3dc07d824f04be 0x5c00d80110c6a)) (q (w 0x170c16083188c43 0x1a431f8225035e 0x164c13982a10332 0x13cc2a784ef0aa6) (w 0x1a944ae856f0ae6 0x6c31d85310d6a 0x1a63598011002e 0x1a1e1b283bf0735)))))) (q (q (q (q (q (w 0x1a72191c3270645 0x1a9430b89a1092e 0x188415143278d6a 0x18fa35bc4790006) (w 0x3ec00d8275004e 0x9e07c80170022 0x1adc01383270551 0xd2c03486870646)) (q (w 0x18ec298847705b6 0x188435980fd01f2 0xc008801b002e 0x2e3a034c33308f2) (w 0x9cc13d863f055e 0x3e407d806909ba 0x6c31c83ed0d66 0x18fa034c0170022))) (q (q (w 0x14c429c86bb151e 0x188403482f308ee 0x3f407c86ab0006 0x5c00886b30c72) (w 0x1a61f684790036 0xeb2193c32b07e1 0xe543c083f50f36 0x4431a83b706d6)) (q (w 0x18ea23bc0170036 0x18d423b84dd8f2a 0x11de00b801b0022 0x25b431f827b09b9) (w 0x3ec31a847704e6 0x4400d863901f2 0xd441584477802e 0x2074180805d00b6)))) (q (q (q (w 0x1874162882b10a6 0x1ad41f084970632 0x14dc32e847705b6 0x5c00880690d66) (w 0x1abc1f684790036 0xac63d0840480d3 0x154435789c50cf9 0x5c008863900d2)) (q (w 0x1b4431f40698036 0x1aec485827304f6 0x1a4263846509a2 0x18e407c80fb07da) (w 0x1acc00b80110036 0xe2c1e8857280d3 0x3dc07d88fc87db 0x119647e869e880b))) (q (q (w 0x11de07e80f716c9 0x26cc44585790531 0x177c25d84cb0992 0xcac25b84770c66) (w 0x15443fa856d0d0e 0x188417186b50d4a 0x5c24080030c6a 0x1a7214cc0110036)) (q (w 0xc1402b816102e6 0x3dc0e384e9069e 0x88c3c4417381f2 0x181c167828b12ce) (w 0x9c1a285e50ca2 0x12dc25d81730542 0xc31082e30d6a 0x131c21382990c76))))) (q (q (q (q (w 0x12042ef87e5036e 0x9e008801b002e 0x178408184a50509 0xd0430b85c30c36) (w 0x13c42a988d70736 0x15b43a9843b0592 0xb040db802712d2 0x1a9421385df0fca)) (q (w 0xc31082e30d6a 0x1b6c22f40278902 0x154c19189ff15b6 0x15b42b9830109de) (w 0x11dc22584b7057a 0xa6401386b10a46 0x1ad435280fd01ee 0xc310863505c6))) (q (q (w 0x4400d80170902 0x6dc1a08ac8804f 0xc8c56d845f0736 0x13bc27885510aa6) (w 0x1ad4352856d0ae6 0x18ea081c48105c6 0x19a42bc82af0fb6 0x58402e863f0542)) (q (w 0x3ec24e861d026a 0xc0c01e802701f2 0x40c25b844d057a 0x148c07e80f70c42) (w 0xb8c00186350d62 0x37431c80690902 0x17600d80170022 0xe6c0b0c41b0d5d)))) (q (q (q (w 0x116c27784f50ade 0x12dc22682bd0602 0x3f407b86210206 0xc31a86b10a46) (w 0x4400d80170902 0x106c311417385c6 0x15bc1cd805f0d0e 0x127427784f50c3a)) (q (w 0x1a840b9805d08be 0xaf41808303064a 0x148c08184b7089a 0x1a9407e80f70d62) (w 0x18d431082e30d6a 0x1a401384810006 0x4400d863901ba 0x5842b7405d802e))) (q (q (w 0x40e24080030c42 0x11442a885530c89 0x12ec4d9864482c3 0x15bc2b681030d0e) (w 0x1ad435286a102c2 0xc31082e308a2 0x1f940db84270582 0x17b2081c4810bbe)) (q (w 0x10dc08685a50ea6 0x943758819010e 0x101432686250602 0xb8c0818305007a) (w 0xc31086b50c6a 0x177c3f281b70d4a 0x18e4034848100ba 0x37400b80110036))))))) (q (q (q (q (q (q (w 0xe7c1b3859c82c3 0x58456f8b090bb6 0xf4202864d0c4a 0x40c1828301004a) (w 0x1f9425181b702b6 0x17421784270bbe 0xc31a8621004e 0x1ad435282e30902)) (q (w 0x5c008801b0c72 0x37403484510a7a 0x30c3c381a8804b 0x9e1db836b0a76) (w 0x17615e843707d9 0x4fc00582eb0bf9 0x1a944bf83c100e6 0x27d2005c4270d6a))) (q (q (w 0x15bc2a985c313fe 0x43c4b4800b12ba 0x1fbc086808500ba 0x1a9431082c11032) (w 0x27ec21383b70d6a 0x9c31f81df08f6 0x44228863d0c6a 0x4431c801b002e)) (q (w 0x2e03480170036 0x18ec2a785330f21 0xe341e887f50ade 0xdac31087ef010a) (w 0x6c0088635076e 0x18d4013863f002e 0x148c00b801b0022 0x1a4228800b0d62)))) (q (q (q (w 0x6c31c863d0c6a 0x18d423280170022 0x4400d80f701f6 0x61c138400b802e) (w 0x1ab2013c6d7031a 0x1494319805d87de 0x1a7c0058027003e 0x9400d80170022)) (q (w 0x97c31c402781ba 0x1a600d80170022 0x1a43f780910cf9 0x443cb863f0016) (w 0x183a005c01b002e 0x5e0ef808b0126 0x374012800b004d 0x96045818e8017))) (q (q (w 0x9e04583630705 0x119a034c8630705 0x279a06ec0fd01ee 0x105c1d940fb87aa) (w 0xadc3cd83b281fb 0xe42081c3950572 0x149c1e883e913c6 0xd945ae839a821f)) (q (w 0x58629386d8827f 0x18f20b9c4f1073d 0x18f20c3c099013e 0x28c20c7c0b5017e) (w 0x19431e42858146 0x2443ee428b80c6 0x280c15242998fce 0x280c4f842a5884e))))) (q (q (q (q (w 0x200c45142af884e 0xe4626f8a4885d7 0xca1cfc2ef0ed1 0xd2c1684033806e) (w 0xdac39483af0796 0x9ac12143c18a6e 0x67c0cc82a88797 0x19e4562876287db)) (q (w 0xaa40ea8678880b 0x1016202869a889b 0xaa2190c32103d5 0x10ac3e1445b84ca) (w 0xee445b44658a3a 0x11de20782d088cf 0x10ac58a81a70f3d 0x128e1328a8e834f))) (q (q (w 0x198205bc0b7075d 0x1ee41c644a5958a 0x13761bb83d107d2 0x1eaa2f0c3b90699) (w 0x31639480cb018a 0x17f629488df1479 0x2152303c1e50eed 0x1474528460f85b6)) (q (w 0x188e1f088668c43 0x1ec1d683cf0a35 0x1fc28d407b80f2 0xe341c783cd0782) (w 0x14dc291836b00f6 0x14dc1cf407b8856 0xe3e25f87ae80ff 0xbd203dc00f00f5)))) (q (q (q (w 0x28721b8c371152e 0x10c2e7439f8a76 0x2e9c3d482f28783 0xee405e8730879b) (w 0xdac1d443cf8a5a 0x27f22e7c52d076a 0x247c223462592c6 0xb1c01483848c67)) (q (w 0xafc43e463b81de 0x1fe247807e8c7f 0x19361ff83510839 0x8ca32ec2f114f5) (w 0x198629d81f5018e 0xada334c5370759 0x173c54c89cf00f2 0x32e065865c8b9f))) (q (q (w 0xed446485cf0851 0x9ec548442986d6 0x164c289822e8b9f 0xcd4350465d8a6a) (w 0x9140d181be8cfb 0xd6c30983208347 0xb6016819d086e 0x276a0dfc4510c89)) (q (w 0x84a309c2f30696 0x23d2122c1ed048a 0x149403e82450102 0x1f4403c88f480fb) (w 0x1f428d8249049a 0x14940f6842b0a72 0x1c2c132868a80fb 0x53c51b81908103)))))) (q (q (q (q (q (w 0x1f400d85250856 0x7b403c8232848b 0x85a03cc539048a 0x149409084470356) (w 0x91403c842d0357 0x10ac29c801b00fa 0xdd447b401b83da 0x130418b82170322)) (q (w 0x48c22382f3006a 0x170a03cc525001a 0x1e415b407d87be 0x11b445f80f902a2) (w 0x7b4215853908de 0xd40d540798036 0x14940f6842b0242 0x54445c87088357))) (q (q (w 0x9160f6842b0a72 0x137c42385570e69 0x18f430e82b5088a 0x10ac12282bb0c6a) (w 0x16d403c801b0a4a 0x242c5b78886848b 0x1aac354832d05b6 0x131c12280f90632)) (q (w 0x14e4228842f00f2 0x149451b407983da 0xb444228018848b 0x8dc126851b06da) (w 0x7b423582f300a6 0x170412281910a4a 0x14e403c82890856 0x133c15a405389a6)))) (q (q (q (w 0x260454242378896 0x48c15c84d1080a 0x14c2398151046e 0x10ac29281ed0036) (w 0x14e29c80790512 0x54415b8123046d 0x1494215846f08da 0x14e403c82890036)) (q (w 0x2604472405380a6 0x10ac029801b046e 0x27a437840798a4a 0x1e407c818d133a) (w 0x7b4029836b0a36 0x1e629285390856 0x3e629c82f116cd 0xad416984d30025))) (q (q (w 0x15ec1fa810282a3 0xae428d85590a9e 0x54422581230626 0x131c0d581910abe) (w 0x11cc236832d029e 0x6c29281ed0a72 0x10ac02980f900f2 0x4c2af84f68207)) (q (w 0xadc091844b05a6 0x14940f685390356 0x10ac07c80790036 0x6e029810305de) (w 0x4407b80dd1539 0x14c07c80790036 0x4624785250856 0x111200dc0bf11d5))))) (q (q (q (q (w 0x202a029c52305a2 0x15f40d98341077e 0xcac49d82a10afe 0x97c3fa8551141e) (w 0x3760f987d480f3 0x7a2081c1d508b5 0xc942e1414f8a4e 0xaa415185730362)) (q (w 0x7f20a8ca5512ba 0xcac404418d8476 0x15443fa856d01e2 0xd042a8856f077e) (w 0x69a078c90b0f02 0x162c21041a78922 0x8a20d5c78b083e 0x8320f4c22707c6))) (q (q (w 0xc8c2d284ed0586 0x7f6265888b0bda 0x98c15081990ad9 0x79422a8240841b) (w 0x1bb420081fd072e 0x118c2548781124a 0x8de09d82e30436 0x191c3bf836503f9)) (q (w 0x4ec11b827f0af2 0x86c23184a905c6 0x12f4164830083fb 0x8de25486170672) (w 0xc8c27683251559 0xce40aa859e8483 0xd941b385c3046e 0x19244f683a10736)))) (q (q (q (w 0x17b41a285e915fa 0x1e040dc89ec82ab 0x93628f86bc846f 0x63a13fc52d08cd) (w 0x11440d3418f8186 0xa2629387c6834f 0x17ba15dc40f079d 0xdcc05b42c38186)) (q (w 0xbc62438852816f 0x632062c5370189 0x12a45a3418d894e 0xc66292834685e7) (w 0xbda0bec33102f9 0x1400b42f78a72 0x54649f8150802f 0xaf41bf822105c9))) (q (q (w 0x12dc3d7422184be 0x11bc0de877a865b 0x2c14a433189d2 0x13140de846e868f) (w 0x1a4a0dec5310a1e 0x67440c436d8902 0x1d6a1cbc2691702 0x15ba1cdc7590b6e)) (q (w 0x10ea1d0c553077e 0x256c0b243bf832a 0x6e419c82f2879f 0x1e044f6841d1116) (w 0x46c2ff833087c7 0x15a421585370246 0x48e292848f0f5e 0xcc619c833713d9))))))))) (q (q (q (q (q (q (q (q (w 0x145c0f980f50321 0x6d40dc846081eb 0xc1419083028673 0xbde0a582f68643) (w 0x17f2200c9fb0e01 0x2082210c59509a2 0xbe61af838105f2 0x7b404f809908a5)) (q (w 0x8260e38208885b 0x1f8222ac5031535 0x171457c446783da 0xd841b1830f1126) (w 0x122c183446b89f2 0x11b61ac82c500be 0xf5420f446f8e9a 0x8da27bc3fd08e7))) (q (q (w 0x4c422f423787fa 0x15661f088848263 0x2e122bcc51d15fd 0x126c2a1457b87c2) (w 0x165444045438a3a 0xfec4e5457f8a52 0xc3c25e8b748b17 0xfb45c045c58c92)) (q (w 0x13b40c6856e8bdf 0x148c2b445fd8aa2 0x1fd41938b808bff 0x3d628280f4864f) (w 0x14441ae8a1b0b25 0x18d633e830e8c3b 0x9940a8c1510845 0x6cc230463d87d2)))) (q (q (q (w 0x26ec20e4461835e 0x277c22f464587ca 0x13e41ae84f50452 0x191e13c85a286bb) (w 0x129637084a50d01 0x2daa340c4bf09d1 0x9ec09a84830c1e 0x16d40c782348c1f)) (q (w 0x4b609683ce8d0f 0x9ec09a89c90af9 0x10ac2478244879f 0x249413c86748d3b) (w 0x175c2e985b9012e 0xe722dcc0290222 0x104c36f4045808a 0x104e39584a4873b))) (q (q (w 0x23f2303c1e70c0d 0xd6c1c3467583da 0x1a8612b89428d3f 0x8b2352c26b1701) (w 0x1292023c049008e 0x674105414f829e 0xf8a354c2691702 0x9b412c84f70c8a)) (q (w 0x9661f485510fea 0x9b61f083e90d15 0x1f2a1f1c0030e79 0x1c1437c84910856) (w 0xee437b41c5838a 0xbda0e2c8cf038a 0x2c4c270812f01ea 0x3d621584910b82))))) (q (q (q (q (w 0x2132097c3bb014d 0x28f431084df08b2 0x129412f842b0922 0x12443da812f0022) (w 0x12e064804a825f 0x295a097c12f0389 0x3e44c081f506e6 0x1c3217bc4910856)) (q (w 0x158417b83739582 0xdc16b8189062a 0x137c42684471162 0x28f4263851d0c42) (w 0x10ac506871b0922 0x3d42bc40378022 0x131c1da837281eb 0x283438d8491147a))) (q (q (w 0x3d401b88cf0856 0x4bc248842b147a 0xee43e04037838a 0x4be169801281eb) (w 0x1a3a169c491131d 0x116639e82f78bce 0x71400884a505a6 0xe940254037806e)) (q (w 0x8bc11685170e3e 0x12643e0814b0a56 0x1bd402886f68097 0xd12028c8a10772) (w 0xf4417541c584c6 0x97c148422f88d2 0xa444c7873c8523 0xdc3ac86f9092a)))) (q (q (q (w 0x2bc42f042d38e1e 0x12c01783b0874b 0xe9420c80c90a02 0x1b2c0a586af092a) (w 0x1be2017c6f905a6 0x152c39e404b8762 0x2d3a064c0a50d1e 0x32429081ed0fd2)) (q (w 0x15440258657049e 0xbc2528a8b0ec6 0x229439e404b8df2 0x195c052824f0d1e) (w 0x1a3c52e873c8193 0x324321809d05a7 0x1484295806711d6 0x1d8c025870f03da))) (q (q (w 0x1be401784a51516 0x13442878b44805f 0x9fc37b404b941a 0x3245a884a48193) (w 0xe0437d84f906be 0xbc1f084950dde 0xdc37d86f5058a 0xe9612f822e8193)) (q (w 0x142064cacf0191 0x9fc45b86f705f2 0x1bd41f08129094a 0x114403a86ef1142) (w 0x1bec01784950a56 0x14606486bf006e 0x12ba03ac8490d05 0xdcc38d40c984be)))))) (q (q (q (q (q (w 0x129401b80a70192 0x131c5068051108e 0x12540178501147a 0x125445340c98a3e) (w 0x552064ca3b0192 0xb0a0aac5dd05ba 0x3d607a80c3023e 0x2b3c0538b7f0e1a)) (q (w 0x125401b852b0e22 0x3d208fc051005e 0x14401784950a56 0xb0e42584a481eb) (w 0xbc08f805103da 0x61e0c385f485f3 0x14ac0c3883f0949 0x14400d802f07c2))) (q (q (w 0x1484161401b81ea 0xbc2a8811f0036 0x2b3c053401b85f2 0x1a4200dc0510036) (w 0x2b3c0538b7f1092 0xbc00d83fd006e 0x2dfc3ab401b80a2 0x14456780f5014e)) (q (w 0x6c01b876d005e 0x213200dc0c90b2a 0x12440d3862109be 0xe043b682bd0856) (w 0xd7c3b183e1103a 0x1f345be402f8eae 0xbc38d83b9119e 0x14841a640378ec6)))) (q (q (q (w 0xbc24a827e80a3 0x18f2017c037094a 0x2b3c3a440378742 0x11541c6402f805e) (w 0xc7a064c51f0776 0xed41c440f587ee 0x1cf208fc51f06d6 0x97c45087f504da)) (q (w 0x16920c3c4990a56 0x38c0bd80ad0052 0x8a40768205040e 0x77c10d8463104a) (w 0xb0e545802e834f 0xff44554187830e 0x2c0c545802f05f3 0x61c252873d00a2))) (q (q (w 0x1c2c24c852b1142 0x14624c852b1142 0x15bc0c3c2650d1d 0x2a2c01785510612) (w 0xb0a18fc0510e1e 0xc7c028801b043e 0xb0c433866c8587 0xb0e18f805107c2)) (q (w 0x89c1128041002d 0x93c515401783be 0x2f42ac83ac869b 0x178428180510a56) (w 0x14618f82c30772 0x118c11386070455 0x9ec38742278436 0x151a161c01b005e))))) (q (q (q (q (w 0x9cc025431f8a42 0x134447404b8586 0x1654025404d809e 0x61c38782a30586) (w 0x122c22b404b8e1e 0x1c2c332842f1086 0x12c02886c1159e 0xee451080c4809f)) (q (w 0xd641f0821f0e1a 0xe3c0978a0d005e 0x13c388851d0856 0x199418a83110036) (w 0x12c0058acf0e16 0xbc1e289c2809f 0x1a12062c01b043e 0x2b3c385412f912e))) (q (q (w 0x1c34027804b018a 0xb0e4eb83a8818b 0xbbc1b9c2bb126d 0x13c29585150586) (w 0xdca161c0c50772 0x3141618a3d09a6 0x13e0258495009e 0xe42062c9170949)) (q (w 0x14ac31088a105ae 0xb0e0258a4f0922 0x295c12480d71525 0xdd426a819103de) (w 0x14ac09288b71142 0x293c248800b00a2 0x132092c3150096 0x295c2b085870b0a)))) (q (q (q (w 0x4840fc805306ea 0x86c09281890986 0x293c248842b0036 0xc5418880150096) (w 0x541d18464802b 0x86c29581c30586 0x10ac28e80510036 0x560258a4f0922)) (q (w 0x293c00a800d0385 0x86c295842b0922 0x5602580510036 0x19c41ac8ac30d21) (w 0x228c00ac04b002a 0x6c0ef80510d92 0xba026c04f04be 0x6c139827b0842))) (q (q (w 0x6e24a804f0096 0x22dc581846f0cd9 0x14ac24a804d094a 0x1b2400a842f0096) (w 0x2cdc017401580a2 0x6c00a804b1516 0x129200ac49504fe 0x13c00d801514de)) (q (w 0x2940198a9a802b 0x4cc360401b926a 0x1c34132868c805f 0x12e1a082b08067) (w 0x13634689d10e19 0x2a3a027c40f162d 0x2bc2b6405184be 0x9d4323405384d2))))))) (q (q (q (q (q (q (w 0x49627184a4815f 0x167c58884b90c35 0x154c043808d14e6 0x15bc3f7857309e2) (w 0x4ce0ef826b14e2 0x4cc2b783351169 0x43c252418984d6 0x70e21b8386821f)) (q (w 0x904456899909d9 0xffc1fc855107c2 0x9262f78b8283f3 0x12920d0c4170341) (w 0x165412642b1956e 0xc4612f88908587 0x1b1c1f088670cbd 0xc5c2068370862b))) (q (q (w 0x7c60f884a4862f 0x14642a48441145d 0x6c3ce838b0a16 0x81a00dc51f0192) (w 0xaa40d886310ae2 0x6541a140c98546 0x96c1f682a9141e 0x45608a84a4832b)) (q (w 0x1292108c2110949 0x8d42524215842a 0x84e10984a4846b 0x1292051c0a30949) (w 0x83c2524217842e 0x26604c84a4841f 0x129204ec09d0949 0x294252409f813e)))) (q (q (q (w 0x96e29084a4814b 0x12921a1c5270949 0x46425243718a4a 0x7b60f684a48233) (w 0x12920f7c1ef0949 0x484252411b8236 0xdce3ce84a48243 0x12921bac8610949)) (q (w 0x19c25243898b22 0xe2e48784a480cf 0x12921c6c8e50949 0x23ec252439190f2) (w 0xec647884a48747 0x12921dac8e10949 0x11d425243c594f2 0x10664ec84a4881f))) (q (q (w 0x1292210caa90949 0x298c25244418b56 0x49e09384a488ab 0x1292232c6f10949) (w 0x1ab425242ab8556 0x11be2da84a488d3 0x129223ac53f0949 0x1754252448b96ee)) (q (w 0x6ee0dd84a48923 0x1292186c30d0949 0xc6425243ab8756 0xa1614284a48633) (w 0x12920fdc1fb0949 0x584252427f84fe 0xa2614484a482c3 0x1292008c0110949))))) (q (q (q (q (w 0x48c2524245848a 0x119e23384a48247 0x1292216c42d0949 0x1a1c252405d80ba) (w 0x126633a84a4892b 0x1292257c69d0949 0xb34252431f863e 0x6e00d84a4859b)) (q (w 0x12963a380150e81 0x15442be804b0f01 0x24c21c820a8097 0x1a61f780688873) (w 0x1072099c3e90265 0x12b409983fb0312 0x86c23183e90ade 0x7bc28d413384d6))) (q (q (w 0xed422541898aba 0x71612a81c4895b 0x130e3bb85b10b49 0x242a1dfc199077d) (w 0x143410a44d39126 0x18943dd44d589fa 0x138627c83630452 0x1e9a271c0850429)) (q (w 0x11aa27bc2c51306 0x11ae1c183870652 0x15bc507832b0979 0x271c0d544bd84be) (w 0x15bc1f4868c8357 0x85227ec25f0aa2 0xb1416640d781ae 0x136026874a8a03)))) (q (q (q (w 0xe663aa825b0731 0xbb63aa8b0305d9 0x2064185c0af0615 0x1d3228cc093002e) (w 0x97c17687f3087a 0x1d2c02687570732 0x5a176c7550e1a 0x22bc336401784f6)) (q (w 0x934275873a8733 0xbb436480150e9e 0x1bda28dc7550b2a 0x1b243a6851b0cce) (w 0x1d2c27e875704be 0x884515451b85da 0x8861f0831104be 0x1efc24d85491606))) (q (q (w 0x146c28e874b09fa 0x3fc27144fd8eaa 0x6a271c7a7109e 0xf843dc873b1606) (w 0xbb43a583d107d2 0x165418f401b8eaa 0x1d34503873a863f 0x1d5c2ca87f3024a)) (q (w 0x7b437b81350ff2 0x1b2427e801b03ba 0x1d5400a874f05da 0x138c39d451b8066) (w 0x16543f981250e9a 0x121427e801b04b6 0x543a782ed0d92 0x1fd2092c51b0eaa)))))) (q (q (q (q (q (w 0x1d5c01984fd0036 0x209200dc70d024a 0xaa2092c1b70372 0xa2c08d80330412) (w 0xcc1cc41b98556 0xce38681b90d92 0x8ac02181e70161 0x4d424189570ff2)) (q (w 0x9ec2f482f30b7e 0x107c1fd80368087 0x1b24365802f0cfe 0x13040908448806f) (w 0x82628489b08373 0xda10cc2190891 0xde1f486c10d86 0xa8a12cc3fd04b1))) (q (q (w 0xdc33f42498492 0x281201bc3950d96 0x1e54364428b838a 0x11ca155c6d3006e) (w 0x4942be42ed87f2 0xaac44b867e824b 0x1e5436942ab8d96 0xedc26e802f0fea)) (q (w 0xdac36582ab0686 0x2122017c0370d92 0x154c211863d066e 0x11c201bc3e90ade) (w 0xcdc2e2425184a2 0x1b2c01783148557 0xc56265890a805f 0xe4a239cb830bda)))) (q (q (q (w 0x1462020c8250082 0x97c18881df14e2 0x138e2798a7089bb 0x94a196c2bd0659) (w 0x85a129c2a7106e 0xdec43144fd9052 0xdec4bf838086f7 0xc1c19a82f086f7)) (q (w 0xfbc2f3846885e3 0x142624685b0866b 0x86c23184c30bd9 0x146e0208b048a33) (w 0xe4c2ed82790dc9 0x77c003806d03d2 0x88c1b388d6800f 0x7a610d84630802))) (q (q (w 0x100613c82750a31 0x4920d0c5330341 0x100c19f41258502 0xba19fc3310992) (w 0xdfc238430d861a 0x171a28cc25512ba 0xc1c1808021007e 0xfe1f0886c8043)) (q (w 0x1fc2183c27b00f1 0x1a3434d8189074e 0xa041cb86cc8313 0x14861f086f4874f) (w 0x268a292c53d0035 0xc3c12481c51296 0x15441ab82ed0c2e 0x5e60bc802e8493))))) (q (q (q (q (w 0x121c01783c50eb1 0x46c01742ed891a 0x2640f882148237 0x1db440e8748878b) (w 0x9b4293c7f510c6 0x14fe06183b08a57 0x1db2219c433005d 0x2372156c759055a)) (q (w 0x1d1a198c4030662 0x120c0014403814e 0x1df431680028a97 0x18e031802e8aa7) (w 0x15ca250c4a1005d 0xba2acc26b07d2 0x2acc387417582ea 0x30c1d1455d83be))) (q (q (w 0x13e20a804e8747 0x15863b8834105e5 0x1042b8c0290e4d 0xb7419843938726) (w 0xad600582b485bb 0xf84515824f09f9 0x14cc05e80fc8663 0xc5e299831681fb)) (q (w 0x12b2258c4a70961 0x97c0fd44ad86e2 0x12a6254880a83f7 0x1872253c4a7132d) (w 0x154407945798a16 0xbc624382f081e7 0x7f2174c2e9067d 0x143dd41fd8902)))) (q (q (q (w 0x86c2188738867f 0x76e0ed802e8863 0xba08ac115005d 0x1274017449f893e) (w 0x124e249802e893b 0xba24bc497005d 0x19401741d983b2 0x46608c802e80cb)) (q (w 0xba0a1c143005d 0x51c0174145828a 0x5360a6802e828f 0xba0a5c14b005d) (w 0x4740174117822e 0x5b60b6802e823b 0xba0a4c149005d 0x5bc017417182e2))) (q (q (w 0xbe0bb802e82df 0x112a0a9c15b02a5 0x10120adc3710236 0xfcc0b041778a6a) (w 0xae407f82b50dba 0x18e407b831b0626 0x194c562801e81ef 0x4140f1401f8c86)) (q (w 0x7060e0815282c3 0x820f1c1ed0509 0x1cc1328095148a 0x213c40e8a2b0212) (w 0xf8416287a71196 0xec19f402193f2 0x28ac101884e80e7 0x42616283e10f4e)))))))) (q (q (q (q (q (q (q (w 0x14a418f4285890e 0x52c24b899e856b 0xc4e2948ab88573 0x108c19b83a102a1) (w 0x3ec276840a82a3 0xc6e0a8841e81f7 0xc7e0328661003d 0x85a19fc53b1519)) (q (w 0x52400f42178686 0x112e00a87128743 0x26f41bc837d0b41 0x76c0bc4379820e) (w 0x76c0ec819086fb 0x16161f082e48afb 0x7400c8013003d 0x7617188d28027))) (q (q (w 0x8cc13985170b01 0x52c30480a9045a 0xa408845818a72 0x95c0f087b1040e) (w 0x1d12088c5d10bca 0x14ec1b58a4b1512 0x2e4059801e8b0f 0x2e624483a48167)) (q (w 0x151a2c8c14b067d 0x22e411685050b06 0xe7c1d782f502ae 0x2a2429480150186) (w 0xbd6061858682af 0xe7e24f85291199 0x12621d7c0b508a5 0x128450f44538232)))) (q (q (q (w 0x160e5118a4a8a8f 0x124c215811d099d 0xbc0f9857c899f 0xb541c64587867e) (w 0x127e24f87b485ab 0x167e04f8119041d 0xc7a2c1c36b0b05 0xd0c033431f8296)) (q (w 0x7c408d82148b4b 0x23fa207c343081e 0x2d40fa82330256 0x14bc03180650c86) (w 0x16ae00a875b08fa 0x36a2d8c4a102e9 0x24041af80a909ae 0x1d642d580150eb6))) (q (q (w 0x12844c7449f893e 0x28a24fc49f0e7a 0x135226bc0850fde 0x3c006898114de) (w 0x9ec26b82d9142e 0x142c286876303f6 0x1c3c25088a1143e 0x147c1bb849f0df2)) (q (w 0x1d8c251868e801f 0x127c37c800f073e 0xb4c3b1400f8e1e 0x96c38785490a52) (w 0xd7c11f800f0942 0x5d2007c00f0e7a 0x1d6a0acc17902b2 0xeec39e80150306))))) (q (q (q (q (w 0x3740174183801e 0x64206ec22d0466 0xa540f9822d0286 0x12841be423f8e72) (w 0xe7e169870e852b 0xe7a0a1c1430aed 0x1d621cfc00f0776 0x543ad87f30fca)) (q (w 0xe7e095839f0ec6 0xf1400f80630b61 0x1cf21cfc39f04b6 0xe7c00783bb0596) (w 0xe7e51487588597 0x8b4146849f822e 0x543ad86af0df2 0x46c1cf44d581fe))) (q (q (w 0x1cf400a875b0aba 0xb2c07f800f0776 0x135424f814289af 0xb2c07f84d70df2) (w 0x1cf400a875b0d5e 0x60e0c1800f0776 0x1d6c07f811d073d 0x3c1dd873d002a)) (q (w 0x50c0ba400f8306 0x19435784a1052a 0x5620a1c00f0306 0x19400781430942) (w 0x3600a8183001a 0xb0c39e830915ad 0x3c56c86f8801f 0x3e00680150eb6)))) (q (q (q (w 0x3e00787f30eb1 0x2fe05f80b5003d 0xb4c29786af029d 0x50e00787630e1e) (w 0x50c37c85cf0cdd 0x3c3b1800d0e1e 0x542b3875a8287 0x126c40a8446829f)) (q (w 0x50c21284ef0a3a 0x2a5439e41838e1e 0x1be40c1849b131e 0x3c3b18143029e) (w 0x1d6407f870f001a 0x340a188a3040a 0xa5612f870e8307 0x1cf20c1c1430306))) (q (q (w 0x1be424d898f011e 0x1c3c0078763029e 0x1e32047c00d0286 0x14bc00a875b0176) (w 0x1d8c0a1814f0df2 0x774387800d001e 0x3e0c1808f0eb2 0x2e6410381610415)) (q (w 0xb8c242875d0e4a 0x3c00680150eb6 0x360a1870f04be 0x268457b845b07e1) (w 0x90430b897d08e6 0xc2a882e31236 0x1d843ae872505d2 0x46c24c400f801a)))))) (q (q (q (q (q (w 0x1d64253819909ca 0x15f4526408f8e4a 0x222c01e8239060a 0x177c34b8293098e) (w 0xf617185510fca 0x9945c084b7011e 0x15d42cb873d0d5e 0x246c18785e30436)) (q (w 0x3c171824105d2 0x1d84001875d0e4a 0xf4253408f801a 0xfc42768af7096e) (w 0x90418785e3011e 0x1abc10d82e31236 0x165c17480030aa2 0x1d843ae87250aea))) (q (q (w 0x7f2007c00f001a 0x1be413d8771041a 0x343b08551001e 0x343b084810e1e) (w 0xf608d8126801f 0x52c3928b5700f1 0x7b45b0408f8eb6 0x3c3ad814b0a72)) (q (w 0x49c047870e824f 0x2d43ff408f801e 0x49e0318065003e 0x1a3c38781030cdd) (w 0x3c2047c08f0207 0x1c3c0c3814384f6 0x1be4007875d0e4a 0x187c001400f811e)))) (q (q (q (w 0x78c109873d06e2 0x23e006876103da 0x1be413c89e50d1d 0x101c39e408f811e) (w 0x17e20a7c0850146 0x1be20b0c00f0436 0x23c12781611542 0x125c017408f829e)) (q (w 0x73433741618296 0x12340b4418389ca 0x1c3c0c1808e830f 0x60e2f28716811f) (w 0x1e220ccc25708e1 0x28020e6c65d07ea 0x1f943bf81110682 0x23c007875d11da))) (q (q (w 0x44415c875a8223 0x1d8c29a851703da 0xf43ac4213801e 0x1d6c32787e50222) (w 0x84c119814b0292 0x1d84001873d0a6a 0x1d8c11f8193001a 0x158a088c6af001e)) (q (w 0x84e24b84d10296 0x2a400787a50ec5 0x4ac45e81108473 0x84c3ad82e30472) (w 0x44600787630152 0x4ac0a5801d0eb5 0x1794191895c803b 0xd1c32581930bf6))))) (q (q (q (q (w 0xd941a081cd059e 0x1fb446b8789098e 0x1941d741cd85c6 0x584109883b089e) (w 0x7343ad849709a2 0x1abc3928111003a 0x14d4387808f0eba 0x182a00ec00f0ec6)) (q (w 0x49c017408f8296 0x14d400e8479011e 0x3c3b1800d0ec2 0x1b740a782ec803b) (w 0x18c03280ff003e 0x343b0802f02e2 0x7437c84790e1e 0xb409f81be811f))) (q (q (w 0x15c18283030cfa 0xb617180ff02de 0x1a3c4f2821d03d1 0x26dc4b282c90976) (w 0x109c3f282c1005a 0x127424b87590eb6 0x1be4007875d0e4a 0x23c001870f003a)) (q (w 0x20a016c00d0ec2 0xa2408a80d5048e 0x1b741b7840f03e2 0x19407f864f003e) (w 0xb4017817100c6 0x1d8404780030e7a 0x7437c870f001a 0xbb41a183e2805b)))) (q (q (q (w 0x1940b6801f078a 0x53c006876100c6 0x1d643f2875a8107 0x1102047c49d092e) (w 0x262407b80e906de 0xef43f2875b029a 0x46c3ac811915de 0x104c357811502fe)) (q (w 0x3fc36e814f0256 0x1d8c387800d072a 0x46457780db001e 0x5e407f86dd029e) (w 0x116c34740d58e1e 0x2b458881d301d3 0x97c0ef8889034e 0x1c9406a80830cde))) (q (q (w 0x1c3c09580ed0eba 0x1be4016812b011e 0x3a4387401d803a 0x76081801d038e) (w 0x73c4d0817b1399 0x4ac09a8286805b 0x23e19584b08107 0xc4a06ac0dd02e9)) (q (w 0x9f418a40dd8942 0x12ec086843a81d3 0x64408a817881db 0x44a024c1450092) (w 0x21aa07bc497028e 0x46c2244103826a 0x1240b84111893a 0x45c26085fe8093))))))) (q (q (q (q (q (w 0x18c032801e8227 0x19a0a2c1f5024f 0xe820a6c0b50132 0x534033848b013e) (w 0x33c233409f8a6a 0x1ecc38540cf8292 0x53e00e874a829b 0x5b637a80030ded)) (q (w 0x5be09483e109b9 0x14442838a110751 0x69e299858d0b1e 0x1412f83e10635) (w 0x198c1868690839b 0x9941f088670a02 0xf8420f8151049e 0x27a0e9c005039a))) (q (q (w 0x27e1b8803d01a2 0x183404f84790441 0x1a4a04fc1d30c0a 0xd1413c82a70272) (w 0x99423a80050b8a 0x257449f833702a2 0xf7c52a8423083e 0x27c00281cd07c2)) (q (w 0x83c15e834c813f 0x34624e811b095a 0x73625b82bd0221 0xe1a0e9c4690e99) (w 0x344042803f039a 0x11e430283e10442 0x137c4a3409f813e 0x6e428781a102fe)))) (q (q (q (w 0x127420b815b0222 0x9b4040831a81a3 0x27e04f80818e3a 0xf8421183590cc9) (w 0x1a3a04fc09f0e16 0x34202ec75900ba 0x9941f78873057a 0xbdc02e86af0d1e)) (q (w 0x1204001874b0e1e 0x27e04f873d0eb6 0x1c2a068c2210ec9 0x12e417240818102) (w 0x1b740ca85b88223 0x4541be415b8316 0xaf428b84fc832b 0x12dc1b88449088e))) (q (q (w 0x21cc15e82188343 0x5620f4c3ef039b 0x68202ac17500aa 0x145407e41a1849e) (w 0x426084871081fb 0x3f626c82ef01f9 0x52c061831f01a9 0x3e6249842b01f2)) (q (w 0x125c2f382210d1d 0x113c19f41f5813e 0x148443942138296 0x21c210cc6f910b6) (w 0x1d64162848706f6 0x1b740c5897502de 0x8620b7c25f03be 0x7d412f816f0426))))) (q (q (q (w 0xe5404f849709a2 0x45c260856883eb 0x25844a384ff098a 0x227c0ef822504e6) (w 0x10ac4ce80f70256 0x1344298800b0aea 0xa143884213813e 0x7d60fa870f0426)) (q (w 0x582109c4970441 0x2d414781270afa 0x52c22785630e66 0x86405ac4d1092e) (w 0x97c04f800b0426 0x1c4538830a82c3 0xd7c53984870056 0x1b7404580930006))) (q (q (w 0xc440b7821b03be 0xf841098161000a 0x7d404f825f029e 0x29c42d485c48057) (w 0x221c16382bf0156 0xccc0ef806b0702 0x26741e682db113e 0x1c1c2438711174e)) (q (w 0xf84386835f0e2a 0x7d4015870f029a 0x7b42c8402b813e 0x46c1b8885080d7) (w 0x7bc10a40718856 0xdc407b80350322 0x2c21584af0236 0x161892e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(3,2150187977402165231815292388286483),(4,8781713156154913759408),(5,163),(6,16710893655),(7,8523612247),(8,127008962437172),(9,14631420108),(10,2040039),(11,38386567995586860485615637),(12,119860593524871),(13,14362280022),(14,786519),(15,9798992004),(16,2150192940044204420497530541211689),(18,14647097636781151133702),(19,50583239565331),(21,9408794307239032037416),(22,122105418783585388707782694),(23,1044931881714384936),(24,118760477474949),(25,125908443381812),(26,73753035317191154599231637),(27,436885452101222429),(30,1031424929914322984),(31,59380138156052),(32,34088551882759),(33,1416262035217472893586792406134290453312667689),(34,232759024621528839717965176836),(35,104465886683271),(36,574460399773021121163970379816),(37,314468810054886610900305330238),(38,14362337366),(39,122609976574048),(40,69823350890549),(41,67073766473773),(42,70126183936238790938525736),(46,1026887241937100852),(48,31435871731116694447652880),(49,9195020328),(50,9195003944),(51,9076897063189559279668),(52,46733270949908),(53,1040449723703918632),(55,85232664866591971570057243),(56,70126220964785443853205544),(57,387322213545615364),(58,100062068457526),(60,4685932398172464201781),(61,571997517233665424539738456211),(62,2150175605558665667850484832387116),(63,127008962699471),(64,14227873876),(65,9408870854686788624423),(71,4021840619162602684460),(76,10000425012),(78,117107988783156),(79,1148544363044741160),(81,14295408692),(82,117107988668468),(83,136903426236500),(87,14352044306644888641580),(89,1237124),(90,1148544910854733864),(91,1108004270018969747),(92,65289853117156460314665001),(95,12282159236),(98,56823350899569048402034740),(100,2150158270771006118245676798615572),(101,1040450275608510599),(103,968374534258720808),(104,574473695226630493062243557429),(105,9683608126280175607506750499066012999159835328535),(106,74357498019799896817729576),(107,1098997618036736052),(110,140204444647464),(111,55531176370240),(112,103915392819347),(113,454899300049502253),(114,81919790997589),(115,418870503634346005),(116,69825901109295),(118,468429893160837165),(119,10773348927599370608644),(120,38387305941911552959955004),(121,69823350931503),(122,53332421566486),(123,1108012517094187048),(124,9076838541687533264936),(125,2190762709802665327811794007851074),(126,1148545463832207567),(129,4058752127206357917737),(132,8412183725304820793397),(135,64383048409769162318782516),(136,454914145067212853),(137,1040457422299570216),(138,95118829191208),(139,125905692565544),(140,90718635196456),(141,125905154768936),(142,125905155432488),(143,1121517267924459716),(144,125905692565556),(145,589330793846625478553500041268),(146,572024226576769071),(147,9799016488),(148,454916894383153205),(150,3837170492802037260324),(151,69825498447925),(152,3837386691973973663785),(153,3579060193707361107997),(156,468430989786751023),(157,468430991934283783),(158,262460819745340580137078677510),(159,59379735519302),(160,1148555359436914863),(161,38387305941911552959938615),(162,100617327550504),(163,127005338427432),(164,100616522227752),(165,127005875298344),(166,963886876610854976),(167,1753184),(168,3579096242846217805884),(169,819750800901324841),(170,95043827631324189813554128524101309984235792097460268),(171,631424684744585930860884582550),(172,70126183859667699789512744),(173,2150183032292170063380172121636892),(176,9076838541687330865192),(182,7896161326732369788982),(184,1044931881714614312),(185,67625804152854),(186,1044926384022028328),(187,16577388670),(188,1044931881580167208),(189,14905446628856175190060),(190,76775349870719781284741294),(191,140200551743650),(192,35737148137501),(193,38085074315869460088864812),(195,544961945942671368),(196,40878710367657224450671131375012577308),(197,35737819324436),(198,32945590051500394952376348),(199,100615448461398),(200,102266259734690),(202,1044930230432989224),(203,6174416941),(204,3959857172),(208,574473395282612384192801513524),(209,105016045478050),(210,1153058410315186389),(211,77380661330763833635692734),(212,122060220833975),(213,8214690358289018238736293387681836),(220,1044961020786090036),(221,9408839381174766108724),(222,631425288912419899384035377314),(223,311992023466418580665611681858),(224,860287595594170409),(225,4021845122214286106644),(226,1842030526073380910),(230,8560320664682027982908),(232,1143983581094977621),(233,68916667469483548865110068),(235,463918595878346759),(236,11879702568),(237,11879686184),(241,117110606323764),(244,8560320664681558016029),(245,11953940565911115702276),(246,12282388532),(247,12550823988),(248,12013690932),(251,75566940623001156505264275),(252,2576128494387851740156076342427714),(253,1098976171250950205),(254,38387859384786503334289452),(256,140204444147890),(260,1148548762098712766),(262,67074571878445),(263,103365100077108),(264,1098981675118133300),(266,1098976176620339252),(267,7859159749997756579892),(271,572010484829167671),(272,8560320627847918526517),(275,32038821863774984626946052),(278,104465886920854),(279,65289853040595266313822249),(282,1107989974219931700),(283,69825498636335),(286,33539064520742),(287,9408663730892552978472),(288,69825968316486),(289,50581561843748),(290,1044961022799355956),(292,38387305919400151960002577),(294,140754200207543),(296,35738087759892),(297,1000293939048362538285947871261),(300,572010484829011997),(301,16712114228),(304,53332421566493),(307,2150098844208105591414070947512326),(310,14227873885),(319,136904768675892),(321,70126220757660545743331415),(324,117110606028852),(325,15089914069592129773585),(326,105015642783906),(328,454910295971110953),(330,6442950709),(332,382843356084346909),(333,468412297619251205),(335,292768064666411025),(338,3837386693622905667631),(341,8275485591804860788178994969722924),(342,9371972910221762420821),(343,468430992873889839),(344,140754200223796),(345,69825498636373),(346,140204444418100),(347,896305396087570564),(349,16711901399),(352,57181383442509),(358,3837377684225969913908),(359,1648386740299874350),(360,1031444175731146949),(362,1031442526463107124),(363,116561924366468),(364,73752887684684622807072900),(366,604181237950323956726469681231),(370,59379802447925),(372,69825901289551),(373,454914143926263849),(376,4464566976134622248968),(377,4095636594410358423596),(378,8486475169637701501111),(379,6443147317),(380,954832946501181524),(387,4685932398172464144437),(388,6443212885),(390,1031427681042202664),(391,15053020595190753755202),(392,50581897388052),(393,140204444647656),(395,1148544363515281623),(396,77078171616918099740000308),(398,118779396995075568186834948),(399,8523364136588206456872),(400,97926828761958441661038596),(401,57180846399558),(403,2576128491969631107489201522180124),(406,1099005318040232005),(407,9002984002601856114836),(408,73751042776026291164971060),(410,66527232172061),(412,468430990793498671),(413,9076622340863510437982),(417,16443416628),(418,1842030525603495980),(425,53332622827537),(427,6510190609),(429,1639370194458026028),(430,609133602643964089856338354214),(436,6107603004),(438,126451958226972),(440,16443547700),(441,990910679573217332),(442,1098981675453677620),(444,36573806527532013881565225),(452,1121499673590530100),(453,17114259508),(454,118211795779636),(455,1099005318041018564),(456,1098976177224319028),(457,25389729855899471700000789),(459,69822679785517),(460,963817603619848233),(461,8486529147402556186665),(462,9408956492909435781240),(465,9408807852128613974068),(466,65289853040595266649366569),(467,14905541226988338339893),(469,9113736533434378256436),(472,1107986125392363572),(474,124805576818740),(479,468429893160804397),(480,2619671861042086060036),(481,571992890495377430),(482,134151425646644),(483,3136266277794537988117),(485,50581091942429),(486,1148544913942167758),(487,4685968447310448222249),(489,69825498669141),(491,25389656068923176257732614),(492,262471398990104467996261335084),(495,6510256205),(499,6510190621),(502,7315398701),(512,17614380475700162807815945291407966212),(513,116560514449492),(514,2080894),(517,311992929939422362203222278210),(520,6241820736),(521,140204578078772),(524,140202162446388),(528,118207835955252),(532,9187478468785342161058),(534,9076694401207132921908),(536,1148518522240204950),(537,1121531562515169320),(538,1143983580289343509),(540,46733271146501),(542,55531847458876),(543,38085074315869460290175015),(548,1062977070777794724),(549,16710942784),(550,1143983578947223593),(553,959367334869762088),(554,959351393092788276),(555,468427692124217361),(556,14227865653),(560,468430990793383983),(561,1491011),(562,120960709206068),(565,172881555277442533867509609379641036210196),(566,454916894382956561),(567,125906363392052),(570,544991086759288884),(571,8449613206687674122437),(584,69273527959604),(585,128108608659496),(586,9076829513045653504052),(587,15638257704),(588,117110270623796),(590,15638241320),(592,16712015912),(593,69823350890525),(594,116556286443604),(595,32946918338680239438708780),(596,33551455035463848864268334),(597,66527634972742),(599,127008962355252),(600,4021840609816753848364),(601,136904834859108),(602,50583239294981),(606,13429779179795036676140),(609,551275048792398485342395976227019240390660),(610,1148555905367113890),(614,136901949841586),(615,1040457422299242536),(617,2576138398512259912545276376047660),(621,9408884439714383716527),(624,17282053276055325211179734345282011140),(625,67626139557933),(627,972894627433259077),(629,463926292661051433),(630,8523710556),(635,468429892288487460),(644,544961945942671367),(652,382843905840209973),(653,16948995738812707946740435164724346884),(656,954863183070994486),(658,16711860310),(659,1144039663905505340),(661,1144039663905546300),(671,1108003718115483700),(672,6752080354657738432599),(673,140204444524760),(674,126451958227008),(675,140204444418088),(677,544992185599828009),(678,454892702778236933),(681,9372063008604333727829),(683,66526292647977),(684,59380137893917),(687,74357940935341591244529842),(688,2576168107864461350941290377101356),(691,4685936901221664596009),(696,3099219652964123844614),(700,9408911450314413629510),(701,53332153114692),(702,102266460979240),(703,17114800341),(704,8523219990610918957096),(705,74357424381469331945603206),(706,486442091774746677),(707,70125630461850189386809384),(709,6510272591),(716,1751936540138848260),(717,53332622876701),(718,1769950938648330244),(719,103363018915880),(720,414377898519330836),(721,1751958533056086060),(722,9076757451601110794292),(723,29140413947945),(724,1842008532686258180),(726,74355690090252534024732725),(727,414377898989232148),(731,463926291520200745),(733,3350805),(737,262470492037476332793191841836),(740,4464575966839121977352),(741,3318043),(742,13429680096205456506924),(745,3252517),(748,3350821),(751,60480052568151),(755,5704687645),(756,1783483730447679532),(757,752158319288500311),(758,1819512527466643500),(760,32038895664264827462058000),(761,860244157368016937),(763,819701865049923605),(764,69275675443252),(765,14499618272979467206722),(766,38386789261939053112442908),(767,1062976521022120100),(769,9371981942711529709673),(774,1035927977974374454),(775,4503229787092090940668270696914985),(776,3252549),(777,77078245480472634096861318),(779,14942340130748496445506),(780,14942268070955837972498),(781,14610298737421724516418),(785,6510256145),(787,3837386691975114801231),(788,3318111),(789,549710667369995814319500083332),(791,69823350825001),(793,4949492321115697447272464794386473),(794,8275485593014081778220100504617026),(795,262471398731841019023376564228),(797,88255274563533723457126437),(799,53332018872397),(802,67076719624269),(806,69825498677327),(807,117107988676704),(810,122406174444905658178486278),(813,15089819494550180372486),(816,118209782268051),(819,454896551404675113),(820,8523395679932775022742),(821,1144030860094898229),(829,53332153114644),(832,8781695140107338227888),(836,100615448461376),(843,67076987822125),(847,110016271425549869557055508),(848,6174498869),(849,463922444504588329),(850,69826236555293),(851,56631157809239),(852,69822545502228),(866,2150098844208105591415719610859524),(871,131398552559703),(874,123314344747336098625716290),(878,35737819324452),(881,97926828761958442332684358),(883,876630),(884,144297005566904261862805316873531551170626),(889,1116993323036344440),(913,571992890830880815),(918,136904567349431),(919,4685936918815998222391),(923,4362444841),(943,544994385696464934),(951,3837138962656239099909),(955,2150098843603716459575852614696964),(959,56631157776466),(960,8523595838),(961,51682885672982),(962,59379802611780),(964,56631157776406),(967,794701),(969,9408839395470833500310),(970,17114521813),(972,4649056922774018572317),(977,136904768676053),(979,468429892758446116),(980,140203236565127),(984,3959857188),(986,1121523865933775031),(990,30240126828564),(994,1153058410180837559),(996,116556756164692),(998,1144039658134085701),(1004,972895729294057607),(1007,9371382886442767794240),(1010,56631627538470),(1011,382841706011574301),(1013,67076719288349),(1015,32989040254996),(1016,1148553160883421371),(1017,17114800357),(1018,8523579452),(1020,571992890495352870),(1021,1026871298280276032),(1022,69825162911797),(1024,29140413874205),(1027,572010484829143110),(1030,38387195238940657437827113),(1031,35737685065757),(1036,32989040255012),(1038,55531511914578),(1040,572010484829167686),(1042,34088551882790),(1045,57181383336013),(1049,54431530385428),(1054,572024229798355023),(1056,454910295165706260),(1057,125350030385216),(1060,6510329885),(1061,572010484694786101),(1070,67075914219597),(1071,1144039658134380649),(1073,6174695484),(1074,16845209692),(1075,6510313489),(1079,7248511027),(1081,50583239688252),(1082,382843355278901268),(1090,14966071388),(1092,30240126844950),(1093,314470321470415540720478142508),(1096,50581561843732),(1098,572010484829044787),(1099,69825498357789),(1101,6510329873),(1105,454896551270432809),(1110,67076719550524),(1111,35738154770449),(1113,4295467061),(1117,6752310062980900307046),(1120,17614238573116594006839822205619388460),(1125,6778740821),(1130,1035945576267300947),(1131,56630687973398),(1142,495453140528324646),(1157,8523726910),(1158,100059920703542),(1162,486445941139406884),(1165,69825901322327),(1166,2150190453584585897409895756611588),(1168,4058752127208773836841),(1169,463926292258414633),(1173,53332421550148),(1174,69825498669085),(1177,3837386691973973729321),(1182,38085074315869460290191404),(1183,876636),(1188,1117010915222388856),(1195,3837386676580274069545),(1198,6174548027),(1199,4501496501875354517541),(1200,122609975935040),(1201,468430992672219143),(1207,968378385771675814),(1209,69825297129531),(1210,876597),(1213,69827176439887),(1214,8523358267),(1220,1148555359436914878),(1221,972895730300797023),(1222,572024229395554366),(1223,136904768659639),(1230,140203236565158),(1236,38085074311363111413989420),(1239,4362559543),(1247,69825297129527),(1250,67076719386653),(1251,122408425186410819356295234),(1253,6510329935),(1255,1121518367436087446),(1259,122609976574016),(1270,8523726942),(1275,468430992672825423),(1276,6778691661),(1277,463906499438460975),(1283,55531511914556),(1284,67076383744045),(1285,5172623582532897584992720542728230),(1287,67077457584181),(1295,140204444549336),(1298,74357424381469327717720198),(1301,53332018757692),(1305,468430992404308006),(1311,136901480038575),(1313,572013784035156053),(1315,56631157776469),(1317,9076770979996407218326),(1322,6174548013),(1325,463901001544704022),(1327,6510256195),(1330,2597141),(1332,12752183462),(1336,50581092057133),(1344,12818325564),(1345,14832099388),(1348,9076770979996205965462),(1351,69823350931511),(1352,35738288988177),(1361,572010484829003831),(1362,30240126771220),(1370,69827176308815),(1375,631423777755100336306609701014),(1376,69826371133527),(1378,6509797393),(1384,53332018872340),(1387,55531511930965),(1388,463926292795285545),(1396,14315123789751604518916),(1397,572013784035155990),(1401,3837377684775725506565),(1403,67076383842349),(1404,10256777048639016419346),(1406,2576128491667288936085707345477676),(1408,119311306784854),(1409,136903760986196),(1413,468430992672366599),(1416,2028404386586195586886435954900998),(1420,468400752277233669),(1426,7248289851),(1431,414377898989232157),(1435,69825498636350),(1441,3837386668332997222408),(1444,116561924366485),(1449,454899300183744553),(1452,3837242560841032974372),(1460,292763116192997381),(1461,38387232159441056772317225),(1472,8523710524),(1473,14905541226988472623148),(1475,8052374130474456311964522525278231),(1476,56631157776435),(1481,414377900465774601),(1484,292763115857453076),(1485,554003234286264358),(1487,243207025469734916),(1488,468422194566078471),(1491,140203236565190),(1500,382836208453361669),(1503,50582702825532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be40b084750df5 0x27c015853100d6 0x1c6249807080d7 0x14c407b850f0281) (w 0x83c12781508283 0x19431580d9083e 0x64408a81950092 0x3f43f881410afa)) (q (w 0x86c23180bd082e 0x14c426883e1092e 0x1c423a87108093 0xac005804907c2) (w 0x622024c09f00d6 0x1c407b819107de 0x10ac5d384af06e2 0xac26883950aea))) (q (q (w 0x1ae005809f0a62 0x125c0ec8147005d 0xac035805c805f 0xbf421140498092) (w 0x74c1f0857b0006 0x12401583e100e2 0xae024814f013e 0x25c1c980af0b65)) (q (w 0x56c08680070052 0xac040873c800f 0x12600580b48057 0x4cc36e80070315) (w 0x17601286c4800f 0x95c035c5551159 0x2d60f7855e80e3 0x5a206ccb190969)))) (q (q (q (w 0x88c5c340fd8ede 0x24c14d8874821b 0x12340154105820a 0x6d428485988283) (w 0x4041ad89a90c82 0x90c09485190b0a 0x22c00288630702 0x97c1f088910126)) (q (w 0x15d424680030dce 0x24aa045c2f70056 0x6d4205816905fe 0xf7c20f89a9066e) (w 0x297c4ae842314aa 0x1b9c1f0802b0aea 0x51e015848d072a 0xac0a8c48d02d9))) (q (q (w 0x17e404581470716 0x1c42045c5750116 0x30c11a4147892a 0x179c045868482df) (w 0x6d62ba84908313 0x1c32045c08b0312 0xca425841898aae 0x161451585a703a7)) (q (w 0x76612f81df0252 0x28aa0fac0af15d1 0x108a109c3e10b9a 0xd141ef841f0556) (w 0x9d410d84630433 0x29541f0893f04f2 0x8210ec08b07c2 0x86c23183e1127e))))) (q (q (q (q (w 0x9d413c81d9043a 0xac246802b0116 0x9c5dc8072843b 0x169c3bb8889030e) (w 0x2ee40ef8071004e 0xf8449f821b08c6 0x176431d812c80e7 0x155432086490b46)) (q (w 0x15bc109886309e6 0xfa111c3e1127e 0x130a11ac3e10d3e 0x180413782350112) (w 0x175c2ec85d30c92 0x118c21f816501de 0x8ec1f0893f0436 0x4b40c140898446))) (q (q (w 0x15cc2798555086e 0xf8449f856f1456 0xf840e1803e81df 0x79c0368228807f) (w 0x9bc5328094825b 0x102c21b892a812b 0x166c211833701f6 0x59401f812d012a)) (q (w 0x20ac077823b087e 0x24fc10d84630112 0xfe1f080d900e6 0x5ac039c2ff0845) (w 0xf845158573033a 0x5ac03987848113 0xf84044819b033e 0x15d41ca848d007e)))) (q (q (q (w 0x62410e808b0056 0x1d6a01fc02b043a 0x164c4c484c71242 0x12c2044c54f09de) (w 0x2562b7856d07d6 0x61c0b2802303e9 0xac3ac84bd0106 0x8e3ae80af0c82)) (q (w 0xe14178815f0259 0x100416284f706c6 0x105c04480230eba 0xac01f82730a66) (w 0xf22057c2a90116 0xf642e1836100de 0xaa413280af0812 0x9d410d84630aea))) (q (q (w 0x5ec31485cb04f2 0x224011882b0eba 0xfc3a58533082e 0x1be045802b04e6) (w 0xa6c5798b191065 0xac044802300de 0x1d2c20b853304e6 0xac246803f0116)) (q (w 0x592011c03f003a 0x15b43ac819d0106 0x14cc20b80890d2e 0x98c01580030e96) (w 0xfc0a0870f0046 0xa9c011c2730116 0x13d417d845e807f 0x282c1018383070e)))))) (q (q (q (q (q (w 0x1c448e816502d2 0x12441f08027020a 0x1b9c299802b0aea 0x18ca037c7070006) (w 0x15ac247899d096e 0x12441f0802b0212 0x262410484ff0a9e 0x1c3c037871309a2)) (q (w 0x1be20b803f0aea 0x131c16d80a9157d 0x4d408189570456 0x9c3bb40838a66) (w 0x86c231882500e2 0xcc2045c3e1127e 0x1c4442184f701fe 0x15bc2b584b70246))) (q (q (w 0x262427f85130a9e 0x364045871309a2 0x86c041870f07c2 0x8c037803f0056) (w 0xa5c377406f882e 0x1bc01182a70107 0x26743d481c08153 0x255c1ae8b92815f)) (q (w 0x3be1f085c9026a 0x2be4112831d0b79 0xe1c1c0806d09f2 0x3bc38980af1086) (w 0x86c23185330006 0xac01183e101b2 0x24fc06c822712c2 0x1bc011857507c2)))) (q (q (q (w 0x1c3c01f80a90056 0xa9c386403f807e 0xfe0018023007e 0xfc01182630541) (w 0xf84134824280df 0x1bba054c02b0202 0x1c3c054800b0746 0x64c03780030e1a)) (q (w 0x77c2d340a9807e 0x15bc0cf856a81df 0x4164c4871281f7 0x4d40bf870d082e) (w 0x3ec279854f044a 0x64c011800b07c2 0xac001806f007e 0x1234037870f0152))) (q (q (w 0x217425840238056 0x74c515403f90de 0x1be12f80710b0a 0x129c0b182df0605) (w 0x257428c87b10656 0xda400281cf164a 0x13bc58540a984be 0x2a42f4809500ba)) (q (w 0x10e400281cf0392 0x10bc037875b04be 0xc37381cf0392 0x86202ec02b0046) (w 0x1be52f83e112ba 0x174037838b0df1 0x8c01581c9039e 0x17621780030dce))))) (q (q (q (q (w 0x1c4c48e805902cd 0x84c0498203004a 0x168c2f88641046a 0x65c01380050bd2) (w 0xf8401586a10046 0x15bc5cd8712804b 0x80c5ac402787c2 0x118427a8ad10702)) (q (w 0x6cc0d783e108ba 0x6cc0e580270ce6 0x1b9c0118025035e 0x1bba012c02b0006) (w 0x942998003028e 0x174041805d085e 0x82013c05d0e1e 0x1b9c52f806f0252))) (q (q (w 0x1660e781c90006 0x41c175837f0415 0x10643ac825f0736 0x8c01580590df2) (w 0xde427d4027804e 0x15940ff8713084e 0x41c48a82430b42 0x6d41f0802b004a)) (q (w 0xe2a012c0270e1e 0x7240e7806f0252 0x94386816d0e96 0x8c01580030dce) (w 0x60a012c02b091a 0x1c404581b103b2 0xf840cb893f1772 0x724010806e804f)))) (q (q (q (w 0x65c49f821b08c6 0x8c013802187c2 0xfa02ec5750056 0xfe27984f903ca) (w 0x8940c1893d00d5 0x24fc09a8139007e 0x2072035c3e1032e 0x1ac2138af309c2)) (q (w 0xf8402e8713026a 0x86c23180230aea 0x22202ec0030056 0x9d414e8095082e) (w 0x1c3c0e7853304e6 0x7941ec803e80d7 0x40c4ab8225067a 0x1d7410d846300d6))) (q (q (w 0x1c3c0e78139026a 0x248c4658616807f 0x1c3c016803f13f2 0x1d743ad874b026a) (w 0x118c011800300ba 0x50401580250436 0x156c1c78012804b 0xd3c340402d89fe)) (q (w 0xfd4206841d0026 0x4c2608008807f 0x26242ad84c5005a 0xfc00586ef09b6) (w 0x13441f0848f00fe 0x2601181c7004a 0x1c340048297015d 0xc015802300b2))))))) (q (q (q (q (q (q (w 0x1640844009804a 0x6d4004802b0046 0x26011802b00b2 0xfc25b88650209) (w 0x123c03f80af0246 0x942688451038e 0x84386821b07c2 0x8c0048575004e)) (q (w 0x17c2012c0030056 0x13e411e82250362 0x2074515845702ba 0x1c441f082c50f4e) (w 0x24fc0cb8021004a 0x15d41f08009004e 0x19ba004c0230056 0x1c3c015802303aa))) (q (q (w 0x26015848d0012 0x26004873d0102 0x3d430b83fb06a5 0x9e40bd85e9021a) (w 0x22bc548835704aa 0x1b72011c73703aa 0xbd2012c18b0726 0x1e540044027876e)) (q (w 0xb613280368057 0x7a01bc5bb0c29 0x28c197403f8142 0x1661a1836b076e) (w 0x1d2202ec25f1165 0x1984093406b83a2 0x1be24b814b0b0e 0x1c601585e70d35)))) (q (q (q (w 0x19ac038884b025d 0x2c03740718056 0x2061f4869880df 0x8c2041c4a10f45) (w 0x2c146819103e6 0x12843d1826c8113 0x150c39f40818102 0x24e20a84768117)) (q (w 0xaf434985b70d22 0x2c00a8429023e 0x1d24333808a8143 0x129420185210ace) (w 0x97c34c8b030142 0xf441ca83e107d2 0x24c3ac40818102 0xaf400a875b0b6e))) (q (q (w 0x1cf4214811f0106 0x2041e883090016 0x1c2a040c0810ec2 0xf843a040838822) (w 0x2041f4870e8117 0x642040c0810d0a 0x2c26240938016 0x2a600582b68143)) (q (w 0x1ea07ac00b0519 0x2c0d1407b8016 0x40e00581bc81f7 0x15f2082c00b0859) (w 0x2c11f41098016 0x43604087fc8017 0x2cba08fc7950ef9 0x179c3a3412d84d6))))) (q (q (q (q (w 0x1940be82d68273 0x45e08b81790892 0x4e408f810d0e31 0x974547410d8d32) (w 0x4e60428310823f 0x45a0a0c0a70de9 0x45e0c281db0982 0x51e0ef805d040d)) (q (w 0x51c37780eb05e9 0x273c4eb832f010a 0x541dc836b0a3e 0x4b43424147817a) (w 0xcba096c1470e16 0x160c54480190272 0x14b400a836b0a3e 0xaec05e812d0772))) (q (q (w 0x97c21a88908033 0x6409687fd0e92 0x1c2c2758710825b 0x11b433941398e26) (w 0x6400a87410eca 0xee409685470a86 0x105c2f981a6828f 0x4b42a38595002a)) (q (w 0x21020a3c1470772 0x151c2a186fb0bee 0x51c0a083b9025a 0x140c0ab40198032) (w 0xee429680c30f8a 0xee42a18758828f 0x55c33386f882af 0x643ca813904be)))) (q (q (q (w 0x16542a18547028e 0x4341dc8015025a 0x52c14140198102 0x4362428a328103) (w 0x52c119814501a9 0xfa06ac539092e 0x2b1433b403f8136 0x4b645786768137)) (q (w 0x1daa09cc3f51091 0x26c34c4145903a 0x51e2428b428137 0x29a04dc09b0ec1) (w 0x29c410940a7849a 0x75c32d86490252 0x4a612f835f03be 0x40425383fb148d))) (q (q (w 0x90c31f858506d2 0x55e56b825f06be 0x263c37e811f0d25 0x5422587750e82) (w 0x1a1208fc09b0942 0x6400d83fd1092 0x1cbc00d415d8e36 0xff442486830032)) (q (w 0x57420280190036 0x26c250898f023e 0x1d24397814082bf 0x6c08f815d02be) (w 0x1c1208fc09b0032 0x2254400415d931e 0x112c17181070d0a 0x41e04d80190036)))))) (q (q (q (q (q (w 0x126c3da86a30ddd 0x112c1dd81070e22 0x6c04d871b07fa 0x41e08f870b0032) (w 0x57e00c8aeb0035 0x4320b1cb69173d 0x201c1b38163026e 0x6c171880d07fa)) (q (w 0x43644a815f0032 0xff400a88490d25 0x4de04d80190036 0x47c09b82e30219) (w 0x43600c801b020e 0x3bc133865502f5 0x4d412f882504f2 0x4de20d86e881df))) (q (q (w 0x2b4077c0ef07ad 0x140ef8a5b0156 0x26c00a87750ef2 0x43412f80190036) (w 0x1db20afc107023e 0x57c0ae849b045e 0x1d241dd848504be 0x47c083810d0eea)) (q (w 0x372083c09b002a 0x47e385810d8a3e 0x543a083bb143d 0x1e2400d415d8942) (w 0x2b41eb415f8032 0x26a0afc15f0156 0x1622086c107021a 0x165400c801b0d9e)))) (q (q (q (w 0x26c29480dd09fe 0xfd4424815e82c7 0x1cfc0a0801b02c6 0x6412f815d0fe6) (w 0x26c083811f021a 0x1bbc56c8710821b 0x112c1dd80a70a86 0x165400c801b0e16)) (q (w 0x47e086809b020e 0x69437e8b530965 0x165400a8741014e 0x47c04d81070a52) (w 0xfec0df415d821a 0x97c077415f87ee 0x296c05580ad01df 0x1437d876703be))) (q (q (w 0x165405380190036 0x47c0ae83bb0a86 0x29e083809b021a 0x26c1dd84850749) (w 0x574086811f014e 0x1d0c00280ee814f 0x47c52d80ad0156 0x5040ae81df021a)) (q (w 0x6400d809b014e 0x62a053c019029e 0x5438d87750252 0x87c1f080050136) (w 0x2b605380190036 0x3be1f0835f0ff5 0x26c00a81290ec9 0x6400d83e1000a))))) (q (q (q (q (w 0x1fcc0778311103a 0xf841af809b015a 0x2b605380190036 0x26c38887f30fbd) (w 0x41e05380190036 0xb8c083842f01dd 0x6400d809b0896 0x141410040ef814e)) (q (w 0x15bc2a887750626 0x2b41f080150dfa 0x3bc12f809b0942 0x3d41184107814e) (w 0x111408e8517017e 0xb9415e84b70892 0x147412f83e110e6 0x12841bb8015022e))) (q (q (w 0xb8c41087050a5e 0x3bc00c801b020e 0x1db404d80ad014e 0x6c08382e31042) (w 0x1bea083c019014e 0xc4c3f985050402 0x26c25080ad020e 0x29c077825f087a)) (q (w 0x5425980d0815b 0xf841af881d0136 0x29c07780190036 0x2b4002815681a3) (w 0x29c1f080ef01a2 0x640a780190036 0x242a053c0710033 0x1aa444585c30672)))) (q (q (q (w 0x1204174891b0482 0x2b600c819905c6 0x3463ba802b0e9d 0x243b180710ead) (w 0xac38240ef8032 0x12ec5c041078dee 0xac386410d84d2 0xac3b141178e36)) (q (w 0x272c30b411d8e96 0x47e1f3892d138e 0x4a63f7819b0f79 0x12c457e848702a9) (w 0x5c2b841558aa2 0x128c0c588190082 0x5e12f827b0786 0x20f41ea897d0b85))) (q (q (w 0x7f426940418aa2 0x246c171824105d2 0x18da0abc0190902 0xc8c27784f10c4e) (w 0x2ac53880530216 0x77c09d81291032 0x9a400c848105c6 0x2e0c07383268157)) (q (w 0x3a405686170082 0xba4120891b0fea 0x64240800305c6 0xc8c09b404184be) (w 0xb8c3c488d710c6 0x2b600c84810006 0x81c073c1371711 0x120400182e31122)))))))) (q (q (q (q (q (q (q (w 0x39c121410b8032 0xc17185711622 0x42c03680190902 0xc02094c005015a) (w 0x4de1aa83e5177e 0x77c055817300a5 0x9dc047405385c6 0x9dc1958154811f)) (q (w 0x3c45c087f501e6 0x1b8c09f86348157 0xb8c00c80030962 0xc12078c3450c2a) (w 0xd541f2830100e6 0x64246800501e2 0x146c412407385c6 0x3ce4af820481e3))) (q (q (w 0x4ee3b6802b0e99 0x1a3209fc0f512dd 0x1d220aac69b0056 0xf9436a415d8012) (w 0x59e2718a0882c7 0xe9a06ac0bb01a9 0x3cc07883dd0c32 0x153435280870fea)) (q (w 0x14552826b0bce 0x154409281df0eba 0x1be43478019023a 0x53c3ac875b00de) (w 0x9cc0a58a6880df 0x1418380790dee 0x5c08e40f18e9e 0x1d6c29b80f90df2)))) (q (q (q (w 0x1c3c00c806f029e 0x2ae08680aa80df 0x1e2079c0490809 0x740374079800a) (w 0x35606a86f680df 0x3e6061831f01b5 0x2f41d683f500e9 0xdac065803f01f2)) (q (w 0x1bc06a8537076e 0xdbc0fb40d588a2 0x44c05480930142 0x14c45d387a901ee) (w 0x133c29180f30e0a 0x20403a40a18856 0x1bc24980a107fa 0x1a0a040c0d508a2))) (q (q (w 0x2a600280a1805a 0x3ce079845100de 0x160437d825f0155 0x1404080f307fa) (w 0x354228806f12ea 0x1c03740818032 0xddc2288975000f 0xb40aa40ab8102)) (q (w 0x2ac079c00501ab 0x2ae00c845100de 0x3de1028571040d 0x3e61db836b0cd1) (w 0x2ac13d845100f1 0x6408b80798102 0x81401480448103 0x1a12014c1df040e))))) (q (q (q (q (w 0x20403780458266 0x1bba040c45100f2 0x1e4040871b0092 0x1bc3f586848103) (w 0x2042a8807908a2 0x2a8c10f870a80f3 0x88440e82ac8103 0x1d24035871b06be)) (q (w 0x6410d80090102 0x2ae078870c8103 0x1bc00480810eae 0x125c00c807908a2) (w 0x1144037807900e2 0x88442f40818032 0x1c6c3ab800308f2 0x3c600c80090e92))) (q (q (w 0x1bbc086c84b0de9 0xff403c80810b02 0x1e4078845100de 0x3c4055845100de) (w 0x206228806f00f2 0xff433d83c70f05 0x1c404040ab9042 0x64228806f00f2)) (q (w 0x1e4003871280f3 0x185c0b18110800f 0x5ec1fd83f7068a 0x97c012802904ea) (w 0x144fd815b01c6 0x1c022813303be 0x1e0a7837712ea 0x1c343a5801901e6)))) (q (q (q (w 0x13bc0694007800e 0x218c2b7877f11ae 0x1a1402e83e9026e 0x1c4c1718715000a) (w 0x1e42a2814f00f2 0x1a4a012c0070032 0x1e4002806f005a 0x140af87888053)) (q (w 0x3dc0f0813c808b 0xb040db804512c6 0x109c07685df0fca 0x14016825f06ee) (w 0xc8401b8096808b 0x603680010076 0x4a407b80e702cd 0x2b409b810b0002))) (q (q (w 0x114000c00505c6 0x14016825f06ee 0x14016897506da 0x94014801900f2) (w 0x3cc003c14f000e 0x1c34003874b0032 0xe5c0fe4007800e 0x6456087130dde)) (q (w 0x12ec48d85c2804b 0x25cc306800105d2 0x2a8c12f8029141e 0x25d411b8645004a) (w 0x1e400283fd0fd6 0x1c2a8801906ee 0x1bbc02981568003 0x14401bc0050e2a)))))) (q (q (q (q (q (w 0xfb4020403b80de 0x97c01d86ff1702 0x14000806f006e 0xa43894001800e) (w 0x150400c402980f2 0x40038029029e 0x14016868c8003 0x43a58001000f)) (q (w 0x1d22000c0010e1a 0x2a8c08640298aa6 0x27c014814f004a 0x6403c80010a7a) (w 0x27c29e8028804b 0xa600c80790002 0x1e42a080ab0e81 0x9410d80010032))) (q (q (w 0x1a32012c14f0052 0x94000873b0bce 0xe5407981168003 0xe5408e80190002) (w 0x4bc012c0190002 0x1400b80a08053 0x41ca80250052 0xe5400b86f88053)) (q (w 0x94014870f0002 0x9c07581a8804b 0x9400c807900e2 0x16b406d40278002) (w 0x401280c30a76 0x1f6451281268053 0x1c3c347825d0052 0x94061853b00f2)))) (q (q (q (w 0x1cf2012c0270002 0xedc22c40298bce 0x60008027004a 0x1a0c34285670d25) (w 0xc0a012c8970002 0xb6c02b841f09ce 0x3e452580db07ea 0xdac065803f0a6e)) (q (w 0x640388025017a 0x45c12f844c804b 0x40158395004a 0x5c38740258032) (w 0x641ca86f9023a 0x9e1db80a6802f 0x196200bc017004a 0x412f88af112e))) (q (q (w 0x2e43ac4025825e 0x6a4027832f0a46 0xde000801906d6 0xee00081c90e45) (w 0x16c1708ab50609 0xf6c01d82670b86 0x9445cc82bf09e6 0x24414c87e70b5e)) (q (w 0x1a3c12e80370e7a 0xe5400b86e7000a 0xde012870f0002 0x99c01c864f0051) (w 0x214347825d0076 0x14012870f006e 0x961ca86e70002 0xa63a4806b165d))))) (q (q (q (q (w 0x97401481390351 0x45c015876302aa 0x5c0128019072a 0xa54013c027004b) (w 0x12c13b80948053 0xda45c087f50656 0x400285510522 0x3bc39e86e70076)) (q (w 0x4ac09f4037872a 0x73c102816503ba 0xa401b81930202 0x1c3c00083b7002e) (w 0x642468025004e 0x97c1cc40178002 0x9600080170e1a 0x412f88af0cb1))) (q (q (w 0x7ac5d040278d0a 0x21c0f085a91146 0x3242e18611011a 0x162c0e4830f0c36) (w 0x25d440783e70302 0xc002826104ba 0x5c0a780270002 0x1ca014c019004a)) (q (w 0x17fc38982e30262 0x12dc350816712ea 0x3fc3f584ef0ab2 0xfa417587110796) (w 0x9c02e8017029e 0x9601480250002 0x9400b80290299 0x400c848d0032)))) (q (q (q (w 0xbbc05b801e8003 0x169200bc5370196 0x3f42ce40198186 0x2c402185bd039e) (w 0x8ac17381e500ee 0x4d45b584cb0ff2 0x123400283cf0992 0x17ac116402584f6)) (q (w 0x11bc37982a304e6 0xff40088773090a 0x405a40278002 0xde00080328053) (w 0x424e824504e1 0xed4107821503de 0x408d83710146 0x271454886588073))) (q (q (w 0xe401dc27b0aa2 0xaf422b86648083 0x1c64386848d071a 0x10600080390082) (w 0x1e041fa860f0eb5 0x5c168404584f6 0xdac065801f00f6 0x416a838d076e)) (q (w 0x5c0228760802f 0x10401c874b076e 0x12a200bc0410e1e 0x1061e883d505ba) (w 0x1a8c14086450bfa 0x123412c8b3713da 0xdc41fe8aa30e32 0x28c2a8821b08c6))))))) (q (q (q (q (q (q (w 0xe400b800f0002 0x5e23180d4801f 0x11608e81170436 0x19442fd81c5026d) (w 0x255c13c82cf0c96 0x1d7c47683fb07ee 0x118c09a86a305c6 0x58a027c48d0436)) (q (w 0x12dc2b6856b038a 0x153c08181ad09d2 0xccc1a4861302a6 0x1ea4057853109a2) (w 0x118c1e68ba7133a 0x1a54000848f095e 0xb402786930d36 0x1141ca821b08c6))) (q (q (w 0x15ac3cc818c809f 0x192c2fd83e5026e 0x24cc19c84ef059e 0x23b41fd83f712ae) (w 0x118c09a86a305c6 0x146000848d0436 0x93c0878443042d 0x13a425b856d0ad6)) (q (w 0x15e40dd854f0206 0xb6c1a583490c26 0x1ea4057853109a2 0x12bc24783cd174e) (w 0x1c5438d80510e26 0xe54051821b009e 0x3c01c8001008a 0x1160078045003a)))) (q (q (q (w 0xb541ce89490f25 0x6c580836b00b2 0x7540a3404f8002 0x1c6433b805180be) (w 0x14c4209861280a7 0x1dcc5d387a9015e 0x1df4051821b00a6 0x1df40278001072a)) (q (w 0x3e0078039008a 0x18bc4be8561137d 0xc9425340458aa2 0xdcc4868a82809f) (w 0xedc00086ef020e 0x62029c03706d6 0x66000853b0146 0x14e007803700a6))) (q (q (w 0xe5400280a1029d 0x15e029800f0dde 0x15043fa86450081 0x1544560823707fa) (w 0x78c12780a3091a 0x2ec21840418002 0x12640908041080a 0x53c00081ed06e2)) (q (w 0x15c1ca8039000a 0x3ec023403980a6 0x12740a4817102ea 0x1df4013803c8083) (w 0x643aa81e3049e 0x1c0c38c80a30632 0x53c0008039001e 0xe400787030032))))) (q (q (q (q (w 0x9e000827e801f 0xe6000849b04fd 0xf6007853d0036 0x11e00785430809) (w 0xff444d88490cb1 0xeec023800d00a7 0x13b2006c03d001e 0x22141d9400f8342)) (q (w 0x7bc10a80350a2a 0x3040bc80550212 0x584136837100c6 0x3424e811b0756) (w 0x1940ac40358002 0x9940e6403d803e 0xf2023c7490d36 0xf141d58161006a))) (q (q (w 0x127408d800d06e2 0x1d0201ac0370002 0x1563a48743004a 0x3a457b883d0085) (w 0x257449f8551079e 0x3402a83e102aa 0x11ac1e082268087 0x193406c826303f2)) (q (w 0x50c13d89bf09da 0x8449f804301a2 0x10bc246805507c2 0x86000800d005a) (w 0x154413d820d0089 0x84016869b08a2 0x2a4006800908c6 0x15444e286988043)))) (q (q (q (w 0xf8443386768087 0x3401a80210e8e 0x20c00788ac8043 0x42a8800d0e16) (w 0x1a145628664801f 0x1d2010c021006b 0x9b402383fd1546 0x34004811b093a)) (q (w 0x542022c0010042 0x11e1ca800d1546 0x11402385570e91 0x116010800d0012) (w 0x19dc00686230e8d 0x46c0074045808a 0x1c6c1ca814d08f2 0x3e000800d0012))) (q (q (w 0xe04276832d0e25 0x5341b8800f0906 0x10441af80090e36 0x400683950e16) (w 0x11438c80450042 0x108c1fc804e801f 0x1d22010c97b083e 0x9fc019800d05f2)) (q (w 0x11600087f30936 0x5e408481ef01ad 0xeac01e843300c6 0x341b8811b078a) (w 0x400780150936 0x11c0288678808f 0x1fcc10f871b0eea 0x9fc0198015008a)))))) (q (q (q (q (q (w 0x11e000800f0936 0x11c37e8a430e09 0x9fc01987f3008a 0x4007849b002a) (w 0x3c006873c801f 0x11600082108067 0x83a023c0010429 0x404c404f8002)) (q (w 0x15e000809c80ab 0x7c202dc0010149 0x412d405d8002 0x1ae000834280bf) (w 0x7b2036c00106e1 0x40f7406f8002 0x1ce000812080e3 0xe2203ac00106e9))) (q (q (w 0x403340778002 0x1e6000838a80cf 0xe4203dc0010719 0x406240818002) (w 0x2360008420810f 0x1152048c0010561 0x423240978002 0x27600083b08133)) (q (w 0x11d204fc00108dd 0x414440a18002 0x460008010814b 0x412053c0010245) (w 0x425740ab8002 0x2be00082cc815b 0x6e2051c0010145 0x408d40b18002)))) (q (q (q (w 0x2de0008118816b 0xad205cc0010229 0x429f40c18002 0x32600083c4818b) (w 0x78a065c0010619 0x42cf40d18002 0x356000819481a7 0x114a067c001019d)) (q (w 0x402c40d78002 0x6000816e80b3 0x93c05a81e90d1d 0x5e40848071008a) (w 0x1b4064803d00c6 0x127405a8451001e 0x9408e40338066 0xe43b040258eba))) (q (q (w 0x53c00e870f004a 0x24a012c033001e 0x4c1798029035a 0x29c25b84bf164a) (w 0x26fc10684c70682 0x47413d85511216 0x1fc29b87610e1e 0x7400a842b015a)) (q (w 0x34036875b029e 0x3c37c8025001e 0x4e0ae8746801f 0x74012c11d0ec1) (w 0x27c064801e8053 0x10400780b500da 0xce00780cb016a 0x1b400081fb1501))))) (q (q (q (q (w 0xe6007853b00de 0x15441f0802109d9 0x10bc04a82650d1e 0x18bc4be87370aa2) (w 0x8600280330072 0x9cc151826502a9 0xe54010853b0002 0xa7c33b4021801e)) (q (w 0x84019869904ca 0x8413980008043 0x3c396800f0a76 0x1dd42a5877c8043) (w 0x4c019800f0022 0x8401b4039801a 0x7240e7808e807b 0xaa45c082a30fea))) (q (q (w 0x1b4217801303f6 0x3c019806f001a 0x84159814e8083 0x8403c80388043) (w 0x8601e800f0082 0x1dc5a480fb02f9 0x3d403380730162 0x27c26680bf147e)) (q (w 0x44037800d00da 0x126c00787f30a5e 0x3438540218042 0x120c0a640398042) (w 0x341ca87130e32 0x84019800f0022 0x1a1412780688023 0x19c039808500ea)))) (q (q (q (w 0x14ec066809d0112 0x1b401c8011006e 0x1cb4008c021001e 0xce010870d001e) (w 0x27c34480e500cd 0x3c008852f00da 0x3438580330106 0x94c151400d8042)) (q (w 0xc416c400f823e 0x28c03d83b7017a 0x46006836b00d6 0x1a2c007c27b001d) (w 0x118c00887430dea 0x1d44007868c8043 0x3e23180210dee 0x3c38580110e19))) (q (q (w 0x1e3c0d585ec801f 0x1cf4008874a8043 0x643e4400f801e 0x16c05b80468063) (w 0xc4007403380d6 0x9dc1df80208063 0x109c15182a50552 0x19c29c874f08f6)) (q (w 0x1c8437380d7031e 0x93c051874d00d6 0x93c1cc800d01a2 0xc439d875501a2) (w 0x31c0334021801e 0x33c019801f00ae 0xc629d806b00de 0x8439e80190e95))))))))) (q (q (q (q (q (q (w 0x643864021801e 0x3e00780210e16 0xb44c682490cb1 0x9ec23186e70aa2) (w 0x27e402540198152 0x1d643ae827b1196 0x118c00c86f9001a 0x93c0434019801e)) (q (w 0x1c44050870e8043 0x3c38c8037801a 0x33419d40198032 0x24a01cc53b00de) (w 0x234027824b0172 0xf6069801f00aa 0x31401e824f0a55 0xddc2ba80cf0002))) (q (q (w 0x1f201ec00d0a76 0xf8439b852704aa 0xe41ff800d06ee 0x1401e862f07a6) (w 0x6400786e70aea 0x1d6419a868e8033 0x3c00c8039801a 0x1c6200cc00f006e)) (q (w 0x6600c87610086 0x1d2c00680a10e99 0x3e00c8755001e 0x7c02d80b7009d) (w 0xb140574019814a 0x3c2508026806f 0x84439403d809a 0x10606180668043)))) (q (q (q (w 0x1e02021c90d0add 0x10413980ab1316 0x154402180c30002 0xee4296805f0076) (w 0xdc385400184da 0x9c23c80010e22 0x44007803d001a 0xfbc16280208003)) (q (w 0x1d6423f80110e7a 0xf400780150eb6 0x149400680010d1e 0x3e0298001801e) (w 0x6007801d0001 0x7c04080e1012d 0xcc0358019007e 0x1d640168690801f))) (q (q (w 0x5a00cc463001a 0x5e000811d0002 0x16404c831707e5 0xdc009401d9602) (w 0x64228847d003a 0x400b87550efa 0x170a00bc001004a 0x761ea81630516)) (q (w 0x7420f8a551181 0x26bc15789f706ae 0x1a9a00ec47b084e 0x1841a881bf02be) (w 0x12ac21382c1003a 0xa4000847b05c6 0x400c801708c6 0x860168028803b))))) (q (q (q (q (w 0x4231801d0d06 0x9e1fd8848803b 0x9c1fb82c1037d 0x423e84271092) (w 0x5c00e86990052 0x5e00084630032 0x2043ab818f0015 0x1ac01880a30066)) (q (w 0xe2005c00100de 0x4ec00580130142 0x19a005c00d0002 0x1ac05180bb02ee) (w 0x180c00140198002 0x2c00c80130012 0x4006801708a2 0x2c03c877c8017))) (q (q (w 0x1a6a005c001002e 0x118c0008029005a 0xfd444d8658802f 0xbc06a80930fe2) (w 0x7626884970a62 0x2cc00f805d001d 0x74007c06500c6 0x5c004800b0d26)) (q (w 0x8200bc0010052 0x5e000801708c6 0x1292008c0110ea9 0x9941f48011140e) (w 0x2c3b580290d32 0x4600b800d0002 0x35404981390fe1 0x125c298800f005e)))) (q (q (q (w 0x2c3b9877d09a2 0x3e00080170d32 0x12941af83e10289 0x5c008800b001e) (w 0x3e00b8761001a 0x43ba80190011 0x52c05d88ba8023 0x2c000806f0022)) (q (w 0x1243b94011801e 0x2c00780110efa 0x4202400b8002 0x2c02f80dd001f) (w 0x1a1456286650017 0x2c38740118016 0xac003400b8022 0x1a540118658800f))) (q (q (w 0xa4003802d091a 0x2c00780050a7a 0xa401686830002 0x1600080050a7a) (w 0x15fc34c82650259 0x1e400780050016 0xd40144005801e 0x1c62003c0010a7a)) (q (w 0x1400780070afe 0x30456c8b02800b 0x129439f87490026 0x34000800b02ba) (w 0x400280130282 0x943e680ae800f 0x1df43b684890006 0x340058001000e)))))) (q (q (w 0x4004809a8003 0x16540484001800a 0x19c2001c00f0002 0x2b5c006800b00a2) (w 0x14f400d814f07c2 0x2600380010006 0x1d9446a808b1039 0xc00a80090eb6)) (q (w 0x3400280070002 0x1bec0378200800b 0x53c1f08ad7001a 0x3c001853d0036) (w 0x600380050002 0xc38680df0e21 0x680070002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h80 h92 h100 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1296,Z2394,Z3601⟩,⟨(R u65 Z447 65),Z1571,(R u36 Z2655 36),(R Z3944 u78 78)⟩,⟨Z894,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2932 121),Z4060⟩,⟨(R u21 Z1057 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z37 1),Z1355,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨(R u76 Z500 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2691 120),Z3986⟩,⟨Z927,(R u37 Z1906 37),(R u121 Z2976 121),Z4083⟩,⟨(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1462 21),Z2583,Z3810⟩,⟨(R u76 Z547 76),(R u36 Z1724 36),(R u120 Z2792 120),(R Z4019 u96 96)⟩,⟨Z962,(R u37 Z1972 37),Z3095,Z4117⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),Z3427,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1514,(R (R Z2619 u59 59) u179 179),(R Z3901 u72 72)⟩,⟨(R u79 Z656 79),(R u36 Z1772 36),(R u120 Z2894 120),(R Z4041 u112 112)⟩,⟨Z995,(R u57 Z2070 57),(R Z3155 u126 126),(R Z4138 u112 112)⟩,⟨(R u57 Z1242 57),(R u62 Z2341 62),Z3505,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2407 u15 15),Z3609⟩,⟨Z466,(R Z1578 u15 15),Z2662,(R Z3948 u78 78)⟩,⟨Z899,(R u37 Z1873 37),(R u121 Z2936 121),(R Z4066 u96 96)⟩,⟨(R u85 Z1062 85),Z2164,Z3258,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2511,Z3704⟩,⟨Z512,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨Z934,(R u37 Z1911 37),(R u121 Z3026 121),Z4087⟩,⟨(R u85 Z1109 85),Z2217,Z3327,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1482 85),Z2590,Z3817⟩,⟨(R u79 Z555 79),(R u36 Z1728 36),Z2823,Z4024⟩,⟨Z970,(R u101 Z1985 101),(R Z3102 u92 92),Z4123⟩,⟨Z1187,(R Z2299 u173 173),Z3446,Z1187⟩⟩,⟨⟨Z372,(R u62 Z1518 62),Z2636,(R Z3905 u72 72)⟩,⟨(R u80 (R u79 Z754 79) 80),Z1782,(R u120 Z2908 120),Z4045⟩,⟨(R (R Z1014 u28 28) u148 148),Z2086,(R u62 Z3178 62),Z4143⟩,⟨(R u57 Z1254 57),(R u62 Z2345 62),Z3521,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1336 u92 92),(R u79 Z2424 79),Z3635⟩,⟨Z478,(R u79 Z1595 79),Z2675,(R Z3953 u78 78)⟩,⟨Z906,(R u101 Z1889 101),(R u121 Z2940 121),(R Z4071 u96 96)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2168,Z3262,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1390 u92 92),Z2547,Z3754⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z4002⟩,⟨Z943,(R u101 Z1937 101),(R u121 Z3036 121),Z4094⟩,⟨(R u21 Z1131 21),Z2221,Z3376,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1501,Z2594,Z3825⟩,⟨(R u80 (R u76 Z592 76) 80),Z1755,(R u120 Z2837 120),Z4029⟩,⟨Z982,(R u36 Z2016 36),(R u62 (R u57 Z3106 57) 62),Z4127⟩,⟨Z1194,Z2329,Z3489,Z1194⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2643,(R Z3910 u72 72)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u57 Z2924 57),Z4051⟩,⟨(R Z1037 u92 92),(R u121 Z2102 121),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z4149⟩,⟨(R u121 Z1271 121),Z2351,Z3545,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1340 u92 92),(R u79 Z2428 79),Z3663⟩,⟨(R u76 Z488 76),(R u79 Z1599 79),Z2682,(R Z3958 u78 78)⟩,⟨Z923,(R u101 Z1896 101),(R u121 Z2944 121),(R Z4076 u96 96)⟩,⟨(R u21 Z1080 21),Z2188,Z3317,(R u21 Z1080 21)⟩⟩,⟨⟨Z88,Z1447,(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 (R u65 Z1703 65) 101),(R u62 Z2770 62),Z4012⟩,⟨Z954,(R u37 Z1961 37),(R u121 Z3040 121),Z4102⟩,⟨(R u21 Z1144 21),(R u76 Z2259 76),Z3418,(R u21 Z1144 21)⟩⟩,⟨⟨Z147,(R u62 Z1510 62),Z2613,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u76 Z606 76),(R Z1761 u100 100),Z2849,Z4036⟩,⟨Z988,(R u36 Z2029 36),(R u57 Z3118 57),(R Z4133 u112 112)⟩,⟨(R u120 Z1215 120),(R u62 Z2335 62),Z3496,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1558,Z2647,(R Z3917 u72 72)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1821 36),(R u57 Z2928 57),(R Z4056 u112 112)⟩,⟨(R Z1041 u92 92),Z2122,Z3231,Z4160⟩,⟨Z1282,Z2385,Z3557,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1305,Z2399,Z3603⟩,⟨Z455,(R Z1574 u15 15),Z2656,(R Z3945 u78 78)⟩,⟨Z896,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2933 121),Z4062⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1358,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3689⟩,⟨(R u76 Z501 76),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2697 u100 100),(R Z3988 u96 96)⟩,⟨Z929,(R u37 Z1907 37),(R u121 Z2980 121),Z4084⟩,⟨(R u85 Z1104 85),Z2201,Z3323,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1470 u157 157),Z2586,Z3811⟩,⟨(R u76 Z548 76),(R u36 Z1725 36),Z2798,Z4020⟩,⟨Z967,(R u37 Z1973 37),Z3099,Z4118⟩,⟨(R u85 Z1168 85),(R u37 Z2284 37),Z3428,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u62 Z1515 62),(R (R Z2620 u59 59) u179 179),(R Z3902 u72 72)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1773 36),(R u120 Z2900 120),Z4042⟩,⟨Z1001,(R u57 Z2074 57),(R u62 Z3166 62),(R Z4140 u112 112)⟩,⟨(R u57 Z1245 57),Z2342,Z3506,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3610⟩,⟨Z469,(R Z1579 u15 15),(R u36 Z2663 36),(R Z3950 u78 78)⟩,⟨Z900,(R u37 Z1875 37),(R u121 Z2937 121),(R Z4068 u96 96)⟩,⟨(R u85 Z1068 85),Z2165,Z3259,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3742⟩,⟨Z528,Z1659,(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨Z936,(R u37 Z1913 37),(R u121 Z3027 121),Z4088⟩,⟨(R u85 Z1111 85),Z2218,Z3328,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),Z2591,Z3820⟩,⟨(R u79 Z556 79),Z1729,Z2824,(R Z4025 u112 112)⟩,⟨Z971,(R u101 Z1995 101),(R Z3103 u92 92),(R Z4124 u112 112)⟩,⟨Z1188,(R u101 Z2304 101),Z3447,Z1188⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R u62 Z1519 62),Z2639,(R Z3907 u72 72)⟩,⟨(R u80 (R u79 Z760 79) 80),Z1784,(R u120 Z2909 120),Z4047⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2093 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4145⟩,⟨Z1256,(R u62 Z2346 62),Z3522,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1337 u92 92),Z2425,Z3639⟩,⟨Z479,(R u79 Z1596 79),Z2677,(R Z3954 u78 78)⟩,⟨Z908,(R u101 Z1890 101),(R u121 Z2941 121),(R Z4072 u96 96)⟩,⟨Z1076,Z2169,Z3263,Z1076⟩⟩,⟨⟨(R u65 Z69 65),(R Z1391 u92 92),Z2548,Z3755⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨Z944,Z1958,(R u121 Z3037 121),Z4097⟩,⟨(R u21 Z1133 21),Z2222,Z3412,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1503,Z2606,Z3854⟩,⟨(R u76 Z593 76),Z1757,(R u120 Z2838 120),Z4033⟩,⟨Z983,Z2020,(R u62 (R u57 Z3111 57) 62),Z4128⟩,⟨Z1196,Z2330,Z3491,Z1196⟩⟩,⟨⟨(R u1 Z415 1),Z1553,Z2644,(R Z3911 u72 72)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R u57 Z2925 57),Z4052⟩,⟨Z1038,(R u121 Z2106 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4151⟩,⟨(R u121 Z1274 121),(R (R (R Z2379 u78 78) u112 112) u126 126),Z3548,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2437,Z3665⟩,⟨(R u76 Z489 76),(R Z1601 u96 96),(R u120 Z2684 120),(R Z3960 u78 78)⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z2945 121),(R Z4078 u96 96)⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),(R (R Z2563 u58 58) u178 178),Z3769⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 (R u65 Z1704 65) 101),(R u62 Z2771 62),Z4016⟩,⟨Z956,(R u37 Z1969 37),(R u121 Z3041 121),Z4114⟩,⟨(R Z1154 u151 151),(R u76 Z2265 76),Z3420,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 Z151 36),Z1511,(R (R Z2615 u59 59) u179 179),(R Z3898 u72 72)⟩,⟨(R (R u76 Z615 76) u92 92),Z1765,Z2850,Z4037⟩,⟨Z989,(R Z2035 u56 56),(R u121 Z3143 121),(R Z4134 u112 112)⟩,⟨(R u120 Z1221 120),Z2336,Z3500,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z440 65),Z1560,Z2649,(R Z3941 u78 78)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1822 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4057⟩,⟨(R u21 Z1044 21),Z2124,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4161⟩,⟨Z1288,Z2387,Z3559,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3604⟩,⟨Z459,(R Z1576 u15 15),(R u36 Z2657 36),(R (R Z3946 u78 78) u96 96)⟩,⟨Z897,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2934 121),Z4064⟩,⟨(R u85 Z1060 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3251,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2488,Z3690⟩,⟨Z505,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2700,Z3991⟩,⟨Z930,(R u37 Z1908 37),(R u121 Z2981 121),(R Z4085 u112 112)⟩,⟨(R u85 Z1106 85),Z2205,Z3325,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),Z2588,Z3813⟩,⟨(R u79 Z551 79),(R u36 Z1726 36),(R Z2804 u126 126),Z4021⟩,⟨Z968,(R u37 Z1974 37),(R Z3100 u92 92),Z4119⟩,⟨(R u85 Z1170 85),(R u37 Z2287 37),Z3430,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u62 Z1516 62),Z2625,(R (R Z3903 u72 72) u96 96)⟩,⟨Z677,(R u36 Z1774 36),(R u120 Z2906 120),Z4043⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2076 57),(R u62 Z3167 62),Z4141⟩,⟨(R u57 Z1248 57),(R u62 Z2343 62),Z3517,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1331,Z2420,Z3612⟩,⟨Z476,(R u79 Z1591 79),(R u36 Z2667 36),(R Z3951 u78 78)⟩,⟨Z901,(R u37 Z1879 37),(R u121 Z2938 121),(R Z4069 u96 96)⟩,⟨(R u85 Z1069 85),Z2166,Z3260,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1388 u92 92),Z2537,Z3752⟩,⟨Z532,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),(R Z3999 u112 112)⟩,⟨Z941,(R u101 Z1932 101),(R u121 Z3028 121),Z4089⟩,⟨Z1129,Z2219,Z3352,Z1129⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1488 85),Z2592,Z3823⟩,⟨(R u79 Z557 79),Z1732,(R Z2829 u56 56),Z4027⟩,⟨Z972,(R u101 Z1996 101),(R Z3104 u92 92),Z4125⟩,⟨Z1190,(R u101 Z2310 101),Z3449,Z1190⟩⟩,⟨⟨(R u1 Z408 1),(R u62 Z1520 62),Z2641,(R Z3908 u72 72)⟩,⟨(R u79 Z776 79),Z1785,(R u120 Z2910 120),Z4049⟩,⟨Z1018,(R u121 Z2096 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4147⟩,⟨(R u121 Z1265 121),Z2347,Z3524,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1338 u92 92),(R u79 Z2426 79),Z3641⟩,⟨(R Z480 u12 12),Z1597,(R u120 Z2678 120),(R Z3955 u78 78)⟩,⟨Z920,(R u101 Z1891 101),(R u121 Z2942 121),(R Z4073 u96 96)⟩,⟨(R u21 Z1077 21),Z2170,(R u120 Z3295 120),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1392 u92 92),Z2551,Z3756⟩,⟨(R u76 Z541 76),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4007⟩,⟨Z945,(R u37 Z1959 37),(R u121 Z3038 121),Z4098⟩,⟨(R u21 Z1140 21),Z2252,Z3415,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u62 Z1504 62),Z2607,Z3866⟩,⟨(R u76 Z600 76),Z1758,(R u120 Z2839 120),Z4034⟩,⟨Z984,(R u36 Z2022 36),(R u62 (R u57 Z3112 57) 62),Z4130⟩,⟨Z1199,(R u62 Z2332 62),Z3493,Z1199⟩⟩,⟨⟨(R u1 Z417 1),Z1554,Z2645,(R Z3913 u72 72)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R u57 Z2926 57),Z4054⟩,⟨(R Z1039 u92 92),Z2112,Z3211,Z4153⟩,⟨(R u121 Z1277 121),Z2382,Z3551,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1352,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z495,Z1608,(R u120 Z2686 120),Z3982⟩,⟨Z925,(R u101 Z1901 101),(R u121 Z2974 121),Z4081⟩,⟨(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),(R (R Z2565 u58 58) u178 178),Z3773⟩,⟨(R u79 (R u76 Z545 76) 79),Z1712,(R Z2776 u56 56),Z4017⟩,⟨Z957,(R u37 Z1970 37),Z3052,(R Z4115 u112 112)⟩,⟨(R u85 Z1156 85),(R (R Z2270 u100 100) u112 112),Z3424,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1512,(R (R Z2616 u59 59) u179 179),(R Z3899 u72 72)⟩,⟨(R (R Z639 u5 5) u15 15),(R u36 Z1770 36),Z2858,Z4039⟩,⟨Z990,Z2064,(R u121 Z3144 121),(R Z4135 u112 112)⟩,⟨Z1235,(R u62 Z2339 62),Z3501,Z1235⟩⟩,⟨⟨(R u65 Z441 65),Z1562,(R u36 Z2650 36),(R Z3942 u78 78)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1830 36),(R u121 Z2930 121),Z4058⟩,⟨(R u21 Z1046 21),Z2126,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4166⟩,⟨Z1293,Z2388,Z3560,Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3608⟩,⟨Z465,(R Z1577 u15 15),(R u36 Z2661 36),(R Z3947 u78 78)⟩,⟨Z898,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2935 121),(R Z4065 u96 96)⟩,⟨(R u85 Z1061 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3252,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3703⟩,⟨(R Z510 u78 78),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨Z932,(R u37 Z1910 37),(R u121 Z2982 121),(R Z4086 u112 112)⟩,⟨(R u85 Z1107 85),Z2207,Z3326,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),Z2589,Z3816⟩,⟨Z554,(R u36 Z1727 36),Z2806,Z4023⟩,⟨Z969,(R Z1983 u167 167),(R Z3101 u92 92),Z4121⟩,⟨Z1182,(R u37 Z2290 37),Z3443,Z1182⟩⟩,⟨⟨(R Z272 u5 5),Z1517,Z2630,(R Z3904 u72 72)⟩,⟨Z690,(R u36 Z1775 36),(R u120 Z2907 120),Z4044⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2080 57),(R u62 Z3168 62),Z4142⟩,⟨(R u57 Z1251 57),Z2344,Z3519,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1335 u92 92),(R u79 Z2421 79),Z3613⟩,⟨Z477,Z1592,(R u120 Z2674 120),(R (R Z3952 u78 78) u112 112)⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u85 Z1073 85),Z2167,Z3261,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1389 u92 92),Z2541,Z3753⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),(R Z4000 u112 112)⟩,⟨Z942,(R u101 Z1936 101),(R u121 Z3029 121),Z4092⟩,⟨(R u21 Z1130 21),Z2220,Z3357,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,Z2593,Z3824⟩,⟨Z558,Z1737,(R Z2830 u56 56),Z4028⟩,⟨Z980,Z2011,Z3105,Z4126⟩,⟨Z1193,(R u101 Z2316 101),Z3488,Z1193⟩⟩,⟨⟨(R u1 Z411 1),Z1521,Z2642,(R (R Z3909 u72 72) u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u57 Z2923 57),(R Z4050 u96 96)⟩,⟨(R Z1036 u92 92),(R u121 Z2100 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4148⟩,⟨(R u121 Z1268 121),(R u62 Z2348 62),Z3525,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1339,(R u79 Z2427 79),Z3661⟩,⟨(R Z481 u12 12),(R u79 Z1598 79),(R u120 Z2680 120),(R Z3956 u78 78)⟩,⟨Z922,(R u101 Z1895 101),(R u121 Z2943 121),(R Z4074 u96 96)⟩,⟨(R u21 Z1078 21),Z2183,(R (R (R Z3313 u96 96) u112 112) u126 126),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1393,Z2560,Z3757⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1698 65) 101),Z2753,Z4008⟩,⟨Z946,(R u37 Z1960 37),(R u121 Z3039 121),Z4101⟩,⟨(R u21 Z1142 21),(R u76 Z2253 76),Z3417,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R u62 Z1507 62),Z2610,Z3868⟩,⟨(R u80 (R u76 Z604 76) 80),(R Z1760 u100 100),(R u120 Z2841 120),(R Z4035 u96 96)⟩,⟨Z985,Z2026,(R u57 Z3117 57),Z4132⟩,⟨(R Z1206 u56 56),Z2333,Z3495,(R Z1206 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1557,Z2646,(R Z3915 u72 72)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),(R u57 Z2927 57),Z4055⟩,⟨(R Z1040 u92 92),Z2117,Z3227,Z4157⟩,⟨(R u121 Z1280 121),Z2383,Z3553,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1353,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨(R u76 Z499 76),(R (R (R Z1627 u16 16) u28 28) u160 160),Z2688,Z3984⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),Z4082⟩,⟨(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1458 21),(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨(R u76 Z546 76),(R u36 Z1723 36),(R u120 Z2791 120),Z4018⟩,⟨Z959,(R u37 Z1971 37),Z3083,Z4116⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3425,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u62 Z1513 62),(R (R Z2618 u59 59) u179 179),(R Z3900 u72 72)⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1771 36),(R u120 Z2887 120),Z4040⟩,⟨Z992,(R u57 Z2067 57),(R u121 Z3150 121),(R Z4136 u112 112)⟩,⟨(R u57 Z1239 57),Z2340,Z3503,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z446 65),Z1566,Z2651,(R Z3943 u78 78)⟩,⟨Z883,(R u36 Z1831 36),(R u121 Z2931 121),Z4059⟩,⟨(R u21 Z1050 21),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩,⟨Z1294,Z2390,Z3598,Z1294⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
