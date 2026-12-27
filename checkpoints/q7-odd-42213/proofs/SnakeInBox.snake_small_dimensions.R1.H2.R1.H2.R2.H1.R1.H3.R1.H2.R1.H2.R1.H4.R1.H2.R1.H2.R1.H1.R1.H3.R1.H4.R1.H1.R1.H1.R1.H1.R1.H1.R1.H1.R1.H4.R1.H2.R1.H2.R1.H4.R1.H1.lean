import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2755682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033663516) (lf 57349) (lf 57349)) (lf 1859747) (lf 680003) (lf 7047274537)) (node (node (lf 1677860873) (lf 125357211287616) (lf 1677860873) (lf 1677860873)) (lf 385069) (lf 6241787981) (lf 2023603)) (node (lf 29139004465157) (lf 106114751783057) (lf 9003002018649834406084) (lf 3162371)) (node (lf 972865490711134356) (lf 16845856923) (lf 121510330736797) (lf 3244369))) (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 125908377247941) (lf 1925227)) (node (node (lf 112710479126669) (lf 876611) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 6376005711) (lf 2040055)) (node (lf 99516339658901) (lf 11289668610479358230546) (lf 8191327264458147414166) (lf 3326229)) (node (lf 88521223348365) (lf 4094074909) (lf 1008928926708973774) (lf 3285391))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 11745435815) (lf 127008023109831) (lf 1067481769849749676)) (node (node (lf 2951695233922430500872) (lf 15034138710) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8707709976289488437388) (lf 5436448785) (lf 17114816699)) (node (lf 5838675991) (lf 32988905898004) (lf 1008925627905638552) (lf 3195179)) (node (lf 423372451980951566) (lf 69823350956079) (lf 486445941139456068) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 468396903785332744) (lf 647245) (lf 1908913)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 14698586323) (lf 69826371108926)) (node (lf 17593863946260) (lf 135251876954262) (lf 16846119067) (lf 3178821)) (node (lf 123705863938193) (lf 292768064666468384) (lf 495453140528414790) (lf 15033630744)))) (node (node (node (node (lf 548883) (lf 15771861020) (lf 548883) (lf 548883)) (lf 29139809902597) (lf 1728707) (lf 8121032745)) (node (node (lf 84122371432583) (lf 136352327729216) (lf 84122371432583) (lf 84122371432583)) (lf 876603) (lf 7315628109) (lf 1859763)) (node (lf 83417800140907063963435012) (lf 11879686313) (lf 9003002017000365523092) (lf 3252619)) (node (lf 1269787) (lf 35738222026781) (lf 69825364451415) (lf 3178845))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 954875284410613892) (lf 1007723)) (node (node (lf 918828892453707908) (lf 16643981379) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 5302181903) (lf 16577781975)) (node (lf 117110136316053) (lf 1532083) (lf 9076798001593970114710) (lf 3326241)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 15101305049) (lf 3187075))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 15503532199) (lf 963883583311200390) (lf 13503584176538450182222)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449485359) (lf 15101206733) (lf 8255152189)) (node (lf 10268893331) (lf 846776247694688404) (lf 1794139) (lf 3178801)) (node (lf 4362346525) (lf 12953575611) (lf 125909316706469) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 15033860148) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 1695949) (lf 1007667)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 14698569875) (lf 9408965512754617893054)) (node (lf 88520954929301) (lf 4228358203) (lf 6241869853) (lf 3211591)) (node (lf 123708011454617) (lf 35738289045536) (lf 131407143297191) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 6778626117) (lf 16712016103)) (node (node (lf 92919001325701) (lf 14362001475) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 14832771277) (lf 16712114389)) (node (lf 83418980840616371454885892) (lf 12953460905) (lf 52232641372183) (lf 3350935)) (node (lf 120407060603027) (lf 35738221977645) (lf 6376054863) (lf 3309923))) (node (node (node (lf 9463472261) (lf 15302156388) (lf 9463472261) (lf 9463472261)) (lf 8412526037914533249156) (lf 5839118407) (lf 2056427)) (node (node (lf 113809185431687) (lf 117661971955796) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 14027448519) (lf 1121531563521933528)) (node (lf 117110136283269) (lf 33538661834789) (lf 136904298930391) (lf 3260709)) (node (lf 4228128791) (lf 106115557073053) (lf 6913040483) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 15033761832) (lf 4764917767) (lf 4764917767)) (lf 15503515783) (lf 4765294601) (lf 16040911055)) (node (node (lf 1543675923) (lf 15436873830) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 1728595) (lf 8188035132)) (node (lf 14429659287) (lf 9002857884217955877012) (lf 8255168603) (lf 3326257)) (node (lf 18143888220177) (lf 140200686117039) (lf 8707908163813707907236) (lf 10939990040))) (node (node (node (lf 1140924423) (lf 15772057652) (lf 1140924423) (lf 1140924423)) (lf 97318121808009) (lf 1695939) (lf 67076786634802)) (node (node (lf 46731190509587) (lf 17047576702) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 51132995510293) (lf 2089185)) (node (lf 119307817394327) (lf 4228341811) (lf 6241755165) (lf 3162443)) (node (lf 1335331) (lf 12953575601) (lf 9076870068535266164902) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 6778560517) (lf 15638241449)) (node (node (lf 42333143965709) (lf 15301640259) (lf 42333143965709) (lf 42333143965709)) (lf 1532067) (lf 15906611405) (lf 16443416757)) (node (lf 99516339626131) (lf 1466419) (lf 51682885550102) (lf 3178773)) (node (lf 33537319477269) (lf 4362575917) (lf 123710025162959) (lf 3309933))) (node (node (node (lf 10000375941) (lf 1335403) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 6912794631) (lf 7315497005)) (node (node (lf 44533509398543) (lf 14227955796) (lf 44533509398543) (lf 44533509398543)) (lf 15906218149) (lf 13893165199) (lf 1007675)) (node (lf 1237015) (lf 32988906012708) (lf 123709622493337) (lf 3227943)) (node (lf 4228079639) (lf 1564735) (lf 1876069) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 43985163288584) (lf 9372022478413690945710)) (node (node (lf 3422740499) (lf 17047486590) (lf 3422740499) (lf 3422740499)) (lf 11879702671) (lf 6107619411) (lf 69826438225983)) (node (lf 1253401) (lf 16577257623) (lf 16846135515) (lf 3309875)) (node (lf 10625612834976674545680) (lf 1581121) (lf 1892455) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 1925339) (lf 2007251)) (node (lf 46731190542357) (lf 11215908654132681342992) (lf 50583239688212) (lf 2040001)) (node (lf 119307280490633) (lf 16845873339) (lf 121510733455517) (lf 3293515)) (node (lf 811043) (lf 869299194305052832) (lf 7047274597) (lf 10469531676))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (lf 1351717) (lf 811075) (lf 8121032805)) (node (node (lf 2751602697) (lf 126456722931776) (lf 2751602697) (lf 2751602697)) (lf 483373) (lf 7315529805) (lf 2056419)) (node (lf 46731190509573) (lf 11879702673) (lf 8117540287063797563540) (lf 3187075)) (node (lf 972861642219094152) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3293521))) (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 117111747289221) (lf 893035)) (node (node (lf 112711552868493) (lf 1925187) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 7449747535) (lf 17114783975)) (node (lf 117108525703317) (lf 1482931) (lf 9076798002144061571222) (lf 3293467)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 1144037465621479630) (lf 3309935))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 118211393151111) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719399) (lf 1513254010252525584) (lf 16846119099)) (node (lf 47830433718279) (lf 99517816152213) (lf 1117012018962530456) (lf 3244331)) (node (lf 1318945) (lf 8523358271) (lf 486445941139456036) (lf 15033565200))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (lf 468400752277372936) (lf 745549) (lf 1071986469257216176)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 14295916691) (lf 17114816735)) (node (lf 13745371906056) (lf 135252682260630) (lf 1810525) (lf 3227973)) (node (lf 123708011454621) (lf 35738289143856) (lf 495453140528414758) (lf 125354526933016)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 1859779) (lf 15638257893)) (node (node (lf 92919001325703) (lf 139650862661696) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 7315496973) (lf 1728691)) (node (lf 83418980732527781374738436) (lf 106114751766673) (lf 9003002018649834291348) (lf 3260675)) (node (lf 6107144219) (lf 4362575931) (lf 6376087639) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1835043) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 1026932878448541828) (lf 1941739)) (node (node (lf 1140973575) (lf 16644595832) (lf 1140973575) (lf 1140973575)) (lf 7315365933) (lf 7449862223) (lf 2023655)) (node (lf 99516339626117) (lf 1466515) (lf 123709622509781) (lf 3178789)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 15101272273) (lf 3219847))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 1035941177349128326) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 123709085556881) (lf 7315628093)) (node (lf 118207768879251) (lf 1098981675319574692) (lf 6376104027) (lf 3211569)) (node (lf 2214797329) (lf 140200686117051) (lf 128108474179749) (lf 139647641436176))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824393) (lf 1679555) (lf 811091)) (node (node (lf 15944596496403) (lf 139653412798566) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 8043744303020015894674) (lf 2089209)) (node (lf 84122774184073) (lf 4094124083) (lf 6241820749) (lf 3227975)) (node (lf 123708011454609) (lf 35738154827808) (lf 9076870068535266394310) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 5167947781) (lf 15638257833)) (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 14832738501) (lf 16712114357)) (node (lf 86321931657363) (lf 11879653521) (lf 51682885648454) (lf 3293449)) (node (lf 119859250954395) (lf 35738221977629) (lf 8523604055) (lf 3342691))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 6912860231) (lf 1941613)) (node (node (lf 113811198713999) (lf 15034122324) (lf 113811198713999) (lf 113811198713999)) (lf 15906250925) (lf 14966989007) (lf 2056315)) (node (lf 6641530511650192507012) (lf 33538661834773) (lf 123709622509721) (lf 3309861)) (node (lf 6375612439) (lf 103915996946589) (lf 106993846205060452603936802) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 5436399625) (lf 16040911023)) (node (node (lf 1812111379) (lf 1835115) (lf 1812111379) (lf 1812111379)) (lf 4058562945784431820814) (lf 5839167571) (lf 67077457805372)) (node (lf 14429642899) (lf 1098981675319459988) (lf 8255135771) (lf 3162419)) (node (lf 35736342732825) (lf 17114325179) (lf 9003056068993060733092) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289417) (lf 1794255) (lf 2023669)) (node (node (lf 46732801122323) (lf 139654620758136) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 50583239802948) (lf 2089153)) (node (lf 119307280507017) (lf 4501284810151336230938) (lf 12839352759550854397980) (lf 3195211)) (node (lf 303139) (lf 12953575585) (lf 9076870067985174806694) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 55531042086981) (lf 136904835899561)) (node (node (lf 9887797121271134789636) (lf 15302418532) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925307) (lf 15906480269) (lf 1117027413064843444)) (node (lf 117108525670547) (lf 3959857203) (lf 119311441649815) (lf 3227925)) (node (lf 51129505521685) (lf 4362575901) (lf 140202833862871) (lf 3342701))) (node (node (node (lf 11074117765) (lf 1925283) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 56630687948871) (lf 13429720636300764741676)) (node (node (lf 44532435656713) (lf 15772319828) (lf 44532435656713) (lf 44532435656713)) (lf 12684992653) (lf 14966972559) (lf 8523833435)) (node (lf 1677910035) (lf 32988906012692) (lf 136903762026649) (lf 3309863)) (node (lf 6375858199) (lf 4362592315) (lf 59930162520101) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 57179302821896) (lf 1958125)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 5839151123) (lf 69827176546398)) (node (lf 13745439023113) (lf 104465551376534) (lf 14832853147) (lf 3178813)) (node (lf 88521223381137) (lf 35738356260913) (lf 61029808365639) (lf 13087473688))) (node (node (node (lf 1677795333) (lf 116561118134336) (lf 1677795333) (lf 1677795333)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 2007219)) (node (lf 29138736029701) (lf 106114751783081) (lf 121510599237781) (lf 16711950529)) (node (lf 119307817394313) (lf 12819325083) (lf 123709890928845) (lf 3342667)) (node (lf 1351843) (lf 1597507) (lf 57731273498665) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 29140078370853) (lf 1614019) (lf 66527500738601)) (node (node (lf 2751668233) (lf 12885778496) (lf 2751668233) (lf 2751668233)) (lf 876589) (lf 6241755205) (lf 2056371)) (node (lf 46732801187861) (lf 106114751766697) (lf 9003002018649834406036) (lf 3195139)) (node (lf 972865490711134344) (lf 1548349) (lf 1008927827197264028) (lf 3342673))) (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 125907840311429) (lf 909419)) (node (node (lf 112710479093893) (lf 1597547) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 6375989319) (lf 17114783959)) (node (lf 99516071190661) (lf 12550840499) (lf 9076770979996205891734) (lf 3326235)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 15101321425) (lf 3342703))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 15101206735) (lf 1144052309766652090)) (node (lf 5838659603) (lf 103915996881045) (lf 1117015867454570648) (lf 3309867)) (node (lf 2214830105) (lf 8523341883) (lf 468429893160960036) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 468400752277356552) (lf 647235) (lf 1007715)) (node (node (lf 14161240211) (lf 15435915366) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 14698602707) (lf 17114816703)) (node (lf 17593863946248) (lf 1107989973884518550) (lf 6241869909) (lf 3293509)) (node (lf 106113677861009) (lf 35738289143840) (lf 468430992672604198) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 1613893) (lf 136904835916005)) (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 3984911095072614285324) (lf 9224480056518695862450)) (node (lf 83418980840616371656237074) (lf 12953460909) (lf 1761367) (lf 3293443)) (node (lf 10404369013426366930962) (lf 4094124085) (lf 8523604059) (lf 3162467))) (node (node (node (lf 4630814725) (lf 1835171) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855906) (lf 1026937276495052932) (lf 1958123)) (node (node (lf 5301739535) (lf 17046683715) (lf 5301739535) (lf 5301739535)) (lf 11879686309) (lf 7449731087) (lf 2023639)) (node (lf 117108525670533) (lf 12550824083) (lf 136903762043093) (lf 3195173)) (node (lf 6375612443) (lf 106115557138605) (lf 8302034753247350751392) (lf 83572547584016))) (node (node (node (lf 4764852231) (lf 116559507521576) (lf 4764852231) (lf 4764852231)) (lf 11745419399) (lf 5436399685) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154436111) (lf 14027432081) (lf 8188166236)) (node (lf 10268893319) (lf 1098981675319574676) (lf 8255152219) (lf 3244337)) (node (lf 4362346521) (lf 12953575599) (lf 9003074085041039229124) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 1794253) (lf 811059)) (node (node (lf 29138736029715) (lf 16644923512) (lf 29138736029715) (lf 29138736029715)) (lf 26941189333009) (lf 1744981) (lf 17114800353)) (node (lf 119307280507029) (lf 4094124059) (lf 51132995575837) (lf 3293511)) (node (lf 1008911880453062808) (lf 106115691421857) (lf 9076870068535266394278) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 6778691653) (lf 136904835915945)) (node (node (lf 756683911430455428) (lf 1835075) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532079) (lf 15906480325) (lf 16443547861)) (node (lf 99516071190675) (lf 12953460881) (lf 51682885648406) (lf 3244301)) (node (lf 119859250946194) (lf 4362575925) (lf 8523604047) (lf 3178861))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 6912925767) (lf 7315693645)) (node (node (lf 113261375774854) (lf 125358553464916) (lf 113261375774854) (lf 113261375774854)) (lf 12684992677) (lf 14966972615) (lf 1040507)) (node (lf 7822122132367603810436) (lf 29140480991253) (lf 136903762043033) (lf 3326245)) (node (lf 6375612431) (lf 864795044787683500) (lf 15504023779) (lf 92368640737296))) (node (node (node (lf 2582715319200744800263) (lf 126455112319016) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1384489) (lf 5436383241) (lf 140203773452495)) (node (node (lf 3422724115) (lf 1925344) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 6107603027) (lf 7248511036)) (node (lf 14429642887) (lf 12819161239) (lf 4501428942933745877018) (lf 3227955)) (node (lf 35736342732817) (lf 17114325167) (lf 9003074083391570215076) (lf 98966247473176))) (node (node (node (lf 1677795335) (lf 139650057355316) (lf 1677795335) (lf 1677795335)) (lf 792726454291169416) (lf 1925327) (lf 2056437)) (node (lf 15944596496389) (lf 35737416572945) (lf 50583239802900) (lf 17114603713)) (node (lf 88520954912905) (lf 12819341499) (lf 123709890978005) (lf 3244363)) (node (lf 319523) (lf 12953559217) (lf 1908841) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 55531042021381) (lf 16712016041)) (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 1695823) (lf 16712130791)) (node (lf 117110136283283) (lf 3557187603) (lf 122609976533143) (lf 3277077)) (node (lf 51131384569877) (lf 33538661785629) (lf 140202699612375) (lf 3211631))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (lf 10846892702916925472774) (lf 56630687883271) (lf 15906676941)) (node (node (lf 44533509398537) (lf 136353669906516) (lf 44533509398537) (lf 44533509398537)) (lf 15906349229) (lf 16040714383) (lf 8523833403)) (node (lf 47830433718291) (lf 29140413874196) (lf 136904298930329) (lf 3326247)) (node (lf 279240770828025870) (lf 69823350956091) (lf 55531981545509) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 468400752277372964) (lf 57179973926920) (lf 1958097)) (node (node (lf 12013707411) (lf 15301697636) (lf 12013707411) (lf 12013707411)) (lf 11745419407) (lf 102157552558725185994768402) (lf 69827176546366)) (node (lf 18143619768329) (lf 135252682358950) (lf 16846151899) (lf 3326269)) (node (lf 106113677893785) (lf 35738356162593) (lf 56631493189671) (lf 116558433779736))) (node (node (node (lf 2751537157) (lf 117660629778496) (lf 2751537157) (lf 2751537157)) (lf 1044931881915957384) (lf 1679437) (lf 2023651)) (node (lf 46730922074117) (lf 97318524493969) (lf 119311307415701) (lf 1843393)) (node (lf 720660063086346376) (lf 16845889723) (lf 123709890928797) (lf 3178833)) (node (lf 1368227) (lf 565315) (lf 8121032807) (lf 116558702215196))))) (node (node (node (node (node (lf 548871) (lf 10469859356) (lf 548871) (lf 548871)) (lf 55528357437477) (lf 1630403) (lf 7047258153)) (node (node (lf 79790579942186610048679940) (lf 15772155968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483375) (lf 7315497029) (lf 1859795)) (node (lf 46732801122309) (lf 97318390276241) (lf 9002984002601856041108) (lf 3227907)) (node (lf 972865490711117960) (lf 35738222026805) (lf 1826911) (lf 3277139))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 125908377182341) (lf 876643)) (node (node (lf 918828891648401540) (lf 1925315) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 7449731143) (lf 2089207)) (node (lf 117108257235077) (lf 12148170899) (lf 9076798002144061472918) (lf 3244321)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 15101321377) (lf 3252619))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (lf 11342766215) (lf 1035945575865442498) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719375) (lf 123709085573265) (lf 8255283293)) (node (lf 5838659591) (lf 134702322458773) (lf 1117015867454554264) (lf 3326251)) (node (lf 2214830097) (lf 8523341871) (lf 486445941139210276) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 14430134419) (lf 17114587327)) (node (lf 17593863929864) (lf 1531963) (lf 51133398294557) (lf 3342661)) (node (lf 123705863905425) (lf 292768064666468384) (lf 495453140528185382) (lf 10201423896)))) (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 5704884293) (lf 128108608659625)) (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 14027432133) (lf 16712114405)) (node (lf 83418980840614172431630340) (lf 106114751733905) (lf 52232641470535) (lf 3326211)) (node (lf 102814874558611) (lf 4094124061) (lf 69825364418639) (lf 3228003))) (node (node (node (lf 2508919334607006007301) (lf 15301640227) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8412490009117514285188) (lf 1630279) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 17047249022) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 4058707078566841466894) (lf 2039929)) (node (lf 117110136348821) (lf 1482805) (lf 119311441764505) (lf 3227941)) (node (lf 2214780943) (lf 106115557138589) (lf 1859683) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 15503581351) (lf 7047012421) (lf 17114718439)) (node (node (lf 1204243) (lf 15302656100) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 15101206673) (lf 8188166204)) (node (lf 118207768879239) (lf 1098977826827436180) (lf 6376087635) (lf 3309873)) (node (lf 4362346513) (lf 17114341567) (lf 9003074085041039229092) (lf 10200834072))) (node (node (node (lf 13745036271623) (lf 12080472116) (lf 13745036271623) (lf 13745036271623)) (lf 128104447402121) (lf 1925325) (lf 679987)) (node (node (lf 46730922074131) (lf 17046683755) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622097) (lf 51132995624981) (lf 17114800321)) (node (lf 88520954929289) (lf 8254890043) (lf 6241820701) (lf 3342663)) (node (lf 1008911880453062800) (lf 12953575613) (lf 9076843046387410583718) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 88255274414894044026257412) (lf 5704818693) (lf 16712016101)) (node (node (lf 756688309476966532) (lf 1835203) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925295) (lf 13758931085) (lf 16443547829)) (node (lf 117108257235091) (lf 7084346957107568115856) (lf 47834259308566) (lf 3326223)) (node (lf 1286173) (lf 35738221912093) (lf 123710025195735) (lf 3244397))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 5839052807) (lf 7315693613)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 16040714439) (lf 1007707)) (node (lf 7822230218758660702340) (lf 33538661720085) (lf 136904298930389) (lf 3211559)) (node (lf 6375858209) (lf 864795044787617948) (lf 8634112179769926238370) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 22542605918217) (lf 57179973926980) (lf 140203773255855)) (node (node (lf 1812127763) (lf 16644833400) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 5704933395) (lf 2089087)) (node (lf 963853893275631750) (lf 16577454231) (lf 14967087323) (lf 3277107)) (node (lf 35736342700049) (lf 1144019871287689390) (lf 9003074085041038983332) (lf 105563317338136))) (node (node (node (lf 2751537159) (lf 12885450816) (lf 2751537159) (lf 2751537159)) (lf 1044931881915957412) (lf 1794243) (lf 2007267)) (node (lf 29139004497941) (lf 11215841098488869093392) (lf 46734747664404) (lf 2040033)) (node (lf 119307817394325) (lf 12685107355) (lf 123709890977949) (lf 3260747)) (node (lf 417827) (lf 12953559201) (lf 66527500755045) (lf 105563585773596)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 97926681115943859833552900) (lf 1117020816129425576)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 5436465223) (lf 16712130775)) (node (lf 86321931657349) (lf 3959840787) (lf 9076798002144061571270) (lf 3293461)) (node (lf 103914386186381) (lf 4094074925) (lf 140202699579599) (lf 3244399))) (node (node (node (lf 11074183301) (lf 16644333688) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 15906676909)) (node (node (lf 44533509529617) (lf 139652204838996) (lf 44533509529617) (lf 44533509529617)) (lf 15906218125) (lf 1712209) (lf 8255135803)) (node (lf 1677910023) (lf 270245118056103956) (lf 1117015867454570708) (lf 3162411)) (node (lf 423372451980984334) (lf 4362592303) (lf 59930162274341) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 3837138962656239321096) (lf 57179973910536) (lf 1958065)) (node (node (lf 14161191059) (lf 15772450916) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 14430150867) (lf 69827176415294)) (node (lf 18143619751945) (lf 135252682358934) (lf 14698569883) (lf 3350935)) (node (lf 123705863938201) (lf 35738221944865) (lf 61029808136231) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 15033958464) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915941000) (lf 5436448837) (lf 2023635)) (node (lf 46732801155093) (lf 11879702697) (lf 134705007206597) (lf 139654621561024)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 123709890863261) (lf 3211601)) (node (lf 1466531) (lf 581699) (lf 66527500754985) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd8a47ac4350a25 0xd4a1adc35b0d02 0xecc1a4c3490cf6 0xd7a112c12b044a) (w 0x87c1a443538646 0x1ad436f43638256 0x23e6269851491ef 0x23ee15a82b70345)) (q (w 0x23f6366866709e5 0xf2e1e583d10539 0x29a1e8c6670dbd 0xebc1a640a7892e) (w 0x125c24981a891ff 0x174433b85d68353 0x9ae13583f88ba3 0x175e34086890bd9))) (q (q (w 0x6940d583770329 0x240e33785149203 0x140e28586790a05 0x148a285c4d309e9) (w 0x1ad436849058d4a 0x148433f8526920f 0x149e2d885e08a43 0x1dca484c1290a09)) (q (w 0x19ac2e2490b8f56 0x243e33386da921b 0x1a6448449118a26 0x88446f829c9213) (w 0x233a489c1fb0432 0x86414e49158bee 0x1fd409487fc922f 0x246e340834c9233)))) (q (q (q (w 0x22fa182c3050539 0x1de248ec8750252 0xa2c23387450f16 0x24861238360923f) (w 0x474491c3270699 0x12a42568910924b 0x12b610c83488953 0x1d1a488c3b906bd)) (q (w 0x14923a3c28b0e22 0x1412493c6b10cf2 0x1a9c1af492989be 0x24b6123835a9257) (w 0xfa2497c66d0b89 0x48c43249318772 0xd3248cc9190242 0x24d634c89338646))) (q (q (w 0x7a49bc2ad0539 0x17c2455c83f1156 0x24ee12489398d56 0xa7249ec24106b5) (w 0x7a442f493f87a6 0x7a443d494190d2 0x7a443e49439166 0x77443f49459182)) (q (w 0x7f413d494783be 0x134c27b494983f6 0x25360ef817e9297 0x253e33f868b06c1) (w 0x13da4a8c6a706c1 0x1d1414549538cde 0x25561e885148e8b 0x7fc4abc6ad06c1))))) (q (q (q (q (w 0x52400f495983fa 0x1b424adc8af029a 0x18cc331495d8ac6 0x2586074818292bf) (w 0x1a324b1c11f030d 0x242c3ce49658d86 0x259e325890b88ce 0xfa24b4c20304b9)) (q (w 0x1e9c383496b8786 0x25be005874312db 0x1dd24b8c3c311ed 0x25b6233800b12da) (w 0x170a48bc917069d 0xc8c1a749738cca 0x25de20a84f292eb 0x3124bcc3850699))) (q (q (w 0x82c2e2497b8142 0x1c3e388870e92fb 0x1702388c32701cd 0x1a324bfc4f30cd6) (w 0x260e36189818652 0x464491498589ca 0x261e105825c9247 0x25c24c4c3290539)) (q (w 0xe54368498b8b0e 0x17124c7c6b5131b 0x22024c8c20b0c0e 0x18f42e64993882a) (w 0x265e360829c932b 0x1b3a4ccc39507d5 0x4e40b2499b8c66 0x267e3038260933b)))) (q (q (q (w 0x1fd24d0c20b010a 0x1c1c00549a381f2 0x19bc27a47078e12 0x269634785cc8e13) (w 0x116a384c7090679 0x105422d49a78c0e 0x26ae04286071353 0x269a4b2c4e512c9)) (q (w 0x105443549a7810a 0x26be3a387a4935b 0xd7a4d8c4870d99 0x26ce0fe824f1312) (w 0xd2a4dac0430859 0x21413149b78646 0x26ee1be868c9373 0x3324dec6f910bd))) (q (q (w 0x25bc145430f861e 0x26fe11389b692df 0xe5407f86690675 0x26364238845131a) (w 0xa2a4e0c6eb1115 0x199c36647438e86 0x19942e049c389ea 0x271e042845a938b)) (q (w 0xa723bac77508cd 0xeac14e49c9874e 0x221c3fb89cb8766 0x1a141bc8916939b) (w 0x199c36849178c62 0x59a4e8c4f3139f 0xfc1a649d380da 0x275e15a834c93ab)))))) (q (q (q (q (q (w 0x268a4ecc0ff0679 0x27c16049a381fe 0x21404087b48583 0x277633486de93b7) (w 0x1c0638187010015 0x582381c0e30d19 0x18c44cb49df8282 0x27860748160932f)) (q (w 0xef44d749e38272 0x1b6c36f82d10c96 0x267e105899e935f 0x279607485630a09) (w 0x5924f3c4270ba5 0x3ec0b349e9810a 0x266e1ca899a93d7 0x322224c4070891))) (q (q (w 0x19a436849ed813e 0xd7a4f8c33b13df 0x14b435849f38632 0x138c195868c93eb) (w 0x27e6124884693ef 0xf5a4fdc08d0189 0x1a4435849fd831e 0x14d435849ff8a76)) (q (w 0x280e082833a9403 0x13ca502c3950671 0x137c2914a079326 0xe041bf868c9413) (w 0xe0616e80c286ff 0xed24fdc09d13f5 0x4e428b4a0b86ee 0x283e1d087f6941b)))) (q (q (q (w 0x2722508c3851265 0xad41db49c9875a 0x174c24a85ce9427 0x285e2068502942b) (w 0x141a50cc6f711b1 0x74c1f54a1b89be 0x1bac50c4a1d8736 0x28861e186de943f)) (q (w 0x15bc3684a238b26 0x170a513c3a1144b 0x142a514c33d0cda 0x28b60828a2b8ade) (w 0x2d24fac69113e9 0x5c0ab4a2f85ba 0x164c28c4a318036 0x19ac2f04a33886a))) (q (q (w 0x15bc27a4a358a2e 0xa3414783d6946f 0x3c00681569473 0x28f604f81aa9477) (w 0xeda51fc67b06b9 0x166428f4a4186ea 0x27564ea89b69487 0x165c28f4a458646)) (q (w 0x139c2924a4789ca 0x13da524c6ad02a6 0x22aa525c415121a 0xec414e4a4d82a6) (w 0x264c27b43a98752 0x294635a8a24949f 0x294e033806906c1 0x26dc06d803f1155))))) (q (q (q (q (w 0x247a52ac323069a 0x179252bc6450c8e 0x16d42f64a598cd6 0x297616d825294b7) (w 0x297e345894f06be 0x2972530c05b0309 0x14941b0835f14a6 0xd41a74a5d82a2)) (q (w 0x2562531c125030e 0x297652e8a6582a2 0x7f416a814d04a5 0x17ca533c35d06be) (w 0x23da534c643085e 0xcc0c04a6b8772 0x1a3c3584a6d830a 0xd341ba8a1294df))) (q (q (w 0x4841a44a13869e 0x10542b784f294e3 0x29d6127835c94e7 0xd7253bc4350a31) (w 0x282253cc6a7079e 0x10342e24a7b8a56 0xcc01a834894fb 0x2a0632185ea94ff)) (q (w 0x23da541c5330309 0x10d428b4a858b26 0x24de16b8936950f 0x23e2544c1290a0d) (w 0x1a241a54a8b8b26 0x1a241a74a8d8cee 0x137c5444a8f8cee 0x126c0544a918d32)))) (q (q (q (w 0x1c3e387800a9527 0x17ba54ac6a30bd9 0x2a5e2da860b0d52 0x117a159c2b30ba9) (w 0x2a2c4644a998106 0xd8254dc13902a2 0x10d42f34a9d84a2 0x2a861ba83d6953f)) (q (w 0xeda49fc3d5127d 0x8a41a74aa3852a 0xb7c1ae4aa58d2e 0xd4c16d836085bf) (w 0x16c42f14aa78646 0x29d63558a749553 0x2a82555c6ab06a5 0xd3a556c353154e))) (q (q (w 0x166c48249d793ae 0x2abe1dc835a920b 0x2942558c3790d19 0x24fc1a94ab38736) (w 0x2ade26780cc956b 0x10d455cc5b10bc9 0x2af635a8a229577 0x2ab61918aad0699)) (q (w 0xd4a55ac6a71569 0x1a3255fc3cf0d4e 0x1941ae4ac181be 0x2a062178a809587) (w 0x17aa562c105146d 0xdc2834ac78b6a 0x2b2e35a86dc9593 0x2b3601d82b7045d))))))) (q (q (q (q (q (q (w 0x28ba053c03d014d 0x7ec5664a2f80c2 0x1b1631886c4959b 0x111a32cc62d0cb1) (w 0x101c2254447880e 0x16de20585b68897 0x10a2275c40909d5 0x10142154429880a)) (q (w 0x10b6202842c8857 0x1902129c1fd04a5 0x7ec11746418c56 0x8ae0fd822a845f) (w 0x8ca118c1fb0461 0x7ec116423383f6 0x2b3e34989b6845b 0x26d2568c6a106a5))) (q (q (w 0x1a4c4ba49b5880a 0x27d634f89f492eb 0x24da548c52f1521 0x48447f493783f6) (w 0x18ee311863a91ff 0x8fa11ec1f50479 0x7dc190423f83ea 0x137620084dc8643)) (q (w 0x10fa20fc3fd083d 0x7cc109443f87fe 0x1936312864c8427 0x192a324c6250c91) (w 0x189c2d9464b8c4a 0x8560f982148b67 0x256a10bc1f3042d 0x20644e6495b9086)))) (q (q (q (w 0x27ee0ed89fa939b 0x2a224f3c69513cd 0x17e455d4a898d32 0x2b4e0a08a329577) (w 0x26ca51fc673147d 0x19d448b49b38d56 0x297e33f8a5e922f 0x295a254c58f0951)) (q (w 0x1c340054a578c4a 0x1c16382800a8e1b 0xa2a005c70b0015 0x1d04145470b8e7e) (w 0x1cfe3aa83208517 0xc823a0c7570641 0x1d4c19047558eb2 0x1d4e3b884668643))) (q (q (w 0x119a3abc77308cd 0x1de423347598eee 0x119e3bd84668ee3 0x16ca26ec78709b9) (w 0x1e4c2d947738f1e 0x1de63c885b28eef 0x1c2a2d9c78d0b65 0x1ea4190470b8f52)) (q (w 0x1d4e3d487528643 0x1cb22d9c7a90b65 0x1eac382472d8f56 0xa2e3d5828a8e0b) (w 0x1c6a3abc7ab0ead 0x1e9c397471b8f4e 0x1ce63d387388e5f 0x1daa3b1c7a70ec5))))) (q (q (q (q (w 0x1e9c39f476b8f4e 0x1dce3d387728e7f 0x2a398c7a10e61 0x1e843ac400b8f42) (w 0x1c4e3c587128eb3 0x1c8a38fc78b0e3d 0x1e2c3b247238f16 0x1db63c5876c8ecb)) (q (w 0x1c323bdc78b0f05 0x1e2c3b8470d8f16 0x1c5e3af87168ee3 0x1c9239ac75f0e69) (w 0x1d7c39e47258ebe 0x1c863af87208e7b 0x1ca23aec75f0eb9 0x1d7c3a847298ebe))) (q (q (w 0x1d7e453801e8ea3 0x7a238c471003d 0x101400f44098812 0x1e0e40e801e880b) (w 0x7a3c3c8a5003d 0x101c00f43fb87f6 0x102e205801e880f 0x7a235c46b003d)) (q (w 0x212c00f447788ee 0x1e3644d801e8f17 0x7a3c7c88f003d 0x22bc00f479190f2) (w 0x1e86449801e8f27 0x7a3d3c89f003d 0x225c00f47a98fb6 0x1f6e431801e8f57)))) (q (q (q (w 0x7a3dec7bd003d 0x7423d401f8ff6 0x1fee410847a803b 0x11ea009c01308f5) (w 0x20ec3fd40198032 0x1d7e41d875e88f7 0x1e0a2dbc2010b6d 0x20e43c3478383e2)) (q (w 0xfee40f83fa8f0f 0x2912205c2010815 0x7e43bb47fb8d26 0x1de60fc87788eef) (w 0x1dca2d9c1f90b65 0x20443c5477383f2 0x1e36418878c8f17 0x1e423c7c8250f1d))) (q (q (w 0x210c3c947919032 0x1e8641487a08f27 0x1ea23d3c8350f4d 0x20b43d547a98fa2) (w 0x1f6e40a87da8f57 0x7a3d9c7b30f79 0x26cc1ad401f8fe2 0x20763568a5c8f7b)) (q (w 0x1e42410c20b1451 0x175241dc14d0292 0x158c34386d50c66 0x212e34a85030a0e) (w 0x82c431c92f0671 0xc7418d896e90f3 0x224e01a822e911f 0x22aa44bc34f13ae)))))) (q (q (q (q (q (w 0x23b40098019003a 0x5340a484049137 0x5340a488aa913f 0x92435585ee914b) (w 0x22be509835c914f 0x1b044eb83b70699 0xc9c1a746c18d0a 0x24fc49549b38442)) (q (w 0x291620685069453 0xfaa52ec3c307c9 0x41427b4ad58726 0x2b660a6892a95af) (w 0x21b256dc39314b9 0x10dc3834add886a 0x2b7e28a851909b6 0x104404c84c10919))) (q (q (w 0x1dc2260c6350ae2 0x238a570c5910b16 0x87c1a74ae3882a 0x2b9e30188e295cb) (w 0x1fd2360c6750d81 0x1022574c3950736 0x1012575c94f048e 0x140c4848aed89c6)) (q (w 0x2bc6301886a95df 0x9ec1ae83d3126d 0x193c30985d704fa 0x1e2a579c2490d4e) (w 0x1f6a57ac14d0292 0x17b257bc14d0292 0x2bee3278af98492 0x6aa57ec40d0a11)))) (q (q (q (w 0x25b257fc349159a 0x13e24b6c4d709aa 0x80c2e24b0181f2 0x13cc074866b0692) (w 0x254c19d4b0389f2 0x8e411d896e960b 0x2c1e11a825c92df 0xfe2584c06d0199)) (q (w 0x3d40b34b0b8772 0x7d40f9825c961b 0x2c4607484f6961f 0x582589c23f04b9) (w 0x1c7258ac0ef0276 0x125c0544b178016 0x2c6e075870c9633 0x4c00c801d0f21))) (q (q (w 0x21420a845e963b 0x4c00c8792963f 0xf1436f4b2191e2 0x1cc09f81649647) (w 0x2c9e0aa8792964b 0x2ca631186290d9d 0x10aa3adc75b0749 0x1b32595c497007a)) (q (w 0x1ae43684b2d8c52 0x2932598c38f165f 0xb2436e4a4d82aa 0xff42794b33858a) (w 0xb243704b358802 0xc8c1a84b37858a 0x2cee38587489673 0xac2e34b3d85f2))))) (q (q (q (q (w 0x2d063a9877c967f 0x170a5a1c08502cd 0x1cfc3a14b458c4e 0x2cb25a4c371168f) (w 0x7cc1304b2d8c46 0xa8c36a4b4b83ea 0x18d420d897e969b 0x2d2e0428b4a969f)) (q (w 0x1b325a8c38b165d 0x2d4e31a847f138a 0x4425aac5bb0ce1 0x1442f24b17962e) (w 0xb241618aa896af 0x1e407e816696b3 0x2d762d885c296b7 0x1d325abc04f16ad))) (q (q (w 0x16c42e0474d8e0e 0x2cfe1068b3e96bf 0x2d8631486250db5 0x2d8e1de86bd0dbd) (w 0x14225b2c5b116ad 0x21422e4b6789be 0x2d163118b4496d3 0x2dae31b82a30d9d)) (q (w 0x2d525b6c3bd07c9 0x27143674b558d8e 0x2dbe0688b16938b 0x171a5b8c0430809) (w 0x16c43384b738d96 0xe2c1dd83e496eb 0xb1416381bc96ef 0x18dc4b98b6a96f3)))) (q (q (q (w 0x2dee014826096d7 0x4c00e80190f19 0x2d361528b4c96fb 0x9925bfc64f0dd1) (w 0xefc1f44b81810a 0x2e1635683529707 0x23da5c3c23504c5 0x4bc2844b898b0e)) (q (w 0x7ec5b84b8b89be 0x2e360dd816096e3 0x25fa58ec8871639 0x2afa4bfc47f0906) (w 0x1e7c3254b8f8272 0x2e4e1f488769723 0x17025cac739047d 0x1b725cbc6230c4e))) (q (q (w 0x124c2c24b998d7a 0x1bcc4064b9b8a0e 0x11fc24188fc973b 0x1dc43cc863a973f) (w 0x2e8e3d2864a9743 0x2e9637483550a51 0x17b25d3c6b70da1 0xe2c5b64ba98c9e)) (q (w 0xbac178874496db 0x194c12785ec9757 0x2ebe0978932975b 0x1e825d8c699075e) (w 0x232400e80130032 0x2ed634186e89767 0x247a5dbc4df0a51 0x13542794bb996c6)))))))) (q (q (q (q (q (q (q (w 0x2ef637988f29777 0x13ca5dfc41908b5 0xe141f24bc189a2 0x141c249842a9787) (w 0x3c08e8bc58a0a 0x26dc3fd822e978f 0x194c2f84bc98d26 0x1a7c30886b10a36)) (q (w 0x2c545ad87069797 0x8dc1314b25964a 0x124c009842a979b 0x2c825e7c5050a0e) (w 0x1412590c8f1003a 0xd725e8c4df0a5a 0x6ec0b24b87970e 0x2f5625b86e897a7))) (q (q (w 0x2f5e0ff81fb0695 0x2f6609c842f0a51 0x2f6e581838513a1 0x2f760978131003d) (w 0x2f5a5efc3150f8d 0x3223f8c7f1075e 0x47420343038606 0x2f7608e8bdc97c3)) (q (w 0x1b122dbc62f0b6d 0x55429045598ab2 0x2f96273840897c7 0x6aa5f3c6b50db5) (w 0x272c1a64be98142 0xbbc5c14beb825e 0x2fb61cc83ea9707 0x17025f7cb5907d1)))) (q (q (q (w 0x22325f8c4110c6a 0x12542154bf3966a 0x2fde101827897eb 0x23f25fcc7650f31) (w 0xbda47ec6350836 0x127c2f04b3b9676 0x1e743264bfb8946 0x9041ea835c97fb)) (q (w 0x2fbe1df8bee97ff 0x30061ff83fd08ad 0xd72601c41517b5 0x278c1a94c058482) (w 0x301e3018c0293c7 0x84a604c4d109e9 0x184c57d4c0b8552 0x107407e84f895f7))) (q (q (w 0x1ba432185e2981b 0x303e36886b30cca 0x1b3a608c6d7143d 0x14742244c13872a) (w 0x1b1260ac067096a 0x18ea372c6e506fa 0xc40544c178f2a 0x33260cc0c90196)) (q (w 0x4841a64c1b8152 0x307e3488506983b 0x241a54ec6ab1539 0xe144ae4c218ac6) (w 0x308e21a89a892bb 0x1664612c05d0895 0x60a613c5230a4a 0x148a614c36100b6))))) (q (q (q (q (w 0x2340c34c2b82a2 0x5444a78524985b 0x30be25a844a929f 0x30ce2928c318a46) (w 0x215261ac08d0f15 0x185c4ff4c378bfa 0x60402c81869873 0x30f654785d29877)) (q (w 0xd3c61fc9d7045d 0x310e34c834c9883 0x311631f82270b9d 0x311e089811f0f15) (w 0x5f2624c5b50b9d 0x2692625c11f011a 0xb7a4d2c60d0b6a 0x137c29242df85c6))) (q (q (w 0x313e08c878a989b 0x2b42628c2351575 0x2b0e19186a11586 0x94a580c4151601) (w 0x12a42574c5380ca 0x12be39787748953 0x17c0ab4c558426 0x316620a85c498af)) (q (w 0x24da62dc52b1251 0x26fa62ec9b70792 0x15bc5804c5f8766 0x318e0958aa498c3) (w 0x313a632c1551899 0x2d341f54c4f8256 0x153c27a4b4d8732 0x2043dd4c678a96)))) (q (q (q (w 0xffc25f84cf08b2 0x1bf444a445987fa 0x100407f84f698d3 0x1ad43384c6b87fa) (w 0x1404020850498db 0x2dc2638c69118df 0x31ce1a4834d064e 0x58263ac61d04fd)) (q (w 0x13dc4464c7781ee 0x31ee2b78b3498f3 0x14e44844c7d8ff2 0x148c33985049213) (w 0x2dfe3518b7e98ff 0x320620083ff1419 0xd22641c6050b89 0x2944804c858442))) (q (q (w 0x10041ff8516814b 0x7400983fa990f 0x26ce34b89b29913 0xffc645c60908b5) (w 0x1aa42924c8d87fa 0xff41058c82991f 0x7a444a4c838806 0x324e28b88909923)) (q (w 0x227264ac0851919 0xff44be4c979572 0xc40bf4c998806 0x149264dc11f0356) (w 0x148a64ec523096a 0x141a64fc69f0a5a 0x1412650c5050926 0xbd41f44b9b9736)))))) (q (q (q (q (q (w 0x3296349834c9947 0x592653c61d1091 0x19c2914ca9839a 0x110c2904cab8a3e) (w 0x137c2968caa995b 0x10a42e94caf8d3e 0x32ce03285249963 0xf9265ac08102c9)) (q (w 0x139c0734cb7839a 0x32e60a58115064e 0x322265dc4e30a09 0x32b2644c8a30032) (w 0x32fe2cc8cbd829e 0x33061fe83ff08b5 0x330e2cb85991911 0x3316201840118d9))) (q (q (w 0x1ac2663c11707f5 0x49c6634cc98c2a 0x133405080cc998f 0x333664a88489997) (w 0x2cee450881b1675 0xfea667c2030ba1 0x147a668c08b0122 0x17dc2e04cd38896)) (q (w 0x24a266ac40307fa 0xd92494c1290a5e 0x13942914cd78772 0x31e60948c7899b3) (w 0x148c661ccc31129 0x5443568cdb89ca 0x12c4259852099bb 0x12ce0a88cdd1912)))) (q (q (q (w 0x2b5c3dd89fb0ff1 0x21244308c8d0106 0x22341fd82230452 0x139c22184b90ba6) (w 0x148433c868709be 0x5441fe84010a46 0x330c3568a6f1152 0xd6c19489368973)) (q (w 0x92413d827d06c2 0x17f4304889d1092 0x336c64449fb9146 0x1ab40a884b30972) (w 0x14042bd88948967 0x13da25cc4df0d2a 0xff4200896192c2 0x54425984b9111a))) (q (q (w 0x174c01a83fa8967 0x19ec344832b00b6 0xd82661c35f06b6 0x9246688cdb8656) (w 0x17f4304889d1092 0x309a66fccc119bb 0xcac27383610492 0x33860a886ad19a2)) (q (w 0x12cc036815119bd 0x12ce3568a6f1152 0x32366688c8d1091 0x4a4430839307c9) (w 0x144c0dd84f7111a 0x3a443b87f90a2e 0x60c0e181e903be 0x10041ff8c81030a))))) (q (q (q (q (w 0x2254259889107fa 0x6cc1ca83e499bf 0x330e3538cc30772 0x145c66185931159) (w 0x12cc44883ff0a26 0x31e2259ccdf0802 0x31e61fe840101d2 0xfac42482f50f75)) (q (w 0xe1411081c303ce 0x31e41a6834f0302 0x12cc43083230d2e 0x45c64644b3912a) (w 0x60407484f7111a 0x1004259887703d2 0x337c036889507fa 0x330e355889c8967))) (q (q (w 0x1b425981491919 0x92413d44b399be 0x337e3508a6e991b 0x30a2259c4b31152) (w 0x77c0c04c29829a 0x3304036896099c7 0x32224b0c3fd0802 0x14942918557096a)) (q (w 0x1ab426f84b90a02 0x258444644b982a2 0x54425985f50972 0x1eec0f388948973) (w 0x33040368083030a 0x12cc2fa86191092 0xffc25c8891141a 0x54464944b38802)))) (q (q (q (w 0x12e620083ff0272 0x258644a81df18f9 0x10044b08b110301 0x1a5444684b907fa) (w 0x182c44e44b38966 0x31f61dc83e292c3 0x1742640cc811121 0x1bc444a4c938c7e)) (q (w 0x339e074817c99cb 0x144a4fdccdd13f5 0x337620083ff0b26 0x337444885331129) (w 0x12ce67288ad0966 0x1eec27b81e719cd 0x32441dc8b9299bb 0x2e4e0be835b0386))) (q (q (w 0x1cea672c6ad06c9 0x2f411e80870e26 0xe003800304b2 0x3a411a82cf1726) (w 0x13dc2f285e11802 0x10041ff8cc100da 0x17f40ac840307fa 0x1c4e167864c810f)) (q (w 0x22345c9c5391129 0x8d42f24ce7810e 0x8d41248c9699d3 0x33ae0368cc0992f) (w 0x329a676c6f71129 0x32662fa88991932 0x22a425986031131 0x12e40c24ca799da))))))) (q (q (q (q (q (q (w 0x330405e8c0099df 0x21dc3dd87f915aa 0x70c0f481e703be 0x1b46774cf1912a) (w 0x33be6538cf11982 0x5f2679c68b06bd 0x33c425c806d1622 0x14e444686031982)) (q (w 0x22a444a83fd0802 0x33bc259889919da 0x33b612483609623 0x33be0948699069d) (w 0x1fe44e584b9154d 0xd3c446867318f6 0x17141018cef0692 0xff4451881f18f2))) (q (q (w 0xc8c25988990806 0x12ce6538b1110c2 0x2ab433f8c211211 0x60455a81e9115a) (w 0xd340218385113e 0x4a434c8cef13ae 0xc8c25988a3103e 0xdc02081829623)) (q (w 0x79c670809498f3 0x54463c81830302 0x1744a74c7b8966 0x168a653c6ad00b6) (w 0x33ac0c24ce188da 0x1a8464c89fe99d7 0x320e2dc8c831152 0x3266350861d13fd)))) (q (q (q (w 0xb3c0018c7d06b5 0x17842f28c01046a 0x17d4309889d1982 0x31f60ac840307fe) (w 0xf8a64bc3ff192d 0xd6c13b83b905d2 0xff42e28203192e 0x22a463e86030806)) (q (w 0x31f664188491932 0x218444a85391621 0x331a588c87718fa 0x7a40c081850116) (w 0x282263ec8950a72 0x32445884a098d5a 0x1be4454860519d6 0x2e4c5888c7d1092))) (q (q (w 0x329c0f280949623 0x31f663c81830302 0xe6c43089191269 0x320e1c284ed072a) (w 0x320c64ccc6910ed 0x1a8461c4b119622 0x300416480029873 0x70c1f585e50bc2)) (q (w 0x22746738cc119d6 0x100c1ff85f50c16 0x320c61c88a902b2 0xcea001cb111132) (w 0xee4430835f0632 0x60c1f280e90252 0x33ac0e18cc100da 0x30e445489fb1726))))) (q (q (q (q (w 0xc58888991906 0x22b455e88908007 0xe00186a70d5a 0xc43b8c9119d5) (w 0x17f466189fa8007 0x2e4c00149fb8bea 0x226461c88a913f6 0x72456d40039622)) (q (w 0xe25c800295b7 0x31e4216861714dd 0x1a8400184b31623 0x2e4c29e88949727) (w 0x2c425c9cc870272 0x2e4c44881510a6a 0x2c4635080030966 0xd6c19482e30539))) (q (q (w 0x207c124821d06c2 0x20c66e4b939146 0x10044fd8cc100da 0x223458888a907fa) (w 0x207c44f89fb8006 0x9ea600c8950966 0xd845c9832b19a2 0x300442482490bda)) (q (w 0x1aac259881f113e 0x27ec4244b938b6a 0xdc0218c8d13f7 0x12e444a84b31726) (w 0x300634b834e9727 0x339c0c04c398646 0xf82641cb111152 0x1fe43dd819d05ea)))) (q (q (q (w 0x22540e181df03ce 0xd6c64883b910ee 0x179407482351906 0x17fc25c84f709e6) (w 0x100c1fe840107fe 0x2c444548003111a 0x88408a834e87c3 0x17f467444b98d2e)) (q (w 0xffc01b804304f6 0x2c4445484b30806 0x2e4c44e83e11092 0x320c44f80869907) (w 0x12cc40f8b93113a 0xc4468b111152 0x25825c9c619010f 0x21c5c9884907c2))) (q (q (w 0x31e463d8c80810f 0x21c2168041001a 0xd821f0c4b30006 0x22a43018171192e) (w 0x19cc1f088991622 0x1044da8323069e 0x12cc0018087085a 0xffc506817c92c3)) (q (w 0x10b402080370802 0x26d62598003010e 0x26d40b8896113f5 0x5c61f085331122) (w 0x1fe44b0c1df02f9 0x21846438ad70272 0xf84299889102e2 0xdc44683fd0802)))))) (q (q (q (q (q (w 0xc043842d0082 0x8aa001c8950966 0x6440734087856e 0x17f42f0417189d2) (w 0xf863bd873a8323 0x18fc2e744b38986 0xba4309827889d3 0xdac5a349b58492)) (q (w 0x228440d8b4907ca 0x50428b481b8012 0x10041ff88911143 0x27da4fdc0030fb2) (w 0x2dc414e8c890d86 0x173c2e6821d0842 0x2b5e34a88a3103e 0x18f414e89831911))) (q (q (w 0x11143298ad70c7e 0x1a5454b85ed0882 0x1ab4451881f0b6a 0x260e124861309be) (w 0x1eec2e2831317ed 0x180c660806d0102 0x184c12489831132 0x3254424840307fa)) (q (w 0x1bfa4c1c0030fb2 0x1b5c37f4a978d5e 0x8f439e87a50c9a 0x17f42f085e5059e) (w 0x14ac64a8983113a 0x100c003846507fe 0xc3ec83d90d5e 0x88461c498393f6)))) (q (q (q (w 0x3a456bcccd13f7 0x218420083fd09ee 0x1f644c1888d18d6 0x57c22d4b118006) (w 0xaa41678b551036 0x2ae466a85c50bc2 0xffc58888990bee 0x13dc5f98c6b0806)) (q (w 0xc3ec840107fa 0xfaa40dc983111a 0x2124036815f136a 0x80c3658c951982) (w 0x2fcc20185c50b82 0x1f6420083fd09ee 0x22744c1888d0006 0x22620afc6031036))) (q (q (w 0x13dc074815f15ae 0x260c4468c6b10c2 0xc3ec83fd0802 0xc64a87d882bf) (w 0x10041ff88a09037 0x22861d787f8911b 0x1e3a0afc15f1931 0x22ec00c8013003a)) (q (w 0x454092878e9307 0x148c2228be4936b 0x29ba56bc6a90a42 0x2c4635686170a6a) (w 0x2d1e11083250695 0xd72182c2fb0609 0x134c28b4b498d56 0x2f9635185ea9727))))) (q (q (q (q (w 0x2aec21a825708b5 0x12242a5846697e7 0x2606355898097ef 0x31ee32786a30be1) (w 0x8f2640c0430455 0x320e2f085e5059e 0x1c3a644c5b5114d 0x1ea2648c0f3020e)) (q (w 0x1fa40098019003a 0x138c08e8710992b 0x32661ba829c992f 0x9d263bc1c518ed) (w 0xcea661c03f0066 0xe7c368488f911e 0x333609289d6998f 0x134c668c1410a29))) (q (q (w 0x337629f818099ab 0x23c10d830704f1 0x5442998520811f 0x32263078c8899cf) (w 0xe7c19c82a90da9 0xa3414a83b499d3 0x7cc0fb8a04852b 0xf0c4aa48139026)) (q (w 0x27ec4174ceb8b26 0x33c62ff85f7101e 0x1e0a67ac4d3150d 0x2a9267bc34d01b6) (w 0x5243c18cf9824a 0x2b0267dc323029a 0x2d2c4074ac186fa 0x33fe0e6816099fb)))) (q (q (q (w 0xf92680c4350bc9 0x16dc3814d038772 0x341637b882a8e07 0x31d2683c3cd1809) (w 0x6840634c758066 0xe6c1f241a18196 0x3402685c7ef1a13 0x1492680c1f903ea)) (q (w 0x294c1294d0d82a2 0x161c294860b0c32 0x2a9c1b083b911ee 0x134c41386ad06a6) (w 0x1ad433884d10646 0x343e67d81f703f2 0x34461c28c210a11 0x4a4677834d0b96))) (q (q (w 0xc8c34b8d0f1046 0x7e435a867109a2 0x34441a645cb83ee 0x208a687c6990252) (w 0x17142068d0f082a 0x19c426885cb105e 0xc8c0fc81f303ee 0x203a2e5c6b50bea)) (q (w 0x34462fa8b4b0c32 0x7cc6888c59105d 0x2b92689c5f503f2 0xd3268ac6990262) (w 0x54c08e8aa7122e 0x345e35686990646 0x1e0c490c1551241 0x1ab43468d151a2e))))))))) (q (q (q (q (q (q (q (q (w 0x20cc2db8d01104e 0x2d2c268880f0c26 0x208c34c8d110ce2 0x1ad42e587cf1a26) (w 0xc8c0fc81f103ee 0x275c55a45cb8bea 0x344e0e481609a23 0xe6c68bc1c907c9)) (q (w 0x346e5a587ce9a33 0x347642086f11055 0x166c67345cb8b96 0x348612387829a3f) (w 0x27ec25c8361024a 0x33da691c32319f6 0x5843e74cf793aa 0x70c09c80e902d2))) (q (q (w 0x349e37a882a9a4b 0x34a60a681490f05 0xd6c695c3b91509 0x4943c182471a5b) (w 0x209c3538841022a 0x34044134d2f8d5a 0x1aac4198cf10d5a 0x341441e8d2f19e3)) (q (w 0x34a40928ae49a5f 0x2b9619186731a5e 0x15bc47c8587181d 0x272c54587ef1082) (w 0x20cc1aa82410bee 0xd24646827b070a 0x49410f80911046 0x54469488271a2a)))) (q (q (q (w 0x20dc0f881f50272 0x348c41785cb0646 0x303e682883d15ca 0xd2413f82af1931) (w 0x20dc0f8821f0122 0x1fbc2b78c02991b 0x33bc1a488231396 0x17dc553883703e2)) (q (w 0x303c1b082491066 0x2b94691882f0646 0x39a601cd05107a 0xf241bd8aad0cf2) (w 0x300c10c8ab5053a 0x20dc0f88c8d0f06 0x91c1a98aa70b96 0x2b941918c0f06c2))) (q (q (w 0x45409287829807 0xd841238c03191b 0x2b961918ae5181e 0x88414e85b71375) (w 0x20dc0f883470432 0x210455988169807 0x3422607c3d30792 0x31844174c9983a6)) (q (w 0x274a630c7ef0d2e 0xabc40b827f03a6 0xa74630834b1392 0x208c3f78c03181e) (w 0x7c408e80df0232 0x2b943e785cb106e 0x9241a98aa701d2 0x27524e9c32306c2))))) (q (q (q (q (w 0x303c14e82af18c2 0xcc41187ef04fe 0x1e0c68a821f0256 0x2a9c1a9824713a6) (w 0xc8c41b81f106c2 0x274e57287cf0b96 0x300e10f803304f5 0x24fc40b8ceb1081)) (q (w 0xd1c1a2821918ba 0x164413827b04fa 0xd54601878302aa 0x4e42e5883703e2) (w 0xc4440b434781b6 0x1fbc13f8d13181f 0x1e0c10f812b0066 0x36c1a3835d00ca))) (q (q (w 0x172c19189d30272 0xd1e0748ae50f9e 0x16413e8ceb181d 0x36c1ac8c030f06) (w 0x1a9c42085cb0272 0xd661a386ad104e 0x274e41785f71a01 0x209c682883d0442)) (q (w 0xd1c35588330d5a 0x27241e6893c981f 0x20dc0f88c0f0696 0xd641a386730646) (w 0x24f60a08cea86b3 0x209c1ac8c0f902e 0xd1c35386ad1082 0x31b21a3cae50f9e)))) (q (q (q (w 0x7dc34c882309a6 0x1c0c0ab41f783f2 0x208c03282490d32 0xee407c892b06ba) (w 0x272c3f783e502c2 0x20dc0f88385122e 0x14341a389fb0646 0x210435381cd0282)) (q (w 0xd6657287cf127a 0xe0c12380e102ad 0x2ad449f829d06ba 0xd341a486750432) (w 0xc8c41b81f106b2 0x2104353850d068e 0x2ffc57287cf127a 0xc8c49e88410d4e))) (q (q (w 0x9da1accae50f9e 0x54c16b8783043e 0x172c1208aa706ba 0x1c0e19186ad1242) (w 0x272c0b080f90fdd 0x345410f88230692 0x4e40a98783039a 0x2b943e7883703e2)) (q (w 0x1c0c19186ad1242 0x208e1a38359104e 0xd2464c89cb0fdd 0x20dc0f8821f17ff) (w 0x1c0c1a38ae50f9e 0x1ab441183530772 0x2ffa62ec359104e 0x39c1bd829d0432)))))) (q (q (q (q (q (w 0xee462e878309ce 0x2484381882306a6 0x7c41ac88270d5a 0x2b943e78323106e) (w 0x3846904359868e 0xf241c1835306ba 0x19d410f8219053a 0x27241a683490ce6)) (q (w 0xd1c191883703e2 0x20ca411c359102e 0x1c0c5a4882713a6 0x205c41183cd0482) (w 0xc8c1a389fb06b2 0x20f21a3cd05107a 0x25521accd0519e2 0xee41ea88410b26))) (q (q (w 0x20cc0fa8aba8e07 0x20bc381835d049e 0x4e40a8882719f6 0x1f3c1ac8323154e) (w 0x1ba42c385148e07 0x25561278a5a9047 0x1c0e1a38cfd0e05 0x18144198955105d)) (q (w 0xd6416f87030bfe 0x172c682883d0646 0x29721acc347101e 0xe143e78703839a) (w 0x205c4208cf7024a 0xf5403386770f06 0x17c42f680db079a 0x93c16f8aa706ba)))) (q (q (q (w 0xd642e583230d56 0x171422885e48b97 0x7e40f981f504c2 0x30c3d845f18bfe) (w 0x1fbc0b081d11a4a 0x172c2f888328187 0xd1c4078d05107a 0x4ac01980c28be3)) (q (w 0xb5412687830072 0x36c09c80e905ba 0x20bc67d87cf06b2 0x205a019caa70be2) (w 0xcc1ae83cd19fe 0x17c44178cfb0f9e 0x3a41918aa70272 0x315c173403386b2))) (q (q (w 0x2c3c2f182e90c86 0x7e40fa835701b6 0x172c41985ff06b2 0x1ab40ac8347101e) (w 0xe6682883d0066 0xe41ad83cd181d 0x1ab441386a71082 0x10bc03540338066)) (q (w 0xb8413085e500da 0x494694878306b6 0x7d401987cf022a 0x17fc1ac81f903e6) (w 0x341441e85cb1066 0x2d2a019c347101e 0x93464687cf0bfe 0xd642e588330066))))) (q (q (q (q (w 0xd1c4078d05107a 0xd1c304880e8067 0x20aa01ccd05107a 0x79c06540c38dfa) (w 0x1ec441581f9899e 0x184061881705ea 0x1b458782e9191a 0xe40f981f504c2)) (q (w 0xc8c1b08347101e 0x76c6858816849b 0x1ec2173c1c303ca 0x9340be82e70106) (w 0x98403683530772 0x203c01c81f303ea 0x340441941f3868e 0x7cc35686ab104e))) (q (q (w 0x33ac68e41f38072 0x7dc693884083eb 0x7d440b89c91266 0x5340a88c8d104e) (w 0x20dc0f881f30272 0x243c28a40338066 0x203c0198d1a83e3 0x612019c039068e)) (q (w 0x121c22b4039994e 0x7d624a842883e7 0x2d1a0fbc63b0d9d 0x1932126c697074e) (w 0x12dc22442e79216 0x22c0be43478bda 0xcc4094357829a 0xd661a388a68067)))) (q (q (q (w 0x27fa2e5c42f1419 0xd722f8c69d0c22 0x10bc64447838652 0x1f3e0748a168f63) (w 0x61a3f7c6ab12a9 0x5440c0480f8122 0x209e34a8b2a9027 0x20ae2be86950a09)) (q (w 0x20be0c283f306b5 0xce0618033102d 0x1de2001c0030fb1 0x100c3b940c38806) (w 0x1dde20187768ee7 0x2f422d9c4030b65 0x137c64f47798d22 0x205e63580028fb3))) (q (q (w 0x24a2419c1291369 0x1a645c548378d32 0x21062fb8ab8907b 0x2d92487c5f71551) (w 0x1a8c57d49298bee 0x26d634b8c5e92ab 0x319222cc4590005 0x1ab449049d38d5a)) (q (w 0x28363118bf69243 0x2f1a48dc6731235 0x15ac47e4a178d32 0x253e356894e91fb) (w 0x2bba52dc1cf1705 0x181c58f4aa98252 0x2bbe34c8bea95cb 0x2daa57dc1d71945))))))) (q (q (q (q (q (q (w 0x1ab45d24b0f8542 0x12e619384b8963f 0x2d3a50bc4e3142d 0x12044bf4b478ad6) (w 0x2d2e2408b5292ff 0x31f25a7c56b173d 0x16c44be4b5382a2 0xcc07a8b1a92fb)) (q (w 0x2dae3048c369637 0x25da5c1c2110679 0x1cc1304b8b89a6 0x12fc22e4b9f8476) (w 0x136c09e8516974b 0x49441d4bc7886a 0xbdc59d874c97a3 0x10d42f0474d8066))) (q (q (w 0x2bf25f5c5b11677 0x2bf6289845709a2 0x1a325bec8df16f9 0x12411e4bf78d4e) (w 0x303e09e851497ff 0x30de0a7814b0f25 0x13ca5f0c13117c1 0x42262bc56b1362)) (q (w 0x317601987010e32 0x130a62fc2a1042d 0x4946164c6185e6 0x52c08a8180985b) (w 0x1a6461f8cee98cb 0x7a40c34c3f8252 0xc8c68a4c6b8a72 0x10142c2850898db)))) (q (q (q (w 0x236263ec46b08ee 0x4a449a4c8d8de6 0x32661218274926b 0xd6c64fc1490f55) (w 0x2ae44674cf186ae 0x234425c85fd086a 0x8d412182450f56 0x4a41f783f719e2)) (q (w 0x272429788c118da 0x235c49a882d11aa 0x5340c142458a76 0x14ee12281290116) (w 0x22c1828c990539 0xc9c5cd8c7d08f2 0xe9c1d781ff0d16 0x1a641a4834f075a))) (q (q (w 0x24d61228c6d0252 0x2f125cdc40918f9 0x4a434c834d0d16 0x24d4110824518da) (w 0x14ec50b8b9a98fb 0x7ec1108c7d075e 0x1a646368245126a 0x19cc67642458252)) (q (w 0x743d9453b8cf6 0x24d63e380190026 0x2e6e352859b0a51 0x1b4226ec54f09b9) (w 0x26cc50b4c7d8732 0x1742904c99823a 0x164c0f84cf180b2 0x162c28a4cf78282))))) (q (q (q (q (w 0x163c48f4cfb8282 0x115a67ec0330b12 0x1a1c2844cff8c06 0x5046544d018cee) (w 0x26be01989ae9a0b 0x25ba52bc03314ad 0xcc380496f8066 0x2e019800a8e03)) (q (w 0x25b2382c0330e09 0xcc387496d8066 0x1c1e01987068e1f 0x1d12386c0330e19) (w 0xcc3a347458066 0x1d0e01987428e8f 0xa2a385c0330e15 0xcc56f428b8066))) (q (q (w 0x2ee60198bb895bf 0x2eaa48fc033123d 0xcc59e4bab8066 0x2c960198b24967b) (w 0x2dba58bc033162d 0xcc4474b6f8066 0xce0198c90911f 0x9f22d0c5570b41)) (q (w 0x22aa648c08b048e 0x1452685c113023e 0x155c2d14d158272 0x347638687449a37) (w 0x2d5c386873b0479 0x10e42f24d2181a2 0x34962eb83609a47 0x16d4124860f0bd9)))) (q (q (q (w 0x34a632c86629a4f 0xab615c82ad0cc5 0x8f63a187390479 0x3162697c61b19bd) (w 0x643d54d318b62 0x34ce46a801d0026 0x148a69ac70f08cd 0x34de27386ad02a6)) (q (w 0x34e613e803504ed 0x34ee07f80f70ff9 0x1a2c33f815106bd 0x28260a88a089a7b) (w 0x15ce3a987890ae5 0x1e2656b844b0a41 0x34fe2c784310a25 0x10d421b80330eed))) (q (q (w 0x277e0e689de9a83 0x17ba6a1c13f0e0d 0x3516354824b088a 0x192a6a3c0d118b9) (w 0x9044c44d498592 0x27c24c4c35b1452 0x1ba26a5c56f020a 0xe4c5014d4d927e)) (q (w 0x353e2078d349407 0x3342676c6ab19d9 0x19b44c84cd18b26 0xc4442c4991867a) (w 0x349a6a9c6091aa3 0x54429d4d278d56 0x355e02e84489aab 0x2be26acc5d111bd)))))) (q (q (q (q (q (w 0x182c2f64af98d56 0x357610582649ab7 0xd34639868b1511 0x2a2634c81291876) (w 0x18b42f680690bd5 0x28ac4044d5f8c5e 0x19cc34089d49ac3 0x35960a883609ac7)) (q (w 0x4a40908d611175 0x53c01c4d6181d2 0x359e1058b7c8073 0x35a60c280db030d) (w 0x2f7a6a8c5ff1aa1 0x163452b4bdf80fe 0x5926b5c6dd11ee 0x54464a8d6d8396))) (q (q (w 0x116c09c84351766 0x8d42ea840d06b6 0x11bc13282630406 0x18bc315847908ea) (w 0x21641f882e90106 0x11e423a8315126a 0x1be44768d5108de 0x35c607f81629adf)) (q (w 0x2e1a6b9c23506b9 0x35bc339867b0106 0x24d437c88ed1aa2 0x11d423782e9062a) (w 0x2e1e42c83f108f2 0x1a7c65784df19a5 0x2e1e5c388de9aa3 0x35ca6b7cbdf04c9)))) (q (q (q (w 0x82c43886ad0646 0x35ce2fd826504c6 0x6125efcbdf10b1 0x14cc0f48d7582a2) (w 0x35cc0368bdf0fd2 0x21641f882e911aa 0x11bc23a84791766 0x314c1af4bdf970e)) (q (w 0x35841a74d7386ba 0x343c45d4d618646 0x10c6b1838514a2 0x23fc4048d61045e) (w 0xc8c53386730cfe 0x16e42ec83f10522 0x2f7c37988f1170e 0x17ec1748d6e845f))) (q (q (w 0x2fca6b0c859170e 0xd2c1c286cf0b7e 0x2fce10186b50bf6 0xc8c1a98c5306b9) (w 0x35841918bf298a7 0xfc414b8c530ce6 0x8bc64a8bdf0bb2 0x23c4237847508f2)) (q (w 0x8be42c8b870de6 0x28ce1ad81391465 0xfc4174825d046a 0x2f7c37988f10bf6) (w 0x21c442c8b870416 0x49c635422f845e 0x2f7e0938186970f 0x18c426f86ad0d19))))) (q (q (q (q (w 0x2fce34c83230c5e 0x2352117c311045d 0x1aac2f54c538df6 0x26e442c4d618c5e) (w 0x17b411a82491ac7 0x35be317862d0d56 0x2e8a6bbc6b50d99 0x359c4384ba38e8e)) (q (w 0x175c339834b0b9e 0x99411a82030bda 0xc4442c808504c6 0x18ac31682e91aa6) (w 0x314c47683f50c5e 0x11bc23a8479192a 0xfd6330822f11ce 0x34ca629c20b10e1))) (q (q (w 0x20c6ae4c958df6 0x11bc2fa860b16fa 0x173a5bec47908ea 0x82c2f688df0ce6) (w 0x98c13282350406 0x18ac1748d530106 0xc4442c8315126a 0x8bc4738c9511da)) (q (w 0x11bc23a84790c5e 0x32042e64c958c5a 0x2df449a4c818b9e 0x11d423782e9062a) (w 0x2df611788e708f2 0x161c2c986e911e1 0x47c0be4d538a32 0x32545be88589acf)))) (q (q (q (w 0x20c1314b7d8622 0x11bc1748315126a 0x216411a847908ea 0xc8c5a482490bea) (w 0x239c1f88b7d10e2 0x10bc6a94479845e 0x54446484790bd6 0x18c435583530272)) (q (w 0x239c1f8862f0c5a 0x2df443883f5045e 0xfc60328a60845f 0xfd60a581170305) (w 0xf8a23cc6f711a9 0x1a6445d49358786 0x18c426884d30d1a 0x18246b746318c5e))) (q (q (w 0x1fa40f38d7494c3 0x18241318d6f00da 0x2df455e88c896fb 0xba431785ed046a) (w 0x1bc4478888710b2 0xc5c23c88ed0c5a 0x1aac14b8291045e 0x32563168d6096fb)) (q (w 0x354e23a850d0891 0x23242998a610fd1 0x2df43558d5f1aa6 0x23b442c82e9192a) (w 0x10546ac4a6188f2 0x23525bec62b081a 0x7344b54a6194c2 0xba42cd88f1192b)))))))) (q (q (q (q (q (q (q (w 0x22ea6a9c22f110e 0x14cc29587e91356 0x35660428d049357 0x2d5261fc323187d) (w 0x19845304d5f81aa 0x358618987c694c3 0xa5c46f89130b9d 0x244e317862b0536)) (q (w 0x2be6317862d15f1 0x21c2530ca610c26 0x20243f48c1d072a 0x1a0433981d503ae) (w 0x221c17483e9070a 0xba46b083e3045e 0x221c1e1822f110e 0x29f42844d61845e))) (q (q (w 0x358435388f094fb 0x8bc1e188869ac3 0x35e637888f09adf 0xe541f14d6f9ade) (w 0x8bc44382e91ade 0x87c3af4d6f91aa 0x35f60a2870e9af7 0x244a6bfc32306b9)) (q (w 0xfa2489c8df0d2e 0x4e45434d81839a 0xc8c1b086311b07 0x35844648a6111ce) (w 0x170a318cd6f10e2 0x9ea6c2c2a70556 0x54c19189211af6 0x21c46b0832306c2)))) (q (q (q (w 0x1fa26bdc6311ade 0xd8409c81511952 0x18c46bd806d0646 0x221c6b08d6f10e2) (w 0x1044804631845e 0xc744b74ca9807a 0x134c47a4d618636 0x130c2d88bfa9adf)) (q (w 0x1c1c2e8878111be 0x80c016840d08fe 0x98c132845b0476 0x18ac0428bc716d2) (w 0x239c21a82e91146 0x1a5c4384d7b94c2 0x34406c85cd067a 0x2df438388df0406))) (q (q (w 0x1dc03e840d082a 0x1dfc261845d08ae 0x315c2c487750eae 0x134c5c98d3f0a26) (w 0x35ec3f485391176 0x18bc3158621086a 0x17fc35a88d51146 0x31f26bdca6111ce)) (q (w 0xef414587570aca 0x2d3c2618acb0efe 0x116c22f84330bbe 0x99411c820316fa) (w 0x1fa445d808504c6 0x35ec46485330a56 0x235417488a30c42 0x298447385ff0d6a))))) (q (q (q (q (w 0x2b2a63ec22f110e 0x221c2ef8d7b8786 0x361e53088e7045e 0x22ec26f8cab19a5) (w 0x1ab46c3845b16fa 0x21413182650406 0x17fc17484751aa6 0x314a669ca6111ce)) (q (w 0x174445d88df1522 0x116c101840d16fa 0x237a5bec62b04ca 0x80c12b85d11082) (w 0x1a542e74c538c56 0x2df403681849b0f 0x298447385ff05d2 0x10bc4c5852096fb))) (q (q (w 0x1fa40a881e716fa 0x8bc44388ed19a6 0x2df451188c896fb 0x221c46a8c7d0d6a) (w 0xc5c05b847911da 0x216414b8291045e 0x161c51040b78c62 0xe6448f46319412)) (q (w 0x31f620a897c9443 0x23c4669c6f111a9 0x2de33080b71b13 0x362e35b85650d99) (w 0xd2a6c6c5391875 0x5fa6c7c6730d02 0xfaa612c525184a 0x1a44e94d91839e)))) (q (q (q (w 0x1a46594d9384a6 0x9b413385ce9967 0x365605b862f0c56 0x10d42f286651445) (w 0x334c47880b7046a 0x239c2fe822f110e 0x262c28f4d9794c2 0x11d435682470896)) (q (w 0x364c26f822f110e 0xa5c53080b70a56 0x365c4648cd311e2 0x2a5e669822f152e) (w 0x1742669c0690895 0x17426c9c26d04ce 0x216412e82030cc2 0x11bc00684291b26))) (q (q (w 0x2dc11a82e90c56 0x158c0d54d97952e 0xfac36888090386 0x1041ca86b5144e) (w 0x29c43883b50852 0x9b418989131b26 0xa4446f8d9704a6 0x18ac237829b052e)) (q (w 0x22ec53080b705d2 0x289e1178887152e 0x75c040899d0a41 0x354e11788871aa6) (w 0x54429283d719e5 0xc4c3e38d530fd2 0x1ab414b822f0536 0xc5c30f8b7c99e7)))))) (q (q (q (q (q (w 0x2aec4648cf310b2 0xa446698a270b72 0x29844738475052e 0x1b5c35780b7046a) (w 0x298447385fd045e 0x29842fe88e68523 0xd7c54d87e8862f 0xf8c58283b901fe)) (q (w 0x19cc33d840d072a 0x244c6ca8d9310e2 0x22ec174862b11be 0x9b41178887152e) (w 0xba44cc426d816e 0x232223ac22f110e 0x278a489c533086a 0xee443883491b1e))) (q (q (w 0xfac1f48475070a 0x1fa40eb826705d2 0x1f1c14888411226 0x2dc11a826d0626) (w 0x2984473822f110e 0xba411a8d62845f 0x99e05b822f062e 0x244c214866118a5)) (q (w 0x97400682670fd2 0x8bc42c825304c6 0x11bc14b8291062e 0x239c05b823505d2) (w 0x23546bc8a9714c2 0x2dc23c88ec816f 0x8be35a86ce816f 0x1cea133c69f1401)))) (q (q (q (w 0xa46641826d8e1a 0x171218bc0ff1609 0x602237c20d0832 0x82c19c44758246) (w 0x244e20a84f68cc3 0x17024f1c5211191 0xce2500c5c51816 0x1bf446a4a278636)) (q (w 0xac5b74a61910e 0x2a6e5f988ba952f 0x1174217843513c5 0x278e23c88ed0bfa) (w 0x4e44f18af911cd 0x1f1c04081d702ca 0x12fc2d285ab099e 0x2dc315862d0cc6))) (q (q (w 0x3fc20a8b048b4b 0x2be61ca870293c7 0x2a6e22f84151535 0x31525becb0f1a39) (w 0x17042e284330c6e 0x10545ed856508ae 0x2a6c03d8bf31176 0x2fc412a88a30c42)) (q (w 0xa4254dc8710b62 0x2f1c22e807b00ea 0x228c54d88c9086a 0x84a54dc5b104aa) (w 0x1c3431b8bdb8e66 0x105407e85c10b8a 0x3444948bf31176 0x23b4451816502ce))))) (q (q (q (q (w 0x21c446f85b108f2 0x130c1f08c8297e7 0x2fc4040807508a6 0x34821f0c5b117f6) (w 0x2fac22d86470832 0x2fcc46484351576 0x228c1f0816502ce 0x2eea1f0c8df0b62)) (q (w 0x2fce20a8bbb8aca 0x10d426c85890a25 0x2a6c0e683e09817 0x186447388df15f2) (w 0x9542d285f50c26 0xf8646a86f111e2 0xf0401480d11a39 0x5940b3839900a6))) (q (q (w 0x26e41f4826516da 0x1f1c17a81d707d6 0x188425f84cf16d2 0x11e447686091146) (w 0x1c2c3ca45a5810a 0xa9431d8b330f8f 0x241c36783eb0912 0x2a6e5b686b50c42)) (q (w 0xac56585df08b5 0x984132896f07b6 0x21c434b8b390406 0x2a6c1c283950732) (w 0x5940b380d101d2 0x2984451862116da 0x21423c88ed0c12 0x2a6e2dc87e910b2)))) (q (q (q (w 0x2a6a629c96f0bc9 0x11e42ec861f039a 0x23c442c85a50cc6 0x2dc3f48a6111aa) (w 0x2eaa54dc62b0c5a 0xfac0278c558e1a 0x18841ca899f13d6 0x59c0b280d11146)) (q (w 0x2eac1f54cf3810a 0x354e58b870d0736 0x117c57280510832 0x1824451862116d2) (w 0x344042847911da 0x8d45d589b89ac7 0x1aa421f85f30eda 0x18bc310862d0a1a))) (q (q (w 0x239c23c88ed0c12 0xbc4132462f885e 0x1444464476d840e 0x14424f862f135e) (w 0x26ac50d462f8c42 0x23240a18d529357 0x106445d86991356 0x18bc4d3840d082a)) (q (w 0x3a467988711ac6 0x2db40b2816701a2 0x1db435a88a30c42 0x198c473860b11be) (w 0x18ac31680b70b4a 0x11e44768609010a 0x11e65a084c2816f 0x216454d81cd016d))))))) (q (q (q (q (q (q (w 0x235437888f107c2 0x171205bca610fd2 0x21021f0c20d083a 0x1d2a2d2c23b087a) (w 0xbdc03d80750e0a 0x18ae1de8b988c43 0x1b32316c08508bd 0x1c3a317c6b70a96)) (q (w 0x98209ec13d0286 0xe3436747e98412 0x8c38348598d72 0x237e03384489147) (w 0x1c1a473cced0895 0xef43a248ed886e 0x2af444348f18782 0x5441eb83529357))) (q (q (w 0xa5c4d588c90d5a 0xa5e36b80b70536 0x247a14dc4d318ad 0x33c43af4a618c6e) (w 0x1d7e05b818514da 0x140a14bc6fd052d 0x34dc3af4a9b806e 0x352c40481df1316)) (q (w 0x14cc0a886311176 0x1ad405b89ab1192 0x235414b8871072a 0x362446a86fd110e) (w 0xa5e0e783e4816f 0x178a318c41510f1 0xb442f1475f8cca 0x49c0c148098596)))) (q (q (q (w 0x221e11d8d2290e3 0x264245dc0370851 0x247a464c20b082a 0x1a5c49948d58586) (w 0x11d60ee84749323 0x1c1a486c4151219 0x14c13149ab820e 0xfac1cb88f09683)) (q (w 0x348e0288d4699e7 0xc26988f90a26 0x1c3c21e85169aa7 0x1d043384d63827a) (w 0x2f9a3a0c6290512 0x2146114d79894e 0x145c0398b409847 0x16b26c4c13d0e1e))) (q (q (w 0x1594233415f82be 0x25fc5cb89a70862 0x3624572841512ee 0x3bc07e84d3111a) (w 0x1d063138740911b 0x130a5d3c565174d 0x10dc218870f0f0a 0x2b9420a897f134e)) (q (w 0x223417a80ef01fa 0x7842c3815e8f0b 0x1eec289856308b2 0xffc59a88950ff2) (w 0x134c44682f50f0a 0x119a0afc9df01f2 0x1e16387845997e6 0x34123ddc6370d9d))))) (q (q (q (q (w 0x2d1c3c287f98096 0x50447c8517094a 0x212407780fd09a6 0x57e0af89df10ae) (w 0x10544bf8b970f09 0x3bc07e84a515ca 0x203455f87f6911b 0x36561b887549b27)) (q (w 0x8fa6cbc6ab11d5 0x366613082650586 0x366e2bb857f1639 0x9826cec4d31225) (w 0x1cc28b8d9f80a6 0x56c6cc4da18286 0x223438285170e6e 0x3bc07e84d31b42))) (q (q (w 0xdac190875a911b 0x16fc2de86d30ce2 0xc862a5855109e6 0x36541b48b550d9d) (w 0x2ccc3a2864b1732 0x145a1b5c2070d6a 0x119c09e870f086e 0xc845a3888501fa)) (q (w 0x3e4077888d040e 0x1644269832f1b3a 0xc8666a8c2302be 0x1dc46c4879d06d5) (w 0x16242c784670eae 0x3f426984f1172e 0x35da1b5c88d01de 0x134c1b584f30b7e)))) (q (q (q (w 0x2e721b5cb47111a 0x15461018349075e 0x15425cbc6f311dd 0x3e444680e906d6) (w 0x308c190832f1b3a 0x22841a4432199aa 0x171407480f90406 0xff4201887709ee)) (q (w 0xc860af84d30642 0xdae42386fd10a1 0x7da0afc32102be 0x1d4c48f87950d72) (w 0x1ae436741f78aca 0x98c140823e8643 0x15466cc8c5f042e 0x129c233873d1b31))) (q (q (w 0x58a446c6250bbe 0x308e0a088a1810a 0x36243878c5f1b41 0x85c6d04d898e6a) (w 0xa143a087310016 0xf941b681bc850b 0xbac5d580af0776 0x119c240862c86db)) (q (w 0x3bc6438d89050a 0x13c4269832f01fa 0x335428b84a50a96 0x134c0af8c230282) (w 0x1cdc3998550850b 0x119a6cac7050e1a 0x321c6c48885081e 0x134c67d84f3065e)))))) (q (q (q (q (q (w 0x3f40af82851ab2 0x145c2528c2301de 0xa1666a84d30282 0x238a6d0c5ad11a5) (w 0x98a6d1c8cf0dea 0x24ca62fc26118be 0x1a5c5ce8da5875e 0x3a42c98da3173b)) (q (w 0x3354611828501f2 0x11440b1428582be 0x308e26984f70a2e 0x11446824da78282) (w 0x134c0a08da98a2e 0x1c3a6d5c285108e 0x215c42484670ff2 0x152c4238517094a))) (q (q (w 0x3f46d584f30ad6 0x50447c8da701de 0x1fca3fcc28509a6 0x369c07480f91b4a) (w 0x1fe40af88530d2e 0x1b2c1a0415f850a 0x1aac35388ea850b 0x304c44247f986c2)) (q (w 0xfa26d2c6230c52 0x33ce5b18bab19e6 0x1b826d5c3930681 0x129c48f4dad8bbe) (w 0x36be1ff8be716c2 0x12840e18da108cd 0x2da42a18167097e 0x1434288813d010a)))) (q (q (q (w 0x308c1fe858702b2 0x12142b18c6709da 0x1abc26984f509ee 0x1c343aa451199aa) (w 0x1d562698cfa8a87 0x1d5423384370e1d 0x2d1c0a08517094a 0x21bc43080ef09a6)) (q (w 0x103c279475581fe 0x164467d84670ad6 0x134c07787551b12 0x3fc66a886110de) (w 0x3662288c15f0a22 0xa2c25587370bc2 0x98413282c3123e 0x2d6c0d981628eab))) (q (q (w 0x335428880fd00f2 0xe4410783408a23 0x23dc1688dae9847 0x3fc6d34d8997ce) (w 0x57c28888451b43 0x1eee1cc87ba82bf 0x2ad26becd7d08cd 0x2dc19187f903fa)) (q (w 0x94408a87aa9b4f 0x369c3fc8ccd13ae 0x333646888d90646 0x2bfa6d7c3b315fd) (w 0x19c26d8c121075e 0x1ce42a845db8bb6 0x36ce3a987750e56 0x1ddc395873d0aa1))))) (q (q (q (q (w 0x15346d945b38b66 0x365406c85b30ce2 0x4841918d108a9b 0x22044458d930d2e) (w 0x16ce05b885f1032 0x159448f838b03ed 0x36ce1c583209a23 0x36d620b84311a69)) (q (w 0x134c20b84310a99 0x35bc2288051090a 0xc47c84d30a26 0x4841d789908a9b) (w 0x26461ec8d931b46 0x21a46b7c6f510e9 0x57c2a649919322 0x367426984f509ee))) (q (q (w 0x364e09089788a9b 0x2d846cec6f111dd 0x247a2a6c54d11a6 0x1d0a6d1c43b0472) (w 0x7746d84b95972a 0x36de12885ee9b63 0xa726dcc14d003d 0xd841e483cd03fa)) (q (w 0x34d26ddc0b706be 0x159e08185670ada 0x9922b6c02316f5 0x36b25bdc0230052) (w 0x1d0c39c8d990786 0x2dec13082eb05e2 0x36b602880230052 0x34426dec32312a1)))) (q (q (q (w 0x10ec2ee88ef07c2 0x8d419187f912a2 0x11e422f4dbf8ad6 0x36fa6e1c4311b83) (w 0x2dec13082eb05e2 0xc6a980230052 0x134c28988f90272 0x1d0421885669b7f)) (q (w 0xc6df81030016 0x134c289805101a2 0x189c3384dbf91f2 0x1cdc6cc4dc58c52) (w 0x15944468be69b8f 0x98402880030ad6 0x15346a980230052 0x23e42698513065e))) (q (q (w 0x33ca446c56f02be 0xb443a14cf38392 0x2f9c47b8b310746 0x2c383874114a2) (w 0x23e4269851300a2 0x13cc0158d470006 0xcbc2a680d1111a 0x144c028815f0006)) (q (w 0x1d0a446c8f909a6 0x10d46cc4b3185da 0x372e1c28a509b93 0xd026e6c6231aed) (w 0x33ca6e7c2050722 0xc6d68d470e1a 0x217c5b180d100a2 0x22340af854d10de)))))))))) (q (q (q (w 0x2d8e47c84d30a26 0x33ce10282a30681 0x1d0a591c6bd1645 0x119a59bccf3166e) (w 0x1b8436f84a70d76 0x81422882648d77 0x2cdc35d83c70e86 0xa9413246bb9646)) (q (w 0x13dc24286ba966f 0x144387870709ea 0xc47c84d30a26 0xac20a8d948d77) (w 0x36b62288dc899e7 0x10d401487851b29 0xd6c036823504c2 0x7a4074886f02fa))) (q (q (w 0x2f9c62b83b9094e 0x3445b186b511ee 0xc2a687d510d2 0x14409c888d02be) (w 0x153647c84d30a26 0xcec2b2838d1b11 0x82410286bb063a 0x13d427b84850a26)) (w 0x35dcb6109a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,15089819494550180372486),(28,972895727750684807),(67,810740302977540228),(71,8560068465856640852101),(82,544759511306622050728527675525),(83,108313439240333),(91,235),(97,222108194734179),(158,15089828501747556081668),(175,6198651001501764984857),(184,8080475631340185878675),(200,544996034964373574),(208,62870636581021727692275848),(212,7564052382712138514580),(248,572017632124526614),(249,490949539357368390),(250,130306356584580),(251,17614299415393040341799765633323614252),(252,8301827550826086908040),(265,10773132750418941878276),(266,10773348923201055662084),(267,10773348927599370608644),(274,99517413433477),(277,810742502202318980),(278,1026919682631073957),(279,8523710524),(280,1026919682362613892),(281,1026919682631049348),(286,32038674249289998237229062),(287,1324114368627269638),(290,8265100717857529208985),(294,1031430430090764457),(297,1035923583082487942),(307,1121530463204860057),(309,58337681405923517195878537),(310,1328598175166021636),(322,490943490231140372),(325,1769972931565568044),(328,2109625644049131934415444317880324),(330,105565801316527),(331,35738289143825),(333,67076048461901),(342,1071984268623061157),(345,73752924623199418436657316),(352,71333560125763489279221905),(367,135255970693295),(371,311994441502525245713119985710),(385,7674633752568625479820),(386,8633945523490613698722),(391,62871263824369476659413128),(395,382843355748802585),(400,7248248891),(419,609136625549358436973200851078),(420,103366241058964),(425,135252682383510),(427,761196308224704647),(428,609136625549358436971187585158),(429,12752044182),(433,846776247090651269),(437,11274813480),(438,549941168539222854147581987681440800833542),(447,9076897086833086128283),(448,53199193175658590463164552),(468,8633945525139679756445),(485,9408893426020367302818),(488,69825297276990),(496,3837377684775725506565),(504,972869339471618183),(506,7969961830870668173448),(509,80273342496835),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(527,11953940565911115702276),(532,116561924366468),(533,125358017388676),(534,125358554259588),(543,12027736550504854511622),(547,126458200178887),(548,117661570228358),(549,126457663250566),(556,123314344765346099088687170),(563,15053020595190753755202),(565,923326993851793540),(567,468429893160738821),(568,932334193106534532),(570,7969952812676565639318),(571,986377388634980484),(572,32039854998555396720312336),(573,119860593524899),(596,38387453479846891496267846),(598,846776247359185044),(599,10810269458237556883522),(601,1328606425530335248),(604,1031423831812808851),(608,55530504822801),(622,14757823148216879308818),(628,9003056068993060544676),(629,981902380739747986),(641,990910679573102740),(645,50583374045204),(648,50779349004302458756079641),(656,999917878962077846),(659,495453140528439366),(669,134705677934742),(673,19949416080169151068422148),(678,3407759286757302507309026148515881),(680,48855051566222284086320996748709904388),(684,139654822863034),(691,2150165700526935801809428260470790),(694,468396903785209861),(697,262471399174598936929398964252),(720,1008928926910300366),(722,4464575992130506661895),(729,475415222032777015772987162652),(731,15436906723),(741,109411541114962),(744,1062977070777794724),(747,1071984270166614182),(749,4501505510174121058354),(760,136904701550745),(784,1338760365869130634451910846971913),(789,69826370871355),(790,468418346275381273),(791,7248535643),(792,3837377677627222302761),(797,1639370194458083372),(800,130307430383788),(804,1648386740300070990),(805,1648378493358686254),(806,1648386740299874350),(812,1144045712428351662),(816,454896551270432809),(861,21103604036443343914485343315015434260),(864,9408969986663605567636),(866,139654822838458),(882,16846110911),(896,1751936540138848260),(897,69823350931481),(898,1769950938648330244),(899,1787965337157812228),(900,414377898519330836),(901,1751958533056086060),(902,1823994134176776196),(903,1842008532686258180),(904,7748447747163028619411),(905,1648386740299874343),(907,3350799),(909,3252501),(911,3318037),(912,3350805),(913,3318043),(914,3350811),(916,3350817),(918,3219749),(919,3252517),(920,3285285),(922,3350821),(924,3252519),(926,3350823),(927,1787960941393371154),(928,1801498680323637266),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,1176501089039917271056484411686916),(936,3350833),(937,14352044320389790793794),(938,79328117714731251028505786785693058710411083075616774),(939,14499618272979467206722),(940,14794766178158820032578),(941,117268165960611931365933084),(942,3350845),(943,554003234286264358),(945,3252549),(946,3318085),(949,3252551),(950,3837377666631099293704),(952,14942340130748496445506),(953,218259904036963),(954,14610298737421724516418),(955,224307217989731),(956,1121517267924459668),(957,3318097),(961,135252682432678),(963,80273342496875),(964,549710667369995814319500083332),(965,756685010740740136),(966,1026900988382969956),(967,954843394345042004),(968,864771401797632064),(969,1143994578694602878),(976,963850593599782998),(979,1035908187637710950),(980,684627416702812184),(981,123155101302916),(984,127008962322503),(985,657604719426961424),(989,67076987822125),(990,1053969319149797526),(995,1643872141999194156),(999,990910679572062229),(1004,1121518367436087446),(1005,810728206269186100),(1012,3837161480654375944197),(1015,1071984270167023791),(1016,1098984424098521116),(1020,801732003204415590),(1021,136901815607429),(1028,468430992672546863),(1031,7969754636150751002757),(1033,972895727750684820),(1035,5704802357),(1037,8120721449),(1038,69521204589670400624230553),(1040,3984965149811403989012),(1041,631424986976139899957829845014),(1043,134704470204557),(1045,69219305180665321144688788),(1047,7969862725840342794376),(1049,815235655193903188),(1051,990910129817165977),(1053,864775251229179968),(1054,8117535783463230546077),(1056,544992186539229222),(1061,69218973125751846554730556),(1068,7248240693),(1073,3837377668281373466660),(1080,7969952790685863182469),(1084,3837377668281373466665),(1091,468430992672366599),(1095,2150098844208105591415719610859524),(1097,1026915284316102793),(1099,73752887527039391577047177),(1101,1117012568181407864),(1103,887298197302730884),(1104,22541666271252),(1105,14647012043646870560774),(1106,1116976830361927800),(1107,1044962122311188649),(1109,1116972980930379896),(1111,609140250887768561334724296852),(1117,116561924366473),(1124,454910295165706260),(1130,2150158270771006118241827769647143),(1135,117661570228375),(1139,7600954872562059493510),(1142,14647106646730057334788),(1144,14905541226988472623148),(1146,56631157776466),(1147,8523595838),(1148,51682885672982),(1149,6383316631413488566420),(1150,6778691661),(1151,9002880402216092672153),(1152,66498963579883003948712076),(1153,51682885394454),(1154,9408852906269715611798),(1155,8523579452),(1156,8302025742199402438809),(1157,13540387581146570522690),(1158,468429892288667684),(1159,544996034964398118),(1160,135251876823103),(1161,55531042127892),(1162,1026943868463816807),(1163,75867068865325044331724948),(1164,689132662241525788),(1165,135802303979668),(1166,9371635122109512581172),(1167,262470492037476332793191841836),(1168,118209446748295),(1169,1098981675319402643),(1170,1098995419684708499),(1171,75264709114048806460637334),(1172,544992186538844167),(1173,140200484683926),(1174,104464947265671),(1175,468429891147554852),(1176,105007722922016),(1177,134153036538004),(1178,69823350931504),(1179,1053947328648847525),(1180,1071984270166769830),(1181,1071984270166769833),(1182,69824827367449),(1183,1148546560659128482),(1184,810736453880905780),(1185,954851641956925504),(1186,963858841211682880),(1187,88521223381056),(1188,127554691555464),(1189,47834460618772),(1190,68010047053911997807755400),(1191,972895730300928153),(1192,140199679279254),(1193,46733808001044),(1194,140203236540585),(1195,118209446723734),(1196,14429741206),(1197,1143998428126150782),(1198,14832607354),(1199,1071984268623085677),(1200,8301741982433502462088),(1201,7969714102104837128325),(1202,74357940935341591244529842),(1203,274854729019115366590001463342),(1204,743151116342337574),(1205,69823350833184),(1206,262468981064678267941168398340),(1207,2150190453584585897409895756611588),(1208,8523595841),(1209,554002134774620196),(1210,136901345706132),(1211,55531511914578),(1212,1098977826827305021),(1213,62871706505693199774892168),(1214,3837386693623106936873),(1215,468429892288651341),(1216,9224471042172615540923),(1217,981901280825409620),(1218,9076897086833690337467),(1219,3837377660034230853670),(1220,77077654932437604500783254),(1221,14966317121),(1222,58035080926024056462180377),(1223,69825162911797),(1224,58336316175701632851804188),(1225,1026926273861558336),(1226,9003056068993060806852),(1227,1148555905367113890),(1228,35737685065760),(1229,130300315705397),(1230,83015275585544),(1231,454892702174330888),(1232,454892702174330905),(1233,810733700538114069),(1234,1121526065091354820),(1235,454902049835130905),(1236,468429892288561160),(1237,119989023840511190087385094),(1238,1026919676791791668),(1239,314473646127153998484904353836),(1240,67076383940677),(1241,1031423831812767891),(1242,125906229502109),(1243,134153036538020),(1244,468400752277372953),(1245,74357940935336641831592114),(1246,136901277777972),(1247,1099004215777730733),(1248,136902083592256),(1249,59379802611732),(1250,486445941139210300),(1251,468412848717242393),(1252,8633945525140149616802),(1253,8633927506343123763357),(1254,7084401004151520624668),(1255,6174695484),(1256,50583239688252),(1257,972895731307823239),(1258,1098981675319574661),(1259,1098977826827509908),(1260,382835108740366361),(1261,92368640614409),(1262,69825297104947),(1263,47833118089236),(1264,81915763957782),(1265,454910295635566617),(1266,9002984002601855197205),(1267,8560320698775009263749),(1268,22542136057878),(1269,238708374114467845),(1270,62870636653085369849487502),(1271,6174507059),(1272,50581561843732),(1273,135252682129459),(1274,136904768676053),(1275,9224480056518695886995),(1276,1040437078246555688),(1277,125906229469332),(1278,76773873955536453938405523),(1279,1121531562716471449),(1280,722988418740655753939327975428),(1281,382841706011574301),(1282,35737685082148),(1283,8412580039323250475072),(1284,999917878962200729),(1285,864795044384964763),(1286,15053034108739421585474),(1287,864776894657568821),(1288,134152566505533),(1289,73751559406503730701631636),(1290,9003056068993060806820),(1291,1026939476591943827),(1292,17047691390),(1293,9002984003701568995476),(1294,35737349365785),(1295,2039934),(1296,2150158270771006118245676865765422),(1297,69827176357953),(1298,67075914039325),(1299,32989308690468),(1300,9408893417772754944150),(1301,47834460299284),(1302,47834460495901),(1303,13825794191),(1304,117658684162199),(1305,855775197189169239),(1306,4058752127208035762198),(1307,46734747344916),(1308,139650863194285),(1309,117657945956485),(1310,66497856833787026402869393),(1311,16443228326),(1312,864796144500572316),(1313,74357239914028594649227462),(1314,9002984002601855647813),(1315,9076811514592278274246),(1316,118761685827731),(1317,468429892288282644),(1318,1117010915222388856),(1319,8412580035474758303764),(1320,69824693108765),(1321,135253286338695),(1322,74962403673991224975474808),(1323,314470321470415540720478142508),(1324,468430991665971238),(1325,4362461201),(1326,69823350931488),(1327,8486452625797618516102),(1328,2211045120615058287353740191547438),(1329,73752444805181622010978437),(1330,14429741209),(1331,74357424264355398253084825),(1332,9076838540034976899143),(1333,12818833502),(1334,972865490711134341),(1335,1121531562716602584),(1336,846776246755106969),(1337,55531042127901),(1338,127006345150639),(1339,56631157776406),(1340,140200686010534),(1341,9076811516241478590614),(1342,4949452701291341344343972727504932),(1343,103366240837765),(1344,9076843046387409870919),(1345,8302003195060381991048),(1346,8523538494),(1347,56630687973398),(1348,7969952809929397239961),(1349,69824827531286),(1350,124807187701924),(1351,124806717800596),(1352,968391031027835033),(1353,1067447680156934276),(1354,9408911461862038323366),(1355,207994783005536658841307095046),(1356,468418346275381265),(1357,8117540287059636330629),(1358,127005539614855),(1359,495453140528324646),(1360,1144019871287713966),(1361,864795044049420444),(1362,1031423832416747653),(1363,135252078354582),(1364,544758907138954726934582444164),(1365,127006345175190),(1366,76775866442597092035838100),(1367,11141300287),(1368,74357940935336641697374386),(1369,69824693149725),(1370,9408893419422022385814),(1371,8301827554674377588872),(1372,468430992873930790),(1373,56631627538470),(1374,8523538497),(1375,140200686035094),(1376,609140252142192199291855085715),(1377,136901949825159),(1378,46734747541533),(1379,9076870068535266418886),(1380,73752444949314401467441285),(1381,8523726910),(1382,125355601207437),(1383,136901815607460),(1384,136901949825174),(1385,69825901289497),(1386,292763116058705949),(1387,69823657410009289765077124),(1388,1148522370530746503),(1389,69823350874141),(1390,1035926876180766772),(1391,14647138180723541983236),(1392,14942340133497879494722),(1393,1144039658134085701),(1394,454910296977645593),(1395,1144039658134380649),(1396,98966516015165),(1397,7785287196512965771396),(1398,7859263343234412232836),(1399,70730019575680607756501149),(1400,1026919679208005684),(1401,1148546563343458440),(1402,756688860172288040),(1403,810732055700734004),(1404,69823350874137),(1405,292768063391211537),(1406,4949452701289053749914950640992326),(1407,564567155771003225575670390932),(1408,454914145603788825),(1409,56826191711672146827321412),(1410,382843355748802580),(1411,752158315597078564),(1412,7674638256168252833801),(1413,869298093987987519),(1414,144131132672245765),(1415,57181383041069),(1416,136904567349401),(1417,727940178934465571109608914950),(1418,46731391868947),(1419,207993875794555023565875363844),(1420,887303695062114436),(1421,14942159953224739758086),(1422,981897982156210240),(1423,631424986680919950936589779111),(1424,1144034165945630846),(1425,8523595835),(1426,14647097636780345917465),(1427,9371914346387263750270),(1428,876604),(1429,15302434957),(1430,876636),(1431,6174507067),(1432,119687567112827634096349201),(1433,69827176046639),(1434,6174711875),(1435,4021858607171692167176),(1436,1098981675319459988),(1437,495453140528414807),(1438,32038895664264827462058000),(1439,3984965149810598518789),(1440,3837242549296160636935),(1441,22542136057876),(1442,58830852235300),(1443,57181383336013),(1444,127006345150630),(1445,57181383303245),(1446,50581897322528),(1447,5704917069),(1448,6174548027),(1449,65289927246456911280939156),(1450,4021845122763840700453),(1451,468430992672219143),(1452,468430992873758767),(1453,382828510462550021),(1454,486445941273698340),(1455,486445941273698372),(1456,8523702366),(1458,468430992873545735),(1459,9003002018100078477460),(1460,468418346409599001),(1461,126455112474729),(1462,69823350923296),(1463,207993875794555024665588318212),(1464,108312969494662),(1465,3837377682025805750308),(1466,549495786166698034),(1467,4362559520),(1468,220702222412103702),(1469,468400752277233669),(1470,17614380564832752441413005195878645764),(1471,1148555359436914878),(1472,468400752277356569),(1473,454892702778163205),(1474,118210252152982),(1475,8301994206003068993669),(1476,14966317118),(1477,55531511930965),(1478,427876601364160532),(1479,140200686034967),(1480,1783486482179801134),(1481,47834460635158),(1482,32040297616812779986280454),(1483,12953043051),(1484,69826370846779),(1485,9408852905719624155286),(1486,8449478080002792603676),(1487,3837386660635610390535),(1488,269902968788186869195566759980),(1489,33551602663459632861003820),(1490,114905944997896),(1491,6107603004),(1492,9408947490659057287334),(1493,14905446628855839596585),(1494,1108013067185963183),(1495,1098995419684708509),(1496,117110941851805),(1497,981902380337037398),(1498,9408947493957323702462),(1499,9076798001594171441302),(1500,21103644601263457654040081686669410348),(1501,6107603012),(1502,136352394887288),(1503,468429891281420293),(1504,116004651442244),(1505,103908211408928),(1506,73752887684684622807072900),(1507,56630687506451),(1508,9187505472788638302376),(1509,75264635322568359554629783),(1510,3837138965954975301639),(1511,4949487368146208612756414021615764),(1512,7084364959959796064320),(1513,427876601364160520),(1514,77078245480477032680317118),(1515,134153036538019),(1516,9076798001593969074199),(1517,14905203422929881440260),(1518,959366236432547868),(1519,7969952794534355206277),(1520,7859209291242790887558),(1521,999917878962077831),(1522,9408911461862038323398),(1523,8523726942),(1524,66498484090639526938181777),(1525,495453140528439383),(1526,35737349496864),(1527,3837386693622905561120),(1528,57181383442509),(1529,6778740821),(1530,130307430326404),(1531,9408965511654300860594),(1532,2990405),(1533,468430992672694351),(1534,1765480330611507246),(1535,1324083581899038729),(1536,1031423832416878740),(1537,8560104494653659848837),(1538,1107989973884592297),(1539,815218059786289237),(1540,116004651442196),(1541,69825901322327),(1542,454914145603756037),(1543,423386199231766547),(1544,2089209),(1545,67077457584181),(1546,14966907031),(1547,1747456585514975276),(1548,515044718053547161499015979150),(1549,4219246330294658346999938901147780),(1550,9002857884217955819673),(1551,9187451443338951557268),(1552,14832099388),(1553,454899300049461268),(1554,40878426359450087458638480498427609236),(1555,609136020865042665328319053961),(1556,9076770959651415163015),(1557,9076798002144061571225),(1558,7969808679346279424133),(1559,126458804101254),(1560,609136020532996765652402487430),(1561,74357424381469331744276614),(1562,50780529785106249844572200),(1563,9371914347487110922366),(1564,125906229428372),(1565,972865490711117959),(1566,73753035317174659844440212),(1567,8412674663849263308932),(1568,73752887527039391577047172),(1569,959370086871089300),(1570,9003056068993060610221),(1571,6198813158030546354216),(1572,9003074085041173471396),(1573,5903665252851260727429),(1574,9076770979996407218326),(1575,6678478045741919027240),(1576,91816133959767),(1577,144297005627753958997277645950011090026500),(1578,2150098845719447346883892655210500),(1579,67075914219597),(1580,468429893161099300),(1581,9003024538847128756372),(1582,163423802254450952530827460612),(1583,722988418703555085364703068164),(1584,101552757571491347288137769),(1585,1031423832416821381),(1586,7969961813278951940243),(1587,52232909922324),(1588,1581123),(1589,8301994206003069091976),(1590,117110136447109),(1591,9003002018649834406021),(1592,9187469459386929922181),(1593,9002898420463094104198),(1594,9187271275161513533573),(1595,29139004497942),(1596,972885831676248197),(1597,1148545463832068262),(1598,3837386693624247787561),(1599,549711876332749477534313398420),(1600,604186074354943536044875022504),(1601,88859885128367218314510342),(1602,1031427680908943508),(1603,5839020054),(1604,127008962560169),(1605,544974042382540808),(1606,15033966718),(1607,8523368657784919343254),(1608,1044931881915850887),(1609,1044961020786090148),(1610,69823350833177),(1611,959366236768223379),(1612,972894629648474259),(1613,544758906216522944908151144581),(1614,9076770979996205965462),(1615,1008890439305052292),(1616,9002984002601856114836),(1617,292768063391268881),(1618,1121499673456427156),(1619,972895727280791687),(1620,66498963746517840032841861),(1621,9076798002144061571207),(1622,8191327264457945694343),(1623,1121518367436087431),(1624,604184865318429938479590047876),(1625,9076770979996205637767),(1626,17593863946257),(1627,35738289143833),(1628,968373436022988947),(1629,9003002018649833898131),(1630,8191327264457945718919),(1631,8302007728900203028615),(1632,6979870728),(1633,792726454291046533),(1634,8523374642),(1635,67076383744045),(1636,9187586568371612352681),(1637,7563957791726800871560),(1638,73752739953073056797147238),(1639,1062977070777794597),(1640,69824827506713),(1641,126457663250599),(1642,51682885672985),(1643,1107983376009314367),(1644,9076798003793396162710),(1645,135251071516819),(1646,614085967227608350223638904980),(1647,136904768790744),(1648,1144037465621381325),(1649,8302007697010741919892),(1650,968378385436033174),(1651,1013431976379072665),(1652,50581092057133),(1653,69824827367446),(1654,127005539770518),(1655,959366238378950809),(1656,999917878961578119),(1657,141574414020232330463151398429264567140358),(1658,56630687997974),(1659,69826371051545),(1660,1031423832416788613),(1661,50033618206745),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1664,1022438075987951764),(1665,105007723020320),(1666,47833118089224),(1667,1107991623152033961),(1668,35738288914461),(1669,9150292209824074612856),(1670,9076770979996205891737),(1671,64383048409795006278344831),(1672,17614299415393040341799765633659158572),(1673,292749920375586836),(1674,83019436843090),(1675,35738289143837),(1676,4362584093),(1677,1144037465621504206),(1678,262463237744553761983627837444),(1679,1148541614467629209),(1680,17282053276049279143041953820531924996),(1681,175807434773135138068101242884),(1682,9076870068535265902742),(1683,130857387729065),(1684,628944875140655635248625090734),(1685,12818833495),(1686,91269532475479),(1687,136904567357609),(1688,468430992874053668),(1689,123159933731020),(1690,262470492037476332790507159556),(1691,122060287959187),(1692,1044931881915957381),(1693,954848886466486293),(1694,118211661512857),(1695,69824827506767),(1696,247617931981227830882779701269),(1697,14647012045846229434372),(1698,8560329705974398263431),(1699,163423802254450953630540414980),(1700,1648378493358686257),(1701,46733271146525),(1702,631424986976139924156146090146),(1703,2150158272886700103058918511525892),(1704,75264118773202451481403598),(1705,232759024658408804971605827588),(1706,1103508916728570009),(1707,117661570228361),(1708,47833118220313),(1709,9076870067985376362662),(1710,3837377660034230853640),(1711,32946955245681382145564691),(1712,2150190453584401461496005454520324),(1713,1012666085185398941849200246788),(1714,1108003717779865753),(1715,5903665252851260653701),(1716,972865490711109768),(1717,314473646016356425058098823212),(1718,13745371881480),(1719,1013416031111069748),(1720,382835107062530056),(1721,9076834016644946051240),(1722,972895727750684808),(1723,8523710556),(1724,69825297244231),(1725,8523726913),(1726,2150158273491163044391430826016772),(1727,135252682383526),(1728,35738289045529),(1729,83020040822866),(1730,468429893160902701),(1731,8707908163813708046500),(1732,38386863166016086363029548),(1733,7248502869),(1734,8301994187861127233671),(1735,135802303979684),(1736,35738154827793),(1737,9002826357369887465533),(1739,139654553649254),(1740,88859885123832280323784710),(1741,8302030241949530955840),(1742,15100526699),(1743,3837242545447534395399),(1744,47834460495897),(1745,144296839210555928168030771995941166981159),(1746,12885778485),(1747,9408654723692492734566),(1748,3210102801932419801110),(1749,292763115253374996),(1750,727940178381166844334135607302),(1751,564567155512712779746717704340),(1752,68916889154720540321357977),(1753,7248289851),(1754,17614096576441723279861470218716069894),(1755,9076843046387410583687),(1756,5756073284763294662684),(1757,1107991623152009366),(1758,140199880605846),(1759,2018388960061820269284362229142769564978970645),(1760,2150192936718957399751202279915528),(1761,17614380537604419101869493894460342280),(1762,7181320242),(1763,118478567704390695104086022),(1765,103912372346909),(1766,8523702364),(1767,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755682,get4 s2755682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c2b2839f1b11 0x144c35d833d0682 0x134c27a84f7090a 0x1dd42b285548d77) (w 0x2f9c62b81b9094e 0x1c1c5b086b511ee 0xc028810701e6 0x134c47c85130d76)) (q (w 0x36620dcc15f0a9a 0x9843a18da30e72 0x1af41b486de8a9b 0x193c2da8be48d77) (w 0xefc1f147858c16 0xc2b28db4911b 0x14427a84f7090a 0x2d8e47c84d30a26))) (q (q (w 0x10d46c4c7710185 0x1b246cac6710862 0x5145b14dc9890a 0x36744694b6391f2) (w 0x6e40af8b631b3b 0x3746353836496c7 0x2dc1e78819127d 0x15ac2b287749ba7)) (q (w 0xbce1798b309bab 0x234c47786f51109 0x233c37a88809663 0x289e1c68a269baf) (w 0xa1c1b78b75047d 0xeec1df874286df 0x10d42288cf296eb 0xf8c1df823e99e7)))) (q (q (q (w 0xc6c1998bab04ba 0xf8c1908baa9bb3 0x376e5948b750c76 0x376c1028dd90671) (w 0x15ac59484670876 0x1c343838395174e 0x1c1439b80330f36 0xc0688051020e)) (q (w 0x376e1ca88789bb3 0xf8a6ecc4f11bb2 0x36d45ba86bf1756 0xcd419b8dc50ce2) (w 0x35042078dad040a 0x1cdc386870709a6 0xc06881070e0a 0x3764279897700a2))) (q (q (w 0xb340df4dd989a6 0x10c46ea4ddd8596 0x1c1c26985131bbf 0x37865988003020e) (w 0xb1c16281d9037d 0x6bc06042c785e6 0x3782060cddd03b2 0x144c6ec805101a2)) (q (w 0x98a0d7c8f909a6 0x1afc3a182c70182 0xcd404d86710aa6 0x103c6d68db5040a) (w 0x134c228844d1a82 0x1c1c3938715020a 0x14408387050e6e 0x6bc279800301a2))))) (q (q (q (q (w 0x134c2898dd91662 0x37544bb409b91f2 0x26c00184d30862 0x41c3838dd91662) (w 0x3440dc815f0006 0x134c289805116c6 0x1204259409b91f2 0x2dec22f8d9905ea)) (q (w 0x159c6a980230052 0x33cc2798dbf10de 0xc2698431086a 0xbc41cb83ea8183) (w 0x6e40af80c0835f 0x144c0288b6301a2 0x30604d88f909a6 0x10c4679856709e5))) (q (q (w 0x354c005874109a6 0x144c02880d10006 0x8fa163c8f909a6 0x10c421a84670e7a) (w 0xb0c2b5856505e7 0x2dec598826109e6 0xb1c011802b0052 0x2d8c0dc815f0006)) (q (w 0x23e4269851300a2 0x348a04dc0c10136 0x23e427985130056 0x36d2060c00309a6) (w 0xca0dcc40f086e 0x6e42338517028e 0x162c07984d3081e 0x12c6cf42c78b22)))) (q (q (q (w 0xcc226c1470a2e 0x134c2c8858b08ce 0x154e4fe80e68967 0x21a2b3c003058d) (w 0x51c28b40878076 0x7fc0fe835c8d7f 0x1c9e6eb88e28e2b 0xe76102839d0681)) (q (w 0x28343a0c31d0e1d 0x13dc410833d083a 0x134c2c8820b09ea 0x1c0460b48218006) (w 0xc741a082091b9e 0x2eac5e649fd8676 0x2d8e3b8891f00ee 0x98c3ca82eb0e15))) (q (q (w 0x145c023804f0c76 0x1b3c4fe8b63094a 0xcec59486690636 0x2cc24fec3951b9e) (w 0x16442334b638b26 0xc743878b63179b 0x95c1694b638006 0x16446be425784b6)) (q (w 0x371419d8dc90a2e 0x13d42b589fd16c6 0x134c00184f718ce 0x98c17684c285a7) (w 0x1dc3bf823708ba 0x8de3ab891f086e 0x145c023c04708b9 0x305e2528b638942)))))) (q (q (q (q (q (w 0xc6c1988b29046e 0xcc622682050006 0xe346e48b63046d 0x8141988dc50676) (w 0x13d42b582d3089a 0x134c00184f718ce 0x7a45858aca846f 0x1f9c46988851662)) (q (w 0x15343aa42d38c4a 0xe7c17482c305a6 0x994336831b070a 0x9c19e834104c2) (w 0x27f411b80010412 0x13d427b8c670ad6 0x12ca11bc4d30006 0x13c43698623090e))) (q (q (w 0xc19a83330cd2 0x15ac00184b285a7 0xb4c2798b290663 0x8dc26983350666) (w 0x1536243863a85a7 0x159e2698dc50acd 0x1a8c2da864f1ab5 0x8dc16985668da7)) (q (w 0x2f322b3c15f0136 0x7da3aac0030066 0xfaa0fbc56b05d6 0x7dc4fec3e3036e) (w 0x18ec3b9879683ef 0x16440fb47978ce2 0x2cc62698dc50006 0xbb416281d90379)))) (q (q (q (w 0x19c435c891f031a 0x10f402682630ee6 0x51c28b804b00a6 0xc23387290e4a) (w 0x37140018dd51b8a 0x16442b5854b09a6 0x81419b87551662 0x13cc2a5856b0662)) (q (w 0x3cc1698dc50ace 0x2b1404d815f046e 0x12cc410404d89a6 0x82c5a38b45089a) (w 0x57c00184d3009a 0x16446ea404d8136 0x2a1c2288550846f 0x1c3c06c82d38a2e))) (q (q (w 0xcc60a687aa85db 0x145a21ec4370d7d 0x114603b8c5f009e 0x305c3b88733086e) (w 0x164469a84b38002 0x1cec16945518b16 0x2b8425980d10e66 0xb4e2c5802b0aa2)) (q (w 0x80c2264567881e 0x237406a85431872 0x3a400182891b8a 0x150e30585cc8513) (w 0x6760ce819b07c9 0xf2a2a1c5b50a85 0x2dc14e43cb816e 0x1ae605b87bc853b))))) (q (q (q (q (w 0x272235fc0b71395 0x2dc1d44725816e 0x1dce05b89368753 0x2ad23dec0b7127d) (w 0x2dc5144821816e 0x24fe05b8af2926f 0x62009c0b70025 0x2dc00e4019816e)) (q (w 0x272605b8bce803b 0xc124e5c0b715dd 0x2dc6a64305816e 0x2de05b89889453) (w 0x21ba198c1490661 0x1c941a442898512 0xac14485669313 0x13404d800309a6))) (q (q (w 0x114255ac2550a22 0x1c743a98731094a 0x408482890e32 0x20ea228c003000a) (w 0x1fdc19185b318c6 0x23fc40645b38fae 0x1fb2398c3230de6 0x2bbe3f08ac58de2)) (q (w 0x16cc39386970e62 0x1bc443a47318e4e 0x164c398886915e7 0x134c55a84f30ade) (w 0x95404d8511009a 0x2ad6155863a8e63 0x25e618c869712f1 0x1c8454380d10211)))) (q (q (q (w 0x1c86015800308ce 0x159a2d9c5b31101 0x26c2888003009a 0x20022b3c4f304aa) (w 0x16ca598c1dd03d2 0x16ca5b1c727173a 0x1cc428884d3146e 0x164c12a804d10be)) (q (w 0x32342d9c2550136 0x49408a8db8973b 0x1fb24c8c9910242 0x35bc5b189910dea) (w 0x1342888b9d1456 0x16ce39885b304aa 0x23fa398c0130fb5 0x164c2d948ff8d2e))) (q (q (w 0xb4a2d9c2550136 0xa2427986d5090e 0x134c081856f0736 0x1444001804d0136) (w 0x351a144c5b304aa 0x159a169c003028e 0x2b6400f456789a6 0xc8c34b8cf91426)) (q (w 0x27f24c8c803101a 0x30a0fbc1f705e2 0x85c338825d0bba 0xe2c1cc86c91756) (w 0x37543b8872f03ee 0x351c06a8517094a 0xc02684d318ba 0x26c2a585b30a22))))))) (q (q (q (q (q (q (w 0x3442061c56b04aa 0x1b2617582f10b22 0x15ac22880c316f6 0x26c26985670a96) (w 0x9542888003009a 0x2ca2061c2890b66 0x21bc6e288dd12f2 0x95402684d30186)) (q (w 0x372428b40c381d2 0x1ccc39d814505da 0x1644570855108ce 0x7da144c0030966) (w 0xc02682890b22 0x26c63384f70a22 0x134c06184f50ad6 0x9920fbc2550b66))) (q (q (w 0x13dc01680270d92 0x16cc06184f50ad6 0x95428880030136 0x364a0fbc1f709a6) (w 0x2ca440383190d2e 0x1f9c4378dc511ba 0x13428884d303ee 0x30e12a80c31456)) (q (w 0x9720fbcc8d10fd 0x30a144cda316b2 0x36c440042ed9716 0x11463f0886910fe) (w 0x97416682cb0379 0xbe458942cd96f2 0x366404181d9059a 0x34c3388b550b62)))) (q (q (q (w 0x1d44084800501aa 0xb4c38d87390e52 0x152c001877508ce 0xb362c886370d8e) (w 0x16c46cc8ae10e75 0x4011802907c2 0xc26989c5059a 0x30c2b7856b0136)) (q (w 0x13c412a8511009a 0x2bc0de42cd85da 0x2fc0de40af83b2 0x2a6404182630172) (w 0xa1c1b4836f015e 0x1cf43ae8729074a 0x145c25284590e2e 0x134c00280d101a6))) (q (q (w 0x19b42b5809b0006 0x1b2c2e382070b82 0x134176856f09e2 0x2be06182550a22) (w 0x1c6405cc5910ea5 0x1b2c59f80af0212 0x26c2a58003059a 0x134061856f0ad6)) (q (w 0x2be17682550a22 0x6f616782cb1595 0xa41f085b11b31 0x76608480010046) (w 0x19c418f82890e89 0x16c42e186c70c6e 0xa26385875a850f 0x30c26980af1225))))) (q (q (q (q (w 0xd241018b44815f 0x2e5a166c121075e 0xb34403856f1b9a 0x2bc3f3886f110a) (w 0x30c12a804d0a22 0x1afc16f8a28815f 0xd3c1a486750766 0x200435383230242)) (q (w 0x1f84416886911b2 0xb4e20a80c2859b 0x16c41438b550b81 0xf8c16582f2850f) (w 0x6dc1b942df84ba 0x20c16f836d1756 0x171c6cc86c70d96 0x1c5c3ba87390ee2))) (q (q (w 0xb7e2a584a508ce 0x6d46e1864904ad 0x2eac1df8a5b07d2 0x2d544e2838b123e) (w 0x1e8c14382df040e 0x34c28b84a50ee2 0x152c00280d101aa 0x1c6c39c81d881a7)) (q (w 0xb4c27b80d3046e 0x1444001804d09a6 0x2bc17680c3168e 0x26c2c982550136) (w 0x30c2698a7304aa 0xe1453888068137 0x2cb459482030ade 0x26c3f3886f168a)))) (q (q (q (w 0x30c12a804d0a22 0x26e33486ce809b 0x2be026815f0fa5 0x29e2061c21f1311) (w 0x1bd443440d383fa 0x34e0ff80d282bf 0x88430c86971879 0x7661208724836b)) (q (w 0x8de00e80190e61 0x95e30c821d09d1 0x7fc0fd8c011061 0x186410e8c92850f) (w 0xb7e37e88d885a7 0xb1c42f42ed8de6 0x10340748877036a 0x13442384d309e6))) (q (q (w 0x13d41768b8b1102 0x26424641b589a6 0x4c00e878a8133 0x2d445a6874485db) (w 0xdb65ab8c82863f 0xc7c1f582c507c9 0xdbe1ca86d4863f 0xe96387804b0a2d)) (q (w 0x34121f0c6690671 0x134c0778141074a 0xe1c1c88744874b 0x27ec4bb87e288b3) (w 0x12ce1d28466891b 0xac59a81b50b22 0x13a628584d309e6 0x106c47186f1119d)))))) (q (q (q (q (q (w 0x2bc4fd848d09d2 0x134c279850b01d2 0x12361cd87f28837 0x2a941138af5126d) (w 0x21744bb88531872 0x3a402684d31022 0x1ef2274c3230a16 0x9243c6835d044a)) (q (w 0x1c840ef88db06ae 0x1c1c06780f11322 0x1a9c2c88775087a 0x2e2c14388e3119e) (w 0x3a41ec84e913f6 0x134c279802b166a 0xc8c19781b50a16 0x13cc207841b02b2))) (q (q (w 0x21a2112c58b09a6 0x1f52143c7e101fe 0x13cc59a850b058e 0x117220dc22509a6) (w 0x1294250851702b6 0xac59a841b0966 0x6d428584d309e6 0x162c26984f3081e)) (q (w 0x12ce1f086d08837 0x13a61b783950b7e 0x13a627485b91359 0x89459a82c71089) (w 0x13428584d309e6 0x145c3d8886c8a23 0x1c1c07880d10e42 0xac2698775087a)))) (q (q (q (w 0x16442c5840f10d6 0x8942748159166a 0x6d428584d309e6 0x2cd4163841b0a22) (w 0x3c6269850b09e6 0x6d629387131081 0x8960ff81fb069d 0x1f52163c5b10b89)) (q (w 0x4164d187cd020a 0xf9220dc1c502c1 0x3f41d244e98716 0x119c0fb83a593be) (w 0x3c42a5856b0b22 0x277a288c7e1112a 0xcc4410455181d2 0x159e4168219043e))) (q (q (w 0x5642b3856f0599 0x161c02688510a22 0x26d46d742cd81e2 0x27343de8c048a23) (w 0x206435383230766 0x86418482748acf 0xb3637882cc8b67 0x1641ae85b30f79)) (q (w 0xd7412387908b67 0xadc41087bd01c2 0xc8c0d581a70692 0x12b22e3c3630d4e) (w 0x12b61ea87bd0d7e 0x171e40c85670b8d 0x1afc1b184350f4d 0x52412082490a2e))))) (q (q (q (q (w 0x12b41a9835d0272 0x192609086a70646 0x4e454389551069 0x19240fe820112a2) (w 0x134c09081df06ae 0x91c4a846498646 0x1be03781648d93 0x3c42a583a508cd)) (q (w 0xb343788868874b 0x8741598274859b 0x1ef433d8689135a 0x91c045835b06c2) (w 0x13dc57b87db081a 0x20540748113023e 0x53449642b38d4e 0x44c08f87aa8e27))) (q (q (w 0x134c21e80328e2f 0x1c1a394c8950e43 0xd0418e802d087a 0x119c39484f70676) (w 0x15ac2a584d31baa 0x1bcc43f8395112a 0xa72394c2cd01e2 0x1ca2398c2ff0612)) (q (w 0x1bd43eb47298b22 0x2b146d082cc8ea3 0x1bd4423475b8e52 0x7a40ef87f68ebb) (w 0x56400187208f63 0x10d464488828e43 0x1c1a403c42f1326 0x145c0a28147082e)))) (q (q (q (w 0x1bd4390894b100e 0x1d740ac800309a6 0x15ac3ba8467009a 0xc16680f10a96) (w 0x1ca43ad859102b2 0xcec20b87408e43 0x134c21e875509ee 0xe54001859108ce)) (q (w 0x1c842a581590ad6 0xb3607882cd0eb6 0x1c8634b8221136d 0x36ea394c2cd05bd) (w 0x1d061a4891b0432 0xd8c13a82d70d7d 0xd744ad8091043e 0x210c355824919da))) (q (q (w 0x16c4641475b8646 0x1d6c4758435100f 0x4844fd88e3087a 0x37541d287390fda) (w 0x21d4394888b0b22 0x22b4026885d09a6 0x3c42b7880d0ad6 0x1ca66d083a5859a)) (q (w 0x2a1c2178c8911d5 0x2b8c38381450a2e 0x134c21e88ad082e 0x10f43aa84f68eb7) (w 0x1ca42c88dd50eb6 0x13442e854b09a6 0xb34078856b115a 0x4e447c40f1874a)))))))) (q (q (q (q (q (q (q (w 0x211c5c788f8859b 0x201a1d2c04d108a 0x1ef405b47298e6e 0x4842568352816f) (w 0x6400f47558d4e 0x1f823adc013003a 0x1f5a3a8c1410ea2 0x201e09c8abf0282)) (q (w 0x23e440381410fa9 0x27ec503480781e2 0x2afc269850b01d2 0x24b61d288f90272) (w 0x171a0afc15f10bd 0x171e0cb89470242 0x2afc2e3856f0fed 0x24b42b188f90272))) (q (q (w 0x3c440383a502be 0xe960a087e082bf 0x142c47c81410181 0x7fc0fe89508b8f) (w 0x7245ac83e6900f 0x3e41cd87e30fca 0xa7c2e383b90e86 0x2dc4fd835319da)) (q (w 0x57c5a886a70646 0x14438380e9015e 0x13cc01580d10a26 0x201c59a850b09a6) (w 0x171e07888f90272 0x1ea21d2c3a511f1 0x24b63e681190256 0x91c0a087cd095a)))) (q (q (q (w 0x1a9c191835306c2 0x4e440380af0ade 0x2be07885c711f2 0x2bc2e3ccd50fa9) (w 0x1adc2aa40af81e2 0x1c340e4831e8aab 0x3440ac80030206 0x30426984f50736)) (q (w 0x144c028815909ea 0x2002060c8f909a6 0x40e428882d0eaa 0x192467684351009) (w 0x77c288431f8646 0x201c3f988210242 0x1b2218fc04d063e 0x4e418f46498646))) (q (q (w 0x134081856f0ac6 0x23e426985130272 0x1f6a081c0c10ade 0x24418fcced0656) (w 0xacc1ab817d15ba 0x1fd40ef884509a6 0x3042b7810310d2 0x134c47c81390a26)) (q (w 0x3c40af80af009a 0x30607883a4815f 0x2cc4400871719b9 0x13b41e78713145a) (w 0x214443f86af0a1a 0xf92081c2cd009a 0x337438381c316ea 0x13b407480d1020e))))) (q (q (q (q (w 0x57e1ca81390d5e 0xcec27b831d0371 0x57a159cba709a6 0x20b444a80b7053e) (w 0x14341ca82b30272 0x1440268851112a 0x40c47c84d30a26 0x30605780c101e2)) (q (w 0x23e2081c05904e9 0x13ca0afc0f10ea2 0x2e9c40b84d30372 0x41c3838ddf072a) (w 0x205c1ca82b301a2 0x3c447c851300a2 0x57e057815f09a6 0x1c9c64486f51105))) (q (q (w 0x10dc3838dd512ee 0x134c21784350862 0x1d7428981590006 0x3cc078804d09a6) (w 0x3040af80af020e 0xe961958cec86af 0x13dc527840d05a5 0x2dc3ae86f509a6)) (q (w 0x1343ae82cd100e 0x3061ab80c101e2 0x6e4169cdd509e5 0x41c38384d30862) (w 0xe545d382b301e6 0x144c02881590006 0x30407888f909a6 0xbb2057c0af02be)))) (q (q (q (w 0xf2414e40c18032 0x1a2430988a682bf 0x10d447582b399da 0x144c026885d085e) (w 0x3c447c813909a6 0xc8c67640af815e 0xbb61d2879281e3 0x21521abc593015d)) (q (w 0xee409c84351556 0xd5c36f88f90a26 0x2bc02684d30d6a 0x2d221e7c04d108a) (w 0x1c9448d46c98492 0x1f441ad83530482 0x23dc1dc80e90282 0xd5c05788f90272))) (q (q (w 0x5140dc46f5879e 0x13dc269851307fa 0x134c28588f90aca 0x1bd61ab86f50a17) (w 0xd5c37a8cd50fad 0xd4a2e3c3570b8e 0xee41c281391236 0x2cc447b8a511516)) (q (w 0x57e1e6815e8deb 0x1bd4285c0e90a15 0x1bd61ab85c7015e 0x9c61a4827107f1) (w 0x241c2b2843512cd 0x129c1688271070a 0xa6c0be851317ce 0x23dc47c83b90272)))))) (q (q (q (q (q (w 0xc05784d30d6a 0x171c1ab86f502b2 0x9c61ab850b079e 0x4e407888f51105) (w 0xd5c1e784d311f2 0x9cc49c427184e2 0xee432183f904d6 0x259a135c8f717ce)) (q (w 0x241c14d82d10aca 0xc35a88f717ce 0x2bc69f85c702b2 0xd5c2698513086a) (w 0x10bc56e826b070a 0x23e409c817d0a26 0xd5c4a0885f09a6 0x9c405783cf0b8e))) (q (q (w 0x2a9a135c3570a16 0x105c6a742718d56 0xf3e0e18a5c84e7 0x9ae0578abd04d5) (w 0x142e07780fd0e1d 0x117a2e3c2d10c95 0x15946ca46f58902 0x1c9e1ff84d30d6a)) (q (w 0xf8a3a8c2a90671 0xf8a3aac6dd1a92 0xc74393475d9666 0x6e620a83fd0372) (w 0x3cc08387071ba9 0x6e2393c4f709e6 0x1c9c35a829b0aca 0x144c0288be7094e)))) (q (q (q (w 0x34720dcc4d3102e 0x331c35d80f3020e 0xb440dc890709ea 0x23e42898be700a2) (w 0x134c35a88f7102e 0x2be1ab826b015e 0x115a0dcc7390ee9 0xee4364426b8902)) (q (w 0x18a459d86dd11ca 0x1b6a1abc6270c4a 0x178c47244818b26 0x189c31282350492) (w 0x1aee20a85c08bc7 0x2cec4728c8911ba 0x215c31386250c46 0x1fe2393c04d015e))) (q (q (w 0xd5c59d87270b96 0x19c42f183190c4a 0x215c31384d30c52 0x22ba026c0af009a) (w 0x25d441f40af8646 0x17ba1abc1fb102a 0x3e43f54347868e 0x3841c145cb9016)) (q (w 0x19d410c88ab053a 0x1afc499834906c6 0xd4c1ae8241048e 0xc8c47986a7095a) (w 0x178e02686f70707 0x602393ca530bdd 0x1ef2403c1df0a7a 0x1a9c1ae8275055e))))) (q (q (q (q (w 0x22be37888f2914f 0x38c3c948f9809a 0xde42db86ed0d1a 0xedc5688ac30492) (w 0x1a844fd8a13015e 0xc8c34989d7069a 0x3a447c8975043e 0x3e43f648f987b2)) (q (w 0x3a4556895b101a 0x25de376887292a3 0x25e643a8869009a 0x262640080f90fc1) (w 0xd7a4c8c2cd1559 0x26d633d89a394d6 0xd741ea85e311b1 0x1a4c1a686bf0482))) (q (q (w 0xc8c02683830d42 0x2736539880a8bc7 0x10224fec8a51041 0x281e2db868d01c6) (w 0x1ef4561835d0492 0x87c4a886c11042 0x1a84349897513ae 0x27ec2f188f911ae)) (q (w 0xf64074804d0646 0x21d44bb886891f3 0x3a41ab8abd11f2 0xb346dd48f9809a) (w 0xebc1a4891b0432 0x1bf446b49518646 0xebc4c849779112 0x2646191834d0dae)))) (q (q (q (w 0xc8c4eb8dbb1559 0x1a8434982cd145b 0x1b5c074859312ee 0xa261558288859b) (w 0xb3616689bd10e5 0x29e445282410185 0xe0c44485cb157e 0x30e19180e911e6)) (q (w 0x65c1d785671115 0x3e441d87d68acf 0x26f644587f71042 0x26f4527cd070e49) (w 0xd344eb821f0ace 0x30c350869312ea 0x21d2061c0e90646 0x30c439885f0dde))) (q (q (w 0x3a41ab88f9059a 0x164c47a40c3809a 0x23e62c98cd4859b 0x22ac12385b306c1) (w 0xc8c1c181190256 0x2af447986a7107e 0x28ac40545b3809a 0x4d2538c04d137b)) (q (w 0x29c2539c0db1476 0x1e4a2d9c0c30b66 0x5240a683d5157a 0x87c1208aa706ba) (w 0x30741ab89750d7e 0x1a4c35083230242 0xb5c08181569533 0xc8c35f824106ba))))))) (q (q (q (q (q (q (w 0x4e454541038d42 0x2bac20589ba95b3 0x28b408c812b07ae 0x2a9c1b081fd048e) (w 0xc8c36b8ad915a2 0x16cc34986a107b2 0x1341ab85e29377 0x4641a281028bc7)) (q (w 0x9f432f89388207 0x238c69888eb0c2a 0x91c52980590f7a 0x80c10c81571586) (w 0x14340818acf0e42 0x28c408c86a10646 0x86441041038a1a 0x91c35f8793159e))) (q (q (w 0x40c553836103fa 0x26ec2f181190256 0x1a84191804d1532 0x245c50345e38b66) (w 0x1c5248bc2410492 0x1bdc40049bb87ae 0x281e2f185b31566 0x2ba518cd3111d5)) (q (w 0x1a8448b86a10d26 0xc8c349834d13f6 0x28c2057c975043e 0x1dcc471827d0c2a) (w 0x91c02c83750f7a 0x275c10180af1586 0xd5c4fd8975069a 0x2be3498323009a)))) (q (q (q (w 0x28ea1abca2b003d 0x2bc06d8357024a 0x178c50380c307b2 0xd5a48bc50d0b66) (w 0x53409a4a318ff6 0x245c09ac0db001a 0x16cc1ec84ed015e 0x28e248bca070bc6)) (q (w 0x28dc4024a3b87b2 0x5045434a9989a6 0x2bd626987cd15bb 0x186c37685410d61) (w 0x2a645128af49627 0x2c4c2db868d0d66 0x13b408a80df1476 0x1a4c35083230a1a))) (q (q (w 0xd841238356944b 0xa741578a2518ea 0x3c41c2834506ea 0x2a9c1b081fd1426) (w 0xf643498ad10d42 0x2b043c943458646 0x8642db80b7053a 0xd143fd8acf0e42)) (q (w 0xd840fe82471426 0x245c0788ad1154e 0x1a8434985e3140e 0xc8c06183d90b66) (w 0xe0c2c98950816f 0x34ac1ae4345907e 0x29e454588f286af 0xd1408c88ab048e))))) (q (q (q (q (w 0xebc1b183230272 0xc8c3a04345809a 0x16ce10c815e8707 0x91c1b0835b1b1e) (w 0xd141c181191156 0x20fc44483af06c6 0x26421a2c323009a 0xc8c1a685670b26)) (q (w 0x40a1b1c6930d42 0x2062081c12115b2 0x16cc3c843838fe2 0xd8435f8247159e) (w 0xe0c0818ad1154e 0x1a4c1b181190256 0xc8c0cb83450d42 0x28dc4054103816e))) (q (q (w 0x4e454580ae868b 0x2bc5e88a72815f 0x2be538850d09da 0x275c392815f1809) (w 0x1a4c3508323194a 0xe0e1918a4e86c7 0xd8c06d81351462 0x29c435084ed015e)) (q (w 0x1c541f78bd6815f 0x1a4c35080af1032 0x28ac3fb40af94e2 0x36ec10c8ace86c7) (w 0xd840fe83630706 0x40c53886a1015e 0x2be0618323016e 0x1c3205bcd5704f9)))) (q (q (q (w 0x2af44bc40c38042 0x1be44394103815e 0x2bc081885f009a 0x40e32985ec815f) (w 0x1e4a1b1c06d08b5 0x1afc1a443838116 0x1a7466443ef8242 0x173c02081f48acf)) (q (w 0x15fc00e41f58ba6 0x133c3db45b38aee 0x321454681f48bc7 0x1d0655e88f28ca7) (w 0x175c25b8731016d 0x92467682b30652 0x1cc6559880a816f 0x24e23aec3c10eb9))) (q (q (w 0xb458247f18c86 0x19cc33e85d2922f 0x25e655e88d892a3 0x22224c8ca53080d) (w 0x1be443f4a078dfa 0x247a518c6f7144b 0x29ba51dc56b0aca 0x16f427b4a4f8c36)) (q (w 0x29be1c28b0a8b7b 0x2dd23e3c7c70c75 0x2af43eb4a718e0e 0x7ec0fe827694e7) (w 0x1fc621787f09517 0xd82081c1030539 0xff41394a8d81b6 0x2a6607c841a84e7)))))) (q (q (q (q (q (w 0x2b064288605119d 0x9f2567c3291691 0x1f8a4a4c949060a 0x18144224ad98c0a) (w 0x180463e4af590d6 0x194e11086529617 0x132589c5fd1105 0x1aac6924b2d8c12)) (q (w 0x2cfe2fd8b5c966b 0x20025a2c31d0679 0xc6c6294b5783a6 0x295a5aec66d063a) (w 0x2d8e36f86db077a 0x18c25bccbad0539 0x182c62446318c0e 0x2e5e0398164971f))) (q (q (w 0xce2136c26d047d 0x157c2754b9d840a 0x1dc13140e581ca 0x2c6601e8b188abf) (w 0x33e2504c52f1411 0x17ec4be4bcd8646 0xfd629783f492fb 0x25b25d6c6ab1759)) (q (w 0x136467d496d8802 0x2f460018c5c979f 0x3542514c6a71451 0x1b5c6d34bd78a5a) (w 0x194e34b86529803 0xbca05bc613016d 0x2d844d742f3886e 0x26be2fc8bea886f)))) (q (q (q (w 0xbca5b0c3a11a95 0x2040b342f387fe 0x12dc46f4beb83ae 0x237e6938c89016e) (w 0x602602c1cd0fd5 0x275c4fe4c179a16 0x27f641f8323179a 0x1fca60ec08d02fd)) (q (w 0x234261ec7d301f2 0x1f4a624c8510bfe 0x180c4294ad995b2 0x182442e4c538c12) (w 0x319e247842898bb 0x31d633e868906bd 0x16d45c782b51901 0x238c2fb88ea98fb))) (q (q (w 0x245648a88d0990b 0x23aa644c5fd11b5 0x33260268c938bfa 0x1f9266ac5fd10d9) (w 0x233a679c7e30bee 0x180c3c64cf98c06 0x32263018c8899f7 0x804421864f1529)) (q (w 0x2144224a9583fa 0xd04108888e9a0f 0xfc2814c239846 0x7fc0fe83609a17) (w 0xcec1dc89f29a23 0x8246cc49f387ca 0x349616b829c9a47 0xd6612486ab06b1))))) (q (q (q (q (w 0x34c62da822313cd 0xe261c483970e89 0x8445c18419125d 0xe5e247842a8423) (w 0xcea497c0270b89 0x1a245a44d418636 0x10bc32183b90be6 0x145428c81f107a2)) (q (w 0x46c3ed4d478d56 0xd0415083ea9a93 0x4e46a34d4b8722 0x6400e84049a9b) (w 0x353e213842108f6 0x144a6a8c15b190d 0x2e421ffc3ff0802 0x14640f88adf094e))) (q (q (w 0x354e3828dc69723 0x116a6abc761083d 0x50c5cb4d5b88fe 0x35be49e885e972f) (w 0x7c428a82d107a1 0x75c65a41f19722 0x2e461dc8bc283af 0x3126bec2351691)) (q (w 0x363e215803d006e 0xc38087190215 0x1c1c0a38ade8217 0x29a653485128e33) (w 0x33aa1d2c1490749 0x29a43704ceb8272 0x49c3d543d187a2 0x2b6c4004a69822e)))) (q (q (q (w 0x21e43e783409b27 0x57c35c47cf8416 0x31f63058c7c9b2b 0x367e33f868b06b9) (w 0x29f26d0c66b0a25 0x2cf253ec4d10cd6 0x181c2374da38586 0x7460e88cb488df)) (q (w 0x4ca65acad31105 0x7140b34da781b6 0x36be0e281649b5b 0xf046d8c2eb07d1) (w 0x36e60e488009b6b 0x3452059c0b31831 0x51438c4c1989a2 0x1e4586471995be))) (q (q (w 0x27ae03c89ea95bf 0x211a2e3c5c70db5 0xdb428c4b0d8c12 0x345647a84350cd6) (w 0x8426dfc2511271 0xf1c37041018202 0x18944d788e48423 0x1d5c1678bfc9b87)) (q (w 0x370c4d78abb1b8f 0x115c013841e9b87 0x3b43874dc988ba 0x143c2f04dcd81f6) (w 0x17f43f2450f8cd6 0x25241e48ace8bc3 0x252621a89c68793 0x288c2c9866711e9))))))))) (q (q (q (q (q (q (q (q (w 0x6c40db8a76938f 0x1d9a567c3eb07c6 0x59420f8dd7827a 0xe2256fc1d315be) (w 0x24743f643899636 0x377602d83649bb3 0x1ea268bc3931a2d 0x45c1c14ddf8262)) (q (w 0x2efa1c1ca6d030a 0xac22d4bbf80f6 0x303e26d8c0e9bc3 0xa4621a8bc70521) (w 0x36ba6f1c6651675 0xf041f14de58282 0x37a60e185ac9bcf 0x35fe12486ab1afd))) (q (q (w 0x1eaa6f5c0d10215 0x2146f24ded8116 0xbdc38587489bdf 0xbf41c082749be3) (w 0x4404e821f07de 0x249a17ec09303b6 0x2a92493c6ad0a6a 0x14ac28f4df38262)) (q (w 0x139c6134df589be 0x2b1e3288ac69bef 0x1b7437e83c31109 0x147a314c6250c52) (w 0x18a46ce4df98cf2 0x3fc0db8b8c8c53 0x189c3128190971b 0x189e31488d28323)))) (q (q (q (w 0x8aa314ca3906c9 0x15a40854d9d8c7e 0xc38387751baa 0x37f60a883649bf7) (w 0x36865fd84a11b41 0x194428d8a530891 0x294e2f685ef06c2 0x112a6ffc6730a45)) (q (w 0x2f6422e4e019956 0x72c3dc4bd982ca 0x1a41b24e03839a 0x267c16182649c0b) (w 0x2d7a4cfc20b010a 0x2146d64e07882a 0x1fe03f8d6c9b5b 0x8da686c6ad1a19))) (q (q (w 0x19cc6fc4e098992 0x19542208be49bf3 0x5540a9840497cb 0x2f9c3f885129c17) (w 0x59401181609c1b 0x2fb61788bec9c1f 0xb5c194830507ad 0x1402708c35b06c2)) (q (w 0x38566a78e138af6 0x32825cec39f1739 0xeda70bc67b0d16 0x12c2f2437786ee) (w 0x386649481650092 0x28864e88b511441 0x316e34c812f18b5 0x139c195815301cd))))) (q (q (q (q (w 0x101c204851e9c37 0x9645d285ac9c3b 0x2e9636883e30ac6 0x11540b28b6f02cd) (w 0x16c470c85c50832 0x13443e44558c06 0x388637b88b29c3f 0xe141cd89190699)) (q (w 0x18342e94e23865e 0x1ae41718b349c4b 0x1742171c28d049e 0xcec10186691336) (w 0x34a235cc3950682 0x37b24cdc469091e 0x8042f74d298122 0x1a844dd4ded83fa))) (q (q (w 0x20fc37582990526 0x7f400b83469377 0x1a641a843478402 0xe541cd88151232) (w 0x1e3c0fd81ff070a 0x246600b801b0022 0x144a713c1b307c9 0x9aa714c4d90a96)) (q (w 0x1bc4416426b890a 0x5c716c7931c57 0x1e4455e80110036 0x20a400b80110036) (w 0x38c624485729c5f 0x37f2719c59b1411 0x7f40ff86d707ae 0x20d435482990526)))) (q (q (q (w 0x5c0088e2d1c5e 0x158c36a42938036 0x7fc67742998a06 0x7ec6c34e2d83f6) (w 0x2e9417b4d878402 0xf8c0e1853903aa 0x13a43a7882d0ae6 0x295c3b885870db2)) (q (w 0x18dc32386451772 0x361c3c689af1576 0x1b3c71484890c66 0x20e440f86b5120e) (w 0x1343c78919086a 0x4400d80170bfa 0x96413c88108db3 0x198c25f845d00da))) (q (q (w 0x2b3c0fe81fb05d2 0x13448c84350c66 0x17f44d78abb0c86 0x1cec103836c8e9f) (w 0x144c2558771123e 0x170c33386b7150e 0xb3c3a786cf0642 0x16c44d78abb17e2)) (q (w 0x246421a8839103e 0x1792103c5fd009a 0x9ac5fd8b3b1b8e 0x1b5422b86650d6e) (w 0x174c319840d0d9e 0x81c41886951b0e 0x207c10081fb0db2 0x24643c784351072)))))) (q (q (q (q (q (w 0x6c00b85fd009a 0x12ac17342078022 0x2cec2f28513059e 0x199c35a86b704d6) (w 0x207c36786d50cca 0xb9e2fe84351072 0x18643c58259159d 0x1754206845b040e)) (q (w 0x7ec48c82e70c66 0x1e3c41886950402 0xa4c2fe8435009a 0x443e889bb0f22) (w 0x11e212cc01b002e 0x1e2c36880831c52 0x9642f286190cca 0x115c22d84831b42))) (q (q (w 0xb9c31985d5081a 0x8040fd88310d2a 0x246421a8839103e 0x81c2fe804d0f1e) (w 0x6c3c889bb0526 0x9663e880170022 0x23c429c8de909d1 0x1dc46e1882d14ae)) (q (w 0x1b3c2b18e290c6e 0x176441c881f0da2 0x26bc026878f1232 0x368425f85b117e2) (w 0x4400d80170bfa 0x370a173c587086a 0xc862ec86b50d6e 0x38a431b8bb91b85)))) (q (q (q (w 0xc8436886cf05ce 0x176441c881f1b42 0x2fc40268919086a 0x26bc55d82cf0b62) (w 0x136c38242e78bfa 0x2ffc69087370a2e 0x12471687db1846 0xb9c22e8457004e)) (q (w 0x2aec30f82cf04aa 0x9642dc85b1135e 0x1343c78919040e 0x20e440f84350bfa) (w 0x5c008801b0f22 0x1f4414985d90d5e 0x30bc29240279376 0x137c35681511412))) (q (q (w 0x16fc14c40498a5e 0x10cc22b4207881a 0x73c3d9425997f6 0x1e8453287d08533) (w 0x5c00d8011004e 0xb9e252891e804f 0x13d2190c0f31355 0x117236cc0f309ae)) (q (w 0x34ac519474f8bfa 0x34c4218a651052 0x34e01387d103fa 0x28523d9c9cf09e9) (w 0xd42100c20103f6 0x23223e8c81517ba 0x15f4281481f81fe 0x20e62cd8a7a9063))))) (q (q (q (q (w 0xe141ca839b0fa1 0x7fe0fd801703fe 0x25623e8c57d18b5 0x14cc69948c98272) (w 0x11c423b8e1d1233 0x3f4386495988d6 0x1a5428349ab81de 0x14b460f49af8a56)) (q (w 0x28560428d709377 0x2fda519c6990a01 0x18bc2894acf8646 0x14e4418462f89b2) (w 0x2e962cb8caa9063 0x59a28bc6670a2d 0x29e25dcc165152e 0x1961918abf00ca))) (q (q (w 0x2f7608a81250f41 0x1e82324c14d0c91 0x310a5fbc149029a 0x4844b04c1f8252) (w 0x308e2b78c0692c3 0x30be04680890f41 0x310e04580910f41 0x1982382c0ed0e09)) (q (w 0xbd46c849ef93de 0x131c2658b2098b7 0x243648684f29a43 0xa4603d80750521) (w 0x27d2695c441158d 0x28644794d918c2e 0x342e0218d0a9b8f 0x137c021803f1375)))) (q (q (q (w 0x342c2b184b29377 0xd026f4c5390406 0x27961ca84b313ca 0x165c6a78e131641) (w 0x384e34a84df0b32 0x2174717cdad1019 0x3a445f8221025e 0x2c8422189d29c6b)) (q (w 0x46c2c085790f26 0x21d427d83a1101a 0x1a342ae8b2089f7 0x274c2e484210886) (w 0x1a5426f85011956 0x14ac46c455d8d5a 0x46c3c9855d0b93 0x21d401f83a1101a))) (q (q (w 0xcf41a0831909f6 0x22fc3f68e3510ea 0x13ee01f80e90406 0x1746d5882f1115) (w 0x14bc35689d31966 0x48c3c9880d09be 0x13ec08b8c37123a 0x80c45f80e9007e)) (q (w 0x15764218e0a89f7 0x13ec26f85070086 0x29ea27dc8bf0d2a 0x2364709891d8d5a) (w 0x59227dc8bf09f6 0x13ea6d5c075009e 0x2f6227dc8bf0b92 0x54c5934e13810a))))))) (q (q (q (q (q (q (w 0x16042bc8012964f 0x1aa42208a429c6b 0x15ec2ba80129487 0x3a44504e379a16) (w 0x14ac09c84df1942 0x10ac51948a18d32 0x1fb44508b210aea 0x290c71b8c370462)) (q (w 0x217426f88d90a56 0x12dc30f82ac9143 0x1a646fc822d0962 0xfc71b85070b32) (w 0x1abc2958b270086 0x8b646c88a109be 0x37fa258c2c711d5 0xfc71b85070b32))) (q (q (w 0x32b2450c52b09be 0x47459087930b32 0x28cc283857b0aea 0x137c45082310d32) (w 0x4bc71748a18a56 0xcbc42e80e91bb2 0x236445080430462 0x22fc27d8dc7045a)) (q (w 0x10c1188699178a 0x8b446c852b1142 0x13ec45f84df1b8e 0x165c2ba8c7e845b) (w 0x92467248a189be 0x64c0d581e307ae 0x28ce3c9844b01ce 0x2b9c51984450961)))) (q (q (q (w 0xa3414782b5056e 0x14942918233096a 0x19cc33d869909fe 0x10c20688e30406) (w 0x137c5e288a109be 0x321416344ff8086 0x168c29148a191d6 0x19cc519c46908da)) (q (w 0x137c27f8bc50856 0x10c4218e0b0086 0x14a422282ec89ff 0x157435684b10b46) (w 0x2b9c215846908da 0x137c10184ff0a56 0xbb6021840d11c6 0x11143c980dd19d9))) (q (q (w 0x10c26f86a90a4a 0x80c45082ed09fa 0x13ec116840d11c6 0x10c70588bf1b8e) (w 0x24843c940dd9086 0xc64406811b05db 0x3a41a0833d0742 0x4741a182ec8963)) (q (w 0x80c01f84b110ea 0x2362116c8bf045a 0xe8440682ed8afa 0x158c34c88750966) (w 0x80c11685030a0e 0x37645f80dd09be 0x8b6641873d1419 0x37645f85c901b9))))) (q (q (q (q (w 0xd0e15582a507d5 0x21721c1c3830301 0x3840d144b186b2 0x156c0ca44fb81b6) (w 0x36a227fc1ab09fb 0x142433f8a2d0272 0x19bc33685c5081a 0x24cc1c286d10ac6)) (q (w 0x19a443a86990aa2 0x80c57388cd1116 0x1bc17b45518b72 0xa2c386874b0286) (w 0xfac1f282c50e8a 0xd0407d81cd00df 0x15441ca831d0636 0x233410188ad11de))) (q (q (w 0x356444545519116 0x154406e88cd05be 0xb7c06e88bf0c6e 0x3544ef45519b8e) (w 0xdc416587450e1a 0x99412e80791b02 0x80c45688ef089a 0xdc465b40798cde)) (q (w 0x18ec3ca870b0716 0x154416f888b11de 0x121c241862c86e3 0x233403c82eb06e2) (w 0x182416f888b01ba 0xbc45c040799b8e 0x80c304807906e3 0x1e66e382df1116)))) (q (q (q (w 0x1c340a18ae11205 0xfac1f282c50e8a 0x3ec24481cd0686 0xc7418d83410966) (w 0x21741108875072a 0x23bc2a888e300f2 0x3744668203115a 0x2eba03cc2df1116)) (q (w 0xe6c43a880d0d32 0x1b3c6098551870a 0x222c45f866900f2 0x28142a8407985be) (w 0xb7c44580790406 0x7341f54551917e 0x154616f888b0aa2 0x21d409786991421))) (q (q (w 0x222c1018079140a 0x1d3a2aec8bf05be 0x16c422a8291086a 0x35fc4718ae711d6) (w 0x21d4456885d0442 0x222c1018079140a 0x371c06e88cd05be 0xd944a48d9688ab)) (q (w 0x8d46d581391772 0x1824042826102ca 0x21d419188ad08aa 0x222c1018079140a) (w 0x371c06e88cd05be 0xb7c44583e50772 0x222c0e6855d032e 0x2c3c037445585be)))))) (q (q (q (q (q (w 0x8846bf88e3190a 0xee445688ef04aa 0x2c6c5d5406f87ca 0x3ac037885d00e6) (w 0x34145bb89df1c1e 0x74c45688ef0282 0xddc64b406f8736 0x1154037880c8abb)) (q (w 0x1e450288750aa2 0x233410182df1116 0x144a037cdc701ba 0x1d1448f8ae10876) (w 0x23ac15284890ad2 0x19bc36486cf0da2 0x22b447783190cd2 0x256c2ae879280f3))) (q (q (w 0xc8c10c821f183e 0x2ddc03c8a0510ea 0x1bc3f682030e26 0xb141dc819707b2) (w 0x22fc1cd83eb07ca 0x376203cc0dd119a 0x1bc10180e90682 0x127c250851288ab)) (q (w 0x2c222a8c4830986 0x10c42dc845d159a 0x1d1c3cd891f0c76 0x89c0368c1a8abb) (w 0x121c471845f0452 0x15442ae847d17e2 0x1adc43a8bab0ef6 0x273c5a886d50cca)))) (q (q (q (w 0x22b447786d10966 0xbac17486090406 0x217417a87cb05e2 0xade15b8b188aa3) (w 0x1b413082f308b5 0x140c20682b7019a 0x15442b185710ad2 0x236429c81e7099e)) (q (w 0xbd417587cb08aa 0x217430483eb05d2 0x23bc0cb839b00f2 0x233403787ed0406) (w 0x1e66e388bf01ba 0x2aa428286950461 0x38455783e48463 0xbb40d581a5070a))) (q (q (w 0x2243c981db0246 0x18241308235006a 0x24c42e806d0406 0x248c0cf80e681c3) (w 0x1bfa15bc32702e6 0x1a5415b82310afa 0x138c0708acd010e 0x210c04980890f26)) (q (w 0xd409183d90d5e 0xbd43048264810f 0x28fa070c06d10ba 0xe544f283e50772) (w 0xade2718c9910ea 0xadc179c53911b1 0x384134808b0f26 0x80c01a80870f96))))) (q (q (q (q (w 0x48c4ad817c810f 0x15460ef88d8856f 0x236429c857d1a15 0x21c2a882b70abb) (w 0x1bc3f68079101a 0xada03ccdc7117e 0xade2ae80878386 0x434243848b005d)) (q (w 0x127438f87710e1a 0x2c845d586b7089a 0x12cc36a86d1139e 0x158c2c0857916a2) (w 0x65c03788ad11de 0x374466826507be 0xbe03c8203117e 0x138c01782f30461))) (q (q (w 0x2243c98609019e 0xadc03680e10f96 0x80c42181230aba 0x371c45f806f0fda) (w 0x2032017c85d00f2 0x1e401780dd8392 0x21e04380dc805f 0x3860d28a0b0355)) (q (w 0x21c01d821f0436 0x37409181c307b2 0x1f2a01dc0dd05da 0xbc01d8093039e) (w 0x1bc3f688bf00f2 0xee01f880e805f 0x7a401d895b0705 0xbc44588bf0a72)))) (q (q (q (w 0xee46c806f0fda 0x2c8469083010165 0x2aa42bd8575012a 0xad439283af006a) (w 0x37645448c6b1876 0x14e401d884310ea 0x222c46c81e9117e 0xee03787ed005e)) (q (w 0x7a429c895b0301 0x20341d08de8807f 0x14e401f8d0b0afa 0x20341d08454807f) (w 0x236401d803f0246 0x1bc3f6802f1116 0x11fc20f402f917e 0xfe1cd8c5a8077))) (q (q (w 0x3892037c59719b1 0x141203cc68f0b6a 0x48c41840878af2 0x138c08e85048167) (w 0xdc57640dd8d32 0x2cc61d81870a0a 0x328a086c1df0afa 0x2dd41f441a5839e)) (q (w 0x11a423985848463 0x132c2638236856b 0x11b42bf80a4856f 0xb9617280b4814b) (w 0xbb60a7814b0fb5 0x4ca179c5350acd 0x18042f24301801a 0x131470443838b62)))))))) (q (q (q (q (q (q (q (w 0x115621c845a883f 0x274a0d9c1b311ed 0x15843624487888a 0x144a1bfc37f0d1a) (w 0x122e2c98be71502 0x154656581bb17cd 0x8da073c32d01cd 0x34aa196c6951c2a)) (q (w 0x18f42a1455d8d52 0x34c418f45619a9e 0x1f6c0a985b51a8a 0x21142fa8d451a62) (w 0x2bc466a85b50c12 0xb9625e82e4863f 0x12f603d80750e0d 0x14e4433804d10c9))) (q (q (w 0x1a5421545678a66 0x15e63568c2a8857 0x1a7c29684df0a3d 0x140c21585048a3f) (w 0x17262348ce08857 0x1572364c2351571 0x171c36f455d8c16 0x117c025843e8b8f)) (q (w 0x25b427946d588ae 0x1bcc32c46ff81fa 0x111464746598cc6 0xcac0a983608e27) (w 0x49c564474f8d5a 0xbb40b58a9a901f 0x49c54d416b8a5e 0x20c64b8885e85db)))) (q (q (q (w 0x19cc613853b16a6 0x1f6c08b8bc50a06 0x8dc2bd816b05da 0x161c2cc8597065a) (w 0x5ae29784df1412 0x14bc0b5805d13a5 0x21d40a8890482d7 0x5ae29784df02d6)) (q (w 0x1494196c42f08b5 0x14142818673081a 0x5ae0b588689087 0x21a2421c4df1085) (w 0x54426f852f120a 0x2416091894c9143 0x14bc0b589410309 0x262c43a416b82a2))) (q (q (w 0x2284504816b1247 0x228637b886882d7 0x101a4a6c12d1a91 0x147c65787d901b6) (w 0x16642bd82368a3f 0x341a3ecc55710d2 0x33944218cd30492 0x23dc1dc8e0b0a4a)) (q (w 0x165c2cc82370846 0xc7c0b587d5102a 0x19ec33985030b0e 0x21cc26f87d90a0a) (w 0x217a3ecc8691142 0x241c57488438dfa 0x256e43485630afa 0x70c42f8ae914b9))))) (q (q (q (q (w 0x1edc2d681eb03c2 0x116c22b8081097e 0x140c6fc840d085e 0x137c434895b0a0a) (w 0x21cc18f816b0faa 0x21a23ecc7d91142 0x1ab4519495b8af6 0xc3a4f2c6d709be)) (q (w 0x20c404087b703d6 0x59c0368085108a 0x543c48587038a 0x10424784970266) (w 0x65c23480e9102a 0x161c4d140418faa 0x19cc33d852303d7 0x1f640b580410a02))) (q (q (w 0x10626f89e512b6 0xadc0f0898b0b59 0x256c0748beb0f6e 0x1043fa846d13ca) (w 0x210c0b587d50fb2 0xadc4bd404193ca 0x5840e181cb0f6e 0x1f544a6805900be)) (q (w 0x4e423680e902d6 0xc3e1cd8a5c856f 0x1f5437e885f03a6 0x1040b582b70fea) (w 0xc02020c8690fb2 0x166411b42b7802a 0x4e448e43018b2e 0x1f540e2848f82c2)))) (q (q (q (w 0xc043ec816b01d2 0x123a3c4c04110d2 0x5ac3ea85ad0386 0x2042f1448f8afa) (w 0x103424784bf08be 0x253465586730a02 0xc043c487f50afa 0x1f64074804110d2)) (q (w 0x137c4508873063e 0x21a2020c16b0faa 0x2d9a020c0410a56 0x1de2180c695084e) (w 0x137c2968c710a3e 0x123e0f085ac863f 0x77c007811f0149 0x2d6470c8d1c814b))) (q (q (w 0x125c214451f8b62 0x3ec382403d807a 0x1ba4342835c8bc7 0x127c6d046e98d4e) (w 0x5340a4878e8e0b 0xdd41578d248f13 0x185460189748fb3 0xd9230ac21f0492)) (q (w 0x9242eb8939182a 0x58a418c6ab0c26 0x2fe401d494d93b6 0xb415485bf0a9a) (w 0x25ee2ec8dc292b7 0x268e22484b517a9 0x276e09d813f14e1 0xf941f5816505e2)))))) (q (q (q (q (q (w 0x4ec6a149e5839a 0xefc1dd870a9417 0xc8c1ba834c941b 0x28440718aaa9423) (w 0x2aaa06fc69701be 0xde41be893301b6 0x16d435580df0d1a 0xa7206fc6970646)) (q (w 0x1a5c2da824f188a 0x2a32071c0df0036 0x284635580e30646 0x89c2e782bd06a1) (w 0x284408182bd8d2e 0x1aac00d80df01c6 0x2a9206fc3230b6a 0x38e34b822903ea))) (q (q (w 0xd4414e84eb1561 0x11240fa863f08e6 0x1a5c00682290b9e 0x1fbc0fe8251080e) (w 0x16d435585ed0bd6 0x193c081c0df0646 0x89c0fa82bc89d7 0x7d634b83230b6a)) (q (w 0x16d435582510e4d 0x1ad424042bd8646 0x37c15e87a10f26 0x38c27581030c86) (w 0x3112071c3230b6a 0x265400c41038d2e 0xdf434684e11a9e 0x17a4224806706ca)))) (q (q (q (w 0x40c14e86970646 0x38c1a385b5175a 0x101215ec6510d56 0x17321bec5d313ce) (w 0xdf45b884498cb6 0x16d415e85ef04a2 0x38c1a380df0d2e 0x8a41be42bd8d56)) (q (w 0x17b42f58251080e 0xd1c06f86970b6a 0x38e15e86ab01c6 0x101c2e6865b0bd5) (w 0x37c1be822916e2 0xaf634b86ab0b6a 0x17b21bec0851915 0xaf40fe8d870cb6))) (q (q (w 0x36da15ec6ab0b6a 0x4a240c6ab088a 0x112420284250ca2 0x93c0fa829d12ca) (w 0x1aac2f785eb1bda 0xaf406f86970646 0x11262da80e30902 0x1094009896516f1)) (q (w 0x7d420382290ba6 0x37c34b83230d56 0x11042da8481057a 0x32c206fc0e30892) (w 0x37c00881fb0402 0x16d40718481057a 0x26fa06fc60b0d2e 0x38e34b815f0e4a))))) (q (q (q (q (w 0x2a720fac14d1539 0x24dc55642bd82aa 0x1eca224c32313ae 0x73c3e144eb8736) (w 0x196e6a785cc8bd3 0x219a2b3c56710e5 0x1c9e4328873009a 0x259a32dc6950cb5)) (q (w 0x1b7416484ab0a96 0x122459483e30dbe 0xe5448386b51826 0x15d42bd80c092cb) (w 0x26fe1948772932b 0xa224f3c11d1bbd 0x1224485428986d2 0x1ad448386cf0eaa))) (q (q (w 0x12ac35a86d10a96 0x20521b4cacb11ee 0x7fe0ff83950d32 0x244a3aac6a51071) (w 0x1ccc38089ab09ae 0x20e603a807b0e56 0x24840a988e71491 0x1bfe37f84f891cf)) (q (w 0xe641f182a50d9d 0x18ec20c84569217 0x284631287710946 0x9ac6bb848303e5) (w 0x128c023870683e7 0x136426d891f1422 0x1e6c5f385190a26 0x1d143a3874319fa)))) (q (q (q (w 0x23dc1688be6808f 0x28ce0a88bf69423 0x279a492c6991249 0x54449349e78252) (w 0x28fe3568dfc924f 0x2e92538c60b158d 0x137c4d74a8189ca 0x241629c8904935f)) (q (w 0x159a071c3cd01c5 0x180c4d445678dee 0x180630089489353 0x2e8a144c6230511) (w 0x1a5c4fe49498c4a 0x266e24a899a93fb 0x1122486c4151219 0x3b45a24225844a))) (q (q (w 0xffe1ff87188893 0x256238ccd111c21 0x327461249598b0e 0x294e3558a529513) (w 0x2792148c0850521 0x17dc70c49e5810a 0x2a6e1fe8ade951b 0x2d228fc5f70a3d)) (q (w 0xb6606680c505b2 0xdbc2598633199d 0x2aa61ca840d09e2 0x150a053c0a701c1) (w 0x254633989511b3a 0x1e0a0b8c32b02e1 0x38ac3de47838f7a 0x2ac63218cf6955f))))))) (q (q (w 0x2ae66e28d890ce1 0x237e00b850d11bd 0x2112563c5931c19 0x122a564c60901be) (w 0x17d44a5840d12a2 0xcbc26985b5001a 0x119a245c04d1592 0x19c42c483331652)) (q (w 0xcc3d287770b8e 0x34fc564848b102e 0x176426986b50536 0x13446f85b9008a) (w 0x1bc402688df18ba 0x667 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,12886237208),(23,139649050722388),(25,15089819494550180372486),(28,972895727750684807),(29,11953940565911451246596),(30,14228693133),(31,35736879603729),(32,968391029953650740),(35,172881555277472244730351835987772319318060),(36,1035946126090641542),(38,66527433515093),(50,140200686035079),(55,9076811514592278274198),(60,1121523316177797284),(63,22541666271249),(67,73752555643291296035217556),(71,8560068465856640852101),(76,32644391690834856225513489),(77,7248248883),(82,1013422626637553797),(83,4462617919213926877172548737597584),(87,761165517469425716),(89,1013427027301343385),(91,1040449173009481878),(92,117571947095157762127659074),(96,981897982156013608),(97,1824030971037630470),(105,10939588632),(110,990910679572979859),(111,15504023733),(112,544751652366511396798814388364),(113,1031430430359199906),(114,117661972979867),(115,7748474768760792842387),(120,127005741097110),(128,468429890140741637),(129,1044961022799421613),(130,810733705034899477),(133,25388475337673277540712452),(134,604182749218571692675985252500),(154,954848893044170887),(158,15089828501747556081668),(175,106115691282594),(181,968391029953863732),(184,986374640124461203),(200,66527634972742),(206,418870503634346005),(208,62870636581021727692275848),(210,35738288988177),(212,7564052382712138514580),(215,292758717542432797),(217,69823149383703),(218,906210194384796718875747663942),(220,10884056434532395089986),(222,8523210791),(232,15944596504593),(235,35735805804561),(236,7121294492298605027490),(245,1108008115826245759),(248,38387158331941711203450884),(249,69825968316486),(250,127005539639431),(251,15033417792),(252,8301827550826086908040),(255,117108927635517),(256,1099005867796832419),(259,65289853238753650522161189),(264,69826371108911),(265,10773132750418941878276),(266,10773348923201055662084),(267,10773348927599370608644),(274,9076897068139441995924),(277,810742502202318980),(278,148380394030805228115620728096892842737670),(279,8523710524),(280,14610298723675815641120),(281,1026919682631049348),(283,981897982156111924),(286,32038674249289998237229062),(287,1324114368627269638),(290,8265100717857529208985),(294,1031430430090764457),(297,1035923583082487942),(299,1099004218327802025),(300,468430992672677956),(307,1121530463204860057),(309,57180846399558),(310,30830043577577798159613956),(312,127005741146262),(313,32039855016569794759639046),(322,490943490231140372),(323,1008905282778734613),(324,32945590051500394952376348),(325,1769972931565568044),(328,31435871780660139377500169),(329,105564056264806),(330,105565801316527),(331,35738289143825),(332,5387097861545668386849),(333,67076048461901),(334,102266259734690),(342,1071984268623061157),(345,127006881947798),(346,123160135065756),(347,810733705035423879),(350,127008022872199),(352,71333560125763489279221905),(355,468430992873914404),(358,69825901289554),(361,119687567234442968259133506),(364,62871743399174749788635270),(367,17047232638),(369,127558852403350),(370,16040190086),(371,2150170653798176453410861072367660),(374,8117540287059971874949),(377,9187577554024457904281),(382,6678482549341814923397),(384,8449599695888791535749),(385,7674633752568625479820),(386,869296994543542434),(391,69823350702109),(395,382843355748802585),(399,9187478468785342161058),(400,14647097636781151133702),(406,109408386842632),(408,123155571204228),(409,69823915704914735128043605),(417,59927746158624),(418,9150287688078209990676),(419,1108013067185864867),(420,103366241058964),(425,135252682383510),(427,1107983376009125975),(428,8560329705974331154566),(429,12752044182),(433,75323526398020),(436,38387305941911552959955004),(437,11274813480),(438,88859885128367218314510359),(439,59379802447925),(440,3837215526049129201689),(443,864795043847962779),(446,544974042382540825),(447,76775866442615785679896731),(448,53199193175658590463164552),(449,463926291654320166),(452,2150098845719558013830939430526982),(459,125358352932996),(462,238715522013962260),(466,127004935659667),(468,869298643609600157),(484,8560329687829369372808),(485,1148524020670759074),(487,88519209394236),(488,609136323133165828765366542398),(496,67623992074276),(503,6678505071188846551193),(504,972869339471618183),(506,968391028141875336),(509,80273342496835),(511,218259367059460),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(525,15944596504596),(527,1013429776953016372),(532,116561924366468),(533,66498890031626630177390724),(534,125358554259588),(539,38387896237737305700835372),(542,5839142919),(543,12027736550504854511622),(547,126458200178887),(548,29139474259987),(549,126457663250566),(550,3837314625581896466439),(552,564568365877355856945247125528),(554,468430990658830343),(556,14905446628856040955950),(563,15053020595190753755202),(565,923326993851793540),(567,55531914207237),(568,932334193106534532),(570,7969952812676565639318),(571,986377388634980484),(572,32039854998555396720312336),(573,119860593524899),(576,1044962122311327879),(579,1040450275608535175),(582,756690503667785768),(583,68010268698602297355378833),(596,38387453479846891496267846),(598,77076068471913219095765140),(599,10810269458237556883522),(600,628943666177924521367224434728),(601,50581561843748),(604,1031423831812808851),(606,1787965337627672585),(608,55530504822801),(622,14757823148216879308818),(628,35738289135648),(629,414377899324579860),(637,6936696433976968110220),(638,121508518387858),(639,465521675725580317569332691084),(641,990910679573102740),(645,15089819494548301324294),(647,4058752127208572772435),(648,66497598579374392717058196),(651,67625804152854),(655,1349339381350536310497796526711815125044707332),(656,999917878962077846),(659,495453140528439366),(669,134705677934742),(673,1099008066954502340),(678,1639370194458026028),(680,8523726871),(681,42207248647614553676782130088520089747),(682,423388948615282714),(684,139654822863034),(686,127008962699471),(687,468400752277372935),(688,73752998423698609201070285),(691,8302012213254752632884),(694,468396903785209861),(697,262471399174598936929398964252),(700,999917878962176153),(720,1008928926910300366),(722,4464575992130506661895),(729,1013431426018943123),(731,15436906723),(734,3726688205987186515988),(739,13503588686185123004494),(740,139653010940109),(741,9150287705672744869909),(744,1062977070777794724),(747,1071984270166614182),(749,4501505510174121058354),(752,1035911485299957784),(753,14499438108649850052614),(756,123154966519841),(760,136904701550745),(768,463918594938707993),(778,1121523312956350597),(784,1338760365869130634451910846971913),(787,107),(788,76775866208402214294438038),(789,69826370871355),(790,468418346275381273),(791,59379735519302),(792,454910295635566633),(797,1639370194458083372),(800,130307430383788),(804,1148517422124441735),(805,1648378493358686254),(806,1648386740299874350),(809,8560320691076750287017),(812,584377824726676274136057512110),(813,71335183677961896652873934),(816,454896551270432809),(860,8560320682272401825812),(861,486445941139456085),(863,851279847053607069),(864,9408969986663605567636),(866,139654822838458),(868,752158319288557638),(873,140203236565158),(874,98531291680774055686422596),(876,50583239565331),(882,16846110911),(884,1148548761762906278),(890,468425493705162760),(895,262471096758649569837196713990),(896,1751936540138848260),(897,69823350931481),(898,468430991934496847),(899,1787965337157812228),(900,414377898519330836),(901,1751958533056086060),(902,1823994134176776196),(903,1842008532686258180),(904,7748447747163028619411),(905,8523368657784918950023),(906,16510337187),(907,1008892638462648454),(908,9372053972270907179158),(909,3252501),(911,3318037),(912,125906699329705),(913,3318043),(914,869298644079460514),(915,9150548947440507879476),(916,118478567708927282362253318),(918,3219749),(919,3252517),(920,9150287691928849522753),(922,3350821),(924,3252519),(926,3350823),(927,1787960941393371154),(928,1144050652847726657),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,1176501089039917271056484411686916),(935,14429765779),(936,490925348289396781),(937,14352044320389790793794),(938,1148541614467752086),(939,14499618272979467206722),(940,14794766178158820032578),(941,981897982155915292),(942,572024227247915055),(943,554003234286264358),(945,3252549),(946,3318085),(949,3252551),(950,3837377666631099293704),(952,14942340130748496445506),(953,105015844151461),(954,14610298737421724516418),(956,1121517267924459668),(957,3318097),(961,9408947465916085747874),(962,140203236565190),(963,80273342496875),(964,954847243776589908),(965,756685010740740136),(966,1026900988382969956),(967,954843394345042004),(968,864771401797632064),(969,1143994578694602878),(971,302090316577803481804960055340),(976,963850593599782998),(979,1035908187637710950),(980,684627416702812184),(981,123155101302916),(984,1013398437112578076),(985,50583239622676),(989,67076987822125),(990,140200551743650),(995,32947139744644019507281964),(999,544758907138607916221928480809),(1000,1013428127954018461),(1004,105016045478050),(1005,810728206269186100),(1012,3837161480654375944197),(1015,1071984270167023791),(1016,1044962118283944007),(1020,801732003204415590),(1021,136901815607429),(1027,9187491944945446731924),(1028,468430992672546863),(1031,73752444949314401802985605),(1033,972895727750684820),(1035,5704802357),(1037,8120721449),(1038,69521204589670400624230553),(1039,454910295165706265),(1040,1148517422325842070),(1041,631424986976139899957829845014),(1043,134704470204557),(1045,69219305180665321144688788),(1047,7969862725840342794376),(1048,1071983719874019497),(1049,815235655193903188),(1051,990910129817165977),(1052,10810246937489835237385),(1053,864775251229179968),(1054,8117535783463230546077),(1056,544992186539229222),(1057,123707138244660),(1061,69218973125751846554730556),(1068,7248240693),(1073,3837377668281373466660),(1080,7969952790685863182469),(1084,3837377668281373466665),(1091,468430992672366599),(1094,35738154827823),(1095,2150098844208105591415719610859524),(1097,1026915284316102793),(1099,73752887527039391577047177),(1101,1117012568181407864),(1103,887298197302730884),(1104,16711581748),(1105,14647012043646870560774),(1106,1116976830361927800),(1107,631406548348322821275156496520),(1109,1116972980930379896),(1111,136354542370936),(1117,116561924366473),(1124,14429741079),(1130,2150158270771006118241827769647143),(1139,7969961827024055378067),(1142,14647106646730057334788),(1144,14905541226988472623148),(1146,56631157776466),(1147,8523595838),(1148,69824827531289),(1149,6383316631413488566420),(1150,6778691661),(1151,8449478080004806123673),(1152,66498963579883003948712076),(1153,51682885394454),(1154,8301994186211859808392),(1155,8523579452),(1156,8302025742199402438809),(1157,67074571878445),(1158,468429892758446116),(1159,544996034964398118),(1160,135251876823103),(1161,55531042127892),(1162,1035953273654157417),(1163,3136216737647807332357),(1164,8043757815467829985433),(1165,135802303979668),(1166,1013431976379195542),(1167,262470492037476332793191841836),(1168,118209446748295),(1169,1144036912978731060),(1170,117110606307475),(1171,1121523864994103449),(1172,544992186538844167),(1173,140200484683926),(1174,6678405983748827086872),(1175,3837377684772436910085),(1176,105007722922016),(1177,134153036538004),(1178,69823350931504),(1179,1148515773058400406),(1180,1071984270166769830),(1181,1071984270166769833),(1182,69824827367449),(1183,140203236073608),(1184,810736453880905780),(1185,954851641956925504),(1186,963858841211682880),(1187,88521223381056),(1188,4095636594410358423596),(1189,47834460618772),(1190,756683903913345044),(1191,972895730300928153),(1193,46733808001044),(1194,140203236540585),(1195,118209446723734),(1196,609131485068645592466734481503),(1197,490938544308133925),(1198,14832607354),(1199,1071984268623085677),(1200,8301850071023783952520),(1201,7969714102104837128325),(1202,4685932398172464201781),(1203,274854729019115366590001463342),(1204,743151116342337574),(1205,69823350833184),(1206,32039670540121858879045636),(1207,2150190453584585897409895756611588),(1208,8523595841),(1209,554002134774620196),(1210,136901345706132),(1211,16643981376),(1212,139653009825857),(1213,311992023466418580665611681858),(1214,463926291520200745),(1215,468429892288651341),(1216,9224471042172615540923),(1217,981901280825409620),(1218,9076897086833690337467),(1219,3837377660034230853670),(1220,1008892088639201301),(1221,14966317121),(1222,58035080926024056462180377),(1223,69825162911797),(1224,9076694398458353827972),(1225,1026926273861558336),(1226,8302030245798761267240),(1227,1148555905367113890),(1228,35737685065760),(1229,76775349870719781284741294),(1230,83015275585544),(1231,3837377660034163744793),(1232,454892702174330905),(1233,77078245480472634096861318),(1234,1121526065091354820),(1235,454902049835130905),(1236,544991085953859592),(1237,14942245541958624911366),(1238,1026919676791791668),(1239,8449622213886928781460),(1240,67076383940677),(1241,1031423831812767891),(1242,1108020208574914654),(1243,134153036538020),(1244,468400752277372953),(1245,1121514519010779269),(1246,9150287688078344232980),(1247,105015374389413),(1248,136902083592256),(1249,59379802611732),(1250,486445941139210300),(1251,69825901289537),(1252,604183655986736918782690312340),(1253,7859128224801036189853),(1254,9150287688079283757138),(1255,6174695484),(1256,50583239688252),(1257,972895731307823239),(1258,1098981675319574661),(1259,1098977826827509908),(1260,382835108740366361),(1261,262463238002884740209696759812),(1262,69825297104947),(1263,47833118089236),(1264,81915763957782),(1265,454910295635566617),(1266,32038969482772366670110724),(1267,959366236432547864),(1268,22542136057878),(1269,238713322386694149),(1270,62870636653085369849487502),(1271,454914143926263849),(1272,50581561843732),(1273,74354472222288771794862100),(1274,136904768676053),(1275,9224480056518695886995),(1276,1040437078246555688),(1277,125906229469332),(1278,77078171616917000564146296),(1279,1121531562716471449),(1280,722988418740655753939327975428),(1281,382841706011574301),(1282,35737685082148),(1283,136354542321728),(1284,122060220833945),(1285,1787965337627713540),(1286,1751958533525987372),(1287,864776894657568821),(1288,8523595823),(1289,73751559406503730701631636),(1290,382835108136296470),(1291,1026939476591943827),(1292,17047691390),(1293,9002984003701568995476),(1294,35737349365785),(1295,2039934),(1296,17614137148688570892724093505833017390),(1297,69827176357953),(1298,16711942208),(1299,3959857188),(1300,9408965508355497230498),(1301,47834460299284),(1302,9372054009105351884948),(1303,13825794191),(1304,2039872),(1305,84122774044758),(1306,4058752127208035762198),(1307,46734747344916),(1308,139650863194285),(1309,262471398990104467996261335084),(1310,66497856833787026402869393),(1311,968378385436033177),(1312,864796144500572316),(1313,8523409190731657134287),(1314,9002984002601855647813),(1315,9076811514592278274246),(1316,118761685827731),(1317,468429892288282644),(1318,1117010915222388856),(1319,1121531562515169449),(1320,69824693108765),(1321,8560329705974532554918),(1322,74962403673991224975474808),(1323,314470321470415540720478142508),(1324,468430991665971238),(1325,4362461201),(1326,69823350931488),(1327,8486452625797618516102),(1328,2211045120615058287353740191547438),(1329,73752444805181622010978437),(1330,14429741209),(1331,74357424264355398253084825),(1332,1008923424788226182),(1333,12818833502),(1334,972865490711134341),(1335,869291495843684413),(1336,1108012517295775942),(1337,864774699862384664),(1338,127006345150639),(1339,56631157776406),(1340,140200686010534),(1341,9076811516241478590614),(1342,604181237950323944081884602404),(1343,103366240837765),(1344,9076811514592278274183),(1345,8302003195060381991048),(1346,8523538494),(1347,56630687973398),(1348,4990042280206309504203040901742740),(1349,127555161366691),(1350,36573806527539157284364295),(1351,124806717800596),(1352,968391031027835033),(1353,1067447680156934276),(1354,127558852305022),(1355,207994783005536658841307095046),(1356,46731190542358),(1357,16617114724943864843084474491370414088),(1358,127005539614855),(1359,495453140528324646),(1360,1144019871287713966),(1361,864795044049420444),(1362,1031423832416747653),(1363,135252078354582),(1364,70126146529278156947759125),(1365,127006345175190),(1366,76775866442597092035838100),(1367,17114325164),(1368,131400163057689),(1369,69824693149725),(1370,1639370194458083389),(1371,8301827554674377588872),(1372,2474706541639984282934696663859250),(1373,56631627538470),(1374,8523538497),(1375,140200686035094),(1376,1026943871618064489),(1377,136901949825159),(1378,123705259704344),(1379,8560329672983143178322),(1380,8523427178735578456116),(1381,8523726910),(1382,125355601207437),(1383,9408965511654300860597),(1384,136901949825174),(1385,69825901289497),(1386,292763116058705949),(1387,69823657410009289765077124),(1388,8412471985919958523928),(1389,69823350874141),(1390,56630687973401),(1392,14942340133497879494722),(1393,1144039658134085701),(1394,454910296977645593),(1395,1144039658134380649),(1396,98966516015165),(1397,7785287196512965771396),(1399,10201579544),(1400,1026919679208005684),(1401,123707138752564),(1402,8412526037911579992116),(1403,810732055700734004),(1404,69823350874137),(1405,292768063391211537),(1406,4949452701289053749914950640992326),(1407,564567155771003225575670390932),(1408,454914145603788825),(1409,56826191711672146827321412),(1410,382843355748802580),(1411,752158315597078564),(1413,463926292661051433),(1414,864783495552901184),(1415,57181383041069),(1416,136904567349401),(1417,1035933475532513344),(1418,46731391868947),(1419,207993875794555023565875363844),(1422,981897982156210240),(1423,631424986680919950936589779111),(1425,8523595835),(1426,14647097636780345917465),(1427,1144032512986611838),(1428,876604),(1429,15302434957),(1430,66526292647977),(1431,6174507067),(1432,106113677860892),(1433,69827176046639),(1434,1071984270166507670),(1435,4021858607171692167176),(1436,1098981675319459988),(1437,495453140528414807),(1438,32038895664264827462058000),(1439,486445391383175204),(1440,3837242549296160636935),(1441,22542136057876),(1443,57181383336013),(1444,127006345150630),(1445,57181383303245),(1446,50581897322528),(1447,5704917069),(1448,6174548027),(1450,4021845122763840700453),(1451,1008892082800304153),(1453,382828510462550021),(1454,17614380569785721819540063253036343300),(1455,486445941273698372),(1456,5704687645),(1457,2576168108166656024956687278940204),(1458,468430992873545735),(1459,9003002018100078477460),(1460,468418346409599001),(1461,126455112474729),(1462,69823350923296),(1463,207993875794555024665588318212),(1465,3837377682025805750308),(1466,1783483730917580844),(1467,4362559520),(1469,468400752277233669),(1470,17614380564832752441413005195878645764),(1471,1148555359436914878),(1472,468400752277356569),(1473,454892702778163205),(1474,118210252152982),(1475,8301994206003068993669),(1476,14966317118),(1477,55531511930965),(1478,427888698072670233),(1479,1099008066954502308),(1480,105016044560416),(1481,47834460635158),(1482,32040297616812779986280454),(1483,391835709717291015),(1484,69826370846779),(1485,9408852905719624155286),(1486,29140413947945),(1487,3837386660635610390535),(1488,269902968788186869195566759980),(1491,6107603004),(1492,9408947490659057287334),(1493,14905446628855839596585),(1494,127558852821167),(1496,117110941851805),(1497,981902380337037398),(1498,9408947493957323702462),(1499,9076798001594171441302),(1501,6107603012),(1502,136352394887288),(1503,468429891281559557),(1504,116004651442244),(1505,103908211408928),(1506,73752887684684622807072900),(1507,56630687506451),(1508,9187505472788638302376),(1509,75264635322568359554629783),(1510,125906229338245),(1511,6107619353),(1512,15717068780756244143063044),(1513,427876601364160520),(1515,9187514498681872752846),(1516,4990022472863264538348699038982152),(1517,14905203422929881440260),(1518,7896021699202881994838),(1519,7969952794534355206277),(1520,7859209291242790887558),(1521,999917878962077831),(1522,9408884439714182652111),(1523,8523726942),(1524,66498484090639526938181777),(1525,35735805788177),(1526,35737148137504),(1527,3837386693622905561120),(1528,57181383442509),(1529,6778740821),(1530,130307430326404),(1533,468430992672694351),(1534,1765480330611507246),(1535,1324083581899038729),(1536,1148517422325743718),(1538,1116976278525190177),(1539,815218059786289237),(1540,116004651442196),(1541,69825901322327),(1542,454914145603756037),(1543,51682885181459),(1544,2089209),(1545,67077457584181),(1547,614083547383473059176660385912),(1548,116008610938967),(1550,65287897906426778783719557),(1551,959370086871089305),(1552,14832099388),(1553,815218059786231837),(1556,9076770959651415163015),(1558,7969808679346279424133),(1559,7895895594564756512854),(1560,609136020532996765652402487430),(1561,74357424381469331744276614),(1562,50780529785106249844572200),(1564,125906229428372),(1565,972865490711117959),(1566,6198808653876867432469),(1567,8412674663849263308932),(1568,73752887527039391577047172),(1569,7895967656007152246870),(1571,6198813158030546354216),(1572,1035951070872805481),(1573,5903665252851260727429),(1574,9076770979996407218326),(1575,6678478045741919027240),(1576,91816133959767),(1577,125355600846953),(1578,2150098845719447346883892655210500),(1579,67075914219597),(1580,468429893161099300),(1581,35738154770449),(1583,722988418703555085364703068164),(1584,101552757571491347288137769),(1585,1031423832416821381),(1586,7969961813278951940243),(1587,116562259910788),(1588,1581123),(1589,8301994206003069091976),(1590,117110136447109),(1591,9003002018649834406021),(1592,9187469459386929922181),(1593,9002898420463094104198),(1594,15235268758),(1595,29139004497942),(1596,972885831676248197),(1597,1148545463832068262),(1598,73753182900152591254454440),(1600,604186074354943536044875022504),(1602,9371981942711529709673),(1603,5839020054),(1604,126459139006569),(1606,15033966718),(1608,1044931881915850887),(1609,1144040757646008425),(1610,69823350833177),(1613,544758906216522944908151144581),(1614,9076770979996205965462),(1615,1008890439305052292),(1616,9002984002601856114836),(1617,292768063391268881),(1618,1121499673456427156),(1619,972895727280791687),(1620,66498963746517840032841861),(1621,9076798002144061571207),(1625,9076770979996205637767),(1626,8486367034859676237849),(1628,968373436022988947),(1629,9003002018649833898131),(1630,8191327264457945718919),(1631,8302007728900203028615),(1632,6979870728),(1633,792726454291046533),(1634,8523374642),(1635,67076383744045),(1636,9371981886636100870229),(1637,7563957791726800871560),(1638,73752739953073056797147238),(1640,69824827506713),(1641,126457663250599),(1643,1107983376009314367),(1644,9076798003793396162710),(1645,135251071516819),(1646,614085967227608350223638904980),(1647,136904768790744),(1649,8302007697010741919892),(1650,968378385436033174),(1651,1013431976379072665),(1652,50581092057133),(1653,83021651435585),(1654,127005539770518),(1655,959366238378950809),(1656,999917878961578119),(1657,8486529178192438960152),(1658,56630687997974),(1659,69826371051545),(1660,125359358943337),(1661,8412372896833290051689),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1664,1022438075987951764),(1665,105007723020320),(1666,47833118089224),(1668,35738288914461),(1669,990910679572848773),(1670,972895731106496665),(1671,64383048409795006278344831),(1672,16510115990),(1673,292749920375586836),(1674,10847153946333620658216),(1675,35738289086493),(1676,4362584093),(1677,1144037465621504206),(1678,262463237744553761983627837444),(1679,1148541614467629209),(1680,9371959419221404950654),(1681,727940178934488086356751859717),(1683,130857387729065),(1684,1008899235532390537),(1686,91269532475479),(1687,136904567357609),(1689,123159933731020),(1690,262470492037476332790507159556),(1691,122060287959187),(1692,1044931881915957381),(1693,954848886466486293),(1694,118211661512857),(1695,69824827506767),(1696,32989308690452),(1699,8523143429417253658646),(1701,292763115857379348),(1702,8523143442613607841879),(1703,1031444175731146949),(1704,391850002898657289),(1705,2109623158496576760461501847879684),(1706,1103508916728570009),(1707,14315123807345938309124),(1708,47833118220313),(1709,468418896635412488),(1710,3837377660034230853640),(1711,32946955245681382145564691),(1712,2150190453584401461496005454520324),(1713,1012666085185398941849200246788),(1714,1108003717779865753),(1715,5903665252851260653701),(1716,972865490711109768),(1717,314473646016356425058098823212),(1718,13745371881480),(1719,7084360442062221770777),(1720,382835107062530056),(1721,9076834016644946051240),(1722,972895727750684808),(1723,8523710556),(1724,69825297244231),(1725,8523726913),(1726,127006345150503),(1727,127006345175209),(1729,83020040822866),(1730,468429893160902701),(1731,1062977070777933987),(1733,7248502869),(1734,8301994187861127233671),(1735,68916446482411162749247630),(1736,136904567349461),(1737,1008892086961315893),(1738,1040437628338716822),(1740,88859885123832280323784710),(1741,8302030241949530955840),(1743,14161526950),(1745,32038895664264827327799312),(1746,12885778485),(1747,6641530511650326749316),(1749,21442624430087),(1750,22541934731284),(1751,15944596504584),(1752,292768063793995808),(1753,7248289851),(1754,571992889958408224),(1756,123155771826209),(1757,1107991623152009366),(1758,140199880605846),(1759,1071984270166769799),(1760,2150192936718957399751202279915528),(1764,97926828761958442332684358),(1765,103912372346909),(1766,15089733919008555704326),(1767,292763115857453076),(1768,1148522370530853014),(1769,140200551743552),(1770,14610298739071461736514),(1771,11990775497364351410180),(1773,3837377668281709010985),(1774,9076653866060902113415),(1776,468412845562855429),(1777,554003234286264407),(1778,47830702170120),(1779,571992890830880815),(1781,25388475337674377253666820),(1783,47831507509273),(1784,32038674262801896899411984),(1785,1031441424804364421),(1786,9076811516241478590662),(1787,609136020865042665324292497545),(1788,1103503968993730758),(1789,2150165698411241641351949769031684),(1792,609136020754362200886062203079),(1793,105562780213273),(1794,9076694405056497369223),(1795,486445941273698389),(1797,968382232652865668),(1799,17593863946245),(1801,4990022472863264538348699643019289),(1803,972894631259168916),(1805,118207835963539),(1806,609133602681357510002217107588),(1807,7896071221203576725568),(1808,16711843924),(1809,73751153519571914463911997),(1811,427877702889340951),(1812,51133398310982),(1814,117110136397977),(1816,269902968529932455462302138396),(1817,1148541614467752089),(1818,995412629462950021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314c573824b158d 0x1342fa84d30666 0x331c31d424b8de2 0xcc6fd879b1aee) (w 0xcce35a810701e6 0x2b9c37e8abd1101 0x122e02686030de2 0x2e4c55c80d904e5)) (q (w 0x252c27a844f0aca 0x134301829b09a6 0x10f6269843c81b3 0x362227c35910ad) (w 0x34fc35a894b07fa 0xd6456440d989a6 0x113c06c80ff06b3 0x16d42ec85f50a1a))) (q (q (w 0x122c125804d0c12 0x143430484b1087a 0x92c378804d0bea 0x12c22c4c48b0b6a) (w 0x122c2da824b0bea 0x134304850d0de2 0x36419983588963 0x17642fa850d089e)) (q (w 0x182400185b50b72 0xa6c2698d3f009a 0x10f412584b10d6a 0x220a06cc48b0b12) (w 0x1bc464986fd157a 0x36606c804d0bfa 0x3432125c28d1545 0x234214dc4070812)))) (q (q (q (w 0x1b42199c8cf12fa 0x170a1acc6b70a96 0x57c1ae443d8542 0x3c00a8096889f) (w 0x21ec06c887c812f 0x53c3d5448b9112 0x46c65d44b18296 0x109621285428237)) (q (w 0x1d0a181c4cf0605 0x16642d64589897a 0x12946bc46b7898e 0x136420987708eef) (w 0x171c28a81f10f46 0x66c48343fd87fa 0x12845f341998332 0x95c14e44138946))) (q (q (w 0x14561ca82968947 0x128a2e3c15519c9 0x179a251c6890652 0x116a165c2cb05a2) (w 0x115201dc45d0076 0x9643ba896d097a 0x37e2168c4d509ae 0x181c6ae47a39c02)) (q (w 0x252e583835c91bf 0x9da4a8c14119e9 0x936110824d060a 0x294a182c56314f9) (w 0x1a2c5314a538492 0x161c2bc480f901e 0x135426b827294fb 0x255a551c4f909ea))))) (q (q (q (q (w 0x17dc5af49578646 0x2b1e379887c9573 0x13e4489848912d9 0x15ac23c496d882a) (w 0x1bf44604adf8aca 0xf2612483c895cf 0x126e15f849b0c81 0x190631b8d85045d)) (q (w 0x1d5c25e8d5b08b9 0x2bb6326879d0f3e 0x112e11b844b148d 0x2dd2118cb250461) (w 0x72c5924b07964a 0x2c663ba84791613 0x2c6e2088b4b08bd 0x140a590c1410a31))) (q (q (w 0x2af443a4b458846 0x1e8e33c87a296a7 0x239a5acca3b0d99 0x1f6c5248d37096a) (w 0x2c943a148e79242 0x160a5b8cdb516bf 0x362a5bcc46908e6 0x2e8e3cd84670c76)) (q (w 0x1ad46bb82890da1 0x2e3e34a8b8e8513 0x2c825d2c60916d1 0x175a5d7c58f0eee) (w 0xd5c12486131562 0x259a1abc6ab0492 0x28441fe82890dea 0x2f3c5428cf71bca)))) (q (q (q (w 0x218443781410b26 0xf6430480850d6a 0x228443988450bb2 0x21d45d783571ade) (w 0x12fc4af85c08513 0xd5e64a8cff05d2 0x2cd469c851b11cd 0x26b41ab885f0622)) (q (w 0x175c2d7842f15e2 0x219435585ed1276 0x92445088730082 0xaca1abc5b90c26) (w 0x34e43ed8155088a 0x184c12483110e9e 0xff63218d7a8567 0xd5e159885f06ae))) (q (q (w 0x349a28dc67b0945 0x217c1ab886b07fa 0x21d414488670566 0x15440db81648567) (w 0x21140428acb17ce 0xd5e15988750c86 0x85c39a84131745 0x116c150840f082e)) (q (w 0x10bc1308263174a 0x182c2f685eb046a 0x16d41ab8ac9010a 0x1aac430886f10d6) (w 0xa24433804110ca 0xacc422887310ea 0x2fc26143579142 0x144029816504c6)))))) (q (q (q (q (q (w 0x1d4c3b5877d087e 0x2fcc4d3849f0eea 0x23f420a808515ca 0x1764430886f0c0a) (w 0x21cc433804110ca 0xacc42283571142 0x339a05fc8750512 0x1092144c4410b32)) (q (w 0x5442bc8ad70cf2 0x262c42142b38c7a 0x8dc43a88150566 0x544299806f0512) (w 0xace35580bf0faa 0x1f6c56b832b03d5 0x20544a0803914da 0x14cc0a888750d56))) (q (q (w 0x7ae43480bf0faa 0x16b2159c2b310d1 0x29ac1ad4357899e 0x60408b87db04a2) (w 0x1f5429c887515ee 0x306428343fd817e 0xff4093842714da 0x1a545a989410b26)) (q (w 0x219c06c88650a72 0x21a405f87d50566 0xace43a88a110e6 0x21d44348abd1085) (w 0x2fc3ea816b10ce 0xff6209847882d7 0x26a467f8bf30106 0x8dc217847d135a)))) (q (q (q (w 0x7ac4c5806f0a42 0x219439381510512 0x21ac57a856702d6 0x218443788690566) (w 0x228443988750d56 0x5ae12a80bf0faa 0x1f6c0488cc30305 0x5444a78719088a)) (q (w 0x211412483a50d56 0x1f54434856702d6 0x205405b41eb817e 0x2de0f5816b108a) (w 0x31ac11bcabd10bd 0x2dc57b8091024e 0x21a40f588670e4e 0x5ac42288a110ea))) (q (q (w 0x8da05bc0bf0faa 0x2bdc43380910792 0x2dc2fa887502a2 0x5ac42280bf0faa) (w 0xb8c2518af0817f 0x17d405f853b19da 0x20540b58845016e 0x280205bc8a110e6)) (q (w 0x244c03d88390cd6 0x1bc405b40bf82ce 0x1b2c55c40b790d2 0x5ae28f8c0d083a) (w 0x295a0f5c2eb0e85 0x16b42b18b5118ae 0x242c0d287b703ce 0x211456588f70b1a))))) (q (q (q (q (w 0x1ad429983c310c2 0x1fd45748a50846f 0x8dc5758a6d03be 0x21d405b886d102a) (w 0x1bc20f8d370de2 0x544299852309a2 0x11422542378d5a 0x198c4d584c50b56)) (q (w 0x18cc2a6861909f2 0x2c946bb847d108a 0x28ec4358a570f36 0x16343a387450e86) (w 0x2ccc321864502d6 0x1ad45658b7711ee 0xba43818b150546 0x8dc3ea81cd12d6))) (q (q (w 0x21bc37888750786 0x21cc05b886d10c2 0x248a05bc6ad1142 0x2de43480b70b36) (w 0x2dc43380d910d1 0x307205bc8a110e6 0x2af4433416b823e 0x10605b88650082)) (q (w 0x2bca05bc70508cd 0x179a020c8690082 0xb2c1f482c30592 0xace2688adc846f) (w 0x10442f86fd10d1 0xafe15f8a928083 0x35b2171c07b08bd 0x15f424743c98102)))) (q (q (q (w 0xc9c08a8ca4883f 0x2f345198352884b 0x123e39280408897 0x2c5a242c4851361) (w 0x19fc11244a38ada 0xde414e451f8cf2 0x1b742558ba086f3 0x16d412b452191ee)) (q (w 0x1a542b08b1c84af 0x138436189808a47 0x16d440c829d0a46 0x16d45d6869504ae) (w 0x95e69384b70c1e 0x1c4a25bc57b1689 0x1b040204523829e 0x5cc0b7880e8a77))) (q (q (w 0xc8c67745678d32 0x37463787908b57 0x5a41a940dd8d32 0xc8c1f983f7194a) (w 0xe3459746c18d42 0x1a942ce8cd88d87 0x7660ec824c8deb 0x102126c3a1045d)) (q (w 0x3fc384471994fe 0x233406c88be8e4b 0x1ffc06c87fc8e4f 0x2ecc06c89828f6f) (w 0x16c02c835a8fab 0x1fd651981808fb7 0x203e46280d9116d 0x13e424284d51741))))))) (q (q (q (q (q (q (w 0x1c24155820b09ea 0x1c2635a89c30da2 0x10227fc4ff0345 0x1a545b348159762) (w 0x211615483409087 0x1c8242fc39f045e 0x29bc48341d983b2 0x2454026486191ee)) (q (w 0x15bc3d948659166 0x2a2c28d8a528f67 0x16d43068bad0cbe 0x10418c8a048a37) (w 0x304a433c20301be 0x146c69748698d6a 0x21ae3348c128a37 0x21fc436c9791181))) (q (q (w 0x304437c85370a5a 0x21fc43488d88a6f 0x21ac19c48698082 0x21ce020886f872a) (w 0x21ec44588f910f9 0x14f429888730fae 0x1e4319820310d2 0x304437c80df134a)) (q (w 0x219c34640798a6e 0x11b40d486c501ca 0xa3c27b842901d2 0x173c6408c7d0086) (w 0x23042698c130c66 0x1ad4306868f0d3a 0x23644598b611002 0x1bdc43f85b51822)))) (q (q (q (w 0x1e420686f90a6e 0x2c12072c0df0082 0xe540728b11050e 0x103437b887f1166) (w 0x37c020853700f2 0x1e63068cdf0df2 0x1e603c851b1a4d 0xcea072c3990e8d)) (q (w 0x29045e441a990d6 0x27ba143cac31472 0x29d228dc7cf0ac6 0xf3453a453787aa) (w 0x18c61ca86308c1b 0x14b41ca86070a35 0x1e446786311166 0x1b1620a8dda8c63))) (q (q (w 0x23043e7cc1112f1 0x1f82318ca250c62 0x3554179486793c6 0x18444fa88b310ce) (w 0x2af446042f3872a 0x1e446782f310cf 0x18c442886eb11b2 0x36c4c842f3944a)) (q (w 0x197c3ec893b1266 0x18c60788d7f0646 0x164205815310cd 0x3c4529863104fa) (w 0xc8c41682490c2a 0x236434e86930d62 0x184437c887f0dd6 0x19740d087c28c2b))))) (q (q (q (q (w 0x16402f893915f6 0x1f841e18251050e 0x36c0b687ab1322 0xc8c41680791882) (w 0x236434e86930d62 0x184437c887f0dd6 0xbcc020861510a2 0x4e40e989e880bf)) (q (w 0x17c45288e208343 0x236440081a10fc2 0x214437c887f0dd6 0x219a0d0c3850c2a) (w 0x68435f824f1796 0x1a4c416805f0ff6 0x1bac46c86f910fe 0x22ca02fc2f30082))) (q (q (w 0x4c41c2880114a2 0x22ca143c7fb0256 0x46408e88011566 0x89454e82870f56) (w 0x21fc19186930d3a 0x1eac4c88dbe850f 0xc8c4168c4101b6 0x29d435f81a08be3)) (q (w 0x197c2f887fb0fb2 0x236430a828700be 0x1a4c19186eb0df2 0x1a7441682f30082) (w 0x4a02fc61100f2 0x17a03cc57f0aee 0x289c62a405f8dee 0xa1e6d58d528343)))) (q (q (q (w 0x11e21b8431008d 0xbce32884411271 0x2332218c4a71291 0x22420444379ab2) (w 0x1402253c17f02d6 0x17c634884df0a5a 0x18460098e351689 0x21a30acb030081)) (q (w 0x25cc609408789c2 0x18c620a884c89c3 0x1ffa328c48d108d 0x2a232fc87d0736) (w 0x2a606580c50562 0x1b3a158c7531aad 0x1ae2348c39f0ea2 0x15f408d469d881a))) (q (q (w 0x1ac60e688468237 0x14021d7c3af0081 0xeb41a546b99a9e 0x27540204751844e) (w 0x219e379885c8ff7 0x21a603d80fb02c5 0x19b433585bd13b1 0x157462945bd81fe)) (q (w 0x17c42d486b96d6 0x1f44020487390aa 0x4be09780408fa3 0x61c61d814b1869) (w 0x10243ac1e50302 0x2b4402041218242 0xc9e19380409143 0x15f403c85b3026d)))))) (q (q (q (q (q (w 0x158634a8560826f 0x2b6c473c6f110b9 0x1bf442348f98fe6 0xf8247cc8f91247) (w 0xd0c1f58c130542 0x183c32942a18722 0x1d6c1cd8b1c8687 0xece1d9804087c3)) (q (w 0x10210cc2190081 0xd3c020434b8696 0xd4e1a98040869f 0x1021a6c34d0081) (w 0xeb402043a7874e 0x4a60948040875b 0x1021a8c3510081 0xcbc09943498692))) (q (q (w 0x4ae09580408267 0x10208cc1190081 0x4740204115822a 0x4960928040823b) (w 0x102098c1310081 0xcbc34d460f8d26 0x1a4e34c80408ca7 0x10234bc6970081)) (q (w 0xc8c020421f843e 0xc9619280408647 0x1021d5c3ab0081 0x89c02042218442) (w 0x8a61148040844f 0x8ca115c32f0455 0xcbc1da4233865e 0x1a664db8040876b)))) (q (q (q (w 0x10234dc32f1319 0x25d402046bf8d7e 0x250655f80408eb7 0x1024a7ca910081) (w 0x284c020495f93ae 0x25d6556804092e7 0x1024bcca550081 0x2a9c02048219042)) (q (w 0x260e53180409303 0x1024c5caa50081 0x26cc020498d951e 0x225e44b8040934b) (w 0x1024d3cb850081 0x2ce4020483d907a 0x24ce4998040935b 0x1024d8ca170081))) (q (q (w 0x2b0c02049b39396 0x272e57f8040936f 0x1024eacc4f0081 0x242402049d798e6) (w 0x276665c80409213 0x1024f4cc630081 0x343c02048339066 0x285e67780409427)) (q (w 0x10214ac32f0529 0x27ec02047118e22 0x290661c804093f7 0x10241bc8370081) (w 0x246c02044b98972 0x91612280409237 0x102529cc650081 0x301c0204a55985a))))) (q (q (q (q (w 0x29ae5f0804094c7 0x102537cc6d0081 0x2f340204a75987e 0x2a2e666804094ff) (w 0x102547cc010081 0x28b40204a919b7a 0x2a4e5558040945b 0x41247fc8ff0081)) (q (w 0x24b40204105865e 0x3c60788040925b 0x102138c2710081 0x144402047218e42) (w 0x12b625680408a23 0x32021f7c3ef0081 0x27f40204a9d865e 0x2a9660f804093fb))) (q (q (w 0x102553cd7f0081 0x388c02042fd85fa 0x2ab671680409557 0x102558c32f1b4d) (w 0xcbc070496192c2 0x2afe567804081c3 0x102324c6490081 0x1940204925924a)) (q (w 0x37e06f804080cb 0x102071c0e30081 0xcbc0534225844a 0x40e0818040814f) (w 0xada4f3c9e70081 0x37cc02042b7865e 0x255e4ab80409587 0x102564cc230081)))) (q (q (q (w 0x16ac020444b8896 0x7660ec80408b57 0x102360c6c10081 0x2f7402040dd81ba) (w 0x147e28f8040959f 0x1022b3c5670081 0x1d440204425884a 0x4de19781368ea3)) (q (w 0x2e0a020c3430081 0x5f2197c41d12a6 0x1ddc22e43439466 0x245c1a0441d8826) (w 0x8141a04917820e 0x2b4648388cc92a7 0x1a0c3438b1f1271 0x11042cf8be50caa))) (q (q (w 0x1a1e2568aa68cab 0xeae19283ab06a1 0x78416a82dd0195 0x156c0c942d58d7e) (w 0x137c34a86b88327 0x14e408646b98a56 0x2a9e3528bb6821b 0x1faa072c38b01c9)) (q (w 0xa6c3d44ad795f2 0x1ad46b54add804e 0x2bae092834895d3 0x8ba21ec2a50879) (w 0x8141cf825d054a 0x1fdc267841e95e3 0x14ac1e487b918ee 0x2bce3548a7b0272)))))))) (q (q (q (q (q (q (q (w 0x3a441880971201 0x2f9c0b183b90c86 0x28416c806d11ee 0xf243fb87b903c2) (w 0x2c74264815918ee 0x26d428040978b0e 0x2c34042845b081a 0x166c4458587108e)) (q (w 0x290c2cb8b1d0af6 0x1494217805f1112 0x1aa426f852b0272 0x19ec66b88f6936b) (w 0x222c2c386a90a02 0x165c58e857b0b36 0x2bd626f852b1486 0x2043dc85a705b1))) (q (q (w 0xe5c24b845b00da 0x180c57a840d0846 0x26d412482571102 0x4e42928713085e) (w 0x290c2cb8b1d0d52 0x17c44484df0a56 0x222c243809684af 0x165c58e857b0b36)) (q (w 0x95c26f852b1486 0x4e4074841a812f 0x1f4438985050fee 0x15ec04b80dd0d26) (w 0x14ac5218597163a 0x15d458e409789be 0x2bcc06e42578af6 0x290c04b8cab04ae)))) (q (q (q (w 0x25e35484df0a56 0x3762bc81510a3d 0xd3a12bc1e714a9 0x207220dc6730d02) (w 0x1edc40544238646 0x169e34b8932892f 0x2432340c205166d 0x18ea389c41516e6)) (q (w 0x1b4460987b78912 0x1cc132481d872a 0x4a434a893280e7 0x158c48488c0936b) (w 0x2b461c286f315a2 0x1e8446089451b19 0x2b4434584e31586 0x251643e89b50252))) (q (q (w 0x21f24dac6f71181 0x1bdc4654ad195ce 0xb1a57ac8c115e7 0x29fc5194af78406) (w 0x2bfe101834e95f7 0x1fd2581c12913f5 0x1fd609488c10a72 0x1fd63fa82290b55)) (q (w 0x23040f38c5b0f81 0x2c0c42787f5128a 0x1a5c0948933070a 0x169c090865e8feb) (w 0x1ffa2d3c38507b2 0x70c0e4817d0242 0xee4191892a8cbf 0x197c52e83e5119a))))) (q (q (q (q (w 0x12e625c8c430b4e 0x12e40a68acf1481 0xc9c57f44b98442 0x5f40368c2f04c2) (w 0x25840368262928b 0x7541ad87ff046a 0xf8c1f588c10772 0xb84181496185ea)) (q (w 0x1afc0cf823506b6 0xd344a28c2f0e22 0x76c0be8cdd0a3e 0xf6434b88290242) (w 0x17fc4b087c10646 0x213c57d80df118a 0x1abc3fa85a70972 0xddc38842e195ea))) (q (q (w 0x2b3c52f834d12be 0x1a5c4148089185e 0x25843e0832307b2 0x2bec06f88c50bfe) (w 0x2bd42d384b9109e 0x197c681437785c2 0x2a2030c06106b6 0x1752054c469098e)) (q (w 0x9741dc820318ea 0xba401e82bf07c6 0x8d426780cb018a 0x17fc054844700d6) (w 0x1844608af5118a 0x1a5c1bb817d159e 0x17fc4b087c114fe 0x213c57d80df118a)))) (q (q (q (w 0x2bd43fa85a70972 0x79c460403d85c2 0x17fc4b087c1007a 0x213c57d80df118a) (w 0x2b4457a85a70972 0x216410587b6807b 0x3812030c283144e 0x19f45da406780ce)) (q (w 0x2a61ca81a880d7 0x302062c0e306b5 0x2dac629886b0ac2 0xafe719885c8353) (w 0xb8647b83c31245 0x14ac26f82bf14fa 0x141406d8e1c857f 0x1bc540859718de))) (q (q (w 0x6a43548695132a 0x20445b58c5310d6 0xd5a06dc52b09be 0x6a60b0894d0386) (w 0x116c22b808107f9 0x6a40748503081a 0x291c42e842f03e6 0x215c2a486f10b2e)) (q (w 0xafc3e980db1092 0x14ac52189950d52 0x12dc70540db89be 0x20440d480e90a06) (w 0x12da1abc1390a56 0x1ac43c5816101d2 0x30437e848702a6 0x14ac26f8a4301b6)))))) (q (q (q (q (q (w 0x36e09c82bf0fa6 0x12dc098812d11f1 0x3040aa81530f16 0x211a1bbc52b0b32) (w 0x107c3f986fd1a26 0xff6295894d099e 0x2d340b282c50b11 0x74c5a88d09143a)) (q (w 0x1bf428288470ac6 0x215c07580f70d26 0x3a415f87d31092 0x1ed20e9c52b09be) (w 0x74c3f9841f0792 0x1f4c09c83fd098a 0x3020e9c52b057e 0xddc0e9899506ae))) (q (q (w 0x1e8a0e9c2bf0fa6 0x6a407485050ce6 0x74c23985750b2e 0x14ac26f813901b6) (w 0x247406dc2bf0fa6 0x1d54170885c8353 0x36e0d4858701b6 0x1ad437e8a23108d)) (q (w 0x36e47380db109e 0xd420d4c04b0e1d 0x16045f441d3844e 0x36e06d8850857f) (w 0x216c1abc6f710a1 0xe1c6a040db81b6 0x239c170885086ef 0x1a7418b42e190a2)))) (q (q (q (w 0x6aa1fec39501fe 0x2172223c09d0256 0x261414e44878c9e 0x30435485b50fde) (w 0x1104408863f0c7a 0x12de35485b50bd6 0x319c06f82ad1539 0x12dc2e685cf0086)) (q (w 0x15e2156c5b501b6 0xa1439244b78a66 0xff4491428581fe 0xb842c384b70fa6) (w 0xab434b867910a2 0x1f4a156c0db109a 0x121c15644b9971a 0x77c32e85ac890f))) (q (q (w 0x121c56584b90a66 0xb842c38b610fe6 0x190c42880db109a 0x5f2156c0df055a) (w 0x1b52243c089029e 0x182c15644b98ed2 0x191c1e38aca855b 0x15d615688550ac3)) (q (w 0x135c22f84391145 0x13e42798b4f03e6 0x17f46bb854d0c76 0x179c5ff845c8a9b) (w 0x28ec52b84a50942 0x1cdc2a6856b0a96 0x39414587430f36 0x12862fe838b0732))))) (q (q (q (q (w 0x2e843e384ab0c55 0x16261e1890a894b 0xd64483856b094a 0x1bf442384a1045e) (w 0x216c2ba86b510a2 0x2134424885706ae 0x215417085b901b6 0x165423342ad855a)) (q (w 0xb0c3af44a18b1a 0x1bc442845759666 0x2142156c2ad10ba 0x2134156884f01b2) (w 0x1bb442845a781b6 0x21722d3c5a710b6 0xab442785a70b26 0x13ac3f942ad85c2))) (q (q (w 0xab42b180db109a 0x21545b5880885c3 0x16e442b85430f8e 0x103420785210c66) (w 0x28dc27c866b09aa 0x1ad436883a3071e 0x270c170884710ce 0x158c2dc884910ae)) (q (w 0x1fcc5b08697055a 0x36c42686f710b6 0x30ec114809485c3 0xd240f48875030e) (w 0x1fcc5b083850ca2 0xb8461e853301d2 0x1bdc42d80d9109e 0x3721c7c0db109a)))) (q (q (q (w 0x241c42e88670b36 0x3a461e8533071e 0xab42b18b6105c2 0x216c06c884f0fe6) (w 0xb8606d884d0dee 0x158c483839501b9 0x14cc2cc83d9055a 0x16642998cbd188e)) (q (w 0xab42bf85770182 0x1bdc42d438f85c2 0xe8e06d884d01b2 0xe8c427838f11cd) (w 0x27540228aa2871f 0x36c426885701d2 0x14863238aca89d7 0x28a22a1c5a90559))) (q (q (w 0x1b4442e86b30cae 0xe1435f83b3120e 0x34dc3c58229135a 0x1f4c34d86971022) (w 0x36c42682ad0ac6 0x110c5f145a787b2 0x166427585430b4e 0x127442d80d9109e)) (q (w 0x1a6c2bf85770182 0x1f4c156856305c2 0x36c42683d9071e 0x13ac499438f8dee) (w 0x110e15685630d2e 0x85426a840f095d 0x1c9427a84f9005a 0x212442b844301fe))))))) (q (q (q (q (q (q (w 0x1b4415583850b72 0xab42b18d770d6a 0x211c06d884d10ce 0x32f462388128887) (w 0x166422187d30a66 0x78c42d80d9109e 0x12741c788470df2 0xb842bf85770182)) (q (w 0x30615680db109a 0x2142156c66919d1 0x1d5c25c40c18182 0xcbe083832e85c3) (w 0x214c06d88fd1099 0x17e4439438f8182 0x110e060885318a6 0x127607e89ab17b5))) (q (q (w 0x12be0eb8beb1252 0x13dc0ae84d51b81 0xb1c494849d017e 0xb4205fc5b104b2) (w 0x57627b8163004a 0x84c168872f05a5 0x12bc05f815d01fa 0x9641c7884910ae)) (q (w 0x110c16382a90b62 0x36c3188ab9109a 0x304429835710b6 0xcbc16884f6817f) (w 0x212442b80bf01fe 0xe3c06d8631109a 0x110c06088530b62 0x5761ca8b04817f)))) (q (q (q (w 0x13ca168c4ef139d 0xb4619a82d116aa 0x108a0aec15d066e 0x280401484f709a2) (w 0x5745dd84670e6a 0x96405f87d30a66 0xd5c42d8ab9058e 0x212442b85d90b62)) (q (w 0x214c06d8631109a 0xe3c22188510182 0x9421f89a8817f 0x1cd43b48a010002) (w 0x316426a84670eae 0x127c4d442d38cd6 0x4840c3432f88be 0x20e43e981df0a66))) (q (q (w 0xcbc03680250426 0x31642e082a905a6 0x213442488570cd6 0x214c06d86310a1a) (w 0x216c1c788510182 0x110c05f885500be 0x1c7c6af8108804b 0x170450087331072)) (q (w 0x18c427981971092 0x30442989130052 0xaa606d884d0886 0x16ec4e283850691) (w 0x3a410186310552 0x30442980251226 0xaa606d884d0886 0x280410986650f75))))) (q (q (q (q (w 0xaa419784670e6a 0x212442b80291776 0x94489838f0c62 0x17c42d80c110a6) (w 0x213422180bf10aa 0x75c084421381b6 0x1dac21f800500a2 0x166ea8adf0e36)) (q (w 0x2f605d80bd07d5 0x26a40028001087d 0x1dfc36a84c3017a 0x2eec6ea87570ed6) (w 0x2f63bb88e6800b 0x2f467f841311cd 0x13cc1098713000a 0x212442b80251226))) (q (q (w 0x18c42868197109a 0x2144060885301b6 0x215402f885b071e 0x2c12002c443017e) (w 0xe544e2886305a2 0x214c06d8631109a 0x1600284430182 0xdaa012c6cb09f1)) (q (w 0xe8c4274005800a 0x298a002c851000a 0x217205ec56f16c2 0x2134378848d14a2) (w 0xdac00287f301b6 0x18242af400590a2 0x3062cb889a817f 0x36e69d81050fb9)))) (q (q (q (w 0x147a082c21f0691 0x24246858503113e 0x1ea2084c5ab0252 0x2d8a109c92102a6) (w 0x1d8c6e442a9894a 0x12a2168c77508f2 0xb4e20986450b1e 0x84a1abca730fd9)) (q (w 0x2b64109c0f114de 0xdae19185e101be 0x1f82109c3230425 0x1c4c43c438f8dfa) (w 0x130c20a86d48747 0x259c3b5877f14b6 0x163431a87750eae 0x23dc5658d770b2a))) (q (q (w 0xc3f080d90c06 0x1f5c1dc85d90fce 0x35427a4423871e 0x295c2a786710e7e) (w 0x18dc1ca838b0e86 0x35dc48386470c6a 0x1f942d888f71596 0xee43f380030846)) (q (w 0x35635a838f0fae 0x133c12a861f0cc5 0x18cc17487ad05ee 0x2db46d983e3039e) (w 0x119c51d874b01ca 0x191432386410eae 0x33cc2d88acb0c86 0xee43f380030fca)))))) (q (q (q (q (q (w 0x15ac2dc87d70d5e 0x1b52211c7e10aca 0x1dac52d841515be 0x2b2c2558dd512ce) (w 0x108c2ec860311ee 0x15ac2b287e101b2 0xee43f3800301aa 0x37a06ac38f0fae)) (q (w 0x108e00185d912ca 0x1532221cdb316b1 0x1b2c07287430f36 0x15ac5d0448d8716) (w 0x110c246890706b2 0x1b7c36e86450c8e 0x1ad43f380031216 0x3543f184230fca))) (q (q (w 0x3561c787d70772 0xc8c349812f0699 0xe141cd83950f9a 0x1ad41c787d70da2) (w 0x1f82211c0d50fba 0x1f341ab87df0fa2 0x1b5c3eb839b072a 0x12240e485728887)) (q (w 0x152c22183e5045e 0x23dc56586450846 0x1f5c1dc87e70006 0x108e06a87dd071e) (w 0x84c4d689690009 0x1f7c0978b33059e 0xd5c34987cd1292 0xe141cd838b0732)))) (q (q (q (w 0x2b2c1b484ab12ca 0x1f5c3f3800311ee 0x84e3f286b50dae 0x25941ab836b0fbd) (w 0x3543ee84230426 0xe3c3eb83b90006 0x1c8400240d58dae 0x2d442788d408427)) (q (w 0x1bc43f0436b8716 0x35606a8aee8847 0xed2221c21904ed 0x1bdc3f0437586ea) (w 0x17e470343b58fd6 0x115c01181a8891b 0x12c5e841a988be 0x12e22f84570046))) (q (q (w 0x14cc22bcabd1195 0xd0e049834288bf 0x6fe2ca80ad037d 0x31e224ecac71199) (w 0x4a43498bc502a2 0x2b9c4a784df0a5e 0xe9c0c989d88953 0x2ab44eb8405075e)) (q (w 0x4a44a788370d26 0x33c42ab85848327 0x30ec0c1847503d2 0x124c2978129029e) (w 0x12a21d3c837129e 0x253c1d38193084e 0x5440c1419395ce 0x9fc00243a7824a))))) (q (q (q (q (w 0x15bc4838c8c8927 0x1c641c283af1002 0x11421d3c8b3074e 0x233c5318ac90ac6) (w 0x5641a481050452 0x2002228c12507b2 0x11441c283af14a2 0x14d446b86f311b2)) (q (w 0x64c57388b3074e 0x7a42998812874f 0xe9e5738125074e 0x180c00289a5119d) (w 0xee44d344518c12 0x16d41bf44a991ee 0x10bc4d488cf0d2e 0x20021bfc6a90a52))) (q (q (w 0x1a5c47f834d1b96 0x80c1d78348895f 0x105456482c71002 0xdfc46884af119e) (w 0x139c19384a90b0e 0x11440be806d13b2 0x12c464686d7022a 0xe9c37e87ab1166)) (q (w 0x269a1bfcae70326 0x2b2446743ed87da 0xd34254c69708a3 0x22cc1bf8b3107da) (w 0x1eac08a83270962 0x2b9c0c983a70dfa 0x10941fb8a5286ff 0x1eac1bf88d70a6a)))) (q (q (q (w 0xdfe57383a70dfa 0x23440028041119d 0x1062fe86090c06 0x235c00b80e308a1) (w 0xdfc0c988b30df2 0x53c4d343a79662 0x2b9c1bf83a707db 0xc461888004874f)) (q (w 0x121fbc41515ed 0x12a434c42218442 0x10941018a4a884b 0x5f407481211002) (w 0x255c071805b119e 0x235c0a780170082 0xe9c1f688b30df2 0x106573819306fe))) (q (q (w 0xf2c2b7890711b1 0xe141d783ad1002 0x2b9c45983ed0082 0x1061bf80170326) (w 0x1040f485330071 0x20d2020cae706fe 0xc9c1a740d381a6 0x29543e44193822a)) (q (w 0xe9e0a8898086ff 0x52e0a5814f1155 0xf2e33a86850699 0x28b21f6ca4f0009) (w 0x14fc0b984258d26 0x104379891b0a1a 0x30ec64f818088a3 0x11461a4803508a2))))))))) (q (q (q (q (q (q (q (q (w 0x61c29f86931265 0x10428686f908a2 0x314c026894288a3 0x30a40a487ab020a) (w 0x14fc34b818311ae 0xf641918aa5069a 0x104228891b0a1a 0x36ec10c8094820b)) (q (w 0xd448d83231852 0x4140bd816f0692 0x1144360845103ca 0x71c3e141058dfa) (w 0x104c57e41c79002 0x76448a41e58b1e 0x20b402685f51892 0x29fc5c588ce83b3))) (q (q (w 0x22844db81490f56 0x15bc30681d911ae 0x2004459848f02be 0xeb41d78041105a) (w 0x1d820ecc323020a 0xc6e48afd0172 0x10434984ed02b2 0x123c306824516d6)) (q (w 0xc8c08281d9155a 0x19464f89408173 0x367c50988d888a3 0x2ab41d6815f14f2) (w 0x12a6191810503b2 0x29d446780430d92 0x10d41228b6b0b56 0x2ab4247860d11a2)))) (q (q (q (w 0x104191810503b2 0x97c11a84a88087 0x2e8422d82a5081a 0x2e423c822f0106) (w 0x7cc2b1856903ca 0x29fc22888d9120e 0x234421a80430b72 0x56400188d31002)) (q (w 0x1434983af070a 0x9145b585ab0406 0x764556848f0c1a 0x10e0208323020a) (w 0x1bf402186f911ad 0x2e62ff804c8087 0x1bf402181291165 0x7665158800820b))) (q (q (w 0x414021812101d2 0x23ca020c0410dfa 0x22c00240439992 0x41630e80048117) (w 0x20ba086c1230219 0x34c14d814f1966 0x53e35683f502b2 0x53a0f2ca650535)) (q (w 0x53e1fa81e50a46 0x20c2122c27b0009 0x1a6212fc64f0dce 0x9ee1c283950432) (w 0x1f0c38b808f0685 0x7240e787e11002 0x9ec1f281c3039a 0x97c514806b0772))))) (q (q (q (q (w 0x924416850d088a 0x1a0c32786131276 0x1bcc43f89550cee 0xe94648840a84bf) (w 0x23c1f281cd0fc2 0xee422185150f86 0x28a4035830904f6 0x1a0c124864f105a)) (q (w 0x255433b86f310fe 0x34a449f408f8c26 0x2c843f0427b874a 0x2304047858704f6) (w 0x184c49d842f04be 0x1b9c1b2408f8c9e 0x1a8c59088c10a3a 0x24e421785870d12))) (q (q (w 0x4bc459425f8c9e 0xa9c583838506a2 0xfac4c388010406 0x234c50e825d07d2) (w 0x7b213dc1cd112a 0x324680820b025e 0x126c24a84990b86 0x2c9433188b30c66)) (q (w 0xbc43e18743099a 0x9ec17482f505d6 0x28bc69981cd16ee 0x225446986550b3a) (w 0x1bcc43f80050c9e 0x23c56085af0d12 0x17c46b85b5119e 0x7b63f0825f046a)))) (q (q (q (w 0x383c5cb8b7718a9 0x303c0a081cd04f6 0x97c11a81ed1182 0x1444a88d30b0e) (w 0x1a243f086f310fe 0x16d4467808f1582 0x22ca0f6c05f11ae 0xbac3a18b251366)) (q (w 0xe6c1c5880107d2 0xee40e683e5072a 0x28a4035828d053e 0x234c341868903da) (w 0x143278895105a 0x1f84379887f011e 0x7b610584e0811f 0x252212fc1511041))) (q (q (w 0x3e43d9427b8956 0xa960148dea81f3 0x1c541ae82410d7d 0x109c42542a78646) (w 0x27c27d84fe8687 0x2a0a1a8c28f0766 0x200405787ff02a2 0xfbc2fa81c90ffa)) (q (w 0xc1c10c827f142e 0x24c0e18323051a 0x20043ad8496815f 0x7e213fc2fd043e) (w 0x1eac2388313145e 0x29bc13f41f98126 0x5240e481f9024a 0x1ef412f882106ba)))))) (q (q (q (q (q (w 0x9c3538323015e 0x2be211864907b2 0xd541538497038d 0x5f43ad88a702a2) (w 0x87c537809115d6 0x1a9c0e18323024a 0x1a4c24b853e83f3 0x8940c084ad0c1e)) (q (w 0x71a13fc6a706a6 0x604256827f0a66 0xa640a48353022a 0x1a9c0e183d903f2) (w 0x9c05781c90c92 0x22aa057c42307b2 0x2cc3c441c786fe 0x5240a6801f113e))) (q (q (w 0xd741c08d7283f3 0xd4404687bd14ce 0x1f0c3d58121013a 0x5340a486f11002) (w 0xf6401386a70646 0x108c05781c9039e 0x14f424b427f8386 0x48409488011a3e)) (q (w 0x16c03483f102fa 0x9fc4c08a9104a6 0x70c21180af0392 0x1f32034c1cd0d4e) (w 0x1f82057c1c9039a 0xa660a8827f839a 0x13f2153c6f104fd 0x16840d18b7f07a6)))) (q (q (q (w 0xf2c4e58b79159a 0x1a1c35f89b307de 0xa4c0a481210a6e 0x70c1ec8323054e) (w 0xa6403480df0bb2 0x1bc46dc41a38de2 0x2d5c3f041a38346 0x12444f685e88533)) (q (w 0x2de42ad8a2f0b06 0xfbc288877311f6 0xc8c6dc81211366 0xa4c13880f10386) (w 0xa3c5498a9107b2 0x17640d182a7151e 0x16a40c0427180d2 0x2a3c07881210a22))) (q (q (w 0x72424b40f18bb2 0x1a4c149c533051f 0x17c35382250302 0x68c153827101e2) (w 0xbf61ec81c300d2 0x49408a81c9003d 0x9c407882fd06a3 0x1a40d182a703ea)) (q (w 0xa4a078c1c30646 0x1eba0d1c5390a7a 0x7240e7801f011a 0x60461d81870292) (w 0x1a8414741f58386 0x4d41f8836112ae 0x68c0fa812906a2 0x1efa09ac1c30646))))) (q (q (q (q (w 0x68e3e087c901b2 0xfbc51c82691125 0x26041a983610d2e 0x564013832312ea) (w 0x2a1439341f58242 0xc8c44b803d0e82 0x68a134c5330a72 0x201c0498271839e)) (q (w 0x4840c085330a72 0x992147c1c3026a 0xf41ee874116d6 0xa3c002889704d2) (w 0x19cc355841b0406 0x201c0c0853303ea 0x3c40e183d90646 0x9a603681350242))) (q (q (w 0x11dc06c86f71135 0x2bec0fc846b08e2 0xf640ac802714fe 0x71a147c149029a) (w 0x7e20e3c1c3039e 0x9c2149ca3301b2 0x71c149808d0ace 0x5340a481730dee)) (q (w 0x564013826902a2 0x23609a819707b2 0x2404267847305b1 0x298c0d18563013a) (w 0x2af446188b1039e 0x9c07882930e4e 0x5340a883d902b2 0x65c0be828f0292)))) (q (q (q (w 0x2340c3853d0a72 0x5ce09a81210386 0x14f40b9845f11e5 0x4d4090808d030e) (w 0x21b2046c0f10386 0x4d6046815101e2 0x1ab446889c71181 0x4840be81f50d56)) (q (w 0x4d40e4880111b2 0x3c40e183d9011a 0x1afc16e8302811b 0xb5209ac09d0e32) (w 0x298c2b18447099e 0xf6401387dd026a 0x5543d4898b0fc6 0x3541a9835d02a6))) (q (q (w 0x73c3d681c30646 0xd5c3ef87d10d5a 0x23413f83d901e2 0x3541a94135839a) (w 0x1ab409a892d02aa 0xf640e683570fbe 0x3c60cb808d01e2 0x23407881cd0769)) (q (w 0x2ae2046c08d015e 0x2792057c635090a 0x11ea078cb4301ea 0x1e4207ac5970b32) (w 0x8bc0ff81358dfa 0x10142148d870c66 0x1a5c1fe813482e7 0x5cc21082010f1e))))))) (q (q (q (q (q (q (w 0x5ce37884050f26 0x5cc0d1c6fd004d 0x1ab46fa4173880a 0x108407a837d085e) (w 0x34c30c8005081a 0x22ac20281730c16 0x2c246ea40f58dee 0x10e437f81c795be)) (q (w 0x11f4316845b093e 0x21407a878f0852 0x182c00280d30f4e 0x1e1c0b985f50c32) (w 0x3d6202840d07f6 0x9c40c81ff0e05 0x1bc43c984050dfa 0x3d607a842d02e7))) (q (q (w 0x10a20facabd0f41 0x20fc30b868f0402 0x1e840b9878f01b2 0x5cc216840501ea) (w 0x5ce29781e481eb 0x1eaa0f2c9fb0009 0x25b424640f581ea 0x806299829a83ff)) (q (w 0x5aa134c05f17ad 0x76c625416b83b6 0xa3e020851e84e3 0x1d42153c12d0c21) (w 0x181c4cf42d58d2e 0xb76191844e85b3 0x37217ec6230f8d 0xe5455540dd8082)))) (q (q (q (w 0xd4631289668607 0x15d21abc6231741 0x104084437f8592 0xe060078ca88213) (w 0x1d720dac5f70369 0x76c25343a58d6a 0x1016195855287eb 0xb4a197c603065d)) (q (w 0x180c58d42d38876 0x10862d88a8c8837 0x19d44af83790795 0xc1c00243798d0a) (w 0xc261848004860f 0x1210dc21b0009 0xbec00242198432 0xf2e30d800485f7))) (q (q (w 0x12214c6190009 0xc4c002442d8c26 0xbfe17f80048627 0x12049c0930009) (w 0x87c00240918122 0x9be1378004843f 0x12120c2410009 0x92400242438486)) (q (w 0x87610e80048493 0x12111c2230009 0x9dc0024247848e 0x9d613a800484ef) (w 0x1213ec27d0009 0x954129400584f2 0x8ae12a822a84a7 0x2bb204ac2550129))))) (q (q (q (q (w 0x14cc56e42558c4a 0x110e09a87aa84f3 0x21409c8165039a 0xa6c35687a90a4a) (w 0x4d2223c409080e 0x21450a8165011a 0x4e451987a90a8e 0x38c1a9444f8f1e)) (q (w 0x2e6c4b8879288a3 0x117e20484070f56 0x11dc29986f30b45 0x6c447b447b88e2) (w 0x3fc5cd81670f26 0x1ea42a38085142a 0x117c3c8845108f6 0x101c22785290b0e))) (q (q (w 0x1e3c223850d0812 0x113e35684290c2e 0x7c22fc1391b5d 0x214356881508a2) (w 0x113c30580490f52 0x26bc699447b8852 0x1e440468b4301d2 0x11dc23580f508f6)) (q (w 0x1243d4842908e2 0x279223dc60b089e 0x4dc280449193d6 0x1a544d7852b0266) (w 0xe7c340822e8267 0x11ec0998d32826f 0x11ac20480f50092 0x113c305847108ee)))) (q (q (q (w 0x1a5c11085d28267 0x2ba406f87a6889f 0xe643e8878f0ad6 0x35dc11783e10716) (w 0x1eac37887930786 0x11dc23583fb07b2 0x1a5c2e6863308e2 0xf86099840b01ea)) (q (w 0x98411a86ad05b9 0x1a5c2e982030206 0x21409980f50816 0xf843c880410f52) (w 0xae615c822a87c3 0x15ac2b2843311a9 0x289c5c082610e4a 0x12fc101878f16d2))) (q (q (w 0x18fc32c85d10cb6 0x1e1c146829f061a 0x1764238847707f6 0x11ee20580f5010a) (w 0x15946b88a570aa1 0x1e3c42c839f0ad6 0x1a543198d77045e 0x1bcc2e985d10f26)) (q (w 0xfec042847b0456 0x102c07a813307c2 0x11ac48c84468457 0x8ac3d4847108ee) (w 0x174c15c85cc8457 0x1eac29987a88573 0x8ac3c8844707fa 0xf8415c86950f1e)))))) (q (q (q (q (q (w 0x8ae20580f50266 0x6ec4ac8a150f51 0x1e4c3218acb17ce 0x8ac3d387850bd6) (w 0xae433986950f1e 0x101c07a840b07c2 0x9242f7422b8266 0x110a223c6a907c3)) (q (w 0xff4221447b8786 0x37d43d4878f092b 0x113c20386ad19ce 0x161c20580f50266) (w 0x8ac23d88f70f56 0x125e188827c88f7 0x99a24cc13b0979 0x102c223449b8d1e))) (q (q (w 0x127e3788792888f 0x111c3d385fd08f6 0x8aa099c133080e 0x4ce3d581330c12) (w 0x11c423b86f71a65 0x4ce09988ab08d6 0x1e42115c6a7005d 0x1a542e94447848e)) (q (w 0x10b413b447b8852 0x5640fd81fd01a6 0x7f629c87aa83f7 0x129e45586f70f55) (w 0x80c319886f0885 0x1a54214847b0b9a 0x7ea23dc40b01ea 0x7ee0ac80270622)))) (q (q (q (w 0x10445a585710131 0x1d2457082f70c6a 0x1d143a1870b07fe 0xefc1dd83eb0542) (w 0xa6c3d08d190392 0x180c3c383fb0202 0x7c1d0847b0f1a 0x3d43d585390166)) (q (w 0x2663d5813503f6 0x2d720b9c1730f41 0xd0419d839d0412 0x7c28383a101d2) (w 0x10d43d580b30a72 0x182c06987a70812 0x1e1c1fd86950572 0x18240ac840b01ea))) (q (q (w 0x146a0b9c1730132 0x5cc3c680990c12 0x2cc00f83a10a72 0x2a9204cc7ab01ea) (w 0x7f428341738646 0x56402080270812 0x3d404c81290d26 0x7f6214844e8133)) (q (w 0x2643d582790fa9 0x9c238847708d6 0x4ca013c1590082 0x1eac06c87a10346) (w 0x2643c781590f1a 0x1e3c20a83a28347 0x68c013820b0c0a 0x1aac1f040278132))))) (q (q (q (q (w 0x1eac10087d48347 0x7ec235847708e2 0x1e4a013c099004e 0x14f43d540998dd6) (w 0x7d20fdc0271156 0x56402f80d30536 0x22ac37c879103f6 0x9c4558099004e)) (q (w 0x9c40f87a8804f 0x1ea44648a148133 0x2643c68133004e 0x26421484948133) (w 0x2ea204cc0270f52 0x17aa069c249085a 0x102c3278a95080e 0x944f141338f26))) (q (q (w 0x7d607f8415091a 0xa142df8025062d 0x33ec2de86bb01fe 0x2643c680270f52) (w 0x9c0fa87a8804b 0x2643c6805f0f4e 0x2df2012c0251156 0xb6446f8a27009e)) (q (w 0x266042820b1342 0x9941308b0f1b45 0x4ce216813283f7 0x1ea437887030f25) (w 0x4d41ca87ab004e 0x1a8c09941358f56 0x9e606c87aa8403 0xd4a142c1cd0f21)))) (q (q (q (w 0x1e4c35a86df0772 0x1ab409a85870b36 0x14a468884088537 0x101a14dc6ad0536) (w 0x59409c829b1a22 0xa6e01387a90d5a 0x325415ccb331be1 0x1e1c35a8b6d0f76)) (q (w 0x7f43c680270f52 0x127c09a80f50816 0x1ea414d80850102 0xa6e37e8791004e) (w 0x9c3d486fd0509 0x1e4a142c7ab0536 0x9e425342018402 0x129a13cc2850f42))) (q (q (w 0xd1c203429b8c06 0xa1420586ab0346 0x358c3d241a3885a 0x10d44bd81b509b2) (w 0x74408841b5978e 0x119c38e813d02c6 0x6d460584790eb2 0x2efc148845d17f6)) (q (w 0xfec21a8bc717e2 0x16c413c81350f0e 0x1ea414d81a30f4e 0x129c14287a1004e) (w 0x25046828790827b 0xa143d0813502ae 0x1ea404280270f52 0x1e4c3c6813d004e)))))))) (q (q (q (q (q (q (w 0x3a409c8a2c82af 0x1e3c3498b4302ca 0x21436b813504f2 0x1aac01387a9027a) (w 0x68c04684428347 0x11bc69a41a3826a 0x16945e382d31816 0x106c0d187a70b62)) (q (w 0x1e1c1fd8157010a 0xa143d080270f52 0x4f63c6813d094e 0x2e5c5a18a9702c9) (w 0x55e042808d1536 0x1e4440a8de5003d 0x180422e847f02ae 0xfec06f87a7086a))) (q (q (w 0x1e3c30480850b72 0x4d409e81fd04f2 0x9c3d480f50816 0x7e25382850f42) (w 0xc4c07ac1e1156d 0x10b4002409d813a 0xa1209ec3130492 0xd601a81578e9e)) (q (w 0x35920abc09102ad 0x10cc0ff41a38d5a 0x7f6123801e83a3 0x7fe18482ff0539) (w 0xa1612082d706b5 0x7a14dc24904f9 0x244045826f19b6 0x3062cc80c084df)))) (q (q (q (w 0x32216bcae10e89 0x60202bc0cd00ae 0x2445c340cd822e 0x6140a6801e85b3) (w 0x52406642f79ad2 0x61c01b8292819b 0x7a4059812308ea 0x296454340378a72)) (q (w 0x1a241e84187886a 0x4e41ad83610772 0xc5e35582491a8e 0xd1e17b808b003d) (w 0xffc000807d1a45 0xa410a439d8e72 0xc6c51383a38676 0xf46396828b071a))) (q (q (w 0xe41f0c113003d 0x30ca1fdc81314da 0x1ab41ad8d3d1966 0xf0c4b2440782a2) (w 0x91c0aa835a8813 0x104604981848817 0x6140c08ca707c1 0x25c44143e182a2)) (q (w 0x110e379887e8837 0x113e0a68149003d 0x11ae30283950a35 0x63c07344718886) (w 0x63e0a886f481cf 0x63c699859f0af1 0x22cc3f088c109be 0x233c2388692831f))))) (q (q (q (q (w 0x48c26f8ca10d2a 0x39c0ff866288e3 0x193c2918133085a 0x68a099c6a50dae) (w 0x3134238813319a6 0x140c2588bf5072e 0x160470b82a70d2a 0x63c234846d1942)) (q (w 0x48c35284df105a 0x4ce45987e11182 0xd720c7c3cb0935 0x30a44b9824b04a6) (w 0x104353832302e6 0x2642125c6930252 0x87c2d542a78292 0x60404981ee88db))) (q (q (w 0x24443844718306 0x28c26680c688eb 0x61455781ef060e 0x29a4045840b00c6) (w 0x167c6268d3308e2 0xf6450481510b3a 0x31e6188c4c80c7 0xd320f7c4271435)) (q (w 0xc1e349850512ba 0x137c0068ca7029d 0x9f419481fe829f 0x2f7c17b44718346) (w 0x11de25a8cd285ef 0x17c2bc81a3124e 0x12561e58cde88f7 0x126e092821f0691)))) (q (q (q (w 0x127e4c889d3094d 0x129e09889bb0eb5 0x3132063c4df018d 0x94a254c05900ba) (w 0x54c3a7835f05b6 0x4144ff42db8656 0xd844df827c895b 0x90414e44af86b6)) (q (w 0x24dc3de832906b6 0x11e623f84788963 0x21fa166c66b0599 0x345225ac6f90f9e) (w 0x7cc233873d0b26 0x225421a84b99816 0xffa25fc2d311a6 0x7cc60587750b26))) (q (q (w 0x234c44a82d3086a 0x8e4630891e899b 0x289c130845d04ca 0x1d4c3be820900fa) (w 0x7cc266889511a6 0x12fc16984351816 0x17f455e887f0082 0xc5a104c4b511ae)) (q (w 0xc5e10488d10b26 0x24400f814919b5 0x2af443f44bf8116 0x34b2268c041099b) (w 0x10c2270c8d11a9a 0x13444818519173a 0x164c5918a1117ce 0x1eaa18bc209062e)))))) (q (q (q (q (q (w 0xa7c19587450186 0x51c0a28d9506be 0x138412883170272 0x2844591887f0772) (w 0x22542c98a23150a 0x1aac35a88d3105a 0x21fa061c20911a2 0x33e402641458812)) (q (w 0x5cc1a688b30d2e 0x82625a88d70646 0x4a409081d91165 0x24c14d41d981d2) (w 0x243c3e188d1085a 0xba416482c305de 0x235c0f288cf07ce 0x7641048385096a))) (q (q (w 0xefc6d883bf011a 0x10b413e4209811a 0x327c258429b8492 0x9f410e8223048e) (w 0x243c46784290926 0x1f0c049829b11a2 0xba416482c305de 0xb0e1ca888d105a)) (q (w 0x2232164c605130d 0x8241ca82c305d6 0x236425a88d710fe 0x30c64642098186) (w 0x3502104c20905df 0x161c53b4317871a 0x12ac5fe434d8dd2 0x2a7c55d88f507a2)))) (q (q (q (w 0xf9e10480c311a6 0x2342268c2490bd9 0x1a2419183e701a6 0x34e06188d90d4e) (w 0x2aec1f381e5119d 0x92412388d114d2 0x22cc35380d306c2 0xa7c25a88d7009a)) (q (w 0x20b406188d90962 0x193c1248b3481a7 0x51c15243e7885a 0xc6468c83390676) (w 0xd6c1b083950772 0x236435381591522 0xbbc43f804d0186 0xa9609c84b511ae))) (q (q (w 0xa9411a8a5901a5 0x4e41f388d1086a 0x2342069c0c311b2 0x61e11a8249030e) (w 0x1d5c145826b16a1 0x1934557879d053e 0x190c26c84ab069a 0x10d451a8a8714ee)) (q (w 0x175c04882a6854b 0x193c14d83e718f6 0x61c15288d1085a 0x234c416889501a6) (w 0x1a9c177887f0412 0x2342069c0c311b2 0xa9612481878bfa 0x17d415284bf04f9))))) (q (q (q (q (w 0x12d446b86a701a6 0x233a069c0c311b2 0x29fc432427d8da6 0x7c2f4899908da) (w 0x12c412482470292 0x236425a88d7105a 0xba4177887f0186 0x23643538782854b)) (q (w 0x7fc18982a50186 0x34e0698309105a 0x2a1c47a81bb1c4d 0x18fc4cb89a28377) (w 0x93c1288b8f0f0a 0x20b40dd88d10da6 0x1a9c177887f0a1a 0x2342128c0c311b2))) (q (q (w 0xe5412842a58376 0x3472128c2ef10fe 0x289c18e84190c6e 0x198443c81ed089a) (w 0x234c44a86050416 0xbbc43f83950412 0x252a0f6c4b511ae 0xbf414f82f10f7a)) (q (w 0x12cc51383190912 0xa9e3538395140a 0x80c152cb8f0549 0x23644168633054e) (w 0x21fc1ca82090186 0x34c467860905de 0xa92153c4b511ae 0x80c1288aaf0c7e)))) (q (q (w 0x7b446782a710de 0xe5406980c311b2 0x7b645982ef10fe 0x18245fd843b1b91) (w 0x2e3c3b8876511a2 0x233c31984890f32 0x304c368881d0406 0x13645028b9d0cc2)) (w 0x7b433786670cd6 0x34c46988951166 0x235c177887f072a 0x1ed896a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548888),(2,8560081975006121230376),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,9798992004),(18,7932757550916841414709),(19,84122438516868),(23,139649050722388),(25,15089819494550180372486),(26,968365190423847046),(27,557137400099488484621611376668),(28,972895727750684807),(29,97926828761958441661038596),(30,1031441972680376372),(31,35736879603729),(32,12953264180),(33,9372063008604333727829),(35,95043827631324189813554128524101309984235792097460268),(36,1035946126090641542),(37,257515709196742786362407821330),(38,66527433515093),(43,7674638256168252833927),(47,2040039),(48,1639361395613409321),(49,42374132393069119286901998388406394920),(50,140200685658164),(51,1107994922492248199),(52,1148544353179172897),(53,1148548762098712766),(55,9076811514592278274198),(57,3837138962656105013255),(60,1013431426018943109),(63,22541666271249),(67,9002997515050206601364),(69,84121834545192),(70,4362502177),(71,77078024056502702527217816),(72,84121834528808),(73,84122371432488),(74,648593671881523241),(75,69823768085969034895949849),(76,17614380564832752256909524117227716612),(77,7248248883),(78,8301741978034516303912),(82,1013422626637553797),(83,4462617919213631675222523984871477),(84,59377990410260),(87,549505681905721421),(89,1013427027301343385),(91,8275485593014081778220100504617026),(92,544992185599828009),(94,66527232172061),(95,544961945942671367),(96,9150598493086072537208),(97,123155571007575),(98,8449478071757395116084),(99,74357424381469331945603206),(102,972894628239057043),(105,123155570679848),(106,105013561991192),(108,123703179010133),(109,954848893110493205),(110,8191327264454321799220),(111,15504023604),(112,544751652071309446774061629493),(113,1031430430359044148),(114,1842030526073380910),(115,7748474770410060284051),(120,262463238002871227762017017881),(122,8301827553025110147208),(124,46733270949913),(128,468429890140741637),(129,1044961022799355956),(130,16712015912),(132,68010194893609951653208116),(133,25388475337673277540712452),(134,9003024534995280830617),(138,84122639949876),(140,86321663205428),(141,9003024536647970824339),(142,117107988783156),(144,86321931657268),(146,84122639835188),(148,117108257234996),(149,86321663090740),(151,117108525670452),(152,117107988668468),(153,631417127851142930942585896984),(154,80273342496821),(155,4685941398223551012872),(158,1040421683607961640),(162,8265006105976168267829),(165,9150553418602596302968),(167,7969961830873352577159),(171,7932847633355085234216),(174,32946955209644890424516645),(175,106115691282594),(181,7969700589106730508421),(184,986374640124461203),(185,117110606078004),(195,126458870571113),(199,1121522215726293032),(200,66527634972742),(201,1098968479300739124),(204,69821203193877),(206,418870503634346005),(208,17613609744132201508398340241426006020),(209,118209446723737),(210,35738288988177),(212,123616502338688522714783762),(215,292758717542432797),(217,69823149383703),(218,20937795360220643530174656214970081284),(220,10884056434532395089986),(221,463918595878428732),(222,8523210791),(223,4685828813179796537361),(227,262471398990117985392750043161),(232,262474421894980842871523950596),(233,73752924452052736723288116),(235,35735805804561),(236,1008890439170449460),(242,125904013918248),(245,119687567144357779625836585),(246,1008890435009675317),(247,73752924578173869939130501),(248,38387158331941711203450884),(249,69825968316486),(250,463926292661051417),(251,15033417792),(252,68008054787536537946587164),(253,2150192940042986813777729930002440),(254,91819019894824),(255,102266460979240),(256,8523053361275547402280),(259,65289853238753650522161189),(260,123155570679855),(264,69826371108911),(265,125906698272808),(266,10773348923201055662084),(267,10773348927599370608644),(268,95118829191208),(269,95118829854760),(270,125905692565544),(271,90718635196456),(272,125905154768936),(273,125905155432488),(274,9076897068137361604660),(275,125905692565556),(276,125905155432500),(277,135800760025172),(278,148380394030805228115620728096892842737670),(279,8523710524),(280,2150145887743429896153079233118233),(281,1026915284114505781),(283,3837386676580475330592),(286,32038674249289998237229062),(287,1324114368627269638),(288,11745419304),(289,96218475716648),(290,1044926384022028328),(291,11208286248),(292,15503515688),(293,631418941240124573711430221865),(294,69826236555293),(297,1035923583015108649),(298,20937592538597162213959809439333818386),(299,8302007694811181654068),(300,468430992672677956),(303,9408807846080628858932),(307,1121530463204860057),(308,1121518367436087502),(309,57180846399558),(310,30830043577577798159613956),(311,9076847507100983697448),(312,707149264204210309),(313,32039855016569794759639046),(314,792724804889280552),(315,1044931881714614312),(316,80273342496853),(317,4095636603756207259692),(318,1148544913606230116),(319,123155503390753),(322,97318524338216),(323,141574413634797215190730060339569183752196),(324,1040455223410811033),(325,1769972931565568044),(327,950343644082241588),(328,31435871780660139377500169),(329,68008054787536537946890268),(330,105565801275445),(331,35738289143825),(332,1008892088639037473),(333,127005405282344),(334,102266259734690),(336,35737685041184),(340,1416263396014633620491028641535852749705822252),(342,67626139557933),(344,2150183033198864486649485104529412),(345,116005389656089),(346,123160135065756),(347,702645114753835061),(348,314473646126955815360006520848),(350,127008022872199),(351,64382863906313925882445969),(352,71333560125763489279221905),(353,631417125526691017280056582184),(355,468430992873914404),(356,4464566958540355608614),(357,468430990793498671),(358,69825901387863),(360,17614380562364126877121245139383631888),(361,69825901289551),(362,1031430429486719028),(363,262472003526792244406432153644),(364,8301994206003068969000),(365,9076834030386760695849),(366,9076667373562323288116),(367,17047232638),(368,17614380567315887108058750832987373634),(369,468418346275250181),(370,16040190086),(371,2150170653798176453410861072367660),(374,8117540287059971874949),(375,123158255575127),(377,1044962121573064870),(379,972894628239057032),(381,106114751782952),(382,4021840609816753848364),(383,11879702568),(384,8449599695888791535749),(385,9002812832822210338877),(386,604179119931864728865178542116),(387,65289853518019163918909492),(388,11879686184),(391,69823350702109),(392,12953460776),(393,11879456808),(395,3959857172),(399,9187478468785342161058),(400,14647097636781151133702),(401,1466420),(402,12550823988),(403,12013690932),(406,109408386842632),(407,4464566976134622248968),(408,123155571204228),(409,8486529217771300364329),(417,69218973125734253294821436),(418,9150287688078209990676),(419,7969714099905344077864),(420,103365100077108),(421,1098981675118133300),(423,1098976176620339252),(424,33551455035463848864268334),(425,135252682129460),(427,32946918338680239438708780),(428,6376087612),(429,12752044182),(433,75323526398020),(436,38387305941911552959955004),(437,382843905840209973),(438,88859885128367218314510359),(439,59379802447925),(440,3837215526049129201689),(442,864796144500572213),(443,35738087759892),(444,1130499174854459444),(446,544974042382540825),(447,572014334193311791),(448,8117549285463603519621),(449,463926291654320166),(452,2150098845719558013830939430526982),(455,12953255960),(459,125358352932996),(462,119989724978938122053525545),(465,722987208302000453386596843557),(466,69823350931503),(467,1108003717578432564),(468,869298643609600157),(469,9002853371271070253108),(470,106115557072948),(471,106115556941876),(473,103915459944500),(474,10201530392),(484,1677901841),(485,136904835899432),(487,88519209394236),(488,118780872937270045722378280),(496,7969961801733878521988),(502,1121531562515169320),(503,6420205617060791918644),(504,972869339471618183),(506,4381522934052627903213456376086673),(507,743151120033816661),(509,7969961801733878522006),(510,8560320621249506484249),(511,218259367059460),(514,5152252032179510928849073786224787),(515,1035946675980976281),(516,572013232198787125),(517,118210251776040),(520,7969714099905612619816),(521,8523489359),(525,68010010412646866776227865),(526,69825968332808),(527,68010268680586249578455185),(528,4464575992126815543303),(529,17114005528),(530,9372053992060841263156),(532,15638241320),(533,66498890031626630177390724),(534,15638257704),(536,4095636590562067726380),(539,9371909829038304469017),(542,468429893160804397),(543,12027736550504854511622),(545,17114595392),(547,7084301905715446415400),(548,29139474259987),(549,9076829513043640238132),(550,3837314625581896466439),(551,10268893316),(552,9076829514693512183860),(554,468430990658830343),(555,1117010363855863873),(556,14905446628856040955950),(559,83015074258952),(563,15053020595190753755202),(565,65289853117156460314665001),(566,959350842195345448),(567,55531914207237),(568,70125630385286796094275624),(570,7969952790685863157800),(571,126458804101287),(572,32039854998555396250550288),(573,75264192533156598463742105),(576,1044962122311327879),(578,8187912261),(579,7932820611758059298951),(581,9150598488138068787264),(582,59380540940373),(583,869298643609600052),(584,262463238002871234359690788889),(585,1044931881580167208),(586,136904567357480),(587,1044941227563221032),(588,1787965337627713545),(589,846760851511083048),(590,117656200593472),(591,4990007617582904127561302560243832),(592,15053115179580162408514),(593,17281667831034415822194456043303616518),(594,172881555277462343628405728030493577166892),(595,1121514519010517044),(596,9076770979996406718599),(598,1121531561440911400),(599,74357497943238153396617256),(600,1148512473852330024),(602,16711942231),(603,1013431976379170969),(604,2576128494387962375575175470530600),(606,1787965337627672585),(608,55530504822801),(614,123158188253271),(616,9076870068535266394152),(622,14757823148216879308818),(628,35738289135648),(641,990910679573102740),(645,15089819494548301324294),(647,4058752127208572772435),(650,35738289086481),(651,67625804152854),(653,65289853040595266313822249),(656,69825901084719),(659,495453140528439366),(667,140203236147375),(669,9408969986661927780404),(680,8523726871),(682,423388948615282714),(684,139654822863034),(686,127008962699471),(688,8523669551),(694,468396903785209861),(697,262471399174598936929398964252),(708,69827176177709),(725,117108995465268),(729,1013431426018943123),(731,15436906723),(739,968378385436033159),(740,139653010940109),(741,9150287705672744869909),(744,1062977070777794724),(747,1071984270166614182),(749,4501505510174121058354),(752,1035911485299957784),(753,14499438108649850052614),(756,123154966519841),(760,1121517267924459716),(768,463918594938707993),(775,16712114228),(778,56823350899569048402034740),(784,1338760365869130634451910846971913),(787,107),(788,76775866208402214294438038),(790,468418346275381273),(791,59379735519302),(800,572014334059495469),(805,1648378493358686254),(806,1648386740299874350),(809,1117027413064843317),(816,454896551270432809),(832,4021858611570007154696),(840,67073766473773),(841,16443416628),(843,16443547700),(844,134153036398644),(859,68010194893611054184792209),(860,69219305198682468769243342),(863,851275997957562420),(865,6174498869),(866,3837377677627557847081),(873,140203236565158),(876,50583239565331),(882,16846110911),(896,1751936540138848260),(897,69823350931481),(898,468430991934496847),(899,1787965337157812228),(900,2576128490760520793405639545397268),(902,1823994134176776196),(903,1842008532686258180),(907,1008892638462648454),(909,3252501),(911,3318037),(913,3318043),(915,9371959417022582866041),(916,118478567708927282362253318),(919,3252517),(920,9150287691928849522753),(922,3350821),(924,3252519),(926,3350823),(927,1787960941393371154),(928,1144050652847726657),(929,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,1176501089039917271056484411686916),(935,14429765779),(941,136900204724276),(946,3318085),(950,3837377666631099293704),(952,14942340130748496445506),(954,14610298737421724516418),(955,8523472967),(956,1121517267924459668),(957,3318097),(962,140203236565190),(971,302090316577803481804960055340),(976,963850593599782998),(980,684627416702812184),(981,123155101302916),(984,1013398437112578076),(985,46733270949908),(989,67076987822125),(990,140200551743650),(1000,1013428127953821748),(1004,105016045478050),(1005,12751806599),(1012,3837161480654375944197),(1016,1044962118283944007),(1020,801732003204415590),(1021,1098981675117879348),(1028,468430992672546863),(1031,8486515701484524347494),(1034,117110941655092),(1035,5704802357),(1037,8120721449),(1038,13429779179795036676140),(1041,631424986976139899957829845014),(1043,134704470204557),(1045,69219305180665321144688788),(1049,689132665597231156),(1051,990910129816936500),(1053,864775251229179968),(1054,8117535783463230349364),(1056,544992186539229222),(1057,8449599695888791928980),(1058,490925348289355796),(1068,7248240693),(1071,69822545502228),(1072,7121235933955757949020),(1076,29138736037893),(1079,59377990410276),(1084,3837377668281373466665),(1091,468430992672366599),(1095,2150098844208105591415719610859524),(1101,1117012568181407864),(1106,1116976830361927800),(1109,1116972980930379896),(1111,136354542370936),(1117,116561924366473),(1135,454892702644117512),(1142,14647106646730057334788),(1144,14905541226988472623148),(1147,8523595838),(1150,6778691661),(1152,66498963579883003948712076),(1154,8301994186211859808392),(1155,8523579452),(1157,67074571878445),(1158,468429892758446116),(1160,135251876823103),(1162,1035953273654157417),(1163,46733271146501),(1167,262470492037476332793191841836),(1170,117110606028852),(1173,140200484683926),(1174,5608481308422950846488),(1175,3837377684772436910085),(1176,105007722922016),(1178,69823350931504),(1182,69824827367449),(1184,140200685781044),(1187,88521223381056),(1188,4095636594410358423596),(1192,56630687997977),(1193,270245117720600596),(1195,118208641286196),(1197,490938544308133925),(1199,1098976177224319028),(1201,7969714102104837128325),(1202,4685932398172464201781),(1205,69823350833184),(1207,2150190453584585897409895756611588),(1209,73751559406502079957729332),(1211,16643981376),(1212,74962403673974731160092724),(1213,311992023466418580665611681858),(1214,463926291520200745),(1215,468429892288651341),(1217,73752444791660927054290996),(1220,1008892088639201301),(1221,1031422181135917108),(1222,124805576818740),(1223,69825162911797),(1224,9076694398458353827972),(1225,1026926273861558336),(1227,1148555905367113890),(1228,35737685065760),(1229,76775349870719781284741294),(1230,83015275585544),(1232,454892702174330905),(1233,77078245480472634096861318),(1236,544991085953859592),(1237,14942245541958624911366),(1240,1026939476591665204),(1241,7859114711802325475380),(1242,16711860310),(1244,468400752277372953),(1246,9150287688078344232980),(1248,136902083592256),(1252,604183655986736918782690312340),(1254,9150287688079283757138),(1255,6174695484),(1256,50583239688252),(1260,968358592548855860),(1261,262463238002884740209696759812),(1262,69825297104947),(1263,47833118089236),(1264,81915763957782),(1266,32038969482772366670110724),(1267,959348643239198744),(1268,1031422181739896884),(1269,238713322386694149),(1270,62870636653085369849487502),(1271,454914143926263849),(1272,50581561843732),(1273,74354472222288771794862100),(1274,136904768676053),(1275,9224480056518695886995),(1276,1040437078246555688),(1278,77078171616901607065583668),(1280,722988418740655753939327975428),(1281,382841706011574301),(1282,35737685082148),(1283,136354542321728),(1284,122060220833945),(1285,1787965337627713540),(1286,1751958533525987372),(1287,864776894657568821),(1288,8523595823),(1291,959364588171894836),(1292,17047691390),(1294,35737349365785),(1295,2039934),(1296,17614137148688570892724093505833017390),(1298,16711942208),(1299,3959857188),(1300,9408965508355497230498),(1302,9372054009103271493684),(1303,13825794191),(1304,2039872),(1305,84122774044758),(1306,4058752127208035762198),(1308,139650863194285),(1309,262471398990104467996261335084),(1310,66497856833787026402869393),(1311,968378385436033177),(1314,9002984002601855647813),(1316,118761685827731),(1317,468429892288282644),(1318,1117010915222388856),(1321,7969961801733610037300),(1323,314470321470415540720478142508),(1325,4362461201),(1326,69823350931488),(1328,2211045120615058287353740191547438),(1329,544991086423744564),(1333,7859209280796557885492),(1334,972865490711134341),(1336,1108012517295775942),(1339,56631157776406),(1340,140200686010534),(1341,9076811516241478590614),(1343,125904350126132),(1346,8523538494),(1347,56630687973398),(1348,4990042280206309504203040901742740),(1349,73752739826970616352522292),(1352,140198873841716),(1356,46731190542358),(1360,1144019871287713966),(1363,9408839394920943370390),(1364,70126146529278156947759125),(1367,17114325164),(1368,5756068781163868618805),(1369,69824693149725),(1370,1639370194458083389),(1373,56631627538470),(1374,8523538497),(1375,9408965511654300860468),(1377,1031441424602669108),(1378,123705259704344),(1380,544991085953712157),(1381,8523726910),(1384,14362001472),(1385,69825901289497),(1386,292763116058705949),(1387,9150269677530339876917),(1389,69823350874141),(1390,65289927223913072338960408),(1391,32039965697035886888763408),(1392,14942340133497879494722),(1393,1144039658134085701),(1394,454910296977645593),(1395,14362878038),(1396,38387195144353520189653036),(1399,10201579544),(1400,4685941398223551012902),(1401,123709420404822),(1402,14362280022),(1404,69823350874137),(1408,454914145603788825),(1410,382843355748802580),(1411,2150145887743429963707073643675673),(1412,14647097636780345860113),(1413,463926292661051433),(1415,57181383041069),(1416,136904567349401),(1417,1035933475532513344),(1418,46731391868947),(1419,207993875794555023565875363844),(1420,2150158272886810824061258194821145),(1424,51682885550105),(1425,8523595835),(1426,14647097636780345917465),(1427,1144032512986611838),(1428,876604),(1429,15302434957),(1430,66526292647977),(1432,106113677860892),(1433,69827176046639),(1434,1071984270166507670),(1437,495453140528414807),(1438,32038895664264827462058000),(1439,486445391383175204),(1440,3837242549296160636935),(1441,22542136057876),(1443,57181383336013),(1444,127006345150630),(1447,5704917069),(1448,6174548027),(1453,382828510462550021),(1455,2150145887743171632728848044654617),(1456,5704687645),(1457,2576168108166656024956687278940204),(1458,468430992873545735),(1462,69823350923296),(1463,207993875794555024665588318212),(1464,21103644578973282912289126157457293337),(1466,1783483730917580844),(1467,4362559520),(1469,468400752277233669),(1472,468400752277356569),(1476,14966317118),(1479,1062976521022120100),(1480,105016044560416),(1481,47834460635158),(1482,32040297616812779986280454),(1484,69826370846779),(1486,29140413947945),(1487,3837386660635610390535),(1489,1010191112280821755587106193452),(1490,544979540074897433),(1491,6107603004),(1493,14905446628855839596585),(1494,127558852821167),(1502,136352394887288),(1503,468429891281559557),(1504,116004651442244),(1505,103908211408928),(1507,56630687506451),(1511,6107619353),(1513,427876601364160520),(1516,4990022472863264538348699038982152),(1523,8523726942),(1524,66498484090639526938181777),(1526,35737148137504),(1527,3837386693622905561120),(1528,57181383442509),(1529,6778740821),(1538,1116976278525190177),(1540,116004651442196),(1541,69825901322327),(1545,67077457584181),(1547,614083547383473059176660385912),(1552,14832099388),(1576,91816133959767),(1579,67075914219597),(1580,468429893161099300),(1581,35738154770449),(1583,722988418703555085364703068164),(1588,1581123),(1592,9187469459386929922181),(1597,1148545463832068262),(1602,9371981942711529709673),(1603,5839020054),(1604,126459139006569),(1610,69823350833177),(1613,544758906216522944908151144581),(1614,9076770979996205965462),(1616,9002984002601856114836),(1617,292768063391268881),(1619,972895727280791687),(1626,8486367034859676237849),(1631,8302007728900203028615),(1632,6979870728),(1634,8523374642),(1635,67076383744045),(1637,7563957791726800871560),(1640,69824827506713),(1645,135251071516819),(1649,8302007697010741919892),(1650,968378385436033174),(1651,1013431976379072665),(1652,50581092057133),(1653,83021651435585),(1658,56630687997974),(1659,69826371051545),(1660,125359358943337),(1662,2576128491667288936085707345477676),(1663,544991085618315332),(1665,105007723020320),(1666,47833118089224),(1668,35738288914461),(1669,990910679572848773),(1674,10847153946333620658216),(1675,35738289086493),(1676,4362584093),(1677,1144037465621504206),(1680,9371959419221404950654),(1681,727940178934488086356751859717),(1691,122060287959187),(1695,69824827506767),(1699,8523143429417253658646),(1701,292763115857379348),(1703,1031444175731146949),(1704,391850002898657289),(1708,47833118220313),(1712,2150190453584401461496005454520324),(1713,1012666085185398941849200246788),(1715,5903665252851260653701),(1720,382835107062530056),(1722,972895727750684808),(1723,8523710556),(1726,127006345150503),(1729,83020040822866),(1735,68916446482411162749247630),(1736,136904567349461),(1737,1008892086961315893),(1738,1040437628338716822),(1740,88859885123832280323784710),(1741,8302030241949530955840),(1746,12885778485),(1750,22541934731284),(1752,292768063793995808),(1753,7248289851),(1754,571992889958408224),(1757,1107991623152009366),(1760,2150192936718957399751202279915528),(1764,97926828761958442332684358),(1766,15089733919008555704326),(1767,292763115857453076),(1768,1148522370530853014),(1769,140200551743552),(1770,14610298739071461736514),(1771,11990775497364351410180),(1774,9076653866060902113415),(1776,468412845562855429),(1777,554003234286264407),(1778,47830702170120),(1779,571992890830880815),(1783,47831507509273),(1787,609136020865042665324292497545),(1789,2150165698411241641351949769031684),(1793,105562780213273),(1797,968382232652865668),(1801,4990022472863264538348699643019289),(1805,118207835963539),(1807,7896071221203576725568),(1808,16711843924),(1812,51133398310982),(1816,269902968529932455462302138396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94610283350f2d 0x93c14f89971451 0x1b1c1288a2705fa 0xb5a127c8d1105a) (w 0x93c4378db3040a 0x10bc2b585130b0e 0x193c369878513a2 0x17fc46788d11552)) (q (w 0x13426985f50c0a 0x234c44a839503da 0x34c10480c311b2 0x12d446b82ef10fe) (w 0x233c06f88d083db 0x34c127c6050bfe 0x892128c4b511ae 0x23643538a7f0662))) (q (q (w 0x1a4c07482ef0186 0x235c128804d1166 0x29da152c1ed096a 0x2cfc178863505ae) (w 0xc0c101813907d6 0xc8c2d5822516ee 0x234c44a86a7011a 0x21fc10480c311b2)) (q (w 0x134459869305de 0xa9e46784b511ae 0x7b412880e901a6 0xcb42f94331854a) (w 0x8c11a85c50b5e 0x8e106856d0056 0x208c38f84db021d 0xfac3de83791756)))) (q (q (q (w 0xc0c4af85370272 0x2341918a8b16ee 0x2344351864f0046 0x1a4c15288cf0662) (w 0x7b4128804d1166 0x564469882d01d2 0x21fc06980c311b2 0x8e25a88d705de)) (q (w 0xde44118305139d 0xa9c468864f0a6e 0x1ef43d58229119e 0x80c09c814d0292) (w 0x16ac112830312be 0x236441686a70646 0x21fc0ec80d30186 0x134459869305de))) (q (q (w 0x43e25a88d704a2 0x82c0a6c48905f9 0x373c05489f1062e 0x8c08783950682) (w 0xbbc43f820901a6 0x34e55988008047 0x9da087c4af0489 0x14820ecc35d0fb2)) (q (w 0x2f1c25e41ed8782 0x2f9c40482e68413 0x16c452b86dd0a4e 0x83c2e142298d6a) (w 0x90416e420f8c6e 0x124a128c3ad091e 0x90c02d829d0432 0xa9610c82768487))))) (q (q (q (q (w 0xa9e52484771a6d 0x2440bd8157003e 0x8842e8417b8116 0x1c140da42dd8852) (w 0xa445f88bbf08ba 0x6d62d885fd086a 0xa466a7863d05b9 0x4c00e80190269)) (q (w 0x90e121827685bb 0x7400c8013003d 0x33416c83468027 0x9d200cc53903d2) (w 0x24409a401d8fb6 0x336195808b8116 0xb660a481150449 0xb9e1918983068d))) (q (q (w 0x894548812503f9 0xd3a092c6a705b2 0x5544ab41fd843e 0x387c43d42ef848e) (w 0xcb601188c0860b 0x6a607984f10351 0xb640b6816905cd 0x1a9c34b81e5024a)) (q (w 0x124c048801e824b 0xfbc1d582ff0486 0x1a5c0c984290242 0x10f41f5416d8442) (w 0x1c405580548487 0xc844678b650872 0x124c3e18b750852 0xcec045821b04e2)))) (q (q (q (w 0xc641958235004a 0xee4495835b0816 0xc2414f88d3112a 0x9641681510962) (w 0x223a02ac0930bd1 0x5f40748717008a 0x941f281c300aa 0xb0c0a884b1053e)) (q (w 0x230441688d3112a 0xe5448b85fd009a 0x9643f8b611002 0x86456483ef1001) (w 0x49412f83a7119e 0x230401286a5105a 0x9646885fd009a 0x7d4467842907f9))) (q (q (w 0x1afc400405590fe 0xe140ec87b30482 0x794110821301d2 0x1c6191882d0852) (w 0x12345f7825914c1 0x105447e8bf30b62 0x2345bb8071119e 0x230435288d3112a)) (q (w 0x15445985fd009a 0x234443f80250fc2 0x8f2012c6f11166 0x16444bd4055859e) (w 0x22c6b340718b16 0x92055c151026a 0xbf405440258de6 0xe6c07c40a9862e)))))) (q (q (q (q (q (w 0x4400b8278824b 0x1f6413a41358036 0x4d441241f586aa 0x17bc22282e4826b) (w 0x1f8210dca2f0bda 0x9243694259865a 0x175c0d14279804a 0x147467242c38492)) (q (w 0x31ec2f685d700d6 0x1a8c12482c301aa 0x1ae012842d0c9e 0x9e4329808f09a1) (w 0x1a8c357806b02b2 0x1ae012842d0c9e 0xf4c04581ff0535 0x175c59a8b490292))) (q (q (w 0x23e327842d0492 0x2304026827919f1 0x1a62035c6f100d6 0x80433b821f03b2) (w 0x9243a782ef0bda 0x1b5c327842d0646 0x1ac01286a3026a 0x13406f8cf883b3)) (q (w 0x1ac01281d91182 0x1ae37888b30de2 0xf4c3de81ff0549 0x10b419182491692) (w 0x80611d80be83b3 0x2b52118c27f0461 0x76c5f442798392 0xb0e190888e854b)))) (q (q (q (w 0x1b6438386c30e85 0x24c449542e5902e 0xb9e191808d02a2 0x74e34b83b303a5) (w 0xbfe1df82c316e9 0x97418c8235147d 0x9f2198c205173a 0x1dc05f88df046a)) (q (w 0xcc417f820111a2 0x245c1f5881704fe 0x189c1ca806b0772 0x266205fc06b0c12) (w 0x2fe05f8259039a 0xfac3f083990461 0x234469889505ce 0x2fc127804d1182))) (q (q (w 0x5441a940bf80d6 0x2fe05f84428403 0x1b44367856b05f9 0x2fe37880be8463) (w 0xfa41f183950119 0x2fe379887f017e 0x9f636882ab0d99 0x1f8a05fc6f1017d)) (q (w 0x10cc22d42ab8082 0x289c244835704b6 0xbc46d98b5106d6 0xb9e1ca8ba7102e) (w 0x8c41618665110d 0xbc417582e70e86 0xb0e1ca8917102e 0x2342173c56b0151))))) (q (q (q (q (w 0x2fc31385b90586 0x2ddc5af42c380d6 0x112c198c7e105ff 0xbc444a86a5009a) (w 0x1a405f806b05d6 0x20041c282c0866b 0x34241f2863f044e 0x1a419a83b90f7a)) (q (w 0x4d417a82c30f86 0x189c05f82e900d6 0x13c41a042278886 0xe54199820b13de) (w 0x80419842c1919e 0x225417882eb0d4a 0xb0e03480bf00d6 0x76c548848704a5))) (q (q (w 0xbfc3f081510242 0xee41ea8d091002 0x1f0c16080690586 0xbd417582f1112a) (w 0x89c31380bf00d6 0x182402688c10886 0xaac440406980d6 0x96c03b81a0844f)) (q (w 0x6860798aa908b6 0x245c0d082e713e1 0x1e1406f842f072a 0x234c44a85b90c16) (w 0x1b5c0fb82f105d6 0x76c35f8a3c8343 0xcc41d3825f0242 0x4d42b1856f1002)))) (q (q (q (w 0xbac46988950d46 0x23417a87c305e2 0x2fc0d088cf0d8a 0x1a436b81f700d6) (w 0xcba09ac04d1182 0x24345f98a2104b6 0x4d447e82eb082a 0x225405f81a1119e)) (q (w 0x1a436b81f711a6 0x1bc4035860900d6 0x2a9a034c6f11166 0x1ae2178453133a) (w 0x372205fc0810c41 0x116444741358eca 0x4fc09d807b0e1a 0x4ee6a5816102ce))) (q (q (w 0x2f645b7806b1bc1 0x1a94276816502ce 0x7a0d0c06909be 0x4600d8011002e) (w 0x9d200bc2230925 0xc0200dc2e900da 0xd5c42c412d825a 0x2fc0b241f78506)) (q (w 0xa8407d80ed13b6 0x26641f282c50276 0x1f8413f813b872a 0x2824379889510fe) (w 0x14a2129c62700d2 0x1a4c26f822514d6 0x4c40fe425b8022 0xbbc12d8153003e))))))) (q (q (q (q (q (q (w 0x94c37986930646 0x7f637886a500d2 0x12420f7c69503dd 0x1f8444a88d304fe) (w 0x1bcc43f83951412 0x36ca129c06903fa 0x98438f8bab12b6 0x13c088837d1372)) (q (w 0x684068806b0002 0x2345a18e1302ca 0x1a94400881510fe 0x225446984df09da) (w 0x28243f08085049e 0x1ae0fe825300d2 0x234078c39b01e1 0x28243f0889511a6))) (q (q (w 0x1ac0fe825300d2 0x21fc22f89408343 0x1f84042806b0342 0x7f412980691412) (w 0x49c013406b8de2 0x49e6a78842804f 0x1f84297813300c5 0x1a427686a50a1a)) (q (w 0x4ea031c06b0b36 0x21fc031813b839a 0x189c035859b112a 0x4a465040638de6) (w 0x68634984df0a5e 0x7642db86e3157d 0x167400984df0522 0x18c349806b0b3e)))) (q (q (q (w 0xafa031c01100d2 0x22020fec12f075e 0x1a54650424f8a36 0x146c05488cf01d2) (w 0xf941f583bf05e2 0x11f426f887f072a 0x167400981a10a5e 0x18c30480690b3e)) (q (w 0x20020d0c06b0b36 0x21fc0d081c90266 0x14343f0852f0de6 0x1ac2cd806909da) (w 0x49c04c88ce8267 0x3dc07688010b02 0x2d0c0b289eb01d2 0x167c2ce801300d2))) (q (q (w 0x4cc042889511a6 0x1ac2cd80630c12 0x2640e684428133 0x266035859b0266) (w 0xbac58782c71729 0x2dec2b68029119e 0x20f458b8127081a 0x4c27681970b02)) (q (w 0x686074889511a6 0x2ddc0d080f11001 0x34409f894110fe 0x1a45a181650272) (w 0x2254469859d0b3e 0x18c3048133010a 0x18e04c806b0b36 0x21fc40081fd0f85))))) (q (q (q (q (w 0x70c0e681c50396 0x1a4099809900c6 0x167c2ce80130b36 0xe54507406380d6) (w 0x2661248c7a80d7 0x74206bc0d70319 0x1d3c04541338872 0x636216824908e2)) (q (w 0x8ca0d0c15102f9 0xcac05541d18852 0x2ae356840b06be 0x247a0fec2731781) (w 0x982108ca570422 0x14a2129c0770476 0x7f6217843903fa 0x63206bc0d70381))) (q (q (w 0xadc063418d8022 0x14d41fd40c79562 0x31c406341c182a2 0x17c26f852d0ef2) (w 0x1c0c3f040c78d3e 0x1bac46c425b872a 0xa0e1ca893484bf 0xb6a002c2230009)) (q (w 0xa4634f805f002a 0x316a12dc25b04bd 0x7040ed87c3072a 0x19e433d847a8383) (w 0x704082853504ce 0x132c00941c184b6 0x1bdc0e0425b898e 0x31e0638e208383)))) (q (q (q (w 0x97e37b856f1001 0x31e0e08563018e 0x23444be8d91119d 0x12b2133c40d00be) (w 0x22cc2f882670d3e 0x704063825f0dee 0x22bc56b80c78ac6 0x1f220e0c0c711ae)) (q (w 0xba4141425f852e 0x99c02b8c1684cf 0xf0c0a5825f0142 0x30447980a50992) (w 0x14cc0ef83950b36 0x226c27284b6814b 0x2942d684c50992 0x235c0e0853303be))) (q (q (w 0x1042052c0c70ac6 0x2b6c40540c183ce 0x235c45780c7014a 0x31e51280a5818e) (w 0x235a0a5c39f12a5 0x1bcc44440c7818e 0x165c2cc86b88383 0x99e20b82e284bf)) (q (w 0x29444486fd018d 0x98a052c0c70dee 0x103c1ab40c7967a 0x13d427c86cd09aa) (w 0xa5e008829c8507 0x123a14ec0110d7d 0x441d442ab8022 0xafe00889b2856f)))))) (q (q (q (q (q (w 0x36520afc01102bd 0x4470542c18022 0x38e00880e28587 0xc7a163c0110fb1) (w 0x444c842e38022 0xbfe00883f485cf 0x312086c0110219 0x4422840c58022)) (q (w 0xa4e0088292863f 0x4220fcc01103f1 0x440b641098022 0x23e008808e82db) (w 0x127a01bc011006d 0x440fa43318022 0x7fe00881fe83eb 0x12c2128c01104a1))) (q (q (w 0x440ec43338022 0x1bc448388f28023 0x25dc1ca88d7014a 0xcd608b808a83b3) (w 0xd1e18c891113b9 0x6140c081130115 0x2a2427382fe8227 0xd562998cbe869b)) (q (w 0x8e611c837f04c5 0x166412f857b0025 0x22ea1b5ca0904bf 0x87424985d11336) (w 0x87614683090c7e 0x28c2146cc9d1391 0x7643758a19131e 0x1a0c4d140a5814a)))) (q (q (q (w 0x19e2f685d700ce 0x1ad44838e310d9d 0xc26052845683b3 0x9241b080cd021d) (w 0x9a066c6ab085a 0x10a40024027822e 0xde60b8801e800b 0x62e2c5818b0aa9)) (q (w 0xbdc1bfc1490115 0xcfa1d4c1df0226 0x2d219fc2750406 0xabc04f89ed00ae) (w 0x15e0d580e1052a 0x1bf4444830911e5 0x1bc446b40b591ae 0xbfc28240b5816a))) (q (q (w 0xe0434a81f90236 0x11a423984bb1b1e 0x107c27681df032e 0x38609180b30a72) (w 0x24e0f3809305ed 0x7e62a084950fc5 0xa5605289b50169 0x222c05a805f1969)) (q (w 0x2d437586f9052a 0xabc55e8294855f 0x2d437586f711b2 0xabe16785e4852b) (w 0x29414a86f704b1 0x14c01d40a5816a 0x10e403a845c80a7 0x1c340298260816b))))) (q (q (q (q (w 0x1b443a283370eca 0x29440d86090d86 0x58424c874280a7 0xdca0b0c31702ce) (w 0xc6c59183c5035a 0x282a0d6c6b5071a 0x4fc3a18b950fd2 0xc26120835c852b)) (q (w 0xe0639c8d230e0d 0xac43ba88ed08b5 0xeae6a88cc08563 0xcea1d6cdd70075) (w 0x56c1d643b38136 0x6c60d881b282b7 0x2b2a0d9c16702c6 0x217c52b891f0596))) (q (q (w 0x17f41698c0b03e6 0xeb60528317086a 0x19bc3618ce90451 0x8246b185730562) (w 0x1dd423380fb01ee 0xb4c60581f3075a 0x2945e384350bfa 0x29403488d88413)) (q (w 0x120434482bc8563 0xc4424b8277006a 0x231201ac249085a 0xa1a15ec8eb00c6) (w 0x21440d860913d6 0x29410584491342 0xf0637888cc850f 0x8ba0f8c86903e1)))) (q (q (q (w 0x5121f3c39f0c6e 0x225446888c1006a 0x2ccc0de8262828b 0xb0c1bc43ef8d6a) (w 0x120409388430602 0x15742da860b0ac6 0x3a435a88cf00a6 0x9fc0fd41279166)) (q (w 0x82c1438a270396 0x3dc0768801024e 0x23040d980ff01f6 0x4dc31383ef11a2) (w 0x2940a28609010a 0x86c2da8232824f 0x3d409e80cb013e 0x133c18981e1013a))) (q (q (w 0x1ab403680810f72 0x27e21689f905e6 0x27c6b881b102cd 0x21ec07f8b610fee) (w 0x2b4437e88830836 0x106a04fcaf9024e 0xbe45a040f58dfa 0x1d2c1c0807f0076)) (q (w 0xa2c3a182950ece 0x29440d86090e8e 0xf141b9407f810a 0x62403f838d0636) (w 0x182c5d682b7034e 0x14c45a85630b6a 0x3a41f781370d6a 0x22dc43d80ed01f6)))))))) (q (q (q (q (q (q (q (w 0x21430481b301fe 0x72c0fd4053814a 0x14c1058287144e 0x3d406d887b03c6) (w 0x49c56881b301fe 0x27c04280a50c12 0xf7414340538c4e 0x12241de82fd11be)) (q (w 0xe546098965120e 0x21409b83ef00a6 0x1ad404f86091036 0x164c0f84053814a) (w 0x1fe66884010282 0x27e42c8e310d85 0x21f2029c07f00a5 0xb7a03fc88b00c6))) (q (q (w 0x36e03f849d00c6 0x236207ac0a500a6 0x4f6460812780c6 0x51646388910275) (w 0x18c45688ef0275 0x516052813b828a 0x206c6d281cd0921 0x3d41ec8395028a)) (q (w 0x26207ac053014a 0xb7c445406780ce 0x26437884428133 0xefc3a6405380a6) (w 0xf941f582a101da 0x21a40eb807516ee 0x50468281cd13be 0x51607a8053072a)))) (q (q (q (w 0x3d40a28d5900a5 0x2fc41dc8ae880a7 0x112410a83f90b62 0x223c386872f070a) (w 0x217c18b87450e86 0x17f40d9807b00ea 0x70c0b040f5814a 0x3d62b0885f01ea)) (q (w 0xf240f984130985 0x1c345058439016a 0x17f43a287430ef6 0x27a05ac0a50ac2) (w 0xe3459183590b2a 0x4b41618842813f 0xc64467856306be 0x1a441f38cc702be))) (q (q (w 0x200404f80b5053e 0x3ec07b80ed1166 0x1ab407a80e901fe 0x14c31388c1112a) (w 0x3d637e83110d6a 0x2fc400985490451 0x7c10a80b10b62 0x33c2248ccb0196)) (q (w 0x1fdc18984cf013a 0x714701872f097a 0x1d0c036807b0386 0x21fc2b081b302c2) (w 0x2942fe831710be 0x2d2009c877110a 0x1a5404f888107ce 0x14ac26f857d0a0a))))) (q (q (q (q (w 0x3b443d87f710fe 0x3a407f80fb01ee 0x21f444288770026 0x292009c05301ea) (w 0xea009c01301b6 0x1c3425e84390842 0xea04ec7430eca 0x2c63b2870d0872)) (q (w 0x2762fe809d0e89 0x14ac28188270a09 0x2be400940b589be 0x231c03188ee8197) (w 0x224403188ac819f 0x4c065813a81eb 0x1d401d4013814a 0x1cac39987010eca))) (q (q (w 0x2a1c027805480eb 0x19b43378b3b0bca 0x6442fe8215067a 0x1792027c0a5086a) (w 0xe7c3368b3b00aa 0x116c0168341067a 0x6442fe800100f6 0xb60528317086a)) (q (w 0x1561cf88450765 0x6d40168075009e 0x17f40268435062e 0xb656980a5178e) (w 0x136425582af04a9 0x29dc5438a350cd6 0x2945e384350bfa 0x56c2f18728809f)))) (q (q (q (w 0xb407d804f0286 0x17f4026843515a6 0x217c326402d814a 0xb3c39e823d0f4a) (w 0x2cec2f2836d062e 0x1c2018c870756 0x10d40c8802d08ca 0x29402985fd0026)) (q (w 0x36c04281b2800f 0x1c5a181cd014a 0xb64b780c68027 0x177436d84dd0ce1) (w 0x1d2c17c82630bbe 0x3fc21c85e30016 0x189c01686bd0636 0x21407d80ed0472))) (q (q (w 0xb605285fd1036 0x2c8c5cc84dd0bb5 0xc6c21c800b078a 0x3734250400b8d7a) (w 0xdf423f813f1646 0x59404e800b174a 0x8e407680fb01fe 0x17f440d8627010a)) (q (w 0x2684058400b814a 0x206c2fe896f0e8a 0x3ec07f8085014a 0x11e41be407581da) (w 0xb42c68595174a 0x1d400581cb1646 0x21411c881b0c4e 0x2f4a005c0a50bfa)))))) (q (q (q (q (q (w 0x177c36e86db036e 0xce43b386690076 0x98459f82a31b9a 0x8143408b81173e) (w 0x206c07d80ff0016 0x2e05285fd010a 0xdc2016c3870e05 0x2c0168075040a)) (q (w 0x2942fe82390c4e 0x29406d800b810a 0x25bc1758262805b 0x29440d85fd00ea) (w 0xee07680fb010a 0xb401d838713c9 0x2c06780fb1036 0x26c19c400b814a))) (q (q (w 0x8143408b810546 0x14c2fe80130016 0x2e0038085014a 0x17f440d804d0411) (w 0x4e05284350322 0x206c0098141009d 0x14c003800b014a 0x1f9401a87d6800f)) (q (w 0x1022005c0070fbe 0x18c3f680138006 0x1f7c0058007014a 0xe3c3eb400b800e) (w 0x180c023402d800e 0xd635a82fd19fa 0xee0058abd0059 0x10b412480d500cd)))) (q (q (q (w 0xec3f6864f0d46 0x2943f2800b0a1a 0x27c574400b800e 0xc27683c315b6) (w 0xe5448384890fce 0x18c3f686b51826 0x57462c403b814a 0x2d8c25285b1082a)) (q (w 0x122401d87dd174e 0x1ad41ca89071826 0x1f9c001802d03da 0x18c3f6800b0bfa) (w 0x11e00380a50fbe 0x1ab40a9832b1b75 0x14e2d8820e809f 0x11c01686b50b11))) (q (q (w 0x1c3ef80630fda 0xb4c25c4047814a 0x10d43f3800300cf 0x29400585fd008e) (w 0x1bcc3f64075800e 0x1d600387d700ea 0x1dc4478819d03b1 0x7cc6058907075a)) (q (w 0x17f4026843505a6 0xc5778395014a 0x2c02380070fce 0x6640ec407b80ea) (w 0x1341698c0b075a 0x2b141ca80a50bfa 0x1d403d82a10fc2 0x1f9c001800b008e))))) (q (q (q (q (w 0x6f4164400b800e 0x11e35a80a51666 0xda203ac007071d 0x1f5c1ca807b8786) (w 0x1fb43f3800300ea 0x1d600380a500c6 0x1f745858ba70551 0x304c48384890076)) (q (w 0xc016839503da 0x1ad403a800b0fce 0x2943ef80630fda 0x19145f3402d800e) (w 0x1cec2508dfb047e 0x1b3c386870f0c72 0x1dc03e831d198e 0x2e7457886b5073e))) (q (q (w 0xb4140814b026e 0xc3ef80630fda 0x2c30480070fce 0xe743a1402d814a) (w 0x2a142c983c7078a 0x182401680070fce 0x9b201dc0a50016 0x2bc418e807700fa)) (q (w 0xec3488281026e 0x1f5c37987ed0d6a 0x29400586090006 0x122401a403b800e) (w 0x8bc48383a5077a 0x1c211403586d2 0x2bc418c8d7c80eb 0xda401a86910772)))) (q (q (q (w 0xe5403a87ed0d6a 0x1f9c00187e50076 0x2c304802d000e 0x8e448f4035814a) (w 0x7cc16881f70106 0x8a201dc0a50c12 0x7cc01d820b144e 0x18240268c0b05a6)) (q (w 0x2da01dc435014a 0x13417e8dc90c5e 0x1d1c3b38435014a 0x1e64382813480eb) (w 0x9ac714806106ae 0x182402686c310b2 0xb42030c435014a 0xec02981370106))) (q (q (w 0x13460582d303e6 0xee21a80a50c12 0x14e17582cb07c5 0x1e94368864d1bc5) (w 0x1d43a3846104d6 0x10d4052860900c2 0x10646b040618076 0x1844be8abb0cc2)) (q (w 0x2e7433781ba80c3 0x1f5c1ca805300c2 0x10d401d87ed0de6 0x2c304802d006a) (w 0x29400380030fce 0x238c03188c2800f 0xb60e68b708017 0xd640680630ffd))))))) (q (q (q (q (q (q (w 0x331a029c069117d 0x154054407d855a 0x26e0a9801e80ab 0xc378807b1199) (w 0xe54463800702b2 0x1ee003832d15a2 0x27e03d818d000d 0xaf400381590025)) (q (w 0x1bf44414013814a 0x33fa009c09f0026 0x234204fc7770826 0x1c03d8013031a) (w 0x28cc04889628027 0x8ca03dc0070226 0xa140be8275023e 0xca419583d70116))) (q (q (w 0x1c1ad83611472 0x1c67580cc8153 0x1ac61040b18026 0xbdc12289471a16) (w 0x33400c883b0122 0x1c01185390492 0xdfc24b40b7885a 0x122c2168249019a)) (q (w 0x143435780b1016e 0x29400980070046 0x52404582448163 0x92404780cd005e) (w 0x364058842d000e 0x29400980070046 0x2c659581aa811f 0x1c0c083350309)))) (q (q (q (w 0x130416b83fe816f 0x1c0ac80030202 0x31c1d48804818f 0x296c5bb82a116ea) (w 0x24c3e281cf0a2a 0x8c407853911ca 0x4c644850d000e 0x31e052808f11b6)) (q (w 0x207433483a31409 0x2dd4506872f0f2a 0x1f140e785150542 0xe5429c88e50126) (w 0x143440780c70b72 0x4c04780070046 0x644414093814a 0x8c047880f0126))) (q (q (w 0x1c05280130a1a 0x2da049c5d9011f 0x2de00382f706fe 0x80c103836304e9) (w 0x31e19d833901d2 0x1c045816f19b5 0x3a40ff833e8197 0x1c1ad818307a6)) (q (w 0x4e40388a76819b 0x2fc400381590006 0xc6406640718b62 0x8d4065807106c2) (w 0x1c605b86a71576 0x5d422d84e31489 0x32e003806d0116 0x45c2238429021d))))) (q (q (q (q (w 0x336353818308ea 0x20ec0b482230685 0x220434a80cb019a 0x2dc4a3806b00e2) (w 0x222c21a832d0a72 0x24c00388831626 0x19bc6c14071814a 0xba41dc80c706b6)) (q (w 0x2dc0e1899907ca 0x14e41ca8abb046a 0x1d2063c435000e 0xb144e782a10ae2) (w 0x345c0dd81c916ee 0x1c0ac800304f2 0x19342874075872a 0x34541ca81bb0b22))) (q (q (w 0x8dc1e887370f3a 0x31c05b81c30542 0x36940038539086a 0x1c4047832d0bfa) (w 0xcb2038c0a5000e 0x1c03880198032 0x233437888c080e3 0x6e468a407180e2)) (q (w 0x7cc483856905a6 0x22143d884350b26 0x77c03581590006 0x2af40038539016e) (w 0x31c55e8b12818f 0x294049808f065a 0x1c00c800700e2 0x14e41e780b68033)))) (q (q (q (w 0x6403883951182 0x6600c8ad1000e 0x943578043117d 0x10e05280930032) (w 0xc2fe843500cd 0x22e4047804302b2 0x294003832d01b2 0x242c3a340438032)) (q (w 0xf0c52e84a1035a 0x1ad400381590006 0x15ac4638067872a 0x22c41ca83a50da2) (w 0x6401288cd0d6a 0x1c605280930086 0x10e456f80bb08b5 0x119c01984f10352))) (q (q (w 0x2d8c32282a110be 0x15942fe807117ce 0x56400186d10ad6 0xe5446288c7000e) (w 0x9446686b51162 0x10c05280930032 0x23da00cc04315a2 0x241c24483c300ce)) (q (w 0x9635a83951826 0xce26f81231055 0x9d40878a3903a1 0xba4021c2470816) (w 0x60c4b5811f0e2e 0x70c0bd894703be 0x24c031850d00f6 0x1c0a886ad014a)))))) (q (q (q (q (q (w 0x10a405440678032 0x68438b8247021e 0x54435680a500c6 0x10a038c019000e) (w 0x1ab40528063001a 0x3600c800702a2 0x39c1af824107ad 0x1ab419584e70e9e)) (q (w 0x9d41fb88ce8087 0x10a400b4005800a 0x210419b8132802f 0x5c46785b118b2) (w 0x1eac0108005046a 0xf94174800d0086 0x1c40e1817712d6 0x1434009862702a2))) (q (q (w 0x21fc1e1852f1166 0x18c03380070a66 0x10a002c0a50032 0x294031808b02f2) (w 0x1400c800702a2 0x364c43f400580ce 0x2b6c28a87ae802f 0x640a880c10786)) (q (w 0xca40ff4067800e 0x1c123800d0346 0x2d8443d400d8032 0x24c003800d0092) (w 0x22a006c7f70032 0x54435680931bee 0x32024c019000e 0x1400b804900ce)))) (q (q (q (w 0x1c00280170a66 0x3a44f940058032 0x1ab46ba81830386 0x3600c800702a2) (w 0x4f429981df00f5 0x642868007014a 0x22fc297800c80cf 0xc641958a030116)) (q (w 0x29400c8063000e 0x14cc060400d8726 0xf940ea813d0f96 0xe4c006835f0772) (w 0x1403f8067006a 0x1ab405280630a1a 0x1600c800702a2 0x143405285fd0025))) (q (q (w 0x35d2002c0050032 0x1c049840707e6 0x55a006c0050032 0x34653808b054e) (w 0x3600c80070126 0x1c0f480491ae9 0x233a009c0050032 0x9d421482031496)) (q (w 0x3a438b8247021e 0x54435681dd0342 0x194c34640498622 0x5c410e86e50b6e) (w 0x5e4137832b09ce 0x2ac024815f0116 0x1abc5b08b311002 0x22cc00281510d5a))))) (q (q (q (q (w 0x34003852f0a66 0x294049801900c6 0x24c0c380a4800b 0x14cc0094005800a) (w 0x160038019000a 0x1f0c0b581db07c1 0x5441e18017034a 0x3643f8005000e)) (q (w 0x4e00282eb1bcd 0x3600681270149 0xac43138db50049 0xe5443f4017800a) (w 0x277420784a08033 0x4c19d8b050e8e 0xc1bb8dcf0032 0x22cc002862702b2))) (q (q (w 0x14bc158887f0786 0x13ca00cc007001a 0x199c21f827304d6 0x1b742ca858d0942) (w 0x1c3c167876f0dc2 0x9944b78077172a 0xe1c1ef833704ba 0x1c0ac80030722)) (q (w 0x3cc1e180050c4e 0x1dc22a4049820e 0x1c6009802480cf 0x189c00c80170092) (w 0x22cc286887f0562 0x36003800d0a5e 0xbb41cb80570129 0x2cc2548c9d016a)))) (q (q (q (w 0x1426f80330afa 0x1c0ef853302fe 0x1adc15282dc802f 0x6600381df0a66) (w 0xe5400986270049 0x16cc05080568027 0x2241448add05ba 0x1f2c690816b069a)) (q (w 0x140ac839518b6 0x1ab403780a500c6 0x77c299815102fe 0x960098007001a) (w 0x340ef853307c1 0x1c0128033823e 0x1261ca8070804b 0x22fc1b5851b0015))) (q (q (w 0xd4031800516c2 0x1ab403780a50a1a 0xe4c003853302a2 0x4c052850d006a) (w 0xd92005c025001a 0x69c345819506f6 0x17402d8d9b0a4a 0x1ab4037801506aa)) (q (w 0x544299894702fe 0x158c6048c9c8027 0x251c2998c9b00f2 0x544356800b001a) (w 0x2540024025800e 0x1c0a8853302fe 0x94c1f782e480e3 0x158c14483371106))))))))) (q (q (q (q (q (q (q (q (w 0x8464d8079004a 0x344a388850a66 0x1b409b800702a2 0x14031800b1116) (w 0x366a012c385014a 0x1c469b80190b32 0xe140098025003e 0x21ec299817f00de)) (q (w 0x251c3568151002e 0x5e005800d000e 0xaec34583750b8d 0x16c00989010a4a) (w 0x1ab4037801500ba 0x251c0a8853302fe 0x1b442b18007001a 0x2c44586b5002e))) (q (q (w 0x2402009c0a500c6 0x15a007c00f0062 0x96c00c86b7033e 0x3c00f80711c36) (w 0x5c36885630026 0x294031888b0d6a 0x544299817f00de 0x2c00389470d5a)) (q (w 0x10745d1400f801a 0xc04183ef0e8e 0x4e002800702b2 0x3e0038033001d) (w 0x2d8443d836b049d 0x3c3fb800500d6 0x544356806f0016 0x1824003800d0a66)))) (q (q (q (w 0x60a005c0a5000a 0x346c013842b05da 0x28240a78c9d0b92 0x544356852f09be) (w 0x1c240338320801b 0x4c51d8743090a 0x1ad400381590006 0x20c09b841d1616)) (q (w 0x15ac1ab400f800a 0x2c8c36188590b1a 0x20c20e8137001e 0x158400381590006) (w 0x28ea007c0051616 0x2c8c4308645173a 0x5640018be7068e 0x4e0028561000e))) (q (q (w 0x247c25081a910bd 0xc2b58adf03ee 0x16342ca800702b2 0x7f40f9891e802b) (w 0x5436c807d0d86 0x4c2c385950b1a 0x2c2c00787c3062a 0x140ac80030ac2)) (q (w 0x2cc431381510d5a 0x2364003800b16c2 0x1b0a007c0a500c6 0xc4a483510ad6) (w 0x1c5a009c00702b2 0x5f42da860b0902 0xfbc023806d119e 0x2b2c2ca858d0026))))) (q (q (q (q (w 0xec41fc83b911ee 0x2344160829f061a 0x2cc40a88005001e 0x2d8440080070016) (w 0x22cc052806311b2 0x2940318007001a 0x28c064400d8016 0x11041858a2f05ba)) (q (w 0x292416d804f0e9e 0xe404a801f04b6 0x14cc0378a6d030a 0x2c002800d03d2) (w 0x182400381510d5a 0x42a005c0a5000a 0x19bc18e8419089a 0x82c33088790682))) (q (q (w 0x36002800702b2 0x192c5ce866f1a7d 0xec1ce879f0e86 0x284400381590006) (w 0x1447b83c517ce 0x1c005832c801f 0x29c02d86288027 0x1e8417f89050de2)) (q (w 0x46c519867f0d16 0x77c34a84270a0a 0x2cc091800b15ce 0x5600385390afa) (w 0x5e052846b0009 0x14e400b80151185 0x4c573887d0ffe 0x12200ac00b000e)))) (q (q (q (w 0x1c9c573887d118e 0x29400a80690026 0xcb41e08adb0016 0x2b4200ac00b000e) (w 0x353a005c0150016 0x38200ac695010e 0x1f1200bc57d098e 0xbd4175806114e2)) (q (w 0xa7c1b283b907c6 0x2414053805d00b6 0x7c00b867f0d16 0x109c6a785050526) (w 0x2cc2be811b010e 0x564001812303be 0x2c00283d91b4a 0x4c29c8395014a))) (q (q (w 0x203200bc695000e 0x369400b86f10092 0x238a00bc01307b2 0x11ac00b86f1157a) (w 0x2c00380130a72 0x241200bc005014a 0x7c33f868b1bba 0x109c08d85050526)) (q (w 0x48c29c80a50d2a 0x662be80070166 0x13144458b890b59 0x6400a83b90de2) (w 0x2cc09187b10a72 0x4c00380370afa 0x2c200ac0a5002e 0x134440800d070a)))))) (q (q (q (q (q (w 0xdc00a800b014a 0x29409180b30afa 0x5c00380130f62 0x5637e87f6801b) (w 0x3600680170026 0x5e4718b8f11d5 0x66c0d78b6d05f9 0x241c1d2857100aa)) (q (w 0x661d08005049a 0xdbc1ce857115c1 0xbc45d586330e86 0x9e41dd8017077e) (w 0x56400180751a32 0x1c00985390a36 0x1400683a11652 0x294005804d005e))) (q (q (w 0x4c29c851b0032 0x3400283a1000e 0x3a003c0130de2 0x2ca4007c00b0b26) (w 0x222a006c00d0742 0x1c009800d0dfa 0x22fa003c0130de2 0x1c45c8069001e)) (q (w 0x1824052800b009a 0x1092002c0a5000a 0x47400f400782a2 0xc8c17781e51586) (w 0x1440a400b800a 0x3e09881ee801b 0x4e002803d0fbd 0x10a40b68103076d)))) (q (q (q (w 0x26341a48325000a 0x15a40c54017942e 0x4741a7401989b2 0x140074025864e) (w 0x9e20d887c801f 0x21fa012c0050049 0x1bc12f4031812e 0x18b2019c52b14f6)) (q (w 0x9f41ab8483090a 0xde30486b51aee 0x128a01cc5711aed 0x91c4f3403b800a) (w 0x140f280d506b6 0x4a40208016807b 0x1b3a00bc0050442 0x19ac4e784ab045a))) (q (q (w 0x2a1c0228a350a2e 0xe144f38a77086a 0x79409c87e50bc2 0x5c01e80df0426) (w 0x1400580130006 0x1ab409480068017 0x5543d44007800a 0x1c06a835302a6)) (q (w 0x18c19186ad1586 0x96200bc0050026 0xba01ec0170a1a 0x4241258563120e) (w 0x5cc29c8385021a 0x11600284ed0b56 0x302c0f98b6d123d 0x2b1421a823705a6))))) (q (q (q (q (w 0xc023c08d17da 0x12600287e70c12 0x1fb411a82cd0bc9 0x1243eb8941018a) (w 0x37c3f284350c12 0x11c3eb4049800a 0x1f9c3048003102a 0x15c41684047800a)) (q (w 0x1f5c1cd803f0da2 0x1f343f386090006 0x29e42c987ec807f 0x179411a8047007e) (w 0x145c255866b09b2 0x4e453b8a87146a 0x1143f284350092 0x37c191803d0c12))) (q (q (w 0x2c27686970b72 0x1f6a005c005002e 0x91c13b8245058e 0x287400d8166802f) (w 0x5a00dc005011a 0x9400f803d8852 0x84c1918ac30d2e 0x154201fc0050442)) (q (w 0x15b41be8d990bbe 0x444000802b0052 0x1d0c068871b0e72 0x2fb46da8b6d02ca) (w 0x214313808d1686 0x1f4443f4001800a 0x65c276800110fa 0xa6002803f102a)))) (q (q (q (w 0xea015c00b027a 0x2abc6e8813f046a 0x34401587d1119a 0x2345a181650272) (w 0x65c276802900fe 0x4bc19181d3102a 0x2c01f80851036 0x401a4029800a)) (q (w 0x206c313808d01e2 0x55400f402b800a 0xea022cac30077 0x14ac019800f02a6) (w 0x1146dd400f8d5a 0x3c43f82d5009e 0x2b4400283230d5a 0xfc27680290056))) (q (q (w 0x534117400f8016 0xacc2844029920e 0x21fc300857d081a 0x1a5c40a812f1106) (w 0x2002019c00501be 0x2140198de5002a 0x2c01f800f1ab2 0x2222005c03f0c12)) (q (w 0x1c46580410e82 0x2c3f5812913fa 0xf4455400f800a 0x88410980251586) (w 0x1400583230d2e 0x2b0c5268224802b 0xc8c34b816701d2 0x232c3568015010a))))))) (q (q (q (q (q (q (w 0x2c04683d9001e 0x2b0c5264033800a 0xcc44482d51b76 0x2c19188cb0d5a) (w 0x356400a4033800a 0x202a01dc033001e 0xec44488151bca 0x2c00a80850066)) (q (w 0x962005c005001e 0x27d4460887f1ab2 0x2c30b86f90dee 0x10443e400b807e) (w 0x1b42007c0050fbe 0xd2a00ac6cd156a 0x141a74033800a 0xfe00283528077))) (q (q (w 0x4ba022c0050691 0x1408a4047800a 0x156002811c8093 0x183a02bc0050261) (w 0x14349405b800a 0x186002869680bb 0x85a033c0050645 0x1434c406b800a)) (q (w 0x1d6002829c80e3 0xaaa03bc0050eb5 0x144af4079800a 0x1f6002897280f7) (w 0x262a041c00512f1 0x1430a4087800a 0x22e002853a8113 0x26c2047c0050e7d)))) (q (q (q (w 0x1415f4093800a 0x25e00287fa812b 0x27a2050c00513b1 0x1441b40a3800a) (w 0x29e0028a52814b 0x29fa054c00514c5 0x1462f40ab800a 0x2ce0028a908163)) (q (w 0x24b205ac0051459 0x144fe40b7800a 0x30600287d08177 0x192062c0051249) (w 0x140714065800a 0x3260028224818f 0x279a065c0051401 0x1406f40cd800a))) (q (q (w 0x3460028956819f 0xa3a06dc0050b55 0x1408c40df800a 0x38e002883281c3) (w 0x482073c00505a9 0x1409440ed800a 0x3ce00283ae81e3 0x95a07bc0050255)) (q (w 0x1406e40fb800a 0x3fe002822081bb 0xc7a020c0050081 0x140254101800a) (w 0x40e002821e8097 0x862046c0050119 0x141d34107800a 0x42e00281928213))))) (q (q (q (q (w 0x792087c0050425 0x1424d4111800a 0x45600282d88227 0xbba08bc005060d) (w 0x141284119800a 0x47600284a68237 0x89a08fc00508d9 0x140084121800a)) (q (w 0x1600282008023 0x1c8c05680d7037d 0x3943a28a3b0942 0xe641c58a5b039e) (w 0x1292056c5650ad6 0x2e8c072822f174e 0xe2c1cc827a81af 0x3961b488f71596))) (q (q (w 0xfb207bc0f7003d 0x12a091c69f0a62 0x12145a7828309ae 0x191406b856b18ae) (w 0x1ad456588f71216 0x242c5bb802c8097 0xb635a83c3039a 0xde231856b006d)) (q (w 0x1cd4387823b0161 0x119c2b280148163 0x3bc05840158f36 0x1bec3eb40b181fa) (w 0x14c45e40d78fd6 0x49e09e88d680a7 0x4a646580691199 0x48e091818f0fc1)))) (q (q (q (w 0x8e3f08023024d 0x4ae3f580690fd9 0x1c9a03fc07f1111 0xf4071412d80d2) (w 0x43c07f800b0fba 0x42c00f40e38222 0x42e07f80610156 0xe1400589070255)) (q (w 0x48c08c810b021e 0x46408580b70ade 0x96205bc0e30222 0x42a091c01301b2) (w 0x43c07f87eb007a 0x42c37b81f8807b 0x48c01e83cb002e 0x2c2dc80e3016e))) (q (q (w 0x124a00bc10f01fe 0xba40b3806d0852 0x43c1c280ff07d6 0x5c046811101d2) (w 0x28c070801e802f 0x9da01ec11100ce 0x2de18880790482 0x3fc005887b0852)) (q (w 0x1fda071c017021e 0x42c01e87d701f2 0xe1435681190236 0xf60718017021e) (w 0x3fc21480b710fd 0x122a071c017021e 0x2c21486f7016e 0xf400b810f01fe)))))) (q (q (q (q (q (w 0xc0c681401781c6 0x2340338061000a 0xe6c000403d8d5a 0x36d42dc8bed0052) (w 0x33c45b85ff16da 0x1f7400b808d00a6 0x388400588bd007a 0x182402540298016)) (q (w 0xc31383c311a2 0x1ad42dc82310736 0x36d45b680cf17da 0xf600b808d0052) (w 0x2e7c05bc9ab1685 0x33c44a88d10c12 0xf45ad806b002e 0x36d43a187450e5e))) (q (q (w 0x2342dc8bed16da 0xf600b80290c4e 0x19c05582e719cd 0x182400b40e38d5a) (w 0xee45c480e281f3 0x1ab40308005022a 0x189c1e1804a81c7 0x8c41cd87e50006)) (q (w 0x2db435a85b917da 0x23401480cf1b6a 0x5c01e80f901c6 0x2dc00b403d87b2) (w 0x1cc1ed80e48097 0x1ac3a2804b173e 0x2d6c31387430e5e 0x2fb435a85b90462)))) (q (q (q (w 0xa401e8db516da 0x3312025c017011a 0x12c004c009011e 0x2db45f68db50e86) (w 0x12e3138017011a 0x12c2ff889d1649 0x33c5f68db50e86 0x234014803d16da)) (q (w 0xd201ec627002e 0xee407683e50736 0x2ac51980050192 0x1ab404683d900c2) (w 0xfa2025c50d007a 0x2c1c5928b7703d6 0x3d4025812b17da 0x23428686270052))) (q (q (w 0xf601e800b002e 0x229406480ed0e61 0x1ab41ec80610156 0x2ba2025c03d0052) (w 0x23a4454808d09d2 0x5c178803d019e 0x5a035c0290ad6 0xe2c039c743164a)) (q (w 0xbac178806b120e 0x22a40148627011a 0xf400b804b0fd6 0x12e1e1808d07d2) (w 0x23cc378803d11ad 0x1f8201ec03d0096 0x1ca025c03d1622 0xbac0258029011a))))) (q (q (q (q (w 0x13a400b862705e2 0x225404688d90786 0x2362014c03d0dd6 0xf43758029192a) (w 0xa601e86f70096 0xf60148abd0025 0x33c47580b911e5 0x12e0058053002e)) (q (w 0x14a035c02904b1 0xa4009800b157a 0x3a407689bc80e7 0x1fac01e88f30176) (w 0xa4009807301b2 0xf603586f700d6 0x5c01e86270059 0x1ce49e88b080d7))) (q (q (w 0xf4039889100d5 0x1ae55e800b0052 0x2c0358d590251 0xa600b803d0052) (w 0xa6014806b143d 0x33c3f280b90fd5 0x1043ee403d802e 0xa4005887b00d7)) (q (w 0xa4020887e80e7 0x104071408f8fc2 0x2de37e87d68157 0x4c014808f0156) (w 0x22242ff83048027 0x143401e80411106 0xa400b80cf0016 0x104095403d80e6)))) (q (q (q (w 0xf4014800b00fe 0x36b2009c03d0026 0x28c04387fd01d2 0x1ab401f8155003e) (w 0x22c406380e7009e 0x5c033800b10f6 0x21a01ec0130052 0x5540b1801f01d2)) (q (w 0x13c08080850272 0x1ce00b806701ce 0xdc00a80b10365 0x17fc2dc8085083a) (w 0x21dc44186b5002e 0x1ab401480cf00e6 0x1ce313802915a2 0x71400b8b430025))) (q (q (w 0x293405185cb1016 0x232c06386ad007e 0x19c01e80731112 0xf600981590052) (w 0x5c596800b1165 0x122a00bc03d11ae 0xf428680170dfa 0xd200bc0290016)) (q (w 0x7c0518bbd1532 0x13c080813902aa 0x4a403f86ad01ce 0x14c009802900ce) (w 0xd1201ec00b002e 0x19404180f30b96 0x1a435388890202 0x14c01e804b09a6)))))))) (q (q (q (q (q (w 0xa40058061002e 0x21fa005c01302b2 0x1be4014800b0dee 0x25c00f400b8016) (w 0x7a009c05d018a 0xea00bc05500ae 0xa602e80570206 0x7c02a81530191)) (q (w 0x17403381190052 0xe24000403d8d5a 0x2d0c3138703027e 0x21404681651b6a) (w 0x1c3f0803d0c06 0x22cc46b88c1112a 0x21fc00586d7119e 0x2ddc05682b88003))) (q (q (w 0xfe35a896b07ca 0xa5a025c3850111 0x284022837b020e 0x126089801f0092) (w 0x1d402ac0bd1001 0x1446781190092 0x2c35687e10212 0x121c202801e80c3)) (q (w 0x3b40ed827101be 0x1ab4084800502a2 0x1cc684880080e7 0x1841f482f50f86) (w 0x1ab43f080050772 0x2ccc48f4061811a 0x163435a838b11fa 0x1c0c15188f70b2a)))) (q (q (q (w 0x225446783c3192a 0x1b5c03086270016 0x122000c87f0002 0x446b40619542) (w 0x40c02240019182 0x46408d801280e7 0x1ca009c0670d5a 0x7a02bc01f00ae)) (q (w 0x4640838103009e 0x15e0628056809f 0x4e00080131165 0x59407481390169) (w 0x20040e280851b5a 0x1f8402e800d0d5a 0x10436b80131166 0x38407b40138002))) (q (q (w 0x13c022805500e7 0x233c35681190236 0x15600580130002 0x2a4572841d038d) (w 0x234c44a8605010a 0x2c46780410fc2 0x2304000801300aa 0x40c04d400191ae)) (q (w 0x4640398077016a 0x2742009c69f00b6 0x1b5c009404b8096 0x22cc06980011182) (w 0x4460810513ea 0xad4134401390fe 0x1be4000405585c6 0xad468d40138026))))) (q (q (q (q (w 0x4741984077814a 0x14b434f86af00ce 0x4296809300ff 0x54405a40838016) (w 0x1a7c02d86d701da 0x2674068405b8002 0x21e042808d046a 0xbac02584e91475)) (q (w 0x1ad43dd83c307d2 0x225404383830866 0x17c46885fb11a6 0x1054009808d0002) (w 0x16c3f0800b119e 0x16e43f80831166 0x12a02ac07700a9 0x154459856f082a))) (q (q (w 0x234446785fb0dae 0x2004009800100be 0x2d0a025c00b00b6 0xa4403f88b31312) (w 0x16c02587e10532 0x1be4000801310fe 0xc12000c8c10002 0x2c44088890c0a)) (q (w 0x12e26680008027 0x5045698d4711a1 0xa400f82470b26 0x19c000850d04b2) (w 0x20042a280931bde 0x30c2868259001a 0x36005804b0002 0x42868ad304b1)))) (q (q (q (w 0x14340a082588097 0x17c02588d080ab 0x1fc4565400d801a 0xd841dc81391726) (w 0x245412486ab1692 0x22cc02685f50c12 0x2c0338001001a 0x234402a8cf48097)) (q (w 0x402588d700be 0x2382000c00d1166 0x3b406e400d8dee 0x342447b88030b0e) (w 0xee40008533011a 0x1f8c00586ad000a 0x12e00588c30242 0x22d4060802b0079))) (q (q (w 0xae00583d91186 0xa0c0b280fd1415 0xfc05f86450e86 0x25ac58a8acb1216) (w 0x1ad446e88990786 0x4940f6808d16da 0x12c64480010056 0x5201fc00b0bb2)) (q (w 0x2143a3841d006e 0x3224015803f17da 0x22640468b6d03da 0x402586b511ba) (w 0x220200ac00b0bb2 0x400a802b8dfa 0x158016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,548888),(2,135254360178841),(3,139652406878361),(4,218261581488186),(5,229),(6,125359426044004),(7,117653516058648),(8,17114652712),(9,9150548947441312858153),(10,572023680042565718),(11,14295408774),(12,6107619357),(13,50176472338819255441235988),(14,7010555472814518886440),(15,9798992004),(17,136354475261976),(18,134154714120339),(19,68009936531045500666249241),(20,117109934825512),(21,125359425880128),(22,38387305865350359294484505),(23,139649050722388),(24,8523364153084571287577),(25,134153036513444),(26,702630819223224348),(28,69826236751901),(29,134152365310100),(30,118211795746856),(32,1581209),(33,628938526804034337886165950504),(34,12617810068),(35,14295474325),(36,64986810307294872915197992),(37,69825699954712),(38,66527433515093),(39,118210453348392),(41,136353669955668),(43,117110605922344),(46,2007253),(48,628938526804187473467971518504),(49,17114521721),(50,17114341511),(51,179),(52,17114497145),(53,116561185243160),(55,9076811514592278274198),(56,16376103076),(57,10537312390),(58,12685000861),(60,12953559214),(61,134152365383828),(62,9002875904114023432340),(69,1148555906574942356),(70,532513),(72,84121834528808),(74,117109935161501),(76,17046683712),(78,1349339381350191509534534337634143579515535364),(79,572023679908175940),(83,972895727750684819),(84,66527232229461),(87,549505681905721421),(89,17114120342),(91,123705259196440),(94,66527232172061),(96,123709488275613),(100,1108019661637861524),(101,88255422209552704338198532),(102,117107988676632),(104,14429765782),(106,105013561991192),(107,1013393487095660568),(108,123703179010133),(109,14295531673),(111,116008745615508),(114,38387305941911552959954990),(118,10537345173),(120,14295441557),(125,1013428673683005573),(129,11074052136),(131,11611185192),(132,135254360055961),(134,1099002018432000153),(137,103364361756712),(139,7969952822023823720570),(140,14429511720),(141,135252883775528),(143,117108257103912),(146,46733606494233),(147,136354475262038),(148,1117010369560166486),(149,1117009266022006808),(150,1013427578130645113),(158,123153759019094),(210,35738288988177),(217,69820666249224),(224,140204376522816),(235,35735805804561),(250,7047507506656709771304),(264,21103644623547587729727411729937678380),(276,21103644626026188297274718012517597228),(277,135800760025172),(284,4685941425711475925000),(288,11745419304),(289,31435797993671749508898848),(291,11208286248),(292,15503515688),(307,468421095859625989),(326,40878710342896006440639743751449919636),(333,127005405282344),(348,314473646126955815360006520848),(361,69825901289551),(368,17614380567315887108058750832987373634),(381,106114751782952),(388,1107989973884592168),(391,69823350702109),(407,4464566976134622248968),(409,140199276494888),(424,33551455035463848864268334),(474,10201530392),(484,1677901841),(504,972869339471618183),(528,4464575992126815543303),(536,4095636590562067726380),(539,9371909829038304469017),(545,17114595392),(551,10268893316),(563,15053020595190753755202),(567,55531914207237),(581,9150598488138068787264),(645,15089819494548301324294),(684,139654822863034),(731,15436906723),(787,107),(800,572014334059495469),(899,1787965337157812228),(902,1823994134176776196),(919,3252517),(920,9150287691928849522753),(929,1783483730447679532),(930,1819512527466643500),(950,3837377666631099293704),(954,14610298737421724516418),(955,8523472967),(989,67076987822125),(1020,801732003204415590),(1037,8120721449),(1053,864775251229179968),(1106,1116976830361927800),(1147,8523595838),(1157,67074571878445),(1167,262470492037476332793191841836),(1175,3837377684772436910085),(1182,69824827367449),(1192,56630687997977),(1205,69823350833184),(1215,468429892288651341),(1225,1026926273861558336),(1236,544991085953859592),(1248,136902083592256),(1254,9150287688079283757138),(1264,81915763957782),(1275,9224480056518695886995),(1283,136354542321728),(1285,1787965337627713540),(1288,8523595823),(1292,17047691390),(1305,84122774044758),(1318,1117010915222388856),(1367,17114325164),(1374,8523538497),(1381,8523726910),(1391,32039965697035886888763408),(1393,1144039658134085701),(1394,454910296977645593),(1395,14362878038),(1401,123709420404822),(1402,14362280022),(1408,454914145603788825),(1411,2150145887743429963707073643675673),(1412,14647097636780345860113),(1418,46731391868947),(1420,2150158272886810824061258194821145),(1424,51682885550105),(1425,8523595835),(1427,1144032512986611838),(1433,69827176046639),(1441,22542136057876),(1443,57181383336013),(1444,127006345150630),(1453,382828510462550021),(1462,69823350923296),(1467,4362559520),(1480,105016044560416),(1482,32040297616812779986280454),(1505,103908211408928),(1511,6107619353),(1523,8523726942),(1527,3837386693622905561120),(1529,6778740821),(1538,1116976278525190177),(1576,91816133959767),(1588,1581123),(1602,9371981942711529709673),(1610,69823350833177),(1617,292768063391268881),(1640,69824827506713),(1649,8302007697010741919892),(1659,69826371051545),(1676,4362584093),(1708,47833118220313),(1752,292768063793995808),(1760,2150192936718957399751202279915528),(1769,140200551743552),(1770,14610298739071461736514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755682 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x30440183c31a31 0xae201bc00b0002 0xee40eb83e91216 0x9240688b490272) (w 0x236c03386b511ba 0x230c0258b6d002a 0x22d4016800b011a 0x12c46e8899006e)) (q (w 0x4015800b1186 0x2c000800d0016 0x2c000802b157a 0x5637b8000801b) (w 0x247a015c3f1003d 0x12ac2c680e5015e 0x25ac56588f71666 0x1ad43dd8b6d0786))) (q (q (w 0xc046802d801a 0x3b467140378c4e 0x54445e8731007f 0x429986d7000e) (w 0x2bd41da80010dee 0x2f43fb4037806e 0x1c0a8887b007e 0x436b80410a66)) (q (w 0x2dc01b800f001a 0x2222003c0370002 0x1c06b80410dee 0x1d0a003c001006e) (w 0x2ddc0168b330012 0x1ad43dd81cd192a 0x189c004c007001a 0x21ec06087f6801f)))) (q (q (q (w 0x1bf401e887a805b 0xd9c2ac40378002 0x3a40758505013a 0x190423781b3038a) (w 0x8e403386ad0d1a 0x137c29585b70b62 0xc4013802d00ba 0x189c00086d710f6)) (q (w 0x1bf400580851036 0x3c0038001006e 0x16c40654027801a 0x6ca016c26705c2) (w 0xf24040813f0a16 0x119c397802d15be 0x2fcc054809f1baa 0x2d1c3138993005b))) (q (q (w 0x21dc013800d000e 0x2c62018c00b001e 0xde5f98ae5013e 0x3c43b80311326) (w 0x340038b470c4e 0xb2007c00b004e 0x1c5a38627082a 0x9c0078c69001a)) (q (w 0xb420a8036805b 0x9c5a3800f18d2 0x180c313800d000e 0x231c004400f801a) (w 0xa6a004c00f10fa 0x5941f4806d05d2 0xee41b08139011a 0x19c355824906ba))))) (q (q (q (q (w 0x3c5738008804f 0x3e021801e8013 0xb608c8073149a 0xb40818bc30089) (w 0x46444483c300e6 0xb600086d70dfa 0x1eec5058b6d0e85 0x340b28db10d6a)) (q (w 0x2d0c07e83c3010a 0xb400480071152 0x22f437e8889180a 0x1c0ac80010182) (w 0x281a016c0090c4e 0xb440581c5061e 0x1bdc00480070002 0x2457940078002))) (q (q (w 0x182003c001000e 0x46435680050212 0x2af400340098082 0x45c41d80de805b) (w 0x3c435a8067023e 0x4020848b0a72 0x401680b70a1a 0x2af44444031800e)) (q (w 0xde00387eb0082 0x164c5e78b230421 0x1004668403f800e 0x12e3128cf68087) (w 0x2bc1698641007d 0x12c02186b50b62 0x10c201fc007001a 0x33dc5908b231422)))) (q (q (q (w 0x1902021c0070b26 0xfc66880430cd6 0x180c01fc00d000e 0x2222018c031001a) (w 0xb45034043927a 0x1fda018c0010062 0xe2025c7cd0082 0x10444240398c6a)) (q (w 0x4343eb40558fce 0x8a202dc05d0dfa 0x98202fc5b10c82 0x1c345ca820d125e) (w 0x136c0a386410e8a 0x1ddc28985190cd6 0x2f9c00c805f06a2 0xc2c98a111646))) (q (q (w 0x1c302803900aa 0x402d804b001a 0x4a001c02d0062 0xc4286800300d6) (w 0xb4003800101b2 0x34302803e8007 0xdc001c0310006 0x437e8042801b)) (q (w 0x540068003000e 0xe08181f48003 0x1fb2003c11b00ad 0x3600087df00c6) (w 0x1ec4668a330665 0x17401e80f10052 0x4a2009c00100ce 0x3400980690012)))))) (q (q (q (q (q (w 0x27da004c00107b2 0x334006c01f0116 0xd741208247012a 0x17406a87ed0d4e) (w 0x4e00080670052 0x36c227822b0191 0x174014801301e2 0x4e000806709da)) (q (w 0x14c0348c850099 0x16dc1ec80090026 0x26000800b0bb2 0x1a9c03383d50611) (w 0x3600b800c802b 0x5c40682470035 0xbc01d80e9008e 0x402e84ed00ce))) (q (q (w 0x1a9c02e800c802f 0x4e44f0807c801b 0x34123836106ba 0x5c3538015012a) (w 0x16dc1ec805d0052 0x2404680670bb2 0x2c9c00740178016 0x3e000811900e6)) (q (w 0x1143a183850485 0x3c01081030e0e 0xd40398b1516ee 0x4642108bef024a) (w 0x32142d8804d119a 0x1a447788ad11c6 0xf64004801700a6 0x2c000808d0bb2)))) (q (q (q (w 0x41c0fa80708013 0xd841ae8059155e 0xa404a800d048e 0x54353806700ba) (w 0x145c88048801b 0x464353808d0fd6 0x400488f3002a 0x40c5268332801f)) (q (w 0x5e00088f3020e 0x6603980750089 0x15bc0078b0111c1 0x46400b80191016) (w 0x3402980150252 0x17642db800911e6 0x3e005800107b2 0x23844528c510165))) (q (q (w 0x5e005800111e6 0x5c08980751399 0x134c00a88e10fd6 0x23cc0068053001e) (w 0xf642ec85b70012 0x14c4a8800b0002 0x16dc00488f3001a 0x400783d90bb2)) (q (w 0x4c03440098016 0x2c00085b711d6 0x2440018112801f 0x1fe45a480d5089e) (w 0x4033800f0492 0x23ac00680688007 0x9c00580010b6e 0xe1ec80090006))))) (q (q (q (q (w 0xcc00f805903e9 0x3e033805d004a 0xc479801111d1 0x1bdc001c0010012) (w 0xc375800111b2 0xbec1e6801c8007 0x9400f8079048e 0xbc02e802900e2)) (q (w 0x19c001888b00a6 0x2f440640098002 0x13c08d804500e6 0x236409686ad0232) (w 0x23cc471800909da 0x2c00080031116 0x374c083800e8013 0xc1248b4906c2))) (q (q (w 0x3e03380290d4e 0x16dc0068065000d 0x2402986a7001e 0x702003c0010016) (w 0x2400384ed00d2 0xc4e080078006 0x1be400340038002 0xbc06d40038006)) (q (w 0x1e00087ed117e 0x8a004c00111b1 0x3600480010dd6 0x40018d590279) (w 0x1bac46b400d801a 0x242218009001a 0x2437880068013 0x1fb4020888a800f)))) (q (q (q (w 0x1bc146400d8002 0x17435684df0a56 0x59409c84370016 0x234042816701d2) (w 0x2445f80010006 0x243788001000e 0x2437880010132 0x49a004c4ed000f)) (q (w 0x23cc4718605009a 0x2c0018001000e 0x18141978dc0801f 0x460018007082a) (w 0x79c07d80a70055 0x3441dc8ca30f96 0x2343568151000a 0x134094888b0a66))) (q (q (w 0x3c47988e30c0a 0x1c00480030002 0x69426140058016 0x1443838b070f02) (w 0x1db40b2832f01de 0x10545a1897f1352 0x2345ad8ae5010a 0x23cc30280050256)) (q (w 0x23bc45688e31116 0x400480070006 0x1a446b40058016 0x1437880050012) (w 0x140008a18800b 0x3c3758004801f 0x12007c3d9000b 0x1a447040138082))))))) (q (q (w 0x4005800911c6 0x34377812a802b 0x400780050026 0x2c243ba40098012) (w 0x2145f9832f0022 0x23cc3028b4715c6 0x1c00a88ef115a 0x2c00080030012)) (w 0x1437c80050de6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h15 h28 h36 h44 h48 h58 h59 h62 h64 h91 h92 h100 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3952 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R u36 Z2657 36)⟩,⟨⟨(R u36 Z159 36),Z4071,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨Z476,Z1216,Z2164,Z3317⟩,⟨(R Z614 u92 92),(R u85 Z1493 85),Z2373,Z3691⟩⟩,⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z924,Z1755,Z2700⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z497,(R Z1256 u27 27),Z2218,Z3420⟩,⟨Z708,(R u62 Z1519 62),(R Z2430 u79 79),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z967 91),Z1808,(R Z2804 u126 126)⟩,⟨⟨(R Z376 u136 136),(R Z4124 u48 48),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1128,(R u36 Z2024 36),(R u121 Z3144 121)⟩,⟨(R u15 Z519 15),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2271 u100 100),Z3519⟩,⟨(R (R u15 Z749 15) u143 143),Z1562,(R (R Z2562 u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R u91 Z1391 91) u92 92),(R u101 Z2322 101),Z3632⟩,⟨Z818,(R (R Z1627 u28 28) u160 160),(R (R Z2615 u59 59) u179 179),(R Z3931 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3956,(R u1 Z16 1),(R u1 Z16 1)⟩,Z897,(R u101 (R u65 Z1703 65) 101),(R u36 Z2667 36)⟩,⟨⟨Z172,Z4076,Z172,Z172⟩,(R u21 Z1057 21),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨Z480,(R u120 Z1221 120),Z2168,Z3322⟩,⟨Z618,Z1503,Z2394,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R Z1760 u100 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4097,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨Z501,(R u121 (R u91 Z1274 91) 121),Z2222,Z3475⟩,⟨Z722,Z1529,(R u128 Z2473 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z971 91),(R Z1813 u100 100),(R Z2827 u56 56)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u21 Z1133 21),(R u120 Z2051 120),(R u62 Z3168 62)⟩,⟨(R u91 Z541 91),(R Z1335 u92 92),Z2276,Z3545⟩,⟨(R u15 Z780 15),(R u91 Z1580 91),Z2577,Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4041 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1182,(R u121 Z2109 121),Z3263⟩,⟨Z592,(R u21 Z1449 21),(R u62 Z2339 62),Z3644⟩,⟨Z822,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u36 Z1724 36),(R u120 Z2678 120)⟩,⟨⟨Z181,Z4083,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2975 121)⟩,⟨Z484,(R u120 Z1226 120),Z2188,Z3328⟩,⟨Z651,Z1511,(R u15 Z2400 15),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,Z933,(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R Z3102 u92 92)⟩,⟨Z505,Z1293,Z2255,Z3493⟩,⟨(R u15 Z730 15),Z1540,(R u57 Z2490 57),Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4025 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z982 91),(R u36 Z1822 36),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),(R Z4134 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),Z2064,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 Z548 91),Z1339,(R u37 Z2290 37),Z3551⟩,⟨Z788,Z1588,Z2590,Z3921⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4045,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1027,(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z466,Z4161,Z466,Z466⟩,Z1193,Z2135,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z598,(R u21 Z1458 21),(R u62 Z2349 62),Z3661⟩,⟨Z830,(R u128 Z1641 128),Z2645,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,(R u36 Z1728 36),(R u120 Z2686 120)⟩,⟨⟨Z262,Z4087,Z262,Z262⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R u121 Z2982 121)⟩,⟨Z491,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412⟩,⟨Z683,(R u62 Z1515 62),Z2413,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u36 Z1775 36),(R u62 Z2773 62)⟩,⟨⟨Z363,Z4118,Z363,Z363⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z512,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2262,Z3501⟩,⟨(R u15 Z736 15),Z1553,Z2541,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2858⟩,⟨⟨(R u1 Z420 1),(R Z4140 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z3231⟩,⟨Z565,(R u91 Z1387 91),(R u101 Z2310 101),Z3560⟩,⟨(R Z803 u48 48),Z1606,Z2594,Z3926⟩⟩,⟨⟨⟨Z155,Z4066,Z155,Z155⟩,Z1038,(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨Z472,(R Z1206 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z606,(R u85 Z1482 85),Z2362,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1653 u92 92),(R u36 Z2650 36),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3953,(R u1 Z7 1),(R u1 Z7 1)⟩,Z883,(R u37 (R u1 Z1678 1) 37),(R u36 Z2661 36)⟩,⟨⟨(R u36 Z160 36),Z4072,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨Z477,(R u120 Z1218 120),Z2165,Z3318⟩,⟨(R Z615 u92 92),Z1496,(R Z2376 u126 126),Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,Z1756,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z289,Z4092,Z289,Z289⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨Z498,(R u121 (R u91 Z1265 91) 121),Z2219,Z3447⟩,⟨Z718,(R u62 Z1520 62),(R Z2432 u79 79),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1809,Z2806⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R u21 Z1130 21),(R (R Z2035 u48 48) u56 56),(R u121 Z3150 121)⟩,⟨Z521,Z1322,(R Z2273 u100 100),Z3521⟩,⟨Z777,(R u15 Z1563 15),(R (R Z2563 u58 58) u178 178),(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u128 Z3240 128)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u91 Z1392 91) u92 92),Z2329,Z3635⟩,⟨Z819,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120)⟩,⟨⟨Z175,Z4078,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1915 37),(R u121 Z2944 121)⟩,⟨Z481,Z1222,Z2169,Z3323⟩,⟨(R u15 Z622 15),(R u62 Z1504 62),(R u15 Z2395 15),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,Z930,(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u15 Z305 15),Z4098,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z502,(R u121 (R u91 Z1277 91) 121),Z2250,Z3488⟩,⟨Z723,Z1532,(R u128 Z2478 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R Z1814 u100 100),(R Z2829 u56 56)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u21 Z1140 21),Z2052,(R u62 Z3178 62)⟩,⟨Z542,(R Z1336 u92 92),(R u37 Z2278 37),Z3546⟩,⟨(R u15 Z782 15),Z1583,Z2583,Z3917⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1021,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,Z1187,Z2112,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z593,(R u21 Z1452 21),(R u62 Z2346 62),Z3645⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2641,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R u36 Z1725 36),(R u120 Z2680 120)⟩,⟨⟨Z184,Z4084,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1936 101),(R u121 Z2976 121)⟩,⟨Z486,(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R (R Z668 u69 69) u79 79),Z1512,(R u15 Z2401 15),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,Z934,(R u36 Z1771 36),Z2753⟩,⟨⟨Z336,(R Z4115 u48 48),Z336,Z336⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z3105⟩,⟨Z506,Z1294,Z2256,Z3495⟩,⟨(R u15 Z731 15),Z1543,Z2511,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,(R u36 Z1825 36),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),(R Z4135 u48 48),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1154 u151 151),(R u57 Z2067 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u91 Z554 91),(R Z1340 u92 92),(R u37 Z2296 37),Z3553⟩,⟨Z789,(R u91 Z1592 91),Z2591,Z3922⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,Z1034,(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z469,Z4166,Z469,Z469⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z600,(R Z1470 u157 157),(R Z2351 u48 48),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 Z1642 128),Z2646,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,Z1729,Z2688⟩,⟨⟨(R Z272 u5 5),Z4088,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R Z2998 u126 126)⟩,⟨Z492,(R u57 Z1242 57),Z2205,Z3415⟩,⟨Z684,(R u62 Z1516 62),Z2414,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,Z1782,(R Z2776 u56 56)⟩,⟨⟨Z371,Z4119,Z371,Z371⟩,(R u85 Z1110 85),(R u101 Z1999 101),(R u57 Z3117 57)⟩,⟨(R u15 Z513 15),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2265,Z3505⟩,⟨(R u15 Z743 15),(R u15 Z1556 15),Z2548,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z567,(R (R u91 Z1388 91) u92 92),(R u101 Z2311 101),Z3598⟩,⟨Z814,Z1608,Z2606,Z3927⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4068,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨Z473,Z1213,Z2156,(R u128 Z3309 128)⟩,⟨Z609,(R u85 Z1487 85),Z2366,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,Z2651,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,Z894,(R u101 (R u65 Z1692 65) 101),Z2662⟩,⟨⟨(R u36 Z161 36),Z4073,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1048 21),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨Z478,Z1219,Z2166,Z3319⟩,⟨(R Z616 u92 92),Z1500,(R Z2379 u126 126),Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1757,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z4093,Z291,Z291⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R u121 Z3037 121)⟩,⟨Z499,(R u121 Z1268 121),Z2220,Z3449⟩,⟨Z719,Z1521,(R u128 Z2469 128),Z3825⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z969,Z1811,Z2823⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R Z3155 u126 126)⟩,⟨(R u15 Z525 15),Z1331,(R Z2274 u100 100),Z3524⟩,⟨(R u15 Z778 15),(R u15 Z1569 15),(R (R Z2565 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1878 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u128 Z3241 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1393 91),(R u62 Z2335 62),Z3639⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1712,Z2675⟩,⟨⟨Z178,Z4081,Z178,Z178⟩,(R u85 Z1060 85),(R Z1931 u166 166),(R u121 Z2945 121)⟩,⟨Z482,(R u120 Z1223 120),Z2170,Z3325⟩,⟨(R Z643 u5 5),(R u62 Z1507 62),(R u15 Z2398 15),Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z931,(R Z1762 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u15 Z309 15),Z4101,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1103 85),(R u37 Z1974 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z503,(R u121 Z1280 121),Z2252,Z3489⟩,⟨(R u15 Z728 15),Z1537,Z2483,Z3895⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4023,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z979 91),(R u36 Z1819 36),(R Z2830 u56 56)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R u21 Z1141 21),(R u120 Z2053 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 Z546 91),(R Z1337 u92 92),(R u37 Z2284 37),Z3547⟩,⟨(R u15 Z783 15),(R u91 Z1584 91),Z2588,Z3918⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1022,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z462,Z4157,Z462,Z462⟩,Z1188,Z2117,(R u128 Z3296 128)⟩,⟨Z595,(R u21 Z1455 21),Z2347,Z3649⟩,⟨(R Z826 u79 79),Z1635,Z2642,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u36 Z1726 36),Z2682⟩,⟨⟨(R Z190 u100 100),(R Z4085 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2980 121)⟩,⟨Z488,(R u120 Z1228 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1513 62),(R u15 Z2402 15),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u36 Z1773 36),(R u62 Z2770 62)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4116,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z507,Z1296,Z2259,Z3496⟩,⟨(R u15 Z733 15),(R Z1548 u126 126),(R u121 Z2516 121),Z3900⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4027,(R Z113 u131 131),(R Z113 u131 131)⟩,Z989,(R u36 Z1831 36),Z2849⟩,⟨⟨(R u1 Z414 1),(R Z4136 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 Z558 91),(R u91 Z1384 91),(R Z2299 u173 173),Z3557⟩,⟨Z791,(R u91 Z1597 91),Z2592,Z3923⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4049,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1036 u92 92),(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨Z470,Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3300 128)⟩,⟨Z602,(R u85 Z1475 85),Z2356,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R u128 Z1647 128),Z2647,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1732,(R u120 Z2691 120)⟩,⟨⟨Z284,Z4089,Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u121 Z3027 121)⟩,⟨Z495,(R u57 Z1245 57),Z2214,Z3417⟩,⟨Z690,Z1517,Z2420,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z957 u27 27),Z1785,(R u120 Z2791 120)⟩,⟨⟨Z372,Z4121,Z372,Z372⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨Z516,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2268,Z3506⟩,⟨(R (R u15 Z745 15) u143 143),Z1557,Z2551,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1011 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1167 85),Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z570,(R (R u91 Z1389 91) u92 92),(R u101 Z2316 101),Z3604⟩,⟨Z815,Z1614,Z2610,Z3929⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4069,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1040 u92 92),Z1905,(R u121 Z2936 121)⟩,⟨Z474,Z1214,Z2158,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R Z612 u92 92),(R u85 Z1488 85),Z2368,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u36 Z2655 36),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3955,(R u1 Z11 1),(R u1 Z11 1)⟩,Z896,(R u101 (R u65 Z1698 65) 101),(R u36 Z2663 36)⟩,⟨⟨Z162,Z4074,Z162,Z162⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨Z479,Z1220,Z2167,Z3321⟩,⟨(R Z617 u92 92),Z1501,Z2382,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,Z1758,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4094,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z500,(R u121 Z1271 121),Z2221,Z3471⟩,⟨Z720,Z1527,(R u128 Z2471 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z970 91),(R Z1812 u100 100),Z2824⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R u21 Z1132 21),Z2046,(R u62 Z3166 62)⟩,⟨(R u15 Z530 15),Z1334,(R Z2275 u100 100),Z3525⟩,⟨(R u15 Z779 15),(R u15 Z1573 15),(R (R Z2567 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1180,(R u121 Z2106 121),(R u128 Z3247 128)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1447,Z2336,Z3641⟩,⟨Z821,(R (R Z1630 u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u36 Z1723 36),Z2677⟩,⟨⟨Z179,Z4082,Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2974 121)⟩,⟨Z483,Z1225,Z2181,Z3327⟩,⟨Z650,(R u62 Z1510 62),Z2399,Z3769⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4001,(R Z61 u130 130),(R Z61 u130 130)⟩,Z932,Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z4102,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R Z1983 u167 167),Z3052⟩,⟨Z504,Z1288,Z2253,Z3491⟩,⟨(R u15 Z729 15),Z1538,Z2488,Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z980 91),(R u36 Z1821 36),(R u120 Z2837 120)⟩,⟨⟨Z406,(R Z4133 u48 48),Z406,Z406⟩,(R u21 Z1142 21),(R u120 Z2057 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z547,(R Z1338 u92 92),(R u37 Z2287 37),Z3550⟩,⟨(R u15 Z785 15),(R u91 Z1586 91),Z2589,Z3920⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,Z1025,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z463,Z4160,Z463,Z463⟩,Z1190,Z2124,(R u128 Z3297 128)⟩,⟨Z596,(R u21 Z1456 21),(R u62 Z2348 62),Z3651⟩,⟨(R Z827 u79 79),(R u128 Z1636 128),Z2644,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u36 Z1727 36),(R u120 Z2684 120)⟩,⟨⟨(R Z191 u100 100),(R Z4086 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u121 Z2981 121)⟩,⟨Z489,Z1229,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3390⟩,⟨Z671,Z1514,Z2409,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,(R u36 Z1774 36),(R u62 Z2771 62)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z509,Z1305,Z2261,Z3500⟩,⟨(R u15 Z734 15),(R Z1550 u126 126),Z2537,Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z992,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2852⟩,⟨⟨(R u1 Z417 1),(R Z4138 u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z3211⟩,⟨(R Z560 u79 79),(R u91 Z1386 91),(R u101 Z2304 101),Z3559⟩,⟨Z794,(R Z1603 u79 79),Z2593,Z3925⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4065,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1037 u92 92),(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨Z471,(R Z1205 u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z604,(R u85 Z1481 85),Z2359,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u128 Z1648 128),Z2649,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,Z1737,(R Z2697 u100 100)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,Z1076,(R u37 Z1959 37),(R u121 Z3028 121)⟩,⟨Z496,(R u57 Z1254 57),Z2217,Z3418⟩,⟨Z705,(R u62 Z1518 62),Z2425,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z962 u27 27),Z1791,(R u120 Z2792 120)⟩,⟨⟨Z373,Z4123,Z373,Z373⟩,(R u85 Z1112 85),Z2011,(R u57 Z3124 57)⟩,⟨(R u15 Z517 15),(R (R Z1313 u58 58) u154 154),(R Z2270 u100 100),Z3517⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1561 15),Z2560,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1012 u148 148),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z576,(R (R u91 Z1390 91) u92 92),(R u101 Z2320 101),Z3613⟩,⟨Z816,Z1620,Z2613,Z3930⟩⟩,⟨⟨⟨Z158,(R Z4070 u48 48),Z158,Z158⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨Z475,(R u120 Z1215 120),Z2160,(R u128 (R Z3313 u126 126) 128)⟩,⟨Z613,(R u85 Z1490 85),Z2370,Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),Z2656,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
