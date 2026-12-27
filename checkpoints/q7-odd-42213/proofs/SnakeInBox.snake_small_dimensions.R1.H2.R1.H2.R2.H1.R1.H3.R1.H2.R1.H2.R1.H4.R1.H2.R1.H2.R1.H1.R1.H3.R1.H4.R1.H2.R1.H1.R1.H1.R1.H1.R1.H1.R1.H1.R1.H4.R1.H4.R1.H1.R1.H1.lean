import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2695391 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 8781650092566125265038) (lf 2023655)) (node (lf 11610988677) (lf 1466419) (lf 6107586587) (lf 3408153)) (node (lf 14429659287) (lf 68723839311917) (lf 1585320401457348640) (lf 3408215)) (node (lf 123705863905425) (lf 125908377182341) (lf 132507057823949) (lf 105563317338136))) (node (node (lf 13221568645) (lf 1433647) (lf 14027432081) (lf 1711436586065559612)) (node (lf 1543675923) (lf 1387141674136125460) (lf 105181121531399715726983244) (lf 3506473)) (node (lf 720660063086346376) (lf 16980123837) (lf 15504023779) (lf 3539297)) (node (lf 125905424130181) (lf 13356277897) (lf 7449927759) (lf 1884262))) (node (node (lf 9597689991) (lf 8781505959783715618958) (lf 14295916691) (lf 1720442135247568958)) (node (lf 46732801155093) (lf 1107989974287270038) (lf 15101305037) (lf 3178813)) (node (lf 14832279693) (lf 105565935583406) (lf 1612349146651181126) (lf 3285391)) (node (lf 127005338443943) (lf 14631420108) (lf 1657386792662171696) (lf 127005338443943))) (node (node (lf 9731907719) (lf 62126769446929) (lf 120960574849172) (lf 3260675)) (node (lf 14295408773) (lf 4228341811) (lf 6376087639) (lf 3342663)) (node (lf 4362346521) (lf 9445602264933595545776) (lf 132506789388457) (lf 3375485)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 1007667) (lf 92919941079177)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 62128917192781) (lf 8389615707)) (node (lf 1140973575) (lf 1482931) (lf 16846151899) (lf 3522841)) (node (lf 1253401) (lf 11658900734477227950124) (lf 141302345490653) (lf 3539287)) (node (lf 29140078370853) (lf 56630687883271) (lf 139104127590605) (lf 1376296))) (node (node (lf 13221666949) (lf 7449485359) (lf 16175079633) (lf 139105067180253)) (node (lf 10403094675) (lf 101716973740197) (lf 12839492372788973043788) (lf 3244331)) (node (lf 828750302635262088) (lf 16980091053) (lf 1603340847750594628) (lf 3424613)) (node (lf 810742502202318980) (lf 114362498449544) (lf 132507192058063) (lf 810742502202318980))) (node (node (lf 11208351879) (lf 62125695688745) (lf 981902380739747986) (lf 141304224686273)) (node (lf 99516071190675) (lf 12953526453) (lf 16980353237) (lf 3408193)) (node (lf 990895282853200012) (lf 11806208975238779502624) (lf 9076870068535266394310) (lf 3441009)) (node (lf 15503581351) (lf 7315529805) (lf 141303419363565) (lf 15503581351))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 1540278906820018198) (lf 3350935)) (node (lf 1677910035) (lf 16845873339) (lf 778327) (lf 3260747)) (node (lf 6510092321) (lf 9445602263833815416992) (lf 1941613) (lf 3473789)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 1666398938913718322) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 11879686285) (lf 12396716465226540220432) (lf 16980599003)) (node (lf 113811198713999) (lf 1466515) (lf 1810525) (lf 3359007)) (node (lf 10330320810210796666888) (lf 12685107381) (lf 1153045214564942032) (lf 3293533)) (node (lf 55528088969221) (lf 15503843527) (lf 1135039063399170220) (lf 123159530176596))) (node (node (lf 1006706695) (lf 7449468943) (lf 1728595) (lf 1153060609606910140)) (node (lf 14161240211) (lf 846777897163571348) (lf 15101305051) (lf 3227955)) (node (lf 14698111123) (lf 4362592315) (lf 1603340847750348836) (lf 3408231)) (node (lf 1026919682631049348) (lf 127557309071496) (lf 131957436235982) (lf 1026919682631049348))) (node (node (lf 1122313) (lf 35737416605737) (lf 1531274456545771540) (lf 141304157569216)) (node (lf 117110136283283) (lf 12953526425) (lf 6510338139) (lf 3522881)) (node (lf 6375858209) (lf 1441187618913386528) (lf 9076870067985174806694) (lf 3539313)) (node (lf 1384489) (lf 14027432133) (lf 132507057660081) (lf 1384489))) (node (node (lf 11342520453) (lf 132503030833321) (lf 1108007568553951382) (lf 3547567)) (node (lf 47830433718279) (lf 16845856923) (lf 123160269373654) (lf 3211601)) (node (lf 53330676293649) (lf 1459212463857246212) (lf 68727060930637) (lf 3383707)) (node (lf 385069) (lf 7449731087) (lf 2056419) (lf 385069)))) (node (node (node (lf 4630814725) (lf 15906218149) (lf 132506252353743) (lf 2072701)) (node (lf 7674566190327676371080) (lf 33538661834773) (lf 53332555767885) (lf 3375401)) (node (lf 1261025489527668744) (lf 12953559221) (lf 1153045214430625952) (lf 3440993)) (node (lf 95119098552453) (lf 15503777927) (lf 62129856897103) (lf 123159664394326))) (node (node (lf 1543626759) (lf 12819226791) (lf 6107619411) (lf 7449862207)) (node (lf 46730922074131) (lf 12819308711) (lf 123709890928845) (lf 3473717)) (node (lf 14832378011) (lf 516155) (lf 1062975421309026468) (lf 3178861)) (node (lf 56627600613383) (lf 181425459019852) (lf 62129856946225) (lf 56627600613383))) (node (node (lf 22541666164741) (lf 62126769446957) (lf 120960574963908) (lf 3187075)) (node (lf 99516071190661) (lf 864792845361676440) (lf 6510338135) (lf 3293509)) (node (lf 10551960982613844508686) (lf 106115557171361) (lf 16175145191) (lf 3252619)) (node (lf 1333091880732508196) (lf 15906480325) (lf 9445818464106941382832) (lf 1333091880732508196))) (node (node (lf 11342651529) (lf 106114751733905) (lf 1794139) (lf 3244303)) (node (lf 10268893331) (lf 68723839311931) (lf 1843297) (lf 3473749)) (node (lf 12953329809) (lf 15369674949) (lf 13429734148748914294828) (lf 3506559)) (node (lf 1532077) (lf 14966972615) (lf 1859763) (lf 1532077))))) (node (node (node (node (lf 141838207991812) (lf 4094042157) (lf 1712209) (lf 2023639)) (node (lf 13758472325) (lf 3959857203) (lf 14967087323) (lf 3424537)) (node (lf 14429642899) (lf 68723570810925) (lf 12986944728738600452128) (lf 3424599)) (node (lf 123708011454617) (lf 1026937276964839556) (lf 132507057823917) (lf 116558433779736))) (node (node (lf 11074117765) (lf 3288719399) (lf 132506252353741) (lf 14020088513050138345532)) (node (lf 1812127763) (lf 1387137825643986964) (lf 12839366271999406669900) (lf 3522857)) (node (lf 828750302635278484) (lf 12685058221) (lf 15436906723) (lf 3228003)) (node (lf 125906229502117) (lf 15637995657) (lf 7449927727) (lf 1966192))) (node (node (lf 10134560903) (lf 1450033) (lf 14698602707) (lf 210014103650366)) (node (lf 46732801122309) (lf 1107986675349635222) (lf 16980386013) (lf 3326269)) (node (lf 846764701211852940) (lf 1581121) (lf 1612349146651181094) (lf 3342703)) (node (lf 11342766215) (lf 1679437) (lf 13577312605488510795824) (lf 11342766215))) (node (node (lf 92919001325703) (lf 91882494582086001678942224) (lf 1761367) (lf 3293443)) (node (lf 14295670933) (lf 94905178124558541550665754) (lf 6376087639) (lf 3162443)) (node (lf 6509830169) (lf 9445602264933595545760) (lf 15638241449) (lf 3391869)) (node (lf 101716168319113) (lf 1695823) (lf 811091) (lf 101716168319113)))) (node (node (node (lf 9798992004) (lf 7315365933) (lf 53331750395921) (lf 8389615675)) (node (lf 3154255887) (lf 12550840499) (lf 14967070875) (lf 3244315)) (node (lf 18143619768341) (lf 106115557187765) (lf 141302345490641) (lf 3178845)) (node (lf 55528357437477) (lf 1468220762757849094) (lf 139104127590573) (lf 1474612))) (node (node (lf 13221798021) (lf 4228243495) (lf 15101206673) (lf 141304224653533)) (node (lf 14161191059) (lf 103916265447589) (lf 12839492374438441812044) (lf 3309867)) (node (lf 1269787) (lf 9298023808194401697964) (lf 1603340847750594596) (lf 3457381)) (node (lf 1026919682631073957) (lf 1044949476048404616) (lf 132507192058031) (lf 1026919682631073957))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1744981) (lf 141304224555201)) (node (lf 117108257235091) (lf 12416622761) (lf 16980353229) (lf 3440961)) (node (lf 990895282450497676) (lf 1441187619047702576) (lf 9076870068535266394278) (lf 3457393)) (node (lf 127005338427527) (lf 6241755205) (lf 141303419347177) (lf 127005338427527))) (node (node (lf 9731907717) (lf 132504104607919) (lf 1540282755446259734) (lf 3416479)) (node (lf 47830433718291) (lf 12819325083) (lf 778319) (lf 3293515)) (node (lf 35736342700049) (lf 1613893) (lf 68727060930661) (lf 3506557)) (node (lf 8560118005452542083208) (lf 5436465167) (lf 2056439) (lf 8560118005452542083208)))) (node (node (node (lf 4630585349) (lf 15906250925) (lf 15101206735) (lf 16980598971)) (node (lf 95667176464518) (lf 12550824083) (lf 53332555817045) (lf 3522847)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 1013431976714698912) (lf 3318163)) (node (lf 55528894341157) (lf 13893165191) (lf 1135037413527748780) (lf 126458065109076))) (node (node (lf 1543577607) (lf 11879702695) (lf 5839167571) (lf 1153060609606779068)) (node (lf 7748434236364146507923) (lf 828761849185206420) (lf 139103053766869) (lf 3375413)) (node (lf 14698373275) (lf 4362592303) (lf 1062977070778040516) (lf 3424615)) (node (lf 1368103) (lf 647245) (lf 131957436039342) (lf 1368103))) (node (node (lf 13745036271623) (lf 26941055115281) (lf 1531270608053633044) (lf 141304157438144)) (node (lf 10268876933) (lf 12416524441) (lf 6510338139) (lf 3547567)) (node (lf 6375858199) (lf 141300197744829) (lf 132506789404901) (lf 3359091)) (node (lf 26940786663461) (lf 14832771277) (lf 9445818464107210014928) (lf 26940786663461))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1108003719927611542) (lf 3383707)) (node (lf 5838659603) (lf 9224227824150620029082) (lf 123160269373646) (lf 3375445)) (node (lf 10805780625) (lf 1459221259950268420) (lf 68727060930605) (lf 3408255)) (node (lf 483375) (lf 14027448519) (lf 2056403) (lf 483375)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 123709085573265) (lf 68726792364093)) (node (lf 7674638256168252850316) (lf 29140480991253) (lf 68725987057749) (lf 3408169)) (node (lf 101715094446217) (lf 139101174472885) (lf 1859683) (lf 3473761)) (node (lf 125905692598437) (lf 127008023044231) (lf 62129856897071) (lf 1753174))) (node (node (lf 2617434119) (lf 16040452263) (lf 5839151123) (lf 210014909087838)) (node (lf 46732801122323) (lf 12416508055) (lf 139103322218709) (lf 3506485)) (node (lf 14832378005) (lf 516143) (lf 1062977070777794724) (lf 3309933)) (node (lf 1324083581899038726) (lf 1695949) (lf 62129856716849) (lf 1324083581899038726))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 120960574963860) (lf 3195139)) (node (lf 117108257235077) (lf 4228358203) (lf 6510338127) (lf 3342661)) (node (lf 10551960982613844475918) (lf 141300197695665) (lf 132506789404841) (lf 3449251)) (node (lf 1333088032240467976) (lf 13758931085) (lf 9445818463007429755056) (lf 1333088032240467976))) (node (node (lf 9731940485) (lf 132504104607913) (lf 6376104027) (lf 3178773)) (node (lf 118207768879251) (lf 68723570860085) (lf 53332690051153) (lf 3490133)) (node (lf 15100813457) (lf 14295801989) (lf 13429788193594314162220) (lf 3539327)) (node (lf 1532079) (lf 16040714439) (lf 1728691) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 7315267629) (lf 62128917192783) (lf 2056315)) (node (lf 13758734477) (lf 3557187603) (lf 16846135515) (lf 3473689)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 1585320401457250336) (lf 3473751)) (node (lf 123708011454609) (lf 1630279) (lf 139104396091597) (lf 117657945423896))) (node (node (lf 13221601413) (lf 4228259887) (lf 123709085556881) (lf 1711436585126035516)) (node (lf 5570224147) (lf 11363464594523139899412) (lf 12839492374438441861204) (lf 3162411)) (node (lf 828746454143238280) (lf 139100905971885) (lf 1876069) (lf 3375461)) (node (lf 125905692565637) (lf 15638077577) (lf 7449731119) (lf 2064508))) (node (node (lf 11208302727) (lf 35737416622121) (lf 14430134419) (lf 1720442135247568958)) (node (lf 10182836929063844724740) (lf 1107989974287171734) (lf 139103053717709) (lf 3350935)) (node (lf 990879889287708812) (lf 35738356260913) (lf 1612345298024710182) (lf 3375473)) (node (lf 15503532199) (lf 5436448837) (lf 1657386792661942320) (lf 15503532199))) (node (node (lf 10268778631) (lf 106114751783081) (lf 1540282755446358086) (lf 3318163)) (node (lf 117110136283269) (lf 12819341499) (lf 778331) (lf 3195211)) (node (lf 4362346513) (lf 9445602264933595480224) (lf 16175145129) (lf 3416479)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 811059) (lf 6789194545579406164104)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 62128917192721) (lf 1007707)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 14698569883) (lf 3277083)) (node (lf 18143619751945) (lf 12953559227) (lf 141302345490593) (lf 3195229)) (node (lf 29139809902597) (lf 1468229558850871302) (lf 130307497500845) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 16174948497) (lf 139104127525053)) (node (lf 10403111059) (lf 101716973625493) (lf 123709890978005) (lf 3326251)) (node (lf 1270064576834265106) (lf 1564735) (lf 1603336999258325028) (lf 3539301)) (node (lf 1026915284316102788) (lf 127556637982856) (lf 132507191861423) (lf 1026915284316102788))) (node (node (lf 13356032135) (lf 62126769446959) (lf 51132995510293) (lf 141303419248833)) (node (lf 12147925139) (lf 12416622745) (lf 1826911) (lf 3473729)) (node (lf 990895282853150860) (lf 1441187619047702560) (lf 9076843046387410583718) (lf 3482023)) (node (lf 15503515783) (lf 7315497029) (lf 141303419347153) (lf 15503515783))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 1108007568553951430) (lf 3449251)) (node (lf 1677910023) (lf 16845889723) (lf 123710025195735) (lf 3342667)) (node (lf 53328528744465) (lf 55531042086981) (lf 62129722662989) (lf 3539325)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 2023635) (lf 8560118009301034123400)))) (node (node (node (lf 2483200005) (lf 12684992677) (lf 16174948559) (lf 16846119099)) (node (lf 113261375774854) (lf 1482805) (lf 68725987057755) (lf 3211559)) (node (lf 1261021641035644936) (lf 16980091067) (lf 1153045214564941984) (lf 3375457)) (node (lf 55528894275589) (lf 15503909063) (lf 1957999) (lf 131955623329876))) (node (node (lf 2617319431) (lf 12819243183) (lf 6107603027) (lf 1139548160517701820)) (node (lf 1220629) (lf 846776247694688404) (lf 14832853205) (lf 3391797)) (node (lf 119859250946194) (lf 4362592303) (lf 1062977070778040484) (lf 3457383)) (node (lf 25841275035655) (lf 745549) (lf 1974385) (lf 25841275035655))) (node (node (lf 22541666164743) (lf 62125695672361) (lf 12544200348022960848916) (lf 141303352131776)) (node (lf 12147957909) (lf 106115288703129) (lf 53332690001999) (lf 3178821)) (node (lf 10551960966120767406094) (lf 141300197744817) (lf 15638257893) (lf 3391859)) (node (lf 26940786647049) (lf 15906513101) (lf 8892402629997261095088) (lf 26940786647049))) (node (node (lf 10268844169) (lf 132504104607917) (lf 1108007568553853078) (lf 3178761)) (node (lf 5838659591) (lf 1548349) (lf 123160269340878) (lf 3391829)) (node (lf 12953329817) (lf 14295867589) (lf 68726792429645) (lf 3441023)) (node (lf 163831125229612) (lf 14966989007) (lf 2056371) (lf 163831125229612)))) (node (node (node (lf 10000343173) (lf 15906218125) (lf 15101206733) (lf 1711436586065690716)) (node (lf 7674638256168252833928) (lf 33538661720085) (lf 68725987057741) (lf 3424553)) (node (lf 101715631349897) (lf 12953559213) (lf 6913040483) (lf 3490145)) (node (lf 99517145063557) (lf 1035945575865442438) (lf 7584211023) (lf 1835104))) (node (node (lf 4764917767) (lf 16040583343) (lf 14430150867) (lf 210014909087806)) (node (lf 29138736029701) (lf 855785096216887446) (lf 15101305045) (lf 3522869)) (node (lf 12684894349) (lf 12953575611) (lf 1892455) (lf 3342701)) (node (lf 1324114368627269638) (lf 1794253) (lf 62129722499121) (lf 1324114368627269638))) (node (node (lf 9739988966106397196292) (lf 62126769446953) (lf 117112082825364) (lf 3227907)) (node (lf 117110136316053) (lf 4094124059) (lf 6510338127) (lf 3211591)) (node (lf 1318945) (lf 141300197695649) (lf 15638257833) (lf 3187075)) (node (lf 1333091880732508168) (lf 15906611405) (lf 1007715) (lf 1333091880732508168))) (node (node (lf 11611021453) (lf 132504104607889) (lf 6241869907) (lf 3293463)) (node (lf 10268893319) (lf 35738221977645) (lf 53332555735073) (lf 3539285)) (node (lf 15101075617) (lf 15369543813) (lf 13429788191944442740780) (lf 1179664)) (node (lf 12483674284) (lf 16040845519) (lf 1126035161941164210) (lf 12483674284))))) (node (node (node (node (lf 1204357) (lf 4094009381) (lf 53331750412305) (lf 1024123)) (node (lf 918828891648401540) (lf 1378133375302656018) (lf 14967070931) (lf 3490073)) (node (lf 963853893275631750) (lf 11658900736126696767532) (lf 1585320401323032608) (lf 3490135)) (node (lf 1351717) (lf 56630687948871) (lf 139104396091565) (lf 1245208))) (node (node (lf 11074183301) (lf 3288719375) (lf 132505178579089) (lf 141304224768237)) (node (lf 10134659219) (lf 1387141674136010772) (lf 12839492374438441861196) (lf 3195179)) (node (lf 828750302635278472) (lf 16980091061) (lf 59930162274341) (lf 3391845)) (node (lf 125906229436549) (lf 127557309087940) (lf 13503521126143398363182) (lf 125906229436549))) (node (node (lf 13355786375) (lf 26941189333009) (lf 14698569875) (lf 141304224686305)) (node (lf 10268876947) (lf 1107989973884518550) (lf 14832804045) (lf 3375425)) (node (lf 990895282853200020) (lf 35738356260897) (lf 1612349146650951718) (lf 3408241)) (node (lf 127004935774343) (lf 6241787981) (lf 1657386792527724592) (lf 127004935774343))) (node (node (lf 11342520455) (lf 132503030849705) (lf 1540282755446358038) (lf 3326211)) (node (lf 1237015) (lf 12685107355) (lf 6376054863) (lf 3244363)) (node (lf 6509830161) (lf 9445602264933327044768) (lf 1080992019110461608) (lf 3441021)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 679987) (lf 8560118009301034123428)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 12396644407632502292496) (lf 1007675)) (node (lf 113809185431687) (lf 1532083) (lf 9224371956933029675162) (lf 3326235)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 141302345375905) (lf 3277149)) (node (lf 55528894308389) (lf 14430101703) (lf 1080994217999302828) (lf 1572928))) (node (node (lf 1105927) (lf 7449600047) (lf 132506252353681) (lf 1153060609606910172)) (node (lf 14161207443) (lf 846777897163571364) (lf 139103322218715) (lf 3211569)) (node (lf 12550627475) (lf 4362592315) (lf 13134568224772871192612) (lf 3359079)) (node (lf 1026919682362613892) (lf 127557309087880) (lf 131407143362735) (lf 1026919682362613892))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 1531274456545771588) (lf 141304157569248)) (node (lf 14295408787) (lf 12953526441) (lf 53332690034775) (lf 3506497)) (node (lf 4228128791) (lf 1441187619047604256) (lf 9076870068535266164902) (lf 3506545)) (node (lf 1035923583082487942) (lf 7315628109) (lf 141303419347121) (lf 1035923583082487942))) (node (node (lf 10268778629) (lf 97318390276241) (lf 999917328870719638) (lf 3514795)) (node (lf 5838675991) (lf 12550824091) (lf 123710025162959) (lf 3178833)) (node (lf 53330676293657) (lf 55531042021381) (lf 62129722662957) (lf 3359103)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 2023603) (lf 8560118009301034107016)))) (node (node (node (lf 4630683653) (lf 11611185293) (lf 14027448465) (lf 138555311210682)) (node (lf 6493974569610265067656) (lf 33538661834789) (lf 68725718605909) (lf 3227943)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 1153045214564843680) (lf 3408225)) (node (lf 99517413531813) (lf 14430036103) (lf 7584211047) (lf 1736788))) (node (node (lf 4764803079) (lf 16040468655) (lf 5704933395) (lf 1153060608667254972)) (node (lf 29138736029715) (lf 846777897163456660) (lf 16980353243) (lf 3424565)) (node (lf 12684894363) (lf 532543) (lf 1044961022799544484) (lf 3506535)) (node (lf 56628003282983) (lf 745551) (lf 62129856946257) (lf 56628003282983))) (node (node (lf 13745036271621) (lf 35737416605713) (lf 1531274456545656852) (lf 3162371)) (node (lf 14295441557) (lf 106115288604825) (lf 6510338135) (lf 3227973)) (node (lf 10551960982613844508694) (lf 141300197744801) (lf 128108608659625) (lf 3506547)) (node (lf 10920688686960707141640) (lf 14832738501) (lf 9445818464107209818288) (lf 10920688686960707141640))) (node (node (lf 11342585993) (lf 132503030833297) (lf 9076798001593970114710) (lf 3211535)) (node (lf 10256777027746147745798) (lf 35738222026805) (lf 122610177982670) (lf 3424597)) (node (lf 15100813465) (lf 15369609413) (lf 68726792429613) (lf 3473791)) (node (lf 1433773) (lf 16040730831) (lf 1859795) (lf 1433773)))) (node (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 16174948557) (lf 1711436586065690684)) (node (lf 1204243) (lf 1387141674136125476) (lf 68725718556749) (lf 3457321)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 194620404039779) (lf 3514795)) (node (lf 125906229469349) (lf 14027382981) (lf 7584210991) (lf 1867876))) (node (node (lf 4765048839) (lf 16040452239) (lf 14698586323) (lf 210014908956734)) (node (lf 46730922074117) (lf 1107989974287270054) (lf 139103322218701) (lf 3391803)) (node (lf 14832377997) (lf 12953575599) (lf 61029808365639) (lf 3211631)) (node (lf 11745435815) (lf 1794255) (lf 1657386792662171728) (lf 11745435815))) (node (node (lf 9740061023700435124228) (lf 62125695639569) (lf 990909030104334484) (lf 3252619)) (node (lf 12147925125) (lf 8254890043) (lf 794719) (lf 3227975)) (node (lf 2214797329) (lf 7121298999747529801888) (lf 16175145189) (lf 3219847)) (node (lf 1333091880732491784) (lf 15906480269) (lf 1007699) (lf 1333091880732491784))) (node (node (lf 13758505101) (lf 8855301943827497320616) (lf 6241869851) (lf 3375385)) (node (lf 118207768879239) (lf 68723839311925) (lf 1585320401457348688) (lf 3359063)) (node (lf 106113677861009) (lf 125908377247941) (lf 139104396091621) (lf 92369177608216)) (node (lf 1417261) (lf 16040714383) (lf 16577781975) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9e1c384d508c9 0xbd43d4c4c90c69 0xaf42f782c48f57 0x1a0c3ad8718857b) (w 0x126c0898501058b 0xa2416047198182 0x37c0ce82b68f5b 0x1ec6303863e8f5f)) (q (w 0x50a3d9c43308cd 0x113a0a1c215042e 0x18fa3dac61d0bbe 0x1d9439347b78bbe) (w 0x11aa3ddc7470f73 0x1ef633f86730dfe 0x1f0626c87bf822e 0x11aa3e1c3db010d))) (q (q (w 0x30415047c589b2 0xc6416a82b08f8f 0x1f2e3b886fe8f93 0x1c5c3e6c7650ec5) (w 0x1f46280861d0f9f 0x152a3e9c575093a 0x18f23eac5ef0bf2 0xb9c09a47d78b2e)) (q (w 0x19fa3ecc145029a 0x1f7623387db8f96 0x116a3efc5e708cd 0x1f8e31787e18be6) (w 0x1dba3f2c43308a1 0x1fa63b087e78ee2 0x181c27486210c7e 0xad40f182b08fd7)))) (q (q (q (w 0x11bc2f6847483c7 0x11d6277838f08df 0x3943f6c37b08b9 0x18743e687468fdf) (w 0x3bc3e247f18b7e 0x19cc3b786428f8b 0x1fd606e845a8fe7 0x1fde1a487f30d8d)) (q (w 0x1fe637f87710de5 0x1b923fdc7650d91 0xb5c3c447fd8ebe 0x1dc438a42d78f1e) (w 0x1414400c76f0fff 0x11943fc84529007 0x19cc3a985e8900b 0x19cc3b7863e8ea7))) (q (q (w 0x1d6c35b48078d8e 0x202e3af86a69013 0x203639a874d0e09 0x203e339876f0c75) (w 0x1c5c408c7650de9 0x20562b185329027 0xb5c3bf82cf0f01 0x1e063ff86fe8eff)) (q (w 0x1fcc38a47ff88ca 0x20661ca854c902f 0x1ad240dc71f0e39 0xe54239481d8ff6) (w 0x2086303863a903f 0xa8a411c75b0ded 0x209637d866f0d76 0x18fa413c5df0c75))))) (q (q (q (q (w 0xdd422c48299006 0x20b6303863c9057 0x1b1a417c6c906a1 0x1b1c1a748318ee2) (w 0x18f4419c76f0ce6 0x1b2c40482a6906b 0x17bc15848378692 0x20ee13681fc9073)) (q (w 0x146241ec37508c1 0x178431d483f8852 0x210e3b887449083 0x3743cb48458e5e) (w 0x15fc31b48478f16 0x1996332867c9093 0x1d1a33ec5f50c61 0x1c4c375484b8eca))) (q (q (w 0x21360fa83b90d56 0x344427c28d0561 0x214e1cb800a90a3 0x1ab60fa86690d59) (w 0xb0242ac1c30579 0x179429648578522 0x216e193863290b3 0x7f242ec38508c9)) (q (w 0x165c321485f8c26 0x218e264845a90c3 0xf461d683d1075d 0x1ad2432c20d03f9) (w 0x161431b48678eca 0x209422948698996 0x1cac3a686f890d7 0x1182436c52d08a6)))) (q (q (q (w 0xdd4263886f819e 0x21ce148800a90e3 0xac243ac6010a9d 0x38c43bc289064e) (w 0x21ee418876e90f3 0xd4243ec8330c85 0x165c3f8487f903a 0x1bea440c6070ad6)) (q (w 0x15a431b48838e3e 0x221e3b8872e910b 0x174a444c60d0c7d 0x17ec161488b8afe) (w 0x178431f488d8bda 0x2246308848e911f 0x7d2449c5e708a5 0x210c3b746ab8d56))) (q (q (w 0x190c44ac5c51087 0x2266261885a912f 0x18041cc88730585 0xf5c1e04873838a) (w 0x14641fc84831137 0x4c4247489d8a2e 0x1654321448f888e 0x18fc2f082a2913f)) (q (w 0x19cc335876f0d6a 0xb0a3b7c6c70d92 0x9ec0f648a18c06 0xc841b448a38aca) (w 0x20243b348a582ea 0x229e3ad87669013 0x22a615388090c41 0x63c12e887f054d)))))) (q (q (q (q (q (w 0x20f6263883c9157 0x1882456c0750241 0x1fa430f48af8c0e 0x1fee3fd87629163) (w 0x1d9434d48b3869a 0x34c09448b58d6a 0x1a743ad86ca916f 0x22ee1bc85369173)) (q (w 0x1bfc45ec4d708c9 0x1ff439f48bf8ce6 0xcd439fc5a70772 0x23063ad87028ffb) (w 0x231623288c38eea 0x5a4463c337069d 0x232e3ac865c9193 0x1642466c0030d52))) (q (q (w 0x233e29985370432 0x1644109821903dd 0x1a763ad869c91a3 0x232c37348d38e92) (w 0x1882465c3b90006 0x1d6437348d58f9e 0x236614482b291af 0x14ca45fc8bf0de5)) (q (w 0xca40fe48db8b12 0x63c29648dd862a 0x2386400863e91bf 0xcdc0b484df1051) (w 0x199e33486669053 0x14a2334c28d0165 0x1bd4393844f0bc6 0xa3c2fe47278cd6)))) (q (q (q (w 0x239640d84fe91c7 0x1c1a473c7cb0ec1 0x33442748e98e3e 0x23ae0668876909f) (w 0x762476c6050c7d 0xa3c0fe48ef831e 0x23ce06f887691e3 0x140431083470f61)) (q (w 0x19b438a87610eea 0x119437f87030ce6 0x19ce24d86070866 0x14c2381c6070c39) (w 0x1f3c28348f5831e 0x23de19e83628f9f 0xd323ffc7ff0a01 0x140247cc2a1103a))) (q (q (w 0x1fec30f48d591aa 0x23f617f835111f7 0x1f060b180ef0f81 0x1412344c6710d11) (w 0x208c3b348ff881a 0x18842ef84509203 0x19b433787670df6 0xa35bc6b70d76)) (q (w 0x114232ec65f0cba 0x1d9c2f3866d0dee 0x197e35b86210542 0x19b621988bf08a1) (w 0x76a37bc5e708a1 0x8cc1b246fb8366 0x137c28048bf8472 0x241602d81169207))))) (q (q (q (q (w 0x241e06082ff0cbd 0x24260e488f10581 0x1a8a485c289055d 0x7040fe46a38ce2) (w 0x19c633886bc921b 0xa82466c8cd03e9 0x30435bc5e10d6e 0x7d2483c90705fe)) (q (w 0x240422846a98d52 0x177c30e49018c3a 0x1bcc3b08451121f 0x17842f389009223) (w 0x1b9e37383b89227 0x7f2185c30b03f9 0x1d2a191c3230622 0x245638d874b8e9a))) (q (q (w 0x1a0248bc5070b8e 0x23ba48cc6b50eca 0x1ee434d491b84ba 0x247e10a82b0923b) (w 0x87a490c0c10545 0x1ec0a6492380fa 0x249e2c58534924b 0x195e32c86570005)) (q (w 0x196633586f508a1 0x1a1434fc74d0d3d 0x24a607781128deb 0x19ca495c4331179) (w 0x39c235467389ae 0x1a0e3ad8682925b 0xa3c179492f8d96 0x24ce36588c69263)))) (q (q (q (w 0x75a3ffc4d70ffd 0x24641514935830e 0x20c437f49198232 0x24de26b85009063) (w 0xd44367866f0e3a 0x19ac3b1861c8cdf 0x24e605e81188e3b 0xa8449dc5e10c41)) (q (w 0x19ae33586b50ec6 0x141235ac6c90699 0x118249ec46b0f02 0x181c311493f8702) (w 0x250609783408c47 0x23224a1c7710d31 0x251637f87710d8e 0x17f24a3c56b0c39))) (q (q (w 0x187a177c2f105de 0xcaa178c5730606 0x1e409442e785ce 0x252612d83508657) (w 0x7f2185c3170615 0x1702186c30d063a 0x252e31d831d9086 0x11824a6c59f0492)) (q (w 0x1a8c0ec494f86d6 0x13a419b863e92a3 0x25562f2852a92a7 0x1af439489578546) (w 0x1db43b386d30eb6 0x179422682a28d7b 0x1c9430e852b0a62 0x15ac0c787610d66))))))) (q (q (q (q (q (q (w 0x11a42f1854092b3 0x17d410682ae92b7 0x18ea4aec2130c62 0x225431d495f8b2e) (w 0x25863ad8774912b 0x6f40fa880b0d29 0x7dc0fc83409017 0x1c002810692c7)) (q (w 0x229e453872892cb 0x13b423649678c3e 0x111423949698886 0x2a4b5c6030206) (w 0x177430e496d8206 0x1bfe4a186fe92df 0x1fe63d987f908a1 0x1c1c2a3871f0e6d))) (q (q (w 0xa2c0d682ae8e0f 0x134161497183f2 0x9c00549738096 0xa24158890b014e) (w 0x25de1fd85b292eb 0x25e62d085a31099 0x1d224bdc5210a95 0x150c39985c10eb6)) (q (w 0x25f63dd85c08e93 0xc324bfc5970a81 0x26061b38369067e 0x9ac0fe830d11ed) (w 0x170247bc98104ea 0x1c1c23249838b2e 0x17742a047078b2e 0x12fc20e8518930b)))) (q (q (q (w 0x1ca63ad8728930f 0x22524b0c9610e65 0x1d3439a48958c0e 0x106427785168e6b) (w 0x13b425885149313 0x1cbe4a1872e9317 0x187a4a1c06f116d 0xe142a8498d8ad6)) (q (w 0x1cae3a6872a931f 0x1d36093801d0245 0xcf419f827503f9 0xafa4c8c36306d2) (w 0x130c31949938392 0x265e19e81fc932b 0x1eca4ccc36b0751 0x16542a4499b9186))) (q (q (w 0x267e2bf8630933b 0x1e4e3ca85970f25 0x1532432c23510c9 0x8429b49a1808e) (w 0x26962fc82ae9347 0xc2a333c6670005 0xcfc18549a784d6 0xd024d4c36906ce)) (q (w 0xcdc3f549ab85ca 0x26b60d382b28fd7 0xb0a4d7c23b057d 0x8e614487ad0472) (w 0x7f23fbc5970fed 0x26c62f586130472 0x264a4d9c51d0a85 0x18043d649938c02))))) (q (q (q (q (w 0x1eb411c89aa936b 0x26de1cc83ae9357 0x1fda48fc91f0565 0xaf23fbc4e9066e) (w 0x17024dcc1b3065a 0x1b423b1c7631096 0x10bc04e46d18da6 0x212e011814c885f)) (q (w 0x13a44a988c308cd 0xac24ddc6071187 0xeba4d5c2891356 0x25a4dec4290ab2) (w 0x190a024c0450092 0x1d6c399409792c2 0x1d6e25d845a8e67 0x26fe2c083770a65))) (q (q (w 0x270618f830f03f9 0x15224cec3851339 0x10cc3fc49c38a42 0x1a4e36986928ff3) (w 0x26f2369c8b10f61 0x181c4a948b18732 0xee446b86d6937b 0x15ac2b888d786e6)) (q (w 0x26f419b8832938b 0x26a44d389909067 0x26a62f88538934f 0x13a43d849c78c5e) (w 0x8c10b81ac9393 0x9601287c29397 0x25723e1c0d50f91 0x180448447c9864a)))) (q (q (q (w 0x198e33180029213 0xa32dc65b0005 0x1a940fa40038cc2 0x7d635381f48cc3) (w 0xb8a143c6b1050d 0x1b8c1dc42e38d7e 0x1a9e37283b88d4b 0xee2358c6e90771)) (q (w 0x1bb41dc46bf8dd6 0x147e391851e8773 0x17a2371c7550bd1 0x1dc434845e98eae) (w 0xb8e3b282e28d23 0x1a1a371c7650dc5 0x1d7433046878e3e 0x1a963ae86a48cc3))) (q (q (w 0x196a372c75f0e19 0x1d7c0fa465b8ebe 0x1a9e3af86a683eb 0x1b5a34bc7590d2d) (w 0x1d6436f46d78eb2 0xa1e3ac82868dbf 0xa28fc7590a3d 0x1d0435840038e82)) (q (w 0x1b6638986d88d63 0x198a374c7130e21 0x1c4c35f46638e26 0x1a3e362868e8d7f) (w 0xaf2361c6c50d85 0x63c4ab46c59212 0x1bb62b485388dd7 0x1c360c78859053d)))))) (q (q (q (q (q (w 0x2a388c0651161 0x116c230844106f6 0xa0c46647138976 0xa840c6871f850a) (w 0x1ee43864723854e 0xdf41d8470d90ce 0x2a3a0c55f0852 0x1b223aac0fd01f2)) (q (w 0x255414f47578cd6 0x1db43b386710e52 0x1d660c7856b0c3e 0x7143aec6010a99) (w 0x163c10d86328ebf 0x11841ec85f30ecb 0x1dc625d87e308b6 0xeba3f1c36b08b9))) (q (q (w 0xaca42cc4290aca 0x18ba458c289033a 0x106428847658eca 0x2556220800a9213) (w 0x14aa469c8d30b8d 0x17744abc6b90e56 0x15ac0c78759053e 0x9a4139899692bb)) (q (w 0xd9a4cbc36906c6 0x124428049cd867e 0x1d642f0895c939f 0x41402482c28eb3) (w 0x9c15740498c06 0x25c64b8828b12bb 0x6444e8c6d506e1 0x101429585290d4a)))) (q (q (q (w 0x1774304849b093a 0x1d2c4c686250b8e 0x1b2436687b90f9a 0x274e12e856b06a2) (w 0xcd401a851d1015 0xd3c0ec81df0a56 0x1d9c36886a30e52 0x272c0a649d58eda)) (q (w 0x275430e49d7856e 0x25bc29549d58c0e 0x27524b7c7b90f9a 0xbe4180825d0ad6) (w 0x232a4e9c16f13a6 0x1ab24eac437086a 0xee41a785c1045e 0x1be430486d10e96))) (q (q (w 0x102448b49d98dfa 0xb6c42649db8ada 0xd3c21a818b0456 0x11440ef81dd06a2) (w 0x1a0c408869f0d96 0x10d608c86810d0a 0x178c15b81870a59 0x277622b844f016a)) (q (w 0x27724efc2190b1d 0x1d4a4eec8110f72 0x1544ea845113b2 0x2444489843500b2) (w 0xa8221ac56b04ba 0x244643388111126 0x18dc319821310bd 0x197e35b865e90bf))))) (q (q (q (q (w 0x1ade0db81b91199 0xac401382190359 0x18dc31985f5055e 0x27660d981d89227) (w 0xa2448582bf030e 0xa2c4b882b093c3 0x9cc13481fc92e3 0x2796196835e93c7)) (q (w 0xee2444c4d11111 0x199c4f3c4050812 0x163c2fa863493d3 0x272c03e807f056a) (w 0x15b42df49eb829a 0x16ee2dd864293db 0xc22269c4d30a01 0xd42184c6610d82))) (q (q (w 0x1a243a849ef84ba 0x27ce4f1877c93e3 0xb044fac10512e9 0x15f24fbc2890592) (w 0x14024fcc6bf0e76 0x134444489fb9002 0x3b433349fd8926 0x46408b80bf0172)) (q (w 0x3a408949ff8d12 0x1244ba4a018172 0x16c0d9877d0586 0x27840ef81d906ae) (w 0x242c0c382890c06 0x124c4f440498592 0x141402c805501d2 0x206c08c81130a02)))) (q (q (q (w 0x83402486a10d0e 0x272c01381ad016a 0xb2426f890b0562 0x1e5c0b181d10512) (w 0x124c26940498f36 0x1a86248888489a7 0x11424bac2c91215 0x1c5440887e70f6e)) (q (w 0x12444f0c5010e2e 0x8641b08637065a 0x2d401381ad0f92 0x58c26f82b1055e) (w 0x1240e882890592 0x280432e40498f2e 0x279c4ff805900aa 0x101434484d30dce))) (q (q (w 0x23b43194a038812 0x206c26f816f139e 0xd3c36386cf0fce 0x16d427c8655066e) (w 0x276a476c78f02de 0x12447649cf8932 0x27ac10e80248093 0x38c31a814d08be)) (q (w 0xad2476c5f50992 0x1324071814d1396 0x1c2c25448ed91da 0x38c22d49db8d4a) (w 0x10f4502c4c913d7 0x28261c983a8940f 0x116a415c4c51055 0x281c3cd4a0b81ca)))))))) (q (q (q (q (q (q (q (w 0x27dc3c740498092 0x27de301832d066e 0x1e844bfc51d12fd 0x122503c385072a) (w 0x1ac04e4049864e 0x105c04e4a0d80f6 0x284616482c0941f 0x18fa509c4090a0d)) (q (w 0x183c26f8a158672 0x1540768116942f 0x33409a81489433 0x124431a861102f2) (w 0x6b405a821913c2 0xac44b889cb004e 0xb244fb84df055e 0x1df40e8831b0512))) (q (q (w 0x58c12e878f04be 0xc6c0bc88ec9397 0x1dec349815691db 0x1e5c21e88ec93ef) (w 0x97c3be879b1396 0x16d4024825d0f1e 0x15ac294404983a2 0x272e303898c91db)) (q (w 0x279a50dc6c10609 0x141c30482df0d5a 0xda250ec6250c3a 0x126c4b74a1f8c9e) (w 0x1a9450d4a218ad6 0x1014204860905be 0x62c2e386250c3a 0x126c3e68a210ad6)))) (q (q (q (w 0xd3c1178a1c9437 0x15ac50d818b0b82 0x286e24d87cd1442 0x27aa50ec2890569) (w 0xccc1a74a23887a 0x289e3058620944b 0xc640bc82c9143d 0x1df412185b509f2)) (q (w 0x12412e878f04be 0x1c0e2b587029453 0x147406887e30a51 0xe541cb87a10016) (w 0x20823f1c43d0fde 0x280c3964a2b8fce 0x15ac510852b0e2e 0x62c1824a218bba))) (q (q (w 0xb7c14a83431442 0x18244f386c30c4a 0x15ac0b189170c3a 0x1d443668a1a860b) (w 0x27fc34d869f0e42 0x199c02a81b503ba 0x10d40c886ad0172 0xc143c789d30602)) (q (w 0x177430482df13ce 0x273c14a86250c3a 0x15ac0b18917080a 0x206c50141b58f4a) (w 0x245c0da876d0ed6 0x6d63d2856b02c6 0x11cc16fc10512d9 0x17042cb87a10bfe))))) (q (q (q (q (w 0x1da4394874b0fc6 0x10f43f787030ece 0x15ac3cd81b50f2e 0x28a402487a50f3e) (w 0x126c5118796836b 0x1e940da83058922 0x18f2024c0490f36 0x21da0dac2250452)) (q (w 0x58c48142258592 0x1a9439c857a886b 0x104435286ee8fc7 0x17fc1ca846c922f) (w 0xdc433386da92db 0xac24e7c0170db7 0x11c24e9c2890592 0xa1c35449ff887a))) (q (q (w 0xbe4513428785c2 0x151601e854485c3 0x8a611482231365 0x280e02c80bf0231) (w 0xdc22a2c03b0a89 0x4b40ac4a1b878a 0x45c074865a9443 0xc6c4854a239432)) (q (w 0xed42084a298592 0xf3c2984411876e 0x2e42544a2d8796 0x1b9c358865d0e1e) (w 0x28c62fa8632945f 0x28ce198860f0c7d 0x55a51ac3cf0a51 0xe542a44a37825a)))) (q (q (q (w 0xd3416e81589473 0x286432e86a9065e 0x14141f4863a85bb 0xa245084a3b89b6) (w 0x28f6015800a9423 0x1142510c2271441 0x207a052c0b9014a 0x1a1c0894a3f887a)) (q (w 0x46437a81de9483 0x290e196863e8deb 0x11ba0a9c1530225 0xf243934a45899a) (w 0xe145224727878a 0x291e307863c948b 0x1ed61e283c90f69 0x292635f873b0af1))) (q (q (w 0x1b9a2d3c7430b4d 0x100c1d747438dbe 0x293616281169497 0x293e12282510d55) (w 0x29462d581c90a95 0x274e18c80e313a5 0x1e6a529c33f06c1 0x22e40ee4a55860a)) (q (w 0xd143d848b9869e 0x1c5436887e7118e 0x137c28088d50e42 0xd163c78a550c0e) (w 0x295630182df08e1 0x180c1cb810508e5 0x122c1c7889a94af 0x2cc4b5845b08ba)))))) (q (q (q (q (q (w 0x295c005810301a2 0x10f43f7828914aa 0x2966368834c9137 0x213252dc8070699) (w 0xec49a4a339466 0x280c05a8a2f056a 0x1a0c34e81170232 0x24be4978118926b)) (q (w 0xfc4184860f0c81 0xcdc50082dd069a 0x1c8434986890da2 0x94412287150fce) (w 0x1b444638a2f852a 0x16444d87970e42 0x1b4434982dc94bb 0x1aa430786410ef6))) (q (q (w 0x15402c8a010cba 0x190619b8251048a 0xcdc32087f30cfd 0x14141f483eb10fa) (w 0x226c3cb833714ba 0x9141288a328c83 0x1c5436887e7069e 0x190448b85050e42)) (q (w 0x1e5c2498499066e 0x2782320c05b1136 0x23416e47f3866e 0x197433c824504a2) (w 0x1fcc05c8a5d118e 0x1c8436886890d26 0x15402d86410a02 0x1e3c1a284df00b2)))) (q (q (q (w 0x1e6c44d87970092 0x28bc3448a028c83 0x280416e46798e42 0x1b4434486931406) (w 0xfac19b86430ef6 0x94433c850507d2 0x62c0eb4679848a 0x39c16383090366)) (q (w 0x45c1968331066a 0x1a24351834f06a2 0x184c31a47f38da2 0xfa419b887c918f) (w 0x19e43f987210a0a 0x1e5c1448603052a 0x200c51946799136 0x96c1228251122e))) (q (q (w 0x28bc49a8932945f 0x1e942498499064e 0x19dc04649338512 0x94450c8a2305ba) (w 0x2943f9825b048a 0x1a4c40881171406 0x1c8438b86d10d12 0x190433c89330a02)) (q (w 0xa2426f889b0f2e 0xd143cf82950c06 0x2363c7879b0092 0x296296891d03b5) (w 0xb7624d89d30f2d 0xadc16181870df5 0x46408b80b501ce 0x1c8417a86890d46))))) (q (q (q (q (w 0xb2416e850111aa 0xb0a16ec6030512 0x1a7c0ed81b313ea 0x2d40c381190d0a) (w 0xa2416482251452 0xd163d2831b0c06 0x14a2320c6110781 0x15d41e2861d114e)) (q (w 0xce419d86aa8cef 0x187431f86630aee 0x1a243e687e71402 0x140439087170e2a) (w 0x19243d28607060a 0x269a182c89b0f2e 0x1e7c164830502f2 0x16c3be805500b2))) (q (q (w 0x181c16e43058f46 0x25b216ec305068a 0x165431d4305887a 0x152411d81fc8673) (w 0x161c2f886130a9a 0x1e6a1a2c6370c66 0x137c046804905ba 0x2361dd84f28093)) (q (w 0xb7620a841f0781 0x22ba024c1630091 0x184c31846799166 0x1fce4fd87b08df7) (w 0x197244dc92f069d 0x229e50c8a011406 0x137c459c60711a9 0x23ee47d834c91ab)))) (q (q (q (w 0x247626d84d10d7d 0x134626d84d10dcd 0x140244fc7e7113d 0x126c4f049338936) (w 0x9d413581fc926b 0x9d6162850484d7 0xe3c1e0496d8232 0x27d6068800a934f)) (q (w 0x1fba4fdc9150a05 0x1fec1a847ef887a 0x28661ca846e9407 0xf461e883830759) (w 0x288e1d78021074d 0x28be19b84df10f9 0x114252ec0d108b9 0xac2409c5011026))) (q (q (w 0x121430b495d92ba 0x26cc0e985c0890b 0x11ba52fc74b0a56 0x18ea530c397020a) (w 0x165c400c5011002 0xe0c1d44a638c0e 0x38c19182b094cb 0x299e1fb85b28647)) (q (w 0xd3a512c24b1449 0xfc1c54a698452 0xdcc36c873a94d7 0xf942a045798af2) (w 0x95c1a846d987d2 0x137626e85048e77 0x140a536c2ff0c3d 0x104c28b440b8816))))))) (q (q (q (q (q (q (w 0x165c30387f08a2f 0x165c303894a94df 0x29c625d84609297 0x2732539c57f0c5d) (w 0x264418789c104d6 0x29d608081229323 0x119a4d0c0451341 0x29e638a8a778f96)) (q (w 0x140253dc5df08cd 0x4042384a7994f2 0x2646324899094fb 0x11ca53fc0690251) (w 0x171a540c101111a 0x1940054a83881a 0xcdc26f8860950b 0x48c0218128950f))) (q (q (w 0x195c36a83729513 0x1f3e3e7862486e7 0xfb42cf860f1099 0x1f9c23286430c7e) (w 0x8f44d74a8b8f96 0x2a3621e8472935f 0x20a438a85df14ed 0x100c2eb4a778a0a)) (q (w 0x238428045d78ad2 0x2a3e060845091c3 0x1502548c59d0c75 0x23b2406c46b101a) (w 0x210c2df48ed8a3a 0x2a4e2cb895f1087 0x116254ac43d08b1 0x221c4ad4a9786f2)))) (q (q (q (w 0x10a42ed495b8f96 0x2a6e06f89ac9533 0x29e254ec51d0a55 0x2a7e24a84cf0872) (w 0x104c288835d0a25 0x290435d4aa189de 0x22de03688b69483 0x1442551c16711fd)) (q (w 0xdec2304aa58852 0xe442a44aa781c2 0x2aae20185129553 0x144a041c0830fb1) (w 0x28e2556c4ef0826 0x17fc2394aaf8bfe 0x2ace10c81a89563 0x4a255ac3210c6d))) (q (q (w 0x17fc40f4ab782ea 0x2ae61bc845c903f 0x216042858d043d 0x1cb22c6c31f0c61) (w 0x6c090495192a2 0x141200dc0d3029a 0x1c543bc834f0b76 0x1c243e588e90da2)) (q (w 0x11ca2ddc92b09ae 0xd3a1fcc47107f2 0x5841a74abb84b6 0x14a43dd85be957b) (w 0x1eee0b688fe8a53 0x10f455fc0d710c5 0x2b0e20a83b09583 0x144a562c5f30c65))))) (q (q (q (q (w 0x5841a64ac7883a 0x2b2e1bc84609593 0x110422d4acd81ba 0x1bee2bf86fa959f) (w 0x16423a0c06f0e81 0x110455c4ad1843a 0x2b5617a814695a7 0xa82448c4ed1121)) (q (w 0x1bc1d44ad790ce 0x17fc1ca854e95b3 0x2b6e10d85908a9f 0x171256ec20d124d) (w 0x1d2c2e14adf84ba 0x2b8e222881e95c3 0x272572c8030c85 0x2ba62138ae780fe))) (q (q (w 0x14ea575c3271091 0xde454a4aed830e 0x2361de808c952b 0x14ca577c44308e1) (w 0x2ace2fb85371566 0x7aa578c4290761 0x32c5694af3838a 0x3f4032812695eb)) (q (w 0x2be60bb812295ef 0x13ca57dc6471091 0x1f9c4de44838906 0x2bfe0e282c295fb) (w 0x2a02580c0dd0565 0x2c0e3018045008e 0x6f2582c079024d 0x85c0d44b078d2e)))) (q (q (q (w 0x111c09880b29613 0x2c2e16582b08263 0x2c36165819f11b1 0xaba587c06b0751) (w 0x24aa588c19f0516 0x99441d4b13870e 0x2c5630082be9077 0x238a51fc5ff147d)) (q (w 0x181c3e848e38c02 0xac0d44b178936 0x126c30388009633 0xc8432486369637) (w 0x7f446e88c6963b 0x2ec0618666918f 0x12bc2218890963f 0x2c8620e83c09123))) (q (q (w 0x1c7c1504b238826 0x2c9603a811e8e3f 0x226a593c4331375 0x22c244dc05b04b6) (w 0x1eda458c2cb01b2 0x7244bd4b298fce 0x209e413846692f7 0x462595c17906bd)) (q (w 0x2c0c0934b2d80b6 0x2cc62fd82b2965f 0x2ae2599c1a3124d 0x148451c4b35887a) (w 0x25e04b85429473 0x18ea59bc4cd12bd 0x1f9259cc60709ae 0xde422f4b3b8936)))))) (q (q (q (q (q (w 0x24de0b18936967b 0x7b259fc28f057d 0x5dc41f4b4184f2 0x2d1617a88849687) (w 0x2d1e1ef821d0b1d 0x47a5a4c2d30655 0x12645094b4b80f2 0x2d362f9845e9427)) (q (w 0x4824a7c0b5129d 0xfd428c4b4f80f2 0x12a61e384a896a3 0x28ec1f285df1179) (w 0x25ee300897a96a7 0x2d561e783c70b8d 0x2b8a5abc49b0cbd 0xb440914ae381f6))) (q (q (w 0x2d6e167835e96b3 0x2b424b0c96112bd 0x180c5404ad187be 0x28960b28a249503) (w 0x28ba33bc3c70ced 0x5ac44d4a2f82d2 0x29de26b8a769137 0x13c627883bf09e9)) (q (w 0x1ed227ac3c70e4d 0xa41e84727893e 0x1dc3be4029875a 0x19c00543d18f12) (w 0x12641dc47b58f12 0x147446f4b5d8926 0x2bae2618aea91bf 0x132407187e110b5)))) (q (q (q (w 0x2d1e5a3814c96bf 0x6541514b618c6e 0x6e402a81da96c7 0x2d9e29185fc96cb) (w 0x1eca5b4c42b0a31 0x1aaa3edc1130fb6 0xa0c31d86630b3e 0x149c15185e1050a)) (q (w 0x8dc5334b6b8ade 0x45c05089ce94cf 0x3ac2334b6d8232 0x2dc60be851896df) (w 0x2dce3268429097a 0x2dd603181c303d5 0x3ac5bbc3871195 0x27d25bcc7b308ca))) (q (q (w 0x113a4fac45b01ca 0x199c1b983b9092e 0x195c33d80c496f7 0x19ee06c8a7e818b) (w 0x145253fc4d70f35 0x130c31a4b5196a2 0x88c11685c496fb 0x2a462ef8a9096ff)) (q (w 0x27e25c0c7b90dd5 0x2e0e2df85c5040a 0x2c2a401c80312bd 0xc043104b0b8512) (w 0x1cee0b5873a970b 0x2e1e021804708dd 0x14ac1e6856f1099 0xe544b44b898a5a))))) (q (q (q (q (w 0xdec58749698bfe 0x140308a64961f 0x1834270863a800b 0x3bc274882694cb) (w 0x3bc27184669717 0x1b86370838c89c7 0x2e363b686d10695 0x117a3e3c2830f8d)) (q (w 0xf1c2804b8f8bee 0xcdc5644b918a0a 0x2e4e063800a9593 0x2e5603181c303d9) (w 0x2a5cbc9630361 0x23e25ccc0c701a6 0xcdc26f888f02d2 0x2e765c883b89737))) (q (q (w 0x12a45cfc6b10e1d 0x55c01c81589743 0x2ec58f812d0073 0x1a94347870b0952) (w 0x14145c883e90772 0x206c36386910a02 0x155451c4ba38d9e 0x245c12b884c9473)) (q (w 0x2e9607a846684af 0x183c5cd8ba30699 0x5a43d888890c7e 0x2e6e26f83370c86) (w 0x23e25d1c7d50585 0x155c2a54ba78182 0x1dea5d4c521038a 0xcdc5cd8a5994b2)))) (q (q (q (w 0x6fc1614b9b82d2 0x18d446385eb0bea 0xb0c0df81fc9757 0x2eb62f585f50c26) (w 0x2ebe10c820d0ba9 0x25e28e8597012d 0x17c33ac6570ce9 0x1aac3458a2080bf)) (q (w 0x6ea510c6630cba 0x27825d8c6a90d2e 0x124c4094bb389ae 0x135c3214bb5899e) (w 0xf41f288ca976f 0x13fc00b836d0142 0x114422784650f66 0x1de440888c11036))) (q (q (w 0x135c21987730eea 0x2eee0bc83649773 0x1114301810308e1 0x2efe0c782a2977b) (w 0x79a5e0c5751099 0x152a5e1c1ed003e 0x2f162fc85ef0aba 0x8e2486c90d10e9)) (q (w 0x1c2c2514239859a 0x3bc3ed44a38d4a 0x242a5e4c161178f 0x2840624bcb8596) (w 0x36416689ac818b 0xf741ea851281b3 0x2bfe3008afe935b 0x2f3627480ef08cd))))))))) (q (q (q (q (q (q (q (q (w 0xe325d4c6011751 0x4a25e7c6e70dbe 0x4625e8c127014e 0x181c3eb4bd382be) (w 0x57c08b4bd58fce 0x2f662af853297af 0x4525edc4df1129 0x15cc4264bdd8d12)) (q (w 0x1d3e472874e97bf 0x14aa472c101024d 0x64153495192a2 0x199c3704be191ae) (w 0xb1c1c2892c8dc3 0x2f8e3008551125b 0x14ca5f2c56b0b81 0x1b8a5f3c5351632))) (q (q (w 0x34c08f4be98876 0x29d61688a74823f 0x5cc5f5cb990241 0x25064a080b297db) (w 0x2ec255ec3371579 0x82c2954bef8ade 0xbf43564bf1840e 0x20741a54bf385ee)) (q (w 0x2fd62cb8a2e903b 0x1725fbc075075d 0x5bc1a7405d8cea 0x182424b861c8ceb) (w 0x2fee2f782ae97f3 0x7625fec07b0131 0x166c4264bff8d6e 0x23bc39789b28b37)))) (q (q (q (w 0x30061b78b788e5f 0xa9a601c2ff1735 0x74c2a14c05830e 0x301e3dc8733153a) (w 0x1da4443872914bd 0x297e28e87610ece 0x190a604c0c11221 0x35c0914c0b866e)) (q (w 0x15bc2b6884c981b 0x2316462895e981f 0xd2a608c18f053d 0x61c29c4c1390f6) (w 0x305e4bc863a982b 0x18ea60cc283053d 0xdc260dc4db0b42 0xdbc2964c1d817a))) (q (q (w 0x139c1dc41918322 0x308617a8ac8983f 0x171a611c331148d 0x28e227ac56d09ea) (w 0x229c3544a398bfe 0x309e45386e6984b 0xf9e1f3859d0b89 0x309a614c42b0a25)) (q (w 0x11ec30e4c2789a6 0x1f7c1514c2b8c12 0x141424a89e6985b 0x3c43334c2f8a02) (w 0xbec30f4c3181d6 0x257a619c84d0c16 0x279c2824c358c0e 0x30e62cb8b8a986f))))) (q (q (q (q (w 0x1ac6358870f094d 0x1ac2387c3c70b89 0xcc43554c3b8796 0x26143eb4c3d866a) (w 0x192c2618ab4987f 0x24fe070893e956b 0x257c620c5dd0a85 0x1b041834c438b2e)) (q (w 0x1b408f4c458cc2 0x8ac1178542823f 0x25061488940988f 0x2aea606c1751819) (w 0x30c32e4c4982e2 0x15407881149897 0x199c1c48468989b 0x191c44c4c4f9862))) (q (q (w 0xdb451a844e9133 0x11941f68820946b 0x8fc4bb4c5189ce 0x314e2bb861e847f) (w 0x77a62ac36d089d 0x30c45ae4c5780b6 0x316e01f81da98b3 0x187a575c64715d5)) (q (w 0xa0c183460b8c16 0xbf40c982a698bb 0x31861a3888e98bf 0x17ac42f88bf058d) (w 0x22fe325863306ca 0x20fa631c30118a5 0x15641d34c658c8e 0x35418c89d698cf)))) (q (q (q (w 0x157c2ed42d585aa 0xb3443b49d78afe 0x6dc4264c6981aa 0x5d416a4c6b870e) (w 0x310c4dc886085ab 0x31b63338b5c9373 0x7f2637c1cd0a99 0xb04638c33d067e)) (q (w 0xf941f685be98e7 0x91e12386a898eb 0x31de0c482fd054d 0xee250ac60f1429) (w 0x190c31f83ed0c1a 0x15ea63dc6ad18f3 0x63c37582a70416 0x15ee51888be8417))) (q (q (w 0x22fe30782db0c7d 0x1aa2518c3e50a09 0x15f263ec2550492 0x125c3734c7f879e) (w 0x94c1234c81893e 0xbf417b8bfe848f 0x88c02e81da84a7 0x17632e86a9048e)) (q (w 0x1aa2111c2fb1831 0x762123c32f0666 0xdca02ec6b700ba 0x76622884530796) (w 0x271a197c5e10c39 0x2bec32382f5180a 0x130c5a143738afe 0x11a401b8c5a95f7)))))) (q (q (q (q (q (w 0xf342e34b4381ea 0x2d565aa86b097ff 0x301629c80231611 0xf9e1f3847b16a9) (w 0x2d564f38bff0771 0xa1414186b70a85 0xa5c3a94bff8bca 0x320e141805c9833)) (q (w 0x14ca642c0fd0015 0x162c0d44c878be2 0x31607a80c49913 0x322e03c856515e1) (w 0xda41b1833d1075 0x270441d89cc991b 0x1892187cc8d061e 0xdc234462585fe))) (q (q (w 0x11a62f0829e806f 0x273617b82fd0d55 0x2162234c4690c41 0xa04371485980f2) (w 0x323e28e852c8503 0x2152298c56b0a61 0x9c40fe485581fa 0x67c5e54c9184ce)) (q (w 0x20e40cb8c729927 0x5f41874839856e 0xf541d54c95859e 0x10a42b285d8992f) (w 0x326e0bb8b4e9933 0x2bfa465c36f1195 0x17e43af4c9d8512 0xee264fc55d15fe)))) (q (q (q (w 0x134c5c88c3107ca 0x135c08580bf0a0a 0x32860d98c428217 0x199a64ac64b1929) (w 0x18f2651c0b9017e 0x147451a4ca58b3e 0x1ac251ac7b91022 0x329e1c3895f0c1a)) (q (w 0xd2a47bc64d11ed 0x167c2e04ca9836a 0x15842bf8c869957 0x1a5c3734c8794e6) (w 0x9941864cad8376 0x5d4646cc8d1302 0x32c64bb854a995f 0xb2659c36b0755))) (q (q (w 0x24542e24cb595a2 0x1ee464787a0996f 0x1dcc64e836f002a 0x254c07380ef018a) (w 0x2c343cf84331376 0x2d443b87a50c0e 0x3164588754802b 0x1e2a458c0f10cc5)) (q (w 0x8f44bb4015802a 0x327c57f8bc5057a 0x42c2324b0d838a 0x10cc474881b0f66) (w 0x2c2e18c8b0a8217 0x26aa5e2c0b50f1e 0x323e144891f18e6 0x5600a8bc50f15))))) (q (q (q (q (w 0x2eca195c1770655 0x2d2c24d815d066e 0x1e94062832b0f3a 0x3bc4dd40c590ee) (w 0x3145e2c7870657 0x5421988770f4a 0xfc423f8c3a818b 0x56c0ab84530c86)) (q (w 0x58434988110ef2 0x1c0447489bb066e 0x39c3fc87b30e12 0x26e43d143f18866) (w 0x23a444c87350ef2 0xcac3d987a50e0a 0xb0c3d085eb01de 0x13e427483f1193a))) (q (q (w 0xfc60e182890866 0x2044201899908a5 0x12c3d9870114ee 0x135c21980e70086) (w 0x1ee454e404b82de 0x1c043cf8877830e 0x1ecc6498bcb0ad2 0x124407783271756)) (q (w 0x24d45d989630f4a 0x327415e87a1065a 0x1e7426b816f0096 0x1e1c00581c307e2) (w 0x31406a80cd01be 0x2fba00ac343002a 0x21846218a9d0676 0x65c6388b150f42)))) (q (q (q (w 0x228c3d182af030e 0x1ee439a8779142a 0x1ecc380870511d2 0xbc0e1804309d2) (w 0x39c58580cd0016 0x1e7c3d7828903a2 0x20e2025c3191926 0x65c63840c58512)) (q (w 0x70c16182bd17f6 0x12c06280cd0016 0xa243c783190f5e 0x126c3fc4015802a) (w 0x1ecc3c088fe8097 0x5600a878a818b 0x1e2a157c19b124d 0x5600a82cb8596))) (q (q (w 0xf021f8c5ab0a95 0x10941e044b18962 0x5a453c441b8836 0x5b43be478189b2) (w 0x20e60b18a788f5f 0x261244cc64714e5 0x158429a48a38b2e 0x162c0fe49358afe)) (q (w 0x266649381fc930b 0x2662585c3bd09ed 0x8cc1938b11134a 0x1442119c1eb03de) (w 0xeec1de83d509ee 0x8ca4ccc7650c5e 0x6d46554233833e 0x2c465ee8708934b))))))) (q (q (q (q (q (q (w 0x24f25e5c2010b81 0x2f7626a8405070e 0x20e25efc57117bd 0x17745c4483989b2) (w 0x171c1f485c097df 0x3276206877c97f7 0x2272646c17d1919 0x322c42c81830852)) (q (w 0x12c626084b090b3 0x1b8c229829b0a59 0x29b214dc8110f72 0x19c43e682a70a4e) (w 0x227617f87090e02 0x26f25bccc1f16f1 0x54219829b0ee6 0x2de214dc51d0c0e))) (q (q (w 0x3c4618889d092e 0x322c3c380c1120e 0xa6c1b5836f06da 0x181c00a8433164e) (w 0x22760bb8b048537 0x21cc1478c911785 0x39c0e28c9f15fe 0x1e7c14d87a1164e)) (q (w 0xcd4654429b8aca 0xa9c62f81950e3e 0x1b243b986fd0ce2 0x2f1238fc4531222) (w 0x194414d843305a6 0x2c1214dc3430f4a 0x21ce0bb89bb01ce 0x1d82483c24d1955)))) (q (q (q (w 0xfcc1ce49bb95fa 0x1bca1cec3ad0762 0x2bf6229886d1832 0x203627383871019) (w 0x1d0644e87410ea9 0xdf40f785cf0a75 0x173e2b080710342 0x10cc32887411789)) (q (w 0xa6e3d2829b0686 0x158c0d0837d0a75 0x2bfe219832a8e83 0xa6c16987a50f0e) (w 0xdf465a87408537 0x2bcc1ce47418342 0x1d5407e81a106fa 0xe7603c856305a6))) (q (q (w 0x194a593c0b51935 0x1eca14dc29b0686 0x126c26f88af11ce 0x239e4b9800a8ca7) (w 0x60c58288b70ea9 0x74416b879d0f1e 0x22de186835e85af 0x2bca16bc29b05ad)) (q (w 0x167442649738aae 0x18ec50a833b16f3 0x1f343bc82f11392 0x1c04474849f092e) (w 0x30427487b30ff2 0x125c4264bc58c0e 0x3bc5e24c19893e 0x1e3c3c3864d0f46))))) (q (q (q (q (w 0xb5c3ce829b002a 0xbd44f242d78f4a 0x1dfc4f2c6210f62 0x23a406087cd0ef2) (w 0x1fe413d815d0e02 0x135c3278a790f66 0x13e40e884330c0e 0x2f163d2849b0f1e)) (q (w 0x7143aa855d1785 0x39c5e24bc3859e 0x2f1616b829b002a 0x220c3f3876b13c9) (w 0x2d2c05a84510de6 0x9ec0ba86070866 0x126c27c864f09ae 0x7443bf87870f4a))) (q (q (w 0x2f1414d878f05ae 0xbd40ae8b5a93cb 0x9ec3108933065a 0x193c30384d70f62) (w 0x1bcc3f3878f09f2 0x220c3b588110e2e 0x1e9424d80c108a2 0xa6c00a89e50866)) (q (w 0x3bc3fc429b85ae 0x27962ce86e085af 0x181c59c85b71201 0x1c5c27f849b0866) (w 0x114437988110fce 0x2f1626b849b0866 0x307e0b6840d0a0d 0x23a439a87791371)))) (q (q (q (w 0xd5459f4c918e0a 0xb4c439483b9076 0x1e3c3ce87a50866 0x1e943c78c030f0e) (w 0x2bfc3d24873802a 0x32ba439c78f10e6 0xd0c0e88b3f8efe 0x21643ce4c9b8f0e)) (q (w 0x326c43948598f0e 0x16542eb4c9b8536 0x135c59c861d09fe 0x1c5c441876b0c0e) (w 0x114437987e71022 0x1e7424d84330182 0xcb416783668baf 0x1ecc47487790c8a))) (q (q (w 0x181c0be80ef09d2 0x9ec64c859504f6 0x107e20f85da8c8b 0x9ec3d286450bad) (w 0x5464d88730536 0xa6c1678c8c8baf 0x61c579429b90e6 0xa6c5e2879c8c8b)) (q (w 0x326c06085d70f46 0xd3214dc7a5002a 0x58408945d7925e 0x24be26c8bc890e7) (w 0x2dda579c1630fb5 0x19145c44b778712 0x18342ce859f0aba 0x285432187a10bba)))))) (q (q (q (q (q (w 0x1ee43bc886112a6 0xcdc274870111d2 0x2f16073889c8c8b 0x1e427486450f66) (w 0x191c3c786458f46 0x28ca646c29b0c96 0x56c32183eb0462 0x1c2447486930ef2)) (q (w 0x29dc3c087b3078e 0x5a44fe84d70866 0x2e5c5ba43eb866e 0x34c063800b10aa) (w 0xbf41f580e7024a 0x149403c82951736 0x19542b280150f3a 0x32b23c0cc8d0686))) (q (q (w 0x203453283890456 0x28d44bf88611886 0x744219851d0b2e 0x1de438287350e02) (w 0x2f0a519c7b311d2 0x1e8430081c51076 0x1e8c26b80e71466 0x31b251ac29b0c92)) (q (w 0x2044436845106de 0x21840f28773030e 0x21540e1832d06aa 0x2c5d287a701e6) (w 0x31c28e8c911466 0x47c5a587a1016a 0x10cc0ba8a35161a 0x32343ce84d700f2)))) (q (q (q (w 0x1e043c786490f46 0x10342e247818536 0xe76231839c9467 0x13a41c2836b1009) (w 0x2c1428783af0762 0x1e4219839d164e 0x173c3aa439d8ac6 0x32843d0450f8caa)) (q (w 0x1d540d0897303d6 0x1de428786490f46 0x1ecc38288e90e6a 0x135c2b1807901ce) (w 0x32ca287c39d0f3a 0x124425b844f05ba 0x2eac2f882ae8b9f 0x20442e742af8c6a))) (q (q (w 0x14043ff83850e2e 0x2e6c17a82af0922 0x158c03c843302d2 0x19543ce857f09ae) (w 0xabe3cf839d0f1e 0xe7642a83551729 0x5d45a5811f1725 0x158c28782af073a)) (q (w 0xa6c00a87810f3e 0xb4c3c3411f8f0e 0xdb4465411f823e 0xe7629385c0855f) (w 0xd1c3568bb5186d 0x1e72287c43305fa 0x173e3c7864b09ae 0x17942f08afd0e3d))))) (q (q (q (q (w 0x452157c285055e 0x3c43408701006e 0x114c61d8450806f 0x11441b78c588e3f) (w 0x2f223c0c43308a6 0x192c3c780150182 0x47c274829b0f3a 0x2156125887c900b)) (q (w 0x47c060892f1009 0x167435248cb802a 0xc1c29386c10b7e 0xa8449088bf040e) (w 0xcb45ad45278182 0x1df413c8527111e 0x1f6c0ae816d09fa 0x20443a5877908a6))) (q (q (w 0x1c0438288e90ce2 0x1ecc24c84930e12 0x201419080c10ff2 0x10cc00a84e9023e) (w 0x1e3c32487a30c32 0x47c077829b1196 0x3040b787da8a4f 0x4c20288d69197)) (q (w 0x114c0b181110a0a 0x1f2c34488110e2a 0x126424987090e02 0x19243fc87a30f66) (w 0x10cc06088cb0f1e 0x1441c28a4a9197 0x1c5c08c892b0a0a 0x1bcc40886890f96)))) (q (q (q (w 0x3bc465492b8dfa 0x47c27488050a4e 0xf0208fc29b002a 0x2d2225fc4af097e) (w 0x1e1c3ce8177016a 0xdac64586448a4f 0x1c04408845305a6 0x1e72322c4330f66)) (q (w 0x149c3224805930e 0x149e3ce84e90f0e 0x130c190827b16c1 0x19160c180b5114a) (w 0x2d441e086111331 0x1fe42488859100a 0x1e3c3bf81830c8a 0xa6c0e884630a4e))) (q (q (w 0x13a42928787023e 0xb4c44e45278f3a 0x149c3ce878701ce 0x2e6c17e83ea8a4f) (w 0x2a0a322c01507d7 0x2a8c3d1485984c2 0x229413c827b0efa 0x1dfc3d987cb0e2a)) (q (w 0xa6c0e886450f1e 0x149c2748787023e 0x1b1c34881588c8b 0x22c512889d825a) (w 0x198c32e86ab0d16 0x3d417e82f713fa 0x5cc3be8b9b066e 0x22e06180bb02ba)))))))) (q (q (q (q (q (q (q (w 0x5407380b5169e 0xb040fb83409197 0x17ac2fa8613175a 0xbd44f084910c66) (w 0x2c140ae8b9b066e 0xa6c00a88cb05a6 0x232e1a180e7023e 0x232c497cb3f0f1d)) (q (w 0x74427485270c8a 0x24d2293c787023e 0x4a2322c8990be2 0x22663c382d3016a) (w 0x1e8c465c33710c1 0x1de43fc84910c8a 0x2262322c7b311d2 0x25cc3d0864502ee))) (q (q (w 0x1e743aa806d0342 0x2ea2322c78705a6 0x232c3d086430b2a 0x12441b58c870f46) (w 0x1de459387f908a6 0x1ecc38088e91022 0x1e743228433066e 0x1e1c1698bc50f0e)) (q (w 0xbd40a646458f3a 0x1e7c27486449133 0x191614d811f0a4e 0x2294190826510bd) (w 0x7443bf8787023e 0x130c14d86450f1e 0x135c322c29b0f3a 0x279c11086ac8eff)))) (q (q (q (w 0x1e8c2c5882903fa 0x212431b86050c26 0x22c5a548298c66 0x29e45d980e7016a) (w 0xbf417b88290922 0x2e6c19b89fd05ea 0xa6c00a843302d2 0x1914293879f023e)) (q (w 0x22e3c382d30efe 0x222427f84091515 0x1e1c045892e8a4f 0x2f22045c11f03a2) (w 0x22c060864589d2 0x32543c7477f802a 0x3112414c29b0efe 0x24be16d8207840e))) (q (q (w 0xd82414c8290f39 0x9ec2c3893598e2 0x1e8c31b8973859e 0x1df43fc80c50922) (w 0xc3c0ae832102f2 0x30407784d7059e 0x22c3bf878f1052 0x5614d8015023e)) (q (w 0x21ca045cbb918f1 0x245428240c581de 0x15a4570411f8b7e 0xd8c11a885e8537) (w 0x20a64748464861f 0xc1a412c82508a1 0xc3c4c04307917e 0x21ce07389b8861f))))) (q (q (q (q (w 0x1f2c44387e708ce 0xa145bb88c4922b 0xf44f248c58bc2 0x24160b689049333) (w 0x3044dcc0ef15e5 0x219c3dc820a946b 0x29de0b68b2c9497 0x5b60b688ff058a)) (q (w 0x21b247fc4d71371 0x2c443d94a838bca 0x19c439586ea95e7 0x1baa57ec6fd0df2) (w 0x18dc33887b90ad2 0x119c24887090e02 0x1baa582c4330ff2 0x1ee43bc845316d6))) (q (q (w 0x16402a86711022 0x2bcc384870111d2 0x2c36060843308ce 0xbd43848671054d) (w 0x2c460c78b050f66 0x2c9e1538b450dd5 0x6a2596c5a910e9 0x16a42ec4215842a)) (q (w 0xf0416e826b167f 0x1e725a2c6110c26 0x16a42e94b4995f6 0x2a5a5c3c105ba) (w 0x34c06380290732 0xb443c340298236 0x2c645a2858c969f 0x15fc299853506ee)))) (q (q (q (w 0x5322c6c5550a42 0x14dc29980230c56 0x265619089948c57 0x12444088c551515) (w 0x141431b87170e2a 0x10340ff821313fa 0x1df41968c7102ce 0x26444cb83630f46)) (q (w 0x135c2198175114a 0x2d3c3c383211633 0x31c41098ab4968b 0x2d6e0c1836306d2) (w 0x2d143c3879d0642 0x2b746384b45969e 0xc840ba88a506c6 0x15542908b4f0f0e))) (q (q (w 0x22963d08b450f3e 0x734148874d0015 0x2b7630082bd0582 0xdb4202859f1099) (w 0x13fc50a88890c86 0x204438a8779089e 0x2d1638087cb11d2 0x18fc2cf859d17dd)) (q (w 0xb250aca150c86 0x1df4139807b0356 0x29e4227816706d6 0x1c044088433052a) (w 0x2a8c3be41ab8f66 0x6ac248814d00f6 0x1bc06987cb0e2a 0x2b7407387550f66)))))) (q (q (q (q (q (w 0xedc04541ab86be 0x30c58f86e10766 0x1cac4448a148117 0xede37986f90fce) (w 0x2e9445e80bb0115 0x22e2198b4508a2 0x1f406981af043d 0x15a412f877d164a)) (q (w 0x16742028c75112e 0x22f42338bcf01ce 0x28543ba88c1174a 0x124c54587250e8a) (w 0x7fc1db808b0932 0x6ac196835518e2 0xa543ce87a10866 0x543c4818f0a4a))) (q (q (w 0xdf4069862a8117 0x1f9c38b85268357 0x10cc22786f31022 0x18440638134835f) (w 0x124431a814d0292 0x14cc10b836b035e 0xcf40ff858b124e 0x1d5456e832d18e2)) (q (w 0x1e7c29085550356 0x1e1c0ba83210116 0x1e8c2e78b4f0f42 0x2294325879d0c92) (w 0x171405089988117 0x11441b788bd08ce 0x20444ee87cb0e96 0x13fc38b87150e36)))) (q (q (q (w 0x124416a41af8866 0x6be20681ae85ab 0x6ba293c24313e6 0xedc22841af84be) (w 0x89451480b5030e 0xc6c219835f065a 0x543ce852505aa 0x149c0d7877d02fe)) (q (w 0x1e24292897105aa 0x5fe18d879d002a 0x7f41cc81cb0a99 0x6ac2f7828b0016) (w 0x2ccc3e18175109e 0x5fc3cf85210aaa 0x1e1c045878b0636 0x1e8c2e78b4f0f42))) (q (q (w 0x22e452864b0c92 0x5fe2998c890a6d 0x1e7416881831321 0x69c29b41af8f0e) (w 0x10542ed41cb86fa 0x184413583770782 0x267c37d85f10a66 0x1c5c27f426b8afe)) (q (w 0x1e1c58c81ae8517 0x9ac0d7c79f169e 0xb542af81ae85ab 0x2c645ad879c835f) (w 0x1df216ac787169e 0x265c3a282431466 0x10cc0ba891506d2 0xdf43aa431b8b2e))))) (q (q (q (q (w 0x17c42fa85390586 0x162c0e786310bd6 0xcf4638833f10ca 0x60c57b836306d2) (w 0xb543cf831b0f3a 0x6bc3d180150a7a 0x22c3c38b4f09d2 0x113c58f8b54835f)) (q (w 0x203424882430ff2 0xcb42ee814d06be 0x18ec069807b0372 0x1d54621886114ca) (w 0x23a464887350ef2 0x1e242cb87b30e0a 0x1bcc3a28175002a 0x49a0e7c433122a))) (q (q (w 0x1df403a81cf01ce 0x5d448a87151546 0x192c3ce87870866 0x73e32487a3169e) (w 0xb5644387e71885 0x73c18dcc690f15 0x22c0d785cf0f0e 0x543c4408b8642)) (q (w 0x5f447f879c835f 0x114435086ea839f 0xda643388110f72 0x73a1dbc23712f5) (w 0x32c42a641cf8182 0x89605a8224889f 0xb5e489849105ad 0x173c0458a350f15)))) (q (q (q (w 0x26e227fc64b0f3a 0x27cc1b24527844a 0x18cc2c5861318e2 0x1e7c02d84910c6e) (w 0x3045828af30ff2 0x1e2c0e780ef0f16 0x9aa0e7c4e90116 0x5745e3426b8abe)) (q (w 0xb5c0d18c7106c6 0x22c1128a2903a2 0x6bc0e784e90592 0x22c29384ff035f) (w 0x6bc325879d0b9e 0x6be21489d68117 0x762045c3210115 0xe4459641cf850a))) (q (q (w 0x8961bb88da83b3 0x1e3a16bc415167d 0x2d243c3408b8116 0xf041c8834489ff) (w 0x25421a2c6110c52 0x15240d982430a36 0x16a40ec839105ae 0xd1431984b70782)) (q (w 0x2d2a16bc8690ad2 0x21a416b8637096e 0xb5e3c5818f0c02 0x18dc1a2c58703f9) (w 0x18cc2f8861314a2 0x156416b879e8a37 0x22f4518878085af 0x1aec3e588831036))))))) (q (q (q (q (q (q (w 0x30415387db0d66 0x149e26b8433031e 0x149a2f5c6450115 0x1a1c062452782de) (w 0x22c06082a70d76 0x2e6c04545ef831e 0x13fa315c2f50c53 0x22c3c585ef1736)) (q (w 0xb5e16b879f05ea 0x30f435585a510f9 0x114c1b78663149e 0x24ac07880eb0f02) (w 0x5bc3ed82fd05ee 0x135c21980c10a4e 0x17242d588c689ff 0x2c03d80928bdf))) (q (q (w 0xf040e683910802 0xbac0978133058e 0x1ee30081fd051e 0xe64006848f0015) (w 0x76443a86630782 0x1ec11081c90d56 0x1ee31385cd0b0a 0x18d446385f114a1)) (q (w 0x1ec0a640938c02 0x20c445e407b828e 0xebc3be83851892 0x173403d811d02e6) (w 0x3cc24885ef0126 0xbdc5d980e701ea 0x2e6c0b483eb05fa 0x112c01484f1066e)))) (q (q (q (w 0x13fc3c3843308c6 0x22c3cf86470f3a 0x4763008ba28053 0x4940b9806f010d) (w 0x2e64175807b0296 0x4740e481cd03fa 0x1b142f780930b0a 0x39c07a80f30922)) (q (w 0xfac17e82f71766 0x13c419b8b9b02d2 0x13fc3c384630052 0x22c3cf86470f3a) (w 0x2324118889c8053 0x293c355868d145e 0x27f407a86630006 0x5a41f582fd05ee))) (q (q (w 0x30c26b83371736 0x1e7401480038176 0x2882014c08b0c8e 0x2044464845306de) (w 0x1dec3b986d10d26 0x124431a860512a6 0x2ecc17b80f501e6 0x2e6c0b483eb13fa)) (q (w 0x22c26b8433066e 0x22c001858703fe 0x1e7c323879d0052 0x1bc54240298ab2) (w 0xb5c014878a80f7 0x21e17a8b9a8053 0x191c3c5879d0052 0x2aa2014c08b05ae))))) (q (q (q (q (w 0x5bc40940938b52 0x1cf410540f38182 0xa14338872b189e 0x114441286fd0df2) (w 0x1474436836d06de 0x3d60608433031e 0x223a08ec5ad0ba5 0x1c04600414790f6)) (q (w 0x21b45da80f10932 0x5bc3ed80f306d2 0x63c04584330182 0x1f8c54e40f38a3a) (w 0x209435c84930e56 0xbdc02e82850546 0x21b41b6836f05fa 0x18a402ec51d031e))) (q (q (w 0x1c0439885450f4e 0x10cc1b48b110d36 0x22c079851d0c32 0x16d4045800309ae) (w 0x1adc527895081e7 0x248417b82850cc6 0x1cb433882a718ee 0x124431b8569153a)) (q (w 0x21b41b7861901ea 0x63c3808b430a3a 0x10cc04583690d36 0x7fe57d878681eb) (w 0x3d63ce85b501ea 0x3d40ffc0c103fd 0x1cba079c0f30f3a 0x25e435b8663149e)))) (q (q (q (w 0xbf417b80f101d6 0x5bc29387db176a 0x21b41b6836f09ae 0x3d628e8433031e) (w 0x1bac22884930fc5 0x1a6c43388110f72 0x22f43d3803d00ba 0x63c436836d0c32)) (q (w 0x22c17e851d0866 0x1514142865680bb 0x292c39a82a30e72 0x1c2438087050ce2) (w 0x2e6a105c51d031e 0xdbc30c820b00ba 0x10cc0c7886d06da 0x17604580f50a3a))) (q (q (w 0xbdc4bc880d0fc5 0x1ee41538c770dd6 0x1c2438084930ce2 0xdb402e87b30ff2) (w 0x22c30c843310da 0xc26b851d031e 0x16d404586470f3a 0x1df412d883680bb)) (q (w 0x31940ae8181066e 0x114424885eb0f0e 0x10cc15386bb1106 0x1e7417a818f0116) (w 0x1e8402e80f30c56 0x7fc3c5879f0052 0x174079862b0f3a 0xa43d0879f0f16)))))) (q (q (q (q (q (w 0x14d410685da8053 0x12dc2f882dd17ce 0x157c2bf86370c62 0xb7408e83c080bb) (w 0x17c453984cb096e 0x17419488dd17ce 0x176014855f0afe 0x3ce30884b70c69)) (q (w 0x1e7424881691025 0x203c37940f58c8e 0xdac5d784530b2a 0x18145f385330a6a) (w 0xb7407a86350be2 0x21c2af857f01e6 0x1e7404584d70866 0x22c001878b0c8e))) (q (q (w 0x1743c586470f3a 0x2c22001c7890052 0x1c8a00dc14d0036 0x3184409402998ee) (w 0x114437987e709ae 0x19c415388250866 0x17621984510dfa 0x1702043c25d17e9)) (q (w 0x19c439140f58e8e 0x1fe437e8189007a 0x10cc228805d0cda 0x15a407a411d89ae) (w 0x2a720ffc63706d2 0x16745e7420b92fa 0x1d2c45e8b430b8a 0x1acc35c87cb0d3e)))) (q (q (q (w 0x97445582a709fa 0xcc45c4420d831e 0x1f2c545872b1626 0x231415186b30d72) (w 0x82c1b781b70ade 0x14742cb886d0e5e 0x126426b825d0866 0x8c60c7805d0926)) (q (w 0x20944088037055d 0x1384273843308a2 0x1d1c3dc8a2c806f 0x138401b83e70d62) (w 0xde045861909ce 0x1acc15182851905 0x1c045a142af8d32 0x167c5bc42d78d36))) (q (q (w 0xda6309898485d7 0x1c8a1f5c68114ed 0x10061a58c77066a 0x123e0dc83890e0d) (w 0xcc45e86ff03ad 0x2b82019c03d0076 0x1ce44f3871b18fe 0x1ab42878bb51026)) (q (w 0x10cc19a83470cc2 0xbdc17e84d70c32 0x13f432c403b8116 0x218444b887d0ee6) (w 0x204a25bc25d0b2e 0xd1c356859d16ba 0x1ab461b403b8076 0x10cc17e803a868f))))) (q (q (q (q (w 0x22c19a833109ae 0x17041e489f88077 0x167c51744f195be 0x2ec0618663139a) (w 0x143e02a811689ff 0x18da293c3d50ec9 0xda646e863306d2 0x13c2293c5270c5d)) (q (w 0x1be4338874b18ee 0x1c7c278c25d0dfa 0x27322a2c4e709c2 0x130c1b445d3849a) (w 0xccc583824686d3 0xcce2cc859a848f 0x219c48887a717c1 0xd4436386c90f96))) (q (q (w 0xf822ccc433176a 0x132c210859b80fe 0x91a210c58906ee 0x246c0ef82fd006a) (w 0x1a8c123c351069e 0x17ae0c7825d0da2 0x7fa129c29d04a5 0xbd417e82f705d6)) (q (w 0x124424c8493041a 0x974219818f00ba 0x267443e405d8116 0x5a419b84d70b76) (w 0x1e7c29085550c02 0x1e8c12e853d00ba 0x22c1a184f90caa 0x13f45898b8280bb)))) (q (q (q (w 0x1ae42cc87cb0e96 0xa424c84930d66 0x12dc19a803b023a 0x1e842cb8231091e) (w 0x186421984d700ba 0xa604587a304ba 0x167c23284f518f5 0x1c243a8877b0d92)) (q (w 0x10cc2f5834f10fa 0xbf419b84e904ba 0x23c585403b85ee 0xe640e6804f000a) (w 0x1603a81211732 0x1d54027c0d31249 0x1df42158c29000a 0x112c17a803b02ca))) (q (q (w 0x5dc292853d08c6 0xee40e82a6800b 0x1e1c01d84c30009 0x9740c78645066e) (w 0x22c014879d0f46 0x176001878b0f12 0x23e1cc83a117d5 0x20143198b510c81)) (q (w 0x1e743c381770986 0x152444f86f2823b 0x1d541b5808f08a6 0x18042aa852102fe) (w 0x8c44c803a811f 0xdf40698537030e 0x1e2c2618177011e 0x23e201dc5550a42)))))))))) (q (w 0xec3c3408f828e 0x1e7c2748645066e 0x1e8c12e843300ba 0x1e2404580290f3a) (w 0x1dc0030f16 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335137967774550909013),(2,2576042361117389190024015173624654478361141289),(10,11342110805),(13,4462595632665999528100746339991700),(18,108313439240333),(20,626470199006639507049474760724),(25,240186664783422614927864684551),(27,2821198092027422884931171999567920078853971988),(28,10551960982613844508679),(29,76473081297127646855602196),(36,8412530502476195242009),(37,37782510954693660795650068),(39,8117414157133347430533),(47,1475820599486753849348),(61,10268852361),(65,66498963782546636447826053),(66,8449532127048491180196),(67,508963389251788841),(69,139094060081216),(70,15034212557),(71,794785917376331066018887893012),(73,9076883579334148505807),(75,4169428086951623770150),(82,30528992813375150933442568),(98,1261055728781828116),(108,1031423832416788613),(121,139104060399804),(122,1873559574775955504),(133,129660873245405478073344021),(142,1153060605445013528),(143,34156213174251582665654304),(152,986386184996552851),(161,779213455983067284),(169,10330604557878713065492),(182,34155733495824480477544465),(191,626467786025566774630070681732),(200,13134536697925339521029),(213,5213205735924504865724674262376581),(215,9445872508951536083120),(218,210014908588079),(229,1044961022799421573),(231,6896266878942124191754822730432516),(236,1085495069048955046),(241,6936791021115222950025),(250,216057927548972),(259,4575080794195117850661),(261,34156213174254881670037540),(266,851279296895164548),(273,1387177408666705956),(274,1139538264443338957),(276,1612345298225864751),(281,76473118411300978417803400),(284,1107985025880760470),(287,131957435981967),(291,435610613386810130628845174572152684576800),(297,49183525093181706600914153765779685380),(299,2271852729299684337512623165022254),(309,9445872508951535820988),(314,1265564827913945120),(320,1878099459092267090),(323,2324523968508660645906),(325,1873550777609060432),(333,15680799877894595280944),(343,68457331002347287437660957057799471108),(350,104465954029718),(354,2892057),(357,12416524340),(362,1860048775423967270),(363,15348082927576656674823),(366,16175022289),(367,14429642884),(368,1711436584052072507),(369,126035017979635242799349786),(371,9298023808193998979227),(373,4169464109700120789036),(375,1108009767241474203),(376,14020088513050473570349),(386,127008492937429),(387,115464074673949705756975148),(388,4575067281746565644332),(389,106115557138606),(390,12953559214),(391,77380587498735597725876384),(397,16979796020),(398,1724940787072729136),(401,959367887847833774),(405,562997787680579609),(407,1711436585126035507),(409,34156250045217882449068076),(412,210022760923230),(418,1139543212782207150),(419,7139687984254186004068029924999200),(436,1153060608197533870),(441,6247608628430823146992894694826004),(462,111225344864158031410495525),(475,1044962122512343215),(476,224306412503116),(488,9194242064),(499,111225750706035704868872240),(501,15348127941031868137489),(504,74357830281905344559308966),(508,1108003719927685270),(512,6491133663879992746656198788546566),(517,106389051217826614702506001),(520,1513271053555212304),(525,123709689569425),(527,9445818463007429730480),(528,139103590523025),(535,72846082459336082153635976),(538,193520556802073),(551,74357793388417197140197542),(564,114859316620739711664037924),(567,122060220711062),(570,123709488226454),(577,123160269398222),(578,138555311235258),(583,34155954856778657584979975),(593,3542193746401240399948),(596,12839492372788973043793),(600,15101305038),(607,139103322218702),(616,217709812637772),(617,1585320401255964704),(622,1585320400517718048),(625,1540281106178916377),(632,464165753806279392607820770728389095268372),(639,2292152471272332139968539578769414),(647,10330361346455935041543),(651,1153045214564835488),(653,633901773749088905377800224956),(655,218259904036963),(659,77380587633869427754893521),(660,34156213174253781957345348),(664,13134644792563807584292),(674,11327897831159073338792846449227198285779342532628),(679,1071984270166909094),(700,33853944789819434383802372),(701,5192923324204900820964112870932630),(710,633901773564576426992613097640),(717,8707854109071898083473),(723,15053047628335000698926),(743,1157564198831185984),(745,14905478154053432549425),(747,19647332235236435579535368),(756,1927607717301207090),(773,1711436585125773371),(785,1711436585126035516),(786,14020088505352482988085),(800,139105066926284),(802,391859901187694612),(809,4612122915425703395350),(811,213856219611140),(813,216055242866692),(814,218254266122244),(815,4612100396326377136148),(816,213858904293420),(817,222652312633348),(818,3318039),(819,224851335888900),(820,7748447747163028619411),(821,15385147558008749203476),(823,29319845718413225780183072),(824,3547445),(825,4612122915425703477313),(826,11806353092076257017881),(827,4612235513113841639501),(828,4612100385331395133472),(829,6789217058628868120709),(830,1153060608666992819),(833,3449113),(835,3514649),(836,3547417),(839,3350811),(840,3383583),(841,3547423),(843,3252519),(846,3449129),(847,3481897),(849,3547433),(850,213861052039244),(851,216060075294796),(852,217707194990636),(853,222105241501740),(854,224854020571180),(856,4575224926977527496780),(858,1873533183275270176),(859,31131979875570177766735876),(862,14056905428455328612372),(863,222657145061452),(865,3350845),(866,1040435979876663446),(872,3547457),(873,4612235516961863745596),(875,3252549),(876,1612345298024800335),(877,3099395315889243996164),(879,3252551),(880,3763487110841554223108),(881,1878068121400131634),(882,3219805),(883,217709342736460),(884,3318109),(885,107605761626495690282967060),(886,1031448572636463213),(890,14508622630536774728974344),(891,1531274456545517588),(893,9445872508951535780027),(897,1711436585461653596),(902,15385039458423552778281),(903,13577312605487504138288),(904,1085494518890045575),(905,1139534415078260870),(908,309514329740841444447195701270),(910,1878069772278399068),(913,762589200042650530363560067078),(915,14021056788617746849869),(916,3449189),(917,3481957),(919,33249260523574189116170278),(921,3449191),(922,3481959),(925,11806208974138261053457),(927,33854018585810625662386222),(928,76171182104294251924881541),(929,179776191578188),(932,34156213174254881468710950),(933,3481969),(934,828750302635278469),(935,1661881595122647120),(937,1860053722890649650),(938,10268893316),(939,11843372695856515293204),(940,4612194980714644938793),(941,1139534415078768788),(942,1044962122311188646),(943,1044962122311188649),(945,1715933587817988144),(946,77380587633869427754893516),(951,11843233067774922489876),(952,77380587588826834210037908),(959,92914571714625),(969,1080990368634101844),(979,12618036870511105556559),(980,1139548160517644476),(981,1139548160517644349),(982,1107989974287294614),(983,79171347030041),(984,210015110283326),(985,1540282755446382614),(986,80273543823400),(987,210013029818430),(988,3416421),(989,12987016787982039588881),(990,1265563178176659478),(991,28412966809682178847457288),(992,436896997308571656),(993,106115020243097),(994,1540284404713701401),(995,11363577188362718978073),(996,9445872477612233072813),(997,3383639),(998,3416445),(999,37782916796576829731733536),(1000,37783433354953239219109920),(1001,37783433323428041827393568),(1002,1071984270166614182),(1003,1720442135448969278),(1004,8117549265121833009292),(1006,1265563178176757782),(1007,1540282755446104086),(1008,138003474981012),(1010,1531274456680013844),(1011,3383679),(1012,3137917),(1013,563000536795193404),(1014,117112082432133),(1015,118211795656837),(1016,37783433377478385121067088),(1017,4612122919274463871008),(1018,990909030104211609),(1019,34155954825241364089143328),(1020,3468402264857574031380),(1021,3121473),(1022,277332120254960645426268086335),(1023,3579082729299630407712),(1024,4501501003276764282912),(1025,36876406926330942429200416),(1027,176479804309566),(1028,3121461),(1029,3763397025106856566790),(1030,4058747620859629395990),(1032,3416405),(1033,29319919527918515347783700),(1034,1062975421309026473),(1035,194071185047614),(1036,9076843046387410722982),(1037,3514721),(1038,1391648023146627120),(1039,127008023134358),(1040,210015110414430),(1041,3449173),(1043,14094852763866106617878),(1044,1932095923027591238),(1045,139102516822221),(1046,210015110414398),(1047,1873533183140954144),(1048,2810177),(1049,562997786539589664),(1050,4501500985682430394400),(1052,3579082729299630039062),(1053,77682560577620084606181542),(1054,14295867540),(1055,1153054010859290784),(1056,210014103650355),(1057,1724940787072729168),(1058,3023207),(1059,84122639433780),(1060,9445872508951536042172),(1061,8117414159882596286597),(1062,3320765255823988736044),(1064,959370087072440467),(1065,118210855846020),(1066,33248928320056223494045713),(1067,1107989974287040659),(1068,13577312604388260847633),(1069,1153060609606779061),(1070,1540340480276619346),(1071,9445872497403912134830),(1072,1720437186975481918),(1073,139102516822164),(1075,3416373),(1076,1153060609002676412),(1077,25692699239112873404039188),(1078,30528992889958886600376340),(1079,120960574849171),(1080,14295867539),(1081,115465624470678322979520535),(1082,1071984270166769830),(1083,1878091761571389541),(1084,139102516609205),(1085,3137857),(1086,4058707070319363227680),(1087,1391648023012311072),(1088,4612194981816908349520),(1089,3514709),(1090,1153060607593250925),(1091,3383655),(1092,210013231210558),(1093,77380587593335931865440464),(1094,116010826121366),(1095,210013029646387),(1096,1139534415481462938),(1097,1531270607113969684),(1098,4612194985664729186352),(1099,4169459608299785142320),(1101,2398355975300804935697),(1104,968375086901149846),(1105,1612356294147891270),(1107,14647975849153043628057),(1108,37783433282875301464145940),(1109,279804976653788186213557207060),(1110,720660063086346385),(1111,208915598639164),(1112,14942254526617757040644),(1113,4612122919274463854624),(1114,2531625),(1115,7121298997547969659040),(1116,19647332181198188725927944),(1117,1044961022799683748),(1118,1540284404713799750),(1119,210013029638203),(1120,3449175),(1121,549486988798468118),(1123,1139540462862188716),(1124,175928370536496),(1125,1720437186975481921),(1126,2140029502323630850052),(1127,76171182117838041390874820),(1128,623994324093810174514053849224),(1129,1337631218984419376),(1130,563003285909766176),(1131,3689754181594427990020),(1132,101167217803412),(1134,16980091054),(1135,13134545706772720951337),(1136,4501442454832206561312),(1137,1126026915603955899),(1138,968375085693083784),(1139,9076694401757962453124),(1140,3514711),(1141,139100570427539),(1142,13134644792563942072388),(1143,10920927384338698674214),(1144,12013912236),(1145,139100570427525),(1146,13134568224770857803817),(1147,1085491218207932576),(1148,19647332235247982129446932),(1149,37783433354935644885319712),(1150,37783433354935644281241632),(1152,37783433354950489835978772),(1153,193520556802080),(1154,10330613552982870114321),(1155,1657386792527601711),(1156,9445818456959444811983),(1157,103366442524836),(1158,71939646596761015184359593),(1159,1711436585126035539),(1160,15384967400829514850324),(1162,124828379785992976454049874),(1163,4132476041012858945552),(1164,16020111946448387969286152),(1165,89464680070542517336350758),(1166,222657614962764),(1167,828761849185280148),(1168,11363577184513824161817),(1169,8707709976289488437393),(1171,9335097462319832473764),(1172,1261055726567235604),(1174,846825343151766330858523050071),(1175,4575080795294830805029),(1176,1126004373065261210),(1177,12987070831177568526368),(1178,9445602263833815417004),(1179,1585320401323089945),(1180,10330415389651463372805),(1181,1711436584052031539),(1182,29319919505397767626555414),(1183,125908847075461),(1184,63475689939775532546818195),(1185,101165808427141),(1186,188572754255920),(1187,14020088513050473963612),(1188,11806208974137992675345),(1189,4612194984565821653040),(1190,4501514520122959978537),(1191,120960573808661),(1193,210014908899393),(1194,117112149426308),(1195,1391671665264181284),(1196,1020100375804530819952653279273),(1197,15237506057473788264470),(1198,846777897163571333),(1199,1720442135448969310),(1200,1616859344019447902),(1201,12886466733),(1202,117657945956485),(1203,1607853794636169276),(1204,127008694296791),(1205,14430027923),(1206,29319919473846178935898120),(1207,15385147566807594008612),(1209,77380587593335379492044969),(1210,106115490029732),(1211,131957435981998),(1212,4095641104608263618604),(1213,1071984270167023791),(1215,1612350795918647366),(1216,1153027619828400288),(1217,1657386792527913008),(1219,1153060607928934560),(1220,9445818456958974943392),(1221,1153045214363574432),(1222,14020088513050473963580),(1223,9076870067985174544455),(1224,1139543209829400736),(1225,1040435979876712623),(1226,1153060609606820033),(1227,9445602263833815285905),(1229,1724930340168572950),(1232,9076843046387410083975),(1233,8560320698771720708229),(1234,14094969864054763257903),(1235,119861197504711),(1236,1130533264211607716),(1237,9076662876560772219028),(1238,1067476821644779680),(1239,1108016912322150575),(1240,9335183005970720981142),(1241,1612349146651205670),(1242,1040435979876737174),(1243,1044962121102721159),(1245,209465354412097),(1246,210015110225985),(1247,1085495068914893005),(1248,139101174472878),(1249,9076870068535266418886),(1250,37783101318059662709923844),(1251,77380587570812985120686244),(1252,210015110225982),(1253,1711436585461653564),(1254,1819489987679658030),(1255,3099395315889445421062),(1256,1747442840008957956),(1257,14295769269),(1258,3136320334185749331972),(1260,1333157302144147492),(1261,4575211414528975290444),(1263,1080994217999302821),(1264,29319919527918514005606420),(1265,106115355779217),(1266,34156250040703833568493572),(1267,1837530776884428881),(1268,34155733477832071730741252),(1269,120960574963893),(1270,13577312605488041033805),(1271,11806425149670160670752),(1272,3023129),(1274,990909030104211590),(1275,14130629332913497522198),(1276,37480722248671019093557292),(1277,13614134027244725207072),(1278,436899197338763296),(1279,1108007568553975958),(1280,1261054627055607827),(1281,1715907196182986784),(1282,139102516822197),(1283,1612406877454213221),(1284,936862535100989575),(1285,990909030104211589),(1286,936845490254913669),(1287,7637744768020833730696),(1288,1107991623957389462),(1289,12987016787981436035104),(1291,25636380731),(1292,127008492937366),(1293,1459212464192790532),(1294,103366241058964),(1295,623994323614019179416045093024),(1296,389298648012074461388361259451564802752516),(1297,127557309087877),(1298,175926222905361),(1299,1711436584052031547),(1301,227057540644958),(1303,60479649620016),(1307,5801467373239612149856075180589074),(1308,130857387729111),(1309,14094897806459651350560),(1310,108312969494662),(1311,127008023158934),(1312,1391629878721429524),(1313,210019539697758),(1314,118207567093831),(1315,210014103388219),(1316,33853944789827131569438764),(1318,1589788262325731336),(1319,1819489987478298665),(1321,9445602263833815417007),(1322,122060220809348),(1323,14430126215),(1324,1724914395572043808),(1325,4501428928088392564768),(1326,959382182505652371),(1327,115154353777909426801123369),(1328,14899929223),(1329,37783101291041914310328352),(1330,210014103625815),(1331,131957436063921),(1332,886461785994385625646570528800),(1333,1468220762757849127),(1334,14020088513050138124341),(1335,4612194984565821636688),(1336,1139534415078654100),(1338,968380033495408788),(1339,10330613552982870097937),(1340,29319919527919614859411478),(1341,1540298698834763798),(1342,1108007568553951385),(1343,14362091615),(1344,968382783885197465),(1345,30528513261094473547677716),(1346,84122438541444),(1347,1720437186975506497),(1348,828750302635262087),(1350,1108003720128938134),(1351,12544200348022960726041),(1352,1720437186371412047),(1353,4501514520123564343376),(1354,125908847091925),(1355,125908847075538),(1356,9445818463007429894320),(1357,1031425481885761669),(1358,1603340847884836900),(1359,4612122917624860639254),(1360,8302025743298712838329),(1361,1585329197751713809),(1362,1153054010859307228),(1363,14765695109),(1365,1013431976714305617),(1366,1013430876867518624),(1367,1071984270166999255),(1368,1040449725517054102),(1369,70126147096801536703266948),(1370,139104060448961),(1371,869295893421129864),(1372,125908377288852),(1373,11806208975237504303121),(1374,175926222913561),(1375,139102516822169),(1376,139102651064473),(1377,1085495067438252168),(1378,1153060607593439420),(1379,1013431976714674336),(1380,175926223011865),(1381,125908847075476),(1382,1031445275242569881),(1383,120960574455955),(1384,138554573168781),(1385,125908376780947),(1386,990879889287708733),(1387,1878034033519509524),(1388,936857587298803845),(1389,1135039063399170237),(1391,13577312605486631624745),(1393,127008022667411),(1394,4058720597062372016160),(1395,7674768869354546274440),(1396,8892253978219376681096),(1397,1139543212245655733),(1398,1062977070777794597),(1399,1108007568822427798),(1400,1085495068646211720),(1402,125908376821907),(1403,101165808427143),(1404,1013411081497002132),(1406,12581165902558564524052),(1407,562997787881906201),(1408,7859141737249454194841),(1409,968375085223190663),(1414,2292162377513541281969288222285846),(1415,959381083127947397),(1418,1040435979876712614),(1419,4612172460519766794272),(1421,4612181467719021535264),(1422,1139543212715376833),(1424,123709689569486),(1425,15101280465),(1427,59156893428488453847937601113900220436),(1428,227055460048958),(1429,7121298999747529801873),(1431,7932928701997742473351),(1432,950360688592978068),(1434,125908511531156),(1435,1720497661390233703),(1436,1720443784515035223),(1437,12544348973408069525524),(1438,1031445275242807444),(1440,70124818809616195329859720),(1443,72544293960510362747142292),(1446,1130524467044843668),(1448,1153045214430617760),(1449,945892588104166460805685567520),(1451,4612122914324513988628),(1452,869282699281612948),(1454,1837521980522930254),(1455,140754468642997),(1457,11363649242107861958661),(1458,10920936384940078211079),(1459,9224480048822248685746),(1460,1153045214430232721),(1462,693271812246240726328182636550),(1463,12617996332616565071891),(1464,1153045214430625985),(1465,132506252386497),(1467,31133160660864922755940356),(1469,56494725369673081613575009960063975428),(1470,1139548160517742780),(1471,1657386790648406055),(1472,126041880375618785197236244),(1474,14020088513049064382509),(1475,122060220211335),(1477,1720563081526566937),(1478,1715907196317302832),(1479,1022438075987951764),(1480,1585320401457225760),(1481,84122639843460),(1484,10268876934),(1485,53330676514869),(1486,123323420545420914286247968),(1487,191870819483724),(1488,37480131907821365780660300),(1490,1540282755446358023),(1491,210469454010749894714980565017),(1496,2140029502325107515398),(1499,1720435537305329726),(1501,9445602264933595480209),(1502,14899929235),(1503,11363649242107862130708),(1504,309517956776577237110430744620),(1507,3468379745756368805908),(1509,13577312605488510509093),(1510,188022327492633),(1511,3763541157889266212870),(1512,828750302635253896),(1513,1261021640901402632),(1514,1860055373164896318),(1515,1261021641035620360),(1516,1085497267938148548),(1517,4612194985664930512944),(1518,34155954870289456265691158),(1519,37783101318059662709833774),(1521,6937173413731375992848760355668055),(1522,13577366650333441073200),(1524,15385134050510213890067),(1526,689133216091668614),(1528,1603336999258267693),(1529,1842007985816510510),(1531,1044949476048052369),(1532,1711436585126027349),(1533,1657386792527716400),(1534,7674566190327676338309),(1535,886398317388639677134995267588),(1537,68725986828341),(1538,71335072983970160288530573),(1539,8539926918379562255679575762018345),(1540,15384967400829514850329),(1541,210014103650369),(1542,959372835851280534),(1543,34156176249234388490338350),(1544,11363649245956354228265),(1545,1724914395572043824),(1546,1062975421309026341),(1547,945823066051981443245023903788),(1548,37782363340203724858834988),(1549,1720442134777831503),(1550,97926090784100854744162325),(1551,12987016787981905371153),(1552,175934544551961),(1553,210014103412795),(1554,693272113813509267138646638617),(1555,7140101456226975225653219201122329),(1556,1013431976714305681),(1557,1711436585126060123),(1558,846844077627690162641904517140),(1559,123323420671532149682978848),(1560,1842020078028251140),(1561,7707625167041774001019491640000556),(1562,1720443784716410974),(1564,14094852765515978039321),(1566,222105711403052),(1567,115465624150921100168577086),(1568,1612356293946564646),(1570,4575080794195117850668),(1571,1612345298024652847),(1573,14647097629632178044934),(1574,10330568516986596392967),(1576,14094852772111974023247),(1577,14020088513049668321325),(1579,10920688686960572833809),(1581,10920792269752002215943),(1582,95509714830349899584135212),(1583,11363649248705133256724),(1585,14020088513049668362285),(1587,1085494517749563588),(1588,16980025497),(1589,2089311044680134223620899460161575),(1591,9076843046387410583687),(1592,12953575596),(1593,9076667380160198443158),(1595,11363487112520941248532),(1598,1783487578738401321),(1600,1783494178157273166),(1602,84122774159492),(1607,1107986675550830740),(1609,125906699329705),(1610,139103321989289),(1611,8744801638765108428936),(1614,79172421296209),(1617,1842018978516606982),(1618,1720442135448633391),(1619,63473152097326167998838627066333200455),(1627,1589832798251384880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695391,get4 s2695391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc33189cd054d 0x6e4586891501d6 0x9742cb872f036e 0x10cc28e886d06de) (w 0x1e1c16c8037031e 0x22c12e818f0686 0xc3d187890f16 0x29946118c6a806f)) (q (w 0xabc44387e712fe 0x15b41b780370212 0x82c43681b90ade 0x10cc0c7851d0e5e) (w 0x1e2c045802904ba 0xec3d085970f12 0x151201bc0030f46 0x17604586190866))) (q (q (w 0x1194532838709e1 0x165c37987cb0fce 0x15f418e8a64828f 0x19843748739094e) (w 0x7720ffc335187a 0x1ce40288661036e 0x17041c2857d0752 0x1a8c460874b08ca)) (q (w 0x1dec3ba87770806 0xf2c0ff8861112e 0x51c229845106d6 0x10cc17e82f700ba) (w 0x165c045825d0c32 0x1f9c653846483ff 0x1acc200420d8f96 0x11441e5820d0d8e)))) (q (q (q (w 0x174247814708a6 0x22c12e86190866 0x1e8401b81ff0b2e 0x1e2c3c480290076) (w 0x119a014c0030f46 0x10cc27f8033128a 0x22c14e84d704ba 0x1e8c3c480291736)) (q (w 0xce045878b0006 0x1606080050f0d 0x6c03a89270049 0x5fc3aa814d0242) (w 0x14842aa811d0356 0x1e2417a80050f3e 0x2d404580030f46 0xcc3ce81770986))) (q (q (w 0x1e2c01480c10f0e 0x219c447829e800b 0xd2c36386c90fce 0x190a00dc4e9066e) (w 0x1f9c5d2846513ca 0xcdc1a586c70f96 0x10cc29e800509d2 0xc3d1878904ba)) (q (w 0xa405d80c30116 0x2aac56f40058f16 0x1a8c16a8751099a 0xbdc12986b70d32) (w 0x962cb825d05fa 0x198c61e8c1310c1 0x624274825d091e 0x143d080250036))))) (q (q (q (q (w 0xcc3ce84c302ee 0x30406180bb0f0e 0x9743c584330052 0x1e2404580030f46) (w 0x1624581348007 0x6e058848d0891 0xa82012c6450f0d 0x1b243f38867111e)) (q (w 0xcdc014c34b0d8e 0x238c00d82f28067 0xa2406c401b851e 0xee2ac81d8806f) (w 0x24a02ec647035d 0x10e427140938ab2 0x3660be88f68163 0x2a8a08ec0710e81))) (q (q (w 0xd6c41d414789be 0x6be32489728357 0x20e20ecc9d516f5 0x184c1a241ff81de) (w 0x83646e86330c6e 0x8c6045877f0005 0x8c2012c0250115 0x1e1a012c02518d2)) (q (w 0x1941d7423182c2 0x16742cb86e084a7 0xabe0c682a2853b 0xd32179cb990245) (w 0x22fc184408f811e 0x19d41a6824504a2 0x1b3c3bc833702de 0x18643c380c10216)))) (q (q (q (w 0x22c26b8789004a 0xc7663480028613 0xeaa184c79d0612 0x1a4090434580a2) (w 0xd6e2cf887c80d3 0x18141d0c0ef1185 0x130c045878b10b6 0x9421987870182)) (q (w 0xe0018c690612 0xcdc1a788310f65 0x1e1c077816109d2 0x1e24325878f04ba) (w 0xc2400186470f46 0x31043eb4003863a 0x22e2c788c6804b 0xc2612c824d0d59))) (q (q (w 0x1532001c0150005 0xcb4321401590ba 0x21d42fc8595058e 0x119c1c280e70a9a) (w 0x18043e587e7117a 0x245c282431d89ae 0x206c51d8a771722 0x1acc35d87e70d0e)) (q (w 0x1e243cf818f0546 0x3bc3ee44018f16 0x135c3c38449818a 0x177c21c8400891b) (w 0x135c24684018bce 0x123e2da878702de 0x1334253c337011d 0x20fc55282f502ba)))))) (q (q (q (q (q (w 0x1e5c3c584bb0a36 0x1564300848f0f3a 0x12343ce448f8006 0x135c200848f0c8e) (w 0x123c323879d02de 0x1ff2200c5b50f0e 0x2e443db863b1476 0x12362ef87210ef6)) (q (w 0x2c9a247c18f1231 0x12de0c788670f72 0x19d2271c7dd0225 0x290415144f18ede) (w 0x31da27ac28501d6 0xcd461e89cd10fe 0x5bc27a84f10cc6 0x13c602c805509ae))) (q (q (w 0xd6e61e835b0d55 0x3ae21d80eb09c5 0x30f41ad82f70051 0x16427881890cc6) (w 0x135c075825d00aa 0xbf41ad44e382de 0x1ef4089435b85ee 0xd6e2e9835a89e3)) (q (w 0x15b427fc8671701 0x139c1a783b90d92 0x199c1ad8c3d09c2 0x22ac17e825d0cc6) (w 0x13d437a805500b2 0x3d22a2c25d031e 0x5842a240f589fe 0x1e243c587a30f3e)))) (q (q (q (w 0xd40de44018802 0x6f648d81df006b 0xd1a200c4010f0d 0x1f9c3908c7714ca) (w 0x1a0433f868910ce 0x21f408c8331066a 0x9740b784d709c6 0x138e21f83c0868f)) (q (w 0x7f41c8861311c6 0x894300897b0a92 0xde429988bb0432 0xd1a2a2c5550a42) (w 0x15fc3d185450b2a 0x14842aa83790a66 0x29c21a3c0030f2e 0xde445d817f004e))) (q (q (w 0x1e742c7c5210aaa 0x10040018797068e 0xd1e3c3878b0f12 0xa8a200ccb70a09) (w 0x1c5433887e71082 0x110443145998e42 0xb1408945bb819e 0x58c26c80ef0a0a)) (q (w 0x17be2d585d88bd7 0x140417a84910a35 0x1a244338721054e 0x156449486010d02) (w 0x58c3d1818f09ae 0x1e2c3d1858d0f3e 0x30b22c6c7890f0e 0x1a0433f88670f96))))) (q (q (q (q (w 0x1e7c0c780ef0226 0x8fc04c462989ae 0x166428284030756 0x16540c3801f0046) (w 0xde42a288bb02fe 0x8e290878b0aaa 0xd642488b4d0c65 0x166463886c5126e)) (q (w 0x61c10c802712ca 0x8c0bf85330b2a 0x15541bc85451176 0x18a4290816d0efa) (w 0x1e2c001879708c6 0x16d426b87870f12 0x2663c381630b1a 0x167c34a803511dd))) (q (q (w 0x196c35184ff0b72 0x16439087170b32 0x63c4b6850500aa 0x1de42b78306806b) (w 0x1c0447484ff0e1a 0x279c50d843908ca 0x199c37086c10daa 0x186402a80590cae)) (q (w 0x8fe20280eb0006 0x1bd434085bd09fd 0x63c01a823f0232 0x1b1201ac0eb0f3e) (w 0x5fc299821912ca 0xde445d835d06ae 0xd429080230aaa 0xc3cb853d08c6)))) (q (q (q (w 0x173c0b6877d0f16 0x26432487a30f12 0x8e3c383470f1e 0x22ec0bf80271095) (w 0x1484264855506f2 0x9e0138460806b 0x8e3c381630045 0x1a042c784b70f3d)) (q (w 0x12ec3c4878b1252 0x1e7432580030f2e 0x10ac3be40998f1e 0x192c25d851902be) (w 0x5fe0ae878f0f3a 0x8c04c80030f2e 0x1412011c3470f0e 0x174c1a7409996a6))) (q (q (w 0x22ea11fcc3d069a 0x29ea183c5210aaa 0x1e5a1a3c95309d2 0x10e424643578006) (w 0x195426b84670b6a 0x13141e043598f1e 0x8d40fe435d8966 0x1f9c2ca8826891b)) (q (w 0xe1438a88750f96 0x12ce26b893d0a0a 0x17cc308882b0781 0x1804610851a8a8b) (w 0x1124594867e8a37 0x1e3c19b84e9018a 0x9ec0d785da8893 0x1df41e88b40835f))))))) (q (q (q (q (q (q (w 0x100c0d787a3081a 0x71416781d10966 0xf420d7c79d0642 0x1e8c25981ed081a) (w 0x7440d786490356 0x1e740e28601059e 0x1e7407781630aba 0x8c2248c950357)) (q (w 0x6be12c8c3c8047 0x165443a87d51259 0x177c3db863b065a 0x1f2c30084d7063a) (w 0x6bc1a8431d8fce 0x4c29641af869a 0x6bc0f889cc8893 0x8fe33181af847e))) (q (q (w 0x2c52259c2830541 0x165419685510bf2 0x11ac41387b7070a 0x18043e587e708ce) (w 0x16544c784648b1b 0x1e1a2ccc6430f6e 0x33c00540238046 0xa9c10083508b73)) (q (w 0xce45f145d385fa 0x290c2f885f50c0a 0xce630287cb0fce 0x17d605a85250ee1) (w 0x2d42fa8acb0f3d 0x1d6a2fac4bb0046 0x10fc27b46298be6 0x12ec552803b10c6)))) (q (q (q (w 0x16541c2890c8c57 0x1f2c3f38b8b08d6 0x2b243c7463181de 0xca418a86310d8e) (w 0x12ec314863305ea 0x8c05a85f50ab6 0x157421880148beb 0x1d941ec845f171e)) (q (w 0x1e7200ac4c90c5e 0x1dc22fac4e90bea 0xdfc1e04629816a 0x18a62c7862886ff) (w 0x18aa317c1c90419 0x12ec231820d0392 0x18a601180b50c52 0x2f40868055047d))) (q (q (w 0x18a43ce410d816e 0x8fe00187970bea 0xce418e85570029 0x1f2c26b8601038a) (w 0x10e430683a0802b 0x14140d784050d7e 0x5bc36387151722 0x135c3c787a3002a)) (q (w 0xc760e2831c802b 0x1b1c3c784c90a35 0x2d400a855b063a 0x45a00ac23f0046) (w 0x19fc08681af1162 0x43605b80bd0d8e 0x1f2c3f380ef068d 0x1e8c3c4816f021a))))) (q (q (q (q (w 0x3bc2c6410d8f1e 0xce62ac87d4863b 0x2c5411a85590bb1 0x1c5428284030672) (w 0x18bc10685ab063a 0x4343c784c902de 0x135c011801505b2 0x560018797047e)) (q (w 0x218c1cc85f70ebd 0x195405a855d0e26 0x22a086c023002a 0xf0458a85af12c6) (w 0x17ec2fb843f0aa2 0x1d6c0e6839906ea 0x18042c7871308c2 0x130c05a810d05b2))) (q (q (w 0xd5c01180150caa 0x22c323879c8117 0x172431a408b802a 0x17dc1f8854b11ba) (w 0x71426488630be6 0x195405a855b0c02 0x436001879709f2 0xfb408b80550dc1)) (q (w 0xd6423588270d12 0x135c27c87cb0fce 0x12a211ac78f02de 0x195c377870b0822) (w 0x2414280850500aa 0x8d433f8715022e 0x16d426b80030c32 0x1e3c0b784f90caa)))) (q (q (q (w 0x2f429e878901de 0x54045810d016e 0x5f418740158046 0x18cc2f988628117) (w 0xc3cb83210992 0x43600a8023016a 0x15401f818f0149 0xdac59e829d0f3e)) (q (w 0x209c21885e308be 0x1e5c264846708d6 0x2963f387cb0006 0x16bc13480910481) (w 0x3cc46383c10392 0x1f46388035168e 0x1df40bc814d00fe 0x3bc052867f120a))) (q (q (w 0xc8426481ab0f12 0x1e5c2e7879d0f46 0xd0c086864b0c92 0xc05e80b7002a) (w 0x143a00ac023016a 0x543c5402381e2 0xc84325808a802b 0xcc452740358986)) (q (w 0x45a045c351069a 0x624354409184ea 0x43621c8466814b 0x543c341ab89c2) (w 0x191c25d883e846b 0x1c344a782a6847f 0x9d635685a68483 0xa760ef88b5054d)))))) (q (q (q (q (q (w 0x3042187c02f0e45 0xfac3be431d903a 0x1f2c3ef4339896e 0xdac47a43478cfe) (w 0xcd4122834e86af 0xfae1c983ac86b3 0x24e21f6c0591861 0x1f2c04c441180b2)) (q (w 0x273c5df40998fce 0x119c01e8bce88bf 0x35c23044a988ca 0x146e2fb85388a1f) (w 0x29922c7c2cd1355 0xcec32145a78b2e 0x2f405b86668b9f 0x158c1bc83aa8bb3))) (q (q (w 0x18a614b8a9c8beb 0x2ec2119c5630465 0x654224462b849a 0x158c45d44499272) (w 0xec402383a68c5f 0x3ae05b80ea8c63 0x18ee078838908d5 0x30a221dc43b16dd)) (q (w 0xe244ad464582f6 0x97c62b40f181e2 0x196619e89308caf 0x196e31a89df0569) (w 0x14e2336c3d90c69 0x1e3a346c1a70702 0xcb458a46958c92 0x1ea41ec865a8d43)))) (q (q (q (w 0x281423085f30bf6 0x196e26480e3064e 0x207a355c70d105d 0x16a44e146b98202) (w 0x1afe3688ac88b53 0x29b417f86c18eda 0x5460a881528d8b 0xb1a0a9c0c10225)) (q (w 0x4dc31946e18202 0x10a454b8526826f 0x1e5c21f84af0c22 0x1e6c09b88908a4f) (w 0xc25785150c22 0x12bc2938510826f 0xc7c31b4137826e 0xc84319431f8b0e))) (q (q (w 0x12be3258611095e 0x1512293c64b1329 0x149c3cb84bb16a2 0x2efa293c17d0c96) (w 0xc3cd454592ae 0x452374c5270c23 0x2a409a46ef80b6 0x8345a3821d0292)) (q (w 0x130c55a817d06d2 0xcf425789c10c96 0xf0209ac33f18e2 0x18dc19ec5891542) (w 0x1e7c43382a105ea 0xda632580c1096e 0x195c0c3833d138d 0x114c1b583730f46))))) (q (q (q (q (w 0x219c34f83690bce 0x30425b879f1022 0x15ea19ec4c30c96 0x4540ae80e70642) (w 0x192c19e86850232 0x30409a805b095e 0x1ba4164878b0986 0x1a045e941358a4e)) (q (w 0xb243c580c1026a 0xd43be805b0a4e 0x6143258518806b 0x130c01a84af0836) (w 0x2a01acc950f12 0x29845de81359446 0x6162778413071e 0x145a01ac0350f0d))) (q (q (w 0x16c5eb433d89de 0x130c5a883c086d3 0x60c257864b130e 0x17dc2364035806a) (w 0x4de27681368307 0x11bc239848709e5 0x464009845686e7 0x20443908689017e)) (q (w 0x3c08944138e2e 0x9dc04e4487822e 0x195431b44af885a 0x1dcc6038774896f) (w 0x147461a85971296 0xb4406c44f38ad6 0x92c12689168a2f 0xa4408180b28497)))) (q (q (q (w 0x1cf42be4527888a 0x10244f6457b8d5a 0xbd442382b08afb 0xbfc1a54637852a) (w 0x5f418683628d0b 0x41e05381068d3f 0x312a356c4c1158d 0x2f5436346e98176)) (q (w 0x1be62b48a6e8deb 0x15021c5c7430715 0x118237fc54314d6 0x5ac1a84705897a) (w 0x12b454b435184c2 0x152411d85b28e0f 0x17742a245498a9a 0x63c35e8947065e))) (q (q (w 0x594419432f8ad6 0x1c2e0b088328bbb 0xf540d4801f0755 0x6a646785330432) (w 0x8662f883d70cd9 0xf5e28e8c4714d1 0x17c631187fb13dd 0x219c3e6893b1821)) (q (w 0x19b60b889488c47 0x11a643387cd08d1 0x9a283c49d0a0d 0x5e450740278056) (w 0x1c7e134830c8e1b 0x2632342c25d0d09 0x19c43b4829f0bc2 0x15ac54e872d0e56)))))))) (q (q (q (q (q (q (q (w 0x1c964788c728e47 0x1cae26384b50781 0x53239cc44114b9 0x2cba0a2c14505ce) (w 0x13b457742e785a2 0x1d0625a845a8e7b 0x144a382c0d70e09 0x34422d4743897a)) (q (w 0x804153475b8882 0x844aa42018406 0x1c14544812908b6 0x8606b8177097a) (w 0x22ca101c1651575 0x1304041445b89ae 0x34c0904083877a 0x1d7e36882028e0b))) (q (q (w 0x17723b2c59d1831 0x18344af45dd84b6 0x1b7436f86a709a2 0x17040db8c0e89a3) (w 0x1f9c3a589b3148e 0x1b3427284eb110e 0xcdc1a7887d0d8e 0xd923b7c25d02c2)) (q (w 0x134437f4365861a 0x1dc644387e709a3 0x265a3bfc43303fd 0x2ca38fc9810e3e) (w 0x12242fe40b38526 0x1e063018a7c8527 0x165c44387e7187d 0x18d42e486328f7b)))) (q (q (q (w 0x17262fb8aaf0be6 0x15023eac4df1815 0x10c42f1846d070a 0x155411d854c88db) (w 0x16cc2ff83950a42 0x1941d4423b8b62 0x150613e8bba80cb 0xb0a2d8c39b1561)) (q (w 0x1f5e30182910206 0x1f6e03383930be9 0x1dfa3eec37910dd 0x21142df477f8936) (w 0x16ce11e85b28fc7 0x1fee1bd82df147d 0x5dc00380d30105 0x26626b80988107))) (q (q (w 0x83e172820f0919 0x1972246cc0507c1 0x2da23fec0e901da 0x1292402c17b097a) (w 0x31ba252c4ab076a 0x152a255c6010732 0x6c15882b90b66 0x19a2407c2890c02)) (q (w 0xaee14482b10576 0x7244bd823d058d 0x26fc407423d8c02 0xb1c1fd82e50782) (w 0xa2429086010eba 0x2ac22284410be6 0xac2334c447015e 0xae614482e50572))))) (q (q (q (q (w 0xf642c880930781 0xaac172c5370a6a 0x180400d89b50626 0x11042f981f90a42) (w 0x6e22380af088a 0x6c15c86690a95 0x6e29086010156 0xfec4bb89bf0781)) (q (w 0x17f430a875d0a96 0x180429082890036 0xab417240ab83f6 0x2ac15d80a7136a) (w 0x184c174861505da 0x7e400d85fd05de 0x6e14485210c02 0x14d410d80cd0569))) (q (q (w 0x14840e481fd0346 0x16ca055c01b0512 0x7f415685350b06 0x29c11e82c70586) (w 0x1d741fd801b0512 0x180429080ab0a96 0x14d410d82b4814f 0x894320421b8346)) (q (w 0x1e74339879a8557 0x14443d287970f1e 0x12244fa88cf073e 0x194430b8485077a) (w 0x40c05785fd0556 0xfc44d7823d0592 0xfec053821b03fa 0x2ac3ae854b070a)))) (q (q (q (w 0x148430080090036 0x148425540098512 0x14840e580090016 0x18041cd8c6e8013) (w 0x262aa80088037 0x1542053c4c50c69 0x68c4ba40ab8b66 0x21f2057cc710616)) (q (w 0x37c005421b89d2 0x15442d982c6847b 0x8f6066823c8557 0xae63c180030f09) (w 0x116215dc6110f2d 0x2a163c43f096a 0x187a065c0cb01b6 0x816180834b040a))) (q (q (w 0xb963d8822f1041 0xba625684b90781 0x1b82027c173009d 0x154c2d442ed8c06) (w 0x2be19f80ae85df 0xb9a135c64904d5 0x168440642e781fa 0xf6605b84f4873f)) (q (w 0x95a1f8c3c71741 0x266c4e4424b8496 0x4cc32c425789d2 0x4c2099c615061a) (w 0xdac1a241318522 0x26f443d8ac8868b 0xb2463882be87f7 0x14842aa8818888f)))))) (q (q (q (q (q (w 0x33c56744858bfe 0xe045c785368913 0xcdc10d43818342 0x12b603787048437) (w 0x15ea25cc25d1579 0x2a0c43544c5879a 0x14de2cb876e89eb 0x1c1a2a5c4bd154d)) (q (w 0x1c8404c4551887e 0x2f1a04cc67f0d12 0xde40d4457b8182 0x14ca183c521060e) (w 0x22822d4c377192e 0xfb408c45b38512 0x279c28341198226 0x30bc26a84cf0772))) (q (q (w 0x4a606b812887db 0xf7e10e83df0b25 0x1c2a26ac4d705c9 0x2e34305450784ba) (w 0x27422c9c2f90662 0xe142a445fd8d4a 0x10cc1d0454988ca 0x5a426f88e08743)) (q (w 0x1846303860b866e 0x2fb2309c57512f1 0xda230ac39700ea 0x7c45d46178d12) (w 0x318a30fc5f71566 0x94618082511406 0x182a320c87b06b1 0x3bc235460b8936)))) (q (q (q (w 0x1a6069806888d7 0x3bc21d848716ed 0x34e26c81630f8a 0xc1a334c49b1205) (w 0x60c55743078aaa 0x1a96323888a8307 0xeb2185c30b0f15 0x5c2fe404d809a)) (q (w 0x17fc1ca8182802f 0x163e2f6858e8307 0xfbc4268ca51491 0xa2a1f7c7b10c7a) (w 0x114448088110b6e 0x16c4005428b8936 0x16de451895e8b63 0x1b8614482cd1601))) (q (q (w 0x1fb218cc3190f15 0x1c5c21a470581c2 0x1b4e30386d28e0f 0x1fe2385c0c116ad) (w 0x137c4f0475d8182 0x204438b86688edf 0xf446646699676 0x238418182fb045e)) (q (w 0x2c6c53c80bb0186 0x19a43ff860708b6 0xf624d843309ae 0x135c53c85df11c1) (w 0x8be1e685788177 0x124430d835708c1 0xe54032800a86af 0x2a14090406595c6))))) (q (q (q (q (w 0x7c1d443cd895a 0x12b61c983a6803f 0x2fa2164c2c90f15 0x10c15e4579850a) (w 0x1cf44d34783808a 0x1e16301810312d6 0x2a3f6c9d30f15 0x2a9a3adc75b004e)) (q (w 0x1f9c59c47f98922 0x1b1630386c48fff 0x1f1a406c4f71359 0x273404547c785ee) (w 0x1a24453408b86b2 0x20660608b3a901f 0x23f436485e115ad 0x1e6240ec25d13de))) (q (q (w 0xbfc1fd48258006 0x205e40b85009057 0x272a0d7c91d035d 0x234c32b482f9376) (w 0x2d41ab483184be 0x63c3dc896f09fe 0x20de4a6884c86af 0x20e655384890015)) (q (w 0x1f42212c4250a31 0x902304c609099e 0x188a120c18f10ce 0x264a120c2410922) (w 0xb7c2d8483b867e 0x20fe33383ec8b63 0x63c364869b048d 0x734446424784ba)))) (q (q (q (w 0x1e2a420c5b10016 0xcc418e40498092 0x1ffa18ec28305ee 0x206406086f30516) (w 0xa2e30384d70866 0x2402198c4031445 0x58425347ff8866 0x206616f881e894f)) (q (w 0xad2393c7271099 0x43240fc28d01a2 0xbc4619410d899e 0xbae17e82ea899f) (w 0x1e42308c49b0c21 0x10fc3a04825904a 0x21164d089b68e83 0x1f6206ac0d50f15))) (q (q (w 0x2c8c51144cb8996 0x3940138b308fb3 0x5ec212484f9416 0x216e2ce8bde884b) (w 0x171a42ec2f711f1 0x307a1e2c8f5078a 0x20c2162ca77058a 0x1fa44e548318806)) (q (w 0xf1c1994865986a 0x1222199c5c10b8e 0x1bd4564486b897a 0x10243b846f5866e) (w 0x15ac4a387f10ec2 0x1dc6303851d0b2e 0x1fc63e68c190e05 0x127427d87e309a1))))))) (q (q (q (q (q (q (w 0x147461a8c1b0ee2 0x13462cb856b0c0e 0x9642b781930415 0x109626084248ee3) (w 0x1162260c4c9154d 0x137c400437f86fe 0x1c0a3f1c5970c0e 0x20f2268c4d10fd2)) (q (w 0x9f457347e981ae 0x25743c5486d82f2 0x153e2ac854e90df 0x1f623c2c8710f09) (w 0x2f2c295487b92d2 0x38c3c5487f8ade 0xa36146878a81c7 0x222e2cf81b50b89))) (q (q (w 0x7b218fc649063d 0x1e2a446c1e9055a 0xacc3c54197832e 0x1eb63d6878a8567) (w 0x1e2a158c2b10f15 0x3743c54317862e 0xad615a878a81bb 0x1e2a15bc2b70f15)) (q (w 0x3343c540df81be 0x326064878a819b 0x1e2a068c0d10f15 0xab43c540e581ca) (w 0x6760ce878a855b 0x1e2a0f1c1e30f15 0xa243c542cd859a 0xaa6154878a8513)))) (q (q (q (w 0x1e2a188c3110f15 0x67c3c543138626 0x68e0d1878a833f 0xb620d3c1a70f15) (w 0xa540d842d9852a 0xc9e193878a8363 0x1e2a192c3250f15 0x23cc3c548919216)) (q (w 0x1f263e4878a912f 0x1e2a44cc91f0f15 0x28143c5489d9356 0x2286508878a913f) (w 0x1e2a451ca1d0f15 0x2b343c543238646 0x1fd63fa878a914b 0x2aca458ca9b0f15))) (q (q (w 0x1fbc3c548b3852a 0x22d646c878a8fdf 0x1e2a461caeb0f15 0x2d7c3c5467b8cf6) (w 0x8e611c878a918b 0x1e2a01bc0370f15 0x323c3c548cd9362 0x1f0e3e1878a91a7)) (q (w 0x1e2a46ccc930f15 0x23ac3c5487990f2 0x72e0e5878a91b7 0x1e2a00ac2950029) (w 0x1a343c542338466 0x18de31b878a8d1b 0x1e2a11ac2950469 0xa540a2465b8cb6))))) (q (q (q (q (w 0x6a614a81a8828b 0x1e2a10ac2950429 0x21443c547398e72 0x2be057878a90a3) (w 0x1e2a246c2950919 0x243c5423d847a 0x111e223878a8013 0xc1a2d9c5b30f15)) (q (w 0xa5430f4307852a 0x187e370878a852b 0x1e2a2c7c58f0f15 0x1d6c3c546e1903e) (w 0x207e427878a8eb7 0x1e2a427c9eb0f15 0x224c5b1478b911a 0x179c490436f86de))) (q (q (w 0x4c008845388a6 0x14742cb86fe8023 0x1fc1bb83e08dff 0x224e0c482a6911b) (w 0xaba470c4c70781 0x1b440d742af817a 0x184587800a91c7 0x1d5e3ab89ee91d7)) (q (w 0x12c44c58b210a31 0x10f41bf433d867a 0x1174568851a86ff 0x2c0d380e5005a) (w 0x135c16a445d8e72 0xe5456c80648a37 0xc0c0c9872280cb 0x23c655385b88e47)))) (q (q (q (w 0x14e23d6c2cd0f59 0x11842fb80db042a 0x152c00540db88b2 0x23ce2538786842b) (w 0x1e1c17f86f50f45 0x1bd63d2878f0f42 0x1e1421e8a570429 0x23de5c886e68f0b)) (q (w 0xaaa47cc0030f49 0x1d545ac42ab8bee 0x262425f851891fb 0xddc2c08bd8897f) (w 0x158c0cf853a8a33 0x157c16e83b091ff 0x241631685909207 0xb2485c0d71571))) (q (q (w 0xb60d28539043a 0x1e940d2c2ff0fd5 0x1e6c3c784c90922 0xea41c980cb1596) (w 0x10f457a807b06f2 0x1fae1688ab6843b 0xea41c980cb043a 0x8761bc8af500f6)) (q (w 0x69c34689050569 0x2c565802d043a 0x17ec1dd83930196 0xec42af83a90bee) (w 0x23841bc8af500f6 0x20743d2402d887e 0x143a065c7890f46 0x1642016c379005a)))))) (q (q (q (q (q (w 0x66c16e81a787aa 0x17dc1bc862f102a 0x1b2210ec02d087e 0x1e3a234c66d08d2) (w 0x1e24234866d8fd6 0x1a3417f866c8d1b 0x61c37c85388cdb 0x1df418387a10cda)) (q (w 0x1e7420b83f30f46 0x12441e082dd0f4a 0xde406b850f107a 0x2c8c201807b0bee) (w 0x87457a843f005a 0x143e1f983c0843b 0x158c40a83ad07aa 0x1ec21f85f706f2))) (q (q (w 0x143a29cc02d15ea 0x143e2fb83ad044a 0xd741ea80db014d 0x29e21f85f30782) (w 0x171206dc0db0c69 0xf562cb84d713f6 0x36e2f984c901b5 0xafc1688a870f1d)) (q (w 0x146c5db81b3065a 0x1f9c2fd85ed0b2e 0x1df412f85c70e8a 0x1e243ce87a30f42) (w 0x105c06d85690f36 0x143c2af8555014e 0x1ec21e8379043a 0x10fc0168b230806)))) (q (q (q (w 0xf52053c53915ea 0x100c3e1878f02e2 0x1e843ce879b0922 0x1e243d1877d04be) (w 0x105c1f983ad0aaa 0x22941e983c1082a 0xb45918539014e 0x17ec21f843d00f6)) (q (w 0x2822016caf506f2 0xb448540a7882e 0x7414a8ab8805b 0xf0200ec37900e2) (w 0x2c28c80671586 0x12242fb843f1166 0x157c1bc8459127e 0x2c20a87da81b7))) (q (q (w 0xde422083c11166 0x105425641718abe 0x16e455c41b38782 0x131c25a81b302e2) (w 0x5c61bc855f01b6 0x12d40b8801d1205 0x762af837901b6 0x17dc0d981cb0015)) (q (w 0x38c41e8ab90e82 0xde400e87390abe 0xe5c5c383ac803b 0x5c6218832a81b7) (w 0xb43c381610f1d 0x18405384f68367 0x61c37685c08397 0x72c3be865704be))))) (q (q (q (q (w 0x1dec3bb86a30e96 0x1e843c4859712be 0x17dc2aa85630c0e 0x133400584590c62) (w 0x1d0c2a584bd10d6 0x1e140ae87a306f2 0x743ce85511646 0x6cc1a1817f0f4a)) (q (w 0x2b4a0bfc02d0f0e 0x1f9c41341b3819e 0x58c0bf41cb8f96 0x2a0bfc02d0f0e) (w 0x87603580610366 0x1e6c0778a4d126d 0x5fc0168787166a 0xa5625e879d0922))) (q (q (w 0x2d407082c50f69 0x12f43ce81b3052a 0x1e1c00e87a30922 0xcae3be8051005a) (w 0x1e821e9c40d0bd5 0x192c2aa87a5186a 0x1d0c5a88631099a 0x19fc3f383d30f3a)) (q (w 0x2d4070800b021e 0x5fc00e87a306f2 0x3bc3ee877d00a2 0x8741958a950f36) (w 0xcac230802d0f0e 0x1182195c21d06f2 0x1e6a14ac379052a 0x2c06d83d387a6)))) (q (q (q (w 0x6cc14a80b501c2 0x2c8c1fa83a50f3a 0x743d183790656 0x1df4028802d0f0e) (w 0x2b2a06dc3bf043a 0x22ea14ac0db0e56 0x741bc82250352 0x171c4f88a768353)) (q (w 0x252a112c25f081a 0x8943ce8743099a 0x12342b485890f4a 0x6a42aa83a50f42) (w 0x11c05a878706f2 0x1e8c12f800b00ce 0x3843da821d0efa 0x7406d872b0fba))) (q (q (w 0x11e016829501c6 0xde402382c70781 0x17dc54b404781b6 0x11e06d872b008e) (w 0x19c02282d90585 0xbfc3ab40438086 0x1ed424884c90f4a 0x2ae43828459016a)) (q (w 0x1e8c1bc85f70366 0x1163c7817f003a 0x1df42b48c1508d1 0xe8c3c488eb0be2) (w 0x233c17f83a50ac6 0x131c264879d0f4a 0x1e8c1bc8491097a 0x1143c7817f003a))))))))) (q (q (q (q (q (q (q (q (w 0x17ec02140458366 0x11422c88390bda 0x78a021c02d06f2 0x741bc88ff15b6) (w 0x1df420683d4808b 0x1e243d088eb04ba 0x1142aa83a50746 0x17ec2fb879d119e)) (q (w 0x20f424884bd0992 0x1e6c0d984611572 0x1e3c02180e3166a 0x5fc00e87a306f2) (w 0x3bc26c80908087 0xb43c38b350f36 0x1e8c206805102fe 0x1e740bc877d003a))) (q (q (w 0x116021804702fa 0x2d409d8a9507a5 0x5e43ce877d008a 0x1e8c021804702fa) (w 0x10e0168787003a 0x2cd43f780d10015 0x1e6c0718b34808b 0xba41c9845c808f)) (q (w 0x154459183a90976 0x2460218379003a 0x207c2f685fb11cd 0x24439c83a9152e) (w 0x10c1bc85511646 0xde4071846081b7 0x6ce17a866e8353 0x12440bf82890562)))) (q (q (q (w 0x1fb43c7825d0352 0x36c3ce801d0f46 0x234206dc04701c6 0x158c47f823307ba) (w 0xde40d480db0f12 0x2a06dc043003a 0x1b843c580e5009a 0x164456d8213056a)) (q (w 0xfac005404d87ba 0xd7415a86e101ca 0x17e402681e38c5a 0x158c0cf88ff0c5e) (w 0x136021801d06f2 0x78c56d80e30569 0xf74021801d06f2 0x68c264859083c7))) (q (q (w 0x78e1ee801d03c6 0x84e2fc82a91175 0x1e8416480870f1d 0x84c0f185330a42) (w 0x36c00e87a306f2 0x1343c480910f3a 0x84e26b8a6283c7 0x1e943d184910f3a)) (q (w 0x7404887a102fe 0x36c1568b350f36 0x87626481e30aaa 0x1e8424882130f49) (w 0x228a112c7a30f3a 0x1e8c12e84910366 0xb243ce87890f1e 0x36c048804d043a))))) (q (q (q (q (w 0x1df206dc01d02fe 0x344162800b014e 0xd7406d80b501ca 0x10c0bf8379044a) (w 0x155402687890922 0x1e74016878703c6 0x11c00e87a30122 0xbfc06540478352)) (q (w 0x5f4406404d8f4a 0x16242b4804d0f1e 0x13605a83bb091a 0x13427183930429) (w 0x2a5c56585f70882 0xea43c2804702fe 0x154459183b10ac6 0xde4021801d0f3a))) (q (q (w 0x1762026c79d097a 0x34a048c1190046 0x1c343be40a78162 0xc1a065c24304be) (w 0x2f6a069c01d0722 0x5041d480cb0806 0x84c3cd8b35071e 0x1e2406987a10b2e)) (q (w 0x10c0bf87a306f2 0x12443d2804d008e 0xeb2065c01d0e56 0x1e84109879b071e) (w 0x1e8c1bc88cf0a42 0x1e94026804302fe 0x131c00e872b0922 0x158c06586f481a7)))) (q (q (q (w 0xb400e80d30aaa 0x1544f440cb808e 0x3bc26c87c1127a 0x1c5404883ec81a7) (w 0x22f438487cb0d12 0xe0459e87890862 0xe643ee800b01c2 0x155446785a9070a)) (q (w 0x10c0bf83790a42 0x11c3d2801d0f46 0x1340658a950f36 0x20fa06dc02d0f0e) (w 0x466343881b090e 0x34c070811d0f11 0xbc00083890016 0x1e940778a9f0f42))) (q (q (w 0x1e1c026801d0f46 0x2a543cd80db005a 0x606587dd02fe 0x13c449e800f13d1) (w 0x3e26c80ef0f82 0x12742b8890f03fd 0x121c1a382a281a7 0x3c0698b77017a)) (q (w 0x1e8400081190ed6 0x1e8c0778a9f09b2 0x1341ec80db003a 0x1e6c3d2802d0f0e) (w 0x5fc02380cb152a 0x46631d811881c3 0x38435986bb0f96 0x5fc00e87a307b2)))))) (q (q (q (q (q (w 0x36c3d080470f4a 0x1364016878701de 0x32c54a879b009a 0x466474811881c3) (w 0x17ac3c484030be9 0x19741c280bd031a 0x34c3738001001e 0x11c02181190ed6)) (q (w 0x3bc5ee8a9f09b2 0x743d187a502fe 0x1340658a950f36 0x36c3d0802d0f0e) (w 0x11c0bf80eb01c2 0x13426c802d0f0e 0x60658a950f36 0x39c2e289f1021d))) (q (q (w 0x11bc2cb805b04be 0xfd43d087890efa 0x15542b18403082e 0xd741c783ad0752) (w 0xde459a8a95016a 0xb43c3801d0f46 0x3e000804302fe 0x1f9c3e584d7104d)) (q (w 0x1de453289da8087 0x29e438a88e91722 0x135c2cb81cb08ce 0xfc421c80ef17ba) (w 0x135c2808505080a 0x18640bf844b0e2a 0x1e8400e87a3009a 0x1e1c0008047002a)))) (q (q (q (w 0x136007879b005a 0x1f9c3e58c390f45 0x11c00a87a1003a 0x1e6c01687870002) (w 0x2962007c04d001e 0x2ec200ac9bd066e 0x61c229402d807e 0x304299853506d6)) (q (w 0x11e3238aa4807f 0x180c222810308ed 0x177c59b846c809b 0x40423a40cb8b2e) (w 0x30e061836e81a7 0x93412c82f90fe1 0x8fc15d40db8ee6 0x3ae27683c081c3))) (q (q (w 0x1fd401387550b1d 0x1b6a013c61f01ba 0x14b429580130ada 0x4664b0897e8027) (w 0x22e20886630115 0x165c44387e70049 0x4762ac8182804b 0x22a0a0c8d90f11)) (q (w 0x1b4434486a316ca 0x100447187508117 0x18f20bfc25d15be 0x27dc31f41a99086) (w 0x72e16e83a88367 0x1e220f1c1ef0f11 0xa34159419f833e 0x19ec3be40c98192))))) (q (q (q (q (w 0x84e080823883df 0x3ee07d80ff0015 0x1e2207fc2890f85 0x7ac3c4406380c6) (w 0x85616d8a4683d7 0x311415185e517e1 0x7bc0054207840e 0xb340ae812283df)) (q (w 0x5940f7421d81aa 0x87407e80f902ba 0x1e7a07cc231059a 0x1e8c3d287a109e6) (w 0x10a42af86a481fb 0x8764d4863483df 0x1e22112c3bd0995 0x19cc47c42338aca))) (q (q (w 0x1a60b980688473 0x163a11fc66911f1 0x109c436425981fe 0xa5625e8644851b) (w 0x1c7a154c93311f1 0x1dfc47c42ad82f2 0xb1e1448446858b 0x18da145c28b11f1)) (q (w 0x167c42d42d985fe 0x9e07f802685b7 0x2102085c4d70215 0xf447c42e985be) (w 0xc1e24a8608807b 0x42195c56d0789 0xd5c1204011817e 0x9061368788817f)))) (q (q (q (w 0x1e22136c26f0f11 0x6643c4426f84e2 0x65e0cb87888333 0x1e22132c2650f11) (w 0x9ec3c4427184f2 0x9ee2b0878884f3 0x1e221a3c5570f11 0x156c3c443578ac6)) (q (w 0xdbe2ae878886bb 0x1e22167c2cf0f11 0x1cc3c4426784ce 0x1de03b878880e7) (w 0x1e2203cc0790f11 0x19c3c4406d80da 0x6760ce878880cf 0x1e22169c2d30f11))) (q (q (w 0x6fc3c442cb8596 0x7060e08788837f 0x1e220e3c1c70f11 0x66c3c441c5838a) (w 0x6860d087888337 0x1e22038c0710f11 0x70c3c441e183c2 0x79e0f387888387)) (q (w 0x1e220f2c1e50f11 0x7a43c441ed83da 0x6b60e881ac83d3 0x159a13fc1d104fd) (w 0x2c8c1d341d183a2 0xe060e2854c86f3 0xe021c8cc71116d 0x6fc18643818c02))))))) (q (q (q (q (q (q (w 0xe960bd842e8747 0xe9e384877b1715 0x7b20e7c5e7039d 0x66463843ad80f2) (w 0xef616781eb162a 0x2a0d3c5d1034d 0xff42558a0d009a 0x28e42aa823b07ee)) (q (w 0x1512026c3950a42 0x2bf422885e70bc6 0x99c0fe43c5831e 0x1a54424426f84de) (w 0x1de439b85b687a7 0xe5c0e18a8087ab 0x1e408081251732 0xbfc479439785a6))) (q (q (w 0x3ae27780ea87bb 0x13244318a5711e1 0x3a451043eb887a 0x30c269815301da) (w 0x206c46483eb0f2e 0x1a2434986711022 0x1dec3b987790da2 0xbdc60187a5066e)) (q (w 0x2c2061cb9b05fa 0xfce3b083ed8f96 0x1e0c0f282430fed 0x10404d43f58386) (w 0x32140934041813a 0x1f41c8441197a2 0x9c40f2809d037e 0x7f4097800a8723)))) (q (q (q (w 0x16620e4c1c9039a 0xaf4161832d0bf2 0x18040e2858d01ce 0x2e4a20bc7e70f96) (w 0x5d453a874d05ce 0x2fa173c10105a2 0x41415e44278ad6 0x2c0c5c9442f8386)) (q (w 0x48e08081270246 0x8ec1fb88450269 0x17fc51c85550a42 0xa141514127872a) (w 0x1ce40054135816e 0xa4c4d343f78fde 0x2c54685230522 0xdd416f87fb08e2))) (q (q (w 0x10f452b860306f6 0xdd63958aa68527 0x21d2059c12f0165 0xfda097c399038e) (w 0xa3c1de42938526 0x90413281b103fa 0xdbc0e281ed03d6 0x218452287bc851f)) (q (w 0x2b8c09343bd8fce 0x295c022829287ef 0xef43634045887a 0x10c616688d28527) (w 0x7b221fc19f1169 0x23ba220c1c506ba 0x8b61248be5045a 0xa72223c2fb0965))))) (q (q (q (q (w 0x14aa14ec059031a 0x15dc4b385770326 0x135c31d41938606 0xc2c0df82c688a7) (w 0x8cc20f42c7862e 0xc5e27789088617 0xd9220fc0350f19 0x9b410f436582fa)) (q (w 0x22420cdc19b00fa 0x4142d9426d832e 0x9b222cc2cb0386 0xee2136c2cb064a) (w 0xb4c47243098612 0x117620284dc864b 0x1ff402f8a250d51 0x1f1c0088a0101da))) (q (q (w 0x1042008c0c10ba6 0x1e416984119286 0x162c0cd446982ee 0x125c30d83328337) (w 0x2fec39385c688db 0x9c4595446f97f2 0x121c1d181ec890f 0x1de167827100ee)) (q (w 0x5f41b382650d3d 0x1845de800a86cf 0x74c490406180d6 0x284c22e8c2680d7) (w 0x37c42582b483a7 0x68c2c5892281bf 0x10840e841a3864e 0x1a1407c834e83a3)))) (q (q (q (w 0x117608087ac8747 0x2fda244c0b50289 0x289a246c1010c2a 0x6840f144ab85f6) (w 0x2a256c07106ae 0x319a259c2df10ae 0x85c63844b5872a 0xe461c88487013a)) (q (w 0x28c09644c784e2 0x1502051c15b02b2 0x2132096c6490642 0xa8a0acc9790b9e) (w 0x1e1a151c2a1125e 0xa0c42e44cb85a6 0x2044008815289a7 0x1c5c36886890ce2))) (q (q (w 0x304282896d0e42 0x1014184401182de 0x23c1758ae510fa 0x137619b82eb89a6) (w 0x124c060816f09be 0xe5c3c344f18932 0x13c63d184f109ef 0x28a287c01911ad)) (q (w 0x21f43bd82270d26 0x28e0f885a302b2 0x1e7c2bf819b118d 0xa9c62f850e844f) (w 0x2fcc35a88671222 0x12642498b5d109a 0x98c517450f89a6 0x1abc00883e9080e)))))) (q (q (q (q (q (w 0x136c04782fd03ea 0xcdc26985b50a1e 0x13c40b484f70182 0x7142ca854e811f) (w 0x28c12587a1145e 0x2d7434784df0022 0x134c2da84990926 0x4627b80c102d2)) (q (w 0x101c3be80c3044d 0x136c2d28ae50c86 0x23c11088dd0022 0x12440b484f7066e) (w 0x22142e1401189e2 0x8842cf874b11ba 0x6bc28783090d9a 0xbac26984db09f6))) (q (q (w 0x23e24c84930922 0x4600883eb0f2d 0x460088c030f49 0x28e60183eb0f49) (w 0x1264249816f09b9 0x1e8c05187970182 0x23c31c817e844f 0x126427c83430caa)) (q (w 0x5bc11384fb0f46 0x1e9405187970182 0x123a047c0111806 0x1edc44784f5068a) (w 0x3040b7818f0186 0x3cc1e040c3866e 0x30c3cf82ef0afe 0xbd444d877d085a)))) (q (q (q (w 0x13e45cd8337011a 0x15641ca85ff0182 0xeac1be879e82ff 0x10b403082df0186) (w 0x226c2e4877d08ee 0x3045cd833705ea 0x5fc2ac83950bfe 0x1e5c04787a109be)) (q (w 0x4460187a50146 0x203c354408f8922 0x28bc3ea82450ef6 0x2e6c17e82f712f2) (w 0x1264249801102de 0x23e04780a30f2e 0x300c3cb8ac10f49 0x2162051c08f0f0e))) (q (q (w 0x5cc3dc877d0e8e 0x14942b48b4711ea 0x1aac17a84b70f46 0x1e8c12e84f90686) (w 0x49c3cf40c382d2 0x2d422680c282ff 0x2b8c0bf80a30022 0x300c3d2808f0f0e)) (q (w 0x5a412340c38922 0x13fc2b484b6844f 0x5a445582f5044e 0x2b8c0bf84f90686) (w 0x124406187a30f42 0x1e1c60187a50022 0x1ae2061c7a1011e 0x15645cd82f50b92))))) (q (q (q (q (w 0x300c3d284910186 0x30e3d0808f0f0e 0xdca0b9c1731159 0x13c07d86030c2a) (w 0x96c426877d07c6 0xbdc4bc8a2f048a 0x13e45cd82f505fa 0x23c3c380110922)) (q (w 0x30c05184990926 0xce17f80328023 0x2392027c3290335 0x1e143cb407980f2) (w 0x1b22047c0110f3a 0xf841a4836b1812 0x12fc3be813d04b6 0x1614211842505ea))) (q (q (w 0x8c41e0833710d2 0x191c3c38137062e 0xc54137830a8147 0xc5c1e088690b0a) (w 0x28c061c647026e 0x9741f388ca8147 0x2efc1f3888e826f 0x1e841ca896b02fe)) (q (w 0x1f9c433874b026e 0x2af436386c90d9a 0x18643c380c1066e 0x23c05187a304ba) (w 0x4f624880110f3a 0xedc0d089a303d1 0x148400d844f0016 0x5fe0e28603068e)))) (q (q (q (w 0xf443be817b15cd 0x21f4591824304c2 0x66e26684ed01d6 0x13ac3a5870f0d61) (w 0x2af443e86cd08f6 0x66c322877d04c2 0x7a619b879d0922 0x3ac0e088dd0431)) (q (w 0x60c43a8379155e 0x1e841ca896906de 0x8c40f485950b2e 0x28c3d186190f0e) (w 0x1244008879d011e 0x4743d0413d827a 0xa9c2ca820912f2 0x1b243f38867105a))) (q (q (w 0x2b2426984cd0d8e 0x8c447983370d8a 0x125c17f87870182 0x4f43d2808f093e) (w 0xb6c3f3882c823b 0x1b1456484d30d8e 0x4743d18231066e 0x4f43d282ff092e)) (q (w 0x23e3c3808f0182 0x4763be816514b5 0x12fc28a842301d5 0x7dc0a2413d8c8e) (w 0x10404d811b012a 0xca04ac07f15d2 0xd0c12182770912 0x10404a82f28067)))))))) (q (q (q (q (q (q (q (w 0x1e941a1807f0066 0x181c19b80fb023a 0x13bc07580830846 0x4f43d282ff099a) (w 0x110c3c0403382ee 0x106421183c1012b 0xce0bb80330a26 0x1244008879d011e)) (q (w 0xa405a81728137 0x20c07d8337099a 0x23c008879d01d6 0x3ee04d87a304ba) (w 0x7e40fd827f0081 0x53405480051732 0xd0c07d82f50292 0x26c248808f02ee))) (q (q (w 0x3ac03f84ed0836 0xc92002c0110f3a 0x1e740bb800500e6 0x292002c08f0022) (w 0xa414f82e30dd2 0x17cc5be402990ce 0x1e7c04f85890b62 0x202c332891b01ee)) (q (w 0xbd417e82f706b6 0x11fc0ab80390052 0x2b0435887970c1a 0xf0c08484630c32) (w 0x167c36480eb0106 0x1b2c34e86910b3a 0x98443e85970f42 0x1b1c3f3888f02ca)))) (q (q (q (w 0xcdc002877d0406 0x133404d87a3011e 0xcf2002c0110f3a 0xd0c00280298ca2) (w 0x443ce808f02ee 0x132c09140058136 0x3ac04180050212 0x443ce808f02ee)) (q (w 0xe604a841a800b 0x4dc3d081011431 0x1b1c36687e70e96 0x186401c877d0406) (w 0x1e8c1a183370ca2 0x1428a85130136 0x443ce808f02ee 0x132c03c40058922))) (q (q (w 0x5dc00280398212 0x1604780110f3a 0x74a008c5970351 0x1dec3bc86891036) (w 0xb5401683d480e7 0x206c307833b0ade 0x200c572811f0e2a 0x1e633882a2805b)) (q (w 0x2132047c3031125 0x8043b1409589d6 0x294a04dc57305e2 0x1f5a04fc265059e) (w 0x872052c17f038a 0x68438d82430536 0x10340a384ad06fa 0x1dc217877d0966))))) (q (q (q (q (w 0x1e842cb86030642 0xd5c3d182cf014a 0x2b940278c9c80ef 0x165c03b832d18e2) (w 0x2943d084df02c6 0x143c78491059e 0x13e3ce87a30f0e 0xa3c0a988730f41)) (q (w 0x14434488870fce 0x14144b687210e2a 0xb3c3d187970182 0xf440bc84c680ef) (w 0x2a6201840d0efa 0x58c16787a300ee 0x1e3c3ce832109be 0x1c43da4077800a))) (q (q (w 0x3de0e2828f0fae 0x2a42cb802d0a09 0x1e7c3d180f70f42 0x1e1c0278076805b) (w 0x137c3ce404f87d6 0x171c2ce89f880ef 0x24840c481d50802 0x19c4408874b039e)) (q (w 0x1c5c38d805900aa 0x304282896d0e42 0xf5453582d48153 0x7240308bfc81f7) (w 0xff41ff86270cb2 0xfc4f1827310be 0x1554026823b0b5e 0x1e8451c8521090a)))) (q (q (q (w 0x1a1c433881101f6 0x1b7c45386810cfe 0x2a420184050dce 0x5e4190861908c6) (w 0x1e8c060816d0efa 0x1e1c3cb81630a4a 0x222c103403f8f3a 0x2efc15385e10506)) (q (w 0x19c43dc87e70e96 0x1c8438b87150e36 0x3172026c18f0a0a 0x13fc5df82a70ade) (w 0x1b0c453868110ce 0x13420289e70dce 0x12642498619000a 0x3043cf818f0f46))) (q (q (w 0x13c03b803f02c6 0x124c002878f0922 0xfac3cb87870932 0xb3c49a403f8f3a) (w 0x13618f832104f2 0x134638812d0671 0x1a5418f83d30f3e 0x1e1c0608491007e)) (q (w 0x1e741f587970642 0x1e5a01fc0050f1e 0x1363d2849b0ff2 0x1e5c02682df13fd) (w 0x1e943ce86030936 0x4c44d3404d807e 0x295c4788853009f 0x23455382df08e6)))))) (q (q (q (q (q (w 0x10f42488603009a 0xfc3d2849b0f2e 0x13bc1bf403f8f3a 0x27c40a8404d89da) (w 0x1de2cb80110b7e 0x12b429d8241034d 0x2ef400581a106fa 0xb3c1ab8a610a26)) (q (w 0x1e3c01a817d0922 0x2a4a054c03f000a 0x144c3d0840300ee 0x1e7c2b582cf01ee) (w 0x1e8c30384910152 0x1e143cb80c102fa 0x1e3c01a87a50f0e 0x21203bc03f000a))) (q (q (w 0x31c41a9835503c2 0x1c43da84b30fae 0x2c8c1bb86310762 0x13b40be833d06ae) (w 0x1e3c167860301d6 0x8a460c4085800a 0x1dd417d83e50e66 0x219408c8a931296)) (q (w 0x3dc3d08723186a 0xb3c042879f0ad6 0x1e143cb8077099a 0xd43d287a30c0e) (w 0x1de01f80050f1e 0x23c22381b70129 0x1d44351867103ba 0x16c12f88950b8a)))) (q (q (q (w 0x30424b849f0806 0x19143cb85130efa 0x12443d085970002 0x1e943d180770f0e) (w 0x143c7817d006a 0x167c3b24085807e 0x133c4048446812b 0x92412a85bd109a)) (q (w 0x8ec0c140a98c0e 0x12440428aad0aaa 0xfc002878f02fa 0x15a42cd877c810b) (w 0x181c44a8a9304be 0x1ac2a340fb8b2e 0x2a436c83e50bca 0x2ffa035c5970182))) (q (q (w 0x1ac23682a1053a 0x1d2c047844701f6 0x1dd43bb86710e66 0x1e842cb895f0ef6) (w 0x10741bb823b1472 0xf0c3cb80c1092e 0x133427780eb009a 0x1dc3c38491010a)) (q (w 0xd43d287a30c0e 0x13601f80050f1e 0x191428988310ef9 0x1e942b5817d0922) (w 0x1e8c002878f006a 0x254515406b831e 0x13343c2879712b2 0x1d6417d830300d6))))) (q (q (q (q (w 0x1e1c303804d0f3e 0x143c780350f4a 0x13603b87a3007e 0x2dc2035c2cf01b1) (w 0x13432684910852 0xfe01f80050f1e 0x1364c0824118e1 0x1403bc2e70f1d)) (q (w 0x122c1e04005807e 0x1e8201fc3f908e2 0x2942ef87e712be 0x10d401688130e2a) (w 0x3043d1800509be 0xfac3cb8163059e 0xb63ce87870642 0x58c3d180050fc5))) (q (q (w 0x15ac3e840858f42 0x29430384df0f3e 0x58c16780050f46 0x1e1c01687a5010a) (w 0x70c161402d8f3a 0x149c0cc82df0016 0x4fc09c867d043e 0x31c418f85870276)) (q (w 0x180c167899106c2 0x9e41a183210d2a 0xc0c3544085805a 0x66410f40a985f6) (w 0xa44392800b0102 0x10bc15e82c1037e 0x1752040c2cf0c06 0x5642ca847905ba)))) (q (q (q (w 0x1f4c3d08c1b1002 0xb3c13c879f01ee 0x15a446a830305f6 0x137c00286070fa2) (w 0xcb4040411b8466 0x12b43cb82df13c2 0xb3c13c811b003a 0x15a421a87150fce)) (q (w 0xbd426f86070fa2 0x206002816311aa 0x3043cb801d0235 0x10d438a87e70102) (w 0x2952040c163000a 0x10f41dd808d06ea 0xefc1c781ca811b 0x46e1ba807106f6))) (q (q (w 0xb404280810f49 0x1402016c79d0f0e 0x1024368881b035e 0x18943e7876d0ed6) (w 0x1e943cf82ff0ad6 0x5bc00283eb001e 0x2063ce878f0f46 0x5bc042c3370edd)) (q (w 0x1e5c08fc0c1023b 0xb43c780050102 0x13a040c79d0f0e 0x2c23980cf10e2) (w 0x46c3018a5705be 0x304042404f887a 0x5bc002804f0f2e 0x1e743c380810f1e))))))) (q (q (q (q (w 0x58c281402d805a 0xc1429884cd1436 0x1af43d08729017a 0x118c38184d10ece) (w 0x1e7c2b5844b000a 0x8b405486d7001e 0x1d6434d87170e8e 0x63c1f587a5084e)) (q (w 0x1e743c3800f0f3e 0x2efa027c7a3005a 0x20643388110dee 0x1c8419d85e700f1) (w 0x137c21a89e11026 0x1e7400287970182 0x58c30c8787009e 0xf1203cc7870f3a))) (q (q (w 0x762042c79f0ad6 0x15c421b80ed1022 0x1c6438b84131522 0x10d403987d11026) (w 0x214292816309be 0x30403c87a50c0e 0x1e743d180050f2e 0x1ce3c3802d009e)) (q (w 0x1e5c002811f0f39 0x13e0398787009e 0xdc41fc800d05bd 0x11e436b88df0782) (w 0x208442680a904ea 0x140c2ba833b080e 0x1c845df861d111e 0x219c3dc87cd0fce)))) (w 0x112c340867f0d12 0xc0c17d84df087a 0x140c786071152 0x738c06)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16913309909),(1,16979255381),(2,14429167669),(4,15504023604),(7,1876181),(8,4501514520123564228670),(9,7220817623877866052297343509798918),(10,562997786539687968),(11,3320792278522472734741),(13,1044962122311327879),(14,16175112405),(15,936857587298902149),(16,123709353820313),(17,10330568516987066195975),(18,1860048775423705126),(19,120960574496820),(20,9298240000769671037088),(22,1008924524231958568),(25,72846082657524702863958069),(26,16980385985),(27,125904350126132),(28,118208238657576),(29,132506654990502),(30,436896998315434016),(31,9076766473647396446358),(32,7674638256168252833927),(33,1860047125753815062),(34,14430150708),(35,1139543211977195740),(36,8412152194057900466201),(37,37782510954693660795650068),(38,9445602265483082727464),(39,1080987070300880949),(46,1139543212245655728),(47,1475820599486753849348),(48,122060220276873),(49,84121834545192),(50,1040449725382819993),(51,9195020328),(52,84122707042437),(53,132506252222504),(54,84121834528808),(56,9195003944),(57,25670020125687299009050545744062823351465388703761),(59,14429659200),(61,10268852361),(64,126034243351505879311917076),(65,123708816695429),(67,508963389251788841),(69,8782538393676266190182704407060498),(70,123159732461773),(71,11363757328498583478292),(72,123622995624119417853706265),(73,1108018014988288207),(74,37783101327068511701778476),(75,4169428086951623770150),(76,1265564827444174880),(77,762608847633171727719290216468),(79,1153027620096827432),(81,5132046384833003059623967706325045),(82,8855477612803018653736),(83,103373488217656165558485017),(84,1783494176009527342),(85,609139043400997661833436848294),(87,125907034955828),(88,188022595969049),(89,945858736152543379),(93,3579082729298287919126),(95,126038375570809825559748649),(97,9335137992517053243432),(98,1261055728781828116),(100,828752501658509364),(101,115465624749957575640670291),(102,10000425012),(104,117107988783156),(105,123709488226457),(106,10268876852),(108,132506252222648),(109,7768472397364292146705539181027377),(110,117108257234996),(111,8117414167029421744180),(112,1139543211977130144),(113,14295408692),(114,117107988668468),(117,123710025162956),(120,15237506057473787895815),(121,139104060399804),(122,279807698323486957053413761044),(123,69823878766422481500020776),(124,4362502177),(125,36557989132897404136664886540616990761),(126,9298240003519321718825),(127,12953264180),(131,963853893275656326),(133,15827743312241110491157),(134,1540284404982276118),(140,4501514517374651056198),(142,3579082728198977560596),(147,1080990919531618450),(148,959367886438342792),(150,1139543209829449873),(151,1071984270166253608),(153,120409476784302),(154,1387137824704372755),(160,125906698272808),(161,779213455983067284),(172,945817323322278859434092871724),(184,950328246690914329),(194,127558450077903),(200,13134536697925339521029),(201,4612235513113841410093),(203,95118829191208),(205,4564094347063079388869410347614240),(206,90718635196456),(207,125905154768936),(208,125905155432488),(209,9335083922380335226932),(210,563000536795193397),(213,188022595969046),(214,1026915284114505769),(216,1026915284114505781),(217,4501428926437111578646),(218,210014908588079),(222,402943173855401091907392986306938201776164),(223,11745419304),(225,11208286248),(226,15503515688),(227,127004801294376),(229,1085487370252877960),(232,76473413577245846657966121),(241,8560118009300698333224),(242,6789194543930004275240),(243,8560118009300832780328),(245,8560118003803140194344),(246,8560118009300832550952),(247,1139543212849668321),(250,216057927548972),(255,436899747228958745),(257,1441187619047546897),(258,114859759342613973703311405),(261,34156213174254881670037540),(262,1153060609002799278),(263,12819341489),(265,1108003717578432564),(266,210014103380027),(269,495443792129032224),(273,1387177408666705956),(274,9334975827191507599500),(278,911213334036886345598858813481),(279,4132561619850535206916),(280,10201079841),(281,16175145000),(282,1139537709519003701),(284,436896998315573313),(285,1080995317578129614),(286,10000318516),(287,436896998315261972),(296,37783433323410446352719904),(297,1044949476048052359),(299,562997787881881622),(300,950343644082241588),(307,132503030849576),(309,1139543212245393596),(310,139099831173160),(311,132503634845736),(312,106114751537192),(316,132504104607784),(317,132506789388328),(320,1878099459092267090),(323,2324523968508660645906),(324,1466420),(325,4169401057656674099225),(326,1085480223091335304),(327,69823878667338338674319400),(329,11843778051712373022782),(330,123709958037649),(333,15680799877894595280944),(340,12986944728738264948768),(341,4990067043540419443417302502260886),(342,140750441873553),(343,11363433067675876794373),(344,846777896961998900),(345,828760198978109492),(346,846774597487591476),(347,846777896022474804),(348,1139528367697231896),(349,16980295892),(354,53332153114649),(355,1107991623889223720),(356,12953526324),(357,12415565864),(358,12416393268),(359,12953526312),(361,12416393256),(363,15348082927576656674823),(364,55617155432282650738958397),(366,16175022289),(367,14429642884),(368,1711436584052072507),(370,210015110283311),(371,14429986969),(372,1040449723771797636),(374,968378385436033177),(387,4612172460519565484064),(390,12953559214),(391,762611867660054247989624250388),(392,12685107252),(393,139100906020916),(396,12953559092),(397,16979796020),(398,3726535069304258691113),(399,1139543211641413805),(401,959367887646474292),(403,16980090932),(405,911231467481404650877782196265),(407,37783101282031963524636692),(408,127556637466705),(409,7464206541237490789713134821441580),(414,140752589611168),(424,11806425149670160539665),(427,15638241320),(428,1441187618040913952),(430,132506789404712),(434,9445746381771072995502),(435,9445746381771073060904),(436,1261030437330010129),(439,15638257704),(441,9076807008792956420246),(442,14295875717),(448,1044962122311188520),(453,3320801285721727492102),(456,4219219099241014321395340734955560),(459,14429659176),(462,111225344864158031410495525),(463,463924643528040470),(464,549486988999794713),(465,96718677764131257546309673),(466,8892344050210917417096),(467,237501894287385),(470,8560118009300832690216),(476,224306412503116),(478,15237978961274930520126),(486,720660063086346386),(488,9194242064),(490,1927602769834524742),(491,108210667235642776568061984),(492,3209972179399069605907),(494,5608373200042534019092),(495,138554371768461),(501,16980304085),(502,227055258755097),(503,63473172402020505893931246749171007532),(504,4575211414528975315022),(505,209463072710681),(506,258645174430465738262677316653466352156704),(507,1080990919531618457),(508,1108003719927685270),(509,562997786539687961),(517,106389051217826614702506001),(520,101165808427144),(523,15238051037559390920744),(527,1139534415010627648),(528,139103590523025),(531,126038375570812574338818089),(536,1107969631040208948),(538,193520556802073),(541,1540282755445891091),(543,1031425479670136872),(544,8892371076208808493096),(547,1387177408666705940),(548,881497936505247464562423439365),(551,74357793388417197140197542),(553,12618036870511105089543),(556,118206560108584),(557,4612122918174616682528),(558,1108003718585065524),(559,51177326569086128661915355073256505350),(564,15100747816),(565,1540282755446259737),(567,517290349103961355002011551302903629463596),(570,123709488226454),(577,123160269398222),(579,7121298999747529547816),(582,1044953325009838225),(593,3542193746401240399948),(594,1567320846489067604),(595,3468280652822080593940),(596,846781817947993538733074399308),(597,1711436584052023349),(599,8892109854234201129096),(600,15101305038),(602,1085494518219407556),(604,1441214007527940121),(608,16980287621),(610,37480722248659472879042604),(615,63140865403075486146672815893079564334),(617,2398355985198288732180),(618,1720443783642538031),(625,117112150016204),(633,4612194981816908365865),(639,15385071001762416369684),(643,4612194973018398990361),(651,132506252222617),(655,218259904036963),(659,118207835963539),(660,34156213174253781957345348),(667,4169428086949677441049),(676,56829486886848996955495912120118861906),(677,15101239429),(700,15385134050510213914643),(701,3468379745757778149401),(702,13577312605488041173069),(713,563009331411771440),(723,1720437186975457367),(728,1040449725516628100),(733,16980287635),(747,19647332235236435579535368),(748,1842001386330562566),(750,562997786539532305),(756,1927607717301207090),(757,436896997979660308),(759,77380144830941916288123055),(766,3320792278522472734724),(773,563017030140862529),(776,68725986992193),(777,309518561534693509046058041388),(778,968383331560505489),(779,1950081180317696017),(783,117108995465268),(785,126035128835757662777286697),(788,107598382906348208862437427),(789,279794096063107692975280676870),(797,12618036868861837647879),(800,1724914394565255200),(802,123709958094993),(809,4612122915425703395350),(811,10920981420936351916049),(813,1139542662422634548),(814,218254266122244),(815,4612100396326377136148),(816,213858904293420),(817,222652312633348),(819,224851335888900),(821,15385147558008749203476),(824,3547445),(826,11806353092076257017881),(827,4612235513113841639501),(828,4612100385331395133472),(833,3449113),(836,3547417),(840,3383583),(841,3547423),(842,141304224686144),(843,3252519),(846,3449129),(848,1040432680939077695),(849,3547433),(851,216060075294796),(852,217707194990636),(854,123709957972128),(859,31131979875570177766735876),(860,127008023134361),(863,238048629981209),(864,209461327659033),(872,3547457),(873,563009333357953084),(875,3252549),(879,3252551),(881,1878068121400131634),(882,3219805),(883,217709342736460),(885,107605761626495690282967060),(887,10330361342607443001361),(893,9445872508951535780027),(895,108210888641608759284252750),(897,1711436585461653596),(899,228704928890905),(901,4612122914324513988633),(904,1085494518890045575),(905,1139534415078260870),(910,1878069772278399068),(916,3449189),(917,14832804046),(919,33249260523574189116170278),(921,3449191),(922,3481959),(925,11806208974138261053457),(926,1108009218089869462),(927,33854018585810625662386222),(932,34156213174254881468710950),(933,3481969),(935,1661881595122647120),(937,1860053722890649650),(938,10268893316),(939,2535581002713029497046704324870164),(940,4612194980714644938793),(941,990909027083927604),(942,28413151353713248545480726),(943,1950094376940412945),(952,34156213151735781605679149),(959,563003285574426649),(961,104465953792135),(962,15101255893),(969,1080990368634101844),(979,12618036870511105556559),(980,1139548160517644476),(981,1139548160517644349),(983,79171347030041),(984,210015110283326),(985,1540282755446382614),(986,80273543823400),(988,3416421),(989,12987016787982039588881),(990,1860048775423770686),(991,28412966809682178847457288),(994,1540284404713701401),(996,9445872477611964604468),(997,3383639),(998,3416445),(1001,37783433323428041827393568),(1003,118209849376915),(1004,1044958823239434373),(1007,1540282755446104086),(1008,138003474981012),(1010,1531274456680013844),(1011,3383679),(1012,14295867545),(1014,14295769140),(1017,4612122919274463871008),(1022,218254736023556),(1023,37783433354950489970221076),(1026,140752589594769),(1027,176479804309566),(1029,3763397025106856566790),(1032,3416405),(1035,4058720597063177322528),(1036,127008023134340),(1037,3514721),(1040,210015110414430),(1041,3449173),(1042,1139533865390080096),(1044,1932095923027591238),(1045,562997786539630617),(1047,4612194980716456976444),(1049,562997786539589664),(1050,4501500985682430394400),(1051,20273019115428641263709302696475721769),(1052,14765695110),(1053,1040437629144154287),(1059,84122639433780),(1062,3320765255823988736044),(1063,120960574963764),(1064,959370087072161844),(1066,33248928320056223494045713),(1074,4612194981816908365884),(1075,3416373),(1076,1153060609002676412),(1077,15101239443),(1079,846777896961876020),(1082,1071984270166769830),(1083,1878091761571389541),(1084,139102516609076),(1085,8560329705424642687109),(1086,4058707070319363227680),(1087,111234309995293603084910637),(1088,4612194981816908349520),(1089,3514709),(1091,3383655),(1092,210013231210558),(1094,8707894648065815584913),(1096,103366442385460),(1098,4612194985664729186352),(1099,139100570034228),(1100,828760199582089268),(1102,9076662876558691827764),(1103,139102516822068),(1104,1107991623957135412),(1107,14647975849153043628057),(1111,208915598639164),(1112,1031425481684066356),(1116,19647332181198188725927944),(1119,210013029638203),(1120,3449175),(1121,1139543212245655604),(1122,140754468642868),(1123,1139540462862188716),(1124,175928370536496),(1126,9335183005970116821044),(1133,139100570148916),(1135,13134545706772720951337),(1140,3514711),(1142,13134644792563942072388),(1144,120960574464134),(1146,13134568224770857803817),(1147,119696643086577026762129440),(1148,8322211925),(1149,37783433354935644885319712),(1150,869282699281596548),(1152,37783433354950489835978772),(1155,1657386792527601711),(1165,89464680070542517336350758),(1168,11363577184513824161817),(1177,12987070831177568526368),(1184,63475689939775532546818195),(1185,101165808427141),(1187,14020088513050473963612),(1189,4612194984565821653040),(1190,4501514520122959978537),(1193,210014908899393),(1196,1020100375804530819952653279273),(1199,1720442135448969310),(1204,127008694296791),(1205,14430027923),(1212,4095641104608263618604),(1217,1657386792527913008),(1225,1040435979876712623),(1234,14094969864054763257903),(1235,119861197504711),(1241,1612349146651205670),(1246,210015110225985),(1250,37783101318059662709923844),(1252,210015110225982),(1253,1711436585461653564),(1255,3099395315889445421062),(1260,1333157302144147492),(1261,4575211414528975290444),(1265,106115355779217),(1267,1837530776884428881),(1278,436899197338763296),(1279,1108007568553975958),(1283,1612406877454213221),(1286,936845490254913669),(1291,25636380731),(1295,623994323614019179416045093024),(1303,60479649620016),(1307,5801467373239612149856075180589074),(1308,130857387729111),(1310,108312969494662),(1323,14430126215),(1325,4501428928088392564768),(1327,115154353777909426801123369),(1328,14899929223),(1331,131957436063921),(1340,29319919527919614859411478),(1343,14362091615),(1351,12544200348022960726041),(1353,4501514520123564343376),(1356,9445818463007429894320),(1358,1603340847884836900),(1359,4612122917624860639254),(1366,1013430876867518624),(1374,175926222913561),(1375,139102516822169),(1378,1153060607593439420),(1380,175926223011865),(1386,990879889287708733),(1393,127008022667411),(1398,1062977070777794597),(1400,1085495068646211720),(1403,101165808427143),(1404,1013411081497002132),(1407,562997787881906201),(1415,959381083127947397),(1418,1040435979876712614),(1419,4612172460519766794272),(1421,4612181467719021535264),(1422,1139543212715376833),(1425,15101280465),(1436,1720443784515035223),(1459,9224480048822248685746),(1462,693271812246240726328182636550),(1465,132506252386497),(1467,31133160660864922755940356),(1471,1657386790648406055),(1474,14020088513049064382509),(1480,1585320401457225760),(1484,10268876934),(1485,53330676514869),(1486,123323420545420914286247968),(1487,191870819483724),(1491,210469454010749894714980565017),(1496,2140029502325107515398),(1502,14899929235),(1503,11363649242107862130708),(1504,309517956776577237110430744620),(1510,188022327492633),(1514,1860055373164896318),(1537,68725986828341),(1542,959372835851280534),(1547,945823066051981443245023903788),(1548,37782363340203724858834988),(1550,97926090784100854744162325),(1554,693272113813509267138646638617),(1557,1711436585126060123),(1562,1720443784716410974),(1566,222105711403052),(1574,10330568516986596392967),(1576,14094852772111974023247),(1577,14020088513049668321325),(1581,10920792269752002215943),(1583,11363649248705133256724),(1592,12953575596),(1593,9076667380160198443158),(1595,11363487112520941248532),(1598,1783487578738401321),(1600,1783494178157273166),(1617,1842018978516606982),(1618,1720442135448633391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdd447885270015 0x27fc1fc803f0906 0x10f452b808d0c06 0x1df4039810e807f) (w 0x10541d48b0f00a2 0xb7c1ba837b071e 0x1e94046803f01ce 0x3c3cf816307d6)) (q (w 0x16d4016879d0f0e 0x285c35b4073809e 0x1e634d877303b6 0x120434c869102a9) (w 0x273c37181db0112 0xa642ba86b7002e 0x188c05f822311be 0x64c03c88670f72))) (q (q (w 0x1443d0877d0a3a 0x10540e584b5161e 0xdec1df83e3071e 0xfc07382df06ea) (w 0x63c303816309be 0x3c1f5879f0f4a 0x2f4225879d000a 0xb43c38073016e)) (q (w 0xabc1174017809e 0x114422b861d0bce 0x30443388110f9a 0x1e7c040870680e7) (w 0x304002832104d6 0x1c5c040807280f3 0xc0c06084350c0e 0x1e3c03c87a50e16)))) (q (q (q (w 0x13c2da802d000a 0x1e1c00b87970f3a 0x5c3cb80c1023a 0x5e3ce8787000a) (w 0x2bb2016c32f0f3d 0x1e7c2b4892106ae 0x1c0c30e85e706d6 0x20443e6845108ae)) (q (w 0x13e30380c110ce 0x1df4138842b0721 0x454089805102be 0x3da039c2cf02fa) (w 0x13344af87a1014a 0x1cf42588b230a26 0x1dcc03980e708ea 0x180c167804f0d02))) (q (q (w 0x1432f82f502fa 0x1e143cb80c10f46 0xd43d286070f0e 0xf02027c0170f1e) (w 0x2712039c4750e7a 0x257c22a84e509d6 0x204444387e70196 0x1e630386810cfe)) (q (w 0x9a41d48133134d 0x10ac506806113c6 0x1c72030c17d0d5a 0x1df4377868100f2) (w 0x341be87a100c2 0x1cc005812701ce 0x180c3568a61177a 0x3040be802d0c0e))))) (q (q (q (q (w 0x1e8c3c387850f2e 0x5c00280350f4a 0x3a40c686b680c3 0x16c377865703ba) (w 0x16f41f0807f0efa 0x111c047861d0ad2 0x1a2435186710f9a 0x3ec61a877b0ee6)) (q (w 0x8ec1bb8a390f42 0x13bc07585090a16 0x181c0168061099a 0x1e94002817d067a) (w 0x1e5c06087a3006a 0x13c3c380170f0a 0x28f4578402d8f1e 0x8cc005807103c6))) (q (q (w 0x19340be833c809f 0x5c3c7802d00c3 0x1e636088ae805b 0x317c22a836d1099) (w 0x1f9c4338811194a 0x139427585e10bce 0x134c5d386c70d92 0x30419b8ac9094e)) (q (w 0x1b34201829a8103 0x6841a783b10a76 0x2c130807106fa 0x19145308bbd0efa) (w 0x28e43d085970336 0x8c41ab81850476 0x5c26187a3066e 0xe7422a4085805a)))) (q (q (q (w 0x219c408874b1242 0x17842ef86c90d9a 0x1df41308835069e 0x1e842cb819b0c8a) (w 0x1e5c060800506de 0xb43c380170f0a 0x171450383308113 0xe5443d408d8b2e)) (q (w 0x1d2c04687a1014b 0xd3c36386cd110e 0x2ef43be800b04c2 0x21d2046c64514c2) (w 0x165c3d08395038a 0x224046819b0b2a 0x8c419b80850f3e 0x1e8c00b802d0986))) (q (q (w 0x1df40bd8028810b 0xbfc33586c906a2 0x143d180850f4a 0x1e5c060802d0686) (w 0x2163c380170f0a 0x21400b84c30185 0x1e9417f8078810b 0xb4002808500f3)) (q (w 0x131422a40858f0e 0x940658983036e 0x9742aa80898f42 0x2363f388870a4a) (w 0x61411d8a390111 0x1d2c63b8603011a 0x221c3f388671022 0x134c36386c90d9a)))))) (q (q (q (q (q (w 0x18641188337157a 0x1e143cb80c1000a 0x1e8c12e8787002e 0x2262928085005a) (w 0xbfc3ab815d0051 0xb41a180050f4a 0x5c3c287970182 0xa63d180850f0e)) (q (w 0x178402a8ca51015 0x1a745df891b03be 0x1b2436587e710ce 0x20455e82fd0d8e) (w 0xc7411883370a6e 0xa4044879f031e 0xb400287a304ba 0x5c3c287970182))) (q (q (w 0x28a014c0850f0e 0x1e143cb802d0986 0xb403c80170052 0x24a00bc0050f0e) (w 0x40435c83730bee 0x5a014c3950bfe 0xe5c00b402d80ee 0x1e74016808700ef)) (q (w 0x3ca03cc7a10f46 0x1df2040c79f0afe 0x237c034872d0ebe 0x157c1b5879f0706) (w 0x10541c783af0752 0x562034c0170776 0x1f9c40d88890816 0x28bc36386cf0b42)))) (q (q (q (w 0x137c0b4825b0406 0x1a41b94085866e 0x2143be80750c2a 0x2e6c19b82fd05ee) (w 0x140808603007e 0x1e403b80170f3a 0xe2002c02d0f42 0xe600b800502ee)) (q (w 0x80c3be81d10919 0x1cf403986c71646 0xcdc0808603077a 0x5c0bb833d0ca2) (w 0x1e8c002802d0686 0x12c201cc0390f42 0xb401c803301a6 0xbb2002c017000a))) (q (q (w 0x7342fd85f70156 0x31c5cc85b10736 0xb9c00b402d8bfe 0x1a7434b81bc8067) (w 0xbf42cf86cb0d52 0xc745cd8a2f1192 0x14f41fb879f031e 0x1e8c12e8005002e)) (q (w 0x1e74019878f00ee 0xf6c01682248073 0x130c55683c10106 0x5dc19e8ae30ca2) (w 0xe44b48b2300ca 0xb60198017000a 0xa600b80050052 0x25a438887d90015))))) (q (q (q (q (w 0xe5401685590052 0x1600b800515c6 0x5e0be804d06cd 0x20da014c293069d) (w 0x181c26b8495093a 0xf3c1e58528805b 0x29a019c9db07e2 0x1dec3ba86891182)) (q (w 0x1e6c1da85a70073 0x23e4019403f800a 0x14742cb80050f36 0x177c47487a6809b) (w 0x135c1c3811907aa 0x19401f804c80cb 0x1e6c3d280350f3a 0xaec007879f000a))) (q (q (w 0x8d43d080050f4a 0x143cd87870f4a 0x1124333403f8f1e 0x279c34487b90af2) (w 0x1dec3b9838909fa 0x257c08c851d1526 0x125426b86070f42 0x1362b580050f36)) (q (w 0xa3c38a87bb07a1 0x3c26b82cf082e 0x143cd828b0f2e 0x3c3cf804d00cb) (w 0x143cd828b0f2e 0x6ec2a1404d8f46 0x133c3b0888701e2 0x2f52034c6e70d2e)))) (q (q (q (w 0xccc3a487450456 0x1a40f981f1049e 0x125c24f85970c0e 0x111c04d884c80d3) (w 0x1ce267876d0ce2 0x1de00284e90f35 0x30d43ba88c11799 0x1e5c219807700f3)) (q (w 0x143cd86190002 0xf2c1e385288107 0x121c1968010810b 0x1a4167877d081e) (w 0x3040398221061a 0x1e6c35384a30de2 0x14740428607000a 0x462008c5970ad6))) (q (q (w 0x1a6303838709ce 0x1dcc3dc86290dc5 0x138423e85a710ca 0x15ac28e80690022) (w 0x143cd80830f3e 0x1c02008c6070f1e 0x12a419f89930502 0x71430084e9089e)) (q (w 0x181c373851f059e 0x1e84290852506de 0x186400087970866 0xe02039c0050f36) (w 0x1dd44608465070a 0x1cc2ce84e71042 0x14843cb8433093e 0x1864002879b0002))))))) (q (q (q (q (q (q (w 0x1ce3d0836f0f46 0x41c056814303cd 0x2c541618c7106aa 0x1c43da829100ce) (w 0x71400b8601051e 0x5f41b78005059e 0x1e843ce8073002f 0xfc3c7804d0022)) (q (w 0x5a039c7870f46 0x1cc24b8797001e 0x1343ce80110f42 0x1e8c01f878f0f0e) (w 0x10cc27480788023 0x1ce0008797009b 0x2141058249099d 0x1a40c7847b14be))) (q (q (w 0x1e7c07e856b0a3a 0x1e6c3d085970106 0x181c3d18619000a 0x23c1728c1880f3) (w 0x23a43388779088e 0x14f403b84a90e12 0x143cd84330182 0x43cb8497093e)) (q (w 0x18042a440838c32 0x139c41087751182 0x10cc04183e30b3a 0x42aa85210f2e) (w 0x1e8c30c80050f36 0xe3402a8c5a8107 0x14235879a80ab 0xa5436e84cd00aa)))) (q (q (q (w 0x195c116877d03ea 0x109c34d87010e8e 0xc0c016879d031e 0x1e6c2b5875905f6) (w 0x92407a402d800a 0x1e5c06080951832 0xc0c17d856b005a 0x307447a402d8eb2)) (q (w 0x1b543dc84ff12b2 0x208433087730fce 0xecc2ce84e7129a 0x1d6417d8303005a) (w 0x14f4041879f0ad6 0xfc303801100f2 0x143cd87a30f0e 0xb65cf84a08023))) (q (q (w 0xb201fc3cf0109 0xb647c847b09ae 0x103c25286e50de1 0xf5c5bf867502d6) (w 0x26cc5d88335049a 0x1b8c399874b0506 0x1dd43bb83890da2 0x169c08c877b0ee6)) (q (w 0xb4019860d08fa 0x147401f877111f2 0x177c414402d8b2e 0xe1c273811907aa) (w 0x15e400981de80ab 0x1dcc0dc86a30f72 0x18342d3872f0ef6 0xb4019825d031e))))) (q (q (q (q (w 0x3c3cf851d00aa 0x8d415d87a10b2e 0x143cd87a511f2 0x20ac3cd40138f0e) (w 0x440098787000a 0x177c0ff40118f46 0xd43ce84d712be 0x1e7401c87a50f1e)) (q (w 0x1e6c3d2878f006a 0x1d3c2be4013800a 0x3c3cf80130812 0x1e3c01a879d09ae) (w 0x165c15d80110f0e 0x1e6c3d282350f42 0xe9a009c7a3000a 0x25a016c7870d7e))) (q (q (w 0xcdc29b821b0c56 0x13a441c802f0462 0x1e1c01682f70992 0xaec007879f0ee2) (w 0x1e6c11a87a10b2e 0x4c3d187a5000a 0x1e5c06087e48027 0x5c032879c805b)) (q (w 0x186400080178f0e 0x1864000879f0eb2 0xdc436b80a88067 0x1bac47a822d017a) (w 0x1ca43a58033002e 0x1d9c3b486a30ce2 0x1e7c2b589470eda 0x18643c3844b0002)))) (q (q (q (w 0x16433340338c0e 0x113c0e28c4d03ae 0x1d4c3008285052e 0x8840da851f0456) (w 0x213437383b907de 0x155462884ab0c42 0x1f2c3f3876b0a42 0x220c3cf86890d46)) (q (w 0x15ac2b986fd0de6 0x304219890108a2 0x1e6c3c380330f2e 0x181c3d18011000a) (w 0x1e8a019c7a10026 0x4c30c8001002e 0x1e7c3d18759002f 0xe600986190002))) (q (q (w 0x2f42f182d70cb9 0x1bac295813518fa 0xbec00b818f0656 0x1e1c000879f0072) (w 0x1e8430c80050f36 0x1ca43b686710f9a 0x18743b4874b0ece 0x1e8c3c780330ae2)) (q (w 0x5e00880130c0e 0x5c3cb80c10ffd 0x143cd80330ae2 0x181c3d180110f0e) (w 0x1e6a00bc78f0026 0x1e5a019c00507e6 0xcc4a34039951e 0x181c30c80010f3e)))))) (q (q (q (q (q (w 0x11441f686f28067 0x10e401987970182 0x143cd8787002e 0x5e3d180130022) (w 0x2a7433b80190bf9 0x15ac28e888111da 0x186422580010f3e 0x30d4273802d0c0e)) (q (w 0x1d9c3f388230e52 0x66002879b0ec2 0x6438180730f3d 0x4c00b86190f0e) (w 0x1e8c002879b0022 0x1e7c00080388033 0x1dcc40887cd0e06 0x5c00c84390b4e))) (q (q (w 0x44002879b0f0e 0x6943d180130c32 0x143cd80110026 0x4609981fc8003) (w 0x4e32685ef06c9 0xc84264809f0419 0x1e3c3d282bb0d2a 0x285c1818158802f)) (q (w 0x2ddc0ca8387054a 0x143cd84d91722 0x10ec5c88b77017a 0x1c843e287df0162) (w 0x1a2443387cb0fce 0x58c07786810cfe 0x1e6c3d084d90f0e 0x1e7c0028001002e)))) (q (q (q (w 0x5e410b84ae8033 0x15c0f1877d0362 0x3405e811100a2 0x119c2ef87d316ee) (w 0x3bc3e280b10876 0x8cc26c878702c6 0xb3c3cd87a104f2 0x1e7c00280170f1e)) (q (w 0x36000801d0032 0x285c4bc830318a5 0x2a7c5c886071672 0x23a43e687150ef2) (w 0x1e7c00687010f96 0x1e1c0b180ef003a 0x5c3cd87a109b2 0x12a006c0050002))) (q (q (w 0x5c00687970182 0x13643c380ef0002 0x52a006c0050f36 0xc3463880ad042e) (w 0x2c5416180cf0e56 0xf414887971076 0xec0f380710f6a 0xb3c30081c50882)) (q (w 0x41198279001a 0x58c002879b0f1e 0x185c3be400d8f0e 0x31c454e812d0e5a) (w 0x132458e831f0ad2 0x1f7c2ba845e802f 0x1f2c46f8a9d0c76 0x1a0433f88670f72))))) (q (q (q (q (w 0x1f4c1dc4019831e 0x24454f8607073e 0xf6400b87a50032 0x743cf851d031e) (w 0x43d0857b0f2e 0x1e1c0b180ef0f1e 0x34002879b09b2 0x10c26a873e802f)) (q (w 0x6633f80990fce 0xf7c2ea85ab0021 0xf8c04e83c100fa 0x10b413e8179051a) (w 0x244028877d0772 0x1f4c00c811706d2 0x2a7c3cb801d0f3e 0x15643d28607007a))) (q (q (w 0x3400b853d046a 0x42da816309b2 0x143cd80ef0f1e 0x1ac3ce400d8f0e) (w 0x46000878f001a 0x4c2ed858318e1 0x305a009c64d0aa6 0x19c43bc808f088e)) (q (w 0x127c24b870911d2 0x181c274875d179a 0x1e5c060843301de 0x1e6c3d0801116e6) (w 0x1e940008787000a 0x1e3c006879d006a 0x1441ef83a48023 0x9f408a8a990026)))) (q (q (q (w 0x57c384877d0d12 0x1e5c060857b0f66 0x442ac84e916e6 0x143cd80ef0852) (w 0xd4000864d0f0e 0x363c7800d0f3a 0x2641f887cb0355 0xcdc06280bb0cfe)) (q (w 0x5bc47c80ef0bd6 0x30f42d188548023 0x15c32e86630d52 0x1e1c008800c8027) (w 0x43a008c0050f36 0x1dcc34485790026 0x18cc30289530ef6 0x129c17a82fd05ee))) (q (q (w 0x1df40b0802f01de 0x152c43588050016 0x1474008879d0c8e 0x13243d0801d0f3e) (w 0x1e6c3d282350576 0x1e1c0068001000a 0x3403b83dd00ee 0x5e2c0888c8023)) (q (w 0x1c842ec810d1739 0x1a2404c83890f96 0x6608b87bf0cfe 0xb61a6873b1879) (w 0x237a009c0530025 0x1cb42298b91139e 0x63c04587090e42 0xce0b780b70182)))))))) (q (q (q (q (q (q (q (w 0xc4384869302b5 0xbdc009805f0c76 0xcdc5cd801905fa 0x8d43d0803301de) (w 0x1e7c05b80bd00ee 0x440608797003a 0x5bc002879b0002 0x1e92009c00d0f0e)) (q (w 0x3400980199056 0x4e3c380050f36 0x1a44306860f146d 0x3bc19b86c714b6) (w 0x1df417a868b005a 0x2014319865d0cc6 0x1e6c3898647005e 0x643cb84bd0fc2))) (q (q (w 0x1e6c009879d0462 0x1dc0068001000a 0x30405b80bd016a 0x4a2000c7870022) (w 0x3032006c2d102ea 0x3403780118eaa 0x143d282bb001b 0x4e3c7800105a2)) (q (w 0x1e5a00cc2d10001 0x1453f401d981a 0x464a18010805b 0x1e6c329800d0f2d) (w 0x4c00c8001000a 0x643c7400d8f1e 0x1e9460682ba8033 0xbe00280e70002)))) (q (q (q (w 0x303200ec49b0039 0xf2018c00101ce 0x1ec40188797029e 0x7431087610fce) (w 0x1e6c26b802f0c0e 0x39c3c78001000a 0xd7a006c019001a 0x6613e807d18e2)) (q (w 0x1e5c24880d70299 0x1de440d82a90a06 0x10340b387b10422 0xd8c3be832d18e2) (w 0x193c1688a1f055a 0x1e6c3d182f509f2 0x5d430c802d000a 0x43c7800d0026))) (q (q (w 0x4616880108027 0x10b413e80190139 0xf40b3877d00ea 0x1e6c16880110f2e) (w 0x5d400982f5000a 0x36000878f001a 0x181c12e88070745 0x17342e582528023)) (q (w 0x2b143d583930caa 0x1fa42f984e30016 0x132455f85bb0982 0xf43d282f50f2e) (w 0x1e6c0b48c031736 0xd0c27c8001000a 0x299c0f6400d801a 0x11a40004013875e))))) (q (q (q (q (w 0xaea00cc00d0f3a 0xd43c7401d8976 0x1d541e6402d8f4a 0xaec26085bb01ae) (w 0x250c5cc88fc805f 0x17743c782d115ee 0x1e6c0bb802f0f4a 0x1e740008019000a)) (q (w 0x1e92018c77d001a 0xbe0008005005e 0xb443c783370021 0x1e8c01784e90822) (w 0x1d4002879b0032 0x343ce80310302 0xc3c5cc40118002 0x28343aa8121016a))) (q (q (w 0xd2c1028243048a 0x1dcc36886710f9a 0xbfc4de83370ef6 0x1e9430385170f1e) (w 0x1d40c0801101c2 0x143cd80310856 0x343ce80010032 0xc20f88248003)) (q (w 0x1657f88f88007 0x31ca006c01b0015 0x4630181030522 0x2cc16081bf0681) (w 0x180c14884450fae 0x6e08084308033 0xbe00083270f51 0xad2018c0010635)))) (q (q (q (w 0x38c193889f0bf6 0xc9c0a040338002 0xe600087ec806b 0xbe26487e1005d) (w 0xd201dc0011189 0xba01ac7a50002 0x1bea017c00101c6 0x6a01ec0010626)) (q (w 0x6e000860301ba 0x79c0f5820f0f05 0x10e00081c30596 0x213a022c0010089) (w 0x20ca025c001097a 0x14612e800101f2 0x14fc19a82870bd1 0x2c6c05c810b0602))) (q (q (w 0x8fc22d82390fe6 0x10cc0b7860709ae 0x418c40538002 0x15e00082b280ab) (w 0xb2202fc0010561 0x415a40658002 0x1c600082b680df 0x342039c00101c5)) (q (w 0x407240778002 0x1f6000828880f3 0xc9a041c0010621 0x442340858002) (w 0x2260008890810f 0x1f22045c001112d 0x444c408d8002 0x24600088a0811f)))))) (q (q (q (q (q (w 0x122049c001050d 0x419140498002 0x266000886e812f 0x230a04dc0011161) (w 0x401b409d8002 0x27e00088cc806f 0x196a051c00111b5 0x442840a78002)) (q (w 0x2ae00080ae8153 0x22056c0011139 0x430f40098002 0x2c60008258815f) (w 0x1d6a059c0010479 0x443c40b58002 0x2e600080cc816f 0x35205dc0010599))) (q (q (w 0x40cf40bd8002 0x30600080fe817f 0x3e2061c0010339 0x401340c58002) (w 0x31e00082ca804f 0x84a065c001032d 0x406440cd8002 0x33e00081408193)) (q (w 0x9b2068c001087d 0x422c40d38002 0x35e00082c681ab 0x37a06ec0010345) (w 0x422e40df8002 0x23411b81fc8003 0x191c01e81ef00ba 0x17604e87a4807b)))) (q (q (q (w 0x2a046c2bb0f49 0x31c05f80370192 0x26c05c800a813b 0x2e606380d100fa) (w 0x2fc3d1827b0086 0x35405c4043819e 0x32600787968173 0x70c1fa820f03c9)) (q (w 0x31c05f809d00c6 0x31402180cf05ea 0x2e43cd80090f42 0x324026804280c7) (w 0x1e6c00487a1006a 0xd603187870172 0xd406780550f1d 0x41968028806b))) (q (q (w 0x180c06280370eaa 0x231a014c03504ba 0x205c1e084910b5a 0x1df42ca842101ba) (w 0xd4121825b0baa 0xcdc2af857f018a 0x21404082dd09be 0x229c47b40438a4a)) (q (w 0x1b3c2d086831036 0x137c55e8a2f0d96 0xd4021833713fa 0x243d080c9018a) (w 0x1e9401887870f3a 0x1743d140438f46 0xf241c540438086 0x1d2c0dc89830b8a))))) (q (q (q (q (w 0x183427580250f7a 0x20d443e86c70d9a 0x165c12e8337157a 0x1e840148787004b) (w 0x10c23180c50012 0x2f40564029806a 0xd0c01b80bb0eaa 0x18443ce40378c06)) (q (w 0x17601480438192 0x12c4322801701d5 0x1df42af81850852 0x1e8c02e803504b6) (w 0x1764538c80802f 0x1745c282e11849 0x168c2d087cd0d06 0xd3c41a86c90d96))) (q (q (w 0x181c06480c5002e 0x1e1c00487a10052 0x9419b8035006e 0x31401a80370f0e) (w 0x5e00487a108c6 0xa600b800f0119 0x2ec01e40378086 0x1e9447c82b90f2a)) (q (w 0xdc00b879b001e 0xbd405e805e806f 0x2ec062807d002a 0xdc00b879b0f0e) (w 0x86c47c8792802b 0x314004800f1066 0x9742da80170f36 0x1e6a00ac035002a)))) (q (q (q (w 0xa43cb8aff002e 0x1e3a00ac015001e 0x1e1c00a80178182 0x5e00b87868053) (w 0x180c048809b05bd 0x1e3c3cd80ab00ca 0x1e7201ac01500fa 0x3c3cb808d0efe)) (q (w 0xde01a84630052 0x1e8402680d90f45 0xc03287a50f2e 0x118c01b84f90f1e) (w 0x54004800f006a 0x30c02b40038052 0x1dc056400980f2 0x35400482df0016))) (q (q (w 0x6c3c38049018e 0xc03e86030f2e 0x1143cc40098f36 0x2a004c0090f22) (w 0x492007c0a30116 0x2f4058894100f6 0x33400081010176 0x1fca000c6030f0e)) (q (w 0x1e9419b84df0936 0x35406380c5001e 0x1e3c3ce80010092 0x63cd80030012) (w 0x2c004c0c300e1 0x2c03c8008801f 0x3e059800e8013 0x32c06180110015))))))) (q (q (q (q (q (q (w 0x22008c0d5059e 0x2cc03840098152 0x15406a80118022 0x35c0084015859e) (w 0x1e7402480148023 0x406087870f36 0x328c2eb40018006 0x125c60c83b905f2)) (q (w 0xc43c34015893e 0x8cc1d6401b8f4a 0x1f404b81bf04ce 0x24c371402985a6) (w 0x28438b85a30aee 0x2c6c58b87f314f2 0x10cc24d823f0552 0x135c28e80290f2e))) (q (q (w 0x3143cf87870c0e 0x7aa014c0030f1e 0xb0c3aa80c300da 0x1e840e2860106ba) (w 0x1e1c169807d0052 0x6e000801b0f46 0x118c15d80c7016d 0x2d2014c7a50002)) (q (w 0x15c11981ed00ce 0x99c0df80c700fa 0x17c17a845b0922 0x1f40008073012e) (w 0x105c3d04031818e 0x126c49980530e2a 0x5bc06380310f2e 0x6c01487a30f1e)))) (q (q (q (w 0x6b200dc00109ae 0x130401780330b0e 0x1e8c3d280298006 0x447c87970036) (w 0xac2488460805f 0x23c16c81ad08b6 0x1f406280bb015e 0x112c0008787010e)) (q (w 0xbc00d878f0006 0x178c5b6852e8063 0x61c32e846500b2 0x8c21d850507ca) (w 0x206c426806f0d52 0x186c34487b91182 0x1de424a82f505f2 0x296c3bd87730eea))) (q (q (w 0x1f4c22587b10fe6 0x181c0b7825109ae 0x1e7c039807d066e 0x190417240238006) (w 0x426b816f0046 0xbc00d80310f1e 0x181c30587968037 0x6e017801b0f1e)) (q (w 0x3043c340238072 0xbc1628796805f 0x6e00d80010046 0x1e92011c0030f3d) (w 0x6c2da86550076 0xc600088f90f2e 0x219436986a10f41 0x1cc0df805f05ea))))) (q (q (q (q (w 0x15ac03e80c7012e 0x6c00084d70046 0x101444a40338062 0x9442c9884d0b3a) (w 0x31412e87d3060e 0x8c2b5894d0f1e 0x6c00084d70066 0x2c5a019c0310c0e)) (q (w 0x15ac3c78797018a 0x135c01880330046 0x29a018c01b0002 0xe401840338b6a) (w 0x447c8796806b 0xab43d74037806a 0x15ac3cb8b1700ca 0x16d426b864f0046))) (q (q (w 0xd401b802f0c32 0x1e74000801b0062 0x6e03280d88003 0x40405d80bd15f1) (w 0xbe3cd87870002 0x1f5c04f81c516cd 0x26400584450206 0x180c06380d501a6)) (q (w 0xc6042800300fa 0x9bc061808300e1 0xd6059804f0016 0x2cc01a81030031) (w 0xd606a80c70002 0x20644b585f70019 0x362ac80a5072a 0x21443480eb008d)))) (q (q (q (w 0x43d286470986 0x4ac56a40378f36 0x14242868a5b0366 0x1e3a01ec001099a) (w 0x64005404380c2 0x35405980c705be 0x403580348033 0xb84309861c806b)) (q (w 0x133427285110922 0x1b243f387cd0f62 0x96c10188350d8e 0x419e817b0efa) (w 0x11619b860704a2 0xbd4037802b003d 0x12442588679071e 0x16c00a401f8002))) (q (q (w 0xb845e0861c802b 0x1f343d884e5002a 0x6dc0dc85a10fce 0x22e441a86c70d92) (w 0x1df402d825b0406 0x2cc005801f0c8a 0x1e5c03e8a61177a 0x181c12880010f0a)) (q (w 0x1040594015866e 0x90c3fe807f007a 0x2af40c886a90efa 0x1b443dc83590406) (w 0x296c3bd877305f2 0x1334075850d0c7e 0x94419b8045002a 0x43c287970c0e)))))) (q (q (q (q (q (w 0x343d080430a3a 0x8c401a80010852 0x8c000801b0f1e 0x1e6c01b802f0212) (w 0x84000400d8f46 0x1e1c2348000802b 0x191c01d82ba803f 0x8623180010f4a)) (q (w 0xae17a807300bd 0x31c010807d07f6 0x1e5a01ac00d003e 0x8430380350742) (w 0x1e3a00fc00d003e 0x7e000801f00d6 0x400e80270575 0x2ec00a401d88c6))) (q (q (w 0x2ec03a8410802b 0x17743be81770f0e 0x1e1c060878f0002 0x1e1c00e87a5001a) (w 0x1e9200ec01f001a 0x4014804b02e2 0x143cb40218f1e 0x400d878f0042)) (q (w 0x1e8c00e801f001a 0x1425c8030800b 0xaaa006c7a5005e 0x41452b81cd08ea) (w 0x180c03e80050b6a 0x195c3be401b8002 0x37c037817b030e 0x1400084c30166)))) (q (q (q (w 0x1e8400d800b010a 0x1a74062807d004a 0x221c3cf8a0712d6 0x3436580310d8e) (w 0xc002802f0f4a 0x64003800e8017 0x35419b88fb05ea 0x181c0628343018e)) (q (w 0xc002879f0ad6 0x1e5c483846e800f 0x1e1440887cd0e96 0x425c86c90d9a) (w 0x164c30380c504a2 0x1e7c2b5800704ba 0xbc0058003000a 0x26417440078f36))) (q (q (w 0xc3403e839512d6 0xb4000400b9076 0x443c7400d800e 0x1c30180d5018e) (w 0x1e003878e801f 0x21fc4d282151831 0x1cd43dc87450eee 0x1bfc3cb8731110e)) (q (w 0x165c2b586070f0a 0x4011851d000a 0x1c0c01f86e70dbe 0x297c61584eb1396) (w 0x15ac2cb851d09e6 0x340118005001e 0x400587a08003 0x1e6c03e800700ca))))) (q (q (q (q (w 0xe64009812e8003 0x142da836f038e 0xcc3d2400780ce 0x1400088f90f2e) (w 0xac417400b8006 0x2c3cf8001000a 0x3600180c700fa 0xbd43b988770111)) (q (w 0x15ac303886512be 0xc3cf80050016 0x1c06b8008801f 0x3a003c0c70c02) (w 0x1e3c00387a109d2 0x1e0638001001a 0x257c4a580db002d 0x181c274804d10ca))) (q (q (w 0x2c00080690ad6 0x2600180050f3e 0x2006c0070f2e 0x1c3cb800b04ae) (w 0xafc19682c301ce 0x180403e80c7038a 0x12003c00d0f42 0x1c00580010a0e)) (q (w 0x3401c878e801b 0x12006c0150f0e 0x1c005800100a2 0x9544ec8b14801f) (w 0x208404a832d0316 0x272c38188bf1392 0x23a435187cd0ef2 0x1ecc03287090e02)))) (q (w 0x3c00b878f01de 0x427480090f42 0x1c005879f00fa 0xc0068797000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695391 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),Z2009,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z290 78),Z1235,(R u37 Z2294 37),Z3433⟩,⟨(R u91 Z548 91),Z1515,(R (R Z2458 u44 44) u64 64),Z3718⟩,⟨Z821,Z1758,Z2791,Z3925⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R u100 Z2050 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R (R Z1311 u28 28) u58 58),Z2350,Z3514⟩,⟨(R Z613 u108 108),(R u78 Z1542 78),(R u121 Z2516 121),Z3764⟩,⟨Z925,(R u100 Z1848 100),(R u63 Z2823 63),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z115 65),Z1180,(R u121 Z2100 121),(R (R u63 Z3235 63) u64 64)⟩,⟨Z475,(R u91 Z1390 91),(R u78 Z2370 78),Z3598⟩,⟨(R u78 Z715 78),(R (R Z1603 u79 79) u127 127),(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2881 u52 52) u64 64),Z969⟩⟩,⟨⟨(R u100 Z174 100),Z1202,(R (R Z2169 u108 108) u122 122),Z3323⟩,⟨(R u78 Z503 78),(R u21 Z1458 21),(R u63 Z2394 63),Z3651⟩,⟨(R u15 Z783 15),Z1654,Z2686,Z3873⟩,⟨Z1018,Z1957,(R u57 Z2925 57),Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),Z2025,(R u57 Z3111 57)⟩,⟨(R u15 Z305 15),(R u121 (R u91 Z1265 91) 121),(R u101 Z2316 101),Z3439⟩,⟨Z565,(R Z1525 u14 14),Z2464,Z3724⟩,⟨Z894,Z1785,Z2796,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),(R u100 Z2054 100),Z3192⟩,⟨(R u65 Z437 65),Z1316,(R Z2354 u14 14),Z3521⟩,⟨(R Z617 u108 108),(R u78 Z1546 78),(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨(R Z930 u81 81),(R (R u100 Z1866 100) u108 108),Z2838,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1189,(R Z2112 u97 97),Z3305⟩,⟨Z488,(R u91 Z1421 91),(R u78 Z2374 78),Z3615⟩,⟨(R u78 Z721 78),(R Z1627 u28 28),Z2641,Z3828⟩,⟨(R u91 Z980 91),(R u37 Z1908 37),Z2887,(R u91 Z980 91)⟩⟩,⟨⟨Z178,Z1216,(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨(R u15 Z513 15),(R u85 Z1482 85),(R u63 (R u15 Z2401 15) 63),Z3666⟩,⟨(R u15 Z787 15),Z1658,Z2753,Z3877⟩,⟨Z1038,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1105 85),(R Z2034 u36 36),(R u121 Z3137 121)⟩,⟨Z336,(R u121 (R u91 Z1277 91) 121),Z2329,Z3460⟩,⟨(R Z587 u44 44),(R u78 Z1532 78),(R Z2482 u108 108),Z3747⟩,⟨Z899,(R u100 Z1797 100),(R Z2803 u117 117),Z4115⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1145 21),Z2064,(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),(R Z1337 u122 122),(R u78 Z2359 78),Z3557⟩,⟨(R u78 Z651 78),(R u63 Z1557 63),(R (R Z2567 u52 52) u58 58),Z3786⟩,⟨(R Z934 u81 81),(R (R u100 Z1870 100) u108 108),(R (R Z2853 u117 117) u127 127),(R Z934 u81 81)⟩⟩,⟨⟨Z141,Z1193,(R (R Z2140 u44 44) u58 58),(R (R Z3312 u124 124) u127 127)⟩,⟨Z495,(R u91 Z1426 91),(R u63 Z2385 63),Z3619⟩,⟨(R u15 Z734 15),(R (R Z1632 u28 28) u64 64),Z2646,Z3832⟩,⟨Z989,(R u101 Z1932 101),Z2901,Z989⟩⟩,⟨⟨(R u100 Z183 100),Z1221,(R Z2219 u108 108),Z3339⟩,⟨Z521,(R u85 Z1493 85),(R (R Z2431 u79 79) u127 127),Z3690⟩,⟨Z797,(R (R Z1734 u33 33) u36 36),Z2767,Z3881⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),(R u121 Z2939 121),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1109 85),Z2045,Z3158⟩,⟨Z401,Z1294,Z2340,Z3508⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1538 78),(R Z2487 u108 108),Z3760⟩,⟨Z921,(R u100 Z1801 100),Z2812,Z4124⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1166 85),(R u57 Z2076 57),(R u63 Z3231 63)⟩,⟨Z463,(R u91 Z1372 91),Z2366,Z3568⟩,⟨(R u78 Z701 78),(R u63 (R u15 Z1569 15) 63),(R Z2592 u122 122),Z3810⟩,⟨Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2863,Z946⟩⟩,⟨⟨Z155,Z1197,(R (R Z2164 u108 108) u122 122),Z3318⟩,⟨Z499,(R Z1446 u124 124),(R u15 Z2389 15),Z3639⟩,⟨(R u15 Z748 15),Z1644,(R u100 Z2679 100),Z3854⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1937 101),Z2910,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u100 Z187 100),Z1225,Z2276,Z3385⟩,⟨(R u91 Z541 91),Z1504,Z2435,Z3712⟩,⟨(R u78 Z817 78),(R u100 Z1752 100),(R Z2776 u53 53),Z3885⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z2943 121),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1078 21),Z2011,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z291 78),(R u57 Z1242 57),(R u101 Z2304 101),Z3434⟩,⟨(R u91 Z554 91),Z1518,(R Z2459 u64 64),Z3719⟩,⟨Z822,(R Z1763 u97 97),Z2792,Z3929⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),Z2051,(R Z3182 u64 64)⟩,⟨(R u1 Z417 1),(R (R Z1312 u28 28) u58 58),(R Z2351 u14 14),Z3515⟩,⟨(R Z614 u108 108),(R u78 Z1543 78),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3769⟩,⟨Z927,(R u100 Z1854 100),(R u63 Z2824 63),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R u121 Z2102 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z479,(R u91 Z1391 91),(R u78 Z2371 78),Z3604⟩,⟨(R u78 Z718 78),Z1606,(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨(R u91 Z970 91),Z1905,(R Z2883 u64 64),(R u91 Z970 91)⟩⟩,⟨⟨Z175,Z1205,Z2170,Z3325⟩,⟨(R u78 Z504 78),Z1470,(R u15 Z2395 15),Z3661⟩,⟨(R u15 Z784 15),Z1655,(R u100 Z2689 100),Z3874⟩,⟨Z1029,Z1958,(R u57 Z2926 57),Z1029⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1085 21),Z2026,(R u57 Z3112 57)⟩,⟨(R u15 Z308 15),(R u121 Z1268 121),(R u101 Z2317 101),Z3445⟩,⟨Z566,Z1527,Z2469,Z3742⟩,⟨Z896,(R (R Z1787 u33 33) u36 36),Z2797,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),(R u100 Z2055 100),Z3198⟩,⟨(R u65 Z441 65),Z1325,(R Z2355 u14 14),Z3524⟩,⟨Z618,Z1548,(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨(R Z931 u81 81),(R u100 Z1867 100),Z2839,(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2117,Z3306⟩,⟨Z489,(R u91 Z1422 91),(R u78 Z2375 78),Z3616⟩,⟨(R u78 Z722 78),(R (R Z1628 u28 28) u64 64),Z2642,Z3829⟩,⟨Z981,(R u37 Z1910 37),Z2896,Z981⟩⟩,⟨⟨(R u100 Z180 100),Z1217,(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨Z516,(R u85 Z1487 85),(R u63 (R u15 Z2402 15) 63),Z3668⟩,⟨Z794,Z1712,Z2764,Z3878⟩,⟨Z1039,(R u37 Z1962 37),(R u121 Z2935 121),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R u100 Z2042 100),(R u121 Z3138 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1280 121),Z2330,Z3467⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,(R Z2483 u108 108),Z3756⟩,⟨Z901,(R u100 Z1798 100),(R Z2804 u117 117),Z4117⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1156 85),(R u57 Z2067 57),(R Z3207 u122 122)⟩,⟨Z455,(R Z1338 u122 122),Z2361,Z3563⟩,⟨(R u78 Z654 78),(R u15 Z1561 15),(R Z2588 u122 122),Z3787⟩,⟨Z936,(R u37 Z1873 37),(R (R Z2856 u117 117) u127 127),Z936⟩⟩,⟨⟨Z146,Z1194,(R (R Z2141 u44 44) u58 58),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u78 Z496 78),(R u91 Z1428 91),(R u15 Z2386 15),Z3620⟩,⟨(R u15 Z743 15),Z1636,Z2674,Z3833⟩,⟨Z990,(R u101 Z1933 101),Z2906,Z990⟩⟩,⟨⟨Z184,Z1222,(R Z2220 u108 108),Z3341⟩,⟨(R u15 Z525 15),Z1496,(R (R Z2432 u79 79) u127 127),Z3707⟩,⟨(R u78 Z814 78),(R (R Z1735 u33 33) u36 36),Z2768,Z3882⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u121 Z2940 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),Z2046,Z3178⟩,⟨Z403,Z1296,Z2341,Z3509⟩,⟨Z605,Z1539,Z2488,Z3761⟩,⟨Z922,Z1811,Z2813,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u57 Z2080 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z469,(R u91 Z1375 91),Z2367,Z3569⟩,⟨(R u78 Z710 78),(R u63 (R u15 Z1573 15) 63),(R Z2593 u122 122),Z3816⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1889 101),Z2869,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨Z158,Z1199,(R (R Z2166 u108 108) u122 122),Z3319⟩,⟨Z500,(R u21 Z1449 21),(R u63 Z2390 63),Z3641⟩,⟨(R u15 Z749 15),Z1650,Z2680,Z3861⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1938 101),Z2911,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z284 78),Z1226,(R u37 Z2278 37),Z3412⟩,⟨Z542,Z1507,Z2437,Z3713⟩,⟨(R u78 Z818 78),(R u100 Z1753 100),(R Z2777 u53 53),Z3886⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u121 Z2944 121),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),Z2019,Z3105⟩,⟨(R u78 Z293 78),(R u57 Z1245 57),(R u101 Z2310 101),Z3436⟩,⟨(R u91 Z558 91),(R Z1521 u14 14),(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨Z823,Z1765,Z2793,Z3930⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),Z2052,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u1 Z421 1),(R Z1313 u58 58),(R Z2352 u14 14),Z3517⟩,⟨(R Z615 u108 108),Z1544,Z2541,Z3775⟩,⟨Z928,(R u100 Z1863 100),(R u63 Z2826 63),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u121 Z2106 121),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z480 u14 14),(R u91 Z1392 91),Z2372,Z3613⟩,⟨(R u78 Z719 78),Z1608,(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),(R (R Z2884 u52 52) u64 64),(R u91 Z971 91)⟩⟩,⟨⟨(R u100 Z176 100),Z1213,(R (R Z2191 u44 44) u59 59),Z3326⟩,⟨Z505,(R u85 Z1475 85),(R u63 (R u15 Z2398 15) 63),Z3663⟩,⟨(R u15 Z785 15),Z1656,(R u100 Z2692 100),Z3875⟩,⟨Z1036,(R u37 Z1959 37),(R u57 Z2927 57),Z1036⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),Z2031,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),(R u101 Z2320 101),Z3446⟩,⟨Z576,(R u78 Z1529 78),Z2471,Z3743⟩,⟨Z897,(R (R Z1788 u33 33) u36 36),Z2798,Z4068⟩⟩,⟨⟨Z87,(R u21 Z1142 21),(R u100 Z2056 100),Z3204⟩,⟨(R u65 Z443 65),Z1328,Z2356,Z3525⟩,⟨(R (R Z643 u5 5) u14 14),Z1553,(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨(R Z932 u81 81),(R (R u100 Z1868 100) u108 108),Z2842,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2135,Z3310⟩,⟨(R u78 Z491 78),(R u91 Z1423 91),Z2382,Z3617⟩,⟨(R u78 Z723 78),(R (R Z1629 u28 28) u64 64),Z2644,Z3830⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),Z2899,(R u91 Z982 91)⟩⟩,⟨⟨Z181,Z1219,(R Z2217 u108 108),Z3333⟩,⟨(R u15 Z517 15),(R u85 Z1488 85),Z2409,Z3670⟩,⟨Z795,Z1729,Z2765,Z3879⟩,⟨Z1040,(R u37 Z1970 37),(R u121 Z2937 121),Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R u100 Z2043 100),(R u121 Z3150 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,Z2332,Z3500⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1536 78),(R Z2484 u108 108),Z3758⟩,⟨Z903,(R u100 Z1799 100),Z2806,Z4120⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1157 85),(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨Z459,(R Z1339 u122 122),(R u78 Z2362 78),Z3564⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 Z1562 63),(R Z2589 u122 122),Z3789⟩,⟨Z942,(R u37 Z1875 37),Z2859,Z942⟩⟩,⟨⟨Z149,Z1195,(R Z2142 u58 58),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u78 Z497 78),Z1432,Z2387,Z3632⟩,⟨(R u15 Z746 15),Z1641,(R u100 Z2676 100),Z3835⟩,⟨Z1001,(R u101 Z1934 101),Z2908,Z1001⟩⟩,⟨⟨(R u100 Z185 100),Z1223,(R Z2221 u108 108),Z3351⟩,⟨(R u15 Z530 15),Z1500,(R (R Z2433 u79 79) u127 127),Z3708⟩,⟨(R u78 Z815 78),(R u100 Z1749 100),Z2770,Z3883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R u121 Z2941 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R u100 Z2048 100),(R (R Z3179 u58 58) u64 64)⟩,⟨Z405,Z1305,Z2343,Z3510⟩,⟨Z608,(R u78 Z1540 78),(R u57 Z2490 57),Z3762⟩,⟨Z923,(R Z1817 u97 97),(R u63 Z2814 63),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),(R u121 Z2093 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z473,(R u91 Z1388 91),(R u78 Z2368 78),Z3570⟩,⟨(R u78 Z711 78),(R u91 Z1580 91),Z2594,Z3817⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1891 101),Z2875,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R Z163 u36 36),Z1200,(R (R Z2167 u108 108) u122 122),Z3321⟩,⟨Z501,(R u21 Z1455 21),(R u15 Z2391 15),Z3644⟩,⟨Z777,Z1651,(R u100 Z2683 100),Z3866⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1939 101),(R u57 Z2923 57),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z1228,(R u37 Z2281 37),Z3428⟩,⟨(R u91 Z546 91),Z1511,Z2450,Z3715⟩,⟨(R u78 Z819 78),(R u100 Z1754 100),(R Z2778 u53 53),(R (R Z3915 u60 60) u124 124)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1081 21),Z2020,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z296 u69 69),(R (R Z1256 u17 17) u27 27),(R u101 Z2313 101),Z3437⟩,⟨(R Z560 u79 79),(R Z1524 u14 14),(R (R Z2461 u44 44) u64 64),Z3722⟩,⟨Z883,Z1782,Z2794,(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1132 21),Z2053,Z3186⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u58 58),(R Z2353 u14 14),Z3519⟩,⟨(R Z616 u108 108),(R u78 Z1545 78),Z2560,Z3776⟩,⟨Z929,(R (R u100 Z1865 100) u108 108),(R Z2829 u53 53),Z929⟩⟩,⟨⟨(R u65 Z118 65),Z1188,(R u121 Z2109 121),Z3304⟩,⟨(R u78 Z486 78),(R u91 Z1393 91),(R u78 Z2373 78),Z3614⟩,⟨(R u78 Z720 78),Z1609,(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨Z972,(R u37 Z1907 37),(R (R Z2885 u52 52) u64 64),Z972⟩⟩,⟨⟨(R u100 Z177 100),Z1215,(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨Z512,(R u85 Z1481 85),(R u63 Z2399 63),Z3665⟩,⟨(R u15 Z786 15),Z1657,(R Z2695 u124 124),Z3876⟩,⟨Z1037,(R u37 Z1960 37),(R u57 Z2928 57),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R Z2033 u36 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z333,(R u121 (R u91 Z1274 91) 121),Z2325,Z3449⟩,⟨(R Z586 u28 28),Z1530,Z2481,Z3746⟩,⟨Z898,(R u100 Z1796 100),(R Z2802 u117 117),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2057,(R Z3205 u122 122)⟩,⟨(R u65 Z447 65),(R Z1336 u122 122),Z2358,Z3546⟩,⟨(R u78 Z650 78),(R u15 Z1556 15),(R Z2566 u58 58),Z3784⟩,⟨(R Z933 u81 81),(R (R u100 Z1869 100) u108 108),Z2851,(R Z933 u81 81)⟩⟩,⟨⟨Z139,Z1192,(R (R Z2138 u44 44) u58 58),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u78 Z492 78),(R u91 Z1425 91),Z2383,Z3618⟩,⟨(R u15 Z730 15),(R (R Z1631 u28 28) u64 64),Z2645,Z3831⟩,⟨(R Z985 u81 81),(R u37 Z1913 37),Z2900,(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z182 100),Z1220,(R Z2218 u108 108),Z3337⟩,⟨(R u15 Z519 15),(R u85 Z1490 85),Z2413,Z3689⟩,⟨Z796,Z1732,Z2766,Z3880⟩,⟨Z1041,(R u37 Z1972 37),(R u121 Z2938 121),Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R u100 Z2044 100),(R (R Z3155 u117 117) u127 127)⟩,⟨Z400,Z1293,Z2335,Z3501⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,(R Z2486 u108 108),Z3759⟩,⟨Z920,(R u100 Z1800 100),(R u63 Z2811 63),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨Z462,(R Z1340 u122 122),(R u78 Z2365 78),Z3566⟩,⟨(R u78 Z700 78),(R u63 (R u15 Z1563 15) 63),(R Z2591 u122 122),Z3791⟩,⟨Z943,(R u37 Z1879 37),Z2862,Z943⟩⟩,⟨⟨Z152,Z1196,(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨(R u78 Z498 78),Z1437,(R u63 Z2388 63),Z3635⟩,⟨(R u15 Z747 15),Z1642,Z2677,Z3840⟩,⟨(R Z1010 u28 28),(R u101 Z1936 101),Z2909,(R Z1010 u28 28)⟩⟩,⟨⟨(R u100 Z186 100),Z1224,Z2222,Z3384⟩,⟨(R Z536 u27 27),Z1501,(R (R Z2434 u79 79) u127 127),Z3710⟩,⟨(R u78 Z816 78),(R u100 Z1750 100),Z2771,Z3884⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2942 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1128,(R u100 Z2049 100),(R (R Z3180 u58 58) u64 64)⟩,⟨Z406,(R (R Z1310 u28 28) u58 58),Z2346,Z3512⟩,⟨Z612,Z1541,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3763⟩,⟨Z924,(R u100 Z1845 100),(R u63 Z2815 63),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),(R u121 Z2096 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z474,(R u91 Z1389 91),Z2369,Z3591⟩,⟨(R u78 Z712 78),(R u91 Z1584 91),Z2606,Z3820⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64),(R u91 Z967 91)⟩⟩,⟨⟨(R Z164 u36 36),Z1201,(R Z2168 u122 122),Z3322⟩,⟨(R u78 Z502 78),(R u21 Z1456 21),(R u63 (R u15 Z2392 15) 63),Z3645⟩,⟨(R u15 Z782 15),Z1653,(R u100 Z2685 100),Z3868⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1941 101),(R u57 Z2924 57),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z288 78),Z1230,(R u37 Z2285 37),Z3432⟩,⟨Z547,Z1513,(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨Z820,Z1755,Z2790,Z3922⟩,⟨Z1076,(R u101 Z2000 101),(R u121 Z3039 121),Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
