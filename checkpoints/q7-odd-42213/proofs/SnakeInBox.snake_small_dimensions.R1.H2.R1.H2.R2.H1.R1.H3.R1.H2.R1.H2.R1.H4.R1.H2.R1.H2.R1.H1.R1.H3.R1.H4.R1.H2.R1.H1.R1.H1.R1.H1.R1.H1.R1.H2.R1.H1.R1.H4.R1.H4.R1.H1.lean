import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2695335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 12175328519692063703106) (lf 132506789404901)) (node (node (lf 11342585993) (lf 13087703092) (lf 11342585993) (lf 11342585993)) (lf 7583703085) (lf 101553901350691461298487312) (lf 7449927727)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 4094124085) (lf 6241869907) (lf 2039929)) (node (lf 6509830161) (lf 125908377215173) (lf 122609976598687) (lf 3326231))) (node (node (node (lf 1409359877) (lf 13087522846) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 7315497029) (lf 136904835670185)) (node (node (lf 927837190414786694) (lf 14362787926) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 132506252353681) (lf 62129655382064)) (node (node (lf 10134659209) (lf 138553498501216) (lf 10134659209) (lf 10134659209)) (lf 138551150198964) (lf 68725987057755) (lf 68727664902236)) (node (lf 29140078370853) (lf 56629748359175) (lf 1013431976714698912) (lf 3326251))) (node (node (node (lf 1105927) (lf 1491107) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 7449747535) (lf 68727060930661)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 14698569875) (lf 679987)) (node (node (lf 6241394709) (lf 16912449643) (lf 6241394709) (lf 6241394709)) (lf 4228358177) (lf 123709890978005) (lf 8255299679)) (node (lf 125906229436549) (lf 127008023044231) (lf 59380406452260) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 12215189544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 16040714383) (lf 139104396091565)) (node (node (lf 5704425477) (lf 117661166649416) (lf 5704425477) (lf 5704425477)) (lf 2039977) (lf 1098999269653250196) (lf 1728691)) (node (lf 122608365592731) (lf 1728707) (lf 53332689936415) (lf 3187075)) (node (lf 127005338427527) (lf 128107132035271) (lf 60480052543526) (lf 3342691)))) (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637815465) (lf 1925325) (lf 136905372803303)) (node (node (lf 9887797121270329483268) (lf 123157382692916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703057) (lf 132506252353743) (lf 132507191861423)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 499765) (lf 4501428942933745877018) (lf 2056315)) (node (lf 15100813471) (lf 117111747289221) (lf 1843297) (lf 3309861))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 26940249612297) (lf 1491051) (lf 26940249612297) (lf 26940249612297)) (lf 12148170899) (lf 8855446076609906966672) (lf 132506789224625)) (node (node (lf 1319061) (lf 131956697071716) (lf 1319061) (lf 1319061)) (lf 516155) (lf 8389369947) (lf 563017030879117372)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 1153045214430625952) (lf 3277107))) (node (node (node (lf 2617434119) (lf 13423108168) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 7449862223) (lf 68727060930605)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 12819292339) (lf 50583239802900) (lf 2007267)) (node (node (lf 414364153214615564) (lf 138555109113976) (lf 414364153214615564) (lf 414364153214615564)) (lf 4161241136) (lf 139103322218709) (lf 8188182590)) (node (lf 1368103) (lf 1646665) (lf 130307766132901) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 62127843434569) (lf 130307497500845)) (node (node (lf 14295408787) (lf 13422649416) (lf 14295408787) (lf 14295408787)) (lf 4501284810151336230938) (lf 51682885648406) (lf 16712114389)) (node (lf 8191075032088930599054) (lf 55530505183301) (lf 6376087583) (lf 3260675)) (node (lf 8486285992611741450374) (lf 114912455598217) (lf 135805726957799) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 876591) (lf 1794243) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 15772057652) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 132505178579145) (lf 1076488969238724782)) (node (node (lf 118208171532435) (lf 136353804124246) (lf 118208171532435) (lf 118208171532435)) (lf 1024061) (lf 14967070931) (lf 1007707)) (node (lf 319523) (lf 8412634141899923931268) (lf 53332622934096) (lf 3227943))) (node (node (node (lf 13221568645) (lf 15771877406) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 13758931085) (lf 909419)) (node (node (lf 7674566190327676371080) (lf 16912924796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 10404369013426501148690) (lf 15772467302) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341791) (lf 68725987057741) (lf 141304224653533)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 15504023779) (lf 3178821))) (node (node (node (lf 11208302727) (lf 15302156388) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 14966989007) (lf 110016824881924623630630988)) (node (node (lf 12013756563) (lf 1925315) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 121510330785941) (lf 2023651)) (node (lf 34636831121431) (lf 4026925088) (lf 1826911) (lf 141304224751841)) (node (lf 10847144907794593103878) (lf 44535120437257) (lf 8707908163813707907236) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 126455112319016) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 14295670933) (lf 138551887888456) (lf 14295670933) (lf 14295670933)) (lf 12819325083) (lf 1108007568553951430) (lf 16443547861)) (node (lf 1318945) (lf 55531042086981) (lf 6375989279) (lf 3350935)) (node (lf 26940786663433) (lf 1044945627757707400) (lf 127008828350631) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 92369580261406) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 5436448837) (lf 136904835899593)) (node (node (lf 96217938911367) (lf 1491011) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 132505178579089) (lf 62129856716849)) (node (node (lf 118209782210711) (lf 15033262176) (lf 118209782210711) (lf 118209782210711)) (lf 8389107757) (lf 16846119067) (lf 16846119099)) (node (lf 1368227) (lf 56630151028807) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 8707854109071898083468) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988906012692) (lf 14698586323) (lf 1007699)) (node (node (lf 102265185853586) (lf 16107044971) (lf 102265185853586) (lf 102265185853586)) (lf 105015844192414) (lf 6241820749) (lf 9445872513900345000124)) (node (lf 125906229469349) (lf 127007083520135) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 16040714439) (lf 139104396091621)) (node (node (lf 3556941843) (lf 16644595832) (lf 3556941843) (lf 3556941843)) (lf 1499305) (lf 990909030104334484) (lf 2056403)) (node (lf 52231030431767) (lf 680003) (lf 53332690001999) (lf 141304157634784)) (node (lf 100616656707719) (lf 43985364615176) (lf 1892455) (lf 3318163))) (node (node (node (lf 9731907717) (lf 136350717116456) (lf 9731907717) (lf 9731907717)) (lf 7583703087) (lf 62127843385361) (lf 62129856897071)) (node (node (lf 47830836371463) (lf 126458065109076) (lf 47830836371463) (lf 47830836371463)) (lf 1548349) (lf 1108007568553853078) (lf 16712130775)) (node (lf 2214846481) (lf 97926681115943859833552900) (lf 123710025162959) (lf 3178765)) (node (lf 26391030841352) (lf 630851) (lf 8781695141208057757862) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 1695949) (lf 136904835916005)) (node (node (lf 13490069641) (lf 109963242962996) (lf 13490069641) (lf 13490069641)) (lf 3288670225) (lf 123709085573321) (lf 110620845065368920025317422)) (node (node (lf 10671546503) (lf 138552693194836) (lf 10671546503) (lf 10671546503)) (lf 68723570860085) (lf 8255152219) (lf 17249018101)) (node (lf 794657) (lf 117111478853765) (lf 1008928926708973774) (lf 3277083))) (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 927837191354310790) (lf 15033876576) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 8855446076609906966728) (lf 132507192107241)) (node (node (lf 1237141) (lf 126459138850916) (lf 1237141) (lf 1237141)) (lf 138551150149804) (lf 6510321755) (lf 68727664902204)) (node (lf 55528357437477) (lf 56630687948871) (lf 1153045214564941984) (lf 3309873))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 6375989319) (lf 62129722662989)) (node (node (lf 3422740499) (lf 15301640259) (lf 3422740499) (lf 3422740499)) (lf 12148056213) (lf 1744981) (lf 67076786634802)) (node (node (lf 6241624097) (lf 16913358972) (lf 6241624097) (lf 6241624097)) (lf 4228259873) (lf 139103322218715) (lf 8255299647)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 130307766132963) (lf 3162443))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 8781650092566125265038) (lf 132507057627309)) (node (node (lf 5704687637) (lf 123158724870216) (lf 5704687637) (lf 5704687637)) (lf 136351657132200) (lf 1761367) (lf 9224480056518695862450)) (node (lf 122606218043535) (lf 1859779) (lf 6510338079) (lf 3195139)) (node (lf 127005875298439) (lf 114912455614601) (lf 56631426072614) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 1695939) (lf 132506789404873)) (node (node (lf 112709673787525) (lf 125356405981236) (lf 112709673787525) (lf 112709673787525)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 14429642887) (lf 14362173526) (lf 14429642887) (lf 14429642887)) (lf 8389107765) (lf 14967087323) (lf 1024123)) (node (lf 123705863954577) (lf 125907840311429) (lf 53332690051153) (lf 3326245))) (node (node (node (lf 4630814725) (lf 125354929586206) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14027432077) (lf 9150666052578913616040)) (node (node (lf 44532435656713) (lf 1925302) (lf 44532435656713) (lf 44532435656713)) (lf 12550856883) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 1220745) (lf 136354743648356) (lf 1220745) (lf 1220745)) (lf 4228243487) (lf 53332555767885) (lf 68726725247036)) (node (lf 29140078338053) (lf 98531217785703672605851654) (lf 1859683) (lf 3309875))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 7449731087) (lf 62129722466349)) (node (node (lf 14161191059) (lf 876611) (lf 14161191059) (lf 14161191059)) (lf 12819292327) (lf 46734747664404) (lf 2007251)) (node (lf 414364152811913228) (lf 4161241120) (lf 139103322218701) (lf 8188051518)) (node (lf 56628003282983) (lf 44535120453701) (lf 130307497435301) (lf 3293515))) (node (node (node (lf 9740061023700435124228) (lf 117659019165736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 62128917192783) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 12819341499) (lf 47834259308566) (lf 16980549861)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 6376054863) (lf 3293443)) (node (lf 1384489) (lf 1044949476249747652) (lf 131407277777095) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 876603) (lf 1925339) (lf 136905372803301)) (node (node (lf 113809185431687) (lf 131953475846196) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 114912724066449) (lf 1974385)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 4094074925) (lf 16846151899) (lf 1007675)) (node (lf 417827) (lf 8412670172895966150788) (lf 53332622934048) (lf 3260711))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 15906611405) (lf 876643)) (node (node (lf 7674638247921714299016) (lf 13422362691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 105015911309471) (lf 6510321741) (lf 139104127525053)) (node (lf 88255274414894044026257412) (lf 113812943986823) (lf 1876069) (lf 3227973))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 12282405033) (lf 117112149942421) (lf 2023635)) (node (lf 52231030448159) (lf 1597507) (lf 53332690034775) (lf 141304224686305)) (node (lf 100617059377319) (lf 43985364631620) (lf 9003056068993060733092) (lf 3293521))) (node (node (node (lf 110510650499207) (lf 11275165736) (lf 110510650499207) (lf 110510650499207)) (lf 3288719401) (lf 53331750395921) (lf 1957999)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 12550824091) (lf 999917328870719638) (lf 16443547829)) (node (lf 2214846481) (lf 55531042021381) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 26940786647049) (lf 1044949476249747592) (lf 131407143297191) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 6241787981) (lf 128108474212521)) (node (node (lf 113810124955783) (lf 1597622) (lf 113810124955783) (lf 113810124955783)) (lf 797232803100295312) (lf 132506252353737) (lf 62129789829200)) (node (node (lf 118209782145159) (lf 15772418144) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021045) (lf 9224371956933029675162) (lf 1135045110511911098)) (node (lf 1466531) (lf 43435608825863) (lf 141302345474257) (lf 3195179))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 1695823) (lf 1925347)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 14295916691) (lf 1007667)) (node (node (lf 119859250970779) (lf 16108052592) (lf 119859250970779) (lf 119859250970779)) (lf 105015844126878) (lf 8389369941) (lf 9445872513899808129212)) (node (lf 125905424130181) (lf 127008023109831) (lf 59380406698052) (lf 3211591))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 13893165199) (lf 132507057823949)) (node (node (lf 5704425491) (lf 16912449603) (lf 5704425491) (lf 5704425491)) (lf 2039991) (lf 1098999269653364884) (lf 2056371)) (node (lf 88521357615255) (lf 811075) (lf 6510338135) (lf 141304157569248)) (node (lf 127005875314855) (lf 114912455614661) (lf 61029808365639) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 3288703017) (lf 62128917192721) (lf 7584211023)) (node (node (lf 1252017190627065862) (lf 14227955796) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4094124085) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 53328528793617) (lf 117111747322053) (lf 123710025162911) (lf 3211543)) (node (lf 26391030824968) (lf 745549) (lf 9076843046387410583718) (lf 92368640737296))))) (node (node (node (node (node (lf 548869) (lf 116557896908816) (lf 548869) (lf 548869)) (lf 15637749927) (lf 1679555) (lf 128108608659657)) (node (node (lf 110512261177481) (lf 116560312827956) (lf 110512261177481) (lf 110512261177481)) (lf 7583703081) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 12282224791) (lf 123159664394326) (lf 12282224791) (lf 12282224791)) (lf 8389107771) (lf 6376087635) (lf 17249018089)) (node (lf 6509830161) (lf 125907571875973) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 1187857) (lf 15302312036) (lf 1187857) (lf 1187857)) (lf 11289668610479358230546) (lf 8265082710607389065360) (lf 141303419314385)) (node (node (lf 1319063) (lf 15301697636) (lf 1319063) (lf 1319063)) (lf 1564735) (lf 68725718605909) (lf 68727664771132)) (node (lf 29139809902597) (lf 56630151012359) (lf 9445746397716005126304) (lf 3326257))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 7449731143) (lf 62129722662957)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 51132995510293) (lf 2023669)) (node (node (lf 6241624085) (lf 136355548954736) (lf 6241624085) (lf 6241624085)) (lf 4094042145) (lf 139103053766869) (lf 7449862207)) (node (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 130307497681093) (lf 3195211))) (node (node (node (lf 40134925950983) (lf 13087604776) (lf 40134925950983) (lf 40134925950983)) (lf 16040468655) (lf 1712209) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 125357748158536) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 52232641470535) (lf 16980582645)) (node (lf 122608365592719) (lf 1613893) (lf 6376087639) (lf 3227907)) (node (lf 6715398561535624495238) (lf 128106595147913) (lf 60480052314150) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 385069) (lf 1794255) (lf 132506789404841)) (node (node (lf 112711552868493) (lf 126455917625396) (lf 112711552868493) (lf 112711552868493)) (lf 97318524493969) (lf 132505178595473) (lf 1080995317913796814)) (node (node (lf 14429905047) (lf 15772336214) (lf 14429905047) (lf 14429905047)) (lf 499757) (lf 16846135515) (lf 8389615707)) (node (lf 15100813457) (lf 125908377182341) (lf 53332689952801) (lf 3162407))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 14832738501) (lf 1925227)) (node (node (lf 88520417992841) (lf 16107618416) (lf 88520417992841) (lf 88520417992841)) (lf 12282388627) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 1319049) (lf 138553766936676) (lf 1319049) (lf 1319049)) (lf 516143) (lf 68725987057749) (lf 141304224768221)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 6913040483) (lf 3326259))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 4058707078566841466894) (lf 68726792429645)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 16577454263) (lf 414377900465750036) (lf 2007219)) (node (lf 1302559) (lf 34088887386144) (lf 139103053717709) (lf 7382745150)) (node (lf 56627600613383) (lf 40136939708425) (lf 9003074085041039229124) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 123156577386536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226767) (lf 53331750395977) (lf 8855504637150434525356)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (lf 12685107355) (lf 51682885550102) (lf 16980549845)) (node (lf 8191210140627843072142) (lf 46734143692805) (lf 52232641437727) (lf 3318163)) (node (lf 26940786663461) (lf 936859236700815496) (lf 128108608413863) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 132506789388489)) (node (node (lf 96217938927759) (lf 136351522422836) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 100615985488007) (lf 125359358771296) (lf 100615985488007) (lf 100615985488007)) (lf 68723570810925) (lf 14967070875) (lf 16980599003)) (node (lf 811043) (lf 1630279) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 11074117765) (lf 136350046027806) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 14832738445) (lf 1007723)) (node (node (lf 7674638256168252850316) (lf 13423370312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140480991253) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 105015642808479) (lf 8389402717) (lf 9445872513900345131228)) (node (lf 99517413531813) (lf 127008023060679) (lf 59930162520133) (lf 3293509))) (node (node (node (lf 10134610055) (lf 1335403) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 14027448463) (lf 110016824881924623630434348)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499317) (lf 121510330671253) (lf 2023603)) (node (lf 34636696870935) (lf 565315) (lf 6510338139) (lf 141303956250849)) (node (lf 96218610196615) (lf 40136872591368) (lf 9003074083391570215076) (lf 3277149))) (node (node (node (lf 11342520455) (lf 15771959336) (lf 11342520455) (lf 11342520455)) (lf 62125695688745) (lf 62128917192777) (lf 7584211047)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 1108007568553951382) (lf 16443416757)) (node (lf 270367) (lf 97926090784102505085681668) (lf 123710025195735) (lf 3211529)) (node (lf 26391030841380) (lf 1044949476249731208) (lf 9076870068535266394310) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 12215107614) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 7315529805) (lf 136905372803273)) (node (node (lf 113811198828687) (lf 13423263816) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026328744) (lf 123709085524113) (lf 62129789829168)) (node (node (lf 7896026205551422750854) (lf 131956428636256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100905971885) (lf 1810525) (lf 2072701)) (node (lf 1859747) (lf 56630687899719) (lf 123709890896033) (lf 3244331))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 7315234829) (lf 5436465223) (lf 2056427)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 32988905898004) (lf 14698602707) (lf 811091)) (node (node (lf 119859250946194) (lf 16643981419) (lf 119859250946194) (lf 119859250946194)) (lf 105015575691422) (lf 8389369933) (lf 9335178535360133824700)) (node (lf 125906229502117) (lf 118211393151111) (lf 59380406698020) (lf 3227975))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 16040845519) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 1482921) (lf 1098995421161226388) (lf 1859795)) (node (lf 122608365609119) (lf 1614019) (lf 53332690001951) (lf 141303889133792)) (node (lf 127004935774343) (lf 128106595147973) (lf 61029808136231) (lf 3228003))) (node (node (node (lf 11342520453) (lf 12215287860) (lf 11342520453) (lf 11342520453)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 7584210991)) (node (node (lf 10671546515) (lf 15772319828) (lf 10671546515) (lf 10671546515)) (lf 499771) (lf 1794139) (lf 16577781943)) (node (lf 6509830175) (lf 125907840344261) (lf 123710025097375) (lf 3277079)) (node (lf 97318121824421) (lf 745551) (lf 9076870068535266164902) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 1794253) (lf 128108608659625)) (node (node (lf 13490266249) (lf 117659824472116) (lf 13490266249) (lf 13490266249)) (lf 62125695639569) (lf 114912858284177) (lf 132507192058031)) (node (node (lf 14429708439) (lf 125358687682646) (lf 14429708439) (lf 14429708439)) (lf 4094074925) (lf 8255168603) (lf 1153058410315284712)) (node (lf 10805829777) (lf 125908377247941) (lf 1004422578034032798) (lf 3227941))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 44533509398541) (lf 15436529766) (lf 44533509398541) (lf 44533509398541)) (lf 12282405043) (lf 8855378520966094717072) (lf 141303419314353)) (node (node (lf 1237129) (lf 15772450916) (lf 1237129) (lf 1237129)) (lf 4228341791) (lf 6241869909) (lf 563017030879117372)) (node (lf 55528894308389) (lf 56630687883271) (lf 1153045214564843680) (lf 3227955))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 5302181903) (lf 68727060930637)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 50583239802948) (lf 2056437)) (node (node (lf 270233571573268492) (lf 138554572243056) (lf 270233571573268492) (lf 270233571573268492)) (lf 34088887386144) (lf 123709890928845) (lf 8188182622)) (node (lf 8412526037914533249156) (lf 8486466157489704943750) (lf 130307766132933) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 109962437656616) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 12147925139) (lf 126457259802696) (lf 12147925139) (lf 12147925139)) (lf 4228341811) (lf 51682885648454) (lf 16712114405)) (node (lf 7010483411371519295630) (lf 46734412161093) (lf 52232909938719) (lf 3252619)) (node (lf 8486322024707362447522) (lf 128107132035269) (lf 128108608643271) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 483373) (lf 1925327) (lf 136904835915977)) (node (node (lf 112161729912964) (lf 12080472116) (lf 112161729912964) (lf 112161729912964)) (lf 132503030849705) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 100615985488019) (lf 131955757547606) (lf 100615985488019) (lf 100615985488019)) (lf 8389107757) (lf 14832853147) (lf 8389615675)) (node (lf 303139) (lf 7822338331541218279556) (lf 53332555735073) (lf 3211559))) (node (node (node (lf 11074084997) (lf 10604077086) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 15906480325) (lf 893035)) (node (node (lf 6493974569610265067656) (lf 16644489336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 87970997764232) (lf 15435915366) (lf 87970997764232) (lf 87970997764232)) (lf 516127) (lf 6510321749) (lf 139105067180221)) (node (lf 55528894275589) (lf 118211393167559) (lf 106993846205060452603936802) (lf 3350935))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 14027448519) (lf 68726792429613)) (node (node (lf 12013723795) (lf 1597547) (lf 12013723795) (lf 12013723795)) (lf 12282290327) (lf 50583239688212) (lf 2056439)) (node (lf 52229017165851) (lf 4161142816) (lf 1135030266232520908) (lf 141304224751857)) (node (lf 10846892702916925472774) (lf 44535120453641) (lf 9003074085041039229092) (lf 3178833))) (node (node (node (lf 9731907719) (lf 125355600674856) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 62127843418185) (lf 9298240007368015970476)) (node (node (lf 14295408773) (lf 136352864600136) (lf 14295408773) (lf 14295408773)) (lf 16845873339) (lf 122609976533143) (lf 16980549813)) (node (lf 8191210140077751713934) (lf 55530236715013) (lf 6376054815) (lf 3326211)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 131407143526567) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1679437) (lf 132506789388457)) (node (node (lf 113810124972175) (lf 138550545711156) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 123709085556881) (lf 62129856946225)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 8389107765) (lf 14698569883) (lf 16980598971)) (node (lf 1351843) (lf 47834058006599) (lf 53332488618016) (lf 3326247))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (lf 3020201997) (lf 15906480269) (lf 1941739)) (node (node (lf 7674638256168252850312) (lf 14227767363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012708) (lf 14430150867) (lf 1007715)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 105015844192430) (lf 68725718556749) (lf 9445872513900345131196)) (node (lf 125905692598437) (lf 118210990497927) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 14966972615) (lf 110016824868412175078228012)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 16711606453) (lf 1098999269653364932) (lf 2056419)) (node (lf 52231030431771) (lf 581699) (lf 53332690034719) (lf 141304157634800)) (node (lf 127005338443943) (lf 43985364631560) (lf 9003074085041038983332) (lf 3211615))) (node (node (node (lf 13490004103) (lf 131952670539816) (lf 13490004103) (lf 13490004103)) (lf 3288719377) (lf 53331750363153) (lf 62129856897103)) (node (node (lf 47830836371475) (lf 125358553464916) (lf 47830836371475) (lf 47830836371475)) (lf 9224227824150620029082) (lf 1108003719927611542) (lf 16712130791)) (node (lf 6509830175) (lf 97926681079912863791333380) (lf 123710025195679) (lf 3326217)) (node (lf 22542538801160) (lf 647245) (lf 9076870068535266394278) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 10603749406) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 6241755205) (lf 132506789159081)) (node (node (lf 783713206245908614) (lf 14228570196) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466419) (lf 132505178546321) (lf 62129789599792)) (node (node (lf 10805764245) (lf 136354475212896) (lf 10805764245) (lf 10805764245)) (lf 103916332548268) (lf 53332555817045) (lf 68726792364093)) (node (lf 1351717) (lf 47833655336967) (lf 1153045214564942032) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 1490979) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 6376005711) (lf 1941613)) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (lf 12685058213) (lf 14430134419) (lf 811059)) (node (node (lf 4093911061) (lf 16644923512) (lf 4093911061) (lf 4093911061)) (lf 4228358193) (lf 105181121531399715726983244) (lf 9445872510601273245884)) (node (lf 125905692565637) (lf 127007486173319) (lf 55531914428452) (lf 3293511))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 14966972559) (lf 139104396091597)) (node (node (lf 3556941829) (lf 116561655005256) (lf 3556941829) (lf 3556941829)) (lf 2039989) (lf 9003002017000365523092) (lf 1859763)) (node (lf 105014032031887) (lf 1630403) (lf 6510338127) (lf 3162371)) (node (lf 127005875364007) (lf 110514274869385) (lf 60480052543558) (lf 3309923))) (node (node (node (lf 13490004101) (lf 12080144436) (lf 13490004101) (lf 13490004101)) (lf 3288702993) (lf 101553901283135817486237712) (lf 7449927759)) (node (node (lf 12282159251) (lf 131955623329876) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 6376104027) (lf 16577650871)) (node (lf 270353) (lf 112713432342661) (lf 122610245099679) (lf 3293463)) (node (lf 11879653543) (lf 876635) (lf 9076870067985174806694) (lf 12214992912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a4a5c39d09cd 0x1d2a4a6c3a30ab2 0x12b4274494f8e16 0x1c8435c84c692a3) (w 0x255635c874a92a7 0x255e03b807f0039 0x1cee39f86c70e75 0x175a39fc39d09d9)) (q (w 0x17da2e8c5d10d92 0x1d222ebc6d50dbe 0xec1c846d58cea 0x1cd426b84db0cb2) (w 0x256625c86ed0e2a 0x10524adc0c70271 0x13a24aec57d0aee 0x1b2c26c495f8d82))) (q (q (w 0x1b6426d44d989c2 0x1322270c6ed0e6a 0x1c2c3924961895a 0x3f4081801c92c7) (w 0x259e2b784e892cb 0x13ce27986d309f1 0x137227cc579075e 0xaac09e49698706)) (q (w 0x1fb43c9496b855a 0x225c32c888a8f27 0x196447b496d9126 0x1cd24b7c8ff1206) (w 0x16b42ef49718d9e 0x25d607884da92e7 0x1c1a4bbc7f50f89 0x1ba438349798dca)))) (q (q (q (w 0x25f632c85cc92f7 0x17ea4bfc61b0b99 0x26061da86fb03b6 0x13da4c1c3b50bf5) (w 0x1c2c3a34985876a 0x26262bd84f4930f 0x139c4c5c6b90e8d 0x263e1bd84d6931b)) (q (w 0x1d224c8c4ad0995 0x1bd44ba49938e16 0x6e4493822892eb 0x13ca0dac197036a) (w 0x1dec07d4995876e 0x26661bd84d8932f 0x1d1a4cdc49b0b51 0x3c442f499d8d76))) (q (q (w 0x196439d499f90d2 0x1db63b6877e9343 0x1dfe37286ed1201 0x268e37786ed1109) (w 0x269644980f111fd 0x1f2a4d3c6750d3d 0x854200879f0fb2 0x111c225898c9353)) (q (w 0x112e1db801c888f 0x1e824d5c2f90e71 0x136a3d0c2150ee2 0x1afc2df49ad896e) (w 0x26c633a874c935f 0x217c4d9c2d910f9 0xb7416a8860936b 0x10941f949b5936a))))) (q (q (q (q (w 0x1dc43c049b787e2 0x216c46c801c8f03 0x21cc16c88a891b3 0xb6417088ae9373) (w 0x26f632f873a9377 0x26fe43382e111dd 0x270632086750d35 0x13da225c35f0895)) (q (w 0x18fc39d49c38dc2 0x271e2ba8994938b 0x1d2a4e4c57b09e5 0x196435549cb8e22) (w 0x273e35d874a939b 0x1ce24e8c7150a35 0x152c2cf49d38a96 0x275e36084ca93ab))) (q (q (w 0x1a423cfc79f0429 0x10b420a49d988b2 0x16a422b89db8a16 0x40400e49dd8b4e) (w 0x208400e49df8216 0x42c0808821902e 0x259441349e1820e 0x25964f0884d117a)) (q (w 0x13624f0c1a70579 0x255c1bd83f5084e 0x255e25c84bb082a 0x151433886af0eb5) (w 0xdec1c083db082a 0xd7c4ab84dd09b6 0x3bc074801c92af 0x255e1af895713c7)))) (q (q (q (w 0xada4f2c083025d 0x1c2c39149e78616 0xe24286854e93d3 0x1fda4f5c4dd09b6) (w 0x27ac37149ed8506 0x48c08089df0562 0x13744ed84da93bf 0x12dc27a89db93c6)) (q (w 0x27ae185896293c7 0x21f24f7c2df1109 0x227a4f8c2db05be 0x1cb437149f385b6) (w 0x48c08084db0562 0xada091c4b713c6 0x14542c1472d834e 0x27d60b6816708ae))) (q (q (w 0x17c0cc83b112ad 0x1e624abc5f30bda 0xe042e949f78fe6 0x8544fb877893f3) (w 0x1c6437140898112 0x27de2ad84e68ef3 0x1fa24fdc6c10571 0x1a0c4fec40112ee)) (q (w 0x28060cf81f493ff 0x135a501c36507a5 0xcbc1a74a058a3a 0x1d92504c17d140f) (w 0x243ce8a0b8fe2 0x174c124866e941b 0xc741144a0f8b9a 0x282c3e34a118636)))))) (q (q (q (q (q (w 0x1f1a505c4010012 0x1adc2de4a138fe2 0x285e0db808e942b 0x173250cc52f0b2d) (w 0xbe41a64a1b8cca 0x19942e74a1d8e7a 0x28860c1834e943f 0xcda511c1a70b7d)) (q (w 0xcde0b6816905e2 0x3523b7c7710edd 0x1af42dd47718552 0x8a2513c4c7144b) (w 0xaac3714a29848a 0x1c9238cc4bd0e32 0x1c2c2968a2b8622 0x131c1b285cc945b))) (q (q (w 0x28c603d83f4945f 0x156c519c1830b25 0x28de0d381f4946b 0x1c8251cc5170dc5) (w 0x1c543714a3b8e16 0x28fe07184c8947b 0x1bdc3834a418a5e 0x29160d385c09487)) (q (w 0x291e45286411159 0x1ab422786630829 0x792524c35f0d66 0x1c8a0ffc26103fe) (w 0x9c41a84a4b8c92 0x14d42c94a4d8d66 0x294614281f8949f 0x131a529c47b0b29)))) (q (q (q (w 0x1d940044a5586d6 0xc5c39247658ece 0x295e37385cc8ecf 0x296615d86c10991) (w 0x1ab435984290ce1 0x296e1b583d48ce3 0x70a52ec4bd0ef1 0xdac4454a5f807a)) (q (w 0x1e843f74a619106 0x22941b5889c94c7 0x299e210872094cb 0x852534c2a71121) (w 0x1aec15c4a0d941a 0x29b623a83d294d7 0x16ea3cec79d0429 0x1f1c2004a6f8d6e))) (q (q (w 0x131c35c87248f8f 0x29ce1b583d294e3 0xac253ac285146d 0x11d453940d181a2) (w 0x29e6297859094ef 0x164a53dc6670b9d 0x1d7c0044a7d8a5e 0x14bc4b0475f8ec2)) (q (w 0x29fe29784c88ec3 0x164a540c0f509d9 0x6640ff4a838ab6 0x2a16126831e83ff) (w 0x97c341832914c5 0x174a531c7470e96 0x19043904a87871a 0x2a2e0d381f69513))))) (q (q (q (q (w 0xae4546c6bb0e49 0x2a462ad84ec951f 0x1b8a549c55b10d5 0x1c9a54ac4bb055a) (w 0x38c3b047278e16 0x2a5e03c80b08ec3 0x199450f8a5f0b99 0x70c1c785d294bf)) (q (w 0x1c5437182b1001a 0x1052158ca5f082a 0xac652f82b1097a 0x22b252fc3090e59) (w 0x72454cc8a514ea 0x1c1c09182b10e9e 0x79410b82210446 0xd7c15982e100be))) (q (q (w 0x29dc4374a9b8332 0x2a6c43489bf10ee 0x88411181230562 0xb843a781e5042e) (w 0x1c040cc83bb0e0e 0x17c1af83950dee 0x27c415985f10bda 0xcbc1a6412385b6)) (q (w 0x5c40c3881d0612 0x18c03487ff016e 0x22b4142889d14a2 0x1aca158c45b089e) (w 0x218413082b10e9e 0x6640e482e103ca 0xb6c4f885f30bda 0xd7c09183c3089e)))) (q (q (q (w 0x1e4047412380be 0x2282158c0b7016a 0x227a4dfc2db076a 0x85c4ab89bf0ec2) (w 0x7942c4822303fe 0x1c1c170805f0332 0xb6c09185ed0dee 0x34c371412393e2)) (q (w 0x48c45841ff827a 0x1b94458412385b6 0xae2091c12305b6 0x5dc2c9495781c6) (w 0x48c2968766937f 0x7fa528c1230e16 0x146451c41ff8e36 0x99c0b780d103fe))) (q (q (w 0x2074110822304d2 0x17c0cc82e103ca 0x278c44f40d18566 0x276c44f41ff8332) (w 0x6640ff85830a22 0x115c2c4805f06be 0x99e17081e483ff 0xb6c06881ff0446)) (q (w 0x17c402f86f70332 0x294409187030e3a 0x7fe25b84f481a3 0x20940838a9111e5) (w 0x2a424edc0f5072a 0x278e45080f5072a 0x8844f184b713bd 0x66416d82e103ca))))))) (q (q (q (q (q (q (w 0x17c402f835f0dee 0xacc091871d0b12 0x1b8a2f8c0d10e06 0x27aa179c2f505e6) (w 0x17c44ed82f58a5a 0x1d2a068c0d10246 0x276e38585f1865e 0x34606881230ac6)) (q (w 0x277e32483150e45 0x25de20089770fad 0xd424f1c2690141 0x3444f84a398506) (w 0x29460c380b681a3 0xc86190821b0645 0x99e02f819904cd 0x27da191c67d0e8d))) (q (q (w 0x29d447f4a778d7a 0x27bc373867111ee 0x25ec38e81c90e0e 0x222a4f7c97b10d2) (w 0x14b454c88931512 0x27ac42f4a898e16 0xb7c37386711512 0x14b438e81c90e0e)) (q (w 0x88c13081d713de 0x34416d8267042e 0x48c37b85ed0be6 0x48e2bd85a081a3) (w 0x1682133c36509b1 0x12dc26e4671889e 0x2a262b785f093df 0x2a4618b853b0e49)))) (q (q (q (w 0xaec54cc6bf0b79 0x2a7629d89609537 0x1af42ef4a9f81c6 0x25405b4aa189d6) (w 0x2a9633a87469547 0xfb41f8849b0c45 0x85c10d833a954f 0x2aae2bc84f09553)) (q (w 0x2ab625e857509e1 0x1bfc08984bf09ed 0x2ac635b8720955f 0x1752559c38709ad) (w 0x11643474ab586ca 0x19fc34089a8956f 0x2aee29d89629573 0x167a55ec6bd0bc5))) (q (q (w 0x16c42fb4abf8a3a 0x2b0e33a85de9583 0x1792562c6750d39 0x1adc2ef4ac78ce6) (w 0x152c24785a89593 0x22444ae881a9597 0x12242d3495d9102 0x2b3e2bd85a6959b)) (q (w 0x2b4624485790b4d 0x136a569c6410e45 0x147426c4ad581de 0x1a423c83d895af) (w 0x2b6e1ca85fa95b3 0x17d256ec3650b7d 0x196439b4adf8ce6 0x2b8e39b894295c3))))) (q (q (q (q (w 0x2b9647f867511f1 0x17ea573c39d09d5 0x3c426e4ae980a6 0x2bb637d85fe95d7) (w 0x2bbe37a84b715d5 0x22578c437011d 0x15d4279476f8ede 0x180437d85fa95e7)) (q (w 0x1a41ec4af58b62 0x2be62d685e095ef 0x47257dc3b907e5 0xd1a57ec00d0016) (w 0xa0c4084aff850a 0xc4455d4b01850a 0x2c162d685e29607 0x1c2439e4b07873a))) (q (q (w 0x126c30583f29613 0x2c3606586e29617 0x2b7a587c54909b5 0x16c42fa4adf872a) (w 0x2c4e1dc8b0a9623 0x22c258ac70b1511 0x284c3d94b178622 0x1752509c3770802)) (q (w 0x253a58cc7350dae 0x15c4f14b1b8ade 0x79e0cc81e693c7 0x1a4238dc63d0e35) (w 0x18e434646918c72 0xf1e1af83c68d1b 0xf0a1e2c35f0789 0xd741c943c386be)))) (q (q (q (w 0xe3e1ae838e8727 0x7921c8c35d0721 0x6640f441e58332 0x1a3e31c868e83d3) (w 0x19ba336c6370cd9 0x65c0e2466f8c6e 0x70e0cb81c2838b 0x27620e3c197038d)) (q (w 0x1be44bd49d98c72 0x2ade31c8ab6963b 0x195a328c62f0ca1 0x18bc32a46578c5e) (w 0x194e31786528cab 0x7420e7c191039d 0x64c15241918322 0xa961aa837883a3))) (q (q (w 0xea21bbc35506ed 0xd5c1d6437986ae 0xeae1ab83aa8753 0x1a0a1bac35506e9) (w 0x18cc2d743ad8c62 0x6c60c781b08b5f 0x287a0d9c18f0365 0x1bc44fc46838dd6)) (q (w 0x287e3758a7a93f3 0x2baa53dc6f1150d 0x1bac58c4a878dea 0x27761ae89dc95d7) (w 0x2562524c21d1491 0x15ac22349598822 0x2ae63188ab8888f 0x223b5c76b0011)))))) (q (q (q (q (q (w 0x1da400447638ec6 0x1da63cc82148013 0x74210ac79b0429 0x1ea40e847998f4e) (w 0x1e9e3d581d08f37 0x10020e8c7ad03a1 0x1f1420047a98f86 0x1eb63e484008f57)) (q (w 0x10023e1c7cb0801 0x1f742d744018f9a 0x1f263f085ae8f8b 0x16ba3e5c7df0b5d) (w 0x1fcc3c645af8fb6 0x1ee63f987b88f1b 0x1ea23b4c7f30ed1 0x1fcc2d747a98fe6))) (q (q (w 0x1d8e3fa87628b5f 0x1eaa10ac7f50429 0x1fc43c347ab8fea 0x1e463f887908f0f) (w 0x1ef23d9c7f10f65 0x1fc43cc47bd8fe2 0x1f163f887c48f33 0x1eb2004c7ed0011)) (q (w 0x1f643da47ad8fda 0x1efe3ec87be8f6b 0x1daa3e6c7d90fa5 0x1f643e1476b8fb2) (w 0x1e2e3d7878a8f87 0x1dda3cbc7af0f2d 0x1ebc3d247778f5e 0x7463d781d08f4b)))) (q (q (q (w 0x723d7c8d10039 0xd8400e440b8816 0xd761ae801c86c3 0x723e9c8cf0039) (w 0xd7c00e435386a6 0xd8e1b1801c86bf 0x72202c4050039 0x219400e44118822)) (q (w 0x1f6e462801c8fb3 0x723eec8b50039 0x237400e47df9172 0x1fb646a801c8fc3) (w 0x723f8c8bd0039 0x232400e47f39136 0x2196460801c8feb 0x72440c8810039))) (q (q (w 0x6c20a401d9006 0x200e42384148037 0x1052008c0110829 0x215c4014017802e) (w 0x1ebe42b87ae882b 0xd4a3e9c8550fa5 0x6741b14353908a 0x1f260ca87c886c7)) (q (w 0x16ba3e5c1950f95 0x6543e245af832a 0x1f1641c87d8832b 0x1f723ecc8510fb5) (w 0x212c3ef47db9092 0x1f7e42e87e08fbb 0x1fc23f0c8590fd9 0x21043f947ed909a))))) (q (q (q (q (w 0x1fce42987f48fe3 0x22023fac84f10c9 0x1fe400e4803907a 0x1fe62038958803b) (w 0x1752423c1a71535 0x147436e872b0c7e 0x219637884d909ba 0x22060d389af056d)) (q (w 0xd8244dc0771625 0x136c26c84bb0706 0x283245ac6ed0a92 0x69445cc2a30542) (w 0xfd245ec2bd0572 0x230624d86150702 0x4400b801b11b1 0xe141fa48c5927e))) (q (q (w 0xd72464c6150936 0xd42467c10901fe 0x2a6415b48d18612 0x237637e85fa91ab) (w 0x93439c495983b6 0x10bc36c824d8cda 0x138437684db09b2 0xcbc1a54a9b8a92)) (q (w 0x2c6607184ca9627 0x2c7e07480ef0f89 0x2c8624d861f07e5 0x26a2591c3091625) (w 0x16fc31782330842 0xe744464b258b7a 0xe7c3b24b279106 0x2ca627484ed096a)))) (q (q (q (w 0x2cae2b685670f85 0x2cb644986751119 0x1cd2597c289069d 0x12242cf424d849a) (w 0x25d425d835c9663 0x3fc3e24b3389b2 0x3fc4014b358212 0x76c2fb40ff8212)) (q (w 0x2ce61b284de966f 0x2cee56986bb0e59 0x17fc59ec6730e91 0x16f259fc6d70e12) (w 0x12bc5054ab19562 0x11d41ec4a0b8962 0x2d0e124866c9683 0x28324ebc9d70571))) (q (q (w 0x7d2506c1cb039a 0x17fa5a2c19f0392 0x15544e54b478d1e 0x11ac23884009693) (w 0x2d362ab85929697 0x1a725a7c28506a1 0x3525a8c62f0c62 0x195a5a9c4bf0222)) (q (w 0x131a5aac7c30fca 0x15542c94b578a3e 0x7d25adc51f16b3 0x2d322dbc5b70322) (w 0x16d43614b4d8a3e 0x2d7638b87388b6b 0x2d625afc09106b9 0x10c40474b598a46)))))))) (q (q (q (q (q (q (q (w 0x1c242a8874a96c3 0x158c3a64b6389ea 0x2d9e1d983ec96cb 0x23125b4c54d131d) (w 0x46427a85810afe 0x2dae25b8b690dfe 0x1a6a5b6c5ad1585 0x11c42cb4b6f8c7e)) (q (w 0xcc43a544718a5e 0x265608b899496e3 0x25025b9c6410b75 0x2dd631786350e46) (w 0x1c825bbc0d709b5 0x16042794b798c6a 0xc14387872496f7 0x2dfe3208a3a96fb))) (q (q (w 0x2e0612b82590e91 0x2e0e1ac8355098d 0x2e1612b82590e99 0x11fc3e88b5b0f55) (w 0x1ea43f18654970f 0x2e2e1198b898c5e 0x11fc5c6c7a90f9d 0x2e461198654971f)) (q (w 0xa41ba876f0f6d 0x18cc2de437586aa 0x2de63178b789727 0x289a5cac22f0e55) (w 0x178a5cbc64d06e2 0x95457c4b998096 0x16b42de4b9b84b2 0x2e7e22485de973b)))) (q (q (q (w 0x1245cc4ba18886 0x2e8e2d685ba9733 0x17025d2c4670f8d 0x1ce25d3c41f0846) (w 0x1f9a5d4c2c70db6 0x2e463178b910f42 0x2eae31a86310e8d 0x2eb619487130e95)) (q (w 0x2ea25d7c4230b75 0xed42fa4ba98dde 0x2ece2d68b989763 0x1d1a5dac63f0e69) (w 0x2ede2af85950882 0x1c8a5c9c62f1725 0xd2a5dcc64f045e 0x29bc3914bbb8652))) (q (q (w 0x2efe01e835c977b 0xd2a5e0c5ad0d85 0x2ee25e1c2ff064e 0x1f625dcc64f142a) (w 0x2f16008801b002e 0x131a5cac2331729 0x12dc4c24bc78832 0x2f2e2a8894e9793)) (q (w 0x2efa5e6c1e305a1 0x4641684bbf832e 0x2f462a884f2979f 0x13d25e9c19f0b81) (w 0x10745134bd58dc2 0xe545e84bd78832 0x1fae3f583ac97a3 0x1d22195c32b069d))))) (q (q (q (q (w 0x4c40a44bd98e26 0x1374216854e97b7 0x2f7e0e482d097bb 0x254a5f0c01b06bd) (w 0xeb24a9c419083a 0x1c343924be38fde 0x2eee17f8bba97cb 0x2f9e139827b0f3d)) (q (w 0x2fa634381df0bed 0x6c00880170fd9 0x46c27b4beb921a 0x26a25f6c6ff076e) (w 0x12bc2634bef975a 0x2fce38b873c97e3 0x2fd630583b507e5 0x2fde24284911189))) (q (q (w 0x1cda5fcc40d0a9d 0x441c84bfb8e2e 0x136c26e842d17fb 0x300600b87f097ff) (w 0x1f0a515c5351455 0x1f1a601c55f0aaa 0x2d5a602c55f0aaa 0xedc5f04b57895e)) (q (w 0x5c3f04be1875e 0xfd2603c93b0036 0x302e2498c0986fe 0x13ca606c30f06a1) (w 0x28f420a4c0f876a 0x30461b1835f0336 0x304e24f807b07e5 0x17ec2fa826b03c9)))) (q (q (q (w 0x302e03d8c0a982b 0x305e039849f07e5 0x30661f989b70951 0x306660c845107e5) (w 0x306e1f9803107d5 0x2d9260ec39307d5 0x3ac26e4b65865e 0x10a4213873c81d7)) (q (w 0x308602783ec983f 0x1ec1bf849307d9 0x308e286871a86ff 0x16f457c81ed0d39) (w 0xedc08d84f2984b 0x30a625f8360984f 0x2d2615c39307d9 0xb1a616c291012a))) (q (q (w 0x19d46124c2f89aa 0x9dc1954c258b5a 0xcae5cd834e84ef 0x16ea5cdc399173d) (w 0xe425cfc3690c9a 0x2e842ca4c31885e 0x30ce02683789743 0x30d6220843d0bbd)) (q (w 0xf4c4594ba19742 0x231261bc35706aa 0xc2c3914c39884a 0x17ac22c83c49877) (w 0x7161c081c48bd7 0x2461ec77d01f5 0x31060c18a7c987f 0x15f4621c4830b4d)))))) (q (q (q (q (q (w 0x5a413680a0988b 0x88419e426d82d6 0x15405143398672 0x10d4047405588be) (w 0x2c405b82430066 0xcf637484dc8067 0x1aaa623c6410d39 0x1d4c39a4c498ea6)) (q (w 0x31362a484d89897 0x2ef2627c6590e69 0x14c1e24c518c82 0x2626083898898a7) (w 0x1742574c05115d1 0x158c40c4c558cb6 0x31461858c5098af 0x13d262cc6b909d1))) (q (q (w 0x14d44f54c5b821a 0x317e23a859498bb 0xf12630c07706c1 0x319627a8c6388ae) (w 0x319e37c84bf09ee 0x31a619785631361 0x712635c5511329 0x1ec41bb41c58706)) (q (w 0x1c4c4d44c6d8ebe 0x1d343a584450cfa 0x2840b64c6f89ce 0x2af655e894a98e3) (w 0x31ce32e81bd0b9d 0x3462fa80d10bed 0x13da63ac5b10b9d 0x71426c4c77896e)))) (q (q (q (w 0x180c2d880d0838b 0x19ec3a34c798dee 0x31f611c8b8898f7 0x111c2264c7f8b7e) (w 0x113633d8397088f 0x1f1a5b9c5ad16e5 0x12dc26b47878f0e 0x320e1b585be9903)) (q (w 0x135a0b7c13d02dd 0x152439d4c858702 0x322608d8c76990f 0x133a645ca250995) (w 0x2e541a84c8d86d6 0x126c2d34b95861e 0x13fc28284c8991f 0x324e2d886e29923))) (q (q (w 0x2b5264ac30b1675 0x16c41e24c978dd2 0x326e18889629933 0xf525c1c52d1705) (w 0x22fa64ec35506ae 0x6242d14c9f93ee 0x328e2ad8c409943 0x38c1aa83590995)) (q (w 0x2642653c87f194b 0x126c2cf499181c6 0xd541ab8a6c9953 0x1d4c25085a49957) (w 0x32be29a8c9a995b 0x2e541a880a70111 0x60c18885970292 0x1446588430a6a))))) (q (q (q (q (w 0xec42fa400587f2 0xd641ab89f68113 0x52623285a0814f 0xf521fcc5790ce1) (w 0x35c265467180c6 0x232e0bc8a069087 0xc40974cb1903e 0xd5c3384cb389b2)) (q (w 0x2c6443f467186aa 0x6c0088352996b 0x32e622a816c996f 0x1bec27b4cbb8b4e) (w 0xd6c1aa8a22997b 0x330612481c2997f 0x2612661c38110c9 0xe0426e49858df6))) (q (q (w 0x307660d8c1c998b 0x1cf2663c6ed161d 0x307c0084cc98cca 0x307e1fa83f1089e) (w 0x13da665c48b0b4d 0x13d2666c4f508ae 0x61c4f24ccf8df2 0x28d628e8a3499a3)) (q (w 0x26b24abc30912ad 0x183c5214cd38a9a 0x334e3728cd299ab 0x137266bc6e5161d) (w 0x136a66cc4db085a 0xa0c1a74bdd97ba 0x15ec27388ba99b7 0x337e3858aa499bb)))) (q (q (q (w 0x338637b86090e0d 0x1362671c6031485 0x17427a4ce58a8e 0x14bc52a4ce789e2) (w 0x33ae1de84f299d3 0x12dc6734ced822e 0x12f400b4cef8df2 0x26dc27b84f308a2)) (q (w 0x14402d86f907e6 0x1be43aa870699e3 0x33d65c188da99e7 0x70a67bc6590b9d) (w 0xd5c5614cf98cd2 0x171c3834cfb86b6 0x171e2708c4d0da6 0x33f632c865f0721))) (q (q (w 0x173267fc0e312c1 0x2445284d018702 0x11d440088d30532 0x294603a846508ee) (w 0xae2681c0d70571 0x1bc46624d058612 0x2da63768b68998b 0x210c0974d07896e)) (q (w 0xfc2421c35506b2 0x1bac6274d098772 0x342e36c8738989f 0x343636786d919cd) (w 0x343e247837d07d9 0x1362688c6751325 0x34560788d138702 0x271e27c89c7002d))))))) (q (q (q (q (q (q (w 0x32da68bc189103d 0x19645fd4cb7802e 0x32de4668cb697f7 0x2322675c10b19d5) (w 0x343c4e348c980fe 0x271e03b810b076e 0x174a687c4bb1989 0x15f42d04d198b62)) (q (w 0x34762ba89d09a37 0x2b8268fc063025d 0x15e465b4ae18dd6 0x154466e4d218aea) (w 0x1cd266ec35906ae 0x109421484d70db2 0x1fc1f64d238dda 0x349e0c485869a4b))) (q (q (w 0x292a1a3c283068d 0x11e434f4a4b861e 0x3a41a94d298512 0x2a463858a909a57) (w 0x139a696c2850d3d 0x2612697c35906ae 0x33c42fd4d31897e 0x183c1da86f9182a)) (q (w 0x34ae0778d2a99e3 0xfaa699c5b119e1 0xebc24286150702 0x34de0cf85d09a6b) (w 0x234269cc6890d59 0x7ac3134d3b8306 0x34fe0c1834a9a7b 0x13cc03b845107d9)))) (q (q (q (w 0x1dc2054d418216 0x351603b812e9a87 0x26b26a3c3c509e1 0x3c44d64d498dda) (w 0x35361c08c809a97 0x32dc5578d4307e1 0x2264466884517c2 0x22dc29784cc9a87)) (q (w 0xab406a80d701d2 0x14546908353117e 0x350c25e84f517da 0x43437f835506b2) (w 0xc941684d439132 0x85c59781e91a9f 0xb5416c81c3030a 0x22fc2e88353055a))) (q (q (w 0xedc1da88d31002 0x1244249848f0852 0x1bfc08683f507e2 0x7e26a1cd431132) (w 0xd3c19282d10392 0x32c26a8c283030a 0xa0c6a888bf1312 0x20041a982ad097e)) (q (w 0x21c041807710c6 0x1bfc0868d4300c6 0x12f427a4cb19132 0x123c65b8d211a87) (w 0x20026a8c8990dfe 0x281c4698283093e 0x15fc40f867502fa 0x354e1ad83570bbe))))) (q (q (q (q (w 0x20044698185165d 0x13d26aacc0b0922 0x226437f84bd1aa6 0x1b3460f88da9aa7) (w 0xb4417c830b0db6 0x2c04192818506a2 0x302c2488d551002 0x178c0e48d53196e)) (q (w 0xb5416c887f10c6 0x1bfc1ad88cd06ae 0x354445f83b5118e 0x1fc1fa83f1089e) (w 0x302e6588899021a 0x22dc1a981c11969 0x12dc25f83bd0ba6 0x13d427986cb0dba))) (q (q (w 0x1bfc086835506b2 0x196467a43bd9132 0x173445b8cab11a6 0x13dc36586dd096e) (w 0xef46908457117e 0x22cc44c86ff021a 0x5c453e43bd9816 0x1bc426b4c1f9086)) (q (w 0x22fc60f88b71963 0x13d42a88d210a16 0x4341de8cb7097a 0x236a1dec8990dfe) (w 0x135c28e854d13d6 0x12dc57786f110fe 0x33d636e85cc996b 0x234c27a865b0d96)))) (q (q (q (w 0x22dc60f8cab0aa2 0x1bfc08683bd196a 0x307e60588b31132 0x20040348b191369) (w 0x22fc64e8843031a 0x22dc1aa8359183e 0x226408683bd196a 0x22cc3388c0b1166)) (q (w 0x33042e643bd9816 0x19c636586dd0ba6 0x207a421c49b07e9 0x22fa605c8bf0aba) (w 0x178c2a481ed1a76 0x16c439488c711b6 0x67c2e885d30c7e 0xd5c15c82bd0d76))) (q (q (w 0xc2428e86f106b6 0x1bc426e84d701ae 0xb644318ca5116e 0x1ca644c82d510fe) (w 0x236c60fc3090e55 0x136464f851d0a92 0x19c42e680ef0c7e 0x22dc37887290dba)) (q (w 0xb5416c887f194a 0x22ec44c835906ae 0x3a468743bd877a 0x142c22b8cb68e53) (w 0x32d426b84f709ea 0x226408686ff096e 0x234c67d88c6993f 0xef61de86050c2a)))))) (q (q (q (q (q (w 0x3d408684eb1175 0x207a652c35906ae 0x2f2c45f8989065e 0x13d446d88b71706) (w 0x1bfc36586eb0de2 0xb546534b839132 0x18fc3504bcb9132 0x327c45b4ca78e7a)) (q (w 0x302a5c1cb831796 0xd22605c18d030e 0x78c1688c9f864a 0x7cc2f188c70dfa) (w 0xae415e829f03de 0x3a407783530612 0x139c605812f01ae 0x327403180691002))) (q (q (w 0xd641ab83bd1166 0x21fc16c886306b6 0x22645c188bb05aa 0xef458c88b6877b) (w 0xb5443f835506b2 0xef644c8ca51132 0xb4258cc7531341 0xad43614b838dfe)) (q (w 0x21fc65f8862856b 0x2264605c2d505b2 0x16121dec3bd1186 0xc2c4404ca58a16) (w 0xb644314cab90c6 0x1bb426b4cb5997e 0xb5443f4cc18a92 0x343e0cf85be99f7)))) (q (q (q (w 0x22fa690c4070b09 0xd5c4fb8a891a2e 0x32ac43f4d1786b2 0x22641aa82d505b2) (w 0x354637f81fe9957 0x147445f85510b41 0x258c4fb84e71a2e 0xd5c37f88bb0e16)) (q (w 0x2f3268bc89906b2 0x178c1a488c7064a 0xae40f781f3053e 0xd5c06b8d2b057a) (w 0xb5443f830b06b6 0x22cc16c8863193a 0xef465588c30702 0x55c00241f39132))) (q (q (w 0x207c12b8327149e 0x61c1a58351117e 0x161858171031a 0xc2c68b81f3025d) (w 0x1461b846500c6 0x218c64e80691002 0x230c1c088b305b2 0xb5443f83bd1956)) (q (w 0x5d459140059132 0x22ec6a5887f02af 0x154466e84e7103e 0x1524376835906ae) (w 0xe0465a88c283e7 0x6242d08465186e 0xef444c8157103e 0x1446d81f30a92))))) (q (q (q (q (w 0x200616a889883e7 0x7ce40081f310fd 0x34ac65f8a5110c5 0x33642ca88c31166) (w 0x32dc0c1838706f6 0x13d42bf85510b02 0x22ec40f86ff096e 0xd641ab89f702ae)) (q (w 0x22fc37683bd1132 0x33ec00288db03e6 0x302c46140059132 0x226400288cf071a) (w 0x1cf2002c3bd108a 0x2f2c45b41f38a3a 0x1e440c84005800a 0x200612381c2877b))) (q (q (w 0x5c008801b0fb9 0xf04614481f91fa 0x22ee37d84f309ea 0xfd422c8053078d) (w 0x13541c948cf87d6 0x1bec1e143938076 0x100246dc5f70bf2 0x2f22528c42309fe)) (q (w 0xf40e14bc98df6 0x178c12e81ce9797 0x16c44ac4c0b8bbe 0x6140be87f692b3) (w 0x374072876e9853 0x29c62968a70986f 0x32762a184bd1a39 0x5a655c2f10279)))) (q (q (q (w 0x301a65ac483091e 0xae2603c93b0022 0x1bc46a648b99172 0x32fe6558168996f) (w 0xaf4151802b187d 0x13ca61fc4c50572 0x181c4ac4cdd821a 0x263e2a3898e92b3)) (q (w 0x258a67dc10d09ed 0x5d45894d178a3a 0x34ae188834a9a3b 0x16f2560c1df1581) (w 0x63405b4d4d8c7e 0x262c2744d538942 0x1bbc2a48d4a9317 0x355e0de8a1e9aab))) (q (q (w 0x1cf241fc2d5107d 0x16c45d84d5985f2 0x356e21083d29763 0x1d1a6aec5511549) (w 0xf0a6afc70b0ab6 0x27126b0c5f708b2 0x156c2c849c585f2 0x359636c84de9ac7)) (q (w 0x2c3a133c0d704cd 0x2c3e37685491a16 0x20ea685c4510b51 0x64c15b883f0612) (w 0x63e41f883b031e 0x2edc21e86b913ed 0x20ee37e8ac08327 0x1c9241fc4650b29))))))))) (q (q (q (q (q (q (q (q (w 0xc2415e4ac18a5a 0x35a618589e89acf 0x16c44c04d6b8c82 0x34c60808d309303) (w 0x1ad26b6c03d071d 0x169a6b7c65f092a 0x331a6b8c18d0942 0x18fc3554d73896e)) (q (w 0x4346664d758ce6 0x1f2e1ad87ca9aef 0x1f220cac35b0329 0xd6c2d747c986b6) (w 0x1560b1805486b7 0x26b20b1c42d0725 0x12dc66743938dd2 0x26b637a8d4a8b5f))) (q (q (w 0x3212068c6f701a1 0x109c6914ccf8de2 0x2fee3758bfa9a47 0x2942644c6ff1911) (w 0x181c4c04a518c5e 0x1fe62a287f89303 0x319a5cbc537172d 0x5e413b4c678026)) (q (w 0x2dae3768b6a84ef 0x2d52599c0f11665 0x1b3c59f4b558c5e 0x2ee61168bb8967f) (w 0x11325fcc40317f1 0x1b442fe444d8ad6 0x106c5eb45f98bf2 0x254e29b89528bfb)))) (q (q (q (w 0x1002226c4690899 0x288a28fc51f0a56 0xad42654a238b5a 0x1145c48a0b0e22) (w 0xf5420e82390046 0x16fc5b68b0507a6 0xad60c785ad0b76 0x31b25ebc1af0575)) (q (w 0xa5c35a4c6d831e 0x11941eb4d4b8cc2 0x35ee2168d6c9af3 0x16b46bec39d0bbd) (w 0x2f164938bc49aff 0x3606330831d0e75 0x3ca6c1c045039d 0x131a6c2c0130016))) (q (q (w 0x6ca533c53714ce 0x28545694d87845a 0x16ec11c8654942b 0x168a32ac6bd0b7e) (w 0x14142c84d0b9a16 0x97434f45058a02 0x1ae463d4d8984aa 0x1a7c1198b5498f7)) (q (w 0xc3c3924d8b8d36 0x13c02984f29b1b 0xf142bc84f49b1f 0x4c37f8aaf0226) (w 0x15ec08888ba9b23 0x26a26c9c019001a 0x16fc2de84210c8a 0xed45564d95831e))))) (q (q (q (q (w 0x1cc6154d978df6 0x15943a34c2b8016 0x62c0b44d998e22 0x36763e083aa9b37) (w 0x63c2b2856b1351 0x125c24580109b3f 0x93433387349b43 0x1b2436e84de9b47)) (q (w 0x165420d85929b4b 0x1be43a789789b4f 0x298e0c78a6292f3 0x22f255cc18f1571) (w 0x63c50648bd831e 0x2c960c78b24941b 0x223afc18f0ebd 0x63c3b14009831e))) (q (q (w 0x282e0c78a0a8ec7 0x1d923b7c18f0edd 0x63c3b54765831e 0x1e7e0c7879e8ed7) (w 0x1e723d0c18f0f41 0x63c3b4479d831e 0x8560c782148ed3 0x2fba594c18f1651)) (q (w 0x63c4d44bef831e 0x2f9e0c78be69353 0x2e421bac18f06e9 0x63c6374b91831e) (w 0x30fe0c78c3e98df 0x30da45cc18f1171 0x19fc499418f831e 0x18145d84c378cf6)))) (q (q (q (w 0xcbc0be834a9763 0x1dac3ca81ce9b53 0x178a6d5c0bd1732 0x9fc4d44dad8742) (w 0x3e42744daf971e 0x76c30385f69b63 0x69c4354db38b62 0x1a443574db5920e)) (q (w 0x92411f86ae9b6f 0x1d7e3af87729b73 0x1dce3ce8791039d 0x1a7a6ddc56b0e99) (w 0x5c3fa4dbd88ea 0x36fe48d801b0022 0x293a6e0c76f0801 0x44c27a4dc38306))) (q (q (w 0xaea6e2c4bf0dfe 0x145c09e4dc7834e 0x363c09740d381a6 0x4346a84dc98216) (w 0x1d1c21f869a9aa3 0xe5c2734dcb8cf6 0x1d8c4cb4dcd8ad6 0x85c110831e932f)) (q (w 0x37460d682b69b9f 0x2a3a6e9c2590759 0x16826eac53b01c6 0x37026ebc4330852) (w 0x14b44df4dd986ce 0xe0c07784d89bb7 0x136401683ec9bbb 0x35b42e74ddf8706)))))) (q (q (q (q (q (w 0x18ec31b84090b9a 0x36ce37e8db29bc3 0x1cda680c6051a01 0x378e31b863d0dda) (w 0x2cda6f2c5d1124d 0x1a40fd4b378dfa 0x37a60d381fa9bcf 0x37ae2fb805f0be9)) (q (w 0x1cda6f6c63b0c72 0x37be31b863d0dde 0x36f26f1cde31285 0x1bc42e64df18cea) (w 0x37ce31d86370702 0x7ec1ec819f1569 0x165a6fac63b0c6e 0x19244d44df78302))) (q (q (w 0x37ee08688aa9bf3 0x1b8a6fec99d0571 0x18ec31e84b70dfe 0x380637a82a71bff) (w 0x3672701c08f0161 0xe545404d9d8ede 0xec1c74a8185a2 0x381e0d388909c0b)) (q (w 0x23ac5e280691bd1 0x103c204860b0c02 0x2f2c2e64de98826 0x18dc10e8bcb8b9e) (w 0x1640b74e098c76 0x2622705c01300ba 0x184414e4e0d896e 0x383e111821d0c16)))) (q (q (q (w 0x340a708c175140d 0xf0c2738cd10d82 0x16842a8857b121a 0x1c94197851d1062) (w 0x2244185818d0692 0xa6c2508271081e 0x1c2c111821d053a 0x250c16782d5072a)) (q (w 0x18dc25086ab0ea6 0x79410e829b053a 0x18ec2fb82231bda 0x1bf44554d038c72) (w 0x17d2681cd031c27 0x384e31c863b1c26 0xcde02e8059066d 0x3792681cd031c25))) (q (q (w 0x379631b836506d6 0x385601d80c706bd 0x38242e886f11c09 0xb5444881a7124e) (w 0x28244188187025e 0x7d4031819f021a 0x18dc20483b503f2 0x340c48d887504e2)) (q (w 0x384c111821d0536 0x22ac37e85f70392 0x5aa702c6390c76 0xfd46688e150596) (w 0x385e0418105030e 0x385a70cc2f906a1 0xa7414d849f10ae 0x20c270bc223043a))))) (q (q (q (q (w 0x160c1e18e171412 0x1bf42fb8ded1c0a 0x104c20786391156 0x340c48d82710c76) (w 0x37bc4a14d039c26 0x234417c83111122 0x35c26f6c27106a2 0x5d448d88310af6)) (q (w 0x1a9c14d8ded0306 0x88c10e829d1a06 0x37be16a88909bdb 0x21d40fd8e05834e) (w 0xc2c6f14e13924e 0x15bc4cb4de385f2 0x1b0415184e709d6 0xb544488de3056e))) (q (q (w 0x10fc6e04de3919a 0xf4c05e841b09fe 0x132c26384e709d6 0x233431684ad06d6) (w 0xb547038de29c2f 0x384c0338e1711fa 0x103c1ca83c30082 0x249c475887504e2)) (q (w 0x38140fa4de3921a 0x37b46f185ff0392 0x9c431d86390dfa 0x249c70786a710ea) (w 0x87414e8d030c02 0x14e43e34d038446 0x22aa6f1c7650a4e 0x1bb439a4d039a06)))) (q (q (q (w 0x173a6f6c6370c7a 0x89c1118927036a 0x2cda0dac63b0c6e 0xd2259bc63b0c72) (w 0xc244484e058612 0x384e25b8cc09c1f 0x152437684b715a9 0x22ac1048b369c2f)) (q (w 0x166439b4b379a06 0x253c17c89430e7a 0x9c431b863d0692 0xc2c44845998aa2) (w 0xb644554d039286 0x249c37981b49c37 0x8d411d85bc836b 0x387e4aa894a9c3b))) (q (q (w 0x2832710c08307e5 0x20c2711c2a10546 0x339c6a34e25865e 0x249c5778e069a8f) (w 0xd946f285d111fa 0x18dc0fd83d5033e 0x174458289269c0f 0x389e31b819f03de)) (q (w 0xb54448830b0579 0x1bc42e74e299156 0xec493838f1c57 0x67c0f78e27160a) (w 0x18c09780d71c52 0x18ec31b84091c0e 0x23ac59b893104e2 0x15ec712894e9c0f))))))) (q (q (q (q (q (q (w 0xe542798e258aa2 0x381e6fd818d1c0e 0x224418581a5056d 0x12d416a8b99132e) (w 0x139c45586c10d7a 0x1c2c54488cd09da 0x326a713cb371262 0x38a62d08c9b8a3a)) (q (w 0xa742508e270aa2 0x1c2c5448831030e 0x88c10e829b10ea 0x24c4703890d073a) (w 0x1d4c4a188eb166e 0x18e431b84a10d56 0x87414d829d1236 0x389e70d88750446))) (q (q (w 0x26242a885f11061 0x17c625b86ff1aa2 0x304c5578c1706b9 0xcec1684c1387d6) (w 0x44c6e282ad0af6 0x38b637f82270446 0x28c50381710161 0x9c420782231062)) (q (w 0x28c08c8cd08147 0x12841ef803b006e 0x88c10e829d0536 0x28c41db87af1156) (w 0x304c1db8e2d0f5e 0x128471388ab10ae 0x88c10e829d0536 0xfca051ce1b1236)))) (q (q (q (w 0x103c005807b078e 0x20c1f7407b966e 0x103c1e38e2087bf 0x24470143ef966e) (w 0x62c03d83ef00e6 0x28c4868a891062 0x1d4c4a1870b1c4e 0x18e448d84a10d56)) (q (w 0xa7414d86370812 0x1ee70d8223043a 0x27dc58284b51419 0x22aa051c8cd0c5a) (w 0x1cc0488061022a 0x2be4340879c87df 0x1ebc05d8a0d0eca 0x28c1ca83ef074e))) (q (q (w 0x16b42df81a30352 0x18b46f98383124e 0x88c10e829b119a 0x2824418855b175a) (w 0x386c59b893110ea 0x28e1b2827100f6 0x1ec0518ca311f9 0xa6c24f83de8147)) (q (w 0x386c111821d053a 0x5ba051c90d0146 0x4c0488955064a 0xe541e3805d13ee) (w 0x156c50488310146 0x103c113890d0b06 0x87414d82710826 0x162459b8e1b0446))))) (q (q (q (q (w 0x29a45c140a380f6 0x5be1a7832511a2 0xf7e08c827102e2 0x464138818302dd) (w 0x28e051807b1156 0x20c21f7c3951c41 0x1ec1388a090146 0x160e1b58a228147)) (q (w 0x5be1388dfb02dd 0xadc42bc1a7124d 0x1b3415388911c12 0xc941a08b83053e) (w 0xb547074a3190ea 0x37ec0b78a310692 0x5be4558e1b04e2 0x2244518c1a503f5))) (q (q (w 0x23344cb82d500ce 0x1af425a8b991156 0x156c1ce894b09da 0x23ac504816f121a) (w 0x24c4138807b0146 0x1ee70d8875166e 0x1b2051c39d1579 0x1494390416f8ebe)) (q (w 0x41c279475f8e1a 0xb5439b8d0294d3 0x18dc31e84f50d96 0x246a55ec2f90dfe) (w 0x1a9c5678c138306 0x88c10e829d0d52 0x9c41a7817100f6 0xb4436685989947)))) (q (q (q (w 0x282448d810d157a 0xd2465188310676 0x22ac37f8271044e 0x88c10e829d0d4e) (w 0xc2c571459980f6 0x2af631b863d05f2 0x2b8e27b8c53025d 0x2af415c80d713ca)) (q (w 0x1b3437082a71122 0x4641ef82d1053e 0x1664192832f1062 0x87414d829d0d4e) (w 0x2cdc03d840f0446 0x1ec10488ab0dfe 0x16661928e0487bf 0x314e16a889104e2))) (q (q (w 0xc24651c32f0691 0x4146f9c8311a07 0x314c1684dfb84e2 0x314e16a88911bf6) (w 0x14742a489631285 0xd440b88c130b52 0x3744cb4dfb84e2 0x131c264804b0052)) (q (w 0x154428e895109ce 0x23342568d710b52 0xa6c19786a90d4e 0x88c10e807b0412) (w 0x23f460983df121a 0xd241a881711bf6 0x1aa462986c5157a 0xb5444882710d4e)))))) (q (q (q (q (q (w 0x82414e46a980f6 0x1ec111821d0d52 0x1bb418f873c8d53 0x1aa44554c138a92) (w 0x1d1405e873e8d53 0x7bc03285e50eca 0x23ac1b2839d07aa 0x249c3ce86150baa)) (q (w 0x69c0d08329065a 0xae41a4819f034a 0xa9c4488abd056e 0x21d414e86a71156) (w 0x18dc3168223043a 0x1ec13888cd0c76 0xf7c4868b371262 0x82435486cd053e))) (q (q (w 0x8040f4407b80f6 0x17c64441ef80a2 0x173a100c1e903ce 0x18ec31b820303fa) (w 0xb2c0b6420980f6 0x7a40f3818b00ae 0x3d42a8891b0536 0x139c4fb82091062)) (q (w 0x1af43788a8915ce 0x2c1c2f189270d6e 0x724111821d073a 0x2cdc49888eb00f6) (w 0x13c4712894287bf 0x7643d783c51c2e 0x12dc20786ff1b22 0x88c59b807b0402)))) (q (q (q (w 0x7661ef890d1156 0x2872354c6f10411 0x1d6428e87450dda 0x61435585970b2a) (w 0xa6440784a508ee 0x249c57c86751276 0x18e431e82030d52 0x9c431b840f0812)) (q (w 0x246c380807b0392 0x2cdc49888eb03b2 0x88c1ef890d0402 0x37ba0ecc07b166e) (w 0xd941c089271446 0x127c0f381ef07da 0x17c10e829d0536 0x1ec11181d903d2))) (q (q (w 0x80659b893110ea 0xd321efc7a10fdd 0x1d1455c8b8905fe 0x165411c84ff0846) (w 0x11942df85bb0b2e 0x6141f883f306ca 0x88c0f78271119a 0xe5433f85ad03b2)) (q (w 0x24ec14c880f160a 0x7241018af90cea 0x24c4354892700f6 0x246a1a6c201166e) (w 0xe5449d834d1642 0x249c57c8b050cea 0x7240ec82010d52 0x24c4111807b03de))))) (q (q (q (q (w 0x30ac0f441d9966e 0x2c141ca8b210536 0x24c4204821d0b66 0x2cdc03d81ef0392) (w 0x80624d81d90446 0x6d426580e31121 0x17c2f181e90d7a 0x210c1f98365072a)) (q (w 0x126c10089270c2a 0x88c03d81ef0392 0x76447e8b371262 0xd3602f83c48403) (w 0x7f610181fd0ba1 0xcc2e886a70b51 0x12840cf818d025e 0x7f443a829b03ea))) (q (q (w 0x2c02d8057071e 0x9c431b8409043a 0x2cdc03d81ef0392 0x250a0f7c1d90446) (w 0x6d437588911522 0x7bc0f482030412 0x2cdc03d8223124e 0x7be10081d911fa)) (q (w 0x381c2508c491285 0x386c43a829b0c4e 0x7bc2d98b07121a 0x18e410e820111d6) (w 0x2cdc49886370446 0x7be380807b0392 0x15443ab8abf098d 0x7f455286eb06ca)))) (q (q (q (w 0x1adc35e84650412 0x2be42f0869f124e 0x7bc49d829d0cea 0x9c431b8223043a) (w 0x24c4380807b0392 0x7be0ec88fd166e 0x87410186150539 0x246a0fec07b0446)) (q (w 0xbd44a141ef83de 0x175437986eb1122 0x7d4005819f071e 0x88c101887503d2) (w 0x9c431d86370812 0x2cdc0f7807b0392 0xada100c1d911fa 0x29c435d8de5033e))) (q (q (w 0x250c296830b0e4a 0x378437986eb1122 0x76447e88eb0402 0xe94509420183de) (w 0x1adc3868c6d0bc6 0x1cac01480dd0842 0xc2c5478a710e4a 0x1ec0e488cd0c5a)) (q (w 0xf242d98b371262 0x76447e852d0402 0x28042e7420383de 0x18dc0da86f310ea) (w 0x1ec0e482710c76 0x82470441b58b66 0x224410189430dd6 0x6d610081fd036a)))))))) (q (q (q (q (q (q (q (w 0x2e240fec6791351 0x164a100c8cd0c5a 0xb943d0851f0e8a 0x60c1a8834f04be) (w 0x386c43a81f50346 0x23f413888cd0c5a 0x2c1457c844503b2 0x24c40da892703de)) (q (w 0x6d603d81c9166e 0x88c70d82db03cd 0x6d449f8b3700f6 0x6d616d88aa80f7) (w 0xaf20ecc25b1351 0xe745b641e7833e 0x191432189a883df 0x82617c83488407))) (q (q (w 0xd22111c0590789 0xdac26542f5850a 0x10260cf85d4874b 0x1d1a252c0390385) (w 0x1c2c2c585211572 0x1fbe15082b68d53 0x24fe2af867f0e8d 0xdac500c52517e1)) (q (w 0x12cc2b284e6943b 0x1da43f14abd873a 0x8cc3298b81157f 0x258c39183510846) (w 0x2cde5dd870b0c5a 0x2f9a615ca0d0bc5 0x9ec0fd4c498ed6 0x2e342404c538346)))) (q (q (q (w 0x110421f8746971b 0x6a41b985be9b23 0x7341d38b049bc3 0x1bb46ff890c9bcb) (w 0x23f44a588ab053e 0x140c5ad85010d86 0xca45ec45018b26 0x10f463d84e69bdf)) (q (w 0x10fc33d869e887b 0x37ee24e85a098f7 0x37fe38684ff0e41 0x1c3e38783030e45) (w 0x14c44d44e079352 0x37b62a48dec8a63 0x1cea707c67d0f39 0x26a2712c51d05f2))) (q (q (w 0xa041a44e27845e 0x38c6119869a9c5f 0x165a719c4191351 0x1bac2ea4e358a56) (w 0x1a6a71bc63b0c6e 0x1c8632387210836 0x38e621f844307a5 0x38ee19683290f3d)) (q (w 0x22aa71ecac90da9 0x12b45334e3f85aa 0x72446d89309c83 0x249c3158a370b06) (w 0x6d431d840f0c72 0x236e475869310ea 0x249c09786eb1619 0x7240fc8a7500c6))))) (q (q (q (q (w 0xa1431d863d05a2 0xc7c0f94b0d855a 0x18f410e80d712c2 0x28320f9c637044e) (w 0x7ec0fc81a50342 0x23f2721c8cd0c5a 0x18c09780e903e6 0x1b1437e89311c86)) (q (w 0xa1444880bb161a 0xc244f0892683e7 0x35c01c803b1c6e 0x7ec71b88569c8b) (w 0x4bc031802f0062 0xa140f987af1c8a 0x7ce16c88751122 0x37a41eb839d1261))) (q (q (w 0x23ac407828300d2 0x1ac4232849b0942 0x18dc31c87530d5a 0x4f40b3485780f6) (w 0x1bf40f185ff00b2 0x18ec20982270c72 0x38fc079413d8026 0x89c31e821d1826)) (q (w 0x250c48d8e3f0c6e 0x203c23c88ea843b 0x874097806f00ee 0x4f449886750d3e) (w 0x20c40f980130016 0xa14192832f0652 0x22444a188571276 0xb6443a891b1c7e)))) (q (q (q (w 0x215c49d82851c0a 0x38fc44882d910ea 0xad209ec9431236 0xdac6be8b070bba) (w 0x12b449885ad1b9a 0x23f4306892711d6 0x37b443a86170936 0x1d4c42b86ad0d62)) (q (w 0x233431b862d0c72 0x250c71f889100f6 0x4141428df283e7 0x224416c813d10ea) (w 0x246c0f9893b1c7e 0x87637e85fe827b 0x20c44078289140d 0xad60b88189031a))) (q (q (w 0x24ec15a813d1155 0x2c3209ec91b03e6 0x43437f8e2d0596 0x236a0f9c2d910ea) (w 0x1fc01780311c6e 0x385c72288fd025e 0xb2e43a82850f5e 0x20c42bd8e0b19b9)) (q (w 0x104c1138325065e 0xa140f982cb1c0a 0x38fc44882d910ea 0x37d20f9c2b5021a) (w 0x37a403486270dd6 0x23ac0da88750506 0x126c250880f05b2 0x1d4c35686b108ca)))))) (q (q (q (q (q (w 0x18dc31c81f31276 0x22ac71f889100f6 0x246c4a1813d121a 0x19ec2948400827b) (w 0xca46cf87a10e8e 0x23343168349065a 0xca46cf41f38e16 0x9e434b87470e92)) (q (w 0x23343168a4b03e6 0x1c2c39189630846 0x89e6ea88fc83e7 0x1bf416842b581d2) (w 0x390c0e489310597 0xd24192832903f2 0x189c0e4821c8827 0xd0c59b85b31516))) (q (q (w 0x1abc2d08551129e 0x203c66884a10786 0x4bc03184130506 0x1ebc05d82ad056a) (w 0x18ec31b840f0c72 0xc2c4b1851d00f6 0x20c40c4810509c6 0x6d471f8891162a)) (q (w 0x22f210ec8751276 0x18b415ac2bd0342 0xd241968141119a 0x4ba31ec04106a2) (w 0x22f440780d700de 0x18f413d8b810506 0x2334316821d0082 0x41418589630e16)))) (q (q (q (w 0x224458a88310312 0x87616c88751c7e 0x32ca31ec03109b1 0x8746ea88fd01de) (w 0x41418589630a3a 0x224458a88310312 0x224418581f31c7e 0x7ce48d8e3f027a)) (q (w 0x7cc48685f1044d 0x38fc448830b0e16 0xd2a09ec13d1236 0x4f445541f38282) (w 0x8762228400827b 0x1792113c797039d 0x8b415b45f18392 0x16540c2880e8f5f))) (q (q (w 0x215e09e8465093e 0x119446dc1830b29 0x164c71283509237 0x4f40c1813d0c6e) (w 0x277c33d8530961b 0xc2c6af89630a42 0xcb458689430e16 0x1a4c142875d1c0a)) (q (w 0x22442c488cd0c5a 0x156c0da8bad1c7e 0x5ba290c875027a 0xaf40fd82a30052) (w 0x6141a08343056e 0x2e420b7c13d119a 0x5bc184835104f6 0x37941e48bad065a))))) (q (q (q (q (w 0x288c0d38b9d0842 0x182c4988615124e 0x1ec2ad88570d5e 0x4f449d86370c72) (w 0xadc183820082df 0x273c3a68b49129a 0x2e74210816f12aa 0x24c449381a71446)) (q (w 0x215c357860b0c2a 0x2eb403d86370c72 0x5be49d813d0ab6 0x298a100c1830279) (w 0x26a438884b31296 0x119c184835104f6 0xcb410085951b4e 0x156c5d688cd0c5a))) (q (q (w 0x1c740b788eb027a 0x38fc44888750a42 0x69c1e685be8a63 0x18040e489271516) (w 0x24c437e85f50bfe 0x27dc4a586b7072a 0x18ec31c89550e96 0x23ac298813d0ab6)) (q (w 0x38fc448871d02de 0x5be290893b10ea 0x156c0b78dc31285 0xa0c468416f827a) (w 0x5c40c3880f0a43 0x6d40b782e28a63 0x1adc2f0416f9c7e 0x215e33a8aa50c77)))) (q (q (q (w 0x5ba586c4411351 0x1bac704416f9c36 0x96c12f85e0966f 0x32ce100834a9827) (w 0x1f2436185050801 0x19d433d87430846 0x11d46de85910d42 0x35c0d389e511d6)) (q (w 0x233431682b9056e 0x1944754505827a 0x249c0d28bb10eca 0x7244988a7503ea) (w 0xa8c1688aa50826 0x1e74282829f0d76 0x233431686390f42 0x5bc48686ff021a))) (q (q (w 0x6144078171064a 0x4f45d6828506a2 0x104e19682d51122 0x7d4282c29f17bd) (w 0x6842094743856e 0x1bfc08682850e86 0x2244192816f121a 0xb6443a441385aa)) (q (w 0x1d62209c93b0826 0x18dc31c86ad166e 0x4f42c481b500f6 0x2e0c3708ae280f7) (w 0x1bfc086840f0392 0x35c68f41b581ae 0x119c2918400881f 0xd0c2c985951b4e))))))) (q (q (q (q (q (q (w 0x23340da840f03f2 0xc940b7890d021a 0x1e846d488310a62 0xb54448813d175a) (w 0x6d6475862d065a 0x22f435f81cd1b59 0x24c447581b50572 0x249c03d86010c2a)) (q (w 0x233431681a70342 0x21d416a88910826 0x14044a1407b865a 0x298c354840108fe) (w 0x16546d387a10f9a 0x9ec5f38bb70b26 0x1aec35f83430506 0xcb403d82b70e86))) (q (q (w 0x434466862d175a 0xc940b7890d0dfe 0x224409e84130d26 0x32cc16c887505aa) (w 0x7b415b407b9156 0x23f41008a7c836b 0x28ca100c13d1c02 0x804455440f8a3a)) (q (w 0x806448816f121a 0x1ee100830900f5 0x2242100c2f91a7d 0x61466d44139c7e) (w 0x255c3608a4088ff 0x4f609e84130a03 0x24342a88d511155 0x5a203dc07b02de)))) (q (q (q (w 0x1ec47e416f80b2 0x1bac2e7407b827a 0x104e0728764827b 0xd22298c4450d3d) (w 0x7e2316c34f0286 0x18de1d58047009a 0x18e61a8830d1c75 0x1a742fe86451b3d)) (q (w 0xca419687450d3e 0x6a40fd46a996a2 0x19f42db41a98042 0x30c3888d990d86) (w 0x1f043b187ab0f2e 0x12c1aa86370f76 0x16dc21e85308b6f 0xd22298c4e716a2))) (q (q (w 0x131a2dbc34f027e 0x1b0a31bc371175e 0x84e31a82130f36 0xd3a356c445130d) (w 0x110c35646398c72 0x1d0e31982128d5b 0x1c8a3cdc52517c9 0xdc4263480f8c9e)) (q (w 0xb9e17387a69063 0x7dc0fd82550321 0x224602681f690eb 0x22ae0d9820f0f4d) (w 0x233639e87090e8d 0x6cc0fc820d0321 0x1d220d9c8751b0e 0x8360fb87130bba))))) (q (q (q (q (w 0x1dac3c787890365 0x361c0fc48eb8ec6 0x18d461d48fd83ee 0x2f9c31c490d8c5e) (w 0x359a498cbad124f 0x17743a6493b834e 0x28ce1d189a89287 0x15ac3858e410801)) (q (w 0x6b415e4b378aca 0x140c10e4baf860e 0x1dac71d874b0e9a 0xd246298e3a843b) (w 0x24c40bf814300da 0x10043e1877717ce 0x203a0a1cbad000a 0x1d4c4cd480f861e))) (q (q (w 0x14c6142853097bf 0x6244588bdf1159 0x16cc16a8a65103a 0x347e16a88a29967) (w 0x36ec19785311966 0x14740a184450746 0x12b4273804b083e 0x32ce1b5837312a2)) (q (w 0x1ef40618bc10755 0x111420087c70ede 0x2f0602589870e16 0x206c449818917bd) (w 0xe8c6dd832f0a62 0x298444b8143088a 0x149c5e08cb31112 0x132420f851d000a)))) (q (q (q (w 0x16cc4a884e70096 0x12b4265836b06e6 0x182c24d83ea8287 0x30c00482128a63) (w 0x50c31a86330d86 0x12c265800506e6 0x50e4a884ad09ce 0x36641d585db0d85)) (q (w 0x1b2109c3fd0a06 0xe8c49881b302fe 0x1e2c3bb82131426 0x1edc3da878d0f72) (w 0x31b41bb80c30f62 0x139c025841f000a 0x196430a86b480db 0x1dde3cb81b28bb7))) (q (q (w 0xf341ce84010f16 0x1e143bb478d872e 0xe74361835b0f92 0x265c03680c3079a) (w 0x139c02580051512 0x140c3c6806c86b7 0x12c20f800506b6 0x1b6256895109ce)) (q (w 0x1e640c882131465 0x1efc10a878f0f3a 0x9545d6827b17ce 0x9401581fb03ee) (w 0x14036800306da 0x12b4273804b083e 0xe5c6e0406d92a2 0x1b4265421386da)))))) (q (q (q (q (q (w 0x1b60a184ad0992 0x1b20a1c28516a1 0x1dbc10e406d9756 0xe8c0e589a8843b) (w 0xef61de879c86b7 0x140e19286df05a1 0x12b4264852f00d9 0x1dde0f185fa80db)) (q (w 0x1cec5d4863f17a5 0x1e360708de28f0b 0x3840a08b13132d 0x1e6605e800505f2) (w 0x1ede4cb832f0b6d 0x1d4c45682850352 0xb5445187990f0a 0x131428e80d7000a))) (q (q (w 0x12b4273804b017a 0x229a0d4c06d12a2 0x1d1c55286730bea 0x1b5c38488ad0b92) (w 0x268439d8ba90d9e 0x7ea2e4c6ef0e72 0x1edc3c2c021004e 0x17243a988ad050a)) (q (w 0xb544518799114a 0x2f428e80d7000a 0x12b4273804b072a 0x6a60d4806d12a2) (w 0x14ec2e4c2d51161 0xcbc4a141a98352 0x1db43c880fb10ea 0x9cc13d8be70f3a)))) (q (q (q (w 0x84013878503ee 0x1b0a013c04b017a 0x1fda3b6c6350c66 0x21d23ccc189031a) (w 0xacc0d447b78f1e 0x1ee60ba89308353 0x1dac1598743132e 0x14273804b0012)) (q (w 0x6a42638029017a 0xacc0368951095a 0x18bc51d89408013 0x68418382bc8353) (w 0x7ec19f89ce8e87 0x9401582bb057a 0x87415189568f93 0x132c20f87430f92))) (q (q (w 0x265c3b587b8843b 0x2f40258005004e 0x24036888f175a 0x264a884ad09ce) (w 0x872013c71316e1 0x2544273804b000a 0x38c25684c91756 0xdac47540098012)) (q (w 0x19f43a6421d8052 0x1f2604880608f73 0x29f40708177132d 0x139c02580bd000a) (w 0x240368951095a 0x1c4c172874a80db 0x12b4520806c8e27 0x1f0c3e540098012))))) (q (q (q (q (w 0x1f2e3e586c280db 0x23ae13e82750f39 0x1742498c4230cad 0x1fba4a1c6590c2a) (w 0xf3410e47ef8606 0xa845f3421d873a 0xbe40f38aea9467 0x196458c875316a3)) (q (w 0x19645a889a096e3 0xd9c1cf821296a3 0x224602388908427 0x13ac024804303ed) (w 0x28cc1a448919122 0x1f0c71d830912ae 0x24e45b889409467 0x107c5198919124a))) (q (q (w 0x132c3a1851d06ca 0x1425680e30992 0x242b585650ab6 0x10045d3883096e3) (w 0x224407280dd0ede 0x2dc40d3893b1726 0x1425685650ad6 0x107c51948318012)) (q (w 0x13242658c910e86 0x28ce1428c7b0286 0x284c20c84210d41 0x2e9e17c8c9e96e3) (w 0x20062ea80351001 0x28ca5d4c3070691 0x2400284ad01c6 0x1941eb48319062)))) (q (q (q (w 0x2f066ac82b89467 0x20c2659c2a30edd 0x3ec2754831953e 0xe7c03283d4953f) (w 0x2b9c1e681b29b0f 0x1dbc06181b389d6 0x83443a43cd86ee 0x2a7c00287c30f2a)) (q (w 0x143d5877b0ade 0xac01287a705ce 0x1e543d883cd0006 0x1f0c3d484010f12) (w 0x132c20f8c91000a 0x21d2106c4ad0992 0x1df401580250f26 0x177c06180fb132e))) (q (q (w 0x110c224856d09d6 0x132c35f8005041a 0x1e24455420d895a 0x110c21f8a3285cf) (w 0xb9c3da87c306ee 0x83400380011122 0x13242658c91083e 0x22003c005095a)) (q (w 0x1c004420d8ab6 0xb5445440079062 0x1c41882e7911e 0x1c5c0cb8a28800f) (w 0x1cec39a8aeb1b9e 0x1ec445896d0dd6 0x1df60bf8350879b 0x30023c9c2d51149)))))))))) (q (w 0x16940e084950912 0x313c0c48aeb0e2a 0xb54456881d0cb2 0x347c03d83650a3a) (w 0xd9428e83cd0f26 0x79b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,3689740674642158624788),(4,51682885673001),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(19,6308716575),(25,66800826099900788803485832),(42,122607224676495),(54,262474119626695511910847709250),(61,235),(68,74357719601440902302261449),(81,463922444504735782),(83,6510272579),(104,9187550532977523703905),(105,14161494171),(117,9002970490152766840979),(127,824257697989820468),(145,8302025743298779676831),(158,9335115478367811158180),(161,7584178217),(164,1013431976714305617),(171,434207),(177,125359158239381),(183,67102725513416617487417479),(199,15089819494550180372486),(200,1324114368627269638),(201,436896998047211552),(202,218259904036963),(212,16912310364),(216,10773348923201055662084),(217,3278607010605679977922273799140485070917255172),(218,2213848007116476194855),(225,810742502202318980),(226,66498779297098099254927508),(227,1026919682362613892),(231,1324083581899038726),(232,1842004136921817106),(236,2150158270771006118244577152696359),(242,819750800968704134),(243,90713736257556),(244,1035923583082487942),(247,508963389520404553),(249,51131451932693),(254,18777597050402363529304283675741339692),(255,1108007568553975958),(256,12684369982),(257,2292182188181463838263381710028846),(260,12684083248),(262,53332153114665),(265,2150158273491421285300415744196626),(266,1769972931565568044),(270,118432388216733509424960024063260781330438),(273,1035941177416278159),(275,1841997539046645766),(294,633901773896676373164203933900),(307,120960573808661),(310,549707643026093256057979797638),(315,3154370577),(338,11953940565911115702276),(344,62871669684270893737582734),(346,262463237818372264576912883718),(357,8523251546600273920150),(371,876596),(377,9076897086833086128283),(378,62126568210473),(400,16912982196),(401,67077793366063),(405,463926291117498400),(411,67102725612504056029503623),(412,12819284126),(414,1121513419298078868),(419,279256164997529617),(422,1035941177416278183),(425,80273342496835),(429,144296839210555928168030771995941166981159),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(442,25390246441303524251942918),(443,11953940561512800755716),(444,12027664488512367419398),(447,923348437818286213),(455,954875284611965060),(456,1026932878649892996),(457,1121517267924459668),(466,454910297112125460),(468,12027736550504854511622),(469,12027736546106405347334),(470,13503521126143398363182),(478,32040297616812779986280454),(481,963883583378350214),(482,1035941177416278150),(483,1035945575865442438),(486,2854839788056282173718128846468982673596907550),(495,1652879341253935148),(503,1044949476249313351),(508,8302025743298712887456),(512,15053020595190753755202),(514,923326993851793540),(516,9003074083391570214949),(517,932334193106534532),(519,14831853662),(520,986377388634980484),(521,119989023840511190087385094),(522,119860593524899),(542,508958440778506319),(547,4058707082415199346758),(549,7933005284632488460420),(550,62128246087753),(568,508960089911697440),(575,53330475032593),(594,810742502202318997),(620,120960574849172),(624,9445872506202152935572),(633,122060220711062),(636,1013428127551529110),(640,6510256181),(641,9076820501996967739455),(642,9076653868809680478247),(655,123314344747336099095494722),(656,29139809861649),(664,8892371098750475092164),(705,3800484189480675614761),(716,12818227248),(727,1121518367436087446),(730,4501496501875354673202),(731,4161142805),(739,42540427931314924294277170498675302548),(740,16912916604),(744,1062977070777794724),(747,1071984270166614182),(749,77380587593330982452273328),(757,1076488417469587590),(760,91816603738182),(764,1071984270166769830),(766,55531042119757),(790,6241632304),(795,454917444139106381),(796,222108462743584),(797,67627347927078),(798,990909025943101573),(808,13429788193594314358860),(809,13429734148748914294828),(810,110016824881920224040419396),(811,13429788191944442740780),(822,1080994217999302828),(823,1135039063399170220),(824,70126147096801536703266948),(833,9335097462319832735908),(838,131957436235982),(839,131957436039342),(840,131407076245678),(852,279804977760714445419933327408),(854,8389255239),(874,67077793439806),(903,68726724976693),(905,6308732987),(908,74357940935341591244529847),(909,138555311210682),(912,563017031214809165),(915,68726725247036),(916,125908377215123),(918,454896551270432809),(925,1153060608667254972),(927,463922444504735766),(929,29140078370836),(943,68726725238869),(944,53332153114677),(945,1769950938648330244),(946,1787965337157812228),(947,68727664771125),(948,1751958533056086060),(949,1823994134176776196),(950,7181320242),(951,1842008532686258180),(952,7748447747163028619411),(953,32038674249289998237229062),(955,74357498236005667501957255),(956,74357940935341590908985522),(958,4026925073),(959,139104663568468),(960,3350807),(962,26391030702085),(963,10810269458237556883522),(965,3350821),(966,262471398990104467993778077702),(968,3252519),(969,15302303844),(971,3350823),(972,123705862897680),(973,68725584339004),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(978,3350833),(980,14352044320389790793794),(981,14499618272979467206722),(982,14794766178158820032578),(983,270245118056210477),(985,3252549),(986,3318085),(987,14462706743492684611590),(988,62128715710511),(990,3252551),(991,3318087),(993,14942340130748496445506),(994,756685010740740136),(995,14610298737421724516418),(996,59847953106111429574983815),(997,14905518706793661481010),(998,3318097),(1001,80273342496875),(1004,1026900988382969956),(1005,900800198816596040),(1006,954843394345042004),(1007,1134987379439861884),(1008,1080944183911415920),(1013,14610325770565971460142),(1014,963850593599782998),(1015,68723436593188),(1016,100065357119620),(1017,1035908187637710950),(1018,1008886589873487968),(1020,9445872508950864896200),(1024,604186074244249544311061151885),(1025,810728206269186100),(1031,68727664844845),(1039,981901280825409620),(1040,711649014467035166),(1048,47834460495913),(1053,8781695141208258961583),(1055,114905475432480),(1057,8892375602350102446216),(1059,486444288650321940),(1067,62129319952422),(1074,69218862368708617372147772),(1082,10847144905045612494854),(1088,454900949786730537),(1096,391858250309730311),(1101,1085494518890438791),(1114,76472860084835697019748486),(1116,2150098844208105591415719610859524),(1117,8523395679379461947524),(1118,2150098844208105591415721020260358),(1120,8892362091552025682056),(1122,1117012568181407864),(1124,1085493419378811013),(1125,3221479441),(1126,76473561164703736517214302),(1127,72241878047169870420320452),(1128,3557163040),(1130,486444289120182308),(1132,1116972980930379896),(1133,6510329936),(1134,8560329705973257527462),(1141,14610330271413866733609),(1150,88255274414892394825711620),(1158,8389484597),(1165,14026547294),(1171,1819512527466602528),(1176,13429788191944442880044),(1181,55528894308372),(1183,67077122302031),(1185,9335137994714801275044),(1189,463922444504809545),(1190,463924093772251215),(1191,8389378110),(1192,51682885672982),(1193,68725181653069),(1194,6308913214),(1195,5704687666),(1196,1040457421293019305),(1197,102265185853589),(1198,8302039248048467902494),(1199,51682885394454),(1200,50583374045204),(1201,8389361724),(1202,83021986971678),(1203,47834258989078),(1204,9002970490153102114949),(1205,119859049816219),(1206,8744567407048492089396),(1207,8744711522236567945300),(1208,9445872512251077689564),(1209,60480052568134),(1210,120960574963893),(1211,12950091770787864870978),(1212,1139547611097530583),(1213,1153058410315186389),(1214,76473561187228334476247236),(1215,73753182891143743537709225),(1216,8523427204579471057065),(1217,74357498236005668642955430),(1218,1040449725517078678),(1219,8389509214),(1220,1108009217821393055),(1221,60479448473622),(1222,60479448473670),(1223,9003024534998502449353),(1224,47834460618805),(1225,8389509182),(1226,999917328266420359),(1227,2435105338364073656324),(1228,990909029768831124),(1229,9445818456959310438560),(1230,7382745139),(1231,756686656652083240),(1232,9445872508951536042172),(1233,139104663273524),(1234,1080945831702069300),(1235,62129319837744),(1236,262470492037476332793191841836),(1237,9445872513900344999997),(1238,120960709206197),(1239,55529901023268),(1240,62129319952446),(1241,12080980020),(1242,426024),(1243,1044947826982305928),(1244,876584),(1245,1384568),(1246,9445872508950931939516),(1247,53332622934047),(1248,563012082741321808),(1249,1108003719122149526),(1250,1153060607592603709),(1251,8634107674520226177159),(1252,1013428126947205270),(1253,6308978750),(1254,77380587593335931865440464),(1255,6308741171),(1256,9335052421375286984858),(1257,77380587633871626576699580),(1258,9445872500154973159629),(1259,382843355748802580),(1260,131407076188334),(1261,8389378079),(1262,77379886544987041975279776),(1263,563017031214342189),(1264,454896551270359060),(1265,113260906021007),(1266,905311496099233937),(1267,68723033915428),(1268,8389492796),(1269,8389361717),(1270,711647909250408478),(1271,1098996520874180756),(1272,2039860),(1273,16711843924),(1274,554661822473859659052858130574),(1275,53332153090118),(1276,8560320698775009566884),(1277,45633759518740),(1278,13540387581146570522690),(1279,2271904730338006202848682145497134),(1280,68725584339012),(1281,108307264643142),(1282,1098995421161226333),(1283,3221487647),(1284,6509953055),(1285,262468981064678267941168398340),(1286,2150190453584585897409895756611588),(1287,5111771407403575510474127448834244),(1288,9335106447525834768546),(1289,2150183033198643116711202311913476),(1290,4612194984565687156772),(1291,8449527613002764886148),(1292,53332018855968),(1293,76473561146694288360972484),(1294,563005484866117705),(1295,9335097462319832473764),(1296,6510067760),(1297,463926291520200745),(1298,59380406575172),(1299,486444291267928132),(1301,8389607521),(1302,8389402709),(1303,604186074354943536038968729682),(1304,238717171281231877),(1306,14831853655),(1307,454892702644117542),(1308,32988100558865),(1309,8389492828),(1310,76473634987712128990462130),(1311,50583239802933),(1312,53332018872373),(1313,1153058410180968679),(1314,486444289657053225),(1315,1080989267109322861),(1316,633898146676441616215547707565),(1317,68727664943149),(1318,77380144857964063807209504),(1319,68725987065888),(1320,15053034108739421585474),(1321,508960090515308561),(1322,454914145604223049),(1323,9187541525778134745284),(1324,414377898519330836),(1325,454910296508121096),(1326,74357940935341591244529842),(1327,55528894382121),(1328,8412616116498780954676),(1329,36876370046356342671261740),(1330,1026930678417760325),(1331,563017029335531597),(1332,122060220711071),(1333,67623992074260),(1334,508960089106333764),(1335,67627213692996),(1336,563003285440069692),(1337,454910296977907782),(1338,508962286787174438),(1339,54432335847494),(1340,53332622876752),(1341,8560320698775009263749),(1342,53332622876704),(1343,53332018872340),(1344,609126650398519927660924878935),(1345,53332488675360),(1346,130304812990644),(1347,117112082825397),(1348,8187994143),(1349,454892702174330888),(1350,68725651243059),(1351,563000534983155732),(1352,8389304373),(1353,963862685744357416),(1354,75566940623001156706558099),(1355,7674566190327676371077),(1356,59380406312996),(1357,77380587588826834210037908),(1358,68725315903508),(1360,495452589698629654),(1361,62870636662092569238446216),(1362,67077793439838),(1363,5030607103040759198264794079887496),(1364,12819210398),(1365,9076811512392852299974),(1366,1108009218089869510),(1367,118210789040275),(1368,563009333827960868),(1369,9003042553245503996109),(1370,9003074083391569952837),(1371,131957435981998),(1372,33551491928950896100589612),(1373,8389304380),(1374,56630956449865),(1375,1643872141999194156),(1376,563017030140862524),(1377,62129319985222),(1378,62129655570480),(1379,131398552305702),(1380,67627347927110),(1381,9445872500153832251552),(1382,9445818456959444705440),(1383,9445746393866908729503),(1384,9445818456958974943392),(1385,563017031214735420),(1386,1098999269653364869),(1387,117111142907997),(1388,508946894631018513),(1389,9076843046387410321479),(1390,108308674134052),(1391,9076843046387409870919),(1392,9445872513900143747260),(1393,4990042279903893563866238705385620),(1394,1080990368634101844),(1395,463918595878494230),(1396,9076843046387410083975),(1397,77380587570812985120686244),(1398,8781690634858913120422),(1399,118211795779765),(1400,130303671771268),(1401,1013430327111630998),(1402,8892371100950437871782),(1403,360328106927792145),(1404,60480052568102),(1405,8560329696077853819015),(1406,963870386419851397),(1407,508940846780194848),(1408,131951059410985),(1409,1024085),(1410,56631627399206),(1411,463926292795432998),(1412,9335151509363249086587),(1413,8892371098750475092104),(1414,2251609936497483573855380341899308),(1415,9445872500154369015956),(1416,9076870068535266418886),(1417,4026794015),(1418,8389320735),(1419,16912924733),(1420,9335137994716412084412),(1421,68725315715103),(1422,1153058409375523029),(1423,959359089606967336),(1424,8892344063958369771656),(1425,3557031967),(1426,2048766033420227578026672261546020),(1427,8486403092793753395252),(1428,119989355976491107170304004),(1429,122407650373614628820762655),(1430,1080990366486618164),(1431,62126567981073),(1432,9445818456959444811983),(1433,8117526758669507674244),(1434,824251100920053800),(1435,123315045764144396350693442),(1436,9003002017000365129797),(1437,4612194980714644938793),(1438,16040017982),(1439,1130530513351917630),(1440,508960089106317320),(1441,1080994217999302821),(1442,91820294275113),(1443,609139043400997661833436709030),(1444,6510305342),(1445,123314603042287727034376258),(1446,436899197338517535),(1447,62126433837088),(1448,633901773564567414845756317716),(1449,7932901679850289528979),(1450,307042076661112988414421516332),(1451,53332421550148),(1452,6510305312),(1453,53332421550112),(1454,9445872510600199241915),(1455,59545574077252983581696132),(1456,108313439215748),(1457,9261373528722122129470),(1458,7382769695),(1459,7674777890300112208007),(1460,1139527817807634633),(1461,626472621212277855036726567032),(1462,62129320009798),(1463,130299712094288),(1464,18777495623495135347864969880793382916),(1465,563012082741321796),(1466,16912310332),(1467,1098999269653364757),(1468,8389484636),(1469,968387732626989206),(1470,8389361723),(1471,68727060865116),(1472,8187682863),(1473,7932955736241568268438),(1474,6308634671),(1475,152464114619128787611424226927495105216528),(1476,307042983687519092713074475052),(1477,307042983687519092713074475057),(1478,2271892347914856037619194541916176),(1479,2271892346101135253292025345753104),(1480,307042983687456031321362907180),(1481,7181475876),(1482,68725651120160),(1483,68726255427661),(1484,56631425687559),(1485,463924644064911433),(1486,59380540940324),(1487,563005485335814217),(1488,463924644199129120),(1489,59380540940356),(1490,980480551227314684194674253890),(1491,12819341360),(1492,34088417624109),(1493,876638),(1494,770107),(1495,55528894341140),(1496,9076870067985376272585),(1497,56631627014151),(1498,9445872513900345000045),(1499,67076719501344),(1500,68726255132717),(1501,8389091360),(1502,563009333827764284),(1503,108312969494662),(1504,626473226745202411854532853780),(1505,68723436421151),(1506,1026940575633997924),(1507,414377900465856589),(1508,1040449725718405270),(1509,604186074354943536044875022504),(1510,74357461157846294518218887),(1511,74356870862035935812698271),(1512,118207567093831),(1513,90716957876292),(1514,1108007568553697430),(1515,454892702778163205),(1516,7382483003),(1517,5719867316400044381368080465543180),(1518,76171329655755785862004884),(1519,9335137992517053128864),(1520,579421832775745762476176982148),(1521,15053047628335000698926),(1522,68725651497020),(1523,1819512527466668073),(1524,74357830281905344559374511),(1525,981902380337037398),(1526,968389382095954055),(1527,262471701406026817888745537580),(1528,50583642480708),(1529,9335151509363249086651),(1530,8892371093253386739848),(1531,9150670547930928717944),(1532,138553499295951),(1533,9445872508951535780027),(1534,70730573144651400432124101),(1535,4949487368146208599243965603578004),(1537,14942340134597927993410),(1538,14610298741271156064322),(1539,1080983771162443888),(1540,8560226111637156855941),(1541,10847149439983603220486),(1542,68722698330144),(1543,1040453574143320214),(1544,42041825443638678169279933591151755396),(1545,56631426015279),(1546,609136625549358428175966994566),(1547,8892375589155761168519),(1548,594281344819665938696702656648),(1549,1044949476249747589),(1550,70126110207823587592184006),(1551,68726725247029),(1552,7674750867053080666247),(1553,138555311235258),(1554,508966138433806377),(1555,999917328266616967),(1556,86871083065377),(1557,17614360274996717775038350706438455300),(1558,72845455265533977341075596),(1559,604181540181999570305777287332),(1560,1067478469435760772),(1561,12027664488512367419431),(1562,56631426162767),(1563,131956831281231),(1564,9150566960191495512184),(1565,68727664902197),(1566,1801456345166266374),(1567,1886474563802689492889026859032582),(1568,6510329941),(1569,9445746397715132653728),(1570,9445746389468392456351),(1571,563012083211083824),(1572,262463237744567271133242507268),(1573,76473782561672966145056988),(1574,1139534415078654100),(1575,9445872513900143747292),(1576,563012082606833717),(1577,55528357437448),(1578,8892375604549394137252),(1579,756691605327175720),(1580,67626274054166),(1581,1108007568553951415),(1582,8389402677),(1583,508960090515644448),(1584,7785431311700773118084),(1585,1035950523265114246),(1586,609136020496080754009288392838),(1587,9187514494832574906515),(1588,62129319976991),(1589,968384431474663519),(1590,247610980104290664207699984388),(1591,18777495608639855208526839753340338220),(1592,4503205020737253030085446568378502),(1593,73753367372096930460377261),(1594,9003074085041173471396),(1595,1108003720128938134),(1596,1121527164602982497),(1597,62128782958640),(1598,307042983687519092713074475045),(1599,20605305834443262574221866140749561922),(1600,1098999269787607236),(1601,454917444139032612),(1602,9003042553245503996105),(1603,9445872506202488479932),(1604,968391031162069127),(1605,486444290798026772),(1606,454914145604149268),(1607,9445818456959444656288),(1608,52232909922324),(1609,75566940623003906559590578),(1610,563012082606710825),(1611,1121517267790217349),(1612,8449631216137508806790),(1613,1810557),(1614,1139534415481462938),(1615,12818284592),(1616,1153045214564941983),(1617,4026925087),(1618,1008928926910234782),(1619,626473226745130336672335659056),(1620,9445818456959444811977),(1621,119859586490514),(1622,76473450434700800018350225),(1623,1024097),(1624,1031445275242807492),(1625,15089733919010300411908),(1626,8634089656273023344775),(1627,1031445275377049801),(1628,67103094659984316997820566),(1629,633893310382754741953678794902),(1630,1040449725517054102),(1631,549711270947254738863902572686),(1632,1139534415078768836),(1633,69218862391226615509000252),(1634,1031441426750709908),(1635,1139534415078768788),(1636,76473782561666368001384636),(1637,9445746397715132317841),(1638,1108003719927685270),(1639,1031445275242807497),(1640,905310946343420049),(1641,9335174015816044224660),(1642,1153058410180960457),(1643,9335174021313602404500),(1644,1098995421161300116),(1645,34087612186641),(1646,122060220711095),(1647,68727060881502),(1648,1153058410181042407),(1649,1153058410180960485),(1650,1013427027905642644),(1651,1108007568553951367),(1652,454916894383292489),(1653,122060220784775),(1654,999917328669073543),(1655,1121518367436087431),(1656,616564870247980526487073112232),(1657,9187577559523157352663),(1658,9003074085041039106244),(1659,76473561187228334476247204),(1660,71637304344289428509073540),(1661,1108003719927611575),(1662,9335137999112780685444),(1663,50583374045237),(1664,73753182900152593737752777),(1665,3557163039),(1666,3557179412),(1667,1139528917520589001),(1668,8560329692229227577479),(1669,1153045214430617760),(1670,138003609215111),(1671,90716488089668),(1672,68727060881470),(1673,1031445275242733716),(1674,1031445275242733749),(1675,14832083004),(1676,9003056070092773687460),(1677,8302025739450421870751),(1678,491551),(1679,15033868384),(1680,1008928925903593630),(1681,1153060607123661005),(1682,936859236700815493),(1683,8302039255747332260001),(1684,62129789542417),(1685,8389115936),(1686,62129789599785),(1687,6308945987),(1688,127008023060627),(1689,616564870247994037285955223720),(1690,8892362086054467592393),(1691,1062977070777794597),(1692,77380144848956864486310063),(1693,6509994032),(1694,9150634525732254580777),(1695,6510067772),(1696,7933032307332180639879),(1697,1108007568822427798),(1698,905311496099233927),(1699,74357424408490929508958408),(1700,1139531666433941652),(1701,77380587593332631719485585),(1702,130298906689572),(1703,9076622340864584368191),(1704,122060220833975),(1705,8892344050210917433480),(1706,1139534415213011125),(1707,9335097462319832539309),(1708,9335178535360133824573),(1709,490936345016475718),(1710,122603734704231),(1711,68726859505751),(1712,4990047236500344315685013342699654),(1713,53332488675408),(1714,9261364524271848161428),(1715,3557064724),(1716,8389492789),(1717,68727060865077),(1718,954875284611965093),(1719,77380587593332632860598448),(1720,1153054010859307153),(1721,1139534415213011092),(1722,9445818460806795092077),(1723,1108003719927685303),(1724,114903864623112),(1725,995412079304810661),(1726,495452590436966473),(1727,495452590638293065),(1728,9445872508950931742893),(1729,1324083581899038729),(1730,116560313360519),(1731,391853304319385607),(1732,62127776063527),(1733,2515298598550835422096582739853378),(1734,68727664771117),(1735,122060220211335),(1736,8187945039),(1737,1040455223410417811),(1738,18777495625973433720823837405930176548),(1739,1040455223679312073),(1740,7382720599),(1741,68010268423848631332905102),(1742,252563344724350999821138575364),(1743,262472003526792244406432153644),(1744,8634089656273022886021),(1745,633901773896676373163666931885),(1746,1022438075987951764),(1747,53332622811168),(1748,6510051359),(1749,2089330845372795292462036887445508),(1751,152464114477142015958780081212700852887598),(1752,423386199231815687),(1753,1071983720276615337),(1754,8412679160296561352741),(1755,596758434119235748101247860910),(1756,8892402627796626940069),(1758,508967237542551600),(1759,1008926177124515936),(1760,262470492037476332790507159556),(1761,8389402718),(1762,122060220588179),(1763,454892702778335252),(1764,999917325514866823),(1765,67077793480783),(1766,47834259382345),(1767,12685050031),(1768,454896551270432813),(1769,13503521126143398363185),(1770,68725181481013),(1771,1067476821644779680),(1772,17614096571487847391846150224063021060),(1773,563003286044188703),(1774,120960574890117),(1775,8117526773515532419205),(1776,454917444138770437),(1778,463926292795170823),(1779,328789163828871185),(1781,9076870068535266394247),(1783,901179),(1784,508963389251854384),(1787,53332488618001),(1788,20771479616327491572077834781940203566),(1789,8302034753246343725201),(1790,495447640084226068),(1791,68726725271643),(1793,515044717905919157466534314116),(1795,20771378196846996932004104412875571244),(1798,1108009217821417631),(1799,14610330274165867102252),(1800,393247),(1801,1139534415213011140),(1802,7342691439533838475398),(1803,1139534415213011077),(1804,12683968544),(1806,55531914371117),(1807,463922444504735806),(1808,1044949476249747601),(1809,2150190453584401461496005454520324),(1811,2150158270771006118243477641109550),(1812,1013431975908999293),(1813,8707908163813708046500),(1815,62126568210477),(1816,508967236401504301),(1817,2150158271677774283444292021501996),(1818,436895898468458528),(1820,52232104517700),(1821,222108462866476),(1822,508967237945180222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695335,get4 s2695335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9e44487531125 0x22b231cc17f0c71 0x28a63a988ab85aa 0xf3231cc2830c71) (w 0x107c200876f0176 0x38ec5ec43cd800a 0x13ac13d8be70bba 0x3ec43a81fb03ee)) (q (w 0x1e54001802b004a 0x17765148d1e8007 0x20c42a883cd0f4e 0x1f0c3d5877b0006) (w 0x242b584ad0ade 0x1f2a1e6c41f000a 0x7ea3a0c7410cea 0x1a741e88b550472))) (q (q (w 0x1f0c14287411a5a 0x172444b47418eda 0x284c3a083cd0b93 0x1f0c3d5877b0006) (w 0x20c4002856f0ad6 0x2464880070eda 0x12b426484cb083e 0xddc3da87888007)) (q (w 0x10c02483d711fa 0x4221843f09d6 0x23f402484ea879b 0x284c3c4839f00ca) (w 0xf3600083cd0f86 0x3244264841f0006 0x20c4003876d0996 0x156c25680050012)))) (q (q (q (w 0x5041a840038012 0xf346e04007828a 0x6ca3a0c5670ada 0x6ce05e87890f2a) (w 0x1d0459583cd1426 0x159e2b3856d0052 0x12b44cb821d09d5 0x31b410ec029000a)) (q (w 0x1f0c0d9821c8adb 0x12b40148367079a 0x2bdc3fe41b3800a 0x14742d28cad08ca) (w 0x323c44181b3098e 0x154425688930f4e 0x222440d8189111e 0x140d98b70843b))) (q (q (w 0x1c26347418f0a 0x874003c2850e82 0x15942b784ad111e 0x1b5c2e6421d8ad6) (w 0x624647889c8e83 0x228c456881d0366 0x15bc2a882d51152 0x22b20d9c56b0aca)) (q (w 0x6ca3dac8a30ea6 0x36c3c641b38bba 0x1e346c3889c8f1b 0x22b440e8189191e) (w 0x1416a88a91146 0x177425684c70aa2 0x8742b5856f0366 0x6cc0a180068367))))) (q (q (q (q (w 0x15ac2b2856f095a 0xc41880090b92 0x1732001c0090ab6 0x199c0e140078c02) (w 0x5160a281f28367 0x8a2003c5b1000d 0x1ec4ee41f380f6 0x8a603d8a0e843b)) (q (w 0x422eec07b1421 0x1ec00b401180f6 0x6e03d801a802f 0x2ff23c6c07b17fd) (w 0x1ec5f047cb80f6 0x23f603d89c690eb 0x34ca4e3c07b19e1 0x1ec65a49dd80f6))) (q (q (w 0x1ee03d8da0941f 0x284600280bd132d 0x15b2514c0111005 0x1cac2108567079a) (w 0xc4417384c70f36 0x12b406d80e10a76 0x38600288310012 0x2a721e6c2850d41)) (q (w 0x16d2001c00301c2 0x1c2c59b8a3b03a2 0x2425684c716fa 0x36c00180051062) (w 0x6a2070c53b12c2 0x38638e80e10a76 0x6a6008801b0fe1 0x16e42d383cd0f69)))) (q (q (q (w 0x1ffc23e8891093a 0x62406d86390eca 0xdcc2a8881d113a 0x1f3c3e187c70ade) (w 0x131c1b8856b0f52 0x13242e480050aca 0x83400184ad14aa 0xb54004883101c2)) (q (w 0x1ff206dc20d1a3e 0x220c0828cd10c72 0x1f0c06d887d1036 0xdc42b785650ad6) (w 0x132452a84c701ae 0x144188009095a 0x20c42e440db8006 0x1aa431640e181c2))) (q (q (w 0xc0028009050a 0x1ffc65688ac8007 0x18e43cc800305aa 0x1468f85390f86) (w 0x13fc28e820d0aa2 0x242b5856f01b6 0x32b43fe41d181c2 0xc3e188930c72)) (q (w 0x222440d81890a72 0x15bc2b580e103a2 0x20c406d851d09fe 0x8340048551000a) (w 0x2600d87de8007 0x4400d80170fe5 0x20c4173800281b7 0x21c30f88428007)))))) (q (q (q (q (q (w 0x6c00b8a2881c3 0x83602183d683a3 0xb9e008801b0f89 0x40c04d8cbf02d9) (w 0x159e5cc8c0a86e7 0xada2b6c04709d5 0x181c68c45b58d76 0x4400b80088c5b)) (q (w 0xbec183879e8013 0x16d62da87248c73 0xd2a354c0871641 0xa540f9479b85fe) (w 0xccc0f94831851e 0x2640304961866a 0xc1c6e841d583aa 0x122c24b80089453))) (q (q (w 0xb9e00b82e69467 0x5c0d44a9d9596 0x2a7e33c869e8353 0x3532590c28911a1) (w 0x74c0f94b2b833e 0x2cde1b68dd883a7 0x20625b8c0031369 0x4543fa4be19626)) (q (w 0x19f43a4410f821e 0x2ffe2d6863697fb 0xada4c8c99116e1 0x374c1a44c018472) (w 0x12242d24c6d8e92 0x1a742404c918ea6 0x10c0bf874507ae 0x8dc27581470692)))) (q (q (q (w 0x84c0988239045a 0xa8c15081b1166e 0x12b41848957057a 0x15bc2ad8b710006) (w 0x1e0c3d587d1098a 0x107c200878b0f5a 0xdb41aa856b0aca 0x2e041a4413186d6)) (q (w 0x2ebc71d8d9f028f 0x8de33e869c8427 0xa84015821306ed 0xc244ab82bd0d76) (w 0x1f0c2628b710262 0x15ac20f87a90f62 0x264451f83550aca 0x30fa098cb71095a))) (q (q (w 0x12c1aa81570612 0x196437587408427 0x139a1b6cc4f0c2e 0x4c44a884ad0426) (w 0x2ae43a6413196e2 0x4c609889908427 0x12b60e787910f8d 0x4c65b8813119fd)) (q (w 0x26e220dc41b07a5 0x17ea001c1310006 0x6dc50f41319ac2 0x1e2e34385f68e83) (w 0x254624584971189 0x1d4c4c8c4a10b51 0x28fe2be88c4943f 0x313a5b8c57d1921))))) (q (q (q (q (w 0x19d45644c3f8ea6 0x196430b85ce996b 0x33fe07e87f099e3 0x10a42d48d270b3d) (w 0x93439a8403080e 0x1d2433985f69a33 0x1a0e341838e9a67 0x37e26b0cb81046d)) (q (w 0x1adc6ca4da18c8e 0x5be02e816e9b5b 0x36ee35084410d39 0x17426e8c0450ed5) (w 0x7426ecc65b06fa 0x51a6f1c5430a96 0x9e411b4147865a 0xfd422783c69bd3))) (q (q (w 0xac4eb4ded87e2 0x33fe0818cfe9be7 0x26a26fac67b1351 0x194a292c5370a4a) (w 0x156c4a54abf957e 0x1aa410e80e09bf3 0xcd41684e018936 0x381624a85a8866b)) (q (w 0x2a92704c1ad1351 0x386e2b28e0b8e22 0x7ca712c47b0d3d 0x2312146c293051a) (w 0x17fa149c5430a96 0xcbc4d84e2d8786 0x38fe4f182d09c6f 0x229a529c18514a5)))) (q (q (q (w 0x33c442c4e4185b6 0x14ac2644cf1832e 0x229c66a889c9c87 0x229430988ac9c8b) (w 0x392617c82bc9c8f 0x211a59bc355166d 0x1c1a4e2c2bd138a 0x1a142fc4e4b8c32)) (q (w 0x393e12281c29c9b 0x1d2c33e867b1b59 0x174a6d6c0270e9a 0x6ce37585cd0366) (w 0x33da728c05b0bf5 0x15dc4b54cf78dd6 0x28ba729c16d02ce 0x24aa517c51d0e62))) (q (q (w 0x126c2ed4e558dd6 0x4400b87da8bb7 0x14745a84e578036 0x32ee2be8cba9cb3) (w 0x286a726c3b11c99 0x197c35a4a1b86fa 0x1cec33081f29cb7 0x1ce436b871717d2)) (q (w 0x2a8e1488aa29cbb 0x3342044c6850111 0x8fc2e74e5f81ae 0x414168423f9796) (w 0xa8c1508c2a9cc3 0xb6c43e4c2b8d7e 0x31d63008c749cc7 0x22b2732c10519a1))))))) (q (q (q (q (q (q (w 0xb6c4514e6785b6 0x39ae16d88a49cd3 0xa72736c2db10c1 0x98e05c80b104c6) (w 0x22f2737c7c31c75 0x6244194e71865a 0x39d616d889c9ce7 0x2eda73bc32f1039)) (q (w 0x10745aa4e798d76 0x12e0258a109cf7 0x19cc33a8c79114d 0x39f615089a898f3) (w 0xc7a73fc4290499 0x39fc39a42eb85d6 0x26ae38489aa9cff 0xcd2740ce7b1a59))) (q (q (w 0x1a0c0d941df83be 0xd2219ac00f032e 0x1d1434f46838e8a 0xd940f385d29d07) (w 0x7f633b81fc83cf 0x34b2742c1a1056d 0xd042c94e878292 0x77e37e81de9d13)) (q (w 0x258415e86670811 0x1bc46c4e8b8dd6 0x2641378e2c9d1b 0xdc5b0426f813a) (w 0x2ec637d8bb096c3 0x376267fc10519fd 0x182c7264dd98c2a 0x338e3738ce29c5b)))) (q (q (q (w 0x37ea6b7c7531add 0x1b9c7254dfb831a 0x33c60ce8cf09c97 0x2fa22edc7530bb5) (w 0x182c0444be98dfa 0xd661ac8a0a8113 0x265a505c2331721 0xd5c6ce4997800a)) (q (w 0x284e1aa8a129723 0x36821b9c01306e5 0x18bc1014d9d8c5e 0x7f631881fc8407) (w 0xd6a137c26904dd 0x10fc21e435786ae 0x10f65d58a6286b7 0x33c2531cb931b29))) (q (q (w 0x10341b94cf18dd6 0x1b943a88cd486e7 0x365622785f499ab 0x368623780671b81) (w 0x38da726c48b05cd 0x233c3554e8f8ade 0x233e6228a9c8d57 0x2a7638a85431a31)) (q (w 0xb42467c189119d 0x28fa748c6cf0db6 0x11543474a3f8aee 0x1840ea83f30bf2) (w 0x25f2749c3b903ba 0x1dc1f9497d8c2a 0x3a5e16a88ae9d2b 0x3a6624784830021))))) (q (q (q (q (w 0x36861e98da107a9 0x1d3274dc04111b1 0x1e40974adf95be 0x3a7e071887c9d3b) (w 0x265a750c0e31105 0x3a8e55085e50092 0xe3a670c74f19c1 0x28ba752c3db084a)) (q (w 0x120c68d4a2f8dd6 0x31d41228bca9a37 0x2b7c2734ea78b62 0xd7a56fc32f0ade) (w 0x4dc28d4ea98772 0xb44192874c826f 0x17ec2fc86df0ce6 0x27dc274839501ea))) (q (q (w 0x7ca755c55b0dfa 0x2d7637785dd16ba 0x3ab636b86c90e71 0x27125c8c56b1721) (w 0x1ee43cf49c5834e 0x6bc45c4eaf9c76 0x25ea45ccbaf057a 0x2ff431c4baf8ea2)) (q (w 0x1140c84eb18ed6 0xc1c12d82150f1e 0xa144f0834f05f6 0x1cc401c81c48323) (w 0x1c1c52b81b30492 0x31320e2c38113f2 0xe044fc81b30072 0x2c62398c5b10c0a)))) (q (q (q (w 0x295e30086591d4e 0xb9a759c48b0b41 0x1f2275ac5450a9a 0x197c20a407380e6) (w 0x1bf43058e5d0112 0x1ce438a873b1d5a 0x3ab628e8a829cbb 0x1ca75bc1930b29)) (q (w 0x22e2039c1e30772 0xcb45fe4eb98612 0x257c5c884ea9d77 0x5b25c8c6c10546) (w 0x207a75ec57d012e 0x27e275fc5430a96 0x1752760c5b10c0a 0x3b0e3768665070e))) (q (q (w 0x3166544856f18b1 0x3b162a2854d1189 0x29ea763c2811c75 0x2a02764c5b10376) (w 0xc9433985f90bae 0x3aac35c89550e8e 0x1e7a2ebc6fd0ab6 0xd42540c2fd061a)) (q (w 0x1422755c34b1d8e 0x14262b284b30e22 0x6bc5eb836f135d 0x1aec1518eb0835f) (w 0x26be15e82bb0682 0x329a038c0710f91 0xae21a2c2f9068a 0x8b41a84bd78542)))))) (q (q (q (q (q (w 0x34ca653c307057a 0x34ce36786d70e12 0x2632758c6e105a1 0x25646d983950ce6) (w 0x26360c58cac92b3 0x7ea46ac1a711a9 0x6c1ae4cad8506 0xe341c38415002e)) (q (w 0x6c1b084de9b67 0x105400b80110f96 0x18340ed85d68f97 0x2ca422287ea9d8f) (w 0x1eda3f5c4ed1316 0x10641ea47b78ec6 0x13a412f89549653 0x2a6a3f5c7eb1316))) (q (q (w 0x13aa4c5c75119c6 0xbe45264adb95b6 0x1b94670898a949b 0xc3417e8eae9317) (w 0xca45f34eab9d56 0x36ca765c3510696 0x15340e84ecd8972 0x8142fa4ecf8a8a)) (q (w 0x12cc27442058bfe 0x2dbc39a4ed18aca 0x1fac02584e696df 0x12e00285650966) (w 0x1a8434f864b1c1d 0x1fae3e388eb08de 0x369c2ca8b591749 0x2e961428d3a91d7)))) (q (q (q (w 0x31ba707c5331351 0x11bc3a589550e22 0xd221a0c3450682 0x394a637c7431ce2) (w 0x31644104e538122 0xf4c1b28cc09ce3 0x18400b83950972 0x24424b848b03c6)) (q (w 0x20643e28b3500de 0x119407780e90ff6 0xa143418d2c9da7 0x15442d084651da6) (w 0x5d40b883090a92 0xc8c10a468382fe 0x6940d5877b10e6 0x139c1cf899701f6))) (q (q (w 0xaf40ba868312be 0xa8c15086c10d76 0x6ae18480d70572 0xc943e28b351799) (w 0x6ac468834b050a 0x35c37e82b9053e 0xb6418480ef01d2 0xad435d81468357)) (q (w 0x21dc3f080410572 0xc2416c81ab1272 0x3bc07480d7000a 0xc8e35d8eba8357) (w 0x21b4341c2b9056a 0x1fd4184804105b2 0x1dee0028919123a 0x1f6c0d387310fb1))))) (q (q (q (q (w 0x1cc40c47318f8a 0xa1414488670ff6 0x23b40398810979b 0x5d45e6817f1066) (w 0xb4419283490696 0xa7c398810903c6 0xc2437e82bd0572 0x1dec0d582d90e63)) (q (w 0x6ae06b80e901de 0x1f2c54b845f0b41 0xe2401b838d00f6 0x1dee26d84b909b2) (w 0x11946d9845d0b41 0x14c1ec862b0bfe 0x78c097806315d2 0xd941e486fd0212))) (q (q (w 0x4146a7481189b2 0xa140cc88210692 0x1f843e2836102ae 0x2b6a54bc3090dc2) (w 0x1bf409780f5059e 0xa1414487fa859f 0x2b6c580887695b7 0x3b4e0b8818d11a2)) (q (w 0xe34018862b059d 0x1bf47698811152e 0xb6425c84ab09b2 0x136c1e486dd0976) (w 0x20a2167c6ed0a92 0x3b5607a810518b2 0xd2438483070681 0x15bc1978a89140e)))) (q (q (q (w 0x694032876a8683 0x8ac0fa81f91c76 0xb4409981f30392 0x12ec15680d503be) (w 0x3b5e19286fd0176 0x1bc04889f50f91 0xaac54247c983c6 0x3a4416887390e6a)) (q (w 0xad406c876a93eb 0x7e40d080651c76 0x2a16196830903ea 0x25ac6df809702cd) (w 0xb444fa85450a9a 0x1fd400f8a850392 0xc944048ed70f92 0x23441a4817102fe))) (q (q (w 0x20a416c886d050a 0x1d7476a830902ae 0xb3c48c884f123a 0x1bf4376800509c6) (w 0x316441142cf8356 0x4240828e711bba 0x5d45e6410981ea 0xb4419285b70696)) (q (w 0x1bf454b873103c6 0x16de18484bb0dc2 0x1cc60188ed3025d 0x23b40ab8e731a89) (w 0xb643988a970b6e 0x31342a486fd0212 0x182084ccc70976 0x6ac08445b788c2)))))))) (q (q (q (q (q (q (q (w 0x33444044109859e 0x55c468882902fe 0x3b5416c886d050a 0xb3c084891d11c6) (w 0xefc6d941098356 0x1c546998b3f0c56 0x1cf42d88c308357 0xb4419281ab0dc6)) (q (w 0x6ae0f186fd0dda 0xb3e1df85b70bfd 0x16de07480ef0fe9 0x1bf40d58ba705a1) (w 0x394c3fe41ab83c6 0xd940d58ad90592 0xa141e485491982 0x35641a441ab9126))) (q (q (w 0xc944b0866b0593 0x12e416882cf03a2 0x6ac36c86e10dba 0x4a41428e111036) (w 0x1bb44da82d90256 0x78c2a4883d0dfa 0x224c07480ef1006 0x2cbc28185fe8357)) (q (w 0x2643fe868f02fe 0x206c0c480731a36 0x217c03082851c22 0x220c16c83b900ee) (w 0x3bc40181e30356 0x152444986fd01d2 0x2b6456f87988133 0x26d416c862b025e)))) (q (q (q (w 0x22d41c680311106 0x224c41e86fd1006 0x331c25d86dd0956 0x220a018cc4d06ca) (w 0xd3c0b88d451022 0x26d416c8325050a 0x12e401881e305a2 0x26466386e10dba)) (q (w 0x22242a488930dfa 0x12ac4b340318212 0x3fc0828ad51036 0x22242a4803101ea) (w 0x1c2018c6ed0212 0x10941e984a7072a 0xf241b985a108ca 0x244058407186ca))) (q (q (w 0x273c3848bc08133 0x3ae445241ab8e96 0x36cc21781ab065a 0x15f42bb8bab002e) (w 0x1bb400280710aa2 0x2d1a038c0410a92 0x375c39e8dcf066e 0xe540ea8b468357)) (q (w 0x5c0d5855109ce 0x12ac36e84b9059e 0x1c426b86d30db2 0x20740ee85490dda) (w 0x1844749407182ae 0x55c038881d113a 0x3bc09581290fe2 0x1c617180d701d2))))) (q (q (q (q (w 0x5c44198b210f31 0x2cbc3ff412b8312 0x634095832f115a 0x6ae03e812f02e2) (w 0x4ac0eac2f91625 0x5c0b8842f0e7a 0x77403a82cf025e 0x152437681ab0fe2)) (q (w 0x1b7436c86d3189a 0x1c466384b90976 0xc443e803105c6 0x6ae0ab881c80e3) (w 0x3a407787f10206 0x114c10282e2859f 0x168421287f10022 0x13a42758551072a))) (q (q (w 0x1524271811d0312 0x12ac3698c4d01ea 0x331c25c84bb0dba 0x114c00b411d859e) (w 0x55c0954205884a 0x81427485510b42 0x47402e805b0bfe 0x1b4c25586dd0972)) (q (w 0xc41678cc7189a 0x21f403880f50a92 0xc601888a30062 0x2f1417380d71389) (w 0x342c3fc84950f96 0x1524376899b0b52 0x55c40c405b8ea6 0x2c4c4f6835080e3)))) (q (q (q (w 0x6240b880710612 0x295c02d811d831a 0xc42a486ed05b2 0x1fe424a81a880b7) (w 0x15244cd85a91a16 0x6240d542cf8ea6 0xd7466042cf859e 0x4400d841506c2)) (q (w 0x342c3fc8495002e 0x1d4c2a4899b0b52 0xc402d82ce866f 0x245431f88d480b7) (w 0x2ce2281cc4f0e6a 0x1bb44e2888101ae 0x37344488dc08cd7 0xa8c01483690096))) (q (q (w 0x1cb444082bd0d82 0xaf2025c005034e 0x99e0d3888104ce 0x2dda398c86d122a) (w 0x67c39e82bd0db2 0x19643008c751d4e 0x1cc637683090e62 0xa444889971721)) (q (w 0x12c15e86c10546 0x24540d3872d1102 0x1aba3e4c86d1232 0x1964300823f1b2a) (w 0x55c34287c90b62 0x15142a68dbf0612 0x1bb42ec82d90e62 0x2f8a398c6fd0d26)))))) (q (q (q (q (q (w 0x1cc445147c98f42 0x217a02dc03100b6 0x384443e828305b2 0x62440d818d0ffa) (w 0xc402d8889066e 0x16e1c88cc08063 0x16a468c8d230db2 0x335407781290c06)) (q (w 0x262c5d785490ea2 0x1cc63768ce10dee 0xc627180311cd2 0x3d40828c591049) (w 0x1cb42828a369023 0x7e4021856c92cf 0xa7c36082d10392 0xb422b6c2b9056a))) (q (q (w 0x7e43ee81c9055a 0x4bc031807900de 0x5fc402856d01ae 0xd24192832d06a2) (w 0xc2416c8869050a 0x1bf447d800511fe 0xc01888851022 0x12c5088b908adb)) (q (w 0xaf40148a891122 0x69c44086bb0d82 0x176c1c7404b8e5a 0x173411f854b007a) (w 0x16c43008a5718ea 0x12c4b788f70dd6 0x1a4c16c88690612 0x23ec2ec871d0ada)))) (q (q (q (w 0xc018888511ea 0x12e0018031113e 0x31d22b6c63f1569 0x55c41248118dd6) (w 0x23d4442804b0312 0x3312025c0030062 0x19641c0861519ea 0xa8c1ba496b8dda)) (q (w 0x12e426b4375857a 0x3a9a4b7c6ed0a8a 0x2dda4c5c6590c02 0x257c27482b90956) (w 0x27b635e84e692bf 0x1b8a4facc2f0ba9 0x66c0ce84150972 0x198412086b094af))) (q (q (w 0x325c61884d68cc3 0x1c1a542c6ed0e6a 0x1b4c5424a978c3a 0x1c546d94a858d9e) (w 0x140a1b6cc4f06da 0x140e376866b0db2 0x18fc26f83651489 0x1ce439d8ab58db2)) (q (w 0x271406b850305f2 0x353462545038dda 0x19ac39686d90d7e 0x2c860d385490dda) (w 0xbe46438ab50e71 0x1bb44e280d71642 0x1b6426b4ab58a92 0x137c06b8b509643))))) (q (q (q (q (w 0x11743584b2f8dda 0xd1a59cc4891922 0x12344044b47865e 0x2d4613882830d62) (w 0x2dde2a2854d1b7d 0x1d044188d3903e5 0x185c32c86d70e2e 0x138432f87ca9063)) (q (w 0x152407887f90dda 0x1bb456a805a8f97 0x20c41b6405b8a92 0x7841df85fe86db) (w 0x120c2cf41e18d16 0x1a2e0e48a36877f 0x2182418c6d900b5 0x1fea5c8c2db156a))) (q (q (w 0x348c41840b38166 0x20c62a486ed1cfe 0x184c62786cf175d 0x171c66b4ba78a92) (w 0xd822e3c5490dda 0x38745c44bc1882a 0x288c3968b9d06d2 0x2d725e6c5ad034e)) (q (w 0x22443b54be39b02 0xa8c0148be7185f 0x220415e86c10542 0x30c60d38b930e5a) (w 0x1b04259867f1799 0x2f32648c94b1afe 0x2f362b284011966 0x2ecc3608a290ee5)))) (q (q (q (w 0x35fc39f894b0d02 0x2eb45d58867160e 0xc2461888d09767 0x2ecc67ac1831967) (w 0x26725d9c55b014e 0x26a43f48a29075a 0x2d645c284670f56 0x60c46885951b4e)) (q (w 0x1a4c4338bad1756 0x2f9a699c0a70ab6 0x34ca69cc4670f86 0x2ece5d980a719ea) (w 0xc243a28c310691 0x12c48b8c911afe 0x2ecc45f886d11c6 0x2ece15986930e3a))) (q (q (w 0x16546d38b591a71 0x156c5d6818311a2 0x230c472886f1863 0x2ece5d98915124a) (w 0x85c699c2910561 0x14ce29985969a73 0x9cc1a74d4d88da 0x2d643e189269ab3)) (q (w 0x16546d38467124f 0x156c5d6888f1b2b 0x387642f818310fe 0x17042de83cb14ed) (w 0x2a041a88a0b045a 0x36045ae82531352 0x164c233851d0f86 0x60c5ac8d4d0b2a))))))) (q (q (q (q (q (q (w 0x20e44398a93175a 0x1a4c271871d10c6 0x156c0028d948797 0x156c5d58bad0306) (w 0xf2e5d98e1d0796 0x17062ca8193124d 0x2eb40c18a779b4e 0x23a44338b5d8ab6)) (q (w 0x32b21e5c3cb1166 0x347c4444cad80d2 0xf2e5d983cb1b2b 0x2f9c1298a8106a1) (w 0x119c28e87c317c6 0x369c2ca859316b2 0x222c2ad8183175a 0x214446188e510de))) (q (q (w 0x2ecc1e58915124a 0x4bc25d8c608797 0x35925d9cddd09b6 0x1bb44e2873501ae) (w 0x40c07e835c938b 0x3f66ee8bb309b2 0x2e847044bb381e2 0x1f126b2c5ad173a)) (q (w 0x78c39785ef152a 0x175c35a86b31bba 0x1bb430586fd1cba 0x17bc6b288708bdf) (w 0xd4419682711416 0x1c741848b590696 0x21845d68bab014e 0x16542328da70d26)))) (q (q (q (w 0x156c20781830ab6 0x217a207c0a719ea 0x29da2f7c86105aa 0x156c5d68bab014e) (w 0xf2c0c1840f0bde 0xd441418b8e881f 0x369c0c9830916b2 0x24941e486930b2a)) (q (w 0x156c0c1886f1186 0x1acc3c9888a8d67 0x3562207c3cb081e 0x32cc6ca46b3865a) (w 0x103c48a886d117e 0x5d45d988288e5f 0x213c37685031112 0x414451450382e2))) (q (q (w 0x25c0418033025e 0x5fc0ba88091052 0x5c42818b77090a 0x103c43689150e5e) (w 0x92c15843cb8796 0xbb40b340b5816a 0x5b2175c31f05d6 0x114424687f719fe)) (q (w 0x33fc168440f88aa 0x2bac16284de88ab 0x20fc35842c58dda 0x19cc0c1835104e2) (w 0x313c38486590e8e 0x28d42ad89a105f2 0xa440f944df8796 0x61c05b82410a07))))) (q (q (q (q (w 0x18c0348809012e 0xe741e983d508ca 0xe046d9882911c6 0x245c5978a8906ca) (w 0x213c37682b31316 0x1c2436c84df10da 0xf2c62787150e2e 0x103c61688088e5f)) (q (w 0xd240b8817f064a 0x2a244148b5106a2 0x2d841c68db30d12 0x22246c085dd058a) (w 0x1b6438487150e5e 0x213c1e58659189e 0xb1617c84df10da 0x114c23081870169))) (q (q (w 0xa0c5a888291012 0xbe44688b1304e2 0x2d412082ea881f 0x20a42468097020a) (w 0x5c40bf81751012 0x196444488a3081e 0x123469c42eb90da 0xd440b8817f1012)) (q (w 0x2d447088829013a 0x2ddc17585dd0d12 0x196417c82c50a9a 0x137c436884f0796) (w 0x179435f81b4858b 0x1854471839d1afa 0x1a1422989170d6a 0xd441388b510ce6)))) (q (q (q (w 0xca41968e32836b 0x1d246cc83d707aa 0x245c3398063073a 0x180435880b711c6) (w 0x8ac6a582970c2a 0x123404b8d3903e6 0x5fc0ba88091052 0x196418481b502e2)) (q (w 0x10ec4278919117e 0x228c08782d0836b 0x1234699410f864a 0xd3c0b8817f1012) (w 0x20a40e4809d021e 0x1a245a88a8903ea 0x67c0e081bd03e6 0x2ddc0da888913ea))) (q (q (w 0x1b5c36d87090a9a 0x2b845fd89a10d9e 0x137c427886d058a 0x27637683cb0cb2) (w 0x369c7558b590f85 0x6d6120829c821f 0x252a14ec7091769 0xbae55282c58d72)) (q (w 0xf2e3768b210e71 0x249a207c1e1002d 0x369c5d6893911a6 0x21dc2ad85950326) (w 0x43a230c183013a 0x2eac053859508d6 0x29e23081830ab6 0x43e552829d1589)))))) (q (q (q (q (q (w 0x36406f81cd0edd 0x2d540d0874303ea 0x366434f841d0802 0x259a0d0c675158a) (w 0xb54444866b0da6 0xd244518325020a 0x24541a881751052 0x68214ec86d050a)) (q (w 0x43e38e810f0ad6 0x228c0878109122d 0x22fc38086ed1112 0x16cc43682851232) (w 0x27448e82f9053a 0x4260538d1f014e 0x373c22881b50169 0xc9408282d502da))) (q (q (w 0x20a404b83491146 0x5c40bf81751012 0x247414282f906a2 0xc448b40b590da) (w 0x153405a8b76821f 0x2d604e80a70212 0xa8c0148a0d021d 0x220415e86450542)) (q (w 0x246445f88d50e5a 0x4260d38a370566 0x16b40e58d9914c5 0x29c01841b58cea) (w 0xa141848108853b 0x274053886d123a 0x42605389151b2a 0xa1431f8ac5021d)))) (q (q (q (w 0x29c159886d123a 0x68448b410f813a 0x1cec5bb843b053a 0x22fc38e82b3021e) (w 0x247414280b51232 0x16cc053886d013a 0x2760538d950212 0x38ec0d68a991451)) (q (w 0x23441a582571416 0x1f0c4da80a78612 0x369c2ca86930326 0x156c5ac875d175a) (w 0x162404e87010e3a 0x60c437887310c6 0x1cb41ba8880816b 0xdbc5a04109834e))) (q (q (w 0xe8c4b9410f80ce 0x2eb42e041938cee 0x60c6d38bab053b 0x11860a1893886eb) (w 0x34e21bacd2f06e9 0x156c1ba44df812a 0x156c14e40b5816a 0x9ec1a8429d8306)) (q (w 0x19cc357430d861a 0x16c44c5823f119a 0xeb21bac6590c02 0x18a21d6c74704be) (w 0x67c2ea85d10b62 0x1a840fd83650c7e 0xf24143806915ee 0x124c24382e68b83))))) (q (q (q (q (w 0x1af42b384ec8cd7 0xdd22b3c94b073a 0x21842b3887105aa 0x1f0c3ca829d0dda) (w 0x1194233875d1756 0x1c042c985950a46 0x1405a8589013a 0xdd6756855b1a9a)) (q (w 0x154e2a985230b25 0x156c4748da70539 0xa76002837510ce 0x1dc00e847b0fc1) (w 0x18541ca83ed0106 0x3454255867109ce 0x14742328ddd190a 0x1ca41c085930b2a))) (q (q (w 0x329c13988bc86eb 0x10433bc30911a2 0x13643f0889301ae 0xe040028ddd1a2a) (w 0xdd236dc9390e52 0x2d4376829d0ab6 0x1860f18060816b 0x6ba05ac1830169)) (q (w 0x3b1c49141af81be 0x1e440538567114a 0x7ac5ac88eb0f86 0x3adc5d68bab0d26) (w 0x24fc3e340a79b4e 0x159c35c84b30f22 0x29a14ecbab1296 0x21f2053c0050306)))) (q (q (q (w 0xb74446437585ba 0x369c14e83751d8e 0x29c0c181eb000a 0x36ba053c0b50e3a) (w 0xc24468834b04ae 0x1a4c0028bad16b2 0x369c2ca8eb71756 0xdd60f589b4853b)) (q (w 0x60c05a80a7053a 0xa7616e8882814f 0x317c397c2d91159 0x26a23c8c0a7016a) (w 0x1cbc23582811372 0x23441a58257064e 0x26d400281eb0612 0x16546d381eb0aa6))) (q (q (w 0x2272193c0b5014e 0x61c40e446b85b2 0x3d409782d90ffe 0x20fe235808712be) (w 0x1a6441f80d71bf9 0x11ec4da830911a2 0x14743c883270e5e 0x7ac37685950b26)) (q (w 0x29e0c180a7016a 0x374c145899d0f5d 0xc24468834b04ae 0x1e943f4856706ea) (w 0x2eac20087ab0f2e 0x369c23384770a46 0x140f585950b26 0xc9e05a81830d26))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c2b389591265 0x148c45689390802 0x164c6d38c5f08ce 0x60c00281eb0b2a) (w 0xc9e05380b5064e 0xe04043861b07e9 0x1654232846b0d33 0x60c05a80a7064e)) (q (w 0x22b41698892814f 0xf4c01282a4816b 0x1b7450d42d387ae 0x29e2ad80a6864f) (w 0x177a239c4730a65 0x27e2272c6bd09ca 0x3aa41f845338c36 0x3b2404387290702))) (q (q (w 0x10a421285cc8e5f 0x3b040cb872e8f23 0x5c1938b688e5f 0x25bc1f8844f078e) (w 0xe0437680870d32 0x1e5e0088360864f 0x369439e80d71c91 0x17440cf86d70dda)) (q (w 0x47419b47a58b9a 0x47605388a310fa 0x29323d7c0a71145 0x12243448b0f02e2) (w 0x1d4c3e580f1066e 0x1d4c5f1811d0f5e 0x47608e87af0a92 0x21844528ab510f9)))) (q (q (q (w 0x1f2e05388a30ea6 0x12e474a83b30b0d 0x3c44ba8189116a 0x1524654899b0936) (w 0x4743e587af0ea6 0x207208ec84109c6 0x62458782f91626 0x1fa63a9817101e2)) (q (w 0x189c3e585491336 0x1ebc3a98701023a 0x1ebc167887c823b 0x152462586d912ea) (w 0x1bb408e86590f5e 0xdbc2b58bcc823b 0x246445f88e31922 0x69c5ce84211bca))) (q (q (w 0xc2408442cf9446 0x2e7421082cf0792 0x1c740d38a231bca 0xb3e05386930006) (w 0xb16544856f0589 0x252c39f84b5132d 0x24405d87f48f5f 0xc943a2816d1d46)) (q (w 0x1aba05dc5511052 0xd2413881f1158e 0x1a440487af0176 0xf4c1ea846500ce) (w 0xe741b2838d1b0e 0x1bb43d288e3058a 0x29c16789150cb2 0x7cc176816a8177))))) (q (q (q (q (w 0x2dc125809512c2 0x20242a8824b8172 0x18c03380690f5e 0xe744278d8707aa) (w 0x6944cb47a59052 0x12d45cc87cb856e 0x252c39f86c10d7a 0xa941418a308feb)) (q (w 0x1f1c3e887b30902 0x20fe1eb84190f56 0x18c034824b1011 0x1a9c35287a5107e) (w 0x22fc34980030176 0xe74167884f1232 0x15ac2a88ed51052 0xb1417c87f50aca))) (q (q (w 0x2022125c0a711c6 0x5c40c383510506 0xb1441482f90496 0x36fa125c0a711c6) (w 0x25404b81f3011a 0x1a440480b9016e 0xf5204ac84f00c6 0x1a9404a47a5907e)) (q (w 0x20240c380bb0d4e 0x15ac2b287a500d2 0x22fc34980030fea 0x20a41ce82cf1232) (w 0xc2405388e3058a 0x92c39e87170e2a 0xb3c48a86590dda 0x2744448ed510da)))) (q (q (q (w 0xa5c4b04095814e 0x123404b80b702da 0x18c0348809030e 0x1fd42a885650f4a) (w 0x2545bb843b0612 0x22fc34980031daa 0x21b4167884f1232 0x238c1628829073a)) (q (w 0x1e9204ac0a71112 0x25aa05dc56b0aca 0x67c18482bd01ae 0x245404a83811286) (w 0x29c4368889059e 0x474053891705aa 0x196409484e0812b 0x624038885e8497))) (q (q (w 0x202a167c33700e3 0x12363a987fd156a 0xf2c32f80ef0721 0xd4417c8c87161e) (w 0x1524167848d0506 0xcdc0c681710ea6 0x1d4c2a483370496 0x12cc61a87a48497)) (q (w 0x2ee05d894b0d7a 0x47416a824b0129 0xe0430a86aa8497 0x1c44cd42cf8cb2) (w 0x2c3a038c5490ea6 0xa0c1a882f90252 0x5c43a9818d091a 0x15243a9899b00e2)))))) (q (q (q (q (q (w 0x2c4c4d58a8880e3 0xb3c16a80708797 0x2543a9824b0936 0x1cfa038c4e3023a) (w 0xd441a4815102a6 0x1c43ae809c812b 0x2ec449409d8e02 0x21ba05dc39d0006)) (q (w 0x2e2208ec87716da 0x15943a28b8b1752 0x32445ce8369186e 0x24a40d38a231afe) (w 0x6240a441519126 0xbac4158d2d0aa2 0x544162867503de 0x4742a4871d000a))) (q (q (w 0x54604e8071073a 0x64c0da86751bdd 0x23941428a37034e 0x219c45988ed1106) (w 0x1e4a0a8c07102a2 0x54403888ab03de 0x54e6f7835682a3 0x190c5b685e11b32)) (q (w 0x16b433a8c250c8a 0x219c47688e911ca 0x1eaa0a8c07102a2 0x1e3c562869f083a) (w 0xcb43b981cf0502 0x1adc02486d50652 0x35f455085e51b32 0x21cc43b844d0cea)))) (q (q (q (w 0x33020dac39d10c6 0x18fc1b285cd0dba 0x92e37683cd07a6 0x19c2167c18d0b41) (w 0x4bc660835781de 0xf5c1e9806306ca 0x1942a887ae86d3 0x119405d85a100ce)) (q (w 0x16cc2a480a706d2 0x4140028461073a 0xb544198189115a 0x2ee0da82c5115a) (w 0x14fc05e80c10295 0x1f5411d823d01f6 0x10043d68b550f02 0x3664696841d039a))) (q (q (w 0x19d45628aa10bca 0xb1405d8285089a 0xe740da8461000a 0x16cc05380030e3a) (w 0xd4405581fa8177 0x1f4411d823908fa 0x10741ad87ab16aa 0xa146cc8ac51a5a)) (q (w 0x22cc47688e90cea 0x5442d980bb10ce 0x1c431480a70e3a 0x2202055c09d0e02) (w 0x64205dc9230612 0xd9462680d7135e 0x7ec03380650176 0x24bc4638a37034e))))) (q (q (q (q (w 0x24cc4738923050a 0x223416a88a68177 0x27405588710176 0x1e1450840bb80e2) (w 0xd243a2895f18de 0x34b4125839f0612 0x24bc2a482850682 0x2f646388e70dda)) (q (w 0x2342e880350385 0x36c6d986650872 0x1684406857d0aee 0x20b405e846508f2) (w 0x1bb444683410256 0x231c2a487010c52 0x239c05d8285125e 0x2ac03888711266))) (q (q (w 0x122c70140bd813a 0x2034049806f031a 0x355c6d98ad91666 0x12e41b28387071a) (w 0x3c44ba8c4d0dba 0x15243808629017a 0x239c499885310e2 0x2ec038809d0156)) (q (w 0x22e419182b88157 0x3f406b899f0612 0x3a3c1d388190312 0x1bb4001886f023a) (w 0x21dc439883910c6 0x2ac053886d0a92 0xc944d840bb80e2 0x17c430855105a2)))) (q (q (q (w 0x3b4c1f685a100ba 0x1b841b08a0f00ee 0x1ca44b7885f0da6 0x2ec1c08d15199e) (w 0x1c443b88391bba 0x2ac053886d0a92 0x2e7421081088177 0x2f60d38a230612)) (q (w 0x15ac61a86b71549 0x30633a81a10d3e 0x224a07dca0f1d29 0x22b46f282d5017a) (w 0x2f61e480031252 0x3664322864302a5 0x19d45628b6d15f2 0x2ec142807108c2))) (q (q (w 0x249414280c0823b 0x3a541d98bc48183 0x313425c8a0f06f6 0x222c07889751666) (w 0x4744288ddd0182 0x2ec38e8005017a 0x188c055809d0a92 0x273a05ec70100e2)) (q (w 0x1b6c15c8c6f0686 0xc2476985a10aa2 0x37743f08041141e 0x333c25d8939134a) (w 0x3060028d1301ae 0x175439e82450949 0x1bb41598ac50c7e 0x1cf208ec2850702))))))) (q (q (q (q (q (q (w 0x5c3328ec31c9e 0x1dc50783ed0766 0x1bb46ee8d151006 0x1b7436c838112de) (w 0x52e2a48ccf0976 0x344c00180c1023a 0x1b7436c838112de 0xb42060c549199e)) (q (w 0x30405e411d822a 0x2ac03880bb013a 0x3a541d980da813b 0x22d425c837b141e) (w 0x2ee4298cc7189a 0x35c49d80f11119 0x1c0431189230176 0x245c03888710156))) (q (q (w 0xb4205dc0a7013a 0x17c41688a71d16 0xc241f6817500ba 0xd8403b8a0f11a2) (w 0x25bc4298ddd0296 0x1b7437086d30702 0x344c06b8ccf0976 0x24cc05d82850a92)) (q (w 0x2ac04e891710e2 0x12b2038c0a700e2 0x27634d8d890c86 0x2ae05382d91145) (w 0x1c205dc2dd1111 0xb6440e40ab8156 0x152437683ca817b 0x2f419b81710ea6)))) (q (q (q (w 0x2ac19b818900e2 0x1dcc1168ac4817b 0x36641d3820314c6 0x19d45b6819315f2) (w 0xb642d688ad1152 0x3060f58329065a 0x2720a5c15706e9 0x36641d385510292)) (q (w 0x26c40c9818915f2 0x22a440e867516da 0x3040a582d9115a 0x229204ec54903d6) (w 0x2b1204ec09d05b2 0x2f404e40c18502 0x276055800500e2 0x2f624284910021))) (q (q (w 0x33c42a4836d187d 0x186c19341498d26 0x1d2435b8d7c82a3 0x1d4c0a441538cea) (w 0x1194140869e8293 0x154402485a10ee6 0x19d41758aa10bca 0xcb419488ad1152)) (q (w 0x11ac0f582d9073a 0x265c0618d048323 0x35c2558ae70086 0xd9401284d91982) (w 0x168423283d707a6 0x15241ce8e1f0aa2 0x52c095819108d6 0x52427181510a92))))) (q (q (q (q (w 0x10e038809d0156 0xa043d5864b1589 0x1240e787730f1e 0xe742268aa10bca) (w 0xcb419486751b32 0x1c402180ba8093 0x18cc02440ab814e 0x2d40a986751afa)) (q (w 0x140f58151053a 0x2ac0a484e30086 0x2b12021c071013a 0x12614083071802) (w 0x10c03882d9114d 0xd945e982c68087 0x25d426c863f0dc2 0x1c607886ed0e7a))) (q (q (w 0x276053804b0085 0x29e05388a305aa 0x2ae19482fd0695 0xcda05ac32d0691) (w 0x29c04e82d50fd2 0xc9467f81668177 0xd24069826f0ef6 0x177440e87ff0f32)) (q (w 0x2b7c56c82f90636 0x229444e828500e2 0x18ac45688611082 0x1c0437684e30176) (w 0x1b6436982d50086 0x15244ba86dd0956 0x2740788c4d06ca 0x2246934071814e)))) (q (q (q (w 0x15243a983371952 0x3ee1dc80fa8177 0x2ccc60a83b114ad 0x1b7436c86d301f6) (w 0x3ee6ee89750972 0x4ae39e8b43058d 0x52645a840f0bb9 0xd440a5c1710b41)) (q (w 0x295c2ff828508ba 0x5240cc88591072 0xf741f3812b05f2 0x1c41bd80bb01f6) (w 0x1b6437086dd0972 0x25d416a8c4d0da6 0x10c37684e301e2 0x1c6053809d0a92))) (q (q (w 0x2f8a05dc1e30239 0x27207dc2250442 0xb1a038c07105ba 0x175208ec73d0b96) (w 0x7842ee412b871a 0xb54420414986ba 0x36cc08e814902a3 0x1b8425d84b9071a)) (q (w 0x25d462686d30db2 0x15242d886ed01e2 0x4ae0e0812a823b 0x1c4021811d0139) (w 0x1b0415b4043814e 0x22540d383091bf2 0x23bc4958879126a 0x2c92038c043123e)))))) (q (q (q (q (q (w 0x12cc1a88329065a 0x37e40c1843b0696 0x27142a683090352 0x1d3c3fc83650c7e) (w 0xbac45685bf173a 0x22942d681a70ab6 0x229c43e8861113a 0x1403882db1146)) (q (w 0x21e45c8886e80e3 0x24aa04ec7530086 0x39aa053c753156a 0x10c04e80a71722) (w 0x100c2c3409d8ea6 0x16a436c818900b6 0x20c454e8d190b3e 0x251202dc5490dda))) (q (q (w 0x16c3a8892b03de 0x1c404e804309c6 0x16c720893480b7 0x2e44312405b8086) (w 0x23943a88a85175e 0x1524021805b11de 0x27c444a405b80e2 0x16e021805b00e3)) (q (w 0x16c16f80431d2e 0x27619489a880b7 0x156c053c47511b5 0x5262ad8594823b) (w 0x38ec3598a810695 0x119c2368b590f86 0x235c18681830292 0x23bc0c18879127a)))) (q (q (q (w 0x526021891f0086 0x16c30486f712f5 0x7ea0b3c1490e9e 0xa145a083cd0b72) (w 0x272c6d6419188ea 0x6d673481488343 0x224a0e7cba51ccd 0x236a08ec1cf023a)) (q (w 0x21dc23a84e31526 0x59c0da82df023a 0x4760a48e750292 0x47402d84e30e61) (w 0x162401880431d2e 0x2612018c05b023a 0x69c641405b821a 0x52625b84f0823b))) (q (q (w 0x18bc16a8c3b111d 0x5b20b3c9410c6a 0x6243708cbb1c7e 0x1bfc4c487531ae2) (w 0x140448c41b5821a 0x354441788fb036a 0x11842a88325065e 0x26e44478bab0e92)) (q (w 0x18c431a816705aa 0xc5c56941679152 0x73e3428b10836b 0x242a0f0c6cb09e1) (w 0x27ec264416782ce 0x12443488db88443 0x36a211ec2170806 0xed444642458612))))) (q (q (q (q (w 0x9be31f8c3a8497 0xa762bb85410b41 0xc8e26c835709ad 0x16821a0c57d1d65) (w 0x2d7a1abc57d1972 0x5b426d84a7018e 0x15dc25c85a102d6 0xe1c1c083571b66)) (q (w 0xa1464f40c7871a 0x31c191416b90c2 0xe3467f40c78312 0x227c68b8323018e) (w 0x229442083091522 0x218445888ad192a 0x31c681881c818f 0x1d54456828502d6))) (q (q (w 0x1c0c17088611146 0xc2416f82db0e0a 0x36a440e40c793e2 0x27c40b5c2db0612) (w 0x434168435b818e 0x24b446088f086d3 0x27b21b6c9211206 0x7ca1bacc35087e)) (q (w 0x5a46a982f1052e 0x12245518ebd012e 0x6142ca42f1831a 0x13dc2c083c4874f) (w 0x17c0f243cb89ea 0x8a21f3c5f70bea 0x4e2207c6c50da2 0x10860ad80cd05da)))) (q (q (q (w 0x93c124895b007d 0xf6c1f1835f0436 0x1bac2788ce70cda 0x108439c873b0d8a) (w 0x129a0adc0cd02b6 0xf8e203840d0ff2 0xf8c24d8ccf1cfd 0xf8e25c85430e2a)) (q (w 0xf8a230ce190e71 0x150c65043e38dda 0x56c112813888d7 0xafc18f415b819a) (w 0x39fc6d182ed0ba6 0x1b441ed83e10e72 0x56c27a84f30d8a 0x1c5420384bd193a))) (q (q (w 0x168c2cf849b08d6 0x1b14230415b8a86 0xf1c09683f087b7 0x1b8c2d885c30b8a) (w 0x1c5420687351cfe 0x1bbc4688886891b 0x4c24644a58006 0xbb418f81390552)) (q (w 0x1c5420387391b46 0x1c541ed84a50a2e 0xc7e24d81710a86 0xc7c28d86cb08c1) (w 0x1c540ad890f0512 0xc23585a302e2 0xc7e2a1859f0936 0x127418f815b100d)))))))) (q (q (q (q (q (q (w 0x56e00185430b3e 0x4e427980130789 0x351a176c2ed0842 0xbb617687390d8a) (w 0x2074589830910f9 0x334086813901f6 0x327417686fb1a86 0x129c2358171097a)) (q (w 0x10342cf85a3031a 0x56c20385430e2a 0x1bbc0ea873881f7 0x3ec4138157110e) (w 0x150c2d181710e2a 0x221207dc00308d6 0x209444f815705aa 0x167c2d1818d07c6))) (q (q (w 0x3ee07d846b0a86 0x148209ccb13104d 0x322c445415b82fe 0x67437142ed94c2) (w 0x17c168431f8336 0xf8e2ba80fa87b7 0x10864428003110d 0x118602180030fb9)) (q (w 0xefa235c3af09e1 0x18ec3a443bf8af2 0x11ae2bc846a891b 0x310a189c3130361) (w 0x21d429844a58af2 0x4460380db06ba 0x33ea253c0170036 0xc40f44ad8dfe)))) (q (q (q (w 0x1b742ff44e197d6 0xf1228bc6fb09e2 0x1a7a29fc44f002e 0x332a2e1c675050e) (w 0x1b144b845c58af2 0x78636281e08b97 0x13cc27b85110b09 0x46c089835c8a23)) (q (w 0xc3c17f8d9e8237 0xc4418488968c4b 0x20c441462b86a2 0x151c26b46338ffa) (w 0xc5474246359b66 0x1b3c36c8b628cdb 0x1b343708cd88d4b 0xab408980d48d57))) (q (q (w 0xd8427846cd897e 0x35e42d046db86be 0x1c941a4851d03e2 0x1cc651c801c8e07) (w 0x228439cc003113d 0x170623c85c08ef7 0x195e3d087e70cad 0xd223c0c6030ba5)) (q (w 0x9bc2e847938616 0xaf415c819f0d76 0x10946db426f8616 0x10c47a47a58806) (w 0x102415e47d18006 0x344c64280d70dba 0x1c94391851d0c7e 0xe92204c3810de2))))) (q (q (q (q (w 0x17ea08ec11d0d7a 0x1bec1da8199033a 0x10c21047d5909a 0x35443ee47e9910e) (w 0x1d3435b85511906 0xd8c2fb8673167a 0x66437e8369064a 0x66457647f58336)) (q (w 0xb6c3f847f9833a 0x540078019107f 0x1964408485b90b6 0x69c3fa87f09023) (w 0x1fd600a800f0032 0x22ae41e82d50fe1 0x20443ec87c50fea 0x17dc2fd821f156e))) (q (q (w 0x67423087ed0df6 0x3c00c81970332 0x1bb418f47f5802a 0xb643f8431f896e) (w 0x21743ed87f51167 0x1fd600a8019001e 0xc94461c3690fe1 0x3c0cd8019118f)) (q (w 0x66437d88d3802a 0x17dc339899291ab 0x23540cc819d0df6 0x4c23fac8530fea) (w 0x4c60ce8199002a 0x1fc246ac0031095 0x1fd409888db8dfa 0x6400a800f10a6)))) (q (q (q (w 0x169c245801c8263 0x1f1442c87570b82 0x3c00c86070c02 0x326c26b47f5802a) (w 0x1b1436987f50722 0x6400a800f0fb6 0x38a23fac40310ba 0x6243fa85ff089e)) (q (w 0x15442ad8817109e 0x6740cc894f162a 0x217400187dd0e02 0x54007801908c2) (w 0x12cc27f84e68feb 0x106e20f841a91cb 0xc943f88cff0595 0x66c58a87f5102e))) (q (q (w 0x217409888530332 0x54007801908c2 0xf0c46d85fe8597 0x6740cc884d0596) (w 0x6400a800f10a6 0x15446a887f08597 0x6400787dd129e 0x43435243c3802a)) (q (w 0xf0c42e831f0fe2 0x5400c800f0fba 0x640cc819b118e 0x231a1e1c015001e) (w 0x214c37d81990336 0x6400a800f0596 0x29cc2ea88508feb 0xf4a46dc4651d4a)))))) (q (q (q (q (q (w 0xa1423a86a10ada 0x180437587c510b2 0x5400780190c0e 0x2fba2b6c19d032e) (w 0xd2c1a786b3045e 0x195452a858f0b16 0x1f0c30687e50f8a 0x11d423385fd0fc2)) (q (w 0x15b43ec836b07a6 0x5400780191692 0x15b642e8855108a 0x152c6eb88db0b41) (w 0x6246a186cb082a 0x15b4427857b1312 0x6740cb800f10ba 0x130c1dd83950df6))) (q (q (w 0x1d5c752821c8b1f 0x65c00786010baa 0x25dc2b94655833a 0x19543ec8a1d11b7) (w 0x12ac20a8a671bae 0x26240c48d430d96 0x211400a8019109e 0x130c1dd86fb10aa)) (q (w 0x138c0078965102e 0x112451585510e3a 0x163c3858993129e 0x138c380881712ca) (w 0x214c37d87f90786 0x3c3ed81310596 0xf0e3fa8019002a 0x6640cd833b1185)))) (q (q (q (w 0x214c37d8225043e 0x6400a800f0596 0x264a165c3c3029a 0x3c0cd8019118e) (w 0x17a43398199002a 0x1d3419788208787 0x3c00c85510af6 0x33743f8458f802a)) (q (w 0x3c00c858f0cab 0x643f8458f802a 0x390a3fac015001e 0x1eec3e087ab031e) (w 0x63e42a88450752 0xa144288af50fc1 0x11c02681f91516 0xb543e28803031e))) (q (q (w 0x212c2b687f505b2 0x2d2418f86b90abe 0x66459f87490e9a 0x21742c7884f09c6) (w 0x1f6c42985e90786 0xb2c33981310bd6 0x63e00a800f0032 0x63c1e1c19911a5)) (q (w 0xb2c09888530bd2 0x205c22a87f0831f 0x21744c98b15064a 0x17a40c7884d08c2) (w 0x66c09882cb0ce6 0x5400780190332 0x1bf4730413190a6 0xc9419787f1102e))))) (q (w 0x54007819b0032 0x214c4c9818f8332 0x115608687f08597 0x182c347845d0ca9) (w 0x11843f687d5076a 0x87c33982cb10ba 0x214c00a800f0032 0x2cb8262))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,67),(3,9003096605238333579460),(4,1135026966690889852),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,6308716575),(24,9335079439123485098071),(25,66800826099900788803485832),(33,139102516093015),(36,508963386298875949),(37,1139537711398125655),(42,122607224676495),(45,1040449725517078711),(48,69822771817639228533178503),(54,262474119626695511910847709250),(56,12080578612),(57,69822882498108619129757831),(61,1013429776952729733),(68,9076883578784056991945),(74,3800421132487950204959),(76,62870046294216368882516103),(78,262470492037476332793527386156),(81,463922444504735782),(83,62128917299273),(85,483360),(89,515036255277526834930159779856),(90,4026925103),(93,74357461157846294518292615),(94,1085487370991116421),(96,62129655570477),(99,141304157642848),(104,9187550532977523703905),(105,14161494171),(109,1035947774888738918),(112,1085491218744901801),(117,9002970490152766840979),(125,1153060607929073883),(126,604181237950562666751932489876),(127,824257697989820468),(132,250089278182088114108220383238),(135,4169419077551936315397),(141,7932987261437885997188),(142,3726625148993387438100),(145,8302025743298779676831),(149,73753182891143744342892677),(152,109962102513766),(155,75566055071195379099197599),(156,963857187447734304),(158,9335115478367811158180),(161,7584178217),(162,6241632277),(163,8187772975),(164,1108007568553976006),(165,1013431976714698785),(168,1482915),(169,508963388580765758),(171,434207),(173,3557105681),(177,125359158239381),(179,876630),(181,136899801653301),(183,8191250673024489439367),(199,15503482943),(200,4169419077551936315400),(201,508963389520404559),(202,218259904036963),(208,279806489139381407342678802463),(212,119860593524918),(213,12215107637),(215,55530236583941),(216,10773348923201055662084),(217,626467786025566774630070681732),(218,563017031214735413),(225,810742502202318980),(226,344407132535435477895108587945753616744616),(227,1026919682362613892),(231,74357830281905344760897734),(232,981897982156111924),(233,6863013048721104756898),(234,12683837471),(236,2150158270771006118244577152696359),(239,8523220018653901873302),(240,134705074331846),(242,819750800968704134),(243,604184865318429859854844076052),(244,1035923583082487942),(247,508963389520404553),(249,102266259734690),(254,279808000370424893023302664236),(255,1108007568553975958),(256,12684369982),(257,279807395833728110513388732462),(258,1076480171736342663),(260,12684083248),(262,360328107061862407),(265,255044061170305523542269575212),(266,1769972931565568044),(270,9445746390018014355616),(272,414377898989232148),(273,1035941177416278159),(275,1841997539046645766),(276,623995533130310267332200071364),(283,62129655119919),(286,72846340956972236735357093),(287,604186074354943536044875063464),(290,6509994015),(293,7933005284633696059444),(294,633901773896676373164203933900),(305,594274089346039146732810502280),(307,8117526714682196795433),(310,549707643026093256057979797638),(311,8560320682276428357652),(315,3154370577),(326,837766848812695697),(329,9335169517714511872120),(334,8302021238599640678559),(338,11953940565911115702276),(344,62871669684270893737582734),(346,262463237818372264576912883718),(354,56630687899679),(356,76473782561670216290910256),(357,131402579255398),(359,1013431976714698897),(361,97926681115946059326627910),(371,981897982156013608),(373,508963389050642505),(374,68916151226370659038167060),(376,4888617854600751663623987992338568),(377,9076897086833086128283),(378,62126568210473),(390,3020234784),(393,88255274455431388676268036),(399,9335178536458236108963),(400,16912982196),(401,604184865318402917431044898984),(403,626467786062473783474191409321),(405,463926291117498400),(410,5132024103121443089838128984555683),(411,1139543211977121952),(412,12819284126),(414,1121513419298078868),(416,8302025738897511932049),(418,626473226745130295438434869281),(419,279256164997529617),(422,1035941177416278183),(425,80273342496835),(427,68010194853064910488985750),(428,32039670540121858879045636),(429,141304157642910),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(436,9076766462650871070886),(438,623994622598536329341751165000),(441,999912927468445831),(442,463918595811434566),(443,11953940561512800755716),(444,12027664488512367419398),(447,923348437818286213),(455,954875284611965060),(456,1026932878649892996),(457,1121517267924459668),(466,454910297112125460),(467,53332622835729),(468,12027736550504854511622),(469,12027736546106405347334),(470,110621214004751794283593791),(478,32040297616812779986280454),(479,9445746396616157946057),(481,135254359957567),(482,1035941177416278150),(483,1035945575865442438),(485,609136020496080754006604038278),(486,62129655382057),(493,74356280566225577106915463),(495,1652879341253935148),(497,1153060607929049303),(499,609138438975003871658447847592),(503,1044949476249313351),(508,8302025743298712887456),(512,15053020595190753755202),(514,923326993851793540),(516,69218862391205173286895669),(517,932334193106534532),(519,76171440408285519812329668),(520,986377388634980484),(521,119989023840511190087385094),(522,119860593524899),(525,51132458672198),(528,117661972725812),(542,4501510013224797978668),(547,4058707082415199346758),(549,7933005284632488460420),(550,62128246087753),(554,968356942811545732),(560,9334710100518767632471),(565,9076811512392852299977),(568,508960089911697440),(569,53331481591825),(575,53330475032593),(582,60480052248614),(594,9445746393866841956512),(595,4564081967666118052877509807964262),(598,118211594469559),(620,120960574849172),(623,72845455396146612939251857),(624,981902380739707084),(626,495452590235639891),(633,122060220711062),(636,1013428127551529110),(640,6510256181),(641,8892168410377017901201),(642,9076653868809680478247),(644,50583642497050),(648,74357203016031898994720918),(651,8781690632659889864870),(655,123314344747336099095494722),(656,29139809861649),(658,2535563671855448907461402672087084),(664,8892371098750475092164),(665,8449626716386238996644),(671,8486484173537817460935),(681,53332421566496),(691,10847149437785721085992),(705,3800484189480675614761),(716,12818227248),(727,1121518367436087446),(730,563000534983155748),(731,1008923424519667808),(736,5030641768988784073043443253059601),(737,508963388110741521),(738,9445746393866841620625),(739,77380587629359780612186260),(740,16912449588),(741,1153060609405583580),(744,1062977070777794724),(747,8560329682331609342039),(749,9335137994716411928752),(750,1139514621721690274),(759,11274715176),(760,91816603738182),(764,1071984270166769830),(766,55531042119757),(786,309517049860838085356178350126),(789,138550545088544),(790,9003051565391419875492),(793,810723254305456144),(794,604183958476455246671172452557),(795,454917444139106381),(796,1819512527668027438),(797,67627347927078),(798,990909025943101573),(808,13429788193594314358860),(809,13429734148748914294828),(811,307042076882518952194490089516),(816,77380587593335930254500013),(821,8043721778971679006760),(822,562979093835259945),(823,1135039063399170220),(824,70126147096801536703266948),(827,32038969428718725177180166),(833,279806487847956192647444594694),(837,752156666665238569),(838,131957436235982),(839,131957436039342),(840,131407076245678),(844,1031441426616492201),(850,138003138920510),(852,1085491218744918185),(853,117111747141780),(854,8389255239),(857,3154452512),(870,968374535534575763),(874,67077793439806),(877,74357129229031411410845828),(897,306291019551222707001529878401813383028775),(903,68726724976693),(905,6308732987),(908,74357940935341591244529847),(909,138555311210682),(912,563017031214809165),(915,68726725247036),(916,125908377215123),(918,454896551270432809),(919,8560329707623531749545),(920,44131105681782115089588256),(924,14228570199),(925,1153060608667254972),(927,463922444504735766),(928,9335097462319832473769),(929,29140078370836),(943,68726725238869),(944,53332153114677),(945,1769950938648330244),(946,1787965337157812228),(947,68727664771125),(948,1751958533056086060),(949,1823994134176776196),(950,7181320242),(951,1842008532686258180),(952,7748447747163028619411),(953,32038674249289998237229062),(955,74357498236005667501957255),(956,74357940935341590908985522),(957,14363033782),(958,4026925073),(959,139104663568468),(960,75264635322576059558822052),(962,26391030702085),(963,10810269458237556883522),(965,74357830281905344559308966),(966,604183655986723406334272274580),(968,9003056068993060839629),(969,68723637919792),(971,65894242622850079749456006),(972,123705862897680),(973,68723637968928),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(978,596758434119235746451376439470),(979,9482765963555997745204),(980,14352044320389790793794),(981,14499618272979467206722),(982,14794766178158820032578),(983,31133308234815860413349892),(985,3252549),(986,1157564204669861984),(987,252559716803036370987714134020),(988,62128715710511),(990,3252551),(991,3318087),(993,14942340130748496445506),(994,756685010740740136),(995,14610298737421724516418),(996,277332120402588641210264829996),(997,148568824826214598274355183622),(998,3318097),(1000,1139533859148005463),(1001,80273342496875),(1002,1044962120633180246),(1004,1026900988382969956),(1005,900800198816596040),(1006,954843394345042004),(1007,1134987379439861884),(1008,1080944183911415920),(1012,1139528365549494324),(1013,8032114009534794968867087099314217),(1014,963850593599782998),(1015,68723436593188),(1016,100065357119620),(1017,1035908187637710950),(1018,1491107),(1020,1071983719337214115),(1024,604186074244249544311061151885),(1025,810728206269186100),(1031,68727664844845),(1032,1139543212379906212),(1039,981901280825409620),(1040,711649014467035166),(1048,633901773527669425848631042248),(1053,8781695141208258961583),(1055,136898996650116),(1057,8892375602350102446216),(1059,486444288650321940),(1067,62129319952422),(1069,1335416),(1074,69218862368708617372147772),(1082,65894390187793823386845316),(1088,454900949786730537),(1096,391858250309730311),(1101,1085494518890438791),(1109,734167012603887668),(1113,92918531539076),(1114,76472860084835697019748486),(1116,262473816140686350512724017158),(1117,8523395679379461947524),(1118,2150098844208105591415721020260358),(1120,8892362091552025682056),(1122,1117012568181407864),(1124,1085493419378811013),(1125,3221479441),(1126,76473561164703736517214302),(1127,633901772974222054443910946856),(1128,3557163040),(1130,14228414551),(1132,1116972980930379896),(1133,2150173131189928875084353894891550),(1134,8560329705973257527462),(1138,51133398310982),(1150,1031448024156020871),(1158,8389484597),(1165,14026547294),(1176,13429788191944442880044),(1181,55528894308372),(1183,67077122302031),(1189,463922444504809545),(1190,463924093772251215),(1191,8389378110),(1192,9150598490336890331256),(1193,68725181653069),(1194,6308913214),(1195,5704687666),(1198,8302039248048467902494),(1200,860288145685758111),(1201,8389361724),(1202,83021986971678),(1204,9002970490153102114949),(1206,8744567407048492089396),(1207,139102919499972),(1209,60480052568134),(1210,120960574963893),(1212,1139547611097530583),(1213,1153058410315186389),(1214,76473561187226685007274180),(1215,73753182891143743537709225),(1216,8523427204579471057065),(1217,74357498236005668642955430),(1218,1040449725517078678),(1219,8389509214),(1220,1108009217821393055),(1221,626471413245770012427306827944),(1222,76473450434700800018342033),(1223,9003024534998502449353),(1224,9445818456959310102673),(1225,8389509182),(1226,999917328266420359),(1227,135120634412843012),(1228,990909029768831124),(1232,9445872508951536042172),(1233,139104663273524),(1235,62129319837744),(1236,262470492037476332793191841836),(1238,120960709206197),(1240,62129319952446),(1241,12080980020),(1242,426024),(1243,1044947826982305928),(1245,1384568),(1246,9445872508950931939516),(1247,53332622934047),(1248,563012082741321808),(1249,1108003719122149526),(1251,75264155684704446714396840),(1252,1013428126947205270),(1254,77380587593335931865440464),(1255,6308741171),(1256,9335052421375286984858),(1257,77380587633871626576699580),(1258,9445872500154973159629),(1259,382843355748802580),(1260,131407076188334),(1261,8389378079),(1262,75264155698215245596508328),(1263,563017031214342189),(1264,454896551270359060),(1265,113260906021007),(1266,905311496099233937),(1267,68723033915428),(1268,8389492796),(1269,8389361717),(1271,1098996520874180756),(1272,2039860),(1273,16711843924),(1275,53332153090118),(1276,8560320698775009566884),(1278,13540387581146570522690),(1279,2271904730338006202848682145497134),(1280,68725584339012),(1281,108307264643142),(1282,1098995421161226333),(1283,3221487647),(1284,6509953055),(1285,37480832969660160073408558),(1286,2150190453584585897409895756611588),(1287,1013429776953188487),(1289,262473514794756239832910438404),(1290,4612194984565687156772),(1291,8449527613002764886148),(1292,53332018855968),(1293,76473561146694288360972489),(1294,563005484866117705),(1295,9335137992517052792977),(1296,6510067760),(1297,463926291520200745),(1298,59380406575172),(1299,486444291267928132),(1300,55528894382125),(1301,8389607521),(1302,8389402709),(1303,636377653311096785368995504210),(1305,9298172442926566744188),(1307,454892702644117542),(1308,32988100558865),(1309,8389492828),(1310,76473634987712128990462130),(1311,9150598493085333971064),(1312,53332018872373),(1313,1153058410180968679),(1314,486444289657053225),(1315,1080989267109322861),(1316,633898146676441616215547707565),(1317,68727664943149),(1319,68725987065888),(1320,15053034108739421585474),(1321,62128917299217),(1322,454914145604223049),(1324,414377898519330836),(1325,454910296508121096),(1326,74357940935341591244529842),(1327,55528894382121),(1328,8412616116498780954676),(1330,1026930678417760325),(1331,563017029335531597),(1332,122060220711071),(1333,67623992074260),(1334,508960089106333764),(1335,67627213692996),(1336,563003285440069692),(1337,454910296977907782),(1338,508962286787174438),(1340,53332622876752),(1341,8560320698775009263749),(1342,53332622876704),(1343,53332018872340),(1344,222108462850094),(1345,53332488675360),(1347,117112082825397),(1348,8187994143),(1349,454892702174330888),(1350,68725651243059),(1351,563000534983155732),(1352,8389304373),(1355,9445854497302812434633),(1357,77380587588826834210037908),(1359,508963388110798895),(1360,495452589698629654),(1362,67077793439838),(1363,5030607103040759198264794079887496),(1364,12819210398),(1365,9076811512392852299974),(1366,1108009218089869510),(1367,118210789040275),(1368,563009333827960868),(1369,9003042553245503996109),(1372,33551491928950896100589612),(1373,8389304380),(1374,56630956449865),(1375,277331515939669825596911108140),(1376,563017030140862524),(1377,62129319985222),(1378,62129655570480),(1380,67627347927110),(1381,9445872500153832251552),(1382,9445818456959444705440),(1383,9445746393866908729503),(1384,9445818456958974943392),(1385,563017031214735420),(1386,1098999269653364869),(1387,117111142907997),(1388,508946894631018513),(1389,92368641335345),(1390,108308674134052),(1392,9445872513900143747260),(1393,4990042279903893563866238705385620),(1394,1080990368634101844),(1395,463918595878494230),(1396,9076843046387410083975),(1399,118211795779765),(1400,130303671771268),(1401,1013430327111630998),(1404,60480052568102),(1405,8560329696077853819015),(1406,963870386419851397),(1407,508940846780194848),(1408,131951059410985),(1409,1024085),(1410,56631627399206),(1411,463926292795432998),(1412,9335151509363249086587),(1413,8892371098750475092104),(1414,2251609936497483573855380341899308),(1417,4026794015),(1418,8389320735),(1419,16912924733),(1420,9335137994716412084412),(1421,68725315715103),(1422,1153058409375523029),(1423,959359089606967336),(1425,3557031967),(1426,2048766033420227578026672261546020),(1427,8486403092793753395252),(1428,364833905914200072),(1429,130303201681506),(1430,1080990366486618164),(1432,9445818456959444811983),(1433,8117526758669507674244),(1434,824251100920053800),(1435,262470492295739760873408970758),(1436,5192923329041194539364670300881056),(1437,4612194980714644938793),(1440,508960089106317320),(1442,91820294275113),(1443,270238519778336785),(1444,6510305342),(1445,123314603042287727034376258),(1446,436899197338517535),(1447,62126433837088),(1449,7932901679850289528979),(1450,307042076661112988414421516332),(1451,53332421550148),(1452,6510305312),(1453,53332421550112),(1454,477434892654231593),(1458,7382769695),(1459,7674777890300112208007),(1460,1139527817807634633),(1461,626472621212277855036726567032),(1462,62129320009798),(1463,633901773896676362161369235536),(1464,76473450434699699634307231),(1465,563012082741321796),(1466,16912310332),(1468,8389484636),(1469,968387732626989206),(1470,8389361723),(1471,68727060865116),(1472,8187682863),(1473,7932955736241568268438),(1474,6308634671),(1475,152464114619128787611424226927495105216528),(1476,307042983687519092713074475052),(1478,2271892347914856037619194541916176),(1479,2271892346101135253292025345753104),(1481,7181475876),(1482,68725651120160),(1483,68726255427661),(1484,56631425687559),(1485,463924644064911433),(1486,59380540940324),(1487,563005485335814217),(1488,463924644199129120),(1489,59380540940356),(1490,62128916963369),(1491,77380587629366377950486741),(1493,876638),(1494,770107),(1495,9335174032859749687509),(1496,1071983720276877513),(1499,67076719501344),(1500,68726255132717),(1501,8389091360),(1502,563009333827764284),(1503,108312969494662),(1504,65894242622850078675615876),(1505,68723436421151),(1507,414377900465856589),(1508,1040449725718405270),(1509,604186074354943536044875022504),(1511,74356870862035935812698271),(1512,118207567093831),(1514,1108007568553697430),(1515,32989308690452),(1516,7382483003),(1517,5719867316400044381368080465543180),(1518,76171329655755785862004884),(1519,9335137992517053128864),(1520,756691602843697184),(1521,77380587593326032837787810),(1522,68725651497020),(1523,1819512527466668073),(1524,8892375605650314944687),(1525,981902380337037398),(1526,968389382095954055),(1527,262471701406026817888745537580),(1528,50583642480708),(1529,9335151509363249086651),(1530,8892371093253386739848),(1531,9150670547930928717944),(1532,138553499295951),(1533,9445872508951535780027),(1534,67077793103919),(1535,463926292661289037),(1536,490925348289396781),(1537,14942340134597927993410),(1538,14610298741271156064322),(1540,8560226111637156855941),(1541,10847149439983603220486),(1542,68722698330144),(1543,1040453574143320214),(1544,42041825443638678169279933591151755396),(1545,56631426015279),(1546,609136625549358428175966994566),(1547,8892375589155761168519),(1548,594281344819665938696702656648),(1549,1044949476249747589),(1550,70126110207823587592184006),(1551,68726725247029),(1552,7674750867053080666247),(1553,138555311235258),(1555,999917328266616967),(1556,86871083065377),(1557,2150190454793806905467598824349700),(1558,72845455265533977341075596),(1559,1002757728983297929059017834500),(1560,32040113279991276967993385),(1561,12027664488512367419431),(1562,56631426162767),(1564,9150566960191495512184),(1565,68727664902197),(1566,1801456345166266374),(1567,9335178533710396661980),(1568,6510329941),(1570,9445746389468392456351),(1571,563012083211083824),(1572,262463237744567271133242507268),(1573,76473782561672966145056988),(1574,1139534415078654100),(1575,9445872513900143747292),(1576,563012082606833717),(1577,55528357437448),(1578,8892375604549394137252),(1579,756691605327175720),(1580,5838725142),(1581,1108007568553951415),(1582,8389402677),(1583,508960090515644448),(1584,7785431311700773118084),(1585,1035950523265114246),(1586,609136020496080754009288392838),(1587,9187514494832574906515),(1588,62129319976991),(1589,968384431474663519),(1590,110621214004751793209720892),(1592,4503205020737253030085446568378502),(1593,73753367372096930460377261),(1594,9003096605238333579428),(1595,1108003720128938134),(1596,9187509973085166887009),(1597,62128782958640),(1598,307042983687519092713074475045),(1599,20605305834443262574221866140749561922),(1600,1098999269787607236),(1601,454917444139032612),(1603,9445872506202488479932),(1604,968391031162069127),(1606,454914145604149268),(1607,9445818456959444656288),(1609,75566940623003906559590578),(1610,563012082606710825),(1611,1121517267790217349),(1612,8449631216137508806790),(1613,1810557),(1617,4026925087),(1618,1008928926910234782),(1619,29140078297108),(1620,9445818456959444811977),(1621,119859586490514),(1622,40134926172177),(1623,1024097),(1624,1031445275242807492),(1626,67627549253702),(1627,1031445275377049801),(1630,1040449725517054102),(1631,549711270947254738863902572686),(1632,1139534415078768836),(1633,69218862391226615509000252),(1634,1031441426750709908),(1635,1139534415078768788),(1636,76473782561666368001384636),(1638,1108003719927685270),(1639,1031445275242807497),(1640,905310946343420049),(1641,9335174015816044224660),(1642,1139547610426384585),(1643,9335174021313602404500),(1644,1098995421161300116),(1645,34087612186641),(1646,122060220711095),(1647,68727060881502),(1648,1139547611298930919),(1649,140754200355045),(1650,1013427027905642644),(1651,1108007568553951367),(1652,454916894383292489),(1653,122060220784775),(1654,999917328669073543),(1655,1121518367436087431),(1657,9187577559523157352663),(1659,9335137996365948010660),(1660,71637304344289428509073540),(1662,9335137999112780685444),(1663,10671546500),(1664,73753182900152593737752777),(1665,3557163039),(1666,3557179412),(1667,1139528917520589001),(1668,8560329692229227577479),(1669,1153045214430617760),(1670,138003609215111),(1671,90716488089668),(1672,68727060881470),(1673,1031445275242733716),(1674,1031445275242733749),(1675,14832083004),(1677,8302025738900263403679),(1678,491551),(1680,1008928925903593630),(1681,1153060607123661005),(1682,936859236700815493),(1684,62129789542417),(1685,8389115936),(1686,62129789599785),(1688,127008023060627),(1690,8892362086054467592393),(1691,1062977070777794597),(1693,6509994032),(1694,9150634525732254580777),(1695,6510067772),(1696,7933032307332180639879),(1697,1108007568822427798),(1698,905311496099233927),(1700,1139531666433941652),(1702,53331481927712),(1703,9076622340864584368191),(1704,122060220833975),(1706,1139534415213011125),(1709,490936345016475718),(1710,122603734704231),(1711,68726859505751),(1712,67077793480751),(1713,53332488675408),(1715,3557064724),(1716,8389492789),(1717,68727060865077),(1718,954875284611965093),(1719,9335137996365679403184),(1720,1153054010859307153),(1721,1139534415213011092),(1722,9445818460806795092077),(1723,1108003719927685303),(1725,995412079304810661),(1726,495452590436966473),(1727,495452590638293065),(1729,1324083581899038729),(1730,116560313360519),(1731,391853304319385607),(1732,62127776063527),(1733,2515298598550835422096582739853378),(1734,68727664771117),(1735,122060220211335),(1736,8187945039),(1737,1040455223410417811),(1739,1040455223679312073),(1740,7382720599),(1741,68010268423848631332905102),(1742,309519165997544756919495245870),(1743,262472003526792244406432153644),(1744,153825243944818340661019213899207897399302),(1747,53332622811168),(1748,6510051359),(1749,2089330845372795292462036887445508),(1751,152464114477142015958780081212700852887598),(1752,423386199231815687),(1753,1031444175731146949),(1754,8412679160296561352741),(1757,62129655373872),(1758,508967237542551600),(1759,1008926177124515936),(1760,262470492037476332790507159556),(1761,8389402718),(1762,122060220588179),(1763,454892702778335252),(1764,999917325514866823),(1765,67077793480783),(1766,47834259382345),(1767,12685050031),(1768,14942159958721828036612),(1769,13503521126143398363185),(1770,68725181481013),(1772,1085493418036633764),(1773,563003286044188703),(1774,120960574890117),(1775,8117526773515532419205),(1776,454917444138770437),(1777,9335065932723052249140),(1778,463926292795170823),(1779,328789163828871185),(1780,7584186415),(1781,9076870068535266394247),(1782,70126184003803232857030790),(1783,901179),(1784,508963389251854384),(1785,3136216737647807332357),(1786,2292187139941215088357867306467372),(1787,53332488618001),(1789,1013431976714641553),(1791,68726725271643),(1792,9445818456958035108000),(1794,9445818456959310471328),(1795,20771378196846996932004104412875571244),(1797,62129319952475),(1798,1108009217821417631),(1799,2150175606465544500002193808932908),(1800,393247),(1801,1139534415213011140),(1802,7342691439533838475398),(1803,1139534415213011077),(1804,12683968544),(1805,62129319927895),(1808,1044949476249747601),(1809,2150190453584401461496005454520324),(1810,508967237542346769),(1811,2150158270771006118243477641109550),(1812,1013431975908999293),(1813,8707908163813708046500),(1814,1085494517682479270),(1815,62126568210477),(1816,508967236401504301),(1818,436895898468458528),(1819,62129319952415),(1820,52232104517700),(1821,222108462866476),(1822,508967237945180222),(1824,16711991398),(1826,9445854496199138918472),(1827,1121524412534620260),(1829,1153058410315161801),(1830,68010121075103512023670824),(1831,851279296895164548),(1832,74357498236005667501695111),(1833,4564012633351515192303627590049927),(1834,1139547061609234532),(1835,981897982156275784),(1836,633901773564567401644704571412),(1837,77380587593332631719747760),(1839,905310946343395349),(1841,16711581748),(1842,905324141086933137),(1843,16712073328),(1844,16711942240),(1846,16711483432),(1847,32039854985043497655459884),(1850,16711745608),(1851,12215107647),(1852,53331615965216),(1853,307042076661112990063823175724),(1854,2150158270771006118239079124811820),(1856,20605326119331164229889256190315429929),(1857,508958990064410672),(1859,68010268698571504654073897),(1860,436900847075975229),(1862,9150242665829321703544),(1864,1130507972356915350),(1866,1044949476249747591),(1867,16644481144),(1868,1013429776953188485),(1869,1116972980796063751),(1870,720658413684662405),(1871,100067638419477),(1872,900818887225442325),(1874,954878033323925636),(1879,14905478176595635552300),(1880,9076748448252361490582),(1882,9335047913926496157736),(1883,436900846740561952),(1885,8188207151),(1886,68009715161141307633746065),(1887,9335065932723455115348),(1888,1040457422299799716),(1890,9335169515514951745656),(1893,1819512527600820256),(1894,1031441426817859781),(1895,9335047913926496256052),(1896,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f22b6c3b50ff1 0x1c8c5698dd30c9a 0x159476087d90692 0x253c3ee83110ad6) (w 0x215442281970006 0x1c2c429818f1326 0x6400a846110ba 0x214c2b6884d001e)) (q (w 0x136428e8726831f 0x4c4165818e8adb 0x20e430f87e08263 0x10243ec81a715a6) (w 0x200c15c82bd0d76 0x3c00c80d701e2 0xb5441e418f802a 0x1f1451188aa8597))) (q (q (w 0xd9456987e10c3e 0x147466184d90fb2 0x1f741888963031e 0x217438581970006) (w 0x3c00c801508c2 0x1fc408482ca831f 0x108c3ec87c51bca 0xc44385872312c6)) (q (w 0x54230885d0986 0x27e4459800f0032 0x6400a819d032e 0x23540c783c9001e) (w 0x65c715418f8262 0x1c0c14542cb833a 0x213c1a4817102fe 0x156c3a2879b0f46)))) (q (q (q (w 0x2fbc55c87c30aa2 0x2c1c32786810cfe 0xb2c3ec8d7f03de 0x1c8c47284230c7e) (w 0x2154422870b12c6 0xc3ee8311073a 0x6400a846110ba 0x27a442e428b801e)) (q (w 0x3c00c801508c2 0xd243a287ae8597 0x1f140f88067012a 0xa2c34a87e10c2e) (w 0xd941ea804507a6 0xc44165863f0baa 0x2144378819d032e 0x4c41ce80030fba))) (q (q (w 0x63c3ed846110ba 0x6400a800f10b6 0x34ac0ac8820812b 0x213c2d081710312) (w 0x139c28e858b0aa2 0x2a8435b86bd0e4a 0xd941e984650bbe 0xc44165863f0baa)) (q (w 0x2144378819d032e 0x118442e80030fba 0xe740078019002a 0x23942c58b8c82b3) (w 0x1f1439284e700d2 0x178c30b86b70d7a 0x56434a80950fc2 0xf4c1ea841d06ea))))) (q (q (q (q (w 0xb2c31f85d506ca 0x6740cb88510de2 0xc441ce8855108a 0x118442e80030fba) (w 0x4c40c787db0516 0x54007801910b6 0x38ec0a5879a812b 0x193c3e1884f1572)) (q (w 0x1c8c28e88e50b16 0xc4442a88450e4a 0x11942d68b9f1afe 0x54230885d06ea) (w 0x15441ce800f0032 0x23943278bee8297 0x1c2c39287230296 0xe7442a884506ea))) (q (q (w 0x9742d68b9f0622 0x118442e8d7f160e 0x52e0078019002a 0x1e3c27584b50ec5) (w 0x200c45c8d831b56 0xf4c012804505ba 0x9740f5814b07ae 0x16b46bf8b070c4e)) (q (w 0xc4414580950b66 0x21740c787db073a 0x6442a884508c2 0x17643808015001e) (w 0x13da012c85b0262 0x1bfc0868d5118c6 0x16e42b64095896e 0xe641e9414b86ca)))) (q (q (q (w 0x2543f84159986a 0x1fb43ee83c9031f 0x6400a800f0bb2 0xa471141f18262) (w 0x288c3968bb9160a 0x13dc3e28349072a 0xda408682d9064a 0x6640cd87f10dfe)) (q (w 0x1f7425b8855108a 0x6400787ed0622 0xb6441c425d802a 0x6415e87f1034e) (w 0x974145c015001e 0x25945bd425d8622 0x10541d78245102e 0x35246638545109e))) (q (q (w 0x543f68d07096e 0x1fc2165c00f0032 0x3c00c82dd8dfe 0xebc6084375802a) (w 0x15b600a800f0032 0xd2c0588c29109d 0x16042288121023e 0xf0c27b80550af2)) (q (w 0x1c542b684f1082a 0xc241658375063e 0x217468386ed011e 0x8640f8884904ba) (w 0x1f7425b8131043e 0x5400c800f0fda 0x47e68b84da80ab 0x64007818f0fb9)))))) (q (q (q (q (q (w 0x16641b4418f802a 0x21643fa82850dfe 0x14cc4fc86150f8a 0x66c02a8851031e) (w 0x17640ce8199032e 0x643f687dd0262 0x644558015001e 0x20f202ac015001e)) (q (w 0xfbc2f1415182a2 0x1afc42881ed0c2a 0x35c15c828b057a 0x743f089e5093e) (w 0xd240b88283050a 0xc94086830b0696 0x66c0cc86ff06d2 0x5400782d90f8a))) (q (q (w 0x38c15a418f8032 0x7c642a88450612 0x65c1be86650ba9 0x105210cc6eb033a) (w 0x1bac1d7856d097a 0x160419d425d8432 0x13cc25e84150517 0x87c10c825d09ee)) (q (w 0xa2c2794219844a 0x976112821f075e 0x1d345a48a291571 0x15ec42789cf175a) (w 0x2114112821f0676 0x1f642798551064a 0x4c40c7885d0432 0x66c0cc8369021a)))) (q (q (q (w 0x5400787ed0dfe 0x7340f8428b8032 0xe542ef8681160a 0xb643e284170516) (w 0x217410c87d90b5a 0x4340988055031e 0x66c0cc86ff06d2 0x5400c800f0fda)) (q (w 0x350c2bf833a831f 0x87c12e818f082a 0x66437f8369044a 0x3c3f6810d0336) (w 0x17520c7c0150032 0x6740cb86eb0cb2 0x65e0ce83350c52 0x275a0ccc67f11b5))) (q (q (w 0xd940cdc30901c6 0x2144548885d032e 0x1f140c787db0b06 0x4c42ec870105b2) (w 0x130c00a800f0032 0x5443f882b300aa 0x54007885b004a 0x374209400f8032)) (q (w 0x961d08764802b 0x13cc136845b02d1 0x37622783c480ab 0x165a098c6410d41) (w 0x30cc2ef415182ee 0x109c2d1418f8bc2 0x6762a085a2832f 0x150420a41f18aea))))) (q (q (q (q (w 0x6d43ec42198a8e 0x87e24e8122836b 0x13da112c1071391 0x3c1b0835f08aa) (w 0x1bec4d887f284bb 0x1b6a12ec55104ba 0x976007825d05ba 0xb74197896509ed)) (q (w 0x3c1b0835f04ba 0x1ef40c7425d89c6 0x1f62145c7c704db 0x29ac20442cb9382) (w 0x1f7466280d7062e 0x2ac406b8ad685bb 0x1f6432081a7108e 0xd7400187dd05ba))) (q (q (w 0x102c12e8beb06c2 0xb760078411080a 0x102c18fc25d09c1 0xcd60078411080a) (w 0x236423082dd0fbd 0x102c12e8beb107e 0x395c0078411080a 0x3c202840b0822)) (q (w 0x1c3429e81fc85bb 0x2b4c393869b035a 0xc5c3208b9d0e1e 0xfc423286110fe6) (w 0x1bb43ef808707da 0xd4c65887d909ae 0x395c1b0835f06ba 0x3c202840b0822)))) (q (q (q (w 0x12a20fec2dd0f8a 0xcee1f583f1010a 0x188446c84610a9d 0xd7c1ae86930676) (w 0x104472b825d17d6 0x1f1400784050816 0xb2a0fec1fd05ba 0xfb41f884650c36)) (q (w 0x7f466087df010e 0x395c1b0835f06ba 0x101420582dd0f8a 0xfc20fec00f0822) (w 0x7f43f98611010e 0x104472b835f06ba 0x1f1400784050816 0xc5f541fd85ba))) (q (q (w 0x1014205841104ba 0x7f419a42cb801e 0xd841ae8a8683fb 0x7f440180030fba) (w 0x1014205825d17d6 0x1fc20fec00f0822 0x27ac3ef42d785ae 0xd7426b8cc10a3a)) (q (w 0xb5c401800f06c2 0xb5e16587dd0dd2 0xd742ad8a050b21 0xb2c3ee86e906c2) (w 0x36fc23a825d17d6 0x1044202840b05ae 0x35f20fec1fd001e 0x35844d442cb8cea))))))) (q (q (q (q (q (q (w 0x14f429483050632 0x1bc40da42d795a6 0x200c23087df09ae 0xc3ee8361150e) (w 0x9745f581fd11b2 0xd7420884050816 0x14743b341b5801e 0xd745438803036a)) (q (w 0x1f7c00187dd06c2 0x102c12e8beb08c2 0x23640078411080a 0x11843ef870b03fa) (w 0x9745f581fd11b2 0x3c208840b080a 0x15f40c48372836b 0x9762bc8ce683fb))) (q (q (w 0x261a16ec57519cd 0x1c8a182cc7b0cf6 0xcd63d08d9d0632 0xb5a19dc0ef09b9) (w 0x19043858a3b1b96 0xae407281b085af 0xdce17d82a1056e 0xcae2d68c130655)) (q (w 0x28e21baca8d0e59 0x171c54d4185830a 0x73e1dd81ce8787 0xfbe66283810ce1) (w 0x350a204c28503e9 0xa143c944138afe 0xf401c833c88ab 0x115c6d94039896e)))) (q (q (q (w 0x12dc45d84f70a16 0x117427844618df6 0x13ca299c6fb0bea 0x305222cc45908ba) (w 0xeec555445d9ca2 0x1bd4075456d8df6 0x163e2a38e0481d7 0x166611d823306a1)) (q (w 0x3aa2dcc5b111b9 0xc443be40eb8976 0x13241b28e588b8f 0x15d46a144cb8996) (w 0x12243aa859e8bd3 0x1b9c2d887808bd7 0x189e2bf8db28c43 0xcea298c3b50a61))) (q (q (w 0x18744bc433b8706 0x19563728e548c9b 0x210a381c17919b5 0x254c2cb47278106) (w 0x2c9c4b947638a5a 0x22341c3837b1116 0x21d41d780108ecf 0x114421381d08f03)) (q (w 0xe1c67244518a16 0x1e6e58a88868f27 0x167c092844f09e5 0x26223d1c5791a16) (w 0x49427c47af8dc2 0x2c0c44247dd894a 0x1fe60c689908feb 0x205e08581011005))))) (q (q (q (q (w 0x382a410c589018d 0x1eec3de87ab180a 0xe544e182d0908b 0x211e2f085df0392) (w 0xa2e2388ba10515 0x1ff2136c26d0f39 0x1e0427b484986fe 0x12dc68381ff0afe)) (q (w 0x213e3a78a969097 0x396a425c1191095 0x44436d44998932 0x74208bc8bb022e) (w 0xf8c5688de31c0a 0x122424a81d08db7 0x1bfc08c81fe90a3 0x2b141168b9c90a7))) (q (q (w 0xf04644422d8c8a 0xed45b6888c90ab 0x1ba454b4859872a 0x217623a869a90b7) (w 0x1a82422c845031d 0x146438d427d84fa 0x742179c2f30dc6 0x1b8a28cc6f10c6a)) (q (w 0x31406484f50a26 0x118406786e28193 0x32426d84dd0a1a 0x16c437d86f1096e) (w 0x33e37d81ce8193 0x73e6d9865b000d 0x13da006c00d0191 0x1bec40183c1102e)))) (q (q (q (w 0x225c0ea873c88c3 0x18d60bb85930a6a 0x206a100c2010e79 0x1bfc27d471b93b6) (w 0x1bc41c848758232 0x136c21283e91157 0x29a440d43e989b2 0x230e14488ca9167)) (q (w 0x89444987fd1036 0x166c2ce86db0916 0x5422cdc44f0fd2 0x166c444851d08ca) (w 0x113c27981071036 0x165a0a8c7e908a2 0x222428e84650306 0x350a0a8c1511bc6))) (q (q (w 0x316a228c6ff021a 0x326c44b459b8dfe 0x5a20a8c1510b3b 0x54403848c78122) (w 0x1be40838d4291a7 0x52637c814891ab 0xf4a46cc7b305a5 0x19d471e48dd964e)) (q (w 0x15d42cd887c91cb 0x932475c7e90972 0x10342518cb70eba 0x234c4758715080e) (w 0x93644a87e90d26 0x101e26c88ab09b5 0x22ca251cb4f1369 0x31f2455c5510ac6)))))) (q (q (q (q (q (w 0xd942dd85bf0d2a 0x369c220851d09ae 0x12dc0bb85950b26 0x1fa4445887f0dda) (w 0x384c4444695912e 0x10641b88591110a 0x398c44a87e9083e 0x38421b8c365112e)) (q (w 0x54435888b384e2 0x1d343848673187e 0x398c44a832f0e96 0x1b6a475c8970cb2) (w 0x398c44a87e90312 0x742492c89711db 0xf8a493c57f0b02 0x22543f488890f4e))) (q (q (w 0x13e46f1492f9cc6 0x398c44a87e9187e 0x2e0c1928a209273 0x22242f181c910fa) (w 0x1fa427b8939072a 0x222249cce63112a 0x205c40d88c91412 0x22543f48939020e)) (q (w 0x34d476748179cc6 0x398c44a87e9196e 0x16c440b888c9273 0x1b5c36f86dd0b56) (w 0x1bac4d9823f0da2 0x8fe13886150cb2 0x19643758e190e79 0x1af42d58a2e902f)))) (q (q (q (w 0x13411387c09287 0x250c2ef85e1031e 0x164c35a843f0e8a 0x138c28e81510b2e) (w 0x222430a86590792 0x24e4442823f0bb6 0x1fa44c0888d03d6 0x54643e8e63112a)) (q (w 0x1c5c748874103a5 0x20f40a8873d0dae 0xc9430a86590dd6 0x2d142e7415190fa) (w 0x37420e9c6d71d22 0x7ec0fa879f0f0a 0x67c11584b1099e 0x173c5e58a2f06ca))) (q (q (w 0x1bac447887f0b9a 0x166a113c51d10be 0x164c2a882270dba 0x74c40b8ae10a3a) (w 0x21f408c815110be 0xcbc172832d1036 0xd441a782f9064a 0x185432c86eb0fd2)) (q (w 0x221411f85db1112 0x54673188951272 0x8fc2ed81831111 0x1af45e38dae83a7) (w 0x19cc4ec85df04a6 0xe541da86af111a 0x165c2af88ab08ca 0x21fc29780ab14fa))))) (q (q (q (q (w 0x2d6c34983c9111e 0x54473188950fd2 0x8fc2ed888903a6 0x196430a8939110a) (w 0x74e0148a1282a3 0x2cb2113c673031d 0x26fa11fc6731762 0x74c26446b58ac6)) (q (w 0x46440d41d3898e 0x1bfc08688468e83 0x1d3443e86b7064a 0x398c44a87e9154a) (w 0x1fa47678cb68f0b 0x74a40bce63112a 0xa2c6c586bd0b16 0x41c66841d388e2))) (q (q (w 0x2edc0e9874688e3 0x74e5ad828b0d6e 0x398c44a823f0fd1 0xe542ef423f82a2) (w 0x181413585fa8517 0x1a3c37d83b50b62 0x1dc1f6426b8d1a 0x18143c2888c8bf7)) (q (w 0x22ac52987fd1c42 0x224c73188950fd2 0x2a92346c23f02a2 0xd0c34f86b70b1a) (w 0x221447285df03a6 0xebc1da8817111a 0x138c447887f072a 0x224c2d983c90fd2)))) (q (q (q (w 0x398c44a823f02a2 0x1c545b741d38e3a 0x1ff4243849303a2 0x1a34529846511a6) (w 0x224c37587e91156 0x5443ae8895047e 0x74e44481d31cc6 0x464423824b09e5)) (q (w 0x206c43e857b0dfe 0x1d1c192832f0d6e 0x2f545e7424b8e9a 0x206c43e86ff0232) (w 0x1794192832f0392 0xe541da888d11ca 0x1a3666e887c8927 0x74c12585510926))) (q (q (w 0x1fa40a88893047e 0x1fa20a8ce63112a 0x21f4731889519ba 0x1fa442c855103a7) (w 0x398c44a81511116 0x222c42c87e8847f 0x92e731889502a2 0x78c3fe837f0369)) (q (w 0x22343708bcf14a6 0x211c27b8889124e 0x1bfc11281d3155e 0x4643a386b7064a) (w 0x92c3a6832f1036 0x398c44a87e9047e 0x232c42441d390fa 0x89427c881b03a2)))))))) (q (q (q (q (q (q (q (w 0x92e73188950fd2 0x206c2648e5f0ff9 0x2224504851f14a6 0x6d40d187a10496) (w 0xa140e481e303ea 0x1b7425e885f0bfe 0x34c402d82d90956 0x223c43f8bc9110a)) (q (w 0x19ec33e86731116 0x21f411f8bad0df6 0x1fa40e98b2d076a 0x398c44a81510d26) (w 0x22543f4887d021a 0x1fc63041d39cc6 0x4bc06b8a7e83eb 0x92e256887c847f))) (q (q (w 0x300a1bfc4031a41 0x5fc447887f08e6 0x126c6f1859e88e7 0x74c44988890f4e) (w 0xd2c2398a808927 0x15442498181111e 0x22343408745075e 0x398c44a87e9076a)) (q (w 0x1e0470a89d088e7 0x268c25b8d0709ae 0x1fa41db883d110a 0x25ca28fce63112a) (w 0xe540a8888b08e6 0x22543f483b5111a 0x147c6a444739cc6 0x29f42c988850a3a)))) (q (q (q (w 0xebc24981810a3f 0x1d1e73188950fd2 0x2224442818114f9 0x1d1c493857b1a0e) (w 0x398c44a87e908e6 0x1a5444244738ffa 0x1c74731889514fa 0x13f4445888d0b5a)) (q (w 0x16240bd858512e6 0xed444683af072a 0x206c3fe81511116 0x22543f4855108e6) (w 0x75439d46959cc6 0x1e040eac1710cbe 0x24bc24d8de30b52 0x20f434a88890f4e))) (q (q (w 0x206c1d781d31126 0x398c44a87e908e6 0x5ec2b1851e8d2b 0x1fa41d786950926) (w 0x11cc40d8e63112a 0x28243a0417b8ffa 0x16f43c081ed1a86 0x178c41e863f0cbe)) (q (w 0x222c1d784930b5a 0xed4446839502a2 0x1fa437f81d31126 0x7b6731889510be) (w 0x206c19982ab179d 0xa4414b8a0903e6 0x11ce37f883d04e2 0x1fa20f6c1ed10f9))))) (q (q (q (q (w 0x1146731889508a2 0x14740b88b870b2d 0x22c44284390172 0x11443c084171a0e) (w 0xf941ee8dc51006 0x21f423981ed0d5e 0xf2441e888f10fe 0x5ec24f80a5076e)) (q (w 0x19fc2d685e30392 0x25cc0e988930ce6 0x54444583af0926 0x1fa41da888d072a) (w 0x82a045ce63112a 0xa6404286af1656 0x19cc0e4808b0c3e 0x16b41ca89730bc6))) (q (q (w 0x22543f483b5111a 0x127c0a8888b1cc6 0x22e0e9889302f6 0xa6430f8d0f0415) (w 0x72458240a5810a 0xfd41b285ad014a 0x544445861f010a 0x127c1da888d072a)) (q (w 0x1fa40e9889302f6 0x1262042ce63112a 0x15ec3c0881b1166 0x20f444487a7125e) (w 0x22c0bd81d31126 0x29673188950fd2 0xa440f4847310f9 0xed41db81d31126)))) (q (q (q (w 0x5ec73188950fd2 0x13f455c40b9810a 0x2e8c3c081a306e2 0x1abc31f865f173a) (w 0x2e42ef8bad0ce6 0xe5441e887f014a 0x1fa41da888d0b5a 0x222c38e8e63112a)) (q (w 0x224c0bd849f02a2 0x217c045855103a6 0x36bc50c40a5810a 0x5f450488851b4e) (w 0x1e0440d84fd12de 0x20f4447887f124e 0x2eb405283dd0792 0x19fc340808b0aa2))) (q (q (w 0x222c2d683950bbe 0x1fa41da888d02a2 0x2e60e98e63112a 0x37841ac8187047d) (w 0x105c683837f110a 0x178c33f81cd0172 0x16b41ca888f0bbe 0x54444583b5111a)) (q (w 0x1fa404584ef02f6 0x21442f8e63112a 0x2162c480a507ca 0x16a43c081d51035) (w 0x1e9c4978de30af6 0x127c04580851112 0x1fa441e83af02f6 0x74c4498e63112a)))))) (q (q (q (q (q (w 0xbe4589881a810b 0x152c249873b0af6 0x1b6c0b884030cbe 0x22240e988930f4e) (w 0x22e73188950fd2 0x9c43df82270d61 0x2965898e111502 0x74c3d388ed1125)) (q (w 0x2b455340b99112 0x1ff45d1846306ca 0x294381863f0d46 0x1acc05c881b065e) (w 0x182c42f888d0b5a 0xefc2a48c1d0c3e 0x22c0e8843b0af2 0x222c1e484e3111e))) (q (q (w 0x126c497808502a2 0x224c3d386db02e2 0x22543f4888903a6 0x22ac620408b9cc6) (w 0x1fa46838885010a 0x29673188950116 0x1fa425e80850495 0x1d2a056ce63112a)) (q (w 0x2b40e840b994de 0x1bfc6bb40a5814a 0x29473188950fd2 0x31fc5d140ad90fa) (w 0x7d41f6836516ae 0x221444685ad17fe 0x1b7425f84b70112 0x121405686d30956)))) (q (q (q (w 0x21404580a50876 0x54444581d31126 0x22543f4883d10fe 0x84a042c71d1cc6) (w 0x1804067408b975a 0x157c2338a78814b 0x220c349887f1712 0x21f2056c71d010a)) (q (w 0x158c1ca881b10ea 0x12ac2c883d30aa2 0x2b431b852b0bfa 0x1fa464185bb0472) (w 0x2254042888316ae 0xeb43a540ad9cc6 0x2b435e8ce8819f 0x214441888b14c2))) (q (q (w 0x2660378098815b 0x5dc0c0881b0ffa 0x8e45c48b5902e2 0x16b45d181590b7e) (w 0x105c2128431111a 0xd941c884611006 0x136c26b8ad501d2 0x22144d184b71d9e)) (q (w 0x214441887f015a 0x225434987e91116 0x742056c71d1cc6 0xf8c36d881b03aa) (w 0x22243d389251bc6 0x398c44a87e9015a 0xea2056c6930e3a 0x11e1e983d9008e))))) (q (q (q (q (w 0x5462af84670b21 0x5662d388d30b45 0x18f20bbc3c11979 0xa0c2e3417b81de) (w 0x68e086887c8303 0x1bb42a68ab30159 0x152462780ac83a7 0x18d444486930f4e)) (q (w 0x74432c881b0e2a 0x3b3c0e980ad124e 0x74e2a884b70dda 0x33340e98caf112d) (w 0x35440d184b70dfe 0xc4468e41d590fa 0x22244c4881b03db 0x33340e9889703aa))) (q (q (w 0x12dc43e86ff1aa2 0x5d425141d38346 0x7560e988930622 0x22242bd818902b1) (w 0x1d5c0ea881b195e 0x75638e81d30e02 0x14741ca8a0309ad 0x11d462f85971156)) (q (w 0x74c44984b70306 0x225c04288830dda 0x93429f421383aa 0x62437d85a1084a) (w 0x12dc11289890af6 0x384c2a486ed010a 0x23945e88e36844f 0x118440d888d065e)))) (q (q (q (w 0x385c66380e9044e 0x75444b82131112 0x68c25b81d31126 0xd7a038c0710e02) (w 0x52467785af018a 0x68e0998b528293 0x74e2ba857903a1 0xe4a0eac22f069d)) (q (w 0x52625b8c970292 0x18603b83b900c1 0xde01b8431071d 0x3ada109ca250749) (w 0x12d46d042278ab6 0x1aec336423f8966 0x200421c424b9496 0x1c4c12f83de849b))) (q (q (w 0x15946cc894f019e 0x17c45e740cf8e16 0x13d427986e1072a 0xdb44a342918232) (w 0x1bf41dc87768533 0xe4e260877886e3 0x31ca1d4c00311e9 0x6d43f043ad8de6)) (q (w 0x1bf41e08776877f 0xf9629d8a3a87bf 0xb1a228c4bd1479 0x6f637981bd063a) (w 0x2ea18ec54d0e79 0x46440c40bb8dfa 0x11ce001886a88c3 0x36cc2e6449390d2))))))) (q (q (q (q (q (q (w 0xc48844998de2 0x10ac12644a39202 0x10ae21a84370862 0x36cc24c8cf90c41) (w 0x289a21bc6030b62 0x13fc4ff44c186d6 0x1d2412c86970892 0x1c745ba83490e96)) (q (w 0x258c3858c3b0846 0x4d406a42598616 0xd7417384bb01d2 0x102a277c38306f6) (w 0xb9a28fc0e901de 0x21b22d7c5410a8e 0x1fec0bf85af1506 0x206426c8cd10a3a))) (q (q (w 0xd7415684ee8b77 0x2c7c40c85bb0706 0x1fec56d877c89df 0x206458f8cd10622) (w 0x2f24435804310f6 0x16ee43b82db10f2 0x38b42dd809b00c1 0xc2c5de409b9032)) (q (w 0x21bc16a864110be 0x178e43b83650702 0x1194302813110dd 0x2b6c2f183ed07e2) (w 0x175c436413190ee 0x1dc098860b1136 0x10c43d83b900e6 0xb6c43c8bc910d6)))) (q (q (q (w 0x2f24435809b09de 0x26e007881910d2 0x1fdc419860b182d 0xee41a88283050a) (w 0xb4436f83708263 0xd2c58083250c16 0x1cc0f186fd06a2 0x59428d41318262)) (q (w 0x8140b180bb02be 0xfc436b86df0dba 0xdc474a85f90b72 0x57e03b81e30772) (w 0xa7c15c85c70ff9 0x2c041a4832505a2 0x1bf4039815f0c16 0x4bc06b806103c6))) (q (q (w 0x20aa030c07702e2 0x127449d8e950c0a 0x60c0bf88290fee 0x4bc06b80611036) (w 0x1dc1dc813102e2 0x62414e40618622 0x760bf801c80e7 0xd0c1ba81451275)) (q (w 0x202c31981a703f6 0x20c00e872902fe 0xb541e4806300fe 0x60c5858dbe803b) (w 0xd7c2028411077e 0x4bc07480ef0a3e 0xfc200ec171003a 0xd7c1ae83bf0c16))))) (q (q (q (q (w 0x57e68b8ddc8263 0x57a0b1cb0106a1 0x12441fa41658622 0x6c1b8c37b0687) (w 0x1b240b1860b0112 0x334409a818917ba 0x3a415680d5025e 0x1c740b281310976)) (q (w 0x3c37e81050622 0xc4400e83508b73 0x9441388105001e 0xdec26c84350866) (w 0x7ac39481c700ee 0xb54190812f00fe 0x35409981f30e3a 0x41415681df0976))) (q (q (w 0x345c07e41c7801e 0x71c00d80890d92 0x742dc8163025a 0x3541888cd1026a) (w 0x4c25d80e9055a 0x4b600786fd020a 0x74096815f0e61 0x53416a80610622)) (q (w 0x16e2096c00f020a 0xc4400e812d0106 0x41416a814d00c2 0xa0c3be401d801e) (w 0x1b2436e811e80c3 0x13bc58f85bb0112 0x217c43581e30616 0xb5400e82d90136)))) (q (q (q (w 0x53426186fd1792 0x26a200ec00f020a 0xd2c3958257083a 0x26e5ca8b7d06a2) (w 0x19640038d7b1021 0x2ac6a689a8823f 0x31b421189fc8157 0x13fc38589630e46)) (q (w 0x253c224870b0e4a 0x185409e412d9326 0x1bc4649413d8cb2 0x378c1dd868c82bf) (w 0x199416441638b42 0x80c05c41c78dd6 0xa040e38a611116 0x19ec38487111352))) (q (q (w 0xcbc3a6874b0cfa 0x2eb440d8de3082e 0x15442bd857903a6 0x1c4442887f111e) (w 0x1ee2f4807a8173 0x20f405c88bb02c6 0x8cc3914163810a 0xf4a0e3c30f0692)) (q (w 0x1134220865306de 0x356a0e9c6310f86 0x94620d8a3b083a 0x74c220820d0ec9) (w 0x139c25984b51352 0x367c3f3898709da 0x74e3cf87a10f3a 0x8364a7825f130d)))))) (q (q (q (q (q (w 0xa0e2a085471189 0x3afa164c6e519c1 0x15ec429436f8a92 0x10ce2bf88d48837) (w 0x286a0d1c2af0345 0x62c75e44358dd6 0x13be30d872e89db 0xda2095c6f30255)) (q (w 0x12f416e43698dfe 0x87e0c5821e85bb 0x213a1e1c7510785 0x1bfc5e745b98dca) (w 0xc76376831c8b77 0x195a2f1c6eb1315 0xeec29945f18c5e 0x45e37d81168a67))) (q (q (w 0x2ce22fcc6310f91 0x13bc19346218ea6 0x129e20a84a6864f 0x394a217c42f0f49) (w 0x1bc41914115822a 0xbc62be82f08647 0x712277cccd15c5 0x2e4c0d041c58dce)) (q (w 0x26e5bc809a8343 0x34da2e0c1eb0b81 0x131460f85b50c7e 0x16a2262c30b06ca) (w 0x9841f346338eae 0x118a1f3c6af0bee 0x441df44638912 0x1db403686c28c6b)))) (q (q (q (w 0x1004385833480db 0xc6618c89e8866b 0x2946cb837d094d 0x18de34985d90a62) (w 0xd7c1b084ad0fe1 0x27a475d8d9c895b 0x18f6385856b0aca 0x13fe38684ff0e49)) (q (w 0x174a32bc46d1c69 0x260a346c605070a 0x1a5637d85b10c0a 0xf9a34bc753190d) (w 0x17d40e081b91d4a 0x1c63a85b10df6 0x33ca0dcc6f30c02 0x65c56746a38c26))) (q (q (w 0x10c47c41978af6 0x1bfc45346af8006 0x122c2bc85a08d93 0x13c424783c48db7) (w 0x1b3c201859f1a1a 0x5044b1470d8db2 0x10fc4c3413f827e 0xc2c1a844418882)) (q (w 0xca431e8cde8e27 0x10c434472b9a22 0x97c2f2472f90f6 0x15dc0ce425f84b6) (w 0x1cc606b8d04833b 0x169a30ec61d19e5 0x16a23a0c5a3084e 0xb6c45847478a8e))))) (q (q (q (q (w 0xfac2168c1c8ebb 0x87610e88428edb 0x1dde25c8541199d 0x1de603c806f0fbd) (w 0x15fc27d887508b9 0x25d23c2c4bd0df6 0xd423d2c4b90a82 0x12c459b47c982e2)) (q (w 0x1f8626784c9095e 0x157c359830d0155 0x9b2055cc410306 0x108c1ac426d9bde) (w 0x20061b584cf074a 0x2e7c29b86bd14a9 0x9ee13d8c0c8a6f 0x222a40bc0711109))) (q (q (w 0xfb430a8395160a 0x2ca41eb484387ea 0x2a243d68c3c908f 0x1ae41ce82510cfe) (w 0x18aa424c4b50966 0x5c424e87fd0512 0x171a315c1590b3e 0xd64674484f8512)) (q (w 0x1c44428a73088a 0xf3469680650c86 0x223c23a8191021e 0x225c3f480851106) (w 0x2002087ce63112a 0x19c032812f01ae 0x2e466e419180c6 0x398c44a87e9010a)))) (q (q (q (w 0x35c17640b9912e 0x11a40318191025e 0x2e41ca83d314b6 0x223c1b5810d031a) (w 0x1fa404288830b66 0x22247318895112e 0x22543f48817021e 0x1fa205cc8971cc6)) (q (w 0x398c44a889700e2 0x22141b58ad8821f 0x220c05c87fd021e 0xb8a05cc897010a) (w 0x2e673180b903d6 0x2e443f888f05ad 0x19e40e585e08173 0x6461c484d8821f))) (q (q (w 0x1a8a14bc2970a05 0x10a42e842ed8dce 0xe262b089a886b3 0x3022222c0b91125) (w 0xedc3c088030922 0x13cc6a184bf03ea 0x370a248c83d09ea 0x1bc463a45038ab6)) (q (w 0xeec2bc8cdc8cf3 0x222c05684448d47 0x1ff40c68162888b 0x21444188930b82) (w 0x1bac73188950fd2 0x58c2f18b1882c7 0x4343518de3088a 0x1bf473188950fd2))))))))) (q (q (q (q (q (q (q (q (w 0x15ec38d416383d6 0x1c43fa44458aa2 0x1b9e4448163112e 0x1ff428e84a10b41) (w 0x1d5c188818112c6 0x58c44b818902b2 0x2ec401471b9cc6 0xc9407780e90dc2)) (q (w 0x15dc4a787930a32 0x1c6c2a8895d0afa 0x58c44b8b151036 0x1b9c4438003110a) (w 0x1c43cd45199112 0x1c6e0c087fc8dcf 0x1e6e077812f00f2 0x10f23facc9b09b1))) (q (q (w 0x12541cb85a10aa2 0xd941c883d50a8e 0x1c2c09780630fea 0xc9408a82d08723) (w 0x200c09687fd03c6 0xe4407483110302 0x203c00e88830f36 0x1b9c40d81050312)) (q (w 0x21fc4478071110e 0x224c38586fd0bb2 0x225c28c888b0172 0x2e3208ac88902c6) (w 0xf4c50e80690882 0x105c4418a6114b6 0x13cc0e88395076a 0x43435184450bd2)))) (q (q (q (w 0x2e408a88850842 0x58c44b85191116 0x1bf443f888f1112 0x4564428a2d0173) (w 0x2ae055818316b1 0x45444b80851106 0x2e4442887f111e 0x156c6e18896822b)) (q (w 0x58e03888870fd2 0x398c44a80b9022a 0xe246ed40b9936a 0x5f45a68bc30ec6) (w 0x17c16c81e8822b 0x337427a86e106d2 0x2e410b8aa9021a 0x2ae20e8c6ff029a))) (q (q (w 0x168428e8b7d14ce 0x71c38187fd031a 0x217c4c9894f0ad2 0xb64385832f10fe) (w 0x17a442880b9111a 0x1bfc08684f50956 0x373c103829a86d3 0x2b8435885cd0baa)) (q (w 0x29541b28a6112da 0x14746f18459098e 0x1e9c4418d710b3e 0x1b741b48897010a) (w 0x214436c86cb0956 0x1a4c08685e909ea 0x7460e885890dfe 0x225c3d388eb0159))))) (q (q (q (q (w 0x15442c48693088a 0x3840e140ad8af2 0x37641be88c9047a 0x2b40e840e18c2a) (w 0x2146ed8896815b 0x4520e8c0ad1112 0x105c5c7827b04ee 0x187c3c0859710be)) (q (w 0x155c24884f31a86 0x4340e885510ac2 0x1a4c43f888f107a 0x14b41e4817d0dfe) (w 0x2b44448085112e 0x7462338594822b 0x28246d4822f0115 0x195c5a6887f065e))) (q (q (w 0x223408a888302fa 0x158c05688890172 0x130c21080ad1112 0xe542a88cdc8117) (w 0x2e444688e51362 0x22c4498421065e 0xc94148408b8986 0x8941ca8b2d11ca)) (q (w 0x2e444686930af6 0x15442cd40ad8dfe 0x1adc1688aa50dc2 0x4142f285df0392) (w 0x1a4c59686ff111a 0x41427941158172 0x22242a88c40840f 0x206c2618421015a)))) (q (q (q (w 0x81c21040ad8116 0x2b4045881b0986 0x23941928114815b 0x223421080ad072a) (w 0x22c40d84c30172 0x283405f86c2815b 0x36345be84c90b5a 0x7c445885f1086)) (q (w 0x187c1ee870b0a5a 0x225c40183e10c2a 0x214613849103ea 0x223443f888f107a) (w 0x1bfc05688930172 0x22c40d810509e6 0x7e2cd84ab1b8a 0x21fc44780ab10bd))) (q (q (w 0x130c210801f1106 0x168200fc88905b2 0x56442887530b3a 0x41400f85e90312) (w 0x2b4449808b1036 0x7e26184210dfe 0x15442bd8c411111 0x206c2618421003e)) (q (w 0xca40a9401f8116 0x18aa042c2eb0c7a 0xc4404288831a2e 0x1fa444b888710fe) (w 0x398c44a888500e2 0x225c385888d1aba 0x1c43f487571126 0x2167318895110a)))))) (q (q (q (q (q (w 0x206a045cb2d1abd 0x21444440ab962a 0x1fa444b88870116 0x398c44a888500e2) (w 0x2be428286c2810b 0x326c667408b8b5a 0x221c272808b1116 0x22343a48325130e)) (q (w 0x1fa444b870b0172 0x225400f888500e2 0x171c240408b9cc6 0x1ec43e7823305a6) (w 0x9446cf87a90632 0x22c4418b271afe 0x36643a4856b065a 0x21fc4478def130e))) (q (q (w 0x225c3858887111a 0x225444280710fd2 0x2142c486931cc6 0x2122045c0b9003e) (w 0x1cfc4a586bd1732 0x360a056c87f111e 0xf5c3fe8b0700d2 0x168423284a105a6)) (q (w 0x1e543d8851d0312 0x18943e187a912c6 0x94405685510aca 0x21fc4478883164e) (w 0x1fa444b8b151036 0x1c44438e63112a 0x19fc340801f110a 0x38a2034c0b9111a)))) (q (q (q (w 0x206c4a785510312 0x22543f48897162a 0x2b603888871cc6 0x333c5f7880f1115) (w 0x258c28e85290a7a 0x1c2c43f888f0622 0x225403887e9112e 0x126c05687451cc6)) (q (w 0x22c340867f00d2 0x7c0428885111a 0x58c442408b8172 0x2fe7318895003e) (w 0x135c3b3898f00d1 0x147404586c5110e 0x2fc444831112c6 0x1fa444b80b9010a))) (q (q (w 0x2214731889500e2 0x23744414069803e 0x25742d084650936 0x62426b836500d2) (w 0x206c18889630a3a 0x222404586c5162a 0x221c05c8085017e 0x221403887e9112e)) (q (w 0x1a67318895003e 0x225c44381050155 0x7c44280710fd2 0x1a60348e63112a) (w 0xc44038c09b0b2d 0xc4439540858a6a 0x225c443888d10fe 0x221403484b70fd2))))) (q (q (q (q (w 0x225405c8893003e 0x234c1f6408b9cc6 0x1c6a04dcddd0706 0x200c2698d45031a) (w 0x217c04d83ed01fe 0xe5459386a903ea 0x221c25d80b9107a 0x225425b87e9112e)) (q (w 0x12e404588511cc6 0x26e00f888500d2 0x72416883250159 0x7d4460888b160a) (w 0x12ec37086d3107a 0x26c25c808b10a2 0x221403480b9111a 0x13442d040ab803e))) (q (q (w 0x6043fe818d025e 0x225425b87e9112e 0x13fc5c640ad9cc6 0x10fc20c83110302) (w 0x2b403183d707aa 0x2ac441894b0aa2 0x223443f888f136a 0x225c44384ab0172)) (q (w 0x398c44a84b70fd2 0x22c42886930b12 0x7c44280690972 0x594441408b8136) (w 0x22c07a80ff15ce 0x221c25580b9111a 0x1a425b87e9112e 0x398c44a801f110a)))) (q (q (q (w 0x7c05f8888803f 0x1a60148376803f 0x1e32045c64904f9 0x1ecc1bb409b81ae) (w 0x2b61278af08157 0x21f205cc5e31341 0x116c111401f803e 0x2fc20a8780817f)) (q (w 0x1d4c4e640ff88b6 0x16541178b0c822b 0x2e145a480271b4e 0x5f41a78b1316ca) (w 0x152c5f54153865e 0x97400b41598a86 0x18041d6416385ba 0xc47b41658b62))) (q (q (w 0x1d4c4ea417d8086 0x4bc04082e2840f 0x88e65a8aa48103 0x331c70b80e9077d) (w 0x151c0c8422f896e 0x97608581768323 0x9de48980031205 0xdd213dc3651445)) (q (w 0x17ec1df427d8a3a 0x2662169cd31076a 0xda607883198a8e 0x14602f805107d9) (w 0x44c55785e90f01 0x15d465441138dfe 0xdde30587d486eb 0xe26484800311f1))))))) (q (q (q (q (q (q (w 0xc544f482390579 0xeb6016840a8723 0x24121eec6af1211 0x1bfc42544158fa2) (w 0x5f60be89068843 0x228c06886731abd 0x22c445086030b62 0x6a2068cce31042)) (q (w 0x11740bb44459a36 0x3ac21b41778782 0x1fc406481a91b66 0x12dc0bb85331082) (w 0x1bdc2d8860305c2 0x32401c8a7a8193 0x1d6a01cc6030b62 0x2a444f840c99042))) (q (q (w 0x22c40688039113e 0x27746de889c81a3 0x218414284c30ef6 0x1d3c4568c7905c2) (w 0x34467187511146 0x714053889c81d7 0x16c437b89f10566 0x156c3a788ad05c2)) (q (w 0x3ac44f80391142 0x34467187511146 0x18e476540398c06 0xe4c00d40a78d66) (w 0xe616d803881a3 0x196c1558a5d0021 0x3ae5e581f30386 0x420bbc75107c5)))) (q (q (q (w 0x1aec61d41c58716 0xe2e548889e8557 0x228a0d0c32f0341 0xa140188cd51a76) (w 0x21844568c951162 0xc601c88a505c2 0x49c1f883830369 0x2f241da8d310216)) (q (w 0x33340d441b58c1e 0x35c083843319a6 0x228c12289e1103a 0xc2425b86f7175e) (w 0x22944308c951162 0x114404d41a98072 0x179c52f829f13c2 0xc2425b84f7199a))) (q (q (w 0x22944568c951162 0x20746d488a28137 0x26c0858107045e 0x228418481b50352) (w 0x27c464a88b10062 0xe445286f70dd2 0xc61708861115a 0x391404dce9f0239)) (q (w 0xc444f85d90e0a 0x325445886e505be 0x27c41708861115a 0x227208ec039114a) (w 0x2184452889f0136 0x16ac56e83f08137 0x26c4e383b50106 0x27c443081a705be))))) (q (q (q (q (w 0x306204dc039114a 0x1b7427884f7024e 0x49e37b89c7076a 0x1ffc0938de71139) (w 0x47452187510136 0x325414288b10dca 0xb8443089f1034e 0xc401c88a5115a)) (q (w 0xc444f80031142 0x26e02088b88063 0xae2018c2db0061 0x1ec2d0411d8556) (w 0x49e2bd811900f7 0xb9a0d4ca9110d1 0x9f413341b5892e 0xa8417d872c84fb))) (q (q (w 0xe4e3208a148557 0x69c18b80e30579 0x87624d821c8783 0xb2400f83c10eb9) (w 0x227c17082df10c2 0x1d544bd82db114a 0x182401c86f71cd2 0xc2c13e40398062)) (q (w 0x1c2c51580388783 0xe416488b08073 0x74a018c2db0062 0xb2621e8039872e) (w 0x21221bc1831431 0x1ba4640408589fe 0x11464ef8e06887b 0x16a222ec10b077d)))) (q (q (q (w 0xc7a233c5491062 0x152400880170036 0x117445d431f8a96 0xf0c094846688bb) (w 0x117408088ba88cf 0x12060838b7a88bb 0x19045de814b0725 0x2660c380988297)) (q (w 0x21a21c9cae915f5 0x26a21b5c86706d6 0x3a6460d449185fa 0x120c507879689a7) (w 0x2ba41f844e5891e 0x445e043b98772 0x1466188887a8a0b 0x2dc0588243011d))) (q (q (w 0x6c00b8634811f 0x141600b85048487 0x14ce2a2854d0485 0x90a068c2af01a1) (w 0x106435042af891e 0x30043914557948a 0xd941374561862a 0x44427a426f93ae)) (q (w 0x1d443834595897e 0x6b45ce459d8dca 0x2c1f741ad8c8a 0xcf40fa82df1bda) (w 0x1ca41c086190062 0x1fec427887685bf 0x2ab219ec49d0936 0x15fc09b43ef8df2)))))) (q (q (q (q (q (w 0x36cc26b4137897a 0x5be0b783c68bcb 0xb9a240c3af0901 0x44427945e787c6) (w 0x17ee1d78d408223 0x54a301cd9709a5 0x21cc43181538ac6 0x183e001872e8c13)) (q (w 0x5fc5dd85991b3d 0xe45f746258846 0x18945d6817f0b32 0x30ec0a389630846) (w 0x1e94385801f0616 0xb9c43387fb09fa 0x168424a849b0942 0x21ec2d7887310c6))) (q (q (w 0xe64368189066e 0x74c4ba8561003d 0x373435686c10956 0x1e3c2b345618e16) (w 0x14a42b3c7ab13fe 0x21ec349887310c6 0x189620b8189066e 0x15862b0831113d1)) (q (w 0x258c6c6894b019d 0x15842b386250966 0x1c2c349887310c6 0x253c194832d082e) (w 0x62419b887b130e 0x2c7c04d886e819f 0x146400f80e101ae 0x219c1b48319003a)))) (q (q (q (w 0x253c430832d019e 0xe42a8857705ce 0x21ec2d7887310c6 0x764368189066e) (w 0x340201cc3810645 0x190443786f10b62 0x25d400f409b8c7e 0xc8e28c8962819f)) (q (w 0x1c7428c45618a3a 0xb9c2a58e048acf 0x15e42f5462595a2 0x81e24a82068bd7) (w 0x2a3a315c55903a1 0x2a3a31ac30b0a6a 0x1e045bd463d8616 0x191641c841305ce))) (q (q (w 0x2182357c1871d39 0xb9a322c6450232 0xaa400f46e78b02 0x329c73e82b88553) (w 0x95e1a5835104ae 0x6420e7c6f1039d 0x2e0434f419181de 0x3a0c1a746f78cfa)) (q (w 0x250402188fa869f 0x1b406184ea8e0b 0xf443b2825f047e 0x1fac3908c47079e) (w 0x19f45c08bfd0dee 0x194226870b0422 0xcd2108c00500ce 0x367451d81430a7a))))) (q (q (q (q (w 0x50e002844d0422 0x1b0c1e686410329 0x1e7c3ce876b0186 0x83427483cf0116) (w 0x12cc2b284e705d6 0x194385814307fe 0x2f22045c00500ce 0x3c400f40c38216)) (q (w 0x50e163801e81e3 0x7a079c2b301e5 0x3b400f40e781ce 0x656160801e81db) (w 0x7a108c2c3003d 0x1bd400f423f8dde 0xb0e379801e8583 0x7a163c2d5003d))) (q (q (w 0xc6c00f42a7854e 0x7060e0801e85ab 0x70a171c2b305c5 0xacc19041c38566) (w 0xafe15f801e8637 0x7a190ca87003d 0x177400f433595de 0xf46599801e879f)) (q (w 0x7a1ffcd15003d 0x1dc400f44e99aaa 0x1596159867089d7 0x36122eec9ad003d) (w 0xacc6e746718566 0x1bbe1598bca8d87 0x3a820d9c2b30365 0xacc2f146f38566)))) (q (q (q (w 0x12e159804a8bc7 0x7a095c12b003d 0x3a5c00f46f597c6 0x1c6e1598e4e8e0f) (w 0x932215c2b30855 0x6f400f424d8566 0x1c8e3d2801e837b 0x2e2070c2b301c1)) (q (w 0x6e400f40b98566 0x3ae15980ea8373 0x7a040c2b30101 0x59400f436986d2) (w 0xe61598038803f 0x596480803111f1 0x1744161819f13cd 0x16c434642b38b9a))) (q (q (w 0x18b42d886050366 0x253c22488da8c5b 0xaf2346c70b0e92 0x1142072c0e51be6) (w 0x1146385875f1b96 0x389a395cd9d1ad1 0x1a746ff82e51702 0x261c4c989e91b96)) (q (w 0x2092172c70b0e42 0x209a397c0430006 0x24223afc8250006 0xaba3b1c1650006) (w 0x1bc42f242af8906 0x349416945e5896e 0x1c6c2ea42d3876a 0x135c26c86dd01de)))))))) (q (q (q (q (q (q (w 0x377c55682ae8e37 0x44c07483188ecb 0x1ba430e40198032 0x1d9e00784ac8c3b) (w 0x6425b8bed1bba 0x129c34982428033 0x646cb88a6894f 0x80e2b882028ee3)) (q (w 0x6425b856d114d 0x6600c88a68f2b 0x129e3ca8771094d 0x3141f6804f077d) (w 0x14c45e483b50eca 0xc644c786c50032 0x12dc253848f06f6 0xedc6108c768033))) (q (q (w 0x3a4007835e809f 0x3c20240c59bba 0x1b140278ddd01d2 0x123c1bd84b7131e) (w 0x2bcc00b404f8632 0x2a9a18cc3b709f2 0x31dc354861d0242 0x58c06283bf06ba)) (q (w 0x13c2ec8cb7096e 0x6400780e91bba 0xd7408583188033 0x3c00c86c509ae) (w 0x13c25b8ddd01d2 0x316007835c8033 0x1b140b184d90706 0x13c25b801909b6)))) (q (q (q (w 0x350c066851a8243 0x11ac090801b0aea 0x6426d86c50d8e 0x24ca00cc4b7009e) (w 0x13e49b892316fe 0x22944568b731161 0x6c08084f8819b 0x48600c85470a82)) (q (w 0x58e1f68d8f0759 0xc6625b8381198a 0x3320b1c4d502c5 0x13741b2800f0632) (w 0x58c02784b703c2 0x15b423586ff0632 0x90c15787810af2 0x152428e84b7001e))) (q (q (w 0x48400c85470a82 0x58c4b4840a809f 0x3c1d781e1096e 0x48400c857919d6) (w 0xcd2027c04f0936 0xd743858725062e 0x5c10c80110012 0x15042a38121009e)) (q (w 0x2600c851d0a92 0x662a1854b0f01 0x264c4a785290331 0x14f44b1404f92c6) (w 0x207a027c311009e 0x237a066c0e11a36 0x379408440e19296 0x105c44f82d910d2))))) (q (q (q (q (w 0x33440f830b11ee 0x48c481857711e6 0x176424d8bdf0b42 0x3360c48d1b0792) (w 0x2eb44d88d9903b1 0x4860d688570326 0x1684091855111e6 0x23ec12182af082e)) (q (w 0x23fc0c48d1b116e 0x3362ec80cd15ca 0x119440282890d3d 0x2b940c485a11bf6) (w 0x1a6a0b1c8ff0bb2 0x4843218ba30832 0x22dc47d848111e6 0x48647f85d915ca))) (q (q (w 0xdbc066857702c5 0x23fc66f89030242 0x188c16c877a819b 0x1d444b983950eda) (w 0xdbc2418c450902 0x1764572818902c6 0x48647b80cd0aa2 0x1a6a0b1cb7f11fd)) (q (w 0x58c28e85a108ca 0x154409089030c82 0x23fc0c488f7019a 0x384a066c5d915ca) (w 0x2434b8e1719fa 0x244c20d88b08243 0x58e4818921106e 0x129456580fb0485)))) (q (q (q (w 0x1bfc3d785ba81f7 0x33342f48db28327 0x2ec20ccc4b71c26 0xa4c2d441d984d6) (w 0x18542e641e195a2 0x194a10cc37d0cb6 0xa146f843198846 0x244416d88a086bb)) (q (w 0xc2c2628a7086f7 0x2721d6c52d0c7a 0x60c69f86b3061a 0xebe399866e813b) (w 0x23a20cc175104d 0xc62252c4030916 0x83c3f7870f034e 0x1754127803e8633))) (q (q (w 0x27ac307403f837e 0x1afc56141bf90d6 0x16d415b8299126e 0x27dc33785d5033e) (w 0x1bc426185b30086 0x107402485f0849f 0x37bc35f8ac5065a 0xa1417a89631a5a)) (q (w 0x242448786750bbe 0x147418485b3049e 0x2522127c51d037e 0x247a14cc51d13d6) (w 0x251414c88b5174a 0x12ac1e4824f10f2 0x344c20183950c2a 0xd7c37886dd007e)))))) (q (q (q (q (w 0x186430283b30a3e 0x1a641c083ed07ea 0x3c25b872903ea 0x4ac1d78142849f) (w 0x344c01f824f0382 0x100c1d9851f06be 0xfb436e86e10de2 0x3c0fa83f50c2a)) (q (w 0x2d3a01fc3810e52 0x1564042412b962e 0x21ac43685190b26 0x21409588ac810b) (w 0x153409785c902e2 0xffc07883690a3a 0x185434c8005058e 0xf1c02e84b90a0a))) (q (q (w 0xfd430284b7007e 0x3c0fa838107da 0xc941a540858e52 0x5c418482e305a2) (w 0x1b8436984d1025e 0xf1c02e80510c32 0xfb41fa8605096e 0x21400781f50702)) (q (w 0x4ae34c8729007e 0xd2c614811d1241 0x161c3ab87410612 0x4a4192896104c6) (w 0x35c1e3805d05a2 0x18fc334866505c6 0x10ac0958d13049a 0x14141e38051010a)))) (q (q (w 0x186430a8605007e 0x1bc434c83f507da 0x1b7437086d30702 0x3c0fa84b70972) (w 0x18d448f403f8e52 0x109c2a740519292 0x4ae2278010810b 0x3c01f84e50109)) (w 0xa1c7290972 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,67),(3,9003096605238333579460),(4,123709488275657),(6,69823915677937124003561619),(7,163),(8,119860593524869),(10,14647097636781151133702),(11,119860593524871),(12,76472860120872193237770402),(13,119860593524883),(14,596751481836263022028282060840),(15,1085494519158644788),(18,119989687954832939647385604),(19,6308716575),(24,2040039),(25,66800826099900788803485832),(27,116561655931021),(28,70126147137343280607723573),(31,1031441426817876169),(33,139102516093015),(35,98531217821736868141146180),(36,508963386298875949),(37,1139537705760907317),(39,309517050156026528429735657502),(40,9298276029010557706260),(42,549710363109187388973622886534),(45,1040449725517078711),(48,4026867729),(52,11953940561512800755733),(54,2474706541639984282934696663859250),(56,309514329667076999896671682592),(57,1013430326977495199),(61,4990029902619489869780970703560837),(64,74960116151608252793233461),(66,1135030266232520913),(68,9076883578784056991945),(69,37783101218971123716530185),(71,62871669612198455084646532),(74,8486470664937690030214),(76,936836143399403655),(77,571992680866087957102647418920),(78,262472608100391528860626681897),(81,463922444504735782),(82,1085494519158989007),(83,1819512527131058208),(85,14647165196274395291652),(86,15905955972),(89,515036255277526834930159779856),(90,4026925103),(92,633901773564576426994424938549),(93,8523251546600273862791),(94,1085487370991116421),(95,126457260597391),(96,62129655570477),(97,1040449725718405255),(98,108311694327940),(99,141304157642848),(100,141304157642992),(102,4868342873544214713273781425176629),(103,120960574963764),(104,74357940935334443680751763),(105,14161494171),(109,1035947774888738918),(110,1035942826683719814),(112,64080447601127274584899666),(114,46733271146501),(115,10000425012),(117,1508158216705038722140336734070814554526438863383263723573),(118,10000310324),(120,14295408692),(121,954845044417790005),(125,633901773527655913400615641248),(126,604181237950562666751932489876),(127,8486484176836352336015),(132,250089278182088114108220383238),(135,508963389318750249),(136,999917328065093779),(137,68010010372119423368839315),(138,76473450493253093336817872),(139,8523395679379462021252),(141,7932987261437885997188),(142,563009331076177940),(143,626471413245770012429454573768),(144,9335137992516717682876),(145,8302025743298779676831),(147,4990029902014842348417731548815493),(149,981899631423709317),(150,37783064411067312673112124),(152,69822882403525879189782660),(155,9224362949183750496415),(156,963857187447734304),(158,9335137994716479037604),(159,8388878357),(161,9298190458974612644041),(162,6241632277),(163,8187772975),(164,9187478468785342161058),(165,7858979576872180686908),(168,53332488609865),(169,58280626372639),(171,434207),(172,9335065932723589333078),(173,3557105681),(175,75566940564456010818404530),(177,9297717512285738139678),(178,116556286443604),(179,876630),(181,136899801653301),(183,569519521350397852855865434266),(187,1139547610023682263),(189,120960574365829),(190,1139536064412590180),(192,8388943889),(194,53330340814865),(199,98531513046213137300832328),(200,123709353992325),(201,8302003211555069804703),(202,12684795956),(203,9445746393866707402911),(204,76473634920157584555679894),(205,5704810549),(206,9445746396066267529375),(208,4169419075902199070751),(209,968376734893375635),(212,954855488368320552),(213,12215107637),(214,508963389520125997),(215,55530236583941),(216,10773348923201055662084),(217,626467786025566774629265080373),(218,68010121075104611535298600),(220,4888650045273899197649841059971124),(222,9335083923479846879284),(223,7895963134811714265128),(224,125905155432500),(225,774711505958502453),(226,1031444175261311109),(227,68727664525357),(231,72846304058987637320040653),(232,436900846203641888),(233,170159296342062643736652451794299115651116),(234,34088954470432),(236,8855477612803018834121),(239,8523220018653901873302),(240,5192923331156999191128259740041336),(242,819750800968704134),(243,604184865318429859854844076052),(244,1035923583082487942),(246,1024031),(247,508963389520404553),(248,9445746396066402181280),(249,102266259734690),(250,950370033166598281),(254,123708950962311),(255,1108007568553975958),(256,76473782561670216291196990),(257,2292182186670085202809613120290847),(258,1076480171736342663),(259,1139543211977195725),(260,12684083248),(262,8389378095),(264,11074183220),(265,3984951630217771253780),(266,1769972931565568044),(268,9003096601389707141321),(270,633898146455049152787792527496),(271,8302025743298309906577),(272,414377898989232148),(273,62129319952454),(274,123709488152735),(275,53332153065504),(276,623995533130310267332200071364),(278,62129320009773),(279,9335133488917090312326),(283,62129655119919),(286,72846340956972236735357093),(287,16980549684),(289,131956026753228),(290,6509994015),(293,563012079385419817),(296,68724644716614),(299,2150158270771006118242927549612052),(300,563006032944021557),(302,127008023134343),(303,56629546967087),(307,8117526714682196795433),(309,8855513641600037798089),(310,2231327530823468051520078316159020),(311,70126146709430937800056852),(315,138552828133500),(317,887265758219247657),(318,7858875980883054469161),(321,9150598491986426708088),(325,109408789782626),(326,837766848812695697),(328,609133602644351443409858052199),(329,9335169517714511872120),(331,1085469776657268881),(334,8302021238599640678559),(338,11953940565911115702276),(339,12282388532),(340,12013690932),(341,55529297059881),(343,1080987620258488521),(344,62871669684270893737582734),(345,71335183677961895175757874),(346,262463237818372264576912883718),(351,12684927028),(352,16443416628),(353,16443547700),(354,56630687899679),(355,1499188),(356,93547249988152546743819540175493942333847352868454444),(357,508963389319077961),(359,1013431976714698897),(361,8855477605105967636676),(362,139100906020916),(363,563012082942648386),(366,1108009218089869447),(367,616563358463458155200528007316),(369,136351657033781),(370,4612194985665668923458),(371,981897982156013608),(373,508963389050642505),(374,1121528813736173783),(376,596755108650588332469085413512),(377,76171403532808471092543643),(378,62126568210473),(386,68727060684848),(390,3020234784),(393,88255274455431388676268036),(396,110016861775403971802210345),(397,16912982069),(398,9335178530960543686844),(399,9335065932723857768561),(400,117112082825268),(401,1134999473463459880),(403,76473118411317473239965865),(405,56631627210784),(410,118211795779636),(411,1139543211977121952),(412,12819284126),(413,1098995421161267333),(414,8301976196003612565544),(416,8302025738897511932049),(417,8892375591354986168456),(418,626473226745130295438434869281),(419,279256164997529617),(422,1035941177416278183),(423,508958990064287776),(425,80273342496835),(427,68010194853064910488985750),(428,8560320689428623818916),(429,141304157642910),(430,508963389251854377),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(437,7822320299544079278120),(438,623994622598536329341751165000),(439,1139534415615606868),(440,8892375595753301155976),(441,88255274563521079140515880),(442,77380144799410672321093833),(443,1085494517279514710),(444,12027664488512367419398),(445,14362280022),(447,123160269267102),(452,126458200227942),(453,116560447381557),(455,954875284611965060),(456,68723033874452),(457,74357498236005668173193351),(466,454910297112125460),(467,53332622835729),(468,123159530176599),(469,12027736546106405347334),(470,8560320643241886785589),(476,74357498236005667703390343),(478,32040297616812779986280454),(479,131951194325124),(480,959335446885081129),(481,9335174029560744943764),(482,1035941177416278150),(485,609136020496080754006604038278),(486,62129655382057),(487,1139514621251829812),(488,8117526748222268145716),(493,74356280566225577106915463),(494,1139537163924217958),(495,8560329705974398378119),(497,1153060607929049303),(498,8389492821),(499,40878649520431437027892218338399928488),(500,66498779337650835523969156),(503,1121520016971980998),(508,8302025743298712887456),(511,1031445275242733620),(512,15053020595190753755202),(514,923326993851793540),(515,66498779337648090234650756),(516,62125158744100),(517,932334193106534532),(519,76171440408285519812329668),(520,986377388634980484),(521,1108005919286091926),(522,1139533865389334624),(524,117658348077089),(525,1013428127954034847),(528,76472491149954224238117023),(535,72846340956972236466946222),(537,136903896260767),(538,9335097462319832735945),(539,6510256208),(542,1121517267924459716),(544,8389271631),(546,557139516642199189283696541855),(547,4058707082415199346758),(549,7933005284632488460420),(550,62128246087753),(552,2535581007550245521121901952802862),(554,563012079989465129),(556,131406069620886),(558,8855477608954727776388),(560,7932924202796026495006),(561,72846562295392469364818062),(563,633901773859764864021004198088),(565,9076811512392852299977),(568,968384431474770065),(569,117659019157544),(575,53330475032593),(576,118211393167519),(582,60480052248614),(584,262470492037476332793393168428),(585,117661972627496),(588,71335183677961896652873934),(593,136353804877944),(594,68009715026025071334457476),(598,968362990125498500),(608,486444291267928137),(613,633901773564567340621071032340),(617,8560302679977648242821),(620,120960574849172),(623,72845455396146612939251857),(624,981902380739707084),(626,68010121084113462272213138),(628,1139534415213010996),(629,7748326147773932134452),(630,8301967182756440096913),(631,609136020496080754006671147156),(633,122060220711062),(636,1013428127551529110),(639,68725852823612),(640,6510256181),(641,8389402711),(642,981900731069595794),(644,50583642497050),(648,74357203016031898994720918),(651,8781690632659889864870),(652,138549739888680),(655,959380530956247174),(656,29139809861649),(658,2535563671855448907461402672087084),(665,1139542661952872654),(667,563005484463398985),(671,8486484173537817460935),(681,53332421566496),(683,34156139355739092567851049),(688,1135028613407547432),(690,70126147096801535897665589),(691,92367365840936),(705,3800484189480675614761),(711,9445818456958840709280),(714,1108007568553533587),(716,7315234848),(717,122060220809399),(718,1139547611433074913),(727,8302030245798761267240),(731,1008923424519667808),(732,1139547611433148617),(733,7932955736241568268447),(736,614092012816013650552181563409),(737,508963388110741521),(738,9445746393866841620625),(739,8389001233),(740,16912449588),(741,1153060609405583580),(744,1062977070777794724),(747,8560329682331609342039),(749,9335137994716411928752),(750,120960709206068),(753,76473450461726243992961077),(754,8449599697538193727694),(755,633901772974208546396223897640),(756,1108009218089869462),(757,9187564039927376830671),(759,11274715176),(760,37480722248663321169739820),(764,33854018585804027250196524),(765,968387732828618887),(766,55531042119757),(769,70126220946838673094656133),(772,92365486620703),(775,756672915240050728),(784,626470506366910834173971660960),(786,5192923329040788679467099902705704),(787,69219231389185426411004063),(789,436896997912944672),(790,626471412876826108361167896629),(793,76171477301769818336788640),(794,68725986730004),(795,8892371100951109099721),(796,1819512527668027438),(797,67627347927078),(798,68725651185684),(802,74356870925096225529389096),(806,1139547611097391305),(808,13429788193594314358860),(810,139104663568484),(811,436895898267099168),(816,77380587593335930254500013),(821,8043721778971679006760),(822,562979093835259945),(824,116558232870965),(827,32038969428718725177180166),(828,8892393620049025999012),(833,279806487847956192647444594694),(837,752156666665238569),(838,2535563672762327775647406762737694),(839,131957436039342),(840,131407076245678),(842,1040457422434017446),(843,9335137998564702724284),(844,1031441426616492201),(849,1040455223410811063),(850,138003138920510),(853,117111747141780),(854,8389255239),(855,716154814057291909),(857,3154452512),(858,6510313503),(865,12685008949),(868,135805122830438),(870,968374535534575763),(874,67077793439806),(877,8302025743298712567953),(883,67405658192317795200655400),(887,604186074354943536044338118709),(889,900766659550552085),(890,77380587593326032367927348),(891,67077793251375),(897,34087612178449),(898,558512881428783188),(899,16643981364),(902,633901168695811224612172914893),(905,68723033899040),(908,74357940935341591244529847),(909,4949492320208670982637319609450549),(912,563017031214809165),(913,123709756710964),(915,8892375602350102446225),(916,125908377215123),(917,309519165296514432325397159982),(918,454896551270432809),(919,1139497575264215070),(920,9999654962),(924,14228570199),(925,1153060608667254972),(927,463922444504735766),(929,29140078370836),(931,9445746392767397470368),(942,16913473660),(943,117661972545566),(944,53332153114677),(945,1035945576267448422),(947,118207298977924),(948,1751958533056086060),(949,1823994134176776196),(951,1842008532686258180),(953,32038674249289998237229062),(955,1031448024424554697),(956,1134987380178100348),(957,14363033782),(958,4026925073),(959,139104663568468),(960,8043748802220925706402),(962,574474002033413920233933308063),(963,10810269458237556883522),(965,74357830281905344559308966),(966,604183655986723406334272274580),(968,9003056068993060839629),(969,1031448024021835924),(972,123705862897680),(974,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(977,1153045214430683343),(980,14352044320389790793794),(981,14499618272979467206722),(982,14794766178158820032578),(985,3252549),(986,1157564204669861984),(987,252559716803036370987714134020),(988,62128715710511),(990,3252551),(991,3318087),(993,14942340130748496445506),(994,756685010740740136),(995,14610298737421724516418),(996,10805018672),(997,148568824826214598274355183622),(998,3318097),(1001,80273342496875),(1004,1026900988382969956),(1005,900800198816596040),(1006,1153045214095073481),(1007,1134987379439861884),(1008,32039928803546089866297350),(1014,963850593599782998),(1015,68723436593188),(1016,100065357119620),(1017,1035908187637710950),(1020,1153054010859290769),(1031,68727664844845),(1032,1139543212379906212),(1053,8781695141208258961583),(1055,136898996650116),(1058,153825908883396691336129239442444383748162),(1059,42336097189896),(1063,8389533713),(1066,1040449725718257799),(1067,62129319952422),(1069,9445854497302610878665),(1070,508967238280945737),(1074,69218862368708617372147772),(1082,8191322758108935544991),(1088,454900949786730537),(1096,391858250309730311),(1101,1085494518890438791),(1116,262473816140686350512724017158),(1118,2150098844208105591415721020260358),(1121,7583555601),(1122,1117012568181407864),(1123,67101286662872519467475079),(1124,1085493419378811013),(1126,76473561164703736517214302),(1127,633901772974222054443910946856),(1128,3557163040),(1132,119989577323913041765015622),(1133,2150173131189928875084353894891550),(1138,62129319755838),(1150,1031448024156020871),(1158,8389484597),(1165,14026547294),(1176,13429788191944442880044),(1181,55528894308372),(1183,67077122302031),(1190,463924093772251215),(1191,8389378110),(1192,9150598490336890331256),(1194,6308913214),(1195,5704687666),(1201,8389361724),(1212,1139547611097530583),(1214,76473561187226685007274180),(1215,73753182891143743537709225),(1218,1040449725517078678),(1219,8389509214),(1220,1108009217821393055),(1222,76473450434700800018342033),(1225,8389509182),(1226,999917328266420359),(1227,135120634412843012),(1232,9445872508951536042172),(1235,62129319837744),(1236,262470492037476332793191841836),(1240,62129319952446),(1242,426024),(1243,1044947826982305928),(1245,1384568),(1246,9445872508950931939516),(1255,6308741171),(1257,77380587633871626576699580),(1259,382843355748802580),(1261,8389378079),(1263,563017031214342189),(1264,454896551270359060),(1265,113260906021007),(1266,905311496099233937),(1268,8389492796),(1269,8389361717),(1271,1098996520874180756),(1272,2039860),(1273,16711843924),(1275,53332153090118),(1280,68725584339012),(1281,108307264643142),(1283,3221487647),(1285,37480832969660160073408558),(1287,1013429776953188487),(1291,8449527613002764886148),(1292,53332018855968),(1294,563005484866117705),(1295,9335137992517052792977),(1297,463926291520200745),(1299,486444291267928132),(1305,9298172442926566744188),(1307,454892702644117542),(1309,8389492828),(1311,9150598493085333971064),(1312,53332018872373),(1315,1080989267109322861),(1316,633898146676441616215547707565),(1317,68727664943149),(1319,68725987065888),(1320,15053034108739421585474),(1321,62128917299217),(1324,414377898519330836),(1325,454910296508121096),(1330,1026930678417760325),(1334,508960089106333764),(1338,508962286787174438),(1341,8560320698775009263749),(1342,53332622876704),(1344,222108462850094),(1349,454892702174330888),(1351,563000534983155732),(1352,8389304373),(1359,508963388110798895),(1362,67077793439838),(1367,118210789040275),(1372,33551491928950896100589612),(1373,8389304380),(1374,56630956449865),(1375,277331515939669825596911108140),(1376,563017030140862524),(1378,62129655570480),(1380,67627347927110),(1382,9445818456959444705440),(1383,9445746393866908729503),(1384,9445818456958974943392),(1386,1098999269653364869),(1389,92368641335345),(1394,1080990368634101844),(1406,963870386419851397),(1407,508940846780194848),(1409,1024085),(1412,9335151509363249086587),(1413,8892371098750475092104),(1417,4026794015),(1418,8389320735),(1419,16912924733),(1420,9335137994716412084412),(1421,68725315715103),(1422,1153058409375523029),(1423,959359089606967336),(1425,3557031967),(1426,2048766033420227578026672261546020),(1432,9445818456959444811983),(1434,824251100920053800),(1437,4612194980714644938793),(1440,508960089106317320),(1443,270238519778336785),(1445,123314603042287727034376258),(1447,62126433837088),(1450,307042076661112988414421516332),(1452,6510305312),(1454,477434892654231593),(1459,7674777890300112208007),(1460,1139527817807634633),(1461,626472621212277855036726567032),(1462,62129320009798),(1464,76473450434699699634307231),(1470,8389361723),(1472,8187682863),(1473,7932955736241568268438),(1478,2271892347914856037619194541916176),(1483,68726255427661),(1484,56631425687559),(1485,463924644064911433),(1486,59380540940324),(1490,62128916963369),(1491,77380587629366377950486741),(1493,876638),(1494,770107),(1496,1071983720276877513),(1501,8389091360),(1503,108312969494662),(1512,118207567093831),(1515,32989308690452),(1516,7382483003),(1517,5719867316400044381368080465543180),(1520,756691602843697184),(1522,68725651497020),(1523,1819512527466668073),(1524,8892375605650314944687),(1525,981902380337037398),(1526,968389382095954055),(1528,50583642480708),(1529,9335151509363249086651),(1530,8892371093253386739848),(1531,9150670547930928717944),(1532,138553499295951),(1533,9445872508951535780027),(1537,14942340134597927993410),(1538,14610298741271156064322),(1541,10847149439983603220486),(1543,1040453574143320214),(1546,609136625549358428175966994566),(1549,1044949476249747589),(1553,138555311235258),(1556,86871083065377),(1557,2150190454793806905467598824349700),(1558,72845455265533977341075596),(1559,1002757728983297929059017834500),(1560,32040113279991276967993385),(1561,12027664488512367419431),(1562,56631426162767),(1564,9150566960191495512184),(1565,68727664902197),(1567,9335178533710396661980),(1568,6510329941),(1572,262463237744567271133242507268),(1573,76473782561672966145056988),(1574,1139534415078654100),(1575,9445872513900143747292),(1576,563012082606833717),(1577,55528357437448),(1578,8892375604549394137252),(1579,756691605327175720),(1580,5838725142),(1582,8389402677),(1586,609136020496080754009288392838),(1587,9187514494832574906515),(1588,62129319976991),(1589,968384431474663519),(1592,4503205020737253030085446568378502),(1595,1108003720128938134),(1596,9187509973085166887009),(1597,62128782958640),(1600,1098999269787607236),(1606,454914145604149268),(1607,9445818456959444656288),(1610,563012082606710825),(1612,8449631216137508806790),(1613,1810557),(1617,4026925087),(1618,1008928926910234782),(1619,29140078297108),(1620,9445818456959444811977),(1621,119859586490514),(1622,40134926172177),(1623,1024097),(1631,549711270947254738863902572686),(1634,1031441426750709908),(1635,1139534415078768788),(1636,76473782561666368001384636),(1638,1108003719927685270),(1639,1031445275242807497),(1640,905310946343420049),(1643,9335174021313602404500),(1644,1098995421161300116),(1646,122060220711095),(1647,68727060881502),(1653,122060220784775),(1654,999917328669073543),(1659,9335137996365948010660),(1663,10671546500),(1665,3557163039),(1666,3557179412),(1667,1139528917520589001),(1668,8560329692229227577479),(1669,1153045214430617760),(1672,68727060881470),(1673,1031445275242733716),(1675,14832083004),(1678,491551),(1681,1153060607123661005),(1682,936859236700815493),(1684,62129789542417),(1686,62129789599785),(1688,127008023060627),(1694,9150634525732254580777),(1695,6510067772),(1700,1139531666433941652),(1702,53331481927712),(1703,9076622340864584368191),(1704,122060220833975),(1710,122603734704231),(1713,53332488675408),(1715,3557064724),(1716,8389492789),(1717,68727060865077),(1718,954875284611965093),(1719,9335137996365679403184),(1720,1153054010859307153),(1721,1139534415213011092),(1722,9445818460806795092077),(1727,495452590638293065),(1731,391853304319385607),(1732,62127776063527),(1733,2515298598550835422096582739853378),(1736,8187945039),(1737,1040455223410417811),(1739,1040455223679312073),(1741,68010268423848631332905102),(1742,309519165997544756919495245870),(1743,262472003526792244406432153644),(1748,6510051359),(1752,423386199231815687),(1753,1031444175731146949),(1754,8412679160296561352741),(1757,62129655373872),(1758,508967237542551600),(1759,1008926177124515936),(1760,262470492037476332790507159556),(1761,8389402718),(1762,122060220588179),(1763,454892702778335252),(1764,999917325514866823),(1765,67077793480783),(1770,68725181481013),(1772,1085493418036633764),(1774,120960574890117),(1780,7584186415),(1781,9076870068535266394247),(1783,901179),(1786,2292187139941215088357867306467372),(1787,53332488618001),(1789,1013431976714641553),(1792,9445818456958035108000),(1794,9445818456959310471328),(1798,1108009217821417631),(1799,2150175606465544500002193808932908),(1800,393247),(1801,1139534415213011140),(1803,1139534415213011077),(1805,62129319927895),(1809,2150190453584401461496005454520324),(1810,508967237542346769),(1815,62126568210477),(1816,508967236401504301),(1819,62129319952415),(1820,52232104517700),(1821,222108462866476),(1824,16711991398),(1827,1121524412534620260),(1829,1153058410315161801),(1830,68010121075103512023670824),(1842,905324141086933137),(1843,16712073328),(1844,16711942240),(1846,16711483432),(1847,32039854985043497655459884),(1850,16711745608),(1851,12215107647),(1852,53331615965216),(1853,307042076661112990063823175724),(1856,20605326119331164229889256190315429929),(1859,68010268698571504654073897),(1860,436900847075975229),(1862,9150242665829321703544),(1869,1116972980796063751),(1874,954878033323925636),(1879,14905478176595635552300),(1880,9076748448252361490582),(1882,9335047913926496157736),(1885,8188207151),(1890,9335169515514951745656),(1894,1031441426817859781),(1896,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695335 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae445e86bf021d 0x246418b810f8e86 0x9364368917123a 0x932127c275153d) (w 0x148c70742638c6a 0x93c1808d630533 0x24843a1894d021e 0x244c4a3887b126e)) (q (w 0x181402082631282 0xe41b080d70c2a 0x140a18ddd1a26 0x139423284b70956) (w 0x1ca425c800f007e 0x10a422785048073 0x1bc430d897f07e2 0x7d425c86dd0702))) (q (q (w 0x43e01f8729001e 0xfc42b284350255 0x1c6c18e412b8dba 0x1bc428285330852) (w 0x201a0a1c4b90db2 0x204a127c90f0b86 0x21e44a289350b86 0xf74127886a84c7)) (q (w 0x12dc131824f8086 0x18543028143090e 0xe0401c812b0c32 0x3c01f846503ea) (w 0xe608787290972 0x212095c46504c5 0xb1c45041438086 0x181409581430603)))) (q (q (q (w 0x1214243844f07e2 0x3c421382df0a0a 0x1394087803907fe 0x12e425b81f5007e) (w 0xe63948381001e 0x109c254824f17f1 0x18d4489403f88ca 0x11ec6fb410f920a)) (q (w 0x4ae31a8947102a 0x4ac0a1c24d1241 0xfc1f683b30a66 0x90a01fc0410a3a) (w 0x1ddc2a38a0f16ce 0xefc03b8ccf0702 0x1bc401c833b0e52 0x9362438b668257))) (q (q (w 0x164c2ae8635106d 0xca127c171030e 0x231a16fc3ed00b2 0x157431a88370206) (w 0x2142c8850b0a1e 0x50c12782df08ca 0xfc1268533021e 0x10428e80d7000a)) (q (w 0x1814684403f80ee 0x14cc28580848207 0xedc2fd84f307da 0xfc085c0770216) (w 0x82c50b80ae807f 0x5a419c82f7051a 0x143436f831b0252 0x12a4114850b0a1e))))) (q (q (q (q (w 0x21402e805f00b2 0x1a641f88bf9084e 0xfc30d82d9064e 0x40c6628321001e) (w 0xefc095810b00ee 0x333c378833b0e52 0x26ec01fc3810072 0x21662e894880bf)) (q (w 0x42e72580af923e 0x5a4085835b00a1 0x142c28780d70252 0x1642998243081e) (w 0xc841f0844f00ba 0x1ca41df812b198a 0xfc1c086f10676 0x16601c8ccf084e))) (q (q (w 0x98a028c53300a1 0xfc430c8051090e 0x35c190846500b2 0xfc03b8103198a) (w 0xcec39483bf0256 0xe0401c8ccf0de2 0x14cc057405180be 0xfd41f686190766)) (q (w 0x1dc095803f00a2 0xe041908729077e 0xe466786f10676 0xfac03b835e807f) (w 0x5bc614405187ea 0xdb202cc59702e2 0x15141db80590c7a 0x40c1f8850b0a1e)))) (q (q (q (w 0xf242d98077002e 0x147466280d70986 0x127c667842708ca 0xcec30a8051090a) (w 0xfc00787290de2 0x1661c080390642 0xfc42a780870365 0x1641af841106c6)) (q (w 0x185402884270936 0xc84667833b007e 0x1bc400787290072 0x12e428240398702) (w 0x1741ed403f8976 0xcdc0b88b2280a3 0x166c430405989d2 0x16443d89db0aa2))) (q (q (w 0x106c4304059896e 0x16602c881900bb 0x1d5c2d783e90b51 0x215458f822f025e) (w 0xe540c8822310e2 0x15e42ba8c770486 0x354437f810d0aa2 0x21dc25b870110c2)) (q (w 0x230c3fd405f80b2 0x16443b805f031a 0x168202cc05d1032 0x24c047405d8316) (w 0x147c0c680ef00de 0x17e24584031072 0x1c4a03bc10510c1 0x206457e82c702ea)))))) (q (q (q (q (q (w 0x164435860f00ee 0x4bc25280b704e2 0x1de0c6805f0916 0xac2047cb3510c1) (w 0xd4409d82710436 0xab4184817501aa 0x100c0a68861136a 0x15841a04093881a)) (q (w 0x12ec04780931032 0x1dc03780790816 0x21ac30780431072 0x63402f848b00b2) (w 0x14740df89b480bf 0x16402f845f0b42 0x39ba02fc18d0916 0x9fc4b1853d0a52))) (q (q (w 0x14640bf85c70696 0x10c21d886310e6 0x1fec02c886b0c1e 0x162400e405f80be) (w 0x146468e881900be 0x7602c886b0086 0x26c2a88cdf10e1 0x1c043ab89e90b3e)) (q (w 0x21dc2b385af0086 0x21ac307805f003a 0x21ac307833d00b2 0x8c6e0407780b2) (w 0xd941e983d9072e 0x125c378803f09ae 0x190415187fb10de 0xae4427853d0a52)))) (q (q (q (w 0x104547811d057a 0x35c2b38b1f01e2 0x11942d7886310e6 0x3144378886e8047) (w 0x90c01f872309b6 0x8c26c8365084a 0x7402f88770b5e 0x21ac03b88670c1e)) (q (w 0x634319402380b2 0x8c02f85af0e02 0x183c42787fb0086 0x7443b805910d6) (w 0x8e38582c8803b 0x17ba02cc477074d 0x21b4307805f98ba 0x15fc3734077803a))) (q (q (w 0x7402f886c811f 0x24e0a9881880bf 0x10b40478d5110c1 0x54c40c83350bba) (w 0x218c00e886d10e6 0x95a04dc07710d6 0x60c5ac8d051cf2 0x336404740af8612)) (q (w 0x2184057859b01ae 0x21cc0a988190136 0x21ec37684b710c6 0x353403b886b00be) (w 0x7443688670306 0x21ec2408eb48137 0x1dc435809b00be 0x21b443188730126))))) (q (q (q (q (w 0x18244364093803a 0x265458f401d803a 0x352400e8819011e 0x21ec04d8b690126) (w 0x1dc43584b700be 0x747368878803b 0x15ec4ed8818803b 0xcdc0948cd680bf)) (q (w 0x1dcc02482a680ef 0xc94430804d0b76 0x72412d88190d76 0x38dc552874d0446) (w 0x19d44398857175a 0x1a72047c86b0093 0xc1c14082b70472 0x21a4001808e8127))) (q (q (w 0x1343b9408f803a 0x26e17d8bd6809b 0xa0434e823b0691 0x3714272834c815f) (w 0x64c4c483570b42 0x17a40c482250af6 0xcbc37f810d1032 0x21ac4a7832510c2)) (q (w 0x7443488390006 0x14b4744874a8207 0x1c2c081886d1582 0x21a2081c01d10d2) (w 0x2f82085c01d1882 0x1b64312898902e2 0x312c1f185cb05f2 0x42c43687531632)))) (q (q (q (w 0x21ec43586eb0cb2 0x7443481030006 0x23e04788770bb2 0x40e4d4852517c9) (w 0x1692085c32d0f71 0x99437a410f8ea6 0x1d4c6b781150172 0x1bac2d886010f22)) (q (w 0xc02f886a8173 0x28202fc01d10d2 0x62408b816d024e 0x20645f4810d07be) (w 0x17c192832f10c2 0x18042d88839129e 0xc43580a50df6 0x23c438801d10d2))) (q (q (w 0x1d4c05c85e680bf 0x21ac052805f10f6 0x7443488390006 0x21b202fc08f10e2) (w 0x21a402f80a19882 0x2a44163405f803a 0x2e6430801d10d2 0x2334384867b00d9)) (q (w 0xbe4717406d8e7a 0x255433d806d1352 0x1b6085874d139e 0x64c2d085ed0f21) (w 0xcbc40c857b0312 0x1a8c17385b1064a 0x50e08686fb0bd2 0x1b63a5871100d9))))))) (q (q (q (q (q (q (w 0xcbc0a182251031 0x2eb420b866500da 0x21cc35185e905ce 0x21dc37d85b310c6) (w 0x43405c887b0dd6 0x21c402f849310c2 0x21a4050801d011e 0xdf4089405f803a)) (q (w 0xe4c1f587c5182a 0x365c31b82af09a6 0x1bec30285b11072 0x2abc60a406d876a) (w 0x12a2009c6fb0026 0x114c05e802f06b2 0xe1460d83f10cd6 0xee41028392805f))) (q (q (w 0x16c4009802f0f8a 0xed45d886fb0c0a 0x1e1462b401380da 0x21b41da86050b62) (w 0x4e02f801300da 0x21a443083ad058d 0x21da017c87b003a 0x36f4328406d94da)) (q (w 0x1ea45aa87e30466 0x173c01e838f082e 0x23e2d9863f0b9a 0xd942ec84e3008d) (w 0xe3c20b87ab0f76 0x19642e68811007a 0x1554047885d10ee 0x7443988630e3a)))) (q (q (q (w 0x1bac2d8801310ce 0x11e02f855f005e 0x38ec163822b01d5 0x131c35c874910c2) (w 0x105c60180470b16 0x173401e8365071e 0x29434386591022 0x157c047885d10ee)) (q (w 0x218c41c88730aaa 0x21a443386fb00be 0x19cc375871d003a 0x11e2d88013005e) (w 0x38c16381b900d9 0x17341b2852f099e 0x16c42fa83950dd6 0x219c37d802f008e))) (q (q (w 0x1b600e88690026 0x4dc0f9883b10c1 0x199c33282e70e2a 0xeec2b1881900da) (w 0x20e401780470bea 0xbe37d85b100be 0x944172867d08a1 0x7cc38c82e6808f)) (q (w 0x16c441c86670cca 0x11c43d406d8df6 0x2184163883b00da 0x219c431887310ee) (w 0xe5400e88690026 0x1bec2d885f50776 0xf9443d40478c7e 0x21a431f80470cb2))))) (q (q (q (q (w 0x18c0594047803a 0x21dc1e983d508f2 0x7941f3826104d2 0xe542fb8deb10ce) (w 0x2efc7528dc50bea 0x173c1b28037007a 0x17c2a880470b9a 0x37ac2fa801d0026)) (q (w 0x21ea01bc6fb0b62 0xf616186eb1522 0xde00e8869006e 0xf600e803d10d1) (w 0x2c62023c01d0351 0x18fc377406d8bc6 0x1a3c23282170d36 0x1fec0c686db0b42))) (q (q (w 0x21ec03688771a52 0x16c402f8551008e 0xbc436801310ce 0x17bc01e80370ce6) (w 0x1b2c1a2887a805f 0x166c12c83490d4a 0x34a41a78745021a 0x218c3fd8adb08f2)) (q (w 0x1ec22e40378aa2 0xdc37d810d031a 0x176402f85511072 0x180443b801310ce) (w 0x21b2009c2c7005e 0x7443480130a02 0x1aa009c861058e 0xf4c01080a90742)))) (q (q (q (w 0x195c3ba84cf1682 0x362c10a852b06ce 0x21746de8d9d0466 0x21cc23a85550abe) (w 0x19d400e886910c6 0xb3c3fd402f90e2 0x1a7c01bc46508f2 0x9201ec6750466)) (q (w 0xf641e980210962 0xd9c23784cf098e 0x1e743d085f114a2 0x218c4398d9d007a) (w 0x8600e88690aa2 0x1a6c23780c11351 0x19d443188730042 0x154401b402190da))) (q (q (w 0x40a01bc05f004b 0x1a6c11985f1067e 0x141c3a480370d3e 0x218c439802107f6) (w 0x17c017886d0cea 0x21a400988710b66 0xacc2f84021803a 0x16ac34d82330c7e)) (q (w 0x11a463d83650d7e 0x841fb8e391736 0xf2402f85b30c52 0x4c43886750d26) (w 0xfbc16e83c48043 0xa4443040378df2 0xf633a88e5064a 0x154422185711032)))))) (q (q (q (q (q (w 0x6d2023c6f910e2 0x62c27e85a10db6 0x138c2a888190ae6 0x39342cf406b90da) (w 0x21ec20b875102ee 0x1ac2b48d9d1352 0x1fec11982150fae 0x21cc694869f0d36)) (q (w 0x1ae436855110c6 0x1ac3fd8465059d 0x21b401080471a52 0x17c2a885b3005e) (w 0x8600988710cea 0xca4438867517b1 0x1bdc6c4863a805f 0x21c433a8475008f))) (q (q (w 0x11e33a804680d7 0x84035802510d9 0x11c02f8013005e 0x4c438802f0042) (w 0x9637f82908043 0x196439e82550411 0x21ec384863b0dd6 0x21dc19689930e92)) (q (w 0x4c43886810042 0x1d243848200805f 0x96012886080d7 0x21c4035806d864a) (w 0x11b41e9406b9032 0x7541a5407b86ce 0x1ec4d48183011f 0x21cc08384fb072a)))) (q (q (q (w 0x74434855110c6 0x158c40c855f0aaa 0x28636c86cf0e8a 0x28410783731369) (w 0xe5403d8c030f12 0x1b3c36c810709f6 0x21a42a8886310e6 0x8042b18819003a)) (q (w 0x158c2a8806b0e8a 0x1ee071822080d7 0xbc02f85b300d5 0x21dc32c86eb0026) (w 0x1b04265402f8042 0x14fa035c0e312ae 0x1b64278859f0e1a 0x1d4c61f85cb0e2a))) (q (q (w 0x154432c802f10da 0x8443b83c900be 0x14ec19140218026 0x21ec00e8869005f) (w 0x15c420040218042 0x86432240a18ad2 0x196439e86cf0dae 0x21ec375802110ce)) (q (w 0xe5401e40a98172 0x1cf436786d909e2 0x30cc31d403d90ee 0x8543a488e50f76) (w 0x37a4060833f087e 0xf431f8ac50d36 0x138c2a888731bde 0xf643b867505f2))))) (q (q (q (q (w 0x85435b87bb031d 0x18ea059cbd90e92 0xf205ecb8104aa 0x8402f82f90152) (w 0x21ec375801310e2 0x2ca01ec8190172 0x138c2a8887300da 0x2b6a036c6751032)) (q (w 0x157c63d886d043e 0x1b640c886700da 0x2a621f8e3118f5 0x1af426380690991) (w 0x162c60288450f66 0x1f2409140698cea 0x1a7c232806910da 0x218c439864b0466))) (q (q (w 0x19d4054881909c6 0x1a6060801d10d2 0x2d54283832d0e91 0x2f421f8ac5083a) (w 0x19d4034806d008e 0x1d4c654406990c6 0xc943a2802480db 0x10dc2a8858d0696)) (q (w 0x1a443b806d10da 0x15442d98819007a 0x219c009887100be 0x21ec00e88690042) (w 0x39ec6f440258172 0xcbc05780b3008e 0x21b403688770cea 0x942b185690ae2)))) (q (q (q (w 0x218c43980b910f6 0x138c02f85510b66 0x84433801310e2 0x4e00e886908e6) (w 0x86018840d006d 0x21da012cc9b0025 0x17141ca875311ca 0x5fc40c87fb044a)) (q (w 0xc435834b02ea 0x5b201bc01d10d2 0x20640828cdd01fe 0xdc192832f10c2) (w 0xc435857910e2 0xde00e886905ce 0xc43586a310c1 0x150c173801d10d2))) (q (q (w 0x4c012887b0a96 0x5c40c48be0807b 0x152c2a1803d006e 0x96012887b0026) (w 0x9601283090bdd 0x1e7c01bc6811325 0xd9c3c3403d9c76 0xae01581b1095e)) (q (w 0xaa00ac0150fc1 0x8d452084cf02a2 0x21cc0718a590442 0x4c28e85b310c6) (w 0x21a4433802510da 0x17ba012c9b5003a 0x74434802b8a02 0x740018868808f)))))))) (q (q (q (q (q (q (q (w 0x186437c859c80bf 0x21ec68b801280d3 0xe14692406d8a32 0x120c27c81010f8a) (w 0x152c2a1801905ce 0x21b447e80131072 0x9402f886b008e 0xf8c312401380da)) (q (w 0x1ab422083d2804b 0x1334360895680db 0x1a944e982e68153 0x17c43583e309f2) (w 0x2c8c17c823f024a 0x206419781711626 0x17c43583e3119e 0x2be02f886b004a))) (q (q (w 0x2bc017c02f10f5 0x84a057c01d10d2 0x1bd412981451416 0x2ce349851d0a72) (w 0x18fc09286a50e6d 0xbe417e80b30982 0x20641978b131c22 0x8fc01281710312)) (q (w 0xdac581887b0336 0x21bc41c80af10ce 0x21ac00e88690026 0xac436402580be) (w 0x7443480250057 0x21a43a9802e804b 0x21a40158025003a 0x110c1364025803a)))) (q (q (q (w 0x8b41958b6d0cea 0x21bc43985ad0092 0x21dc02f886b0026 0x9e4101402b804a) (w 0x2fc4513895505fa 0xcbc5898e11098e 0x894169881906ca 0x21c46cb83b5055e)) (q (w 0x4c43788630056 0xf2443b801d10d2 0x17c435804710da 0x6410f402f804a) (w 0x5fc40c87fb044a 0x21ac41c802f02ea 0x21ec023886d00be 0x218c009886f05ae))) (q (q (w 0xbe012887710e6 0x365c0bf802b10e1 0xf2424e82af0ff6 0x21ac012804710da) (w 0x1184430404980be 0x17c4358adb1c22 0x13cc0c6802510ee 0x5c40158871076a)) (q (w 0xbc28e83c90b42 0x17c435804710da 0x37d43a6402b8092 0x20640ba832f011e) (w 0x15442bd8bad0216 0xbc29385390056 0x74434886310e6 0x9443b805f10d6))))) (q (q (q (q (w 0x26d2012c04710da 0x21bc012836b0336 0x4e00e88690026 0xb3a00ec543063d) (w 0x152c4de4025892e 0xbe19b84a28057 0x367a023c5751189 0x337c3908def065a)) (q (w 0x1c2c52586751a22 0x1f1c5c688d88093 0x19fc2b5844680bf 0x14bc44f408f8882) (w 0x2ce2978164815f 0x2e600881c518a9 0x2f648882eb1269 0x3064028003100d))) (q (q (w 0x2a2075c37916d9 0x38145f540a981c6 0x1d2c197882716e2 0x1d4c62787090e2a) (w 0x5642be841881ff 0xf3a081c55101fe 0x9c4358806b0d12 0x21340ac848906a2)) (q (w 0x44e17c87530cb2 0x2dc41388a07104d 0x3fa09bc6590c42 0x2fac24a810f0aa2) (w 0x44c6278715026e 0x3fe19b875311e6 0x3fc24a8103021d 0x209c0bc88068207)))) (q (q (q (w 0x2fac3108b71052e 0x313c38a87170206 0x3fc32c8753109a 0x137c03d83ce8207) (w 0x5d40bf8827100e 0x14742a581590912 0x3fc19b88f30206 0x4e207fc2f9109a)) (q (w 0x3fc0b882f90312 0x1d4c035830081ff 0x196407f869711e6 0x38041d288e080d7) (w 0x255c15e86c11b6a 0x23cc07189070612 0x1ae0358753066e 0x6244138b23058d))) (q (q (w 0x1ac18040ff82e2 0xefa035c8a101fe 0x4a07fc13106ee 0x404633407580ea) (w 0xe444e41018062 0x151400b4103914a 0x34c407f410f8a9a 0x15fc6df40ff89c6)) (q (w 0x11242fc41138b02 0x4de1c688648263 0x45624d86150229 0x1dea015c7530055) (w 0x209209cc8a10086 0x1bac4be414382a6 0x74c1ce802282a3 0x1bfc6a74023975a)))))) (q (q (q (q (q (w 0x10c41f88c482cb 0x104420587670fda 0x5a63ef800f080a 0x10440b484ad09c1) (w 0x5a6007840b080a 0x1c120b7c61f0025 0x160467641798006 0x64e1ee8762831f)) (q (w 0x3902089c57b0225 0x100c0e741a98062 0x62e0c583408363 0x117208fc6eb023d) (w 0x323c07d41b3801e 0x6d63178abe81f7 0x4720dfc6eb0c59 0x1c2c0a3411d8616))) (q (q (w 0x49e37f8126828f 0x155a047c3a3011d 0xb8400941c58c86 0x75614a8012839f) (w 0x4a100c6170025 0x183400942038c0e 0x8263088012840b 0x4a105c28f0025)) (q (w 0x1f40094087810e 0x83e16c801280fb 0x4a0ebc1d70025 0x76c00941dd83ba) (w 0x6de0db801283b7 0x792009c1bb0025 0x7ac0f441bb83d6 0x70e0f581c283cb)))) (q (q (q (w 0xb8a0f4c1eb0535 0x1a4c2e041eb83d6 0x10443b384e08427 0x85e00784050816) (w 0x174c2e682490385 0x87e04383f08437 0x5a2114c20f0fe1 0x1d9c3f6422b8782)) (q (w 0x1d0c0d28c2a845b 0xc5c06b82bd0572 0x1fcc1b0839d09ba 0x1f6c10d8601001e) (w 0x1f4c1a980390de2 0x5a41b180c5077e 0x1f620b4c22d0452 0x5a611481690456))) (q (q (w 0x13720d2c0651891 0x3c4160800f06c2 0x31610b8169018a 0xaf435f871f0b79) (w 0x1b0444841698576 0x1c210bc2b70212 0x1c62cb843f09fe 0x7ca10dc275046d)) (q (w 0x28da0eac1d50416 0x11a0d2ca8b034a 0x4406240478af2 0x64a008c01b002e) (w 0x152c2a480db0af2 0x6e28580310eba 0x1d0c49d80ab0f39 0x91c01a81c28157))))) (q (q (q (q (w 0x227201ac5d50872 0x36e45088a70e7e 0x36720c9c9e91225 0x35a44b1820b8a52) (w 0x7e41cf83bc8453 0xa1432381d30116 0x30ec0a3824b0652 0x20bc385830b04b2)) (q (w 0x7e2045c72f106e 0xc1c1de876b00ce 0xbd407b80f90c72 0xcbc62c810b050a) (w 0x15bc0138bab0ade 0x19e002820f0116 0x3b440aa85290a11 0x1cac27181391162))) (q (q (w 0x4e44588b1b041a 0x19c40e856f004e 0x19e00284e3089a 0x261c33d80050e55) (w 0x23c42b78027041a 0x22e00188df0086 0x12cc6d883ab09cd 0x1e7433d87bd0116)) (q (w 0x277c0138987041a 0x23c4385856f11d2 0x208c00188df0086 0xc5c114406780ce) (w 0x3de02188de8117 0x19d44c382eb11e2 0x20bc02440f98006 0x3e42b7872f106e)))) (q (q (q (w 0x962033c067000a 0x306c06240f9865e 0x16c413584530726 0xed437d8bb10c0a) (w 0x5566328c768217 0x80c2d8801314f5 0x74e1c689ee8027 0x83627980bf02d9)) (q (w 0xd0a114c23d0385 0x2392115c37d0c2a 0x42a116c9b117a2 0x7ac07642339a62) (w 0x12dc0aa4235825e 0xf2c0298c7682ab 0x14e37c8031096e 0x8de5be8319058d))) (q (q (w 0x2f9c40785c700bd 0x1f0c3f28237007a 0x1c2c1ce8abd04a2 0x22fc024808f0006) (w 0x105449088a31232 0xf04163403d89c6 0xf44718039122a 0x248400188f51146)) (q (w 0x138c734891f082a 0x247201ec8a3041e 0x1754003819f0812 0xea42d886f1071a) (w 0x7243858c3b0c7e 0x3e4414810505a2 0xb1c12c83250dfa 0x1054490820f117e))))))) (q (q (q (q (q (q (w 0x245c734891f09c6 0xbcc06a4049807a 0x23d437885b70976 0x16c402480c50006) (w 0x96419280bb0dfa 0xb1c07c8829020a 0x248401e8917117e 0x39a448f84e3082a)) (q (w 0x367c01182168093 0x69c64a880f0006 0xc2c3928c3b0846 0xc1404540238e16) (w 0xa7c33681b5050a 0x108c01189150092 0x30ec1948725028e 0x83c163830b04b2))) (q (q (w 0x24843858919117e 0x138c734891f082a 0x2f5a011c8a3007a 0xcb401b403d8606) (w 0x8140eb878a806f 0x152c2a180108093 0x33dc6b78d6c8117 0xbbc36b81d50b9a)) (q (w 0x196400789a1189e 0x2cc205dc2010dd6 0x9a404f40f98af2 0x35c467582250a2e) (w 0x27e2bc83bb08c6 0x1a4433081e90d61 0x196416381b883ab 0x1ee184807a8373)))) (q (q (q (w 0x75e46488fd0189 0x80624a86630d61 0x42102c58f0021 0x7c4102423795a2) (w 0x15f400841f195a2 0x197433c4205833a 0x1f406241b7836e 0x8c482407580ea)) (q (w 0x8e6486894080fb 0x47211dc2891c49 0x154a11ec03d036a 0xe1407f423f8306) (w 0xed41048087043e 0x7920eec69503ba 0xe6c1eb41e584d2 0x10d2121c46900ca))) (q (q (w 0x11f2123c5b10c0a 0x41c35742499b76 0x15e02b81e48497 0x420f2c455058d) (w 0x69c10b42198432 0x9362a28010842f 0xc446e1853500e1 0x1bc40e940718306)) (q (w 0x93e07780c483a7 0x5be0b7808706e1 0x323452c83130441 0x317441b425581c6) (w 0x54000825484b7 0x30143c48a190b16 0x157c32b80050f86 0x29f427181670aaa))))) (q (q (q (q (w 0x5610780ae8003 0x8c45ed40af8b2e 0x162c1948e3b01b2 0x2344057834b04ae) (w 0x158c3d687830612 0x22dc47d8c030abe 0x164a057cb591a9a 0x600080af002a)) (q (w 0x1bcc52086c11a09 0x60c000801591be 0xa7c0b289ce8003 0x11fc3a2823a815f) (w 0xe64564416594a6 0x22ba118c93f0cfe 0x974062423b841e 0x8ea12ac4b701d2))) (q (q (w 0x6c44624261839e 0x16043134263814a 0x9a42cd88ae84d3 0x24ac25b8245106a) (w 0x95449a83651446 0x12dc26d8ad509ae 0x98428e877f1202 0x9ae29785351292)) (q (w 0x248c12282691059 0x10f41b283091102 0x2cc00780310292 0x2ce13582610a3a) (w 0x288c41982691251 0x10f41b28ba5048a 0x9b6007851d0292 0x9841368ba511fd)))) (q (q (q (w 0x34b2136c0b304d6 0xd542df42759696 0x28dc0e587a104ea 0x69c2d682ab035a) (w 0x9b213ac2850cea 0xb6c723426d8a5e 0x2c7213cc69312f2 0x184c134828186b6)) (q (w 0x240c4968149087a 0x10f213cc00f04f2 0x147413c89f304f6 0x2cc135853504c2) (w 0x82059c52f04da 0x32b2130c75506ea 0x1194696426b834e 0x125c008426d8b3e))) (q (q (w 0x39dc68842798916 0x1a4414b820084f7 0x1b0c0ea871703e6 0x197c24a802b1896) (w 0x1b9401885eb0022 0x80600781770ea2 0x247430989790501 0x20a40ba832f15fe)) (q (w 0x245c511891504d2 0x73c1b283090062 0x3c47a8149087a 0x246d984668503) (w 0x1d443d18177087a 0xa3610089f302ef 0xd2c19782db1039 0x167c2d4857b02e2)))))) (q (q (q (q (q (w 0x1d541308011092a 0x288c49442618bd6 0x15e42ba83651b66 0x3c47f8149087a) (w 0x2074706889e851f 0xa3c688832f05b6 0x248a147c2610df2 0x32542bc85751b66)) (q (w 0x23e44998149087a 0x1d741848261051e 0x3c1408031051a 0x14ec3ae4149839e) (w 0x39a428e820104c3 0x15ec73b83488503 0x22b4142867504da 0x9b63a882db0612))) (q (q (w 0xa04734851d04c2 0x14740a481cf0352 0x125402341498166 0x7863a981e10b46) (w 0x81c1f180f90021 0xd1c40940f98ea6 0xa0608688ae84c3 0x20d419782610475)) (q (w 0x7842bd8171031a 0x20d207cc30901f2 0x22ba0f0c57b02ae 0x78448082619aa2) (w 0x22bc5a7820e851b 0xa464a28309051f 0x1bec040867101b9 0x254425e85e90b36)))) (q (q (q (w 0x5fc2d08813093a 0xa04279829102e2 0x3e40f0828d0986 0x2cc0a4891f0a3a) (w 0x15ec68e883481bb 0x52418480b3123e 0x252429d890104c2 0x20d2059c14901ba)) (q (w 0x3762a8857b13b6 0x5262ba85790bc9 0x293a130c2451069 0x2dac0ff89490aa2) (w 0x1bfc12288350232 0x7fe20980108233 0x2e0a14aca911291 0x2fc43a86e100ae))) (q (q (w 0xa6e548890080af 0xa7e27c85e90021 0xf3a0f9c00f03e5 0x3c1b042a7801e) (w 0xac60078780855f 0xbc207ec00f01f9 0x3c08d42b3801e 0x45e00781168237)) (q (w 0x7d2006c00f0019 0x3c14b41f5801e 0xade0078420852f 0x6215cc00f07a1) (w 0x3c2254019801e 0xaee1da8602801f 0x952006c00d0189 0x5b212ac78d15aa))))) (q (q (q (q (w 0x3bc0e9405780ae 0x60c147894483a7 0x8ea147c91f0612 0x32fc02b42cf83d6) (w 0x1bfc08685e90312 0x15e66e80bf1b8a 0x15c169cca31069 0x15ec16942d7850a)) (q (w 0x8ec142830905ae 0xb4e1678945051e 0x215406e822f1291 0x1df440940dd9aa2) (w 0xc240f08293004a 0x1a8c0088945050a 0xa5437f810d0bd2 0xb3c16980dd1202))) (q (q (w 0xa4206ec28f0476 0x78414985a102e2 0x13e40048901052a 0x1bfc086829f091e) (w 0x37614780dd115e 0x78625b8ec504a9 0x97413181d30019 0x130c146400d896e)) (q (w 0x9a4511892a83a7 0x9141b2823b106a 0x130c3bf810f09ae 0x12dc6668085096e) (w 0x2546a886ff021a 0x21648f8935115e 0x2cc042807b1201 0x104c22b81e0810b)))) (q (q (q (w 0x1dfc6a8800d18ee 0x36a403d88351202 0x247c18480dd0166 0x22bc08680850df6) (w 0x252405989ea801b 0x3e2006c00d010b 0x258c4a440958526 0x74e0e9800c83c3)) (q (w 0x1cdc12086c303d1 0x33346b886b10db2 0xa4c02384590912 0x195432c80f90a96) (w 0x43400680dd0ea6 0x8ec2c1892b0dfe 0x23bc45781d31202 0x74c4808295126a))) (q (q (w 0xa4c342809e808f 0x3406e875301f2 0x464006c085008e 0x1fc11440478306) (w 0x21630a822b1bb2 0x38c042893b1255 0x231410780471202 0x120445786ff0826)) (q (w 0x3746d48835020e 0x11e48f8309001a 0x26145fb81f517e9 0x34c437d81070826) (w 0x144436e8088813f 0xed437d810d00b6 0x20d4122891e8113 0x3740068047013e))))))))) (q (q (q (q (q (q (q (q (w 0x13e404a80dc808f 0x78400680470502 0x2b3a006c0b30612 0x106c41540478eae) (w 0x5242a38010812b 0xc94106409f8af2 0x3e60e7800c81bb 0xb6c018835d114d)) (q (w 0x15240bb41199cd2 0x2b3c0cb853e8293 0x27ac3ae4177844a 0x5da0a4c149032f) (w 0x1aec4ab41778312 0x5dc40e832f0daa 0x8401882db0ea2 0x74c548875c83a7))) (q (q (w 0x35420a4c14913e6 0x5240d441d3813e 0x2cc00680f90232 0x3473a800d1cce) (w 0x9d41fe80ea81f3 0x46601888a681d7 0x1b742d5828b09ed 0x12042198011086a)) (q (w 0x31e4634881d020e 0x1d6c37c861905b6 0x52637c8e4b0b12 0x5243ae80691145) (w 0x1a616d88ad05b6 0x392c034871d0191 0x3407c81a90df2 0x1e843e080ea80d3)))) (q (q (q (w 0xaac51b81cb039a 0xa141e488a5035a 0x6a416d84e302ce 0x7413640c9839e) (w 0x32543ae87510fba 0x73c0d488a51146 0x3407c80690192 0x34733800d05b6)) (q (w 0x25604a891480d3 0x752064cccd0f19 0x1cec21886c30162 0x197c691812909ae) (w 0x3364018874f021e 0x2a3c45840b18dd2 0x35c05882db0612 0x333405f801719b2))) (q (q (w 0x1ba463b815500a6 0x73c37c8031096e 0x227a00bc433020e 0x240a00bc01700f6) (w 0xb6c00b405380f6 0x4a4064401782d6 0xbb43aa81f1024a 0x1ba425b86f90042)) (q (w 0x35c4406407b9cd2 0x8040d3801b195a 0xc447389171246 0x25e4309874f0e3a) (w 0x227c2c188a48037 0xb6c309801b113a 0x5c03d819712f2 0x19340cb4017839e))))) (q (q (q (q (w 0x2cc0068069002e 0x5e51f805c801b 0xc241a5832d1171 0x1bc03c82ae8037) (w 0x1a6074824e80bb 0x12d43e5407b8122 0x30c2048c1cd0d82 0x2444477893d11ae)) (q (w 0x3a32058c23b001a 0xc240c240b380f2 0x3bc74d801a8193 0x204c66880d701d2) (w 0x240401c892b0192 0x24f446b81830ec2 0x8ec058800d1222 0x2c613088af020a))) (q (q (w 0x61c097807b016d 0x342c61c407b820a 0x2a205bc19d0b52 0x5c45a740a98a76) (w 0x154474340eb8476 0x12c49a80bd0cea 0x2c448f823b1222 0x2514006830901d6)) (q (w 0xc9475840ef91de 0x1a426b86fd03c6 0x136437880bd03ca 0x168c05b892b0aa2) (w 0x3bc4a48757192a 0x2c448f82cf0476 0x2404006830901d6 0x78205bc8ef128a)))) (q (q (q (w 0x247c05b851d0a92 0x41448083090162 0xc1678157106a 0x2d1a05bc00d1222) (w 0x63441a88130612 0x247c11d81710312 0x6044a440bd8162 0x247c0018901066e)) (q (w 0x3448880b70162 0x3ae409823b017a 0x70c2e882671255 0x2b404684310d4e) (w 0x1a4059809900f6 0x1fe411d82cf01d2 0x2dc25080170322 0xa5a03dc0b1123e))) (q (q (w 0x10bc25d80d50266 0x10c469e80b3185a 0x13643c9812f0d56 0x128411d801700f6) (w 0xcdc4a4831701d6 0x2c448f80bd016e 0x2c5441a81051a2e 0x240419b8949062e)) (q (w 0x2f400689110006 0x2c448f82cf016e 0x8ec0c0881280f7 0x2444058804b1292) (w 0x9f4495408d801a 0x20d414e80170362 0x24042508317162a 0x12c4a480b70006)))))) (q (q (q (q (q (w 0x63400689110476 0x2c448f807b011a 0x12c4a483171a2e 0x2c4006891100f6) (w 0xfe01f84da80f7 0x1df2046c5490945 0x204c4a282870612 0xc5c03040998476)) (q (w 0x340c4802f1292 0x204c058891f0476 0x5cc59140618132 0x1864098061106a) (w 0x4ac495830904cd 0x8ec00684a3011a 0x236058891f00f6 0x2cec495812b0535))) (q (q (w 0x8ec0468949062e 0x251403d80b1123e 0xd9430a8726811b 0x24040d380a91256) (w 0x35c1598283057a 0x2c5441a8105025e 0x2340178949062e 0xb3c00689110476)) (q (w 0x1840c6807b0106 0x24aa04cc0b1123e 0x26400b822b13c2 0x20d4082812f01ae) (w 0x244418b82cf162a 0x1ec041849d0476 0x634046802f1292 0x34058891f00c2)))) (q (q (q (w 0x5c5d281ce802f 0xe4496402f915a 0x1ee5aa821a80c3 0x1f401782db002d) (w 0x151c102402f801a 0x3a04562408d8b52 0x26614286751c36 0xf32054c1a9002d)) (q (w 0x4428987350c7e 0x168c68584651a46 0x15241e181290b52 0x73c3bd87510dca) (w 0x2b600680170eba 0x67413c808d0b4d 0x5fc3ff80c70312 0xc242c4827b169e))) (q (q (w 0x73c39c81190e3a 0xdec0178017015a 0x399c00b82db001a 0x73c00b402f802e) (w 0x2b610e83f2811b 0x6741028acd0021 0x388c39640b18b1e 0x2444fb40b398a6)) (q (w 0xc418480a301b6 0xe740a683c9002e 0xb6c006837b0ab6 0x24604680a9002e) (w 0x244051c16b002d 0x18603088f08123 0x35c03480410035 0x32467f87ff19a2))))) (q (q (q (q (w 0x16e4369833b0306 0x227445481030146 0x234374800505b6 0x1d7400b802f0122) (w 0x140c1bd401b802e 0x5a00dc01b001a 0x2e9a00dc01b13e6 0x9ac45240918eaa)) (q (w 0x2443fc82db0ffe 0xbc3aa875d0a92 0x246006807d002e 0x28e3aa81890161) (w 0x28c054cb151039 0xbc1bd809105b6 0x6c03e808d002e 0x2c543ae408d801a))) (q (q (w 0x207442d86d300ee 0x23416d80a3113a 0x6c03e875506f6 0x27cc0178017001a) (w 0x341bd8003002e 0x5e185826e801b 0x1b2200dc3dd126d 0x1ec4d4402f8df6)) (q (w 0xcc40a782e880ef 0x1c2c18182a1004e 0x177c02685e0804f 0x26a412f8992809b) (w 0x2af412883911572 0xf601e839d011e 0x384c70b811b0331 0x47c05d407b8dfe)))) (q (q (q (w 0x76c2eb408d8ea6 0xc5432789e88123 0x2c609c88b08147 0x2d6460181d10f85) (w 0x2ee0c180b79a9a 0x2f63858d9f0591 0xc2405d8e3b0695 0x38ec0a240c78306)) (q (w 0x2af44b1803d0f86 0xc2c1ce808f04a2 0xf609f803c8193 0x2f206ac54d0499) (w 0x258c0a383290846 0x1a8205ec12d13d2 0x237a06dc5f10492 0x242a074c8e10006))) (q (q (w 0xcb424640eb82f2 0xde2077c6810396 0x1efc0268c0b0cfe 0x13610a878f0f3e) (w 0x45a07bc0f711c1 0x2444f40f989a6 0xe4411e40099142 0x63c08880c4821f)) (q (w 0x3541c182b10b02 0x12dc6a484dd0a8a 0xed407c41118dda 0x3e62bd82091b2e) (w 0x19040a580d70239 0x12fc23541198616 0x42e37d81d90216 0x1ae03e806b1225))))))) (q (q (q (q (q (q (w 0x1a4062879301a1 0x6dc25b81f304ba 0x12405286f10026 0x4ba024c6fb0b62) (w 0x41c0c48d9300ea 0x6cc2ba809e80eb 0x234458409f8026 0x2282024c8ad0092)) (q (w 0x12dc1c5408d841e 0x964197881d1312 0x34610786fb000a 0x229a08dc20f1159) (w 0x83c451411d841e 0x35c1d2889e824b 0x1d425584b7113a 0x6ac37d898901f2))) (q (q (w 0x23408e820f114a 0x34402440f9824a 0x23407c820f03ba 0x1d440e4049823a) (w 0x96400b832f01ae 0x66a00bc203000a 0x1bac18480e303ce 0x80c44f80171162)) (q (w 0x23404f85b1041e 0x47407c80490d26 0x1cc0544017824a 0x5bc1d88011041e) (w 0x126043849b1616 0x229444e80a30179 0x141858049041e 0x5c02180230472)))) (q (q (q (w 0x83c4584049801a 0x5c021804900eb 0x1dea024c11b001a 0x138c024809f841e) (w 0x12c13b4049802e 0x27a41078a468153 0x10c03a86930616 0x1d6024800d002e)) (q (w 0x5c2718d6b0151 0xc024807511ee 0x4644524049802e 0x1d600684e30162) (w 0xd5c1c380d7007d 0x62467f8007021e 0x30ec40e863f0846 0x1474192832d065e))) (q (q (w 0x1c2c185896304b2 0x16cc27180050162 0x83c349800d0de2 0x12400980170046) (w 0x6746858498800f 0x19c28e863f0312 0x22b4185896313d2 0x1d5c01c84e30162)) (q (w 0x83c00687010086 0x1242d88203000e 0x138c04f80170046 0x3fa003c11d002e) (w 0xed4061821f0706 0x4e0468209010e 0x8e3ff81870101 0x41c27a855100b2))))) (q (q (q (q (w 0x83c44e8153103a 0x1bec25b825d00d2 0x340028701011a 0x1764003801302ce) (w 0x24462e80b08027 0x1c2718203007f 0x12600680130bb2 0xc2c0518d6b0179)) (q (w 0x83c452889d0162 0x8e427180050092 0x3400980430bb2 0x124104803e8093) (w 0x1764003801309c6 0x31740034013801a 0x83c058403f8bb2 0x7fa01fc00d007e))) (q (q (w 0x54a024c1070902 0x12440e8059800a 0x82410783b5136e 0xbc0008167010e) (w 0x1c009803f09c6 0xf42cc40018bb2 0x22a444e89e90192 0x1462e80070616)) (q (w 0x1112003c00d0162 0x2c5440e818900e6 0x258c0b7849b0a3a 0x1f403a830b115a) (w 0x1e003803918ba 0x83c00380b10019 0x1e107877b011a 0x28401381c70f41)))) (q (q (q (w 0x1c2c002832f1626 0x35c01140138616 0x343808ca704fe 0x1a4020804c8047) (w 0x40c5b481110b5a 0xca401180c7113a 0x60c69f8351065a 0x22c440e81070612)) (q (w 0x59c0a98caf114e 0x12dc00084e3000a 0x280c6404023800e 0x48c1ca86c508ca) (w 0x12dc11281891312 0xcbc009894e804f 0x2274013881d0027 0x258c004851d0846))) (q (q (w 0xdc1858c3b1146 0x59c00b84c30e16 0x207201bc00709c6 0x2444e8157004e) (w 0xdc45888a30a92 0x130c00384e30046 0x1c9421180128013 0x4e3858c3b0616)) (q (w 0x8e0048501113d 0x1ed42328289134d 0x37ec07d85a10ffe 0x8940c4857b0032) (w 0x138c00b8157103a 0x5da013c0071146 0xc9411687b507c6 0x41c0c4857b041a)))))) (q (q (q (q (q (w 0x228c0138157103a 0x8c00b80011162 0xe2a000c00709c6 0x610780010012) (w 0x4006870103d5 0x140b38676800f 0x1b3400740098002 0x161465285151bba)) (q (w 0xf0440a40179aa2 0x11c418481851016 0x2fb40348017056e 0x333463b80010072) (w 0x5e37f810d096e 0x60c20380d70011 0x12dc271837f194a 0x142004c0410016))) (q (q (w 0x354427786ab02ba 0x104c008815518ee 0x1bfc08684b7199a 0xd3405780090e62) (w 0x12dc6668c7702aa 0x35442a886ff021a 0x2c4c12d4009802e 0x1bb409781710612)) (q (w 0x329420384db02f6 0x317440a400b86fe 0x24a2013c1870047 0x69c13882851492) (w 0x17b42f981f703f2 0x7cc0b082d10392 0x1bfc00081a30d9a 0x8a01bc10d03be)))) (q (q (q (w 0x18c01b87670496 0xc240c28027025e 0x1aac37686f10eb2 0x2c209801119b2) (w 0x5c004885500d2 0x354400680010e02 0x43425b8ccd18ee 0x2092004c0070dfe)) (q (w 0x2e00481570a02 0x140400085211009 0x5e0868cd10306 0x24ec47f808511ed) (w 0x140400088f90446 0x166c27b8551072a 0x23da011c10d0dfe 0x24ec48188ff02a2))) (q (q (w 0x14040008c5d174a 0x1b7406582af0076 0x5c06b86710046 0x1c37f800b0092) (w 0x1a2c2ff400b8012 0x20cc22c882b050a 0x224288823300b2 0x59c08686ff0002)) (q (w 0x16c36e83b509c6 0xec48d83ec8047 0x1544011801701e6 0xed402d8c0f03ea) (w 0x1c086800b1a62 0x2dc053400b8012 0x5e00080050306 0x59c004800b002a))))) (q (q (q (q (w 0x55c414400989c6 0xf040b1400b8012 0xe415b8015812a 0x53427180010986) (w 0x33440ad88088047 0x245a013c10d0002 0x2454055824701de 0x66c49d892101ca)) (q (w 0x35c04d8a910612 0x105c01188f5004e 0x1bfc1e4800b0092 0x4271800702ce) (w 0x1bc400a40238012 0x35440898cd90dda 0x138c00084c3096e 0x9cc05a4015829a))) (q (q (w 0x36441eb40278002 0xad44d480650736 0xd9c35d8527004e 0x255c110809b0e86) (w 0x5447a80e30336 0x1c0b380050612 0x8c471800109c6 0x245a005c00b0012)) (q (w 0x24741eb8811186a 0x149c4d48dcb0736 0x884490893106ce 0x16dc47a8a910336) (w 0x1e8402080650fce 0x1afc48a819f056a 0x24ec6b380270d76 0x26c3a183091a0a)))) (q (q (q (w 0x8c471800b01ae 0x59c00080050012 0x12543ab400989c6 0xfe42d185a10022) (w 0x15ec112800d0e02 0x22c4009881c8017 0x4e184802702ce 0x25408685e903a5)) (q (w 0x258c412851d04ce 0x1bfc0ab88371522 0x242c483090026 0x1b8a009c4e30002) (w 0xab425f85791932 0x5637f8aaf1b8a 0x4ea011c15b0001 0x31436680150e2e))) (q (q (w 0x1bac09789e500f2 0x24ec15a882b0082 0x146b9882501c6 0x43437f85e90002) (w 0x357441940158612 0x37640458025105a 0x13e414f837d037e 0x26a46e58832804b)) (q (w 0x14742938931143e 0x208c4eb822106ce 0x1ec3f18825004a 0x20ac3b486bb033e) (w 0x26c3a18d05057a 0x1fdc00a80d71276 0xc2401380230f32 0x6ac37f810d02ae)))))))) (q (q (q (q (q (w 0x140b380130e3a 0x4e00484e30002 0x2c28e896300a5 0x1c37f841b0bd2) (w 0x4c0c481070612 0x77c638400b8012 0x15402b8cab0d46 0x4bc6e4805d03ea)) (q (w 0x17a46e281890002 0x166c37081070dfe 0x116c4f140158af6 0x154655816d0b76) (w 0x25c04540259b8a 0x9409382790066 0x5433880f3005a 0x37142cd85e90dc2))) (q (q (w 0x2c00386ff0836 0x15ec0c48107044a 0x312004c0090026 0x3fa005c07f1a62) (w 0x2e44d800b0576 0x20da009cd070221 0x2400688270086 0x96035890e802b)) (q (w 0x5c470402d8012 0x1f4479890b0072 0x399440340338012 0x8c00a88e101ae) (w 0x140a980171276 0x4004890b000e 0x244c006803302fa 0x5e004807d11e6)))) (q (q (q (w 0xce6268ecd198d 0x35c03480410d05 0x62c133817d0066 0x55c0118015100e) (w 0x242c0068001000a 0xb447989130a92 0x2400b83090b12 0x5c280807c802f)) (q (w 0x105c27040338012 0xf246fd80db0aee 0xde00480c10b12 0x90c20f852700ed) (w 0xdc074819b0442 0x41427687cd02b2 0x1d7c06083251c76 0x1d0c17a80270d06))) (q (q (w 0x55c01182a11276 0xa144ab80e30612 0x130c0198589005a 0x40028913002e) (w 0x5e004890b000e 0xf04483402d995e 0x35c3c98bea8067 0x209c087818b00e6)) (q (w 0x55c0a3851d0a7a 0x16cc00b831712c6 0x1f401188070942 0xcc004890f005a) (w 0xce00480170002 0x236c3e1809b1d5d 0x191c32481410a52 0xd446818963060a))))) (q (q (q (q (w 0x2448580050326 0xa1400b83170e3a 0xb601680330002 0xc5c0168dd511e5) (w 0x2c9200bc009002e 0x1cb41fb86bf0542 0x18413981a7042e 0xc240c1807111a2)) (q (w 0x40018005047e 0x1f400680170086 0xa946c3402d8012 0x364150876f0e5a) (w 0x95c4d487b301be 0x18ac13984010f8e 0x8e44688d4d061a 0x1411f83090306))) (q (q (w 0x1f402180010006 0xb400680170012 0x4140ab8014805b 0x35c0c68083025e) (w 0x23c4011893b102a 0x5c021800100c2 0xce0168007001a 0x5041868bbb0369)) (q (w 0x258c0a3853d021e 0xe618b80011ad2 0xcc01dc31704fa 0xca4105403d8002) (w 0x35a44b18147060a 0xa1422a8317000a 0xcc01e803f8002 0x135c36e80348067)))) (q (q (w 0x446d985470cb6 0x6a01ac6f10002 0xd940af83d5073a 0x34c15682cd09ba) (w 0x308c03187791b36 0xacc04b80690666 0x7f4276818b0afa 0xcc00486f1006a)) (w 0x540398007020a 0x8c40a84a102ae 0xb400680170086 0x37))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,712789),(2,67),(3,1490997),(4,1761333),(5,8892375605650248097993),(6,983093),(7,968384434159108228),(8,14631420108),(9,9335020892328396316820),(10,959353590370443294),(11,704565),(12,9335065932723656401095),(13,1085493418572873781),(14,1139534415615606897),(15,1085494519158644788),(16,1121520016971981000),(17,434193),(18,963838497495187542),(19,4026966063),(21,1139543211977056444),(22,15034130485),(23,16577650790),(24,2040039),(25,14294777909),(27,16874228875349088816061032544616233909477478794212710243729424),(28,68726993748021),(29,959335447623278633),(31,8389533749),(33,139102516093015),(35,623996742056098349066193469599),(36,1108003719524982943),(37,1139537705760907317),(39,309517050156026528429735657502),(47,1248986027458586655322505057374892405438300176),(53,1085485166262747222),(54,68724778934340),(56,8389402690),(62,15034138720),(69,139103322218702),(71,68726389661775),(73,508967234589573165),(76,2515298596435215224259082484809769),(78,262472608100391528860626681897),(81,68726255165485),(82,1085494519158989007),(86,633898146455049156636217442440),(88,117659959001209),(89,17614360282423148863547569194605281284),(92,72846340952475784269037701),(93,1824016129711480898),(94,2535578531065556475606997878145068),(95,126457260597391),(96,117661972430864),(98,9798992004),(102,4868342873544214713273781425176629),(103,120960574963764),(106,139103053717710),(110,569519521387264297964976390207),(112,64080447601127274584899666),(115,10000425012),(117,117656066662507),(118,10000310324),(120,14295408692),(123,9335016381576574042184),(126,73752592523262044147015828),(128,136903627702419),(129,117110202990664),(132,250089278182088114108220383238),(133,8855477612803689996489),(138,9335137999664482885833),(139,1040453574142976132),(143,76473450461726246140805320),(144,9335137992516717682876),(145,8302025743298779676831),(150,37783064411067312673112124),(152,33854018585813373099032620),(155,69218862224584632196636732),(158,9335137994716479037604),(161,7822131114274600943682),(163,8389099567),(169,58280626372639),(171,434207),(178,62128916865041),(179,876630),(180,4612140933120600080404),(187,77379738971039950930772127),(192,8388943889),(202,12684795956),(206,9445746396066267529375),(208,4169419075902199070751),(210,17614319648279299286438449610846519300),(215,55530236583941),(217,1080990919061856388),(220,626470506440724837014913581108),(221,819750800901324841),(222,9335083923479846879284),(224,125905155432500),(226,4169419066555477917737),(235,8892362091552159899794),(246,1024031),(247,508963389520404553),(249,12483674284),(259,1139543211977195725),(262,569519521387264314457717989526),(264,11074183220),(265,74962403858601421067067409),(268,73753367358584481774158025),(274,123709488152735),(275,53332153065504),(278,968356390840885310),(280,56631359037513),(282,74960116151608251987828777),(283,77380144799409572540940448),(293,968361340992364677),(332,262472608211071987804788867116),(339,139100905914420),(340,12013690932),(341,55529297059881),(345,72846082598947121181892744),(348,990909025003536436),(351,12684927028),(352,16443416628),(353,16443547700),(354,56630687899679),(355,1499188),(357,508963389319077961),(362,139100906020916),(370,4612194985665668923458),(378,62126568210473),(384,14362001460),(390,3020234784),(439,1139534415615606868),(452,126458200227942),(478,32040297616812779986280454),(497,1153060607929049303),(512,15053020595190753755202),(521,1108005919286091926),(550,62128246087753),(576,118211393167519),(584,262470492037476332793393168428),(620,120960574849172),(628,1139534415213010996),(629,7748326147773932134452),(630,8301967182756440096913),(633,122060220711062),(641,8389402711),(658,2535563671855448907461402672087084),(667,563005484463398985),(714,1108007568553533587),(738,9445746393866841620625),(740,16912449588),(749,9335137994716411928752),(750,120960709206068),(766,55531042119757),(838,2535563672762327775647406762737694),(857,3154452512),(858,6510313503),(897,34087612178449),(899,16643981364),(918,454896551270432809),(927,463922444504735766),(929,29140078370836),(931,9445746392767397470368),(943,117661972545566),(957,14363033782),(972,123705862897680),(975,1819512527466643500),(976,1842030525603495980),(986,1157564204669861984),(987,252559716803036370987714134020),(998,3318097),(1015,68723436593188),(1031,68727664844845),(1032,1139543212379906212),(1059,42336097189896),(1088,454900949786730537),(1096,391858250309730311),(1181,55528894308372),(1191,8389378110),(1201,8389361724),(1222,76473450434700800018342033),(1225,8389509182),(1227,135120634412843012),(1242,426024),(1266,905311496099233937),(1268,8389492796),(1272,2039860),(1280,68725584339012),(1281,108307264643142),(1294,563005484866117705),(1305,9298172442926566744188),(1309,8389492828),(1315,1080989267109322861),(1325,454910296508121096),(1330,1026930678417760325),(1338,508962286787174438),(1342,53332622876704),(1344,222108462850094),(1373,8389304380),(1374,56630956449865),(1394,1080990368634101844),(1412,9335151509363249086587),(1418,8389320735),(1419,16912924733),(1447,62126433837088),(1452,6510305312),(1454,477434892654231593),(1462,62129320009798),(1478,2271892347914856037619194541916176),(1483,68726255427661),(1484,56631425687559),(1486,59380540940324),(1494,770107),(1529,9335151509363249086651),(1533,9445872508951535780027),(1559,1002757728983297929059017834500),(1568,6510329941),(1580,5838725142),(1589,968384431474663519),(1622,40134926172177),(1631,549711270947254738863902572686),(1636,76473782561666368001384636),(1640,905310946343420049),(1663,10671546500),(1665,3557163039),(1666,3557179412),(1675,14832083004),(1686,62129789599785),(1694,9150634525732254580777),(1702,53331481927712),(1720,1153054010859307153),(1721,1139534415213011092),(1722,9445818460806795092077),(1727,495452590638293065),(1758,508967237542551600),(1763,454892702778335252),(1772,1085493418036633764),(1781,9076870068535266394247),(1800,393247),(1842,905324141086933137),(1885,8188207151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695335 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x224403180b30f6d 0x1b04150812f034a 0x24ec39680d701b2 0x6c49681a7035e) (w 0x6340ab8015020a 0x140118309102a 0xb40218001000e 0x2407580170066)) (q (w 0x340218947001a 0xec000401b802e 0x1d1c008401b8036 0x13b43ab819d1466) (w 0x5c41928015020a 0x2d3c17a88151a06 0x1c040118309050a 0x5c0218001000e))) (q (q (w 0x6c349802d001a 0x5401f801a802b 0x89c14c8592802b 0xc240c18027061a) (w 0x156c5d688fb000a 0x54000800900fa 0x2b200dc0170006 0x55c06087990106)) (q (w 0x3dc30a849b0046 0x5447f87530012 0xb600680170006 0x34145cc80df132d) (w 0x1cfc36086bd096a 0x5416283c901c2 0x211a019c0170006 0x17c1b782b300c6)))) (q (q (q (w 0xcc2a8856b131a 0x1d7c08280230182 0xe241ce8abd058a 0x142d9802d0096) (w 0x240c47d80070012 0x5c001801511fe 0x3992016c01b0b12 0x24ec060875f01ae)) (q (w 0x2407b802302ae 0xc00a8001000e 0x35d2019c00d002e 0x3046bf8b9d0942) (w 0x12c65683891a7a 0x23dc0d380330792 0x6c2c48753005a 0x4004870111fe))) (q (q (w 0x5c00180151206 0x1f3401b402d801a 0x35c00e87430f3e 0xca40828cd109da) (w 0x9c17a875f064a 0x8c18481570182 0x23ec003800901ee 0x5c00180151206)) (q (w 0x40168285001a 0x24a00ec5b30036 0x2b9416580990d7e 0x74025844d0712) (w 0x400480050b66 0x5c00180151206 0x6c2c4802d0d26 0x3aec35d8dc6803b))))) (q (q (q (q (w 0x33409783bd01ae 0x23ec0008007020a 0x5c00188f70d26 0x15bc0d04007802a) (w 0x23dc0d3802d000a 0x5400b8003003a 0xc1c00340238002 0xaac0e280f70212)) (q (w 0x69c0fd804500c6 0x7447b8a75050a 0x1d7c0c48001005a 0x5448180090046) (w 0x6c00680170006 0x12c0f78388800f 0x162400e88f7000e 0x24481802d0036))) (q (q (w 0x1e00b8003002a 0x2600385b30071 0xa436082a3185d 0x1cb40b487ef0f3e) (w 0x140d380a31102 0xc2c392814711f6 0x5c00180150e16 0x22000c0070002)) (q (w 0x1c00088f7007e 0x600b8003002a 0x2a0404e4007936a 0x59c5ac80bb0013) (w 0x40c2cb846d0d66 0x147427180050306 0x17242ee80d50876 0x228c2d980070002)))) (q (q (q (w 0xb1c00085c909d2 0x44f8400d8002 0x3416380b0802b 0x4163400d8002) (w 0x400a8706802f 0xb545fd400d801a 0x2c5c68b401b8002 0x438e80cf003b)) (q (w 0x9e00083008047 0x9c25b80230019 0x1f2014c001058e 0xa4271800500e2) (w 0x345c15c402d801a 0x4006806f00f2 0x33fc0e081368067 0x4bc07a8c59103a))) (q (q (w 0x6043ff818d0066 0x1c74078802d162e 0x40148007001a 0x1c42e4400d802e) (w 0x122014c8990002 0xb609e8dd90da2 0x165409a86d10431 0x84400784bf09d6)) (q (w 0x1544279802d0382 0x207408384811882 0xb0c44f88a902a6 0x3e0008899001a) (w 0x1a1c15f8bf303e5 0x47c0dc8811003e 0x432c800d0586 0x2d643598008803f)))))) (q (q (q (q (q (w 0x260c180bb1a9a 0x22a444e88a70462 0xa444c800f003e 0x29f2007c8a1000e) (w 0x39c062818318d6 0x41c4f28083046a 0x2200fc001030e 0x7c44e8dbd0cf6)) (q (w 0xa1440e81650ffe 0x22a401388ad02a6 0x1c44c800d113e 0x343bd400f801e) (w 0x44f8800f09c6 0x7e00080e6801f 0x652013c00101d9 0x415440298002))) (q (q (w 0xce00082c0805b 0x70201ac0010585 0x415340378002 0xee00085dc8073) (w 0x172201ec0010379 0x4274403f8002 0x11600080f08083 0x7ca000c0010371)) (q (w 0x994016801f007a 0x176c08a81d70036 0x1d2401c8b088037 0x408f86730d0e) (w 0x600680350cb2 0x264c17f830f0261 0x6ea00fc12d129e 0x17dc6f5801f04a6)))) (q (q (q (w 0x22644c986730c62 0x45c01b80b8803f 0x1804083857b0826 0x3322016c6fb014a) (w 0x15d43a580110e12 0x4604580350aa2 0xde01f8b171575 0x228c45687b50035)) (q (w 0x3444f8037001e 0x17140088d708037 0xd2c3ff82f9031a 0x207419781750e06) (w 0x6c3da83e302ee 0x1c00788a3115a 0x3444f80370bb2 0x7c000803e8023))) (q (q (w 0x1804016881d065e 0x44453802f0b62 0x228c45680070036 0x6006877b001e) (w 0x32fa008c2851c21 0x9c125401b817e 0x9e01a8212803f 0x6240918019008d)) (q (w 0x1194008881d044a 0x42c45386751a5a 0x1c0008693002a 0x8b200cc00f1146) (w 0x6ca016c5d901ba 0x1ffc01688a7003e 0x41c2bd8693004e 0x2274008881d0312))))) (q (q (q (q (w 0x228c00080070032 0x6c106401f801e 0x7c01880210202 0x15ec11281070312) (w 0x3c4518011103a 0x1dec00380010032 0x2072000c017001a 0x3601d851d0d6a)) (q (w 0x344858153104d 0x23d2006c8a31132 0x226400688fb0286 0x227421d8008801b) (w 0x22a444c801301aa 0x26003803b008a 0x12dc0048023007d 0x228c00688a1113e))) (q (q (w 0x124404e4009802e 0x1acc2cb855f0bfa 0x60c5ac830d1882 0x226400388a50a5e) (w 0x26000800902ce 0x3650e8b970d19 0x2600b80091145 0xfc0218017115d)) (q (w 0x22dc5ae400f8012 0x1c001800f11f6 0x140c00440038012 0x138c03e80150006) (w 0xa409040038012 0x5c45240099ae6 0x2e305800a801f 0x243a007c001001d)))) (q (q (q (w 0x2403540118082 0x262c4803f0022 0x4645084b70045 0x260018009002e) (w 0x4e3a983e3046d 0x1ffc17c818d0056 0xcbc38181750696 0x4a00cc003002e)) (q (w 0x20742bd8189040e 0x4e00180170032 0x1c00980171159 0xc2c4803f004a) (w 0x2c02788a68027 0x2272005c0030b12 0xc2c4800b001a 0x74091400b82ce))) (q (q (w 0xc0c4871d0936 0x1b45008400801b 0x3444e8a650a6e 0x2c19683290f42) (w 0x1c2c407889f103a 0x22b40f6800102ce 0x4c0048005002e 0x5c3bd400b801e)) (q (w 0x26004800b001b 0x2e11a806314b5 0x138c40e8b150161 0x138c00b80b08027) (w 0x3f200dc0090033 0x114019871d003a 0x280a00ec0030312 0xe7404784d9171a))))))) (q (q (q (w 0x2f428e853d0a52 0x227458b818112c6 0x11400988a9003a 0x203c38e80030b12) (w 0x5c00780090e16 0x3400280070036 0x5c457800909c6 0xa140034009802a)) (q (w 0x3640e80091c22 0x2272007c3b50449 0x229c00781b30016 0x89444f839516da) (w 0x6240208007020e 0x3445288a10af6 0x243498003007e 0x149444f40038002))) (q (q (w 0x19f433d82ff061e 0x28ec17289e90022 0x243498167148e 0x5c0008003000a) (w 0x27a2001c019002a 0x243498a47162e 0x5c00080030e3a 0xb8015115e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h14 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z2674⟩,⟨⟨(R u76 Z184 76),Z4037,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1197 32),Z2035,(R u63 Z2824 63)⟩,⟨⟨(R u76 Z542 76),Z4121,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u14 Z1506 14),(R u37 Z2281 37),Z3052⟩,⟨(R u14 Z792 14),Z1752,Z2426,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3968,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2693⟩,⟨⟨(R Z349 u69 69),(R Z4055 u27 27),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),Z2057,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z593 76),Z4139,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1549 u78 78) u96 96),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z894,Z1775,(R Z2483 u108 108),Z3525⟩⟩,⟨⟨⟨Z88,(R Z3986 u27 27),Z88,Z88⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2764⟩,⟨⟨(R u1 Z417 1),Z4086,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1326 92),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z684 14),Z4158,(R u14 Z684 14),(R u14 Z684 14)⟩,(R u32 Z1609 32),Z2356,(R u63 Z3225 63)⟩,⟨Z929,Z1811,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z139,(R Z4018 u27 27),Z139,Z139⟩,(R u85 Z1156 85),(R u101 Z2000 101),Z2794⟩,⟨⟨(R u14 Z477 14),Z4104,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u92 (R u76 Z1440 76) 92),(R Z2169 u108 108),(R u121 Z2944 121)⟩,⟨Z766,(R u101 (R u65 Z1703 65) 101),Z2391,Z3318⟩,⟨Z981,Z1850,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1033 92),(R u101 Z1892 101),Z2678⟩,⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1202 32),Z2045,Z2842⟩,⟨⟨(R u76 Z546 76),Z4126,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u32 (R u14 Z1512 14) 32),(R Z2299 u173 173),Z3105⟩,⟨(R u76 Z810 76),Z1756,Z2435,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2698⟩,⟨⟨Z370,(R Z4059 u27 27),Z370,Z370⟩,(R u121 Z1271 121),Z2061,Z2904⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4144,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u63 (R u32 Z1557 32) 63),(R u14 Z2339 14),(R (R Z3183 u58 58) u190 190)⟩,⟨Z899,Z1787,(R Z2487 u108 108),Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z2768⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1368 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z4165,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2367,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z936,Z1818,Z2580,Z3666⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,(R u85 Z1167 85),Z2017,Z2798⟩,⟨⟨(R u76 Z489 76),Z4108,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1470 u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨Z772,Z1724,(R u63 Z2398 63),Z3323⟩,⟨Z985,Z1857,Z2625,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u101 Z1898 101),Z2683⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,Z1218,Z2049,(R Z2858 u127 127)⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,(R u32 (R u14 Z1516 14) 32),(R u101 Z2313 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z401,(R Z4063 u27 27),Z401,Z401⟩,Z1282,(R u57 Z2074 57),Z2909⟩,⟨⟨(R Z644 u5 5),Z4149,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u63 Z1569 63),Z2343,Z3198⟩,⟨Z906,Z1797,(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R u101 Z1986 101),Z2774⟩,⟨⟨(R u65 Z449 65),Z4094,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1393,Z2150,(R u121 Z2936 121)⟩,⟨Z730,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2382,Z3302⟩,⟨(R Z962 u27 27),Z1831,Z2590,Z3690⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,Z1182,Z2025,Z2804⟩,⟨⟨(R u76 Z501 76),Z4112,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1487 85),(R Z2217 u108 108),(R u121 Z2980 121)⟩,⟨Z777,Z1729,(R u63 Z2402 63),Z3328⟩,⟨Z995,(R Z1868 u108 108),Z2636,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z2687⟩,⟨⟨Z343,(R Z4051 u27 27),Z343,Z343⟩,Z1227,Z2053,Z2869⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,(R u14 Z1520 14),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1771,Z2464,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),Z1957,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z405,Z4082,Z405,Z405⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4154,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R (R Z1602 u96 96) u127 127),(R u14 Z2347 14),Z3207⟩,⟨Z924,Z1801,Z2560,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2790⟩,⟨⟨(R u14 Z465 14),Z4098,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u92 (R u76 Z1428 76) 92),(R Z2165 u108 108),(R u121 Z2940 121)⟩,⟨Z743,(R u37 (R u1 Z1677 1) 37),Z2387,(R (R Z3313 u96 96) u127 127)⟩,⟨Z970,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2594,Z3756⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4031,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1191 32),Z2030,Z2813⟩,⟨⟨Z530,Z4117,Z530,Z530⟩,Z1500,(R Z2221 u108 108),(R u121 Z3028 121)⟩,⟨(R u32 Z785 32),Z1737,Z2413,Z3372⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1874 37),Z2643,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,(R u101 Z1889 101),Z2675⟩,⟨⟨(R u76 Z185 76),Z4038,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u32 Z1199 32),Z2042,Z2829⟩,⟨⟨(R u76 Z543 76),Z4122,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1507,(R u37 Z2284 37),(R u92 Z3091 92)⟩,⟨(R u32 (R u14 Z793 14) 32),Z1753,(R Z2429 u127 127),Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3969,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2695⟩,⟨⟨(R Z352 u69 69),(R Z4056 u27 27),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),Z2058,Z2886⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4141,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R (R Z1552 u78 78) u96 96),(R u14 Z2333 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z896,Z1782,(R Z2484 u108 108),Z3550⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),(R u37 Z1969 37),Z2765⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1328 92),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u14 Z687 14),Z4159,(R u14 Z687 14),(R u14 Z687 14)⟩,(R u32 Z1614 32),Z2358,(R u63 Z3226 63)⟩,⟨Z930,Z1813,Z2568,Z3661⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u85 Z1158 85),Z2009,Z2795⟩,⟨⟨(R u14 Z478 14),Z4105,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R u92 Z1442 92) u96 96),Z2170,(R u121 Z2945 121)⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u63 Z2392 63),Z3319⟩,⟨Z982,Z1851,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u101 Z1894 101),Z2679⟩,⟨⟨Z286,Z4042,Z286,Z286⟩,Z1205,Z2046,Z2851⟩,⟨⟨(R u76 Z547 76),Z4127,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u32 Z1513 32),(R u101 Z2304 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z812,Z1757,Z2437,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1935 101),Z2699⟩,⟨⟨Z371,(R Z4060 u27 27),Z371,Z371⟩,(R u121 Z1274 121),Z2064,Z2906⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4145,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u32 Z1561 32),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z900,Z1788,Z2488,Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u37 Z1974 37),Z2769⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1372 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨(R (R u14 Z696 14) u142 142),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2369,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z943,Z1819,Z2586,Z3668⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4024,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),Z2019,Z2799⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,(R u85 Z1475 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨Z773,Z1726,(R u63 Z2399 63),Z3325⟩,⟨Z989,(R Z1865 u108 108),Z2626,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),(R u101 Z1901 101),Z2684⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,Z1220,Z2050,Z2859⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,(R u14 Z1517 14),(R u101 Z2316 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z402,Z4079,Z402,Z402⟩,Z1288,(R u57 Z2076 57),Z2910⟩,⟨⟨Z656,Z4150,Z656,Z656⟩,Z1591,(R u14 Z2344 14),Z3204⟩,⟨Z908,Z1798,Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u101 Z1987 101),Z2776⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1422 92),Z2152,(R u121 Z2937 121)⟩,⟨Z734,Z1659,Z2383,Z3304⟩,⟨Z967,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2591,Z3694⟩⟩,⟨⟨⟨Z174,Z4028,Z174,Z174⟩,(R u32 Z1187 32),Z2026,Z2806⟩,⟨⟨(R Z510 u78 78),Z4114,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u85 Z1490 85),(R Z2218 u108 108),(R u121 Z2981 121)⟩,⟨(R u14 Z779 14),Z1732,Z2404,Z3351⟩,⟨Z1001,(R Z1869 u108 108),Z2639,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2689⟩,⟨⟨Z344,(R Z4052 u27 27),Z344,Z344⟩,(R Z1229 u96 96),Z2054,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z558,Z4136,Z558,Z558⟩,Z1533,Z2325,(R Z3155 u127 127)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1772,Z2475,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4155,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R (R Z1603 u96 96) u127 127),(R u14 Z2348 14),Z3208⟩,⟨Z925,Z1808,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2791⟩,⟨⟨(R u14 Z466 14),Z4099,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u92 (R u76 Z1430 76) 92),(R Z2166 u108 108),(R u121 Z2941 121)⟩,⟨Z751,(R u37 (R u1 Z1678 1) 37),(R u63 Z2388 63),(R (R Z3314 u96 96) u127 127)⟩,⟨Z971,Z1845,Z2606,Z3765⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R u32 Z1193 32),Z2031,(R u63 Z2814 63)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4118,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u32 Z1501 32),Z2222,(R u121 Z3039 121)⟩,⟨Z786,Z1749,Z2415,Z3424⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1875 37),Z2644,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1024 92),(R u101 Z1890 101),Z2676⟩,⟨⟨Z186,Z4039,Z186,Z186⟩,(R u32 Z1200 32),Z2043,Z2838⟩,⟨⟨(R u76 Z544 76),Z4124,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u14 Z1510 14),(R u37 Z2287 37),(R u92 Z3096 92)⟩,⟨(R u32 Z797 32),Z1754,(R Z2432 u127 127),Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2696⟩,⟨⟨Z353,(R Z4057 u27 27),Z353,Z353⟩,(R Z1256 u27 27),Z2059,Z2902⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4142,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1553,Z2335,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z897,Z1784,Z2485,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z2766⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2135,(R u121 Z2930 121)⟩,⟨⟨(R u14 Z690 14),Z4162,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u32 Z1620 32),Z2361,(R u63 Z3231 63)⟩,⟨Z932,Z1814,Z2573,Z3663⟩⟩,⟨⟨⟨Z151,Z4021,Z151,Z151⟩,(R u85 Z1159 85),Z2011,Z2796⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,(R u21 Z1449 21),Z2181,(R u121 Z2973 121)⟩,⟨Z770,Z1712,(R u63 Z2394 63),Z3321⟩,⟨Z983,Z1854,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2680⟩,⟨⟨Z289,Z4043,Z289,Z289⟩,Z1214,Z2047,(R Z2853 u127 127)⟩,⟨⟨(R u76 Z548 76),Z4128,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u32 (R u14 Z1514 14) 32),(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨(R u76 Z821 76),Z1758,Z2444,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2700⟩,⟨⟨Z384,(R Z4061 u27 27),Z384,Z384⟩,(R u121 Z1277 121),(R u57 Z2067 57),Z2907⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4146,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,(R u63 (R u32 Z1562 32) 63),Z2341,Z3187⟩,⟨Z901,Z1791,(R u57 Z2490 57),Z3561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R Z1983 u167 167),Z2770⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1374 92),(R (R Z2142 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨Z724,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2372,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z946,Z1822,Z2588,Z3670⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4025,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1169 85),Z2022,Z2802⟩,⟨⟨(R u76 Z499 76),Z4110,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1481 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z775,Z1727,Z2400,Z3326⟩,⟨Z990,(R Z1866 u108 108),Z2630,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2685⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,Z1221,Z2051,Z2862⟩,⟨⟨Z555,Z4133,Z555,Z555⟩,Z1518,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z403,Z4080,Z403,Z403⟩,Z1296,(R u57 Z2080 57),Z2911⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,Z1596,(R u14 Z2345 14),Z3205⟩,⟨Z920,Z1799,Z2547,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z2777⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,(R u92 (R u76 Z1423 76) 92),Z2161,(R u121 Z2938 121)⟩,⟨Z736,(R u37 (R u1 Z1666 1) 37),(R u63 Z2385 63),Z3307⟩,⟨Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2592,Z3746⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4029,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1189,Z2028,(R u63 Z2811 63)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R u85 Z1493 85),(R Z2219 u108 108),(R u121 Z2982 121)⟩,⟨(R u32 (R u14 Z780 14) 32),Z1734,Z2409,Z3352⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1870 u108 108),Z2641,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3965 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2690⟩,⟨⟨Z346,(R Z4053 u27 27),Z346,Z346⟩,(R Z1230 u96 96),Z2055,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z564,Z4137,Z564,Z564⟩,Z1544,Z2329,Z3158⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,Z2476,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1086 21),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4156,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R (R Z1604 u96 96) u127 127),(R u14 Z2349 14),Z3209⟩,⟨Z927,Z1809,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z2792⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R u92 (R u76 Z1434 76) 92),(R Z2167 u108 108),(R u121 Z2942 121)⟩,⟨Z760,(R u101 (R u65 Z1692 65) 101),Z2389,(R (R Z3315 u96 96) u127 127)⟩,⟨Z972,Z1847,Z2613,Z3769⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4034 u27 27),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1195,Z2033,(R u63 Z2815 63)⟩,⟨⟨(R u76 Z539 76),Z4119,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u32 (R u14 Z1503 14) 32),Z2276,(R u121 Z3040 121)⟩,⟨(R u32 Z787 32),Z1750,Z2417,Z3427⟩,⟨Z1016,(R u37 Z1879 37),Z2645,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1028,(R u101 Z1891 101),Z2677⟩,⟨⟨(R u76 Z187 76),Z4040,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1201,Z2044,Z2839⟩,⟨⟨(R u76 Z545 76),Z4125,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u32 Z1511 32),(R u37 Z2290 37),(R Z3099 u108 108)⟩,⟨(R u76 Z808 76),Z1755,(R Z2434 u127 127),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2697⟩,⟨⟨Z369,(R Z4058 u27 27),Z369,Z369⟩,(R u121 Z1265 121),Z2060,Z2903⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4143,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u32 Z1556 32),(R u14 Z2336 14),(R (R Z3182 u64 64) u190 190)⟩,⟨Z898,Z1785,(R Z2486 u108 108),Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z2767⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z4163,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2366,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z933,Z1817,Z2579,Z3665⟩⟩,⟨⟨⟨Z157,Z4022,Z157,Z157⟩,(R u85 Z1166 85),Z2016,Z2797⟩,⟨⟨(R u76 Z488 76),Z4107,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u21 Z1458 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨Z771,Z1723,Z2395,Z3322⟩,⟨Z984,Z1856,Z2623,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u101 Z1896 101),Z2681⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4044,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1215,Z2048,(R Z2856 u127 127)⟩,⟨⟨Z550,Z4129,Z550,Z550⟩,(R u32 Z1515 32),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1760,Z2450,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z400,(R Z4062 u27 27),Z400,Z400⟩,(R u121 Z1280 121),(R u57 Z2070 57),Z2908⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4148,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u63 (R u32 Z1563 32) 63),(R u14 Z2342 14),Z3193⟩,⟨Z903,Z1796,Z2511,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z2771⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1375 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z728,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2379 u78 78),Z3301⟩,⟨(R Z957 u27 27),Z1825,Z2589,Z3689⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4026,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1171 85),Z2023,Z2803⟩,⟨⟨(R u76 Z500 76),Z4111,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1482 85),Z2214,(R u121 Z2979 121)⟩,⟨Z776,Z1728,(R u63 Z2401 63),Z3327⟩,⟨Z992,Z1867,Z2633,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),Z1905,Z2686⟩,⟨⟨Z335,Z4048,Z335,Z335⟩,Z1224,Z2052,Z2863⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,(R u14 Z1519 14),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z404,Z4081,Z404,Z404⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,(R (R Z1601 u96 96) u127 127),Z2346,Z3206⟩,⟨Z922,Z1800,Z2551,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z2778⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,(R u92 Z1424 92),(R Z2164 u108 108),(R u121 Z2939 121)⟩,⟨Z740,(R u37 (R u1 Z1672 1) 37),Z2386,(R (R Z3312 u96 96) u127 127)⟩,⟨Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2593,Z3752⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4030,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u32 Z1190 32),Z2029,Z2812⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1496,(R Z2220 u108 108),(R u121 Z3027 121)⟩,⟨(R u14 Z781 14),Z1735,Z2412,Z3359⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2642,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3967,Z35,Z35⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z2692⟩,⟨⟨(R Z347 u69 69),(R Z4054 u27 27),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1235,Z2056,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z592 76),Z4138,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1547 u78 78) u96 96),Z2330,Z3178⟩,⟨Z883,Z1774,(R Z2482 u108 108),Z3524⟩⟩,⟨⟨⟨Z87,(R Z3985 u27 27),Z87,Z87⟩,(R u85 Z1103 85),(R u37 Z1960 37),Z2753⟩,⟨⟨(R u1 Z414 1),Z4085,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1325 92),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u14 Z683 14),Z4157,(R u14 Z683 14),(R u14 Z683 14)⟩,(R u32 Z1608 32),Z2350,Z3210⟩,⟨Z928,Z1810,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z2793⟩,⟨⟨(R u14 Z476 14),Z4103,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u92 (R u76 Z1436 76) 92),Z2168,(R u121 Z2943 121)⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),(R u63 Z2390 63),Z3317⟩,⟨Z980,Z1848,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4036,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u32 Z1196 32),Z2034,(R u63 Z2823 63)⟩,⟨⟨(R u76 Z541 76),Z4120,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1504 32),(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨(R u32 (R u14 Z791 14) 32),Z1751,Z2421,Z3428⟩,⟨(R u92 Z1020 92),(R u37 Z1885 37),Z2646,(R Z3902 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
