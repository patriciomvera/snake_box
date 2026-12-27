import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1581237) (lf 15101272265) (lf 141304358772929)) (node (lf 7674638256168252850312) (lf 292768064666468384) (lf 53332622934048) (lf 3293515)) (node (lf 95119098552453) (lf 43985364615176) (lf 68727060930605) (lf 125356405981236)) (node (lf 7449468943) (lf 62128917192721) (lf 67076786634802) (lf 7449468943))) (node (node (lf 13221601413) (lf 12819325083) (lf 68725718605909) (lf 3350935)) (node (lf 1237015) (lf 55531042021381) (lf 59930162520101) (lf 3309935)) (node (lf 56628540137479) (lf 1679437) (lf 1135039063399170220) (lf 116561118134336)) (node (lf 35737416572945) (lf 132506252353737) (lf 16577650871) (lf 35737416572945))) (node (node (lf 22541129293831) (lf 8389107765) (lf 123709890928845) (lf 3326245)) (node (lf 12483518610) (lf 1630279) (lf 61029808365607) (lf 131951059927056)) (node (lf 26391030824968) (lf 1695823) (lf 140203907735759) (lf 125358553464916)) (node (lf 3691421747) (lf 14698569875) (lf 68727664902236) (lf 3691421747))) (node (node (lf 11342585993) (lf 11732417495893935570990) (lf 12913288357382577635406) (lf 3277119)) (node (lf 6510092321) (lf 127007083520135) (lf 132506789404873) (lf 100066832859176)) (node (lf 7315234853) (lf 16040714439) (lf 62129789829168) (lf 131956697071716)) (node (lf 34638307680279) (lf 423386199232135190) (lf 69827176546366) (lf 34638307680279)))) (node (node (node (lf 1204357) (lf 1531963) (lf 8255152219) (lf 141303419248833)) (node (lf 3422740499) (lf 35738154827808) (lf 8302034753247350751392) (lf 3342673)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 13429734148748914294828) (lf 139650057355316)) (node (lf 11745419407) (lf 123709085573321) (lf 2023603) (lf 11745419407))) (node (node (lf 2617319431) (lf 68723839311931) (lf 68725987057749) (lf 3244303)) (node (lf 1252047976952643590) (lf 117111747322053) (lf 59380406698020) (lf 3219847)) (node (lf 127004935774343) (lf 6241755205) (lf 62129856897103) (lf 126456722931776)) (node (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 8389615675) (lf 91882494582086001678942224))) (node (node (lf 40134926016521) (lf 139101174472885) (lf 1008927827197329612) (lf 3162411)) (node (lf 221197) (lf 56630687899719) (lf 56631426072614) (lf 1490998)) (node (lf 483375) (lf 6375989319) (lf 140203773452463) (lf 139652204838996)) (node (lf 3691405331) (lf 990910679573217476) (lf 68726725247036) (lf 3691405331))) (node (node (lf 112161729912964) (lf 11732696719620923899950) (lf 140202833862871) (lf 3227973)) (node (lf 15100813457) (lf 127008023044231) (lf 132506789388457) (lf 117659019165736)) (node (lf 12684992677) (lf 16040714383) (lf 9445818464107210014928) (lf 138553901154406)) (node (lf 34088551858198) (lf 9076770979996205891734) (lf 140203773386943) (lf 34088551858198)))) (node (node (node (lf 73733) (lf 4228341811) (lf 14967087323) (lf 3162371)) (node (lf 434195) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 3309923)) (node (lf 1368103) (lf 8560262142083443753096) (lf 132507057823949) (lf 117659958689846)) (node (lf 35737416622121) (lf 123709085573265) (lf 1859795) (lf 35737416622121))) (node (node (lf 4765048839) (lf 35738221977645) (lf 8389402717) (lf 3277079)) (node (lf 14429905047) (lf 117111478853765) (lf 130307497435301) (lf 92368640737296)) (node (lf 1035927981531652230) (lf 14027432133) (lf 69826438291535) (lf 116561655005256)) (node (lf 132504104607919) (lf 5704933395) (lf 13946306041455445753914) (lf 132504104607919))) (node (node (lf 11342520455) (lf 1564735) (lf 69825498701915) (lf 3309867)) (node (lf 761889) (lf 56630687883271) (lf 9076870068535266394278) (lf 1753174)) (node (lf 12483674284) (lf 6375989263) (lf 1080995317645164718) (lf 131955757547606)) (node (lf 12148170899) (lf 120960776315076) (lf 1153060609606910140) (lf 12148170899))) (node (node (lf 113261375774854) (lf 140200686117039) (lf 1008928926708973774) (lf 3211591)) (node (lf 55528357437477) (lf 1646665) (lf 1049465172316979368) (lf 131952670539816)) (node (lf 8707709976289488437388) (lf 62127843434569) (lf 9445818464106941382832) (lf 139654889193596)) (node (lf 105015642742935) (lf 119311441764553) (lf 9445881521099197104318) (lf 105015642742935)))) (node (node (node (lf 565253) (lf 4501284810151336230938) (lf 1810525) (lf 3252619)) (node (lf 696325) (lf 42336097181701) (lf 15504023779) (lf 3342701)) (node (lf 30239321546759) (lf 1695949) (lf 132507057627309) (lf 131953610063926)) (node (lf 35737416605737) (lf 114912724066449) (lf 17114783959) (lf 35737416605737))) (node (node (lf 13355901063) (lf 68723839311917) (lf 8389369933) (lf 3178789)) (node (lf 1777825) (lf 125908377182341) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 26940786663433) (lf 15906480325) (lf 13503584176538181550126) (lf 131954818023496)) (node (lf 132504104607917) (lf 14698586323) (lf 17114816731) (lf 132504104607917))) (node (node (lf 110510650499205) (lf 69823350956087) (lf 69825364451415) (lf 3227955)) (node (lf 414364153214615564) (lf 127007486189767) (lf 9076870067985174806694) (lf 1966192)) (node (lf 3288702989) (lf 14966989007) (lf 62129856946225) (lf 131956428636256)) (node (lf 12685058213) (lf 51682885648454) (lf 2089087) (lf 12685058213))) (node (node (lf 2951695242168969052172) (lf 1581121) (lf 53332690051153) (lf 3162443)) (node (lf 29140078338053) (lf 44535120437257) (lf 68727060930661) (lf 105565196386356)) (node (lf 7449485359) (lf 62128917192781) (lf 1007667) (lf 7449485359)) (node (lf 1499317) (lf 14564384969) (lf 141304359002337) (lf 1499317))))) (node (node (node (node (lf 155655) (lf 1482921) (lf 1794139) (lf 141304224686305)) (node (lf 7674638256168252833928) (lf 35738289143856) (lf 53332622835744) (lf 3342667)) (node (lf 125905692598437) (lf 114912455614661) (lf 62129722466349) (lf 126455917625396)) (node (lf 11879702695) (lf 101553901350691461298487368) (lf 2056439) (lf 11879702695))) (node (node (lf 13221798021) (lf 1548349) (lf 6241869909) (lf 3178761)) (node (lf 47832446984211) (lf 11953868503918762827780) (lf 55531981545509) (lf 3342703)) (node (lf 10846928735012546469894) (lf 5436448837) (lf 1135037413527748780) (lf 117660629778496)) (node (lf 62126769446953) (lf 123709085524113) (lf 2056315) (lf 62126769446953))) (node (node (lf 40134925950983) (lf 8389107757) (lf 139103322218709) (lf 3211559)) (node (lf 14631256219) (lf 47834058006599) (lf 61029808136231) (lf 139647641436176)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 140203907735727) (lf 126458065109076)) (node (lf 3959857203) (lf 1744981) (lf 68727664902204) (lf 3959857203))) (node (node (lf 13490069641) (lf 96114251527134608856891438) (lf 123710025195735) (lf 3309887)) (node (lf 53330676293649) (lf 127008023109831) (lf 132506789404841) (lf 105564391079976)) (node (lf 7315365933) (lf 13893165199) (lf 62129789599792) (lf 138553766936676)) (node (lf 30239992635415) (lf 9076798002144061571270) (lf 69827176415294) (lf 30239992635415)))) (node (node (node (lf 1204359) (lf 4228358203) (lf 8255168603) (lf 1157564759124345024)) (node (lf 10403111059) (lf 12953575613) (lf 9445746397716005191840) (lf 3211615)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 13429788193594314162220) (lf 105565330604086)) (node (lf 16040452263) (lf 132505178595529) (lf 2056419) (lf 16040452263))) (node (node (lf 4764803079) (lf 4094124085) (lf 6510321749) (lf 3326229)) (node (lf 14429642899) (lf 125907840344261) (lf 55531914428452) (lf 3309947)) (node (lf 127005338427527) (lf 7315497029) (lf 62129856897071) (lf 131954281152576)) (node (lf 91882494649641645491191824) (lf 1728595) (lf 8523833435) (lf 91882494649641645491191824))) (node (node (lf 9740061023700435124228) (lf 139101174472877) (lf 1135030266232520908) (lf 3195179)) (node (lf 499739) (lf 47833655336967) (lf 60480052314150) (lf 1572928)) (node (lf 163831125229612) (lf 7449731143) (lf 131407143362735) (lf 123159664394326)) (node (lf 11289668611578937106450) (lf 120960776315090) (lf 139105067180221) (lf 11289668611578937106450))) (node (node (lf 1216014783430647814) (lf 11732696719070832541742) (lf 140202833862863) (lf 3293509)) (node (lf 15101075617) (lf 963883583378350214) (lf 128108474212521) (lf 123156577386536)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 9445818464107210014896) (lf 139653412798566)) (node (lf 30239925518358) (lf 9076798002144061472918) (lf 9445881521099734106334) (lf 30239925518358)))) (node (node (node (lf 2483101701) (lf 4228341787) (lf 16846135515) (lf 3187075)) (node (lf 696339) (lf 1613893) (lf 1859683) (lf 3342691)) (node (lf 30239724216359) (lf 647245) (lf 132507057823917) (lf 123157516910646)) (node (lf 26941189333009) (lf 132505178595473) (lf 1728691) (lf 26941189333009))) (node (node (lf 11208302727) (lf 4362575925) (lf 68725718556749) (lf 3326231)) (node (lf 963870385950048390) (lf 125907571875973) (lf 1062977070778040516) (lf 98965710602256)) (node (lf 1384489) (lf 14832771277) (lf 69826438291503) (lf 117661166649416)) (node (lf 132503030849681) (lf 6107619411) (lf 17114833147) (lf 132503030849681))) (node (node (lf 13490004103) (lf 35738356244535) (lf 53332690001999) (lf 3326251)) (node (lf 499725) (lf 12027664488512367419398) (lf 8781695141208057757862) (lf 1835104)) (node (lf 1417261) (lf 7449731087) (lf 1144046262788145326) (lf 139652339056726)) (node (lf 837769598330101906) (lf 1761367) (lf 1153060609606779068) (lf 837769598330101906))) (node (node (lf 26940249612297) (lf 140200551866551) (lf 1144037465621479630) (lf 3227975)) (node (lf 29139809902597) (lf 44535120453701) (lf 1080992019110232232) (lf 138549740404776)) (node (lf 1433647) (lf 62128917192783) (lf 9445818463007429755056) (lf 1433647)) (node (lf 9076653868811560468630) (lf 14564384981) (lf 9445881518900173848766) (lf 9076653868811560468630)))) (node (node (node (lf 4630814725) (lf 12819341499) (lf 53332555817045) (lf 3260675)) (node (lf 696373) (lf 55531042054213) (lf 15436906723) (lf 3211631)) (node (lf 56628540153895) (lf 1794253) (lf 139104127590605) (lf 138550679928886)) (node (lf 26941055115281) (lf 132506252353741) (lf 17114783927) (lf 26941055115281))) (node (node (lf 13356032135) (lf 8389140541) (lf 123709890978005) (lf 3195173)) (node (lf 1777801) (lf 954875284611965060) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 26391030841380) (lf 13758931085) (lf 140203907735783) (lf 138551887888456)) (node (lf 132504104607913) (lf 14295916691) (lf 17114816699) (lf 132504104607913))) (node (node (lf 11342520453) (lf 69823350956079) (lf 69825364418639) (lf 3309875)) (node (lf 1318945) (lf 113812943986823) (lf 132506789404901) (lf 2064508)) (node (lf 7315267629) (lf 16040730831) (lf 62129856716849) (lf 138553498501216)) (node (lf 103366241173668) (lf 51682885648406) (lf 69827243663455) (lf 103366241173668))) (node (node (lf 6493974569610265067656) (lf 35738356260897) (lf 53332689952801) (lf 3195211)) (node (lf 55528894341157) (lf 43985364631620) (lf 62129722662989) (lf 109963242962996)) (node (lf 4228243495) (lf 62128917192777) (lf 811091) (lf 4228243495)) (node (lf 1581239) (lf 123709622493385) (lf 141304359002305) (lf 1581239))))) (node (node (node (node (lf 141838207991812) (lf 1581225) (lf 6376104027) (lf 141304224686273)) (node (lf 188435) (lf 35738289143840) (lf 53332488618016) (lf 3211601)) (node (lf 125906229469349) (lf 119310502125765) (lf 68726792429645) (lf 131953475846196)) (node (lf 12819243183) (lf 101553310987325458780586000) (lf 2023651) (lf 12819243183))) (node (node (lf 882795696314450053) (lf 35738222026805) (lf 8389369947) (lf 3211529)) (node (lf 47832446984199) (lf 11953940561512800755716) (lf 59930162274341) (lf 3252619)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1957999) (lf 123158187999296)) (node (lf 62125695639569) (lf 132505178546321) (lf 8523849851) (lf 62125695639569))) (node (node (lf 40133315338245) (lf 139101174472891) (lf 139103322218701) (lf 3227943)) (node (lf 270363) (lf 56630151028807) (lf 60480052543558) (lf 1376296)) (node (lf 385069) (lf 6376005711) (lf 132507191861423) (lf 131955623329876)) (node (lf 3557187603) (lf 6241820741) (lf 68727664771132) (lf 3557187603))) (node (node (lf 13490266249) (lf 11732696719620923932726) (lf 140202833862875) (lf 3350935)) (node (lf 1297089473536073744) (lf 118211393151111) (lf 128108608430249) (lf 109962437656616)) (node (lf 12685025453) (lf 16040845519) (lf 62129655382064) (lf 139653278580836)) (node (lf 34638307581975) (lf 8191327264458147414166) (lf 69826371108926) (lf 34638307581975)))) (node (node (node (lf 9798992004) (lf 4094124083) (lf 8255135771) (lf 1157564758318907584)) (node (lf 12013723795) (lf 12953575585) (lf 9445746397716005126304) (lf 3277151)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 13429788191944442740780) (lf 109963377180726)) (node (lf 16040583343) (lf 114912858284177) (lf 2056403) (lf 16040583343))) (node (node (lf 2617434119) (lf 68723570860085) (lf 68725987057741) (lf 3211543)) (node (lf 12282159239) (lf 112713432342661) (lf 59380406452260) (lf 3342715)) (node (lf 127005875298439) (lf 5167947789) (lf 69826572574799) (lf 138551351017536)) (node (lf 132503030849705) (lf 5839167571) (lf 8523833403) (lf 132503030849705))) (node (node (lf 9740205138888510980100) (lf 139100905971885) (lf 1826911) (lf 3244331)) (node (lf 761883) (lf 56629748359175) (lf 131407277777095) (lf 1638472)) (node (lf 1433773) (lf 5302181903) (lf 140203773255855) (lf 125358687682646)) (node (lf 12282405043) (lf 118761551708356) (lf 139104127525053) (lf 12282405043))) (node (node (lf 113811198713999) (lf 140200686117051) (lf 140202699612375) (lf 3342661)) (node (lf 1351717) (lf 1035941177416278150) (lf 132506789159081) (lf 125355600674856)) (node (lf 15906349229) (lf 1712209) (lf 8892402629997261095088) (lf 138554572243056)) (node (lf 34088551759894) (lf 9076798001593970114710) (lf 9445881521099734106302) (lf 34088551759894)))) (node (node (node (lf 4630585349) (lf 8254906427) (lf 14967070931) (lf 3195139)) (node (lf 5704687635) (lf 46734412161093) (lf 6913040483) (lf 3178861)) (node (lf 25841275035655) (lf 745549) (lf 139104396091597) (lf 125356540198966)) (node (lf 62125695688745) (lf 123709085556937) (lf 1126035161941164210) (lf 62125695688745))) (node (node (lf 13355786375) (lf 68723839311925) (lf 6241820749) (lf 3244315)) (node (lf 1319063) (lf 125908377247941) (lf 1062977070778040484) (lf 100065222246416)) (node (lf 26940786663461) (lf 15906513101) (lf 13503521126143398363182) (lf 123158724870216)) (node (lf 132503030833321) (lf 5839151123) (lf 16980599003) (lf 132503030833321))) (node (node (lf 110512261111943) (lf 69823350956091) (lf 69825498701911) (lf 3178801)) (node (lf 761869) (lf 12027736546106405347334) (lf 9076843046387410583718) (lf 1867876)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 1974385) (lf 125359358771296)) (node (lf 1482805) (lf 52232641470487) (lf 1139548160517701820) (lf 1482805))) (node (node (lf 44532435656713) (lf 140200551833775) (lf 1144036915530088654) (lf 3260743)) (node (lf 55528894308389) (lf 40136939708425) (lf 1080992018976014504) (lf 139649252048936)) (node (lf 3288719399) (lf 53331750395977) (lf 1007715) (lf 3288719399)) (node (lf 12953510069) (lf 123709622509769) (lf 9408965512754617893054) (lf 12953510069)))) (node (node (node (lf 9463472261) (lf 12685107379) (lf 68725987057755) (lf 3293443)) (node (lf 5704687621) (lf 46734143692805) (lf 1876069) (lf 3244399)) (node (lf 56627600613383) (lf 1794255) (lf 139104127590573) (lf 139650191573046)) (node (lf 62125695672361) (lf 123709085556881) (lf 16577781975) (lf 62125695672361))) (node (node (lf 7305658333200028598407) (lf 4094074925) (lf 139103322218715) (lf 3227941)) (node (lf 118757994446984) (lf 1026932878649892996) (lf 1892455) (lf 125353990062096)) (node (lf 22542538801160) (lf 15906611405) (lf 132507192058063) (lf 139651399532616)) (node (lf 132504104607889) (lf 14698602707) (lf 2072701) (lf 132504104607889))) (node (node (lf 13490004101) (lf 69823216705591) (lf 12913153249393756520526) (lf 3162431)) (node (lf 4362346513) (lf 127008023060679) (lf 128108608659657) (lf 2080894)) (node (lf 4094009381) (lf 14027448463) (lf 62129722499121) (lf 139653010145376)) (node (lf 1499191) (lf 47834259308566) (lf 69826438225983) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 35738356162593) (lf 53332622934096) (lf 3244363)) (node (lf 10773348923201055662084) (lf 40136872591368) (lf 62129722662957) (lf 116560312827956)) (node (lf 7449468967) (lf 53331750363153) (lf 811059) (lf 7449468967)) (node (lf 1499305) (lf 15101272277) (lf 141304358904033) (lf 1499305))))) (node (node (node (node (lf 1106053) (lf 105565331554472) (lf 6241869907) (lf 141304224555201)) (node (lf 417811) (lf 35738289045536) (lf 9445746397716005191888) (lf 3293521)) (node (lf 125905424130181) (lf 128107132035271) (lf 68726792429613) (lf 138550545711156)) (node (lf 12819226791) (lf 101553901283135817486237712) (lf 2023635) (lf 12819226791))) (node (node (lf 1543577607) (lf 4362575931) (lf 53332555767885) (lf 3326217)) (node (lf 1252030384766599174) (lf 11953940565911115702276) (lf 59380406698052) (lf 3187075)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 69826572574823) (lf 125357211287616)) (node (lf 62126769446929) (lf 132506252353681) (lf 8389615707) (lf 62126769446929))) (node (node (lf 40134925950981) (lf 139100906021045) (lf 139103053717709) (lf 3326247)) (node (lf 4093911067) (lf 43435608825863) (lf 60480052543526) (lf 1474612)) (node (lf 483373) (lf 7449747535) (lf 140203773452495) (lf 138552693194836)) (node (lf 3959873587) (lf 50583239802948) (lf 563017030879117372) (lf 3959873587))) (node (node (lf 95117487743109) (lf 11732696719620923932718) (lf 123710025162959) (lf 3178821)) (node (lf 12953329809) (lf 127007486173319) (lf 132506789388489) (lf 116559507521576)) (node (lf 15906250925) (lf 14966972559) (lf 132507192107185) (lf 131956831289446)) (node (lf 34088551858214) (lf 9076798002144061571222) (lf 141304358756543) (lf 34088551858214)))) (node (node (node (lf 1089541) (lf 8254890043) (lf 4501428942933745877018) (lf 1157563658807279808)) (node (lf 945853788618670227) (lf 17248559265) (lf 9445746397715736690848) (lf 3318163)) (node (lf 810742502202318980) (lf 8560262142083443769480) (lf 139104396091621) (lf 116560447045686)) (node (lf 1450033) (lf 132506252353743) (lf 2056371) (lf 1450033))) (node (node (lf 4764917767) (lf 8389107771) (lf 6510321741) (lf 3227927)) (node (lf 14429642887) (lf 125908377215173) (lf 130307766132933) (lf 1179664)) (node (lf 819750800968704134) (lf 7315628109) (lf 69826572574767) (lf 139650862661696)) (node (lf 106114751783057) (lf 6107603027) (lf 8255135803) (lf 106114751783057))) (node (node (lf 9731907719) (lf 864795044787683500) (lf 53332690034775) (lf 3260715)) (node (lf 499745) (lf 56630687948871) (lf 9076870068535266394310) (lf 1736788)) (node (lf 1532077) (lf 7449862223) (lf 1144046262788341966) (lf 126458199326806)) (node (lf 12550840499) (lf 120960574963908) (lf 1153060609606910172) (lf 12550840499))) (node (node (lf 95667176464518) (lf 140200686117047) (lf 140202699579599) (lf 3162439)) (node (lf 29140078370853) (lf 1035945575865442438) (lf 1080992019110461608) (lf 126455112319016)) (node (lf 15906218125) (lf 53331750412361) (lf 9445818464107209818288) (lf 139654083887216)) (node (lf 12282290327) (lf 123709622509781) (lf 9445881521099733975230) (lf 12282290327)))) (node (node (node (lf 303109) (lf 8254873627) (lf 9224371956933029675162) (lf 3227907)) (node (lf 434181) (lf 55530505183301) (lf 194620404039779) (lf 3309933)) (node (lf 56628003282983) (lf 181425459019852) (lf 139104396091565) (lf 126456051843126)) (node (lf 62126769446959) (lf 132505178579145) (lf 17114783975) (lf 62126769446959))) (node (node (lf 11208417415) (lf 4362575917) (lf 8389369941) (lf 3244321)) (node (lf 1237129) (lf 117111747289221) (lf 1044961022799544484) (lf 105562780467216)) (node (lf 22542605918217) (lf 14832738501) (lf 13503584177088541343790) (lf 125357748158536)) (node (lf 106114751766673) (lf 14430150867) (lf 16980598971) (lf 106114751766673))) (node (node (lf 9731907717) (lf 35738356211759) (lf 69825498701903) (lf 3244337)) (node (lf 761917) (lf 118211393167559) (lf 9076870068535266164902) (lf 1884262)) (node (lf 4094042157) (lf 14027448519) (lf 62129856946257) (lf 126458870415456)) (node (lf 32988906012708) (lf 52232641372183) (lf 1153060608667254972) (lf 32988906012708))) (node (node (lf 2951695233922430500872) (lf 864796144299327662) (lf 1843297) (lf 3342663)) (node (lf 55528088969221) (lf 44535120453641) (lf 1941613) (lf 100067638165556)) (node (lf 4228259887) (lf 62127843418185) (lf 1007699) (lf 4228259887)) (node (lf 12282405033) (lf 15101272279) (lf 141304359002353) (lf 12282405033)))) (node (node (node (lf 13221568645) (lf 12685107355) (lf 6510321755) (lf 3326211)) (node (lf 1243039680132431876) (lf 55531042086981) (lf 59930162520133) (lf 3285391)) (node (lf 56628540203047) (lf 14631420108) (lf 1080994217999302828) (lf 109964048269376)) (node (lf 62126769446957) (lf 132505178579089) (lf 16577781943) (lf 62126769446957))) (node (node (lf 1122313) (lf 68723570810925) (lf 139103053766869) (lf 3309861)) (node (lf 1270064576834265106) (lf 1026937276964839556) (lf 61029808365639) (lf 126453501706256)) (node (lf 26391030841352) (lf 15906480269) (lf 132507192058031) (lf 123159530176596)) (node (lf 1466419) (lf 14430134419) (lf 68726792364093) (lf 1466419))) (node (node (lf 110512261111941) (lf 69823216672815) (lf 12913288357932669026382) (lf 3211583)) (node (lf 6509830161) (lf 118210990497927) (lf 128108608659625) (lf 98967321215016)) (node (lf 3020201997) (lf 14966972615) (lf 62129789829200) (lf 126459138850916)) (node (lf 34638307680295) (lf 51682885550102) (lf 69827176546398) (lf 34638307680295))) (node (node (lf 7674638256168252850316) (lf 35738221944865) (lf 436900847076114464) (lf 3260747)) (node (lf 10773348927599370608644) (lf 43985364631560) (lf 68727060930637) (lf 123157382692916)) (node (lf 7449600047) (lf 62127843385361) (lf 679987) (lf 7449600047)) (node (lf 12953493673) (lf 14564368585) (lf 141304358904001) (lf 12953493673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7a3b9c2c907b1 0x16942f1477588da 0x1de61d683da8eef 0x1dee2e08577078d) (w 0x1df6136827102a1 0x12423bfc5770bc5 0x11bc1f147818c02 0x15f40f547838b32)) (q (w 0xb241ef47858992 0x97c08981e68f0f 0x18e432680fd0296 0x184430b86130c32) (w 0x149c2f04789800a 0x161c2c685ea8f17 0x1e3e1dc83ca8f1b 0xf6a3c8c57903d1))) (q (q (w 0x16341e547938afe 0x7040f447958b9e 0x1e662d985ce8f2f 0x17123cdc59907cd) (w 0x161c1f5479d8b4a 0x119c16b83e587ca 0x1e7e15883cc87d7 0x13123d0c5830b9d)) (q (w 0x17ec2e947a3892a 0x143c3cc47a58b66 0x1bc437a86f30dda 0x1ea6354867a8f4f) (w 0x174a3d5c0eb0da5 0x9243d247ad8b66 0x1ec6300848a8f5f 0x17e42d9824d0ba5)))) (q (q (q (w 0x1cd41ff873e8f67 0x10041fe87308f6b 0x3ac36547b58f6a 0x1ee62bd84aa8f6f) (w 0x1b8c38f84eb0e4d 0x1c7c1ff87208f77 0x1b8c0fe870a8f7b 0x7ec10286e08f7f)) (q (w 0x85c05f47bf8f7e 0xb741f44217881a 0x1f062d285de881b 0xf643e1c5770bbd) (w 0x1f1e15483c88f8b 0x1f2638f84010e49 0x1f2e36684010da5 0x17423e6c5a50bc1))) (q (q (w 0xb7c1f247cf8b66 0x1f4e12c85e28fa3 0x2a23eac5f90f59 0x81436247d78c5a) (w 0xf423edc6cb0fb3 0xe8424847dd8552 0x1f8628785d68fbf 0xc5c328868f0d01)) (q (w 0x150c0a847e38296 0xd341a987c48fcb 0x1f1616f800c86a7 0x194a3f3c2490ba5) (w 0xf2a329c14b0c42 0x15f425547e9876e 0x1fb62db81508fd7 0xc3a317c6a50c5d))))) (q (q (q (q (w 0x18ca3f7c30d0662 0x14542eb46338c42 0x9ce13981508fe3 0x1fce37f80eb0df1) (w 0x1fd63a580eb0e45 0x1f423fbc4950955 0x16ac2f147d188c6 0x1fee2da84168ff3)) (q (w 0x1792328c6510295 0xcdc18f47fd8a4e 0x200629384c48fff 0x1dfc1ed4803892a) (w 0x2bc055800c900b 0xb8c16c8732900f 0x202e12085c49013 0x104c2ca480d8862))) (q (q (w 0x204606d8288901f 0x79a409c1a10d5d 0x1ea434d481584b2 0x206629a8817862e) (w 0x1f4a40dc0ed0275 0x207622a88150af2 0x185a40fc5b30bd5 0x1432688218d4a)) (q (w 0x12dc0b585209047 0x9340a848258966 0x20a620c83ce904f 0x19f2413c247104d) (w 0x208618b80051042 0x75a415c23b0b89 0x1a9433e482d8382 0x20c62ba84a8905f)))) (q (q (q (w 0x12ca419c45507b1 0x7040f348358a36 0x20e607a84aa906f 0x129a30fc6210c3d) (w 0x4ea310c3c70af6 0x16942e0483b81ea 0x20fe2da8594907b 0x2106393829b0e3d)) (q (w 0x210e38a84f90e31 0x21162b881670ad1 0x542423c5690a46 0x8d414448498b76) (w 0x213628085c29097 0x213e2b8818f0511 0x120a428c5590b85 0xa6c1e348538702))) (q (q (w 0x215e1b6848490ab 0x1242cc4f70b81 0x171230bc6190c2e 0xa6c38046198446) (w 0x194c351485b8df6 0x217e19585c090bb 0x52a430c37b05fd 0xdf424248239046)) (q (w 0x21961bd82fa90c7 0x79a326c64d0295 0x15d425348678afa 0x19f633e831690d3) (w 0xf1c435c5770b89 0x21be28e84b490db 0x12438c5790bc5 0x1202308c6130c22)))))) (q (q (q (q (q (w 0x113424046138856 0x21d62d985ec90e7 0xf2a43bc1c103d5 0xae425b48798832) (w 0x21f627c85c090f7 0x1bd243fc5790b89 0xf9a440c6e908aa 0x8fc2e14883876e)) (q (w 0x1ea434548858a02 0x118623087a9862e 0xf62443c1a10511 0x36c24648898aee) (w 0xa4c1e8488b8832 0x223e27b8560911b 0xa12448c3b70799 0x15f4254489381b6))) (q (q (w 0x15c419a856a912b 0xf742bd84c4912f 0x226e29385de9133 0xf8a44ec46707c5) (w 0x131a44fc3bd08c6 0x14cc3f148a1892a 0x15ec26448a38a62 0x229e2ba84c4914b)) (q (w 0x22a622283950921 0x123a455c38f091d 0x170a456c38f08ce 0x13e425648af89f2) (w 0x22ce1bf83009163 0xb0426a48b58092 0x125416484c8916f 0x22ee29284c49173)))) (q (q (q (w 0x1e7245ec8a507b9 0xfbc44148bf8832 0xb2445283d89183 0x7c401b812e914b) (w 0x143c2e841f1830e 0x231616483dc9187 0x1352463c03509a9 0x187c00248c98b2e)) (q (w 0x232e02483008c3f 0x9ca466c2c90995 0xb041ec427384ea 0x233e170830e84eb) (w 0x2ca3cdc4690f35 0x1582468c009000e 0x3a435b48d38a4e 0x68c0d086c091ab))) (q (q (w 0x235e24a84c88d83 0x17b246cc5a30ba9 0x6943a248db9092 0x138418748dd8d72) (w 0x110c1e548df8742 0x92c122815091c3 0x239624c84ce91c7 0x221a170c2e111bd)) (q (w 0x221e36d86af0476 0x2122473c23b0e35 0x23a62f985ef0a86 0x19a2475c23b0ed1) (w 0x20be1528317105e 0x173c476c58b0971 0x17c42c185f291df 0xfae1fa83ea8be3))))) (q (q (q (q (w 0xd4a2f9c3f31121 0x1874002435388b6 0x185630a80048c3b 0x52a002c61b0009) (w 0x192c0a5461b8c92 0x52e327814a8c93 0x72a325c6590395 0x19e418b41cb8cb6)) (q (w 0x196633d83168c9f 0xc5a32dc67f062d 0x1a0c18b46798d02 0x19ee3498496862f) (w 0x16c224bc691092d 0x1aac2d8467f8d5a 0x1976353865c8b63 0x186a337c6a70cdd))) (q (q (w 0x1a9c327461b8d4e 0x18ee354863a8c9f 0x192230ac6a90c29 0x1aa432c46498d52) (w 0x18f6352863c8cb3 0x19a2322c6a50c89 0x1a9433946698d4a 0x192e352864a8ce7)) (q (w 0x1233ac69f0ce9 0x1a7c0a540058d3e 0x196e34f865a8297 0x1a1a335c68f0cd5) (w 0x1a3c30e46818d1e 0x19e634786788c3b 0x191a320c6650c81 0x199431346478cca)))) (q (q (q (w 0x18ae332862a8c4f 0x19963c68541063d 0x75a341c0f50959 0xc7a343c0f50fd6) (w 0x1454332868f88d6 0x110c1e587950772 0xb8602982e08ccb 0xf441dd82b10019)) (q (w 0xc42348c4430796 0x1a4e1d084e7055e 0x139c1d082b30621 0x1a9611982888d3f) (w 0x1a9e288839b0ad1 0x174a347c4650d1d 0x1aae28f86a982da 0xf2c1e883390b1a))) (q (q (w 0x1f8a356c4430f2a 0x12a4255815b0656 0x1bec16487028fd7 0x17bc0c6827691e3) (w 0x185a479c5b3103e 0xf7c1da88f58596 0x149c38148f787b6 0x1aac2e748f98e0a)) (q (w 0x11ac1c784868d57 0x23f61dd800c91f7 0x3d40eb48ff8796 0x240e14983ce9203) (w 0x241645785791201 0x1702483c2230511 0x2082484c4a90aea 0xc02485c3b1075e))))))) (q (q (q (q (q (q (w 0xde4242490d86f6 0x5ae0b5851e921f 0x175c2e981670fd9 0x24462d985ee8fdb) (w 0x244e0db81af02a1 0xc5a3fcc4510ff1 0x103a48ac37306f2 0x187c48a49178b56)) (q (w 0x246e08d88a09233 0x9ae324865f04d5 0x1ad248ec1a30511 0x14318491f9226) (w 0x19e434b850c9243 0x24960e481e89247 0xf1a493c1130c99 0x1144240441b8836))) (q (q (w 0x128c093813a9253 0x24b63e786dc9257 0x9a2497c5991221 0x1b720a4c2650292) (w 0x147a132c6c904de 0x7a2134c5d1067a 0x16dc2e9426f8afe 0x243e213890e9263)) (q (w 0xa22494c41f1251 0x46c2644933846e 0xc7c16d830a926b 0xcf42e94937801a) (w 0x24ee16b87829273 0x79a3e3c4470f8d 0x46430f493d8af2 0x4640f5493f83da)))) (q (q (q (w 0x250e2fd89109283 0x12124a2c547063d 0x13e4253487990f2 0x52e0a58660928f) (w 0x252e105894984ce 0x17124a6c1c70b01 0x2546117894f8b52 0x17d24a9c61d0c7d)) (q (w 0x5e42f049558b32 0x181436c495782ee 0x256e2fd87ce92b3 0x256c28b877d125d) (w 0x145c3be495d8c0a 0x193c34a850a92bf 0x258e0ad832712c3 0x255a4b2c15b12c1))) (q (q (w 0x24f60bb8175127a 0x6ae0d5861b0ca9 0xf8a32ac0190959 0x142a4b3c59d05ba) (w 0xb5c18f496982b6 0xa8c30f866c92d7 0xfc41f3496d8032 0x17dc40f496f876e)) (q (w 0x195607b865492e3 0x257638e895d0e31 0x1c7a4b9c61f0ced 0x17dc497497586fa) (w 0x1874129865092ef 0x25ee2be84c892f3 0x17224bec17703cd 0xa7c310497f82ae))))) (q (q (q (q (w 0x8a44a749818a0a 0x261601784c89307 0x261e0bc81751141 0x13124c4c4950951) (w 0xb44c2498b869e 0xa8e19182a2930b 0x15c24c6c25103cd 0x1254253498f8a76)) (q (w 0x264e1b7867c9323 0x104419e846f063d 0x9243d287cf12ba 0x257638d870b0e3a) (w 0x1c6c38586050e31 0xca419784ac932b 0x76c2c785d2932f 0x266e21787e29333))) (q (q (w 0x25a64b486530d31 0x9544cec5ad0bc5 0x17dc2fd872a933f 0x1cbc302876e9343) (w 0xf144b649a19342 0x1cb42ff87709347 0x129a3b8c9a10eda 0x14ec2f849a1865e)) (q (w 0x269e16e84ce934b 0x1b624d4c53b09c2 0x88c14249ab8bee 0x26be1138284935b) (w 0x177a4d8c4f70b9d 0x26ce22b8483068e 0x170a4dac2550509 0x16fc25649b790d2)))) (q (q (q (w 0x25fe0ad897e9373 0x17bc2fa853b0c1d 0xedc1f8840c9377 0x26fe0768140937b) (w 0x19324e0c1b102a1 0x270e25385750432 0x12b24e2c44d07c9 0xb044e249c781da)) (q (w 0x14d24e4c0a1138b 0x16b42f049cb8d3a 0x273e19b844a939b 0x150440f49d1879a) (w 0x275628b87ce93a7 0x17dc3d649d7849a 0x28408881f28f5b 0xc8c193877a93b3))) (q (q (w 0x276e35185348ef7 0x13424eec5a70b89 0x26d24efc4e10a76 0x66432849b58452) (w 0x96c14349e18322 0x27962fb89d693c7 0x14ec1f68591099d 0x17d24f3c4e105ba)) (q (w 0x9cc2f749e98b16 0x16cc2fb89d713d7 0x27b6065840e93af 0x23a24f7c3af078d) (w 0x236a4f8c5ff0efa 0x17fc0dc81b10efa 0x246c1a584c891b7 0x259a4f9c11b092a)))))) (q (q (q (q (q (w 0xc3a4b3c3f1076e 0x16dc2e849f585ba 0x45608a813e93ef 0xf324fcc4310901) (w 0x20aa3ffc3cb0ffe 0x114433c49fb8862 0xebc20d445188ae 0x106e20c8480875f)) (q (w 0x27024fec3610be9 0xdf424149c18372 0x28416083ec93ff 0x280e1db879e9403) (w 0xa22502c5a70b81 0x62c0974a078472 0xc22504c4d5099e 0x1542505c30f003e))) (q (q (w 0x24bc40f8a0d831a 0xf9405081ec941f 0xab41cc830a9423 0xefc006405980b2) (w 0x211e2a088468733 0x284e28a84470f31 0xdbc17d83490905 0x18662d18618942b)) (q (w 0xaf2162c2c51315 0x19ac34b498b8672 0x79a34bc509054a 0x7aa50bc257023e) (w 0xd0c2624a198242 0x1a6c29b4a1b868e 0x287e23683e2943b 0x170a4d4c5991351)))) (q (q (q (w 0xd841764a21846a 0x289621d831e9447 0x1a542844a278882 0x18c40534a298c36) (w 0x740344005800a 0x184a00ec07f0102 0x964142407f81c2 0x18c03480828103)) (q (w 0x18c61c4848e80d3 0x21d2515c0530019 0x180c2e74a2d8b36 0x28c622683d8945f) (w 0x173a519c44307a1 0x14ec46d4a358a1e 0xcc4634a378b2e 0x28e605883e6918f))) (q (q (w 0x21d251dc0a107b5 0xdec2414a3d8bf6 0xf9c1af82ec947f 0x184433382a49483) (w 0x14bc2d687e29487 0xf642f285e30696 0x144c08484b4948b 0x144e24c84b48213)) (q (w 0x1582523c3b707d1 0x177a524c525031e 0xd4c1aa4a4b8a5a 0xd5629682c306a7) (w 0xf22526c2930791 0x110c2eb4a4f876e 0x8e44bf828894a3 0x214642885e094a7))))) (q (q (q (q (w 0x133a52ac3fd0795 0x165c2a38a5785b2 0x165c29d85ea94b3 0x29761c7831e94b7) (w 0x150452fc46b0be1 0x298e2ce83e894c3 0xf32206c59d0819 0x92c2e84a65855e)) (q (w 0x123a533c51d0b66 0xd7c1f44a698722 0xcdc1e64a6b87ce 0x27441e54a6d8796) (w 0x29be171878293a3 0x1f4a538c1a1050d 0x11041e84a738b4a 0xf8c01c83e694eb))) (q (q (w 0xb9617283e494ef 0x17ba53cc03707d1 0x29ca506c5eb141a 0xfc43e34a7b88aa) (w 0xa3c05e4a7d876e 0x29fe2c685d2851f 0x2a062c1858d14ed 0x2a0e30380eb0915)) (q (w 0x2a161ca82ab0615 0x15ca543c5270f99 0xabc1e84a898376 0xfac3e8831e9517) (w 0x2a3606e82888fa3 0x15ba4fbc50f13ed 0x2bc1724a8f830a 0x1a7e02e869e85cb)))) (q (q (q (w 0x2bc16f8a850fa1 0x5bc29042df80a6 0x2a161dd8a648fa3 0x1f9a3fdc4630ff5) (w 0x9641414a918c0e 0x11942dc84169527 0xd641ad85f0882f 0xf242c685ce952b)) (q (w 0xc2a54bc331066a 0xb7426b4a9980ba 0x8e44264a9b8b3a 0x70412c81e8909b) (w 0x69c1bf8562953b 0x2a861de8a76953f 0x75a551c1a30ac5 0xefc2064aa5846a))) (q (q (w 0x2a9e2a2856a881b 0xa12554c13309e1 0xd641854aab81c2 0x2ab605783e500a6) (w 0x15ba557c2ed07c5 0xffc5454a95952a 0x2ac621483c69517 0x1fa2559c0a103d5)) (q (w 0xabc52747e987e6 0x2ad61de83e6949f 0x1f8255bc5910965 0x17dc2e74ab98c06) (w 0xf2255dc5b30a1e 0x17e43cc4abd8886 0x6843524abf8886 0x2b0e18d84729583)))))))) (q (q (q (q (q (q (q (w 0x1222441c5a11105 0x11ac4e94ac5889a 0x2b1e10a828293a7 0xa12564c2150509) (w 0xe3c4234acb846a 0xe62423c5fd0632 0x16741f283e705d2 0x94c04288228733)) (q (w 0x2b360f38a1703d6 0xbaa567c597099d 0x2b4626884d30b3a 0x1f8a4dec59d1379) (w 0x43a569c25d04be 0x10a44364ad58046 0x10f41de87fa90db 0xe241ca831e8ff7))) (q (q (w 0x28b61398a2c8713 0x173c0b6821b02a1 0xef450f4ad78ba6 0x16944064a1f8b32) (w 0x2b6e11f85c495b3 0x18f4052894101f9 0x2b76328864d0c3a 0x8fc0eb81610b91)) (q (w 0x7ac01883dc95bf 0xd0c16a4ae1814a 0x96422a880495c7 0x280e1f88a02900b) (w 0x24224fcc0e113f1 0xffc3cf4ae589f2 0x2ba6339869c95cf 0x1fa23e1c7c307b5)))) (q (q (q (w 0xfc45324aeb8886 0x165c43a4aed876e 0x88c2ea4aef8a76 0x1594144841909ee) (w 0xe040718af1890a 0x12644d34af3834e 0x2bd619582fa934f 0x149457bc44d0be1)) (q (w 0x17d42c683ec95f3 0x2bf6179847c95f7 0x157a57fc8170a6d 0xabc1e74b018a4a) (w 0x1f7e20087de9607 0x2f2582c54311c5 0x29fc4704b0780ca 0x124253fc3fd0886))) (q (q (w 0xfec2484b0986b2 0x15dc4194b0b8742 0x10324d9c9b30686 0x8c15d440d8156) (w 0x3a41d3848e961b 0xcfe19f87d0874f 0x2bba3e8c5fb14cd 0xfc45274a678bee)) (q (w 0x2a161ff8a84949f 0x1a4a206c3f90819 0x1004170469387f6 0x23ee2fe88fa85c3) (w 0x1a7a54bc333152d 0x10fc3c7469f8802 0x1a461fd86908f1f 0x26024f3c59913cd))))) (q (q (q (q (w 0xfe416f49818866 0x19962fe866485bf 0x275a4aec99512b9 0x166450749958b36) (w 0x281e0cf8a0693af 0x26ea1aac45b06a9 0x161426b49bb8b2e 0x10cc3bd44d389a6)) (q (w 0xd561b8835489af 0x208a3bdc4951071 0x5dc1058085130a 0x20dc0f5813b03ae) (w 0x75a41cc11b0382 0x70441c813b02ae 0x46c09e80110236 0x14da41cc0f5092a))) (q (q (w 0x1a7634e864d09fa 0x7aa507c5f9103d 0xce42eb4aef8236 0x2c3619b8b0c961f) (w 0x836105820d03cd 0x5dc433c867098d 0xb242624b1182f2 0x240a58ac4951627)) (q (w 0x2c5e1ec82fb0756 0x2c662d9859b0b29 0x93628b824d0bad 0x2c6e21e8445063d) (w 0x2c761d083fb090d 0x2c7e23483f7074d 0x2c8632c868b08bd 0x129a591c4190909)))) (q (q (q (w 0x2c962bd829709f6 0xc161e783050795 0x290c18b8421078d 0x7240f54b278c3e) (w 0x217c1e34b298146 0x5f429c485f8866 0x2cb60aa80fe9657 0x2cbe36884550db9)) (q (w 0x2cba418c831115d 0x16342c3844d0bde 0x2cce06f86ae9663 0xfb2584cb090915) (w 0x158a59ac59908d2 0x292a59bc17502fa 0x56c4914a4b8aee 0x2a259cc55f0ac6))) (q (q (w 0x2cee0f481e7005a 0x12a419584fd0fc5 0xb7444f4b3d8956 0x11642ef489f8b3a) (w 0x1e442f04b3f8b56 0x2d0633b82d48f23 0x2d0e22c845b0fc5 0x2d161ce8391063d)) (q (w 0x2d1e355851d0b9d 0x2d2624183250901 0x1d9a5a5c41108e1 0x11ca5a6c52d0a62) (w 0x13744d34b4f8822 0x188e3088622934f 0x48a4a9c95301f9 0x158a322c64d0c8a)))))) (q (q (q (q (q (w 0x94c4f04b5186f6 0xbea5a9c2850512 0x131a5aac36f0586 0x46c5abc1eb0afa) (w 0xcde19b8b0e96b3 0x173a582cb051479 0xfdc2484b0f8b1e 0x2c44414b5b81d6)) (q (w 0x75c00b89529107 0x244c033807a92a7 0x59c148407b80ae 0xd142af416d82da) (w 0x75a5aec52d0bbe 0x113c33e4b5f81f6 0x5e429a4b6188a6 0x2d9613985f496c7))) (q (q (w 0x26404982951041 0xb2c16183ad078e 0xac41ff83d096cf 0x2dae26d84d096d3) (w 0x133a5b6c0f50281 0xb525b7c4d10076 0x22e25b8c67d0ce6 0x13040f34b738236)) (q (w 0x2dd608d81e68983 0x2dd25bbc11b027d 0x2944104b758382 0x2dee28087e296f3) (w 0x2d025bec5970bd9 0x2b542594b418c3e 0x28c1ed4ad5896a 0x28f62cb8a3c96ff)))) (q (q (q (w 0x79a5c0c049027d 0x8c45af4b8390e2 0x2e161eb81ec96bf 0x58c2544b8791ae) (w 0x8c43294b8982ba 0x18c1874b8b844a 0x46c4bd8814971b 0x25ce4b982d292f7)) (q (w 0x1f5a5c6c3f91719 0x2e3e0e487d78c2a 0x22f2311c6230099 0x193245ec2d1014a) (w 0x10842e04b918c7a 0x28405e4b938b4e 0x46c40e4b958ef2 0x2e5e2268b82903b))) (q (q (w 0x9644bd8b851705 0xec53c4b858236 0x2e6642e853694f3 0x12e25cdc5a50b85) (w 0x70c0eb4b9d81da 0x3c40cc8140973f 0x3dc15084aa9743 0x47416888d69747)) (q (w 0xa5c4d0848485a3 0x9544e64ba586ea 0xd0c52583d8974f 0x2ea62ab87cc9497) (w 0x2eae32681190c2d 0x9445d6c1a30505 0x169c20285c0975f 0x16a411685c29763))))) (q (q (q (q (w 0x2ed612885f09767 0x157a5dbc1570fc5 0x109c2424bb982b6 0x2eee3248642884f) (w 0x157a5dec2510509 0x2efe27f85c1064a 0x1942092cbbb0249 0x1e2a5ddc25b04aa)) (q (w 0x131a5e0c527114e 0x149c44d8bc38aea 0x2f1e0708484978b 0x22f25e4c0a50c2d) (w 0x5fc26348bd8242 0x4d40eb4bcb82f6 0x2f360e08283106e 0x1ee2490c9211675))) (q (q (w 0x38c53847b98536 0x2f461a58562979f 0xb540158031027d 0xd3c1a2856297a7) (w 0x2f5e11b8bba97ab 0x14bc4954bd98512 0x2242d58b3f0b02 0x19dc30a86590c8e)) (q (w 0x16ae0178bd30ce2 0x2f42323c01b0281 0x187c33b8bd315c6 0xeb43bc83d9005e) (w 0xa1c06782829257 0x2f6e08c861497a3 0x24ae3bc80a31255 0x27ba5eec5f91221)))) (q (q (q (w 0x19b418b82a5080a 0xa7c4d083c697bf 0x102620485809343 0xf625f0c34b0f81) (w 0x2d8c4e64be395c6 0x2f963268bbb08b6 0x170a5f3c42113b9 0x2ca44104be98a0e)) (q (w 0x8440e54beb8236 0x5040ba81268397 0xc409e4211827a 0x2fbe2d485c297db) (w 0x3fc09f8145024d 0x1212093c211165a 0x18fc09342118646 0x49e30a861d0c86))) (q (q (w 0x46418b82951681 0x116412c8b8503da 0x2fc61d683dd0692 0x46c5bb8b2d0279) (w 0x2fce30e8b410c7e 0x2cb609e8b2d027d 0x290a580cb010be1 0xa1a5fac01505ea)) (q (w 0x2fa25ecc9e117b2 0x3c409d4be98472 0x2fe630187de97ef 0x22825fdc8a9063d) (w 0x14dc5fec989026a 0xc225ffc1a312ca 0x1004184c4e10742 0x300e55187049803))))))) (q (q (q (q (q (q (w 0xd2c293892b0b55 0xeb41ec87790ac6 0xc7a2d5c29b0542 0x16ac384892b88ca) (w 0xdb41d186b3034a 0x22a438284911612 0x10045fc86071506 0x1bfc42d87070fe6)) (q (w 0x16ae13c849d0402 0x2fba383c0ff0275 0xb0c41048a98452 0x45c3f1429d853a) (w 0x2fdc3264bef859e 0x2dc43508bfe97ef 0x2b1a5fcc1910cf2 0x12a2563c5b1041e))) (q (q (w 0x8640f38575026a 0x278413e827f038e 0xa0c10785808433 0x7940f184a30ca2) (w 0x86409f81410226 0x191a107cba10a16 0x13dc4e34219802a 0x2082285c5d71332)) (q (w 0x191e04c8423086a 0x5024ccc0990009 0x26624e3c011002e 0xeb41ec802f010a) (w 0x3445a949998ef2 0x2e8604c861d01ae 0x19ea5ffc0e90d5d 0x191c32680f1059e)))) (q (q (q (w 0x7942d8813b0b02 0xa04129825703c2 0x108c06b80d1075a 0x187430b861f086e) (w 0x301601780850132 0xf6401780851741 0x1b2c4cc8779075a 0x12603c2011743)) (q (w 0x2e52604c3d9005e 0xf1c01f82f50f92 0x2f42605c3ad07b2 0x1b2c4cf825913c2) (w 0x64042861d1812 0xf640178c07078e 0x1932603c779075a 0x80460341938326))) (q (q (w 0x49a603c09b0d8e 0x188a093c0190536 0x30360a08c0980f2 0x3d40e080ef0f11) (w 0x14ec24c8ace8f13 0x19e424b4c0f89b6 0x304e24b85809823 0x193260ac1fb0e39)) (q (w 0x19f260bc19d032a 0x64a60cc4330842 0x188c09e41938336 0x185c326819302ea) (w 0x66e1168b9e82eb 0x49e16482f5024d 0x2e7e2d4822f0b8d 0x1c7c39487c90611))))) (q (q (q (q (w 0x1c0a184c7250e56 0x1bfc382885b1802 0x302409f47c98526 0x300632383c690b7) (w 0x12499c1991265 0x16bc2c04c09810a 0x249e493813a9837 0x12e260ec11b1599)) (q (w 0xcac2e44c1f8b9a 0x306459383c71843 0x126436b4b278c2e 0x307a60cc8c3183e) (w 0xbd46004c1f8932 0x191c42a4c018282 0x188c06e80d89847 0xc4c18a8bf3017e))) (q (q (w 0xeb460283c71486 0x29405186170c6a 0x1bfc20088f0817f 0x36c6058b950402) (w 0xf1c521832310b6 0x191c25e811b007e 0xf645a08bf300d6 0x28c30b8629075a)) (q (w 0xa025cac779014a 0x15e40f0840f0196 0x306a065cc1d01ba 0xa06295864d038e) (w 0x306e36d8a910d8d 0x1d7437f87af0eb5 0x106436585a31836 0x129425083c70b02)))) (q (q (q (w 0x12861d686230282 0x1e606a80d100f1 0x302c60dc2010d8d 0x16ac3654c0b8136) (w 0x14dc48d45ab8136 0x309630f86a31682 0x309e0f382150b01 0x30a60e381350946)) (q (w 0x1bfa615cb1b0db5 0x16aa616c7250402 0x16ae04d8c2d1856 0x169c25289ed0b8d) (w 0x2d0408d8beb0276 0x8043e44c2b87b2 0x30ac16783098612 0x29405183d90582))) (q (q (w 0xa4c4c0849d0ef2 0x1f261d68437078e 0x30ae5a089871849 0x1604072821701b1) (w 0x1dc0f281e30506 0xf1c17a82f3165a 0x57c0a2806b0c8e 0x18a460080ff02ba)) (q (w 0x18fc30b86370c6a 0x16bc14e406b8c3a 0x2cb40f1858113c2 0x2e841e382f5052a) (w 0x125c035863f04f2 0x26c161861d0592 0x1de405180a507b2 0x36203bc3ad1332)))))) (q (q (q (q (q (w 0x64c0ab815901ca 0x160410b85af0c9a 0xa74596811303c6 0x191c1e382f5052a) (w 0xb2424b806b00ee 0xeb41ec809b0586 0x18fc30b86370c6a 0x1de405280a30c3a)) (q (w 0x57405f406b9332 0x290c09d864d065a 0xf1c0f2825704a6 0x185c1d68c0517a2) (w 0x1c1a03bc0a50146 0x2d045ca811b028a 0xf645218313065a 0x28c30e863f075a))) (q (q (w 0x19fa05fc779014a 0x78c07f8581028e 0xb3c42d8c0d092e 0x3443238343069a) (w 0x2fc1e380d50846 0x187c1d683d900ee 0x294051861d0c7e 0xc4c52140778ef2)) (q (w 0x188c5d08bf3078e 0x29405182790342 0xf6404d806b00ee 0x301c4cc8779075a) (w 0x79c10980d880d7 0x1cc0c981c7041a 0x2d045f9811b0c46 0xf145218313065a)))) (q (q (q (w 0x306c36540738c2e 0x1ae04d806b00ef 0xeb45f385a713d9 0x90c38340bf886e) (w 0xc4c5e98b270236 0x2fc5b38a4300e6 0x26c0358437078e 0x187c33b83ad07b2)) (q (w 0x294051861d0c7e 0x308a035c9990ef2 0x103a039c3ad0586 0x79c42d85790192) (w 0x30941c1817f0302 0x246c08d861f0d12 0x302c06d82811682 0x4ec31180f10196))) (q (q (w 0x246c24a8b7717d6 0x1cc30b8b410236 0xf641e280a3014a 0x301c4cc8779075a) (w 0x2fda064c06b053e 0x2f440f2825704a6 0xb3c2b183090197 0xa4c06483430696)) (q (w 0x1cc24e86170582 0xeb41ec809b00d6 0x26643bc80a3014a 0x3c425089c28193) (w 0x303408981e503c6 0xd0c1a6807910b6 0x3340688c050c8e 0x3241e380d701aa))))) (q (q (q (q (w 0x26c03580730c2e 0x2941d683d9180e 0x1e64cc87790146 0x15643268c291311) (w 0x30ac48d8987033a 0x83a064c6171682 0x94c1138285018a 0x6840d189e10c46)) (q (w 0x16ac30f86990c3a 0x1cc14f80c90682 0xeb41ec8c0700d6 0x26643bc80a3014a) (w 0x2d4c03b407980f2 0x1e41e380d701a2 0x2941d6809b0c3a 0x1e64cc87790146))) (q (q (w 0x185c06585630f91 0xc5c1a5834300e6 0x1de405180a50c3e 0xeb41ec8981017e) (w 0x32e2bc85c0817f 0x5dc25280cd83ce 0x27840d581750226 0x2fc4bf8c170326)) (q (w 0x1e421b83c712a2 0x185c30e806b00e6 0xf6404d80a50146 0x2644cc8779075a) (w 0x3022039c42b00d7 0x188a03cc02f0032 0xc8c5f9847f01be 0x1e457e8a430626)))) (q (q (q (w 0xf1c1ec8019005e 0x1ac1d68779010a 0x2dda03cc0730136 0xd0c57186230192) (w 0x2664240847d01be 0xf1c150861f0cee 0x1ac603807310aa 0xf64017808500f2)) (q (w 0x1d62035c779075a 0xc7a039c5f90bee 0xac5f640798b6a 0xb4013813c817f) (w 0x1c9205fc0bf07ba 0xa0a064c6030c0a 0x17e439240d58462 0x17ec36540d98bf6))) (q (q (w 0xf720abcb2f01cb 0x14ec5be41598146 0x10c4f0811482bb 0x45641786790fc6) (w 0x4fc34a81910c35 0x2a8c013802d0a12 0xd241a2834f07ba 0x14ec5b54115822a)) (q (w 0x4520afc5970932 0x260c5f385c90656 0x10c17e4115875a 0x46c26541818596) (w 0x83e5eb82868327 0x84e2ed85271825 0x2cb4152866b0c7d 0xf74013802d05fe))))))))) (q (q (q (q (q (q (q (q (w 0x85e0008349068a 0x10c596802d07b9 0x19e4417863f0596 0x2bc2000c001042e) (w 0x49c1ee42178346 0x290c00c83ad000a 0xa062c584b2824f 0xa7636381f90d91)) (q (w 0xa72184c2010d95 0x1524507432d8136 0x28d43b388270b2e 0xd362d985d30daa) (w 0xd343aa8a350eb1 0x12ca1a6c5b300e6 0x108e287838389b6 0x1d943b5876f0932))) (q (q (w 0x68c5ea4497869a 0xd241a78193092e 0x28c4924497889a 0x6c00a813c8943) (w 0x2f4200dcb290c3e 0xac59645ab8346 0xf7231ac1190c53 0x185405281190c52)) (q (w 0x26c36346298c76 0x18ee0d185648c6f 0x191e17988c5069a 0x6c337811b05a9) (w 0xa9432086670c6a 0x191a00dc31517be 0x18d62d985cf09ee 0x30640ed8c1f0ecd)))) (q (q (q (w 0x16ac0a086d501da 0x6fc0e381df13c2 0x19ec31c8581165a 0xa4c30f86110c3a) (w 0x24c2fc85b30032 0x231416585f90c6a 0x2e72165c2f5075a 0x68c2b2814109ee)) (q (w 0x18d4211876e8c6b 0x108e3b587650932 0xbd421182cb0da5 0xf5c00d82f3118a) (w 0x64149844d075a 0x7842d5401b8816 0x78633d834d0b02 0x14942be898d0be1))) (q (q (w 0xb2e08d81930992 0x1b5425c858511e5 0x3b40ed82470b9a 0x71c0f189e10276) (w 0x19ec0f08581037e 0x9e40ee85f90596 0x21430e861f0526 0x58409d42f58032)) (q (w 0xbe40d18c1d0aca 0x132459680730afa 0x1ce00c811b0596 0x146c4f0881b0971) (w 0x112424c81c703c6 0x19ec0f087570b02 0xf0c17a875500e6 0x187c149806b089a))))) (q (q (q (q (w 0x184431c809b0c3a 0xeb41ee80a5010a 0x29452186dd0032 0x102c00d83dd010a) (w 0x1ac1d683150806 0xb5200dc0190136 0xf7408d8b21052a 0x19d400180a31652)) (q (w 0x117c345868d0c52 0x26c03583ad0036 0x2c6c369401b8032 0xa4c00d8341092e) (w 0x6e31b806b065a 0x10141a484351641 0x1a2c04c862880e7 0xf74042840508be))) (q (q (w 0x7861d683c700e6 0x64c551834d0db9 0x1cc0f08345069e 0xeb400d83c70832) (w 0x1ac04d832d089a 0x24fc5f8401b8c6e 0x2f92039c2590942 0x18745e881910332)) (q (w 0x1cc05285ab0c2e 0xeb400c86290d36 0x7865c282590942 0x78e06b80d10509) (w 0x9640f08295878e 0x6c36d42f5875a 0x1ac04d832d05ea 0x165c4a28a0e8037)))) (q (q (q (w 0xbe624c838285eb 0xc5a18ac1c7184d 0x6430f80e10422 0xd360b080fe8423) (w 0x15921c1c2d507b9 0x102e2af8539032a 0x1da211c437078d 0x16a44a644358136)) (q (w 0x18d660b8562892f 0x8ec1088a530229 0x113c229809301c2 0x6421a842900d6) (w 0x49a08ac3ad1562 0x2f9c2e4832b0002 0x26421b823b078e 0x26c03583ad0126))) (q (q (w 0x79409d4127886a 0x18e44f0834d17a2 0xd24308861d07ba 0x1a2c2bc845f15c2) (w 0x18a45f385c50b92 0x26421b89510476 0x26c03583ad0126 0x4560938115086a)) (q (w 0x45409381e10845 0x10d404d806b075a 0x49e12b8650822b 0xc8c04980010421) (w 0x3842158485078e 0x113c229809b075a 0x10d408a801b00d6 0x1bdc0fd86f88003)))))) (q (q (q (q (q (w 0x193200dc09b0612 0x185c5e8813b02f6 0x129428380bf02ea 0xf1c2e480930132) (w 0x10dc11d895110aa 0x45600d8001075a 0x125c0bac175124d 0x78630b849f0a0e)) (q (w 0x171a0bac61702e9 0x12a40ba85750486 0x5d605f81e1173e 0x26042528bb10cf9) (w 0x2640ba861700d6 0x10dc42a83c70126 0x78608a8001075a 0x332211c4370b91))) (q (q (w 0x33c069885b02ee 0x7841a283510846 0x1ac30b864d0226 0x1294251849701e2) (w 0x2154049809902ea 0x45421b83ad078e 0x32c57040cd8002 0x2640ba84a5019a)) (q (w 0x10dc42a83c70126 0x3360008115075a 0xc0518beb0705 0x2f4c0bb865081a7) (w 0xf740e381ed01e2 0x2b8408c80bf05a2 0x19cc0698617014a 0x114c2278b610cf2)))) (q (q (q (w 0x26845d18bea81a7 0xeb424a89f305a2 0x33436d41158002 0x1254563858082eb) (w 0xf740438bf916e2 0x78633c8c090422 0x8462d882271591 0x160432581cb135d)) (q (w 0x2fc25180e10422 0x2d8433c81e10006 0x21541e382a1053e 0x334000809b075a) (w 0x1ac227845508a6 0x34a066c42b086a 0x21541e382a1053e 0x334000806b075a))) (q (q (w 0xe5428f40cd8856 0x1ecc24385cf0742 0x300a069c5f90b66 0x27aa0e5c36d0742) (w 0x72c24341e18b36 0x33436941cb8802 0x1f2c06986cc8423 0x5d424e844d1636)) (q (w 0x2c841a0821110aa 0x41d683c7053e 0x1bea1a8c06b019a 0x17e458d83510396) (w 0x2c841a0834f0dba 0x334035844d0136 0xf1c14f885502ea 0x84400083ad086a))))) (q (q (q (q (w 0x14945da8b868397 0x11341a8c91b0236 0x34c22282f48707 0xe0c3e586cd0dae) (w 0x1b1c24e844d0bf2 0x26c0e584030dba 0x5d419680cd00d6 0xeb4108800110aa)) (q (w 0x1b5c2cb88f281a7 0x1b742fc87d5048e 0x101408a80cd0da6 0x7740ba80d30832) (w 0x113421a8279065a 0x33604d86c700d6 0xa8414f8b7900e5 0x1ac22d84590002))) (q (q (w 0x10d406682590942 0x33412c8295065a 0x1b141d68435065a 0x1ae0ff86c68003) (w 0x1ce2c481cf11e5 0x163c0e787e50be9 0x34e11a85c8819b 0x208ac57903ad)) (q (w 0x100458340018406 0x254c0aa828282eb 0x8c432841cb83ae 0x4542e241cf844a) (w 0x18da108c4a503ff 0x6d40a840018002 0x18e407e42a1835a 0xe0e070848085eb)))) (q (q (q (w 0xbbc1af83610bd5 0x21d41b28470875b 0x211413944039222 0x117e1ce831e8847) (w 0xa1a24fc1fd0d91 0x1a92251c257032e 0x13dc2544507834e 0x171e2ba878a8b63)) (q (w 0xa0a314c16103ad 0xa0a31bc5e116c6 0x14bc2b0464792ae 0x13a428782808c97) (w 0xc9417d4281946a 0xe54156830a864b 0x40e081886e855b 0x15ba1cac0e310c5))) (q (q (w 0xfc459466b8a8a 0x19d619382fa8cdf 0x229a33dc6031469 0x21a443e467f8a4e) (w 0xcd423a84868d13 0x1aac2e783190636 0x192e4ab864a8d17 0x14ae295811f098d)) (q (w 0x2ce2346c4ff16f5 0xd1c2b047078a4a 0x165c50747798aca 0x104422447b38a8e) (w 0xb6c18f4449867a 0x191e12d86468f93 0x200a269c52509a5 0x151c17547cb8592))))))) (q (q (q (q (q (q (w 0x10cc21087e28fcb 0x10ce0bd894a8843 0x2f8c23e481b83d6 0x216e1cd8490905f) (w 0x134a090c1211045 0x2e4407e44d38582 0x218e1b682fa9047 0x100a093c253024d)) (q (w 0xe6c18f486984e6 0x1e22459c38f10df 0xdf4465478981e6 0x1f463e8877c91e7) (w 0x16cc2f683651221 0x16dc13487ec924b 0xa4448981af036e 0x299c4af87ce84d3))) (q (q (w 0xacc08684b6924f 0x251629e831e927f 0x100a2a4c5491479 0x1f443d289110822) (w 0x11243e749118b2e 0x92c3be85488893 0x27dc4e0454991c6 0x20d61558834929b)) (q (w 0xc7a4afc53d14ad 0x44426949878a2a 0x144e26d851289a7 0x2b524ccc0e10511) (w 0x75a4d0c5cf0b16 0xc9c49149af8f12 0x27ae19a86aa9387 0x173a10dc21b049d)))) (q (q (q (w 0x3bc0eb49eb93d6 0x28f6021813e93db 0x269a44fc3f5113d 0xfcc44149a78b3a) (w 0x268e19489a29107 0x2c7a4e9c5f913a5 0x13844af4a438bfa 0x25a60ad896892bf)) (q (w 0x1ca52bc59b16c9 0x16240664073839a 0x2ac608f8b10819b 0x2fd2525c3451495) (w 0x39c03d4ac78056 0x2086023882080f7 0x2b261c585450ae1 0x1a2a571c25116e9))) (q (q (w 0x7ca345c5b5087a 0xc3a578c5830b1e 0x2ba429a430f80a6 0x24e649c87ce8a6b) (w 0x15c242ec85d0a71 0x299a0c2cad7030a 0x1792574c9e504e6 0x20cc269cb8309a6)) (q (w 0xcc415d4afd88aa 0x5a456a4b078606 0x15ca0b4c4990a26 0x15ce144818f10ae) (w 0x10f422289d3063d 0x209c498815090af 0x51c11289529263 0x2b562da85ce844b))))) (q (q (q (q (w 0x2c4615783fb1465 0x136c28781691571 0x10fc223831e9573 0x2c9e2a487a4963f) (w 0x6be14881af0fd9 0x1e623f6c0010d9d 0x1b72354c5b30d52 0xecc48a4b27964e)) (q (w 0x1aa2417c47d105e 0x296c139844d0836 0x1220dc5b314ce 0x6444f14005817e) (w 0x180c2fb875c93c7 0x2d060cf8bba965b 0x2d8e11382370ca1 0x2d061428b410511))) (q (q (w 0x245e22c83b3122d 0x2d96115823d0ca1 0x2bf622a877f15f9 0x2940f5803107bd) (w 0xd5c5a283a88063 0xd5c18f4b678662 0x1b0636086c496d7 0xad418f4b798512)) (q (w 0x23dc1a589ca96f7 0xa9a47bc3df0f86 0x5fc3bf49cb8cce 0x1f0e47b87c307b6) (w 0x23de07a80ef15b9 0x213a45bc8b707b9 0x68c107484f8446 0x70447b420f9682)))) (q (q (q (w 0x223e0bf888e91ef 0x1f6010801f00f9 0x2b7622c83b307b5 0x264a5a0c3b516fd) (w 0x264e5a484831252 0x24025bec57f03ad 0x44c41b4b7f819e 0x2dfc4c9425f84be)) (q (w 0x11543e180a50c2e 0x1f0e04880970382 0x113c0bb82531335 0xa14242815508a6) (w 0x3840eb8a3f0512 0x264e1bd81c10466 0x124427b836d0c75 0x68c362499b8b9e))) (q (q (w 0x12225c3c6d91707 0x13641b68b7b06ca 0x231c01a830109ea 0x2b409680bd007e) (w 0xf4414982f10b3e 0x7bc45b403587fa 0x7be2cf80bd0142 0x36c07486c10d49)) (q (w 0x7c27a81ee8d83 0x1b0401a800d0572 0x7f41dc83ab07a2 0xbc41fe85910776) (w 0x1b4c22183fd0796 0x345b486cc83df 0x2e0c5e840ad815a 0x3409681f304a2)))))) (q (q (q (q (q (w 0x22de1dd85930b3e 0x2e0e00f86c10179 0x7f45c188b70db1 0xeec5198443015a) (w 0xda401e40ad91c2 0x7bc3da80ac807b 0x1362056c6d30002 0xd201ec2e7007a)) (q (w 0x1efc39588b511aa 0xd60ee81fb03fa 0x3a439588b50d6d 0x7c05e81fb0f7e) (w 0x110c0ee8035001a 0x23841dc83bb0b22 0xd61fe8a330526 0x14c154803d063d))) (q (q (w 0x167c09681fb0e3e 0x2da40fd871e807b 0x110c01a803d001a 0xee41dd85911466) (w 0x1b2a01ac3fd11c2 0xf61ed844d1506 0x23841d580350142 0xd6056844307fa)) (q (w 0x1b4a056c1a51701 0x2ffa01ac6c7006a 0x4b606d86d90a0e 0xff402d81ef817a) (w 0x3402881ee86d3 0xff447083bb06d2 0x7be13c8035040e 0x28cc05e801f0019)))) (q (q (q (w 0x7e1fe88e10776 0x12bc3ca8607040d 0x14402988c709ea 0x28cc22180bd003e) (w 0xff447085910b0e 0x1b1c01a81ef0f6e 0xeec1e980b2803f 0xc7a059c3fd11c2)) (q (w 0x12220f7c33106b6 0x7bc1ed844d025a 0x2cc01c803709b2 0x161c1d585910772) (w 0x110c01a88e11466 0xd600f80a107fa 0xd447083ab0079 0x7c05083fd0886))) (q (q (w 0x2944a0401f8d8e 0x178c1ea8212806b 0x9742d689cd03d2 0x70401a87890c3a) (w 0x7e00f86d2807b 0x1244584878f10dd 0x2ce30183fd0886 0x1b1411988130511)) (q (w 0x7be05980e901b6 0x1a1a109c01f03fa 0x28cc53f82930446 0x7f455c86e30e4e) (w 0x7ec30183fd0886 0x202109c01f0426 0x1b243db86dd0466 0x7c05980db0426))))) (q (q (q (q (w 0x84e44a8900803f 0x240c343436981ea 0x141e4468686895f 0x18722cfc65313b5) (w 0x1b4a2d6c091012e 0x1b3c3dac6c7003e 0x16b45b248138002 0x22560e089008b5b)) (q (w 0xabc2738ab714c9 0x7144b648b58a1e 0x10fc1dc83c8916f 0x15262a4892691ab) (w 0x2bba470c3590add 0x10fc3d249278382 0x276e41c86d49283 0x229255bc2231186))) (q (q (w 0x238c366854315ee 0x240436a88c3116a 0x46c5ba8251156e 0x7042d982050d8a) (w 0x250255bc6cb0dae 0x1b242cd8403160a 0x176423b83d304ca 0x173454a84709283)) (q (w 0x2502238c5f1087e 0x1b2a4a0c6cb156e 0x5a254ac9410a92 0x15ba0b4c50f09b6) (w 0x1b5a55bc6c30726 0xa4c36a86c50ef6 0x11c42c38abb079e 0x1df44e08543160a)))) (q (q (q (w 0xf4c125824511c6 0x2e4148447188ee 0x2e64ad85170efa 0x11fc357837d0d99) (w 0x159c59985f1089a 0x145c3be80b9037a 0x11c43d2895b0832 0x2e610286d907fe)) (q (w 0x2e605c85490db1 0x1a0a0dec11b1149 0x92436344719206 0x159e1ff83ca88ff) (w 0x2ae6125877d1609 0x1652577c3b90b29 0x1aa424d824f043a 0x100c21f83b91576))) (q (q (w 0x15ba10ec5b314ce 0x1c2a0b2c51702ca 0x8742e94af78466 0x8762d98403087e) (w 0x1af2582c35902c9 0x53c13b4b658702 0x16d45bd4277829a 0xf42140ca350502)) (q (w 0x16cc3cc86ab0672 0x2e0e07580b29703 0x11c25cac2930d05 0x16b25cec58d09ee) (w 0x97e0e0825f006a 0x16342be85b1145d 0x3d422184af1202 0x29445ce85d28b63)))))))) (q (q (q (q (q (q (q (w 0x16c622185b10446 0x91447189c10cd5 0x166c139821c8cd7 0x28b4582881e843b) (w 0x1e3a528c5410b36 0x119452d4b0587fa 0x17c42788184973b 0x11ac2a083fb0b2e)) (q (w 0xe3c22188fb13a6 0x1d942d886f4830b 0x2c1418f818513a7 0x274a0c2c5cb0a2a) (w 0x6160c284430f32 0x163412489030a15 0x199436e450b8fce 0x163452a45cb87fa))) (q (q (w 0xa8455381509207 0x143c2c585b70206 0x9c452f410389d2 0x1e3c4c387948543) (w 0x105a4c3c44307fa 0xc7c12783b9043e 0x1c2450987d50d52 0x86c2f844178886)) (q (w 0x1f542a086a908d6 0x86e10186dd0886 0x1f1a081c1030501 0x15ec58947c787fe) (w 0x3ac3c049d38ee6 0x110c2d989eb07fa 0x110c1fe8b808f03 0xff44958a82954f)))) (q (q (q (w 0x24ae55f851b0886 0x12443458a97063d 0x1a2e22183fd01d6 0x2e061fe80eb1611) (w 0x1f54471854d0541 0x1e3452a42a18886 0x11ac1fe848706b6 0x4ac17384d8973f)) (q (w 0x2e7c18f42e78a96 0x161c1e7454b960a 0x110c5c0868a960b 0xa5c5c489608d17) (w 0x3d43bd89011312 0x11ac3d94b89892a 0x2e7e12689308f67 0x1bac5d0c0b91281))) (q (q (w 0x2ed62a482790aaa 0x9e42aa8ba10ead 0xb1434e4bd38a92 0x2c5445c877302fa) (w 0x70c00c896d0c2e 0x88c480857f010e 0x12a419584f712b6 0x125407a82d10ef6)) (q (w 0x1d5234ec5d90002 0x2ed45e9869d1742 0x306c2a482790aaa 0x14da34ec6cb0a93) (w 0x1dcc34d8117058a 0x25b430a88b9162a 0x24042bf80870032 0xcac27b87cf0446))))) (q (q (q (q (w 0x3d4168877b1312 0x1b1424a85d90002 0x2402043c6d50aaa 0xb4637782c58466) (w 0x70436a82c50d89 0xc7c52887ce858b 0x2c6425483b909ee 0x1c5c07a81bf0afa)) (q (w 0x284c24d86ef05a2 0x145c5168af685a3 0x18724adc2230f9e 0x71400c89e1017e) (w 0x2404343857f0386 0xa0c362896d81ea 0x299c29d825112b6 0x21c162854905a2))) (q (q (w 0x38420d42d18d3a 0xb443aa875f0e2a 0x21e34e8087058a 0xb163628b730d99) (w 0xa1420c82230f59 0x113412880e10902 0x16cc36b8a5b14ce 0xb1636a82c505a3)) (q (w 0x279458a85251459 0xb1436486c70d9a 0xb4434e80870da6 0x1c02168c69d0da6) (w 0xb14168871503f2 0x21e04386d30d3a 0x1e1c3b981e50efd 0x1b9437a8881114a)))) (q (q (q (w 0xb1641c86eb07a6 0x1b1436e87c30d99 0x204c3ab42d18aaa 0xb160ea82c505a2) (w 0x15fc1d985311711 0x1b22168c773162a 0x1526365841b83f6 0xb1636a8087058a)) (q (w 0x384119896d0d49 0xb143afc6c50d3b 0x17744b682828f87 0x1d5c1688b150466) (w 0x1bac39a875d1026 0x21c2aa85bd0f86 0xb1636a82c503aa 0x1da3e1c0d108f9))) (q (q (w 0x2d8c5a9495b858a 0x2946217848492db 0x6441434b1986ea 0x2f624b6c96d04ae) (w 0x20ca5c4c9290cf2 0x12b425482f30af6 0x2d8c144896902aa 0x93449881730fc6)) (q (w 0x12041b784190cf2 0x3844948b190906 0x16f437a8881133e 0x2e22126c55507a6) (w 0x11545a4848306de 0x1b7422a899f01c2 0xb144ad86c7049a 0x26cc5c4424d810e)))))) (q (q (q (q (q (w 0xbce5a482c58906 0x1154256c99f01c2 0x21c12686e50e7a 0xa22043c6d312b6) (w 0x21c36a424d96c6 0x2f41dd8a2a810f 0xffc54a49318796 0x13dc109495b8dba)) (q (w 0x3d42e987990446 0x306c37c42138b66 0x21c184895b12d3 0x70412f890092b7) (w 0xffc5b489309367 0x306c4d985489263 0x1b544ad86cb0d8a 0x26ce3af895b8da6))) (q (q (w 0x1a6c48d89f30a6d 0x66453386490dae 0xa14144825104a6 0x1eb45cf822302e6) (w 0x1b5a54ac6dd0aaa 0x12042268a5b06a2 0x16cc0708a950832 0xc3a1a8c6c70dba)) (q (w 0xd44362430f87fe 0x2a56577840286a3 0x2a5210ec21d0ded 0x126c2d9859b039a) (w 0x8743648ae904e6 0x73613c83d30d52 0x1b1c2cd89e510d1 0xf4c0e6843f0d92)))) (q (q (q (w 0x256c4d983510dba 0xd2c29a82d4839b 0x79c41984c302fa 0x2943bf85e510e2) (w 0x29622a880504b2 0x87637081f90dbd 0x87422a899f05e5 0x155417880a50ebe)) (q (w 0x256c04381cd01c2 0x932043c6d30daa 0x155405c40a593c2 0x5a44a086cb0173) (w 0x25a436e850f0f9e 0x9744d741cd8612 0x8760e080351682 0xe4c126cb330905))) (q (q (w 0x1e1a16ac66b06da 0x1ca438f88a513b2 0x2dec10e82d50e16 0x7541e78169055e) (w 0x16342c1850f161e 0x9443f082230b6a 0x115451a85a30bc6 0x23c443142d5839a)) (q (w 0x139c149856f0df6 0x5a44d083cf1382 0x1f8428782490496 0xbce51a85b70b1a) (w 0xf3c2b7839316f5 0xc2606f86b70366 0x6cc27389750d6d 0x120c1b6856f0ad2))))) (q (q (q (q (w 0xbcc37c8b9f0612 0x16d42ef852505aa 0x143c51a858d0b46 0x1e220d9c1cd08aa) (w 0x8740eb8035133a 0x2c7a10ec1c11682 0x25342b742d58cd6 0x230c2d185df0a4a)) (q (w 0xdb4365850f05aa 0x11540d9841908fa 0x6ce04386c5039a 0x1b84050811115e1) (w 0x1f4c3c388a504a2 0x220437786e50bc6 0x7362d183d30f4e 0x22943b9813716f9))) (q (q (w 0x1cf416482fd165e 0x15ba16ac3d30ed6 0x120c144836d031e 0xc261c986ae85e7) (w 0x38c1848165049d 0x11542ef852505e6 0xabc5bd81cd05aa 0x7540b483cf0526)) (q (w 0x9e424e85550b7a 0x168c2c6850f1576 0x88c51a85b50b6e 0x68455b41658fc2) (w 0x2dec2a28289031e 0x1c245cf80e1079e 0x12742aa85bd0f4e 0x16d42c68abb0a1e)))) (q (q (q (w 0x5a63f08223146a 0x177c29280e105e5 0x88c0b2816908aa 0x143c51a87e10b46) (w 0xc7c2a086dc82cb 0x12140c7836d0ade 0x143c07082230512 0x59420c8447087e)) (q (w 0xe0a0b4c50f125a 0x59420c816908aa 0x21e36980870366 0x59639381fb0e29) (w 0x11541118369043a 0x88c1b486d482d3 0x6ce27b86c50d8e 0x1d9437a84af0e11))) (q (q (w 0x133c09582ea839b 0x4ae3e384f509a2 0xc7c44d88e30dde 0xb561e986f10dc6) (w 0x5a425785570ec1 0x5a622a84830446 0x88c10e84af02c9 0x23e409588e282cb)) (q (w 0xb540b286f9063e 0x73422a85df0a4a 0x162c2c685a30b6a 0x6cc3cc85cf0b06) (w 0x2ff2095c22307a6 0x1b2a0d9c8d30a4e 0x21c09582d58492 0x1b4073801c8257))))))) (q (q (q (q (q (q (w 0x1ac41b682f39226 0xc2618c88530906 0xd5c1c684f5099d 0xd2e489806d003a) (w 0xc2406d80df0d62 0x226c12588e30dde 0x115418c86f10dc6 0x238c17986b28613)) (q (w 0x1be41b683810496 0xc240b484830e0a 0x73422a85df0a4a 0x16dc2d982230b1a) (w 0x1aac2c1858b0b46 0xd2c35941698632 0x23e412588e301be 0x5a406d81650df2))) (q (q (w 0x11542ef85250612 0x162c2c18223039a 0x16cc2db85a30b1a 0x4ac16a83190d56) (w 0x1b400e412b810e 0x15342f8406d9226 0x59612588e30efa 0x15f40e181731679)) (q (w 0x1dbc07a890111c6 0xc7c0b287650e12 0x114c22786cb0446 0x720b4c44d08aa) (w 0x5941b38b331226 0x76125824501b6 0x7143c980970009 0x3d4480857f0382)))) (q (q (q (w 0x743b28709039b 0x1be200ec223063e 0x120e6c727039a 0x15fc0e287930032) (w 0x87434380f51202 0x91403688e2800b 0xe04359806d8496 0x2d920e2c36d0e0a)) (q (w 0x714002876100da 0xdb40e6801d063e 0x5a4240847d01b6 0x111c36282d50446) (w 0x21c0958419087e 0x4ae07381ae803b 0x1634238850b0e11 0x175c2e9876509ee))) (q (q (w 0x23f41e641698f4a 0x18c02780bb057a 0x5bc599808300ae 0x36c3e7851f02ce) (w 0x120423e836d0dba 0x2fc048861e809f 0x1954191857b062e 0x114c07a86830952)) (q (w 0x1b5436380bb889e 0xf4c59787cf09ee 0x1b1c067836882cf 0x6be3e784f70daa) (w 0x9a413281c116fd 0x1d9438480df0d86 0x59c24280db035e 0x5a42238419009e))))) (q (q (q (q (w 0x1212027c2010d8a 0xda406784810176 0x13e02786ca8177 0x1d84429812b0d79) (w 0x4ac359416788aa 0x59c238870510a6 0x9442c685d709ee 0x174c2d184550bc6)) (q (w 0x147c19b83ce8257 0x94409580db02da 0x16342eb84550bc6 0x1b1410085d30b46) (w 0x4ae043801d009e 0x247a0b3c16d0a3d 0x3d40a0807504be 0x160c78455000a))) (q (q (w 0x1c141c082690d65 0x1d841348b6482d3 0x17442db8169000a 0x36c14881fb02ce) (w 0xc8c5228704800b 0x1dfc25484a701ea 0x1d841bc8a4482cf 0x13dc28f815302ce)) (q (w 0x1dfc2d185750ba2 0x59e22a85e30ff2 0x11f40b382510009 0x111c10084550902) (w 0x13c362812b0832 0x163658087003a 0xeac00ec2750615 0x13e3e383ff00c6)))) (q (q (q (w 0x141118b870511 0x4ae00280e1010e 0x5fc20f867916c5 0xdcc2eb84f70ac2) (w 0x12042418b490832 0x59e0d182870512 0xde40bf86790149 0x175c27b863b0ac2)) (q (w 0x1f3c59740a58346 0x1f8c0bf856109ee 0x113c1bc81a307a6 0x5fc2b0416988a6) (w 0x82c11b816882db 0x113c0528419090a 0xa1c105816708a6 0x1b1436c81a30512))) (q (q (w 0x24a433c40a581c2 0x2920b3cb49041e 0x1604380050256 0x187a052c0870db1) (w 0x2d040e08035012e 0x161c1ff83c88257 0x1c343be82af10ea 0x28b448a812b0e16)) (q (w 0x28fc24185610a4a 0x107c3cc84f70d52 0x4ac48a41698902 0x39c5b480688257) (w 0x1a638586b50e1a 0x6be12782090fc5 0x146c35481fb00d1 0x1aa40d7818f0f32)))))) (q (q (q (q (q (w 0x5a40958195033a 0xdcc1b68a3f1692 0x120420f84830702 0x2a2c38f41698d8e) (w 0x5a651f81690492 0x1c2420f812b1829 0x120c0b4872f0492 0x1f442f841698902)) (q (w 0x14940bc819d035e 0x12142af8565085e 0x25c0488918835f 0x6bc36481c1006a) (w 0x16cc0f0844f08a6 0xf5c5ab41af889a 0x46c2f885250326 0xb540d786c6838b))) (q (q (w 0x2cbc354879909ee 0x1b14052816907a6 0x59418f4169800a 0x120422681af8d96) (w 0x111c1e98481165e 0x5a60b48419087e 0x16bc5ba8bcb0ca1 0xecc207882f0aea)) (q (w 0x34423e837b0256 0x187c30e80ef018a 0x3cc5a086150ce2 0x3160e0803503ae) (w 0x5e429c8ae30be1 0x1a842af85650a4a 0x1874226845308f6 0x3cc01a8091018a)))) (q (q (q (w 0x13dc11181c103ae 0x247c03440c58f32 0x11f41b6837b03f6 0x91435480df01a2) (w 0x11ec1328b0080d3 0x1e6427b8069089a 0x1e6428d80c50d96 0x1a423f86ca80d3)) (q (w 0x1b435740698dba 0x111c1b681651696 0x6bc226847d163e 0x106406d83d301be) (w 0x1b743658447087e 0x2940b4800500d2 0x18c18540698d8a 0xd7c15783ff00db))) (q (q (w 0xf4c5a586af0d9a 0x113423e836d01be 0x113423e837b0832 0x29242f840c58832) (w 0x13dc06287d10522 0x36c2d985d30f9e 0x1f440e286d6818b 0x11341e986c91222)) (q (w 0x1474240844d03c2 0x16cc2e984190f9e 0x1b2c00280690d8a 0x1a406280a48257) (w 0x1b74365812b000a 0x226c10a8260800b 0x168c4d840698ffa 0x2da446a8936818b))))) (q (q (q (q (w 0x13e0318a85009e 0x1c7c15780010f7a 0x4ae1d58a3a80c7 0x59644d85770ee5) (w 0x5a622a825f0439 0x6be60d86c50836 0x2f120e2c2e7063d 0x6bc00241cd8236)) (q (w 0xffc02740058d96 0x2474362404f855e 0x3840528223000a 0x2be424041af800a) (w 0x174c27b84190ac2 0x9aa0f0c5b30f9e 0x78436e420982fe 0x3840d1828704a2))) (q (q (w 0x2940d780050d8a 0x120c1b98166835f 0x6bc36280e108aa 0x163698005014a) (w 0x29644d80c511a5 0x26842c68b0309e5 0x12f446984f70b9e 0x45c59f8b3c818b)) (q (w 0x2d620b3c527092a 0x67c09341af8a4e 0x29420f0c289050a 0x1814365420f86f2) (w 0xa8a10ac477000a 0x87606b8687012e 0xffc1e5812b1261 0x19a410e8c1a8257)))) (q (q (q (w 0x4aa10ec0010cfa 0x87439b86bd01ce 0x1b6451f83730702 0x107c20c8b490d8a) (w 0x1b2c10a84830902 0x87610a86d88257 0x92648088b70d0d 0x20ec0a08029019e)) (q (w 0x2ec1bc837b0aba 0x1dc07a80d108fa 0x87409586c50002 0x17ec59740298daa) (w 0x4ae1e981568177 0xa20abc3d30175 0xa623b80050256 0x87629482cf0f45))) (q (q (w 0x38424080d716a5 0x92e0fc871c81af 0x19e434e870901ae 0x384240841f1692) (w 0x1cf41d5856681af 0x35c1a1836f07b2 0x38424084190906 0x97e4cf82c481af)) (q (w 0x11dc00285f701ad 0x1b643628029095a 0x175444787e281af 0x8dc11382870b66) (w 0x68c1b9860d0446 0x107c06b8555123a 0x2d2424084830832 0x9e423b800501c2)))))))))) (w 0x2cba06bc6c50052 0x11dc00283d30bee 0x85c36c422781ae 0x10bc5b301c2))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,9445872499604613038167),(13,5704777782),(14,534852968530378137404810387538),(15,5152358506811170767045388040593461),(20,76472970765281992972623936),(24,423386197420032007),(26,391843407506776071),(30,21103786592985056144139077716493352964),(39,5132016672760644650063796395294807),(44,7969916788280344584325),(49,344403808938026606373126862222202671530048),(52,787368252549702702413459669038),(53,12953395252),(54,7969930299079227113617),(57,77380661434346623454322867),(59,524340),(60,139105066926284),(61,7121280977100065587333),(62,7674732831760427630725),(63,53332622876737),(64,571992890830938144),(67,77380587593328234008477783),(82,633901772789344737757850484784),(86,508946892819054609),(89,1139543211977121952),(92,42540468506036744774760433804739534901),(93,9482765982253131243615),(95,391858250309730311),(98,23386847568271186673224159401634897503558663200816),(100,1157564208629153856),(101,68726725247027),(102,77077913330979720920457388),(105,563009333223759925),(106,292768064196706349),(107,626466576509190088631429873751),(108,1157565308946088000),(114,141304359002176),(129,633901773933556344464890044585),(132,8892375604550803300525),(138,67623992074276),(144,255033179546521786635035754500),(146,30829748429675369062522886),(147,1819489987813892140),(149,9482765917925124268096),(150,1080987616432103477),(164,1432213955031851062),(165,175375997321260),(171,9482765970701816684631),(172,391858252256043027),(174,9445881521099398504638),(175,1148550411634647206),(178,4685981958111276752969),(179,21103786600416928800924230622212579364),(180,4685909891718528278569),(181,1080994217999302821),(182,508966135749017647),(186,1013420428419661974),(192,391853304319385607),(194,42540427911503047814804614752934805557),(201,495452588557656105),(205,68723436593188),(213,33852284393686771224117264),(215,4685981958108659130390),(217,4685981960860659916841),(222,3800452665382795665449),(226,74357461319995124302078087),(229,2028401911310838193864330094723078),(230,4685981958111276490793),(231,1819489987679658030),(240,14905478154053365456928),(241,6241656894),(247,76473450434695848725585973),(248,105014636109975),(255,563000534983155748),(260,4649079440771954163756),(262,33539064520742),(263,62128917159968),(264,37782953708079374922121269),(265,77380661434345517834739753),(266,76473450380627909420965952),(267,77078356133851149172744233),(268,37936372719621),(269,5192923329040788656944705330028670),(270,508963389520404559),(274,247607655078599311672366743558),(275,626470506071708857204673880151),(292,250089278182088114108220383238),(293,139650124464182),(294,79171347529808),(303,314466089897991985392645382176),(306,106115690905654),(309,4648863265240792809516),(311,45633893752854),(313,140200551833772),(315,105565935550637),(320,633901773564567414846898421929),(327,1157543864443256968),(330,382851052867166270),(334,442420),(336,77380661434348274131263681),(342,68010047270111171421732997),(357,77380661294669605875671081),(360,21104009729206094655926453907719888937),(367,1031448024156020871),(368,1085494518890438791),(370,999917878962151559),(371,9076838540037728886919),(378,14315123785353289572356),(380,1085497268072390852),(386,990909030104375495),(391,8560248631284561657991),(394,441397847418920998),(395,224306412503116),(402,418877101442646084),(406,696374),(415,138554573168781),(422,10773389486384832880644),(425,38387453479846891496267846),(426,572019280922140745),(452,123709689569481),(458,436899746289295377),(460,8523395679932774531204),(467,9445818456959444779153),(470,633902378359595182179548192902),(471,53332421550148),(498,999917878962077846),(501,1013428127551529110),(513,633902378470275643323539177662),(516,441403896880578610),(517,906210194089666827543739220009),(518,127008023060627),(523,42540427911502140677686522464705691700),(528,37782363340203724858834988),(529,633902378027517761154866208951),(531,436895898468458528),(537,4648867771589668995111),(538,696384),(548,633902378470176563582182523068),(552,1824027674583752780),(559,1013429776953229457),(560,4649007398023202455628),(587,563003834994483255),(591,1384502),(592,47832917008403),(593,508942495712141344),(608,4095641109555126394930),(617,70126220505419380433600567),(619,68725181653069),(643,66498890031566697129222185),(649,1085497268072390820),(661,508963389318815791),(676,524342),(677,77380661434348274601074892),(697,5192893616968946265236065999093792),(719,33854018585804027250196524),(725,62126769553449),(726,33538661793798),(728,633901773564549396592580796457),(739,572019281996046398),(741,1139543211977121918),(760,1153061708313116862),(761,14430150852),(776,213856219611140),(777,53332622876704),(778,216055242866692),(779,218254266122244),(780,138001393885276),(781,213858904293420),(782,222652312633348),(783,224851335888900),(784,486444291267928132),(785,2656412220204165152772),(787,3350793),(788,490925348289396781),(789,3350805),(791,3252503),(792,77379554490087314904653984),(793,3350807),(794,14610330273614366457897),(795,7423676388582859890083266424193084),(797,508966136890007593),(798,3252517),(800,3350821),(802,17531416839961858464342022),(803,572024227247915055),(804,216057927548972),(805,572024230469533743),(806,217707194990636),(807,213861052039244),(808,222105241501740),(809,224854020571180),(812,216060075294796),(813,220458121805900),(814,3187007),(818,9408979020803848470741),(820,3252549),(823,617055276256231441),(825,3252551),(826,490934695480574020),(828,222657145061452),(829,9335178533710396661980),(830,217709342736460),(831,572024780225306694),(832,3318097),(833,486444289657053225),(836,4612194984565687418948),(837,5192925808548198156435245430907073),(838,37783101318059662709833774),(839,140202833862860),(840,1139534415078695046),(841,8892362091552025682056),(843,277331515718200808123054522372),(846,3726679199886302683177),(847,1085493419378811013),(850,35737685065760),(851,77380144857964065217847501),(852,1153061709319733421),(853,77380587633869427754893516),(854,77380587588826834210062549),(864,8855450557666524930101),(899,591772819648234395010685583436),(952,1157494381789184064),(953,463922444504809545),(954,1148540514956067020),(955,69827377741886),(956,62129655373872),(957,463926291520200745),(958,140200686117036),(959,69825297276990),(960,633902378470248623925267964097),(961,9408812373322977894598),(962,463909248217432086),(963,463922444504735766),(965,572024230469492798),(966,1153061708313116883),(967,139102919524565),(968,572017629976780822),(970,9445872506202152960213),(971,34088551882774),(972,1153061709319864540),(973,9408852906269715611798),(974,69827377725500),(975,972894631594893445),(976,1153060609405583580),(977,60480052568134),(980,192970331111500),(981,12953329760),(982,1148557009375428796),(983,1148557007965921461),(984,77077323035185857238147232),(985,1148557008704381135),(986,76776124638478873618284631),(987,15100813376),(988,454910297179234340),(989,8597047484457519939624),(991,4295409704),(992,69827377872990),(993,53332622835745),(994,968384434159108228),(995,1139527817807634633),(996,981896882443313287),(997,4685981958111746515017),(998,69827377872958),(1000,1148557008569901247),(1002,1148557008301686972),(1003,387322213545590788),(1004,1581096),(1005,524328),(1006,990910679573176521),(1007,9445818456959310438560),(1009,3320765255823988736044),(1010,77077839584549018143350918),(1011,9445872513898734166197),(1012,14765711573),(1013,250093509938992619872183500836),(1014,1736791),(1015,8560262140434176327816),(1016,9445872508950931939516),(1017,810736450055700532),(1018,963858837386477632),(1019,56631627382820),(1020,69825498669118),(1021,1139534415481462938),(1022,572019281996005438),(1023,981903480318476494),(1024,572019281996038214),(1025,572019281996062790),(1027,14429642884),(1028,1040445326731427912),(1029,68727664771125),(1030,68727664812085),(1031,9076816019291618558130),(1032,88515048603696),(1033,9372085527155850346583),(1034,571992890495352870),(1035,201766424133708),(1036,33854018585810625662386222),(1037,311980235037594166445973274646),(1038,38387195238940657437827113),(1039,9445881522749001547998),(1040,222852783929084819268595425286),(1041,30225285519868054475153412),(1042,76171182117838041390874820),(1043,139100905971886),(1044,117112082825309),(1045,68727664771137),(1046,32989040255012),(1048,4612194984565687156772),(1049,572010484829143110),(1050,9335097462319832735945),(1051,34088551882790),(1052,463926290647785513),(1053,454892702644117542),(1054,69827377856604),(1055,9335160511064878760114),(1056,8412616123095850721344),(1057,8855464076159572877366),(1058,9445818464106941382829),(1059,77078319244940828349309135),(1060,140204578291884),(1061,562985691106377760),(1062,563017031214440493),(1063,633898146676441610717317570592),(1064,38388007008284184792236081),(1066,454914145604223049),(1067,9408979023553701355741),(1068,130300517498972),(1069,77380144799410672119685280),(1070,38085258954455229361668140),(1071,563017029335531597),(1072,508960089106333704),(1074,508960089106333764),(1075,495452588020785190),(1077,68725651431484),(1078,563003285440069692),(1079,1085491219885859022),(1080,69825297104947),(1081,122602056810528),(1083,30240126844950),(1084,7969952822018387345440),(1085,8560320698775009263749),(1086,563017031214735452),(1087,68725651243059),(1089,122060220833975),(1090,563017031214342189),(1091,1134986275296976928),(1092,67626274054214),(1093,9445746397715198877729),(1094,120960776314949),(1096,118761685950660),(1097,88515048620092),(1098,454896551404675113),(1099,9445818464106941358256),(1100,495452589698629654),(1101,572024230469492830),(1102,74357239914028594649227462),(1103,1040455223679312073),(1104,60480052568102),(1105,38387490413869084560539692),(1107,67627347927110),(1108,68726725025851),(1109,77380144799411771631329440),(1110,77380144799408473029337248),(1111,563017031214735420),(1112,563012082606833700),(1113,132506252427473),(1114,9335137994715808047305),(1116,463926292795432998),(1117,131398552535110),(1118,56630687752199),(1119,121504558719036),(1120,9076811516241478590614),(1121,9445872513900143747260),(1122,463918595878494230),(1123,9076843046387410083975),(1124,9408884439714182512806),(1125,360328106927792145),(1126,495452589698654246),(1127,70126220906302428157116551),(1128,117659959222405),(1129,572019282331623472),(1130,1139531116745236676),(1131,56631627399206),(1132,1139540462862303355),(1133,9408947495607329104049),(1134,8855391997672062066729),(1135,72846304040972138493558920),(1136,77380144857966263838302384),(1137,139101174472878),(1138,9076870068535266418886),(1139,1135007166018068534),(1140,77380661402831873436532908),(1141,1135033556780195901),(1142,1130533264211607716),(1143,77380587570812985120686244),(1145,436889300593090577),(1146,14647106647829904506884),(1147,1764713253186938012756388855562244),(1148,8855473082259450224692),(1149,9408924968811891458255),(1151,990910679572594820),(1152,454896551270432809),(1153,138003810582741),(1154,4612194980714644938793),(1155,103908211294240),(1156,563009333827960868),(1157,3136320334185749331972),(1158,508960089106317320),(1159,508960089911697440),(1162,1837530776884428881),(1163,572007736318550042),(1165,495452590638030889),(1166,508942496047636512),(1168,25994192765705135744663556),(1169,37480722248671019093557292),(1170,9445881522749001294014),(1171,463901001746030614),(1172,69825498669088),(1173,77078356084381930942480577),(1175,9445881522747390746814),(1177,35737148137504),(1178,463924642386993193),(1180,9445881522749269713084),(1181,9408812373322977894601),(1182,69822679752751),(1183,8560320698774204096645),(1184,348491518001453017123957158012405892513845),(1185,9408979023552426025150),(1186,1085498917339742412),(1187,563012082607079492),(1188,4648867771589467684908),(1189,4648867771589669011500),(1190,77380587593330981445533873),(1191,68725651243067),(1192,8389361723),(1193,247606143699950350403966746630),(1194,9408965508355497582782),(1195,69827176046639),(1196,141304224292976),(1198,532369229695794860247216554038),(1199,9076883578784056991945),(1200,37480832969667857997201452),(1201,37480832969667858198544433),(1202,37480832969667857997201457),(1203,1040453574143418569),(1205,981902929958609095),(1206,1819489987276906528),(1207,9076798001594171465878),(1208,9408979023553701462238),(1209,25994783138088232987705348),(1211,9408979020803647135934),(1212,160951247718107404027761311748),(1213,4685936903971114770473),(1214,247725470584791078),(1215,68725651152941),(1216,68726255427661),(1217,68725651284027),(1218,56631425687559),(1219,9445872508951267549390),(1220,59380540940324),(1221,1067478469435760772),(1222,105007051849766),(1223,77380661380308928101482672),(1224,59380540940356),(1225,34155733464316877956636725),(1226,9408979020803646873781),(1227,55531578957860),(1228,53330676514864),(1229,42540427933785061643122802844414517289),(1233,418874352394715142),(1234,9445881516150925017278),(1235,1071983720276877513),(1236,9408924972110828986569),(1237,141304359002224),(1238,103908211408928),(1242,572025876515348512),(1243,563009333827764284),(1244,4612140933121606918180),(1245,631425591586592153365460287678),(1246,1040449725718405270),(1247,90712930852872),(1249,37480722248671019294900268),(1250,972895727079120967),(1251,3221561349),(1252,972895723387936791),(1253,14315123807345938309124),(1254,69826370846779),(1255,1135030266232520901),(1256,9298167939327409692882),(1257,495452590168531017),(1258,9445881522748665594029),(1259,633902378470248625024578281678),(1261,1026877343580725289),(1262,68725651497020),(1263,77078097884011393944461478),(1265,571992889958408224),(1266,1148557009375109293),(1267,77077913371529712034717846),(1268,9408947493957323702462),(1269,77380587633869427754893521),(1270,270245118056177705),(1271,50583642480708),(1272,9408947495606255362220),(1273,463926292258414633),(1274,70126220906306276918108296),(1275,9445872508951535780027),(1276,68725987065921),(1277,68727664812097),(1278,77078245480477032680317118),(1279,436900845800652817),(1280,9076798001593969074199),(1281,118211795820677),(1282,68726725247067),(1283,563012080190726176),(1284,609136625549358428175966994566),(1285,8560262142083443769477),(1286,633902378359595187678180262094),(1287,9408979023553500029150),(1288,67103352950434537419497510),(1289,9445881522748665798861),(1290,436892599463739424),(1291,463906499438460975),(1292,463901001544548359),(1293,56631426162767),(1294,14462814868921438027822),(1295,1148538315999994054),(1296,563017030878896181),(1297,1076486768202145926),(1298,1013431426489106636),(1299,123709890928846),(1300,33853944789819433645621292),(1301,110510717608068),(1303,9335178533710866424028),(1304,122601385640006),(1305,1139534415280120004),(1307,1148550411634352305),(1308,9076798002144061571255),(1310,328789163828887559),(1311,508960090515644448),(1312,4990042280206309504225034221305990),(1313,1148550411231879313),(1315,9076770979996407218326),(1317,572019280922157135),(1318,990910679573217349),(1319,1031445275377049801),(1321,563000535318634528),(1322,123709823819986),(1323,9408965508355497320620),(1324,9408884439714182586569),(1325,9445881521099398504670),(1326,1085491219885859020),(1327,9445881514501254799550),(1328,9445881516150522241214),(1329,8523368657784919343254),(1330,1031443076219551945),(1331,1148557009375518910),(1332,77379554490087314904318097),(1333,9076770979996205965462),(1334,118761551708365),(1335,9408879927867479834831),(1336,292768063391268881),(1337,572025878461554743),(1338,1013428677710028996),(1339,9076798002144061571207),(1340,9076770979996205637767),(1341,4686035998007800373303),(1342,1139528917520589001),(1343,1153060607929000124),(1344,1130525566757953671),(1345,9335065933273747882177),(1346,125908377215123),(1347,572025879736934462),(1348,77380144848956864553558185),(1349,125908847075529),(1350,35738154827793),(1351,77380144857966262831538351),(1352,9335178524913699397813),(1353,571992890830938160),(1355,9445872495206566863053),(1356,7969930299079227113605),(1357,8781695141207319584934),(1358,571992890495377430),(1359,508967235931873297),(1360,9076798003793396162695),(1361,508967236401635369),(1362,562985691106394148),(1363,77380661434356521475252437),(1364,1049465172316979241),(1365,53330676531260),(1366,65289927291497307614773383),(1367,4990042282019735149658621567631494),(1368,56628540219439),(1369,83016819294246),(1370,9076798003793396162710),(1372,9408979023553701093565),(1373,1148557009375502556),(1374,9335065929974743187652),(1375,1148557009039925461),(1376,292763115588943889),(1377,1144037465621381325),(1378,8302025743848535490655),(1379,3689691127350883926025),(1380,77380144830928721678827695),(1381,562985691710398496),(1382,255035295166724126634533765124),(1383,9408911461862038323398),(1384,589329584920792348176835461254),(1385,38386715538020300621275180),(1386,1153060608667255003),(1387,9445872513898734149806),(1388,69827377766453),(1389,563017029805056045),(1390,69825095983126),(1391,563000534513369133),(1392,391858251249369095),(1394,563012082607030308),(1395,117112082866309),(1397,139103322169557),(1398,125908511531209),(1401,9335178463332792803345),(1402,490936345016475718),(1403,864791188107345973),(1405,631423777755100336306609701014),(1406,70126220505421030774784055),(1407,38085295888482371839295534),(1409,1031445275242807497),(1410,135804451725508),(1411,954878033323925636),(1412,9445746396616225054880),(1413,77380144799410671918325920),(1414,995412079304810661),(1416,1139536614907355337),(1417,495452590436966473),(1418,495452590638293065),(1419,66498778815166203975770182),(1420,53331481927712),(1421,139103322218702),(1422,77380144799411771899814089),(1423,139103053717710),(1424,4649011904371877331020),(1425,121502545084448),(1426,508962288800735305),(1427,1139537714083274878),(1428,47832447107091),(1429,13503584176538181550119),(1430,1157564208629399648),(1431,139652338819167),(1432,9445696852070775922783),(1434,9408852905719624155286),(1435,62127776063527),(1436,307043285955912527111399260236),(1437,10256777048639016419346),(1439,69826371084375),(1440,51682885427219),(1441,38386900045993434027507756),(1442,123709689569425),(1443,77380587633869427217891501),(1444,53332622811168),(1445,1008928926910300366),(1446,1080990362929848399),(1447,1144037465621504206),(1448,508967237542551600),(1450,436896997912944708),(1452,495452587550908438),(1453,9445746396616157954241),(1454,572024230469533775),(1455,454899300049502253),(1456,1783478785128718412),(1457,222105711386670),(1459,72543851193610550935871685),(1460,120960574890117),(1461,119860794851527),(1462,454892702644117512),(1463,9076870068535266394247),(1464,30830929165428868883472390),(1465,3800484190580187258921),(1466,463904850171043881),(1467,463901001410486280),(1468,8855193839287182786592),(1469,1031444175731146949),(1472,9445746396616023728321),(1473,1139543211977121985),(1474,4685936913316963606569),(1477,1842007985816510510),(1478,8560257638483816398993),(1479,3173087706696638316548),(1480,161082346160172),(1481,68726725238869),(1482,887268506998317097),(1483,1004372540053184550),(1484,38085295888475773427105836),(1485,69827377856572),(1486,77380661420846272550281435),(1487,9445872508950931742894),(1489,454917444138770437),(1490,3726683708984293662752),(1491,69826370871355),(1492,4686036006805369921598),(1493,143617668984422448746939432964),(1494,508942496182009897),(1495,860249655597301801),(1496,68726725271643),(1497,68726724976693),(1499,27203708975711765798461486),(1500,508967236401504301),(1501,1819524072808636460),(1502,105007723020320),(1503,563017031214809165),(1504,572019281995808830),(1505,67627347927078),(1506,572019281996005414),(1507,53332488618049),(1508,14647106637931078631428),(1509,56631426015279),(1510,2398355985748178935849),(1511,436884902143926289),(1512,4362584112),(1514,62128782958640),(1517,14499388562457818710020),(1518,9408979023552627589310),(1520,572025878461669447),(1524,563017030409134125),(1527,2089311044680134223620899460161575),(1533,633901772974222062692798636192),(1535,15100813328),(1540,29688357502980),(1543,1148550411634647238),(1544,3763586205431351590988),(1549,1581108),(1552,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc0268003013d 0x2d8c0bd813b027e 0xa1c33c86270c56 0xe041bc8915123a) (w 0x85c36c81a306f6 0x38434e82270c1a 0x9e423b80050002 0x113c22986c50052)) (q (w 0x115412f402981ae 0xa436a404d81c2 0x1ff40bd80688053 0x14c00e4069978a) (w 0x1b0a00ec00d0756 0x1ada027c73d009e 0x734034405380c6 0x120c1b9865b0cc2))) (q (q (w 0x2dc2031c481083e 0x1a61ec83db005e 0x1bec0b481fb0e19 0xeac5818201147e) (w 0x17ec027806300d2 0x28fc1c0837300a6 0x106420f836d0db2 0xa9a027c4810906)) (q (w 0xdec43082fb008e 0x14e40a2892280a7 0x1a6c02982c90816 0x2ce432786590cce) (w 0x394306405386f6 0x13e027847702ae 0x13a031c4dd0621 0x1401486c5042a)))) (q (q (q (w 0x4ac5a4404f88ee 0x13e23b8005009e 0x13ca034c37b0f85 0x3b425c84bb0932) (w 0x15940a0829309ee 0xbc40d280491196 0x13c0348958813f 0x17ec5978477000a)) (q (w 0x1b2c23b800507a6 0xeac52682fc80d3 0xf3206bc7730592 0x3961ff82af0756) (w 0x11f41b6806d0d5d 0xf641608a8b0832 0x1b3415783ff01ca 0x13c06f802900d2))) (q (q (w 0x11dc00283d30176 0x1a62c884b8809f 0x1b62027c04f0d95 0x1b651f80291576) (w 0x1b4362804d0db9 0x1b62026cb19009e 0x16f455d86c500a6 0x2c64014849d0002)) (q (w 0x134227845308aa 0x1361e9804d165e 0x12041bd89ab165d 0xf4c0268419090a) (w 0x1202026c477000a 0x5b2029c44f083e 0x134366406d9246 0x2ee515830a809b))))) (q (q (q (q (w 0xdb45b4801d1605 0xabc24084830832 0x1200eca8507fe 0x183206fc4771356) (w 0x3961ff8279116a 0xa1c11b806d16c5 0x1b140d1891d0cf2 0x114c07280df041e)) (q (w 0x16f4029804d003a 0xa424e8477000a 0x1dfc3b9401d809e 0x74070804e8053) (w 0x9e405c8940803b 0x72026c6dd0c0a 0x2c14201404f840a 0x1e64355831b0672))) (q (q (w 0xf4c2d986a90efa 0x5dc0aa897880db 0x75c1448285002e 0x1b1a05cc2330382) (w 0x38436540df8406 0x1b2a095c04f01cb 0xc405c404f809e 0xc60278b410382)) (q (w 0x19e40f084a316c5 0x55e06f801c8173 0x4ac00e849f0062 0x5a63028a888063) (w 0xffc03284eb0621 0x2c8c140416d855e 0x5a42b5836d06b6 0x143c27486050376)))) (q (q (q (w 0x1c640fb870482d3 0x83e0518bc883ef 0x125408f8ba515fd 0x13208fc8b9162a) (w 0x17ec0364215964e 0x85423b83d3165e 0x15c2036c03108aa 0x6ec02684e3128a)) (q (w 0xdec3b886d9003a 0x10fc223848506da 0x11542de806d0832 0x13603b86cb0062) (w 0x17dc52d811f0dad 0xf4c59786d50b66 0x113c2298455089a 0x1b62036c0310aaa))) (q (q (w 0x136036804d1326 0x7ac12b82530249 0x5f450e406d8f2e 0x47e58a88b90cb2) (w 0x13600e804d01bd 0x230c20c82230ae5 0x143c2d98abb0bee 0x5a43658b2f024b)) (q (w 0xc400e83d309d2 0x1c1c2f84169809a 0x17ec3e8837b1632 0x12742de86cb0db2) (w 0xbec00a82a6842b 0x2cac0f5421785fe 0x2ce410b83d70592 0x2d8432c86690d36)))))) (q (q (q (q (q (w 0xdec227845308aa 0x126426f88c8844f 0x113410a42378222 0xf4c597844f08a6) (w 0x7ac11b86d6842b 0xbec16083d70592 0x89c1bd84850652 0x192211bc49d0db2)) (q (w 0x14e43cb869b04a6 0x65c0cf83d70592 0xca42af856505f6 0x114c22a8227065e) (w 0x16f411b41978382 0x1340e081690002 0x1212113c01d0062 0x89c3b7837b032e))) (q (q (w 0x42de8169042a 0x13424e803108aa 0x72026c01d01be 0x492026c04d093e) (w 0x19a45b0412589d2 0x4ac0264169842e 0x18541da8158809b 0xbfc00a804b0c4a)) (q (w 0x5616488bd05f6 0x20d2025c58b09b1 0x2ef4598412b8b22 0x17dc3d683cb0446) (w 0x19e40f0415987a6 0x1b640cbc233085e 0x114c242841902b2 0x1b341ff804f089e)))) (q (q (q (w 0x1a920acc031009a 0x125414984a712c6 0x296c27686d70622 0x11342de85550bee) (w 0xffc2d9844f08a6 0x13401886cd00ca 0x78210ac36d003a 0x1b641bc86790466)) (q (w 0x114c36a8159042a 0x566018804f089e 0xdb436c81970909 0x1b340ac816d024a) (w 0xc42278453003a 0x13c070804f009a 0xc41e98b2f02ae 0x1f1a00ec01d093e))) (q (q (w 0xc341ab831f0256 0xffc032816d11aa 0x16c43934031855e 0x2cc5c187f30dc6) (w 0x2e0c365404d8192 0x740648087009f 0x1d5441c86fe824b 0x4ae3ab86eb0e26)) (q (w 0x1c0c3808b730df5 0x4ac0f786df0dee 0x25ec596412b803a 0x1bac38987350592) (w 0x55e00e8757000a 0x151453f80db109d 0x180c4c380b3071e 0x110c3018b9f02ae))))) (q (q (q (q (w 0x4ae092812b02ae 0x74064804d010d 0x16d4564847482af 0x1b2c3f387af0362) (w 0x110c58e8157173e 0x741e980c9010e 0x2e1459640878256 0x1d5c00286eb0e26)) (q (w 0xb6c23a4157803a 0x1a4433283b9061e 0x2c741d083fb14aa 0x21c0ab86030886) (w 0x322043c3d30256 0x1600e800502ae 0x2042e5412b809e 0x36c53f82230d92))) (q (q (w 0x110c58581578c06 0x180c04384f10256 0x240c5174087800a 0x1422180870a1e) (w 0x21e00e86d2800b 0x1af2095c50f0f29 0x56630186b30b62 0xa240cbc22314fd)) (q (w 0x180c36281590342 0x4ac05980e901b6 0x21c301844307fa 0x1600281f9024a) (w 0xf4c092c7810d15 0x1f2c109872e8257 0x56639587270df2 0x5620f0c7cb0da9)))) (q (q (q (w 0x1c7a095c4430256 0x4ae1e9812b024a 0xf4c09581250e51 0x4ae3628087000a) (w 0x1dcc14983ab1579 0x122c1b6844d05f6 0x110c07583fd0922 0xa8449541598592)) (q (w 0xc7c27b8ad483df 0x12441b68a970abe 0x149c0758b8107fa 0x110c0ac873d0e72) (w 0x146c2a541ef83de 0x89e2218215957e 0x4ac36b81ef0d95 0x1b2a095c087000a))) (q (q (w 0x4ae043812b0c0e 0x21c22189031521 0x1ab2095c6cb0256 0x7be043800507fa) (w 0x1f544cd82231021 0x1e211bc1a30b66 0x2c24248899b152e 0x1c2436080798886)) (q (w 0x54c4e1425f87fa 0x234c5518b3f04c3 0x97c2938355018a 0xff436c81a3046e) (w 0x1b1424e84430b7a 0x2cfc22d826084bf 0x29406288d31546 0xff411b873d0a4e))))))) (q (q (q (q (q (q (w 0x97c37287390346 0x7bc24e84430b7a 0x29600280870256 0x1dbc5c281f90e31) (w 0x204403c40c5844e 0x68c1fe8a7f0446 0x7bc05286c5018a 0x1e60958087000a)) (q (w 0x1bc437688030de9 0x259406a8960814b 0xa5c5a684590bba 0x1dec58a82d11312) (w 0x1c143b0876f01ea 0x1dec1498a32818b 0x7843b2870907fa 0xb2405285bd018a))) (q (q (w 0x1403c85f90256 0x149c5d340c5810e 0x20ec07a821d02ce 0x1bec39b873d0346) (w 0x1406286e50e72 0x21c03c85f90256 0x1d945b9824a818b 0x17e416480a5018a)) (q (w 0x356002808700f2 0x2e143e581f90e29 0xb2405286d901aa 0x1e42fc812b000a) (w 0x2fba052c0c5010e 0x200c2638b3f174e 0x149c0d984fd09f6 0x1ce439b873d092a)))) (q (q (q (w 0x4ac00280a50dca 0x29604380790bf2 0x234c2b183270cb1 0x1914091819f0c86) (w 0x1e2c12a825b04b2 0x132c59f8575005a 0xd542938b131132 0x31616486f10dea)) (q (w 0xdb40748ac50ee5 0x2c4c55186c30af6 0x164455e40d5953e 0xbec27b82930966) (w 0x261441041678c76 0x35c2bd83b3076a 0x122422687730f0e 0xddc1bf86c301d2))) (q (q (w 0x354294816706da 0x1dbc164844307fa 0x18cc04280a681ab 0x2a8c193811d062e) (w 0x234c44c84cb167e 0x1b640d183550a4e 0xb2406280d5170a 0x1d40a040a78bf2)) (q (w 0x58c0b083850512 0x292c32c89230d0a 0x2cfc4698aa3064e 0x1ce439e85270346) (w 0x29424e80a70dca 0x742de80790bf2 0x4ac043800509e6 0x17e455340758dae))))) (q (q (q (q (w 0x296303812480f3 0xe2415487c9061d 0x295447f8a330772 0x21c1fd844316d2) (w 0x2c4400284ef00ea 0x21a002c075010e 0x2943654075809e 0x1d603a808707a6)) (q (w 0xa42ed83d50b01 0x2312053c495162a 0x156c00a40c584de 0xf5c3c840d5834e) (w 0xecc5928b2081af 0x4760f28787118a 0x193430e820f1431 0x261a092c253024e))) (q (q (w 0x9e412c812b8436 0x65c14241678c06 0x2cc06d860302ce 0x87408e88b882cf) (w 0x47612c876f0e7a 0x2c5411980d50505 0x1ff206ac76f0e7a 0x29c39c880307ae)) (q (w 0x7408e81e901aa 0x2840ba40a78382 0x4b405386dd153a 0x1c22053c1670266) (w 0x35c3fe40d58406 0x96436e40d79006 0x1c1447c80d6823b 0x29c08e80d50406)))) (q (q (q (w 0x1d4002816700f2 0xf5c26240a7810e 0x29c36a40d78aea 0x476301812a814f) (w 0x29e053849f0009 0xc7a095c0790db9 0x19ea0b3c38b072e 0xc2081c4430206)) (q (w 0x17e410a403189d6 0x21c36e81758886 0x7942654197814e 0x40a0d9c5271132) (w 0x6cc36c40c98192 0x32401886cd0592 0x65c00e8005014e 0x181c0ac41b3810e))) (q (q (w 0x4cc0d987be82b3 0x56439c41b3800a 0x2c4c36641598e56 0x56429385e10aea) (w 0x1405380c90062 0x65c04381b3003a 0x40e30181028193 0x2d0c17d82990c39)) (q (w 0x1134244836d039e 0x70450b82c90052 0x8c412c84a1117a 0x1e2c06b87fc82b3) (w 0x8940ac87390a4e 0x22f4250812d0396 0x35e12c8a9d0382 0x19141b6819f0ac5)))))) (q (q (q (q (q (w 0x132c226802d0912 0x1c6429381651132 0x7f4164825b04aa 0x56636683fd0266) (w 0x12241b6888d05f5 0x110c1648029089a 0x4b40ac86cd07fa 0xff4221813301ae)) (q (w 0x3240cb849d0062 0x1405380870206 0x196428188d28053 0x48c3228643033e) (w 0xd5444c84cb005a 0x9542938b3f0592 0x171c58940d784b6 0x96436c81238a4e))) (q (q (w 0x56610186fa825b 0x4b40fb80d70245 0x3240ba80d502b2 0x40c01481330062) (w 0x1600280a7010e 0x67c118862911a5 0x1600286d68053 0xbaa018c11d00f1)) (q (w 0x29e26784d10076 0x1be400f80d90425 0x13405286e30e4e 0x14221801d07a6) (w 0x61420b404d810e 0x110c3ea85f90bb2 0x32600280870f66 0x124406d80e916f1)))) (q (q (q (w 0x1f5411180c913d6 0x743da85b30bf2 0x21c00283fd0886 0x7a026c04d04f2) (w 0x13c05286f900f2 0x21c002801d07a6 0x21c2ec8030803f 0x9e4002801d1026)) (q (w 0x2ca00fc01f009a 0x21c00f81f902ae 0x21c095803180ea 0x88c4498488809b) (w 0xc7c0ed8b6706be 0x1c15b80231412 0x16442c9858707fa 0x96427a8a550772))) (q (q (w 0x113426983d8809f 0x96414280db0912 0xaf42ea83310446 0x14026804f1316) (w 0x16341fe8a3303f2 0x7c2218a550756 0xc427a8075010e 0xc600f81f90d92)) (q (w 0x2c744af866508e9 0x1361fe84430c06 0x13e2ea816b03b5 0x13c34881c5104d) (w 0xee401882a9009a 0x161c2c685930b22 0xf4c1fe8a551466 0x21c00f8443000a))))) (q (q (q (q (w 0x13611188928063 0x7e0188203003d 0xc62ea84b103b5 0x1ed2027c2b90971) (w 0x7c002801d02ea 0x341738826803b 0xee415c8b7b0062 0x161c2c685930776)) (q (w 0x12641fe8a551466 0x43402740318886 0x21c018801c809f 0x27fa002c005003e) (w 0xfd41f1401d81c6 0x10a42e2401f88d2 0xedc1f783e28063 0x1e629e88e480eb))) (q (q (w 0x4ea043ca0b0019 0x44c5d540a58026 0x185c212867c8193 0x1d8c349873a81ab) (w 0x142206bc75b0e8e 0x15ec1ec40d98656 0x1582071ca1b068a 0xec097410389f2)) (q (w 0x275a08ec4d1099e 0x87c06041238bf2 0x4ae2e9808b8116 0x93a096c9070ba5) (w 0x2d1c10f84b703b2 0xc0c18385d313d6 0x4ac1f383e50b0a 0x16d418d83bd0ff6)))) (q (q (q (w 0x55e21e84870742 0x55c3a881a70259 0x122c06d85b504f2 0x10f424383a10002) (w 0x2a0c0ab87f4825b 0x56621e848b08ee 0x5620b2c0010da1 0x55a096c001025a)) (q (w 0xe8c09686bb1506 0x4b6000843d090e 0x3041f2800b05d9 0x2e2e9821f0116) (w 0x2c2ce812b1569 0xc7409681650ff6 0x1b3a005c43d0b6a 0x1b3a005c00b0f1e))) (q (q (w 0x374560408b800a 0x22e000808a8183 0x1782095caeb0da1 0x15ba096c5271786) (w 0x119c318415786c2 0x164426c415987ea 0x283a0b5c59d07c6 0x249c36b41758b32)) (q (w 0x6942b141858d8a 0x1b8435a87190a4e 0x6160c2871d0e2e 0x1b7c38281af0e05) (w 0x22b40c286f70e12 0x2841b681fb1636 0x181c2478b6b07ca 0xfdc222843d01d6)))))))) (q (q (q (q (q (q (q (w 0xd6c4ea8550830b 0x5d43be82710516 0x123c0c28607125e 0x6161fb80eb0c0e) (w 0x6160c284671635 0x1b8435a80ad0e31 0x21dc36340ad8e1a 0x2840b58111015a)) (q (w 0xb8c24783e506b6 0x61458d88ad08ce 0xfdc07581fb0c0e 0x1d044df88ee815b) (w 0xcc402488dd16da 0x1ae437e839b066a 0x2d6c398831f0dce 0xfdc24584631612))) (q (q (w 0x26c0c2c60701d6 0xe74056c0ad0d8e 0x118c5848b5b063e 0x181c07583f70916) (w 0xe4458d41978786 0x123c233831e833f 0x111430383f701d6 0x67c05641a5887a)) (q (w 0x65c0d281970786 0x119c53480ac832f 0x3ac30384431636 0x2a5c1d440ad87ee) (w 0x118c22f81850166 0x2b45ad848b1612 0xfdc0758607032e 0x2a056c2050402)))) (q (q (q (w 0xfdc5fd800b88c6 0x181c07580ad02b2 0x7e2cc801e815b 0x2ce11d82431295) (w 0xf941f4841508e5 0x151c1718ace82b3 0x140427c8952830b 0x294c4c1864c832f)) (q (w 0x16642348bdc833f 0x17542d9860c834b 0xec0af41a78bae 0x8fc4f641af981e) (w 0x71620e83168367 0x1c440e5c0010e1d 0x7860008722839f 0x143204fc37f013d))) (q (q (w 0x1a320f7c6530d32 0x25442e281f78b4e 0x16a40fb42018862 0xecc22c877283ef) (w 0x4002873e8407 0x84e2378774840b 0x10341fc8a79010d 0x192210ac2dd0b3a)) (q (w 0x242c10dc671062a 0x56c09d421d85a6 0x192210fc0f11312 0x261434d81eb038e) (w 0x876000821d0a6e 0x79c015808912e5 0x2ac45e58b7703da 0x8d414142258236))))) (q (q (q (q (w 0x8de2878512844f 0xc92125c3f7091d 0x1ea422e424f8652 0x5d6234817484bf) (w 0x40a130c2590f21 0x10642e441038346 0x9a614984a507a2 0x230a137c0e10101)) (q (w 0x97a13ac5b30bee 0x195c0d442818a62 0x1804234824a8353 0xa2e12e89cc8497) (w 0x230214bc41d1409 0x10ec24542a188d2 0x214454942a388c6 0x45215ec5a504b2))) (q (q (w 0x3ee442823f01f6 0x2a1c5df817b1685 0x192c3f142c58996 0x10e4212822f0486) (w 0xecc5d883d885a3 0xdec227847c85ab 0xbce07587b085cf 0x1f02181c57707b9)) (q (w 0x22ba183cbd50a5a 0x169441e8b5d05a2 0x21fc48042d189f2 0xc3e3dc83c68613) (w 0xc561ba842d0909 0xf4203cc2e300f1 0x68c09d40238046 0x89e0d182268637)))) (q (q (q (w 0x2dea192c1c11549 0xe641f4841106be 0x2272198c59d076e 0x8a19ac59d05c6) (w 0x5f45cc4023944e 0xcde24a84c90f46 0xc7a19cc44110b5 0xd2e45683390546)) (q (w 0xd460b1815b0511 0xf321b3c2510f2d 0x14042e443698776 0xd141c343798486) (w 0x7a21bfc4850902 0x3544ee43839036 0x2acc05e43858cfa 0xa9a1c3c03f026e))) (q (q (w 0x8ec54643238646 0xe362318ab48717 0x1c02e806305dd 0x20611d808080c7) (w 0x12121c8c5fd131d 0xfa21c9c42909ae 0xad453a439d8156 0xe8645f848c856b)) (q (w 0x3221a5c3ef0695 0x6742b243a3838e 0x896112821c833b 0x6c60d888e31299) (w 0x104c198808d0b29 0x16741db83cb079a 0x167403c43318932 0x26004833080f3)))))) (q (q (q (q (q (w 0xcc650f8aa105d9 0xf8a1ddc0e11359 0x28e21e7c3b707e6 0x6bc17543d98b42) (w 0x17fc52d43db981e 0xd5c3c6878287d3 0x9642f0440386b6 0x103e24a89468817)) (q (w 0x2862208c37b178d 0x18140d84413930a 0x16643e889248363 0x106443944158bf6) (w 0x13740c584d4882f 0x154c2ce82dd0932 0x11a4091418b8a9e 0x106e02e8a2a8247))) (q (q (w 0x25c220fc3191585 0x1504237842f8b32 0x110e00b80fe887b 0x27c203cc4db00f1) (w 0xba4531445d8b32 0x117e2ce83e685d3 0xce2238c441063d 0x16e450644758c12)) (q (w 0x121e2ff89a488ff 0x207a24fc5f71425 0x16cc2f78ad7031a 0x4b2253c5f7031b) (w 0xcec15d412d84b2 0x104c0cb40218042 0x2442e285c90aea 0x38a0cbc2410382)))) (q (q (q (w 0x15e40d940e38686 0x35c3b642bb909a 0xbac1af89fc81af 0xcee1e0880e85d7) (w 0x1b421e0c23b0e41 0xef441f44a98fda 0x12b634c80d8877b 0x15641a784051031)) (q (w 0xa0c2f185e102f2 0x1e742d28a21065e 0x8d44db44af846a 0xe2e0d0838a896f) (w 0xe5e15483970621 0x17240bb83270fc5 0x294c4c18289050a 0xbe458682368977))) (q (q (w 0x15e440a44c38a1e 0x18dc1978816898f 0x10142d2879d0b86 0x1ddc1a785a50b8a) (w 0x1664150432f8f9a 0x15d445d85f48543 0xa6433a44d38b46 0x1944127861d107a)) (q (w 0x170a14cc5331146 0x56e11c828302b6 0xf540e384c1092d 0x128406284590532) (w 0x31645e82c90eee 0x2d043b983b30531 0x22f4062825d0bba 0xc9c57a40c58592))))) (q (q (q (q (w 0x1ea12ec24f107a 0x3ac125407b829e 0x92e1df839c829f 0xc3a14cc46f0805) (w 0x4cc04f430f8536 0x13440c1811c813f 0x16e45ce411d8ada 0xf5636e839d8bfa)) (q (w 0x162c424818309a1 0xe3c1b541838b2e 0x100e608858086d7 0x125e2d384050b89) (w 0x1c82213c375084d 0x25f409d41e183c2 0x155c1a3859e8983 0x1f0423e88a302fe))) (q (q (w 0x11a453b44eb8eee 0x2c1c08e44ef8b32 0x1674267810d020a 0x136c17c85130932) (w 0x47606e8a70820b 0x13c600080050e85 0xd245f044f38e9e 0x13f6068879c8693)) (q (w 0x140e1a383450f81 0x142e37980050dcd 0x14360bd817f0995 0xc8e17f832305f9) (w 0x123a28dc299091d 0x4b2245c48b0666 0x46c3c2412d8236 0x49650b8124891f)))) (q (q (q (w 0x263a28ec5ad1059 0xb745c6451f8bfe 0xee421d8a548a53 0x25ec1608a108a6b) (w 0x2ac1df879a8a73 0x202418f43bf87ee 0x1204063879c8a8b 0x31e22a841d122e)) (q (w 0xf422a5c8070731 0x194c25642b7856e 0x120e1b78482895b 0x1a6418b85091725) (w 0xeac51885f48a9b 0x1a9c18f454f8b1a 0x154e29d839d0bfa 0x12122acc0e3062d))) (q (q (w 0x12ee218823b0976 0x129e253843d163d 0x17022aec4390b91 0x159e216847d064e) (w 0x15ec0f58a010991 0x186a2b4c57f0756 0x64152456b84ae 0x194c334891513de)) (q (w 0x243c2428a07033e 0x14040ce419f8946 0xa96288856c833b 0xdce1b9845308f9) (w 0x14e22b9c0e10975 0x11fa29cc2590236 0x44c260447f863a 0x15ee23588aa8983))))))) (q (q (q (q (q (q (w 0x160621d846505e5 0x96408d84c70bc1 0x166e00286da898f 0x42624c84db0211) (w 0x17ba151c3ef0545 0x81a2d6c5970b72 0x226a030c0bd00c2 0x13e434145af8cfe)) (q (w 0xade22082b68b63 0xe8a174c0af05d1 0x11b423f43a38392 0x1400087448b6b) (w 0x171e116894e8b6f 0x1a5a2e5c4190611 0x2e541e8432b8656 0x17d22dfc4190b7e))) (q (q (w 0xb7405d404b8096 0x48205dc3f9081a 0x7043cb81eb02f6 0x100422087dc8243) (w 0x17461a284848803 0xc2a0fac1f50d8d 0x148a019c03b0066 0xb74505403b867a)) (q (w 0x9045cd452389c2 0x175600087488ba7 0x159c27545db8ea6 0x90c11780c7107a) (w 0x31e21885a50f3a 0x16b2102c2050e95 0x16fc484422f88ca 0x8e432944eb81ea)))) (q (q (q (w 0x16fe2e585068acf 0x1f8a2e5c4f91061 0x125c25d44d789ae 0x177621885c88977) (w 0x21722efc4f90d11 0x7b22f0c25904ae 0x297a1d1c1e90746 0x9a42e545e38a8e)) (q (w 0x233a134c4f9136e 0x38414345cb918e 0x1b8c11d86f28bcb 0x183611d87228c0f) (w 0x18962a3846f103d 0x7a41d185010195 0x18ae32789ca8c4f 0x18a611f86290b85))) (q (q (w 0x20611d84fd0101 0x15aa18dc11b0635 0x10fc1e544fd84a6 0x18c65bd83c88ad7) (w 0x11bc3c18361103d 0x141433e46378b32 0x25c570861712a6 0x17242bb85a70122)) (q (w 0x7041208adf0b8a 0x17141a188888a0b 0x21621a1c2410a0a 0x190e2f5856f0b46) (w 0x2a6a1e6c58d0799 0xb5c556464589c2 0x142e000850a85af 0xbe62878b7b05f1))))) (q (q (q (q (w 0x17b62a18a8f0bd9 0xcc2324c4530905 0x1b1a18ec31d08da 0x107424041d183a2) (w 0xade1fe82b68663 0xa2451081550229 0xa6208ac23106a2 0x26f2118c14f0c02)) (q (w 0x7540e94351815e 0x76e0ed86c683a7 0x1b1a0fcc1f90d8d 0x4343634247848e) (w 0x81e0ea8206821b 0x1b1a087c1d5021d 0x209c36341d983b2 0x193e4ae86c68c97))) (q (q (w 0x1b1a32ac9950d8d 0x1cc363465793ca 0x33606686c680e7 0x1b1a32dc93f0d8d) (w 0x414363404f809e 0x1860ea8060820b 0xbfa084c1090d8d 0x27a0eac5030692)) (q (w 0x255c5db409f8aaa 0x2d742b08bb10416 0x2efc3e087cd1736 0x10c428243498b4a) (w 0x114c1a1847c8a0b 0x27d21a1c4310a0a 0xedc318450587ea 0x8a42b3456187de)))) (q (q (q (w 0xb7454c80ba8acf 0x5ac0f885f48177 0xf9452c854709ca 0x16741f185910b1a) (w 0x28f430e41f185ba 0x2e441a646318192 0x24ea1a6c4f90a02 0x2eea280c3b707e2)) (q (w 0x38433c8aab1266 0xedc1fa83ca8cc3 0xc7c05583ea8ccb 0xfae33284410876) (w 0xb941db879f0019 0xc7c1f583f508ce 0xfae332843b0882 0x1f343bb84250501))) (q (q (w 0x10e43ce42818f3a 0x24d2140c23b0502 0x7fa1fac1e70afa 0x2b4c3e646658482) (w 0x16e423685ea8cd7 0x7ec36546718b32 0x146e234851a8ceb 0xec40f584130fad)) (q (w 0x46c1fa43b18afe 0x53c19982f287eb 0x26e418742f388d2 0x139c259467b8536) (w 0xbd2155c2ab0a22 0x5fc41b42f589fa 0x13e4411417f82fa 0x171456f85c90b52)))))) (q (q (q (q (q (w 0x6540bf85628967 0x14462e6852082ff 0x7b401781c90151 0x18bc08d83f5102a) (w 0x173612c864d0b3e 0x18d2317c3ff14c9 0xb4c185867306da 0x21dc22b82c1005e)) (q (w 0x46c0e6828b0996 0x1512017c2f10a4e 0x2a2c18683110666 0x106c017874f09ba) (w 0xbc4374862f0772 0xbe1ff8a85055e 0x2344145c28f040d 0x12e40b78024851f))) (q (q (w 0x295c147410b8216 0x46428e416f875a 0xa3e0e088770982 0x16940cd8adb0589) (w 0x1c5c38d83e10a4e 0xedc1d5828f0e22 0x2f4075844a8337 0x3b436e819b0142)) (q (w 0x10641dc85210972 0x1d4a0cdc5910216 0x141028711005e 0x1b1436c819b0d22) (w 0x16341db816f0582 0x2a2c2c8810b0b0e 0xd841af82db001a 0x139c26e83190616)))) (q (q (q (w 0x106c0b683ff0622 0x5b410382af150a 0x142c11a879c805f 0x66e37486e30dea) (w 0x35c3b4857d1001 0x12e407681ff03ae 0x127400288330a42 0xa40f740d78786)) (q (w 0x15f4469825b064e 0x2eb43ce8aa3174e 0x1c8c29384c50346 0x127406b874f0ea2) (w 0x35e11987228053 0x8cc102c6650e59 0x1429084b901da 0x1b7420c802901ae))) (q (q (w 0xeac17884190336 0x2a2c18c82c109ce 0x342c8810b02de 0x13741b082db06be) (w 0x5b4157830b0622 0x16341db8a850836 0xbc0fd83ff0b0e 0x13c28881da8053)) (q (w 0x2a2c0858029021a 0x164c18c82db001a 0xc44273830b0b22 0xabc542841b07fe) (w 0xc6c473891c8053 0x120422984ba805f 0x13e37486eb0c0e 0x8ec22984970cf1))))) (q (q (q (q (w 0x1c643ac848112da 0x23ac48e40d78ea2 0xbe02780d7005e 0x64c242855b0275) (w 0x1c94395870b0236 0x3b401787bb0e52 0x1b6c25c80db1836 0x1064223833d017a)) (q (w 0x12740fc8a8b0802 0x139c0b6859105e2 0xee418f83210582 0xedc01482ef0072) (w 0xabc185831109ba 0xbe542841b07fe 0x16bc0c98b310e25 0x2d2c2f886dd0a4e))) (q (q (w 0xa2c10386c5051a 0x13e1ff80bd076e 0x1da206bc1fb0409 0x1b6406b804f0cca) (w 0x7ca027c0ed0832 0x9e41198207177a 0x43c0a68551009e 0xcf405e84b901b6)) (q (w 0x164c2c384470882 0xcc03182c109ce 0x13741db82ef0072 0xffc157830b0622) (w 0xa418f802f0836 0x5b42c88a850772 0xbe120871a8053 0x112a014c0291515)))) (q (q (q (w 0x1b4400280338666 0xedc01483891516 0x1652014c62f0772 0x16144f4404f83a2) (w 0x35e2ff86ca80c7 0x17242e28557114d 0x31e22a80c68217 0x27e2087c5fd14c1)) (q (w 0x169c2428573068a 0x20aa0b6c4310b8a 0x136c2a9416f886e 0x7ce1fb83d88337) (w 0x8161a28bb917a9 0xb641b802d0f2d 0x2d8a12dc57915bd 0x21b2145c287127a))) (q (q (w 0x10a411a80d30422 0xa3622287f08423 0x30a147c08b0da1 0x12a2047c08f048a) (w 0x1409540c3815a 0x1942061c0c30257 0x21403642458c62 0x2312001c1c10006)) (q (w 0x1b609281e5076a 0x79612b82530489 0xd4a122c2c90595 0xabe281853108b6) (w 0x12ba162c3c51305 0x15dc14a42db84b2 0x135214ac2590816 0x202a177c4d10fca))))))))) (q (q (q (q (q (q (q (q (w 0x16b423f430d8832 0x1942188c59908ba 0x24c30e895106f2 0xcf6206800c8633) (w 0x1b321a9ca230be9 0xdcc10043ab8052 0x1b121d6c4310b92 0xd74038405180a2)) (q (w 0x5340db807b0106 0x1772038c05701ce 0x162c1f4407b8482 0xc7a041c46f030a) (w 0x15ac4b540e78fde 0x5c20dbc3b714fa 0xfdc11841718372 0xd761a7859e8463))) (q (q (w 0xee62bc88710816 0x3406e80570d5d 0x9ec5d4883c80af 0xdb424683a10832) (w 0x88c0ed427b81b6 0xf1607681da8743 0x180c14643d98276 0xf862d98938851b)) (q (w 0xfa63888005039d 0x21b2198c4970661 0x13b436243a18742 0x106e2cc85b48803) (w 0xb5a220c5970c49 0x166418e42d787f2 0x7c623781f0863b 0x2ea179c3f705e5)))) (q (q (q (w 0x1c03840bb87f2 0xbbe2cb82ee80e3 0x153a188c77d0621 0x169432344458b0e) (w 0xabe16782ae888f 0x16fa167c0f311ed 0x6d4362444b89d6 0x40608086c4836b)) (q (w 0x1b120ddc1bb0d89 0x137c362445589d2 0x11fe27186c488af 0x1b1224bc4e50d89) (w 0x6b4362406b80d6 0x19603286c4835b 0x1b1202dc05b0d89 0x7f4362405580aa))) (q (q (w 0x4a609486c483fb 0x1b12083c1070d89 0x37c362405f80be 0x50e0a186c481bf) (w 0x13d2097c133025d 0x4cc10344af8266 0x1c7c01487208267 0x61c09742078e4e)) (q (w 0xa6c11d886c8973 0x9242bf80be8977 0x5f41dc40bf83ae 0x5f60f481ed038e) (w 0x92614b883d08c1 0x9642058be902f9 0x22c36d417d8b4a 0x1364097847e8117))))) (q (q (q (q (w 0x296c29d858b099e 0x6d40d68150852f 0x34e21480d2835b 0x4ce05e813300c9) (w 0x3f20dac4250d19 0x13e422540fd802e 0xd6c2e580868773 0x269c26e84990316)) (q (w 0x16fa043c2dd0b3a 0x287c073418b846a 0x2c7c1e540e783e2 0x26344aa435b94de) (w 0x64c49a85250afa 0x29e4098444b8236 0x13165208a468263 0x115c24c810710f5))) (q (q (w 0x10645278754820f 0x133e15c88908997 0x29dc1728b1f0f41 0xd9447044dd876e) (w 0x143c0d884dd08e6 0x1ff44e28bc08363 0x21e206808688e7 0x14e226ec2b90be5)) (q (w 0x131226fc11b172e 0xaf419744c5876e 0x19c03842bd84b2 0x3ec5d9894880cf) (w 0x77c036407189f2 0x3ee1ab815680db 0x20ec09e80410355 0x8ac28e80910192)))) (q (q (q (w 0x225407a84c1047a 0x2ae209ec1c1012e 0xccc2f641578b32 0x14541f085cf0c96) (w 0x150c33841df8b66 0x16640ef864b063e 0x26c390422b887a 0x55c55d843f047b)) (q (w 0x8f2199c2750456 0x10f4199831f093e 0x55e13a822b02ae 0x11740dd81010285) (w 0x77a02fc05f0802 0x166424f87210136 0x8ae338831e8203 0x8f62a082990ae1))) (q (q (w 0x2dda14cc11b10cd 0x1ba199c0490342 0xe9c172816b0312 0x119c171836b07ee) (w 0x110458d818c80df 0x4120b5c4690b32 0x2aba0c4c50f03f2 0xb962cc846909de)) (q (w 0xb7e34f82df0019 0x14ec1c888450305 0xea4033831086d7 0x53c179854b063e) (w 0x19e234823107ee 0x1d42f8836105c9 0x53e23483b707de 0x8c61e58a6d1449)))))) (q (q (q (q (q (w 0x1494050878d1669 0xb2c14c81ed0582 0xc7a188c4690236 0xff407583390b02) (w 0x10ec232848c8723 0x147c44b8a5c8753 0x14ec1ce847f0376 0x136401b8b3487c3)) (q (w 0x14ec3c68597052e 0xde2348a5b0b16 0xe6c14bc5190add 0xde01b82e3063e) (w 0x146028805b0019 0x26b202dc1fd0d91 0x13dc0f781a704a6 0xd3c102829b0abe))) (q (q (w 0x101420c8461142a 0x109c51f84a3090a 0x69e070837b0002 0x288c1f141ef8bb2) (w 0x17bc2f8858d1502 0x26c06f42058b32 0x101e2038408880b 0x101c3f1825303c5)) (q (w 0x1b3a203c1c116be 0xa3c36d4405880a 0x52e0a582628813 0x15d450b84130631) (w 0x63204cc0990af2 0x2c6c2eb418d90ae 0x98e2fe843d0a2e 0xc7c0a882210ff5)))) (q (q (q (w 0x10f414682630a86 0x88c36d81a502ea 0x11a42fe818c82eb 0x55c36a418d8b32) (w 0x69436d41578db6 0x30e06186da8443 0x2432131c52512a9 0xf8a008c0190022)) (q (w 0x92c00643198b1a 0x104e05081208497 0xef2213c09b0d9d 0x260c0cf407380e6) (w 0x2640b7419f8852 0x135c2b24099886e 0x14a0b7cb930ef2 0x17e40b5405381c2))) (q (q (w 0xbd4016895282d7 0x1941fc80e685eb 0x8aa073c2dd092e 0x1cb43b8843d0202) (w 0x40629d85550bb2 0x59e10a8a1f02cd 0x162c1b5818510dd 0xe742fe846914b6)) (q (w 0x19c4041831e830b 0x19a041c53b0bfe 0x19e30083e101ce 0x10f42fb81df0455) (w 0x17640d386cc81cf 0x1fc2e880b8834f 0x1b6a05cc90f0856 0x8ae29d821581ce))))) (q (q (q (q (w 0x14ec23f88970105 0x112a041c1bb0bfe 0xf9c1f2858d0582 0xef605081bb8b32) (w 0x146c09143e5924e 0xb1c17f41238bf2 0xc2021c3710086 0xb1e11680318b52)) (q (w 0x7e43648c1b034d 0x188a0d3c09b0db6 0x28401581eb0392 0x7ae08d81bb0896) (w 0x7ac03fc44d00fd 0x1b5c18d8b770026 0xfe417881a30b66 0x2bcc0fc86c9034e))) (q (q (w 0x26c36d85b3080a 0xac10d82d2834f 0x235c07b852b0762 0x46c078849513e6) (w 0x1b5c36a831b16ee 0x69c369402b8346 0x1b6c60d81ee81e3 0x16403f854a81ef)) (q (w 0xfe40f88a1f063e 0x1abc07b86cd05ba 0xcb436d85b315e6 0x166369809b01e2) (w 0x7b45ac825104c5 0x164365407f8236 0xf6202cc09b1836 0x21f40cf826b02f6)))) (q (q (q (w 0xdec2f7858f0b46 0x12141118251089a 0x281c48e82870902 0x260c0d185990bb2) (w 0x5ba078c0e10852 0x183c07840f7869a 0x26c02c85bd04f2 0x3da02cc435080a)) (q (w 0x247425182390452 0x16436940f18346 0x16e419a831e80b3 0x5ac09140f78b1a) (w 0x174156831e8247 0x152c16e889f03e2 0xcfc034801e82d7 0x4343c280250582))) (q (q (w 0x1b5c015811b0566 0x1b5a00fc2f107a6 0x1b5a012c4690376 0x3c2015c6cb0132) (w 0x2f401f814100ae 0x1c36d83f7077e 0x79201fc1a3001e 0x10dc1bc86270126)) (q (w 0x1b6c01f80a10d9a 0xac2a581a3001e 0x306c19681230db6 0x1641fb8469080a) (w 0x26c60d86cb0136 0x201c05b801e801f 0x306c36580250142 0x48c007816b07ee))))))) (q (q (q (q (q (q (w 0xfdc234809b080a 0x692007c32d00b2 0x1b2c08e888704a2 0x3c06d80e917fe) (w 0x101402c809b1836 0xef403f400f8db2 0x7c1608318803f 0x592012c5990596)) (q (w 0x1472007c6cf001e 0xeb2015c1c10982 0x3cc311403f8482 0x166052813e80af) (w 0x3c32a897707d1 0x8cc4cc86d280d3 0x88c22487ac80ff 0x3842fb80690512))) (q (q (w 0x1fc00786d30db6 0x7e4327406984a2 0x15542ec80010da2 0x1a6034809b001e) (w 0x1a540bd8a3d0c21 0x3bc06c832b04d6 0x7fc10882c501a6 0x27404a886b078e)) (q (w 0x15542ec82350852 0x1b4c0348405001e 0x18641484069853a 0x1c2a03fca3702ba) (w 0x1a400d40999836 0x4ec0778acc80d3 0x2ddc493811b004e 0x1b6a052c1c1013a)))) (q (q (q (w 0x29405bc6d714ce 0x1a4128800f080a 0x3c604a80c8814b 0x25dc21e81df0ee9) (w 0x1b6c086c5990bee 0x94400780a5023b 0x21b40d984ac814b 0x8d40e0821101a6)) (q (w 0x21b406c85c881a7 0x2e8c10e40d98852 0x27cc24a88d7043e 0x2662091c11b1236) (w 0x2960b280a50476 0x1b442ec877102ad 0x50600785550002 0x225441d820b01e1))) (q (q (w 0x1a404e80a50282 0x198c1334157880a 0x4ec04a81190c3a 0x55c0a3814501de) (w 0x17640348405013a 0x4368811d014a 0x1f5a077c251001e 0x4fc04a809d004e)) (q (w 0x2540d980c910ee 0x25604e81c1058e 0x186c32084430981 0x15e42d486950d32) (w 0x55e21485c501b2 0x18c41c9804106fd 0x1a0404980cf0c22 0x4fc07f86390c7e))))) (q (q (q (q (w 0x82c21484330276 0x13044a4404182ae 0x17242bc85a9094a 0x3fe21485c510da) (w 0x92423084a5075d 0x33c3098485068a 0x260407f84330276 0x10a44e380950082)) (q (w 0x197c04986148083 0x58409d811904ce 0x51c21489c70b92 0xf4c0208243028a) (w 0x101400785550bb2 0x59407780a500d2 0x94411040418da6 0x4368804100d3))) (q (q (w 0xa2444585c4812b 0x168c04a80a58476 0x17bc2dc831f0736 0x43c2fe84690b32) (w 0x594007804104a2 0x1c6c0fd872c812b 0x1a5432e8148819f 0xc842aa85c30a12)) (q (w 0x23b4010817081df 0x162c38a870b0556 0x4ec07681f30a32 0x88c105814b02f6) (w 0x168c2c685d901de 0x43c2f785b9063e 0x166423488e9019e 0x1b4412881a50bfa)))) (q (q (q (w 0x10404a8001001e 0x7d43944021880a 0x5ec41d88a10e2e 0x10dc2e2820b0296) (w 0x149420285d90042 0x14ec06785ef0b46 0x17f42cc84690be2 0x3c3688251034a)) (q (w 0x8602080950002 0xc7c36d839b0149 0x11a42f785a30b72 0x43c2fe8599034a) (w 0x25612886d1001e 0xfdc39382df0409 0x17c429d82f3077e 0x16642f785b9063e))) (q (q (w 0x1b4408785fd08d2 0x1ca2052c00f0002 0x1494202891b05e6 0x16e418f85f10a76) (w 0x1b4423485990bde 0x3c08785fd0002 0x8404a80a5814a 0x8612880410002)) (q (w 0x17f42cc846911d1 0x401081530da2 0x8600782510082 0x10601085e50da5) (w 0x7d436440958d96 0x1b5a04ac0950136 0x299c08680cf96ea 0x1014010800f0db6)))))) (q (q (q (q (q (w 0xb040508afa81df 0xa641fa81ed0a4a 0x3ba07fc5990236 0x25401082830476) (w 0x10145ba80b681df 0x2de007811d001e 0x3c641b82c701e1 0xe820a2cc1b0e51)) (q (w 0x1c9c420867b01da 0x17142e084f7020a 0x279c2c785a30e3e 0x51429d84871376) (w 0x271c1d180a101e2 0x3c07f86d30852 0x2dc2de840503ba 0x3fe010809501de))) (q (q (w 0x51e04e80f10da5 0xd1c25f82f70449 0x2ddc08d829907ea 0x17fc03f41498002) (w 0x36c0a486d70d96 0x10a44e3848108fa 0x8400785550bb2 0xc7c190844d080a)) (q (w 0x3fc369846d08de 0x8404a80ef016e 0x176413286ca80ff 0x12e2077c07f0082) (w 0x101207fc15f035e 0x207c36d40cf819e 0x1dc42cc80cf0a76 0x33e00785550bb2)))) (q (q (q (w 0x1ca421785250531 0x3c2028c1b0db6 0x166400780cf0456 0xdb41cf824c819f) (w 0x1df446d85190ade 0x16645ba86d70202 0x15542ec8771080a 0x17a418f8215001e)) (q (w 0x33c226846f08da 0x2b1a067c599001e 0x32c42f83c7094a 0x4ec2b480930af2) (w 0x2ddc08d83f503ce 0x2f6c31640938852 0x2142bf8b3b03ce 0x279c60d8841078e))) (q (q (w 0x3c04986d701fe 0x271c0ee85990002 0x101401080cf0852 0xdb414b40858142) (w 0x11f418f877d11b6 0x11bc23685e90d96 0xe8c042844d0bce 0x33c2148147138e)) (q (w 0x1fc2cc8021001e 0x1b4c02080ef080a 0x1b2a03fc0010da2 0x33c05b40858efa) (w 0x6ca049c0010da2 0x58c2e040b78382 0x26ec0a240cf8b8a 0x16f400786d108ba))))) (q (q (q (q (w 0x1b5c06b815c81df 0x79c08d8085001e 0x10a406785790b46 0x1fc0a980210126) (w 0x1b4c04a84050082 0x3c0ba82828083 0x3da03fc0410042 0x1fa042c4690916)) (q (w 0x59401082830476 0x1b2a04ac01b00ff 0x2d404240cf80fe 0x296c2cc83f707ce) (w 0x11a429d85fd0f1a 0x9c401b4085801e 0xe74067877d146e 0xc4405286d70a76))) (q (q (w 0x1fc368809503ba 0x101400080410bfa 0x28a2010c021001e 0x2aea020c0cb10be) (w 0x47203fc977082e 0x9d204ac00f0136 0x1b6a065c71b0776 0x94406582730cae)) (q (w 0x26c00786d3012a 0xdfc1b7854c812b 0x36413f8393090a 0x186c32986810d2a) (w 0x32e21489830ca2 0x12740c881990da6 0x10140d0800f0aaa 0x2562a480950042)))) (q (q (q (w 0x39c18f85e900e5 0x17dc21e810d03be 0x3c04d80738db6 0x9e404a849b0b32) (w 0x32c108829c812b 0x33e0cc81910342 0x155420280950da6 0x1b442a48021001e)) (q (w 0x1fc36d40958002 0x3c5ba825104fa 0x1fe36b84050042 0x9d407385430c95) (w 0x3c03f86db0b32 0x10144ed86d680ff 0x166403f849b00e6 0x1b4c0b28279001e))) (q (q (w 0x20e436b4073812a 0x47420280950282 0x1b4404a809304a2 0x1b4c000800f00e6) (w 0x5dc069894880e7 0x25fc04e82c701e2 0x48c36b407f8852 0x64406589810976)) (q (w 0x84214897f0342 0x1764202800f0aaa 0x15fc0e380408127 0x252c01840418af2) (w 0x2ac402081e71292 0xc6214897f0236 0x48c5d183b110a9 0x2ac40188981092a)))))))) (q (q (q (q (q (q (q (w 0x10a404986d70236 0x8400785550bb2 0x1cc3698001080a 0x6440654031812a) (w 0x106214897f0342 0x14ec2cb809b0429 0x4368800f0062 0xc7c1b682a480e7)) (q (w 0x24e226846d08fa 0x155420280cf0035 0x2560398021001e 0x1a0425d80e106fd) (w 0x1044c186511302 0x10a44bf81a10322 0x3bc2d185c08083 0x424082809309ee))) (q (q (w 0x63c26d807901fe 0x10a4018853b097a 0x1fc02086d103ba 0x8403980950bb2) (w 0x40078555080a 0x27660d87268127 0x8340f381770355 0x21b447981350afe)) (q (w 0x10a414d830f10aa 0xfe42c881668197 0x138432289a905ba 0x32c60d853b0e3e) (w 0x1043688093013a 0x10a404a807f12fe 0x3c2aa84050bb2 0x1cc00080310042)))) (q (q (q (w 0xe9429440318da6 0xc40c6800e8083 0xda039c4090db6 0x5342fe853b073a) (w 0x1fe52186b4806f 0x840d0809b03f2 0x24e2028031001e 0x290c1fb80250d7d)) (q (w 0x11a4202800f0bfa 0xc404980210342 0x10dc3214025880a 0x1364171831f0736) (w 0x17c42c58849030e 0x14ec1ce8a5b006e 0x3c2fe818f004a 0x11a42cc802100e6))) (q (q (w 0x59404981dd0062 0x29200dc01b0043 0x1b442fe831104a2 0xc4000800f0042) (w 0x3e00d86d7080a 0xc400080850da1 0x2fa007c6cf001e 0x8d45e6401b81ea)) (q (w 0x3841bd88788043 0x1c64389870b0e1a 0xd4a012c3f3076e 0xedc2cc83cf14ee) (w 0x2841b3403187e6 0x84c1f38031006f 0xfcc1db859914da 0x37c039c5b3001e))))) (q (q (q (q (w 0x96007860f004a 0x1664102803707cd 0x28fa01bc00f076e 0xdc22686d901c2) (w 0x1b34369800f07e6 0x37c36480250d96 0x84c0db83ce804b 0x2161f9859914fa)) (q (w 0x17ca049c23504d1 0x183c20d831f0552 0x3c0128501010a 0x3402a830a804b) (w 0xf241b480330f8a 0xaa41f883b71406 0x220c0074033863e 0x960fe802480ab))) (q (q (w 0x1b2204ac599094d 0x5dc18a87e304a6 0x45414283310d9a 0x1b6c07082351096) (w 0xf3c53b82ed0682 0x3c1db859907e6 0x1fa418e89ce813b 0x5b2052c3f30be6)) (q (w 0x25405240bf8476 0xbea065c00f004a 0x1c5c38688e70216 0xefc00640cf8e32) (w 0x58419b40d38572 0x35e20789910fee 0x176406b80d30da9 0x10644c188910526)))) (q (q (q (w 0xedc1f784ef0796 0xb941a086d7001e 0x1b6c00783ef076e 0x3426e872681a7) (w 0x34c39585df077e 0xf2c44884190526 0xd841608a0f0db6 0xfbc17284ef00ea)) (q (w 0x3c1db8599004a 0xfcc2fd863681a7 0x34a06bc3b70e36 0x2340e940d38fb2) (w 0x9b41b0859507da 0x17ec4a1881f0936 0xedc2cc85b3082a 0x34c04286da811b))) (q (q (w 0x210c03d40d9801e 0x1b52073c00f0052 0x1b6413c85d900e2 0x2843cb887702f6) (w 0x94073800f0052 0x25bc06c800f07d6 0x96069800f0b32 0x9040cb82690995)) (q (w 0x943ab87130eb6 0xfac36c83f1010a 0x3c44180d3001e 0x16e424d804e804b) (w 0x280c0198aed0f8a 0x140404283e3004a 0x166406983eb07e2 0xd6a012c00f076e)))))) (q (q (q (q (q (w 0x3c019c3b707e6 0xf344dd404f804a 0x1e5c43282510526 0x1b3436c800f0d92) (w 0x1d6c0498754810b 0x28404287590e4a 0x152c1f382c1020e 0xedc2cc83f3079e)) (q (w 0x13c007802512ce 0x21607080be809f 0x12a027c7d9009d 0x1e5c43b82510222) (w 0x151c17183ed0142 0x12e00783b70b32 0x1c2c42184b70e29 0x158c36c40bf8e36))) (q (q (w 0x63c05a848906da 0x17d429284cd0286 0x1e5c43b82510222 0x10ec1e88293017e) (w 0x41c01180f7063e 0x2bac2a58051056e 0x166403a8067077e 0x941db83ef066a)) (q (w 0x3c02782a10142 0x8e06f800f1106 0xedc1f783350461 0x171426986d6804b) (w 0x904070828504a2 0x2544090404f8862 0x70404b809115be 0x10c4027870b0e52)))) (q (q (q (w 0x28416086db0da6 0x32c1f8896f07c6 0x8c04a83b70b32 0xfcc01b404f801e) (w 0x8c2ff800f0d92 0x17c05587c4806f 0xfc44b783e30262 0x13c4f8814d006e)) (q (w 0x3c01183b70b32 0x4440318ad0806f 0x2840f4887704a2 0x16641f982e907ce) (w 0x7040078967076e 0x14ec364804f8096 0xde01b802308fe 0x2742028c0950db5))) (q (q (w 0x1f1418281d10676 0xa450183e30936 0x2541db859907e2 0x3c01180370196) (w 0x1b2a01bc03700d6 0x20c36d805f810a 0x3c0118037012a 0x9da01bc0550da6)) (q (w 0x3ec22a803b0fb2 0x17ac2dd81ad047a 0xb940a7854111f6 0xfbc1f58095076e) (w 0xee2fe859900ea 0xea031c47f0309 0x8c01b80631106 0x2ebc3854023801e))))) (q (q (q (q (w 0x1cc0188af70e32 0x8c00786db0b66 0x35c49387688063 0xf9c0508031011a) (w 0x29dc1e782ed0046 0x3c1db859907e6 0x16f4052800e8063 0x2ac0068ae70062)) (q (w 0x16641f983e714ee 0x1c52018c00f076e 0x218201bc7190772 0xee439b8b510272) (w 0x21dc02785250db2 0xb0401986db006e 0xedc1f380a1079e 0x152c26784af0b32))) (q (q (w 0xc44b3802307e6 0xee43ad4037801e 0x133c01b87550eb2 0x3c1f980330a96) (w 0x1872018c0310046 0x80404886510086 0x904218807b12a2 0xc602a8030806f)) (q (w 0x1ca201dc6670645 0x16e43ff4043813a 0x944021804b1376 0x25436483e50f2e) (w 0xf9c05080230062 0x3c1f983b70b32 0xbb4554823c8087 0x29bc33887fe8097)))) (q (q (q (w 0x27c40dc804b0a76 0x3426780430bfe 0xf3c1f38a770156 0x3c1db859907e6) (w 0x32018c0310046 0x25bc53b80ab15ce 0xedc2cc803107e2 0xc63698055001e)) (q (w 0x219438c801f0ecd 0xf3c2f982c10526 0x8c2cc800f07e6 0x1b6a00fc6db0b66) (w 0x14400f800f0066 0x3c44186cd001e 0xf8c0db86da803f 0xedc2cc801f07e2))) (q (q (w 0xc460d805f001e 0x2bac38d401f8da6 0xc403487968063 0x3c00f82a10142) (w 0x1c5401785be8063 0x13bc1df800d099e 0xbe2de83ef076e 0x13f407981370075)) (q (w 0x1b2c1e1818b064a 0x166403a82c107de 0xbc3cb8877016e 0x3c15080a10062) (w 0x1ffa019c023003e 0x18040a7822f0bc6 0xbc3cb82510066 0xedc1f585990062))))))) (q (q (w 0x7c15080a107de 0x33a017c023001e 0xc636d809900fe 0xefc074807d0019) (w 0x124018848f0d7e 0xa8405083eb05fa 0xa4c1ab83630832 0xcd457582c11122)) (q (w 0xf2c21d8a6d063e 0x166403a84ef005e 0x7c00783b707de 0x7c1f586cd0046) (w 0x3a00fc055001e 0x29b4007402387e6 0x11b418f800f076e 0x7e011801f08de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,30830006724629745713348627),(2,16980287575),(4,69823915677937673894011027),(5,9445872500154771898583),(7,2089172),(8,62128917127173),(10,31133049948873632766033936),(13,250090185171618751255503347753),(14,436900845800923153),(15,2089175),(16,4611978786491718869033),(18,127008694264021),(20,15369674953),(21,247727119315271686),(22,34088551882759),(26,391843407506776071),(27,2535581004224481887941124665188356),(30,21103786592985056144139077716493352964),(31,4612194978517433622574),(32,8892375605649576894609),(38,103914653884478),(41,53332421566529),(43,178279385437004310549113151494),(44,26391030841349),(45,442408),(47,12885925985),(48,65289078628657383081123893),(50,13490004008),(54,2089303612808252278287980057387012),(55,77380144857963515193516239),(56,311998673001197845845612339246),(59,524340),(60,1085494519158989007),(61,68726725287989),(64,69827377504311),(66,8389402689),(67,76775645023141755679858889),(69,1015895),(71,626463554084073225990867959955),(73,65289853135177458309931061),(76,100059853537332),(79,1031386441974095889),(83,609138438975003871660595593416),(86,139103322169537),(89,567522276753776686),(91,562980193548214313),(92,34155733477834273908514848),(93,1040449725382860996),(96,35737685008401),(97,15101075580),(98,314474553005990649944881946668),(99,69827377766487),(100,17531453724441157293981700),(102,77077913330979720786182196),(106,37782363308677425270931460),(111,426024),(113,56630687965263),(114,12885696545),(126,1315106069726691365),(127,77077913371533558714646569),(129,4612194985665198825513),(132,1085494519158644788),(135,1148550411231813822),(143,2555860939762476901350322098241609),(146,2089303610390326816050881071562756),(147,1819489987813892140),(148,127004801294376),(149,16980386005),(150,4685981958109330333737),(151,819750800901324841),(153,65289410715098801425793077),(158,4132525571261367492649),(172,628947897159993720095716720790),(173,563017027993190445),(175,1148550411634647206),(180,2028481149447986733830678185058374),(190,314474553042879642188718202902),(191,4169324478868675223593),(192,391853304319385607),(193,77078282337941882249027756),(196,626470506440724837014913581108),(201,495452588557656105),(205,9408924972111030395086),(206,563012081197359145),(212,119687788433222472697184272),(213,33852284393686771224117264),(215,1148550411634647175),(216,2854841154338435430052141143011107524448886919),(218,37783101318061311977275438),(222,3800452665382795665449),(226,15053106167432971141196),(229,116560447070262),(230,4685981958111276490793),(231,117661972742198),(234,572025877454987272),(236,12684927028),(237,103366039732276),(240,117661972824128),(241,6241656894),(251,4612240023311276949550),(252,1499188),(254,1499176),(257,572013783632502857),(259,864746109674258496),(260,4649079440771954163756),(263,1787976884513071108),(267,97926681115946059326627910),(268,37936372719621),(275,4612194960923569856553),(283,1139543212379906212),(290,633902377325933420680554405929),(291,139100906020916),(293,9076770979995400061060),(295,51132458672198),(301,563017579560869933),(302,572025877320769606),(303,3542202753600629358668),(304,572017630178107414),(308,7969952775290217078844),(309,4648863265240792809516),(311,572010483352567863),(317,5192853998652575074272923622055969),(320,38388006922706447634014270),(325,122106193546840333605068832),(326,1139543211977056444),(327,2072790),(330,4685968437415044980791),(337,9445746396066402181280),(343,572025879065714767),(346,1031448024223228109),(347,123709353992325),(349,4612194960922965811241),(350,4686036000755103006775),(359,215419098289421144135301373970),(360,69827377897573),(362,563009333156831302),(363,968387732828618887),(365,4686036000755102965813),(368,1085494518890438791),(371,4169401060405856100425),(372,1040450275608510599),(373,631424986976031819071848169606),(375,631419546256495281921452195974),(378,136123747962921903470350786153729883258884),(380,76473450461726245939486926),(385,67625804152854),(387,572025879736737840),(388,4612140932571314167849),(390,121504424476725),(395,224306412503116),(401,97926681115942210632744964),(402,562985691240636452),(407,38388006963242141405921340),(409,3800358077694784905233),(410,8523409190731657134287),(412,77380144799408472895103136),(414,1040449724912550020),(417,4612122915423690072104),(420,572025879736991852),(421,9445818456958974992544),(424,1040449725718405255),(426,572019280922140745),(430,33854018585813373099032620),(437,633902378396466153429483135184),(441,508960090381541455),(449,38083524775852071021019158),(450,980486292923918516938743005188),(451,65287897465019032538488841),(452,123709689569481),(453,68723839148049),(454,9076811514592278274198),(456,77380661380305078602809537),(458,436899746289295377),(459,72846340893926240267346056),(460,8523395679932774531204),(462,1148550411634614491),(465,2287643987311497232388),(467,9445818456959444779153),(468,77380661308244186030014624),(469,15369674824),(476,65289853135177458309832745),(480,954868682508107837),(482,103366038814757),(490,1085494518890586238),(493,77077913371533560258347208),(496,77380661380308377942892584),(506,463909248687333417),(512,132506789158952),(513,302088200883787143912926838834),(515,2048766034326921987777489109688366),(517,572024230267854903),(518,127008023060627),(520,508960090381426753),(521,373889023844109959390608637956),(527,139653010940109),(528,37782363340203724858834988),(529,633902378027517761154866208951),(531,1736757),(546,9408911450314413629510),(547,572025876515356719),(552,1824027674583752780),(555,128108608659496),(559,8523395679932775022742),(568,1013431426824708302),(569,65289927034751441219412030),(570,72846082639509208333557920),(575,132506789404712),(577,436900846203641888),(587,128108608430120),(592,47832917008403),(596,1753300),(601,20771479574223626224264158461368246276),(608,247725470450524196),(609,76473450461726246140805320),(610,609136020532996767301737037958),(611,4685968447310448222249),(615,1031443076353794181),(622,125908511531141),(623,534855081420025466296696496169),(632,139103656788055),(633,139103657705574),(642,70126220946838673564442760),(643,66498890031566697129222185),(646,56629546967087),(649,1085497268072390820),(657,72846304000439192561197189),(666,15101288661),(668,549710667369639997507639894057),(684,15053007084392475664460),(686,68726725124156),(688,69219305198682468769243342),(691,1842040971433844782),(701,77380661380305078804144288),(717,14295203927),(719,33854018585804027250196524),(725,62126769553449),(728,4612194980715181809705),(731,139104327958615),(735,65289853135170858488602665),(739,68725651234869),(742,172882053839338143530159276793478911459369),(745,69827377856565),(746,139652204838999),(749,139652339761278),(752,274853519207739438184538759212),(753,9445881510652964102334),(754,53330676531248),(761,14430150852),(774,963875881762865213),(778,216055242866692),(779,218254266122244),(783,224851335888900),(784,486444291267928132),(788,563017027187785773),(789,30226466282644251840389124),(793,3350807),(797,508966136890007593),(798,3252517),(804,436896997912944672),(806,217707194990636),(809,224854020571180),(812,216060075294796),(813,8560320698774203703348),(816,314466089750377500406322790441),(818,68725651185700),(820,3252549),(821,314474552969038610054706028588),(823,617055276256231441),(826,1499200),(828,222657145061452),(830,217709342736460),(838,37783101318059662709833774),(839,140202833862860),(850,35737685065760),(854,77380587588826834210062549),(953,463922444504809545),(955,69827377741886),(956,62129655373872),(959,69825297276990),(967,139102919524565),(974,69827377725500),(981,12953329760),(987,15100813376),(998,69827377872958),(1004,1581096),(1005,524328),(1007,9445818456959310438560),(1009,3320765255823988736044),(1012,14765711573),(1013,250093509938992619872183500836),(1020,69825498669118),(1023,981903480318476494),(1030,68727664812085),(1034,571992890495352870),(1038,38387195238940657437827113),(1042,76171182117838041390874820),(1044,117112082825309),(1046,32989040255012),(1051,34088551882790),(1052,463926290647785513),(1054,69827377856604),(1057,8855464076159572877366),(1059,77078319244940828349309135),(1083,30240126844950),(1089,122060220833975),(1096,118761685950660),(1098,454896551404675113),(1103,1040455223679312073),(1108,68726725025851),(1112,563012082606833700),(1113,132506252427473),(1118,56630687752199),(1119,121504558719036),(1121,9445872513900143747260),(1126,495452589698654246),(1132,1139540462862303355),(1135,72846304040972138493558920),(1139,1135007166018068534),(1141,1135033556780195901),(1146,14647106647829904506884),(1152,454896551270432809),(1154,4612194980714644938793),(1158,508960089106317320),(1166,508942496047636512),(1168,25994192765705135744663556),(1171,463901001746030614),(1172,69825498669088),(1177,35737148137504),(1189,4648867771589669011500),(1203,1040453574143418569),(1206,1819489987276906528),(1213,4685936903971114770473),(1217,68725651284027),(1218,56631425687559),(1224,59380540940356),(1227,55531578957860),(1233,418874352394715142),(1235,1071983720276877513),(1242,572025876515348512),(1251,3221561349),(1252,972895723387936791),(1257,495452590168531017),(1261,1026877343580725289),(1263,77078097884011393944461478),(1265,571992889958408224),(1271,50583642480708),(1275,9445872508951535780027),(1277,68727664812097),(1291,463906499438460975),(1300,33853944789819433645621292),(1310,328789163828887559),(1325,9445881521099398504670),(1333,9076770979996205965462),(1337,572025878461554743),(1341,4686035998007800373303),(1347,572025879736934462),(1353,571992890830938160),(1361,508967236401635369),(1365,53330676531260),(1381,562985691710398496),(1382,255035295166724126634533765124),(1388,69827377766453),(1389,563017029805056045),(1390,69825095983126),(1391,563000534513369133),(1394,563012082607030308),(1397,139103322169557),(1406,70126220505421030774784055),(1407,38085295888482371839295534),(1417,495452590436966473),(1419,66498778815166203975770182),(1420,53331481927712),(1421,139103322218702),(1423,139103053717710),(1424,4649011904371877331020),(1428,47832447107091),(1435,62127776063527),(1442,123709689569425),(1447,1144037465621504206),(1450,436896997912944708),(1456,1783478785128718412),(1457,222105711386670),(1460,120960574890117),(1463,9076870068535266394247),(1465,3800484190580187258921),(1469,1031444175731146949),(1474,4685936913316963606569),(1477,1842007985816510510),(1479,3173087706696638316548),(1485,69827377856572),(1494,508942496182009897),(1511,436884902143926289),(1512,4362584112),(1535,15100813328),(1540,29688357502980),(1543,1148550411634647238),(1549,1581108),(1552,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8e2008065072d 0x89a017c01f0db9 0x167a018caa30412 0x115c25a403382f2) (w 0x118c23385608077 0x126304834a8087 0x12e116823f0c99 0x70404880971241)) (q (w 0x14629e806e809f 0x10e23384710085 0x8cc13740559106 0xee24c803a80c7) (w 0x83c1d1406789ee 0x1ae014876280d3 0x1be08785410845 0x47a039c47902d1))) (q (q (w 0x1cea03ac44f08a6 0x19c5cd406b80d6 0x1f600f86d080cf 0x2c8203fc4f30ed1) (w 0x5fc01b40838766 0x461bd819d0022 0x1b6a01bc41d05cd 0x30c365408d95d6)) (q (w 0x19f447a82fc812b 0x2b74201409d8c56 0x3cc01e83b50146 0x7045cd882d09fe) (w 0xd5412089050b4a 0xf7404183de807b 0x4fc51e82f71812 0x9ac1b8837702f6)))) (q (q (q (w 0x271c11382bb0062 0xbc36840318346 0x1c4400f871c8107 0x11442418678814b) (w 0x2d60708b191252 0x97415780c50cd5 0x1dca05fc2030592 0x15dc06a8b13069e)) (q (w 0x18a407c824f0aea 0x22f441680a315be 0x28e11f82c90382 0xa0c30b80dd0351) (w 0x2b3403684a11596 0x22f450b8325002e 0xbea061c2350382 0x3161ba842d1842))) (q (q (w 0x70405183030c51 0x1e417c40a38592 0x178c03780fe80f3 0x17f41ed84db071e) (w 0x85c16a855880df 0x19b416480011452 0x90406240cb8ca6 0x20b2065c2c90196)) (q (w 0xe2428240cf81fa 0x1d9400f874c81a7 0x35e00785da81ab 0x1d2206cc0010105) (w 0x10b40e240dd801e 0x3be12d8ada81cf 0x6a078c00f0db9 0x3ce07a8309132e))))) (q (q (q (q (w 0x73449389c90325 0x75c076806681ef 0x296a033c1c1046a 0x3ac02440f986d6) (w 0x7f416d86c88093 0x7f404d870e81f7 0x964016804e81fb 0x3ec04680fd005b)) (q (w 0x34a027c7db005e 0x1b42046c065092e 0x232027c6d3009e 0x11ac07c408d913e) (w 0xc17a40d3871e 0x5c01d852102a6 0x8d415a882d01da 0x7041fe849d0b7a))) (q (q (w 0x1416d86da8007 0x1b3c02d87db009e 0xc7a01dc04f0002 0x237c01182d907aa) (w 0x406e83fd00ca 0x29c2c887fe8047 0xe742cb853b108e 0xf4c23f80230dba)) (q (w 0xec06e800507fa 0x1b6402786d30002 0x1b5404986da8047 0x3741fe80050046) (w 0x13c36980010076 0x1963ec872e8047 0x1942fe83e10d95 0x1cb412082688127)))) (q (q (q (w 0x1b643ec83fd0e4e 0x37400280230126 0x13c36980010076 0x1b2403386da8047) (w 0x8c027800503fa 0x34c0cd403b8fb6 0x115c36e80678bfa 0x8c01d805b0006)) (q (w 0x13c00286db0da6 0x115c03380648007 0x4a401c84d480cb 0x2f433786b68073) (w 0x444177406180c2 0x184050803910ee 0x165c15a88250526 0x115c397871f0e56))) (q (q (w 0x1940fe83fd0932 0x16c3db87d90052 0xf4c002803b0006 0x1b3c011804f0da6) (w 0xe36b804f0002 0x14011c6db0686 0xe6041805b097a 0xee1f983b708bd)) (q (w 0x16c25e80630005 0xc0201cc6cb0072 0xe2022c37d008a 0x33a01cc4270fb2) (w 0x2e2c416828902aa 0x1d45b083170c7a 0x285c1bd847b06ea 0x13e22784530382)))))) (q (q (q (q (q (w 0xca40398495080d 0x13c00a82fb072a 0xb240e08a1708a6 0xdec1ba8afe809f) (w 0x741d9801501c6 0x285c027877313a6 0xd0c03f872d0e76 0x140e083c30072)) (q (w 0x12cc03681e2802b 0x28c45e80c3159a 0x5c11a81c1142e 0xc36586cd064a) (w 0x1f6400a80050db6 0x260c20940038da2 0x36c068813301de 0x49200ac09103ba))) (q (q (w 0x541448acb02aa 0x70441680170122 0x8c365823507fe 0x1436d8003000a) (w 0xe02d86d10fb2 0x1b2400180810d95 0x7f400286db0fb2 0xbc001c4a90da2)) (q (w 0x5e04086c8802b 0xf4c00a802d0d95 0xb2001c6c90006 0x1f64001401587a6) (w 0x1b6c05686d28007 0xe0fe8002803b 0x2d3a011c3f3084d 0xac45b4830b06b2)))) (q (q (q (w 0x1b22016c2dd12ce 0xf4c04186cb002a 0xbe5a783ca802b 0xedc53583b7003e) (w 0x5444185a10162 0x1b6a00ac023084e 0xe3402a4017802e 0x106428386d50162)) (q (w 0x1b6c04d879d0d9e 0xfdc11980170b42 0xa00bc003002a 0x2bac21340398182) (w 0xf4c0418015002e 0x17419e40158d96 0x13e0148426802f 0x1b2402ac9db0005))) (q (q (w 0x3dc001404f809e 0x13c36b405b8a4e 0xb5c4d382be809f 0xe640ac841f06ca) (w 0xfe400380af06a2 0x109a003c2dd0b3a 0x5c206800d005a 0x13c00f83f9000e)) (q (w 0x182418687de802f 0xb600a801701d6 0x1b641fc805b0dad 0x2b436d85a5005a) (w 0x20c3648015002e 0x148c006402d87a6 0xe2420683f905c2 0x16c436d404f913e))))) (q (q (q (q (w 0x21c05d82930daa 0x7c1fc804f0db2 0xe2400a80ad0006 0x7ec00b802d113e) (w 0x23c4614017802a 0x131400685830b12 0x15405081b1099e 0x2b400f8003124e)) (q (w 0x54302878f076e 0x109c1f986d7002e 0x12436940178db6 0x109c00b801515b2) (w 0x1b6200bc3d30106 0x8c00b86d700b6 0x5e36483d30106 0x7c535802f0075))) (q (q (w 0xfcc00b83b70b3a 0x1b5407a802a8047 0x21dc0068119099e 0xc01180a10156) (w 0xfcc00b83b705d2 0x7400a402388ee 0xee436c401d8046 0x10c18f86d508ea)) (q (w 0xec3d586d3071a 0x167400a800314d6 0x8c1db83f3002e 0x182436c402d803a) (w 0x1b5418f83b90546 0x3ac19a84cf056e 0xb405586d3001a 0xedc1748003002a)))) (q (q (q (w 0x7401183f3002e 0x5200bc6c9084e 0x1b4200ac01703f6 0x7600a80178b36) (w 0x20c00a80810e45 0x20b404882ce8047 0x8411a825704a6 0x7401186cb0006)) (q (w 0x5436840218d92 0x8e1d586d4802b 0x1b3436b859713bd 0x44425584930dba) (w 0x252c10788370032 0x2254260804b0706 0x70401180f51072 0x5456c8003016e))) (q (q (w 0x6aa016c6d904f2 0x83c00c89c7008a 0x704116804b0706 0x22542608003016e) (w 0x660e0800301ea 0xc9c06283d708f9 0x32434c88770a12 0x24404b85c70c3e)) (q (w 0x64218824100f6 0x70401a80b7005a 0x9e400a8ad90006 0x6400880228033) (w 0x2ca402b402d8006 0x44c260813f0702 0x70401a819502fe 0x12844d1402f8006))))))) (q (q (q (q (q (q (w 0x3d44588ae500e2 0x64008802f005a 0xc0e0803504f2 0x8a008c01515b2) (w 0x6613c8003027a 0x109421c81d50139 0x24404b879d070e 0x70401a82410056)) (q (w 0xf0c00c813d0006 0x1b4c1fe80eb04f2 0x6600a80030022 0x2dc01180bf0079) (w 0x1b4c1fe80030772 0x6600a80110032 0x182436e857b0721 0x1b4c36c83fd01d6))) (q (q (w 0x7401080190022 0x1cf401487648033 0xbe30b8384805b 0xb0c01784ff0ab9) (w 0xe1c30f866d0646 0x9040158091012e 0xd407583c30046 0x641dc81c1002a)) (q (w 0x4436983fd0006 0x109c364801d0042 0x1a3c07483388023 0xc7a00cc5fd074e) (w 0x17f42bd83390752 0x15f40e187ea8043 0x3d400d89010626 0x214352806b0322)))) (q (q (q (w 0x4029823301c2 0x6e00a80050006 0x90407981fb040d 0xc0008011003a) (w 0x6e369801b002a 0x187c48082a70301 0x19a404b80910386 0x64418b867d0fc6)) (q (w 0x1a9458c89330c92 0x4029823301c2 0x6c00a86d30006 0x32c08b84c88057) (w 0x1cac28987290592 0x13dc2e380ef0036 0x3b4406857500f6 0x10c418487270cca))) (q (q (w 0x1cb400182410da6 0xd60158015000a 0x2cdc0ca8a3d005d 0xdec01f837309fe) (w 0x1ec04b8091006a 0xc39682410862 0x6c00a86d3000a 0x6e00881fb0056)) (q (w 0x34449989b51451 0x174c3ce84470872 0x8a015c2410006 0x90400d83fd0b7e) (w 0x6d2017c003003a 0x1e74223830704aa 0x68c11382410ba6 0xac36e40358006))))) (q (q (q (q (w 0x90400d83fd0b7e 0x1aba015c01d0006 0xff400c40398072 0x6600d802b0072) (w 0x1b6400c86750021 0x7742e380308033 0xc00d84770022 0x7401a802f002a)) (q (w 0x6448e80d10032 0x19d4001801d0482 0x5400086cf0022 0x14e2008c0df0007) (w 0x96426f4015889a 0x2d45b186608033 0x12141ba89e31252 0xd0420c80e10046))) (q (q (w 0x6e36d87e9163e 0x44365801f0dba 0x760018c1b093a 0x1c4c3ae80190ead) (w 0xfcc03c801d0e4a 0x4400f843f15d6 0xc60d86db0fd2 0xba4171824a803b)) (q (w 0x10443b740238b3a 0x1fa420c801b005a 0x394242401b803e 0x6c38f872b06f6) (w 0xc60d87e90832 0x1d6409687568037 0x6c39287130eba 0xa460d849d003a)))) (q (q (q (w 0x2c7c011801115d6 0xedc26e86db0fd2 0x7e4001801f07e6 0x16430a401b8006) (w 0x2a42e6862d0332 0x7b416681c70112 0x46c4bd8533102a 0x7612c84c70a62)) (q (w 0x11ca00bc01b002d 0x149c12c82610142 0xc12389f68037 0xae0018c1a803f) (w 0x1b2c00b85a513f5 0x113429c88ea805b 0x9642de87770f3a 0x240118b7a805f))) (q (q (w 0xfcc1db82e9001a 0x106401784dd0be6 0x2600b83f30fd2 0x3a4244860d117d) (w 0xccc3a886bb071e 0x1ddc22683fd150e 0x183415e402384b2 0x14d415a831f0046)) (q (w 0x243a5873307fa 0xb40148011002e 0x31c00b40098d96 0x4ec0df83c48047) (w 0xcc2cf8113102a 0xcbc0ad82230452 0x9642d287cd170a 0xd042aa802d8006)))))) (q (q (q (q (q (w 0xff415a8535063e 0x1a342b2402f802e 0xa1c549827b0452 0x113422c852f0346) (w 0x182c3bb87cd005a 0xd042ec85bd005e 0xff415a8535063e 0x96400b80230da6)) (q (w 0xac00880090d96 0x172412b81f68013 0x19642b380c48047 0x95c29b869b0d46) (w 0x2334229844f07ea 0xbe08d81bd0592 0x170c2e0856701cd 0x60c0b9856d09ee))) (q (q (w 0xd5c175812f0b46 0x3fc2cb853b0682 0xf6c607815f035e 0x1b7400184db0212) (w 0xa40ee802f0dae 0x155400b808307a6 0x196405980c4805f 0xfd428685370d36)) (q (w 0xb244668453089e 0x76a018c11b037a 0x170411188290962 0x60c2b684f70b86) (w 0xbac22280cd0b46 0x14ec160835f06ae 0x303c0d780ff0b2e 0x1ca408484db07b6)))) (q (q (q (w 0x1554017872f0062 0xf4c0148c1b03ba 0xbe00180170106 0x19e4023812700d1) (w 0xc65aa890d0cfa 0xdcc1618419162d 0xc410c862b08a6 0xdc0ce863b09fe)) (q (w 0x127436c81a306f6 0x20c1d5802f0786 0xbe00b80090022 0xbc018c00300ed) (w 0x2ffc01086dc805f 0xce1c783fd0666 0xcc36e806f0dad 0xad418f83d30052))) (q (q (w 0x1ca2019c53507fa 0x11ac03785fd048a 0xa460d80330e5e 0xff415a831f07a6) (w 0x1712014c0030a6a 0x106411d8bad0046 0x8e3578b450912 0x8a019c23b1759)) (q (w 0x11ac36c809f17fe 0xad418f83410dba 0xa400b853507fa 0x20c01786d30756) (w 0x306c36580090022 0x239c45f40098006 0x16f404c80a50796 0xc0fc40178006))))) (q (q (q (q (w 0x24014c6c90047 0x1ce407080b88013 0x96400a8776805f 0x196c003800c802b) (w 0xc2738499081a 0x3604286da800f 0xfe401ac0190dad 0x1b2423b80070106)) (q (w 0x76446c840a800f 0x130c0c482370a4a 0x2a43198676806f 0x12fc0e4898505a6) (w 0x25ec40a81ed0a62 0x96408d84c7003a 0x38405a896c8073 0x155401c86d68077))) (q (q (w 0xc004850f006e 0x3400386c90106 0x1b44004800f0022 0xfe40438034800f) (w 0x440418009001e 0x1b3a01ac6d1000e 0xec01740378012 0xd412c87f9006e)) (q (w 0x1b2404180070022 0x2bf427840078062 0x13c426d8259170a 0x73c53d86db103a) (w 0x4406b83d30012 0xbe003800907a6 0x16dc01ac1a30bc9 0x175453d82590db6)))) (q (q (q (w 0x1c01780110396 0x782017c009001e 0xc00483d31836 0x3c2003c02f000e) (w 0x2e14140402f8012 0xfdc00c403784b2 0xdc36d828f0077 0x1c39f80dd0022)) (q (w 0xc0048c1b0e42 0x14fc0c4828e806f 0x1b6c301801f02a2 0x7e00181090012) (w 0x1d0c00f83c1065d 0x1c8406e803704b2 0x243a2873f1836 0x78a001c003000e))) (q (q (w 0xfe400c400984b2 0xec00e8734806f 0xc00086d1006e 0xac3658011000e) (w 0x7406c8002803b 0x1e00386d2803b 0xd7200fc01f0dad 0x1ddc3e682290472)) (q (w 0x23ac1974037865e 0x4ba01dc2590b7a 0x13445b7803702e6 0x136c2ce87cd0a4a) (w 0x4412c803b0932 0x20c00e8007003e 0xac36580030002 0x1b6400180010da2)))))))) (q (q (q (q (q (w 0x9645e840038d92 0xc400880030346 0xe01186c9005e 0x2aaa003c4e10081) (w 0x96407080b50516 0x1abc36b80070d9a 0x9640088bcf0072 0x1e36986d90d92)) (q (w 0x1c00882590069 0x1e36586d30d92 0x1a00ec0030da9 0x1e01586d10046) (w 0x7e14f84fb0c41 0x1a017c0c7000d 0x1c00086cf0b36 0xa32000c6d3005e))) (q (q (w 0xc7c4598491009a 0xfbc00b40079636 0x1a00bc711076e 0x180c00586d700a2) (w 0xfdc00c86d907ee 0x1b6c00882590002 0x2e3a003c0290da2 0x4ec40a8013004e)) (q (w 0x5f40c88113027e 0x1c12c8015006e 0x41fb8029003a 0x1e01886d10022) (w 0x116c016400b8116 0x8c364800714e6 0x1e01880110016 0x96400085ab0119)))) (q (q (q (w 0x97c3bf400b800e 0x7c4f783c70a5a 0x1b3414d8009052a 0x1b3c00d86d70016) (w 0x1b2457583f704b2 0x423b86d50da2 0x2600186db000e 0x1084387400b8102)) (q (w 0x14bc29682290472 0x20f41a48b9b002e 0x1c2aa80011086 0x8c00580030012) (w 0x1a000c001012a 0x4003c01d05a2 0x20c000c0070116 0x2636d8005000f))) (q (q (w 0x372005c0010db9 0x17c36940138002 0x2601580130012 0x1b4c03e80050019) (w 0xe2c5ff400d8016 0xff445980210022 0x1c00286db0a6a 0xc4004800b0026)) (q (w 0x3406e40058db2 0x17e435640078002 0x8ec13440098006 0x2436d83fb003a) (w 0x1c002855507f6 0x2600986cd0016 0xe000800301a9 0x1daa006c12b0db5))))) (q (q (q (w 0x224401282931322 0xc06e875307fa 0xc27c807d0002 0x1400380dd001a) (w 0x178401940038002 0x22a41fe82690472 0x68c27c87790206 0x46006801116e6)) (q (w 0x441fe88e704d1 0xc00e800d0b7a 0x3740038009000a 0xf0c01880230002) (w 0x4007800a8003 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h64 h76 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 (R u76 Z1432 76) 92),(R u76 Z2267 76),Z3300⟩,⟨Z404,(R (R Z1627 u28 28) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z921,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2768,Z4042⟩,⟨(R u21 Z1145 21),Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1487 85),Z2335,Z3328⟩,⟨Z512,Z1732,Z2548,Z3824⟩,⟨Z956,Z1905,(R Z2803 u117 117),Z4068⟩,⟨Z1199,Z2054,(R u121 Z3041 121),Z1199⟩⟩,⟨⟨Z147,(R u14 Z1519 14),Z2366,Z3496⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1765,Z2607,Z3914⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,Z2840,Z4116⟩,⟨(R u57 Z1239 57),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1574 u15 15),(R Z2408 u15 15),Z3610⟩,⟨(R u14 Z793 14),Z1801,Z2679,Z4018⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4144⟩,⟨Z1353,(R (R Z2196 u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1447,(R u37 Z2284 37),Z3310⟩,⟨(R u1 Z420 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2483,Z3696⟩,⟨Z927,Z1865,(R Z2776 u53 53),Z4049⟩,⟨(R u85 Z1167 85),Z2042,(R u121 Z2938 121),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1504,Z2341,Z3385⟩,⟨(R (R Z534 u12 12) u15 15),Z1749,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3868⟩,⟨Z972,(R u37 Z1910 37),Z2812,Z4072⟩,⟨Z1205,Z2060,(R u57 Z3112 57),Z1205⟩⟩,⟨⟨Z160,Z1539,(R Z2377 u78 78),Z3517⟩,⟨(R u14 (R u10 Z676 10) 14),Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),Z2850,Z4123⟩,⟨(R u57 Z1251 57),(R Z2164 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1578 u15 15),Z2414,Z3635⟩,⟨(R u76 Z821 76),Z1811,Z2686,Z4024⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),Z2906,Z4152⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2220,Z3257,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1458 21),(R u101 Z2304 101),Z3317⟩,⟨(R u14 (R u10 Z465 10) 14),Z1656,Z2487,Z3773⟩,⟨Z936,Z1870,Z2791,Z4055⟩,⟨Z1187,Z2046,(R u121 Z2942 121),Z1187⟩⟩,⟨⟨(R u1 Z104 1),Z1511,(R u14 Z2345 14),Z3427⟩,⟨(R u76 Z548 76),Z1753,Z2586,Z3900⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),Z2823,Z4103⟩,⟨Z1217,(R u57 Z2074 57),(R Z3129 u53 53),Z1217⟩⟩,⟨⟨(R u76 Z175 76),Z1553,Z2385,Z3524⟩,⟨(R u14 (R u10 Z684 10) 14),Z1785,Z2642,(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1973 37),(R Z2855 u117 117),Z4129⟩,⟨(R u121 Z1271 121),(R (R Z2169 u74 74) u122 122),(R Z3206 u122 122),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1588,(R Z2430 u79 79),Z3644⟩,⟨Z896,Z1818,(R Z2697 u124 124),Z4030⟩,⟨Z1128,Z2017,Z2910,Z4167⟩,⟨Z1384,Z2251,Z3261,Z1384⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1470 u157 157),Z2329,Z3322⟩,⟨(R u14 (R u10 Z477 10) 14),Z1725,(R u121 Z2516 121),Z3817⟩,⟨Z944,(R u101 Z1889 101),Z2795,Z4061⟩,⟨Z1193,Z2050,(R u121 Z3037 121),Z1193⟩⟩,⟨⟨(R u65 Z129 65),Z1515,(R u14 Z2349 14),Z3488⟩,⟨(R u92 (R u76 Z610 76) 92),Z1758,(R Z2592 u122 122),Z3907⟩,⟨Z995,(R u101 Z1937 101),(R Z2832 u53 53),Z4110⟩,⟨Z1223,(R u121 Z2096 121),(R u121 Z3143 121),Z1223⟩⟩,⟨⟨Z180,Z1560,Z2394,Z3557⟩,⟨(R (R u14 Z695 14) u142 142),Z1797,Z2646,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u21 Z1079 21),(R u101 Z1986 101),Z2863,Z4137⟩,⟨(R u92 Z1325 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211,(R u92 Z1325 92)⟩⟩,⟨⟨(R Z377 u136 136),Z1606,Z2437,Z3661⟩,⟨Z900,Z1831,Z2764,Z4035⟩,⟨(R u21 Z1133 21),Z2025,(R u57 Z2925 57),(R u21 Z1133 21)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R u76 Z2258 76),Z3293,(R u92 (R u76 Z1423 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u92 (R u76 Z1434 76) 92),Z2276,Z3304⟩,⟨Z405,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z922,Z1845,Z2769,Z4043⟩,⟨(R u85 Z1156 85),Z2032,(R u121 Z2935 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,(R u14 Z2336 14),Z3351⟩,⟨Z528,(R Z1734 u33 33),Z2551,Z3825⟩,⟨(R Z957 u17 17),(R u37 Z1906 37),(R Z2804 u117 117),Z4069⟩,⟨Z1200,Z2055,Z3105,Z1200⟩⟩,⟨⟨Z151,(R u14 Z1520 14),Z2367,Z3500⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1770,Z2613,Z3917⟩,⟨Z1038,(R u37 Z1959 37),Z2841,Z4117⟩,⟨(R u57 Z1242 57),Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z185 76),Z1575,Z2409,Z3611⟩,⟨Z797,Z1808,Z2680,Z4019⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4146⟩,⟨Z1355,Z2217,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),(R u37 Z2290 37),(R Z3312 u124 124)⟩,⟨(R u65 Z443 65),(R u92 Z1633 92),Z2484,Z3752⟩,⟨Z928,Z1866,(R Z2777 u53 53),Z4050⟩,⟨(R u85 Z1168 85),Z2043,(R u121 Z2939 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1506 14),(R u14 Z2342 14),Z3420⟩,⟨(R u76 Z542 76),Z1750,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3871⟩,⟨Z981,(R u37 Z1911 37),Z2813,Z4075⟩,⟨Z1206,Z2064,(R u57 Z3117 57),Z1206⟩⟩,⟨⟨(R Z162 u12 12),Z1541,(R Z2379 u78 78),Z3519⟩,⟨(R u14 (R u10 Z677 10) 14),Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),Z2851,Z4124⟩,⟨(R Z1256 u17 17),(R (R Z2166 u74 74) u122 122),Z3193,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1579 u15 15),Z2416,Z3639⟩,⟨(R u76 Z822 76),(R Z1813 u97 97),Z2689,Z4025⟩,⟨(R u85 Z1109 85),Z2009,Z2907,Z4153⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2221,Z3258,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1461 21),(R u101 Z2310 101),Z3318⟩,⟨(R u14 (R u10 Z466 10) 14),Z1712,Z2488,Z3774⟩,⟨Z941,(R u37 Z1873 37),Z2792,Z4056⟩,⟨Z1188,Z2047,(R u121 Z2944 121),Z1188⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1512 14),Z2346,Z3430⟩,⟨(R Z564 u79 79),Z1754,(R Z2588 u122 122),Z3901⟩,⟨Z989,(R u101 Z1933 101),Z2824,Z4104⟩,⟨Z1218,(R u57 Z2076 57),(R u121 Z3132 121),Z1218⟩⟩,⟨⟨(R u76 Z176 76),Z1554,Z2387,Z3525⟩,⟨(R u14 (R u10 Z688 10) 14),(R Z1787 u33 33),Z2643,(R (R Z3972 u15 15) u79 79)⟩,⟨Z1076,(R u37 Z1974 37),(R Z2856 u117 117),Z4132⟩,⟨(R Z1282 u81 81),Z2170,(R Z3207 u122 122),(R Z1282 u81 81)⟩⟩,⟨⟨Z370,Z1592,(R Z2432 u79 79),Z3645⟩,⟨Z897,Z1819,(R Z2698 u124 124),Z4032⟩,⟨Z1129,Z2019,Z2911,Z1129⟩,⟨Z1393,(R u76 Z2253 76),Z3262,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1475 85),Z2330,Z3323⟩,⟨(R u14 (R u10 Z478 10) 14),Z1726,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3820⟩,⟨Z945,(R u101 Z1891 101),Z2796,Z4063⟩,⟨Z1194,Z2051,(R u121 Z3038 121),Z1194⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1516 14),Z2356,Z3489⟩,⟨(R u92 (R u76 Z611 76) 92),(R Z1760 u97 97),(R Z2593 u122 122),Z3908⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2837,Z4112⟩,⟨Z1226,(R u121 Z2100 121),(R u121 Z3144 121),Z1226⟩⟩,⟨⟨(R u76 Z181 76),Z1562,Z2399,Z3560⟩,⟨Z777,Z1798,Z2674,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),Z2869,Z4139⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z400,Z1609,Z2444,Z3663⟩,⟨Z901,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765,Z4038⟩,⟨(R u21 Z1140 21),Z2028,(R u57 Z2926 57),(R u21 Z1140 21)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z2260,Z3294,(R u92 (R u76 Z1426 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 (R u76 Z1437 76) 92),(R u37 Z2278 37),Z3305⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z924,Z1846,Z2770,Z4046⟩,⟨(R u85 Z1157 85),Z2033,(R u121 Z2936 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z87 u74 74),Z1501,(R u14 Z2339 14),Z3352⟩,⟨Z532,(R Z1735 u33 33),Z2560,Z3854⟩,⟨(R Z959 u17 17),(R u37 Z1907 37),Z2806,Z4070⟩,⟨Z1201,Z2056,(R u57 Z3106 57),Z1201⟩⟩,⟨⟨Z154,Z1530,Z2369,Z3501⟩,⟨(R u14 (R u10 Z672 10) 14),Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),Z2842,Z4120⟩,⟨(R u57 Z1245 57),(R u10 Z2135 10),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1576 u15 15),Z2411,Z3613⟩,⟨(R (R Z802 u12 12) u15 15),Z1809,Z2683,Z4022⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4147⟩,⟨Z1358,Z2218,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1358⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1452 21),(R u37 Z2296 37),(R Z3315 u124 124)⟩,⟨(R u65 Z446 65),(R u92 Z1638 92),Z2485,Z3754⟩,⟨Z929,Z1868,(R Z2778 u53 53),Z4053⟩,⟨(R u85 Z1170 85),Z2044,(R u121 Z2940 121),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1507,Z2343,Z3424⟩,⟨(R u76 Z546 76),Z1751,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3872⟩,⟨Z982,(R u37 Z1912 37),Z2814,Z4077⟩,⟨Z1215,(R u57 Z2067 57),(R u57 Z3118 57),Z1215⟩⟩,⟨⟨(R Z163 u12 12),Z1544,Z2382,Z3521⟩,⟨(R u14 (R u10 Z678 10) 14),Z1775,Z2626,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z2852,Z4125⟩,⟨(R u121 Z1265 121),(R (R Z2167 u74 74) u122 122),Z3204,(R u121 Z1265 121)⟩⟩,⟨⟨Z336,Z1583,Z2420,Z3641⟩,⟨Z883,(R Z1814 u97 97),Z2692,Z4026⟩,⟨(R u85 Z1111 85),Z2011,Z2908,Z4163⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,Z3259,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1462 21),(R u101 Z2313 101),Z3319⟩,⟨(R u10 Z469 10),Z1723,(R u57 Z2490 57),Z3810⟩,⟨Z942,(R u37 Z1875 37),Z2793,Z4057⟩,⟨Z1189,Z2048,(R (R u121 Z2945 121) u122 122),Z1189⟩⟩,⟨⟨(R u65 Z118 65),Z1513,(R u14 Z2347 14),Z3445⟩,⟨(R u92 (R u76 Z597 76) 92),Z1755,(R Z2589 u122 122),Z3902⟩,⟨Z990,(R u101 Z1934 101),(R Z2829 u53 53),Z4105⟩,⟨Z1221,(R u57 Z2080 57),(R u121 Z3137 121),Z1221⟩⟩,⟨⟨Z177,Z1557,Z2388,Z3545⟩,⟨(R u14 (R u10 Z689 10) 14),(R Z1788 u33 33),Z2644,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),Z2859,Z4133⟩,⟨Z1288,Z2183,(R Z3209 u122 122),Z1288⟩⟩,⟨⟨Z371,Z1597,(R Z2434 u79 79),Z3647⟩,⟨Z898,Z1822,(R Z2699 u124 124),Z4033⟩,⟨(R u21 Z1130 21),Z2022,(R u57 Z2923 57),(R u21 Z1130 21)⟩,⟨(R u92 Z1421 92),Z2254,Z3263,(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1478 85),Z2332,Z3325⟩,⟨(R u10 Z479 10),Z1727,Z2541,Z3821⟩,⟨Z946,(R u101 Z1895 101),Z2797,Z4064⟩,⟨Z1195,Z2052,(R u121 Z3039 121),Z1195⟩⟩,⟨⟨Z139,(R u14 Z1517 14),Z2358,Z3491⟩,⟨(R u76 (R Z613 u74 74) 76),(R Z1761 u97 97),Z2594,Z3910⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2838,Z4113⟩,⟨Z1228,(R u121 Z2102 121),Z3158,Z1228⟩⟩,⟨⟨(R u76 Z182 76),Z1566,(R Z2404 u15 15),Z3606⟩,⟨(R u14 Z791 14),Z1799,Z2676,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u21 Z1081 21),(R u101 Z1988 101),Z2875,Z4140⟩,⟨Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231,Z1341⟩⟩,⟨⟨Z401,Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R Z906 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2766,Z4039⟩,⟨(R u21 Z1142 21),Z2029,(R u57 Z2927 57),(R u21 Z1142 21)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u76 Z2262 76),Z3298,(R u92 (R u76 Z1428 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u92 Z1442 92) u124 124),(R u37 Z2281 37),Z3306⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3694⟩,⟨Z925,Z1850,Z2771,Z4048⟩,⟨(R u85 Z1166 85),Z2034,(R u121 Z2937 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1503 14),Z2340,Z3359⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1737 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3866⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),Z2811,Z4071⟩,⟨Z1202,Z2057,(R u57 Z3111 57),Z1202⟩⟩,⟨⟨Z157,Z1533,Z2372,Z3506⟩,⟨(R u14 Z674 14),Z1772,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),Z2849,Z4122⟩,⟨(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190),(R u57 Z1248 57)⟩⟩,⟨⟨Z285,(R Z1577 u15 15),Z2413,Z3632⟩,⟨(R u76 Z820 76),Z1810,Z2685,Z4023⟩,⟨(R u85 Z1106 85),(R u101 Z1999 101),Z2889,Z4150⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2219,Z3247,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1456 21),(R Z2299 u173 173),(R Z3316 u124 124)⟩,⟨(R Z455 u74 74),(R u92 Z1651 92),Z2486,Z3756⟩,⟨(R Z930 u81 81),Z1869,Z2790,Z4054⟩,⟨Z1182,Z2045,(R u121 Z2941 121),Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1510 14),(R u14 Z2344 14),Z3425⟩,⟨(R u76 Z547 76),Z1752,Z2579,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),Z2815,Z4078⟩,⟨Z1216,(R u57 Z2070 57),(R u57 Z3124 57),Z1216⟩⟩,⟨⟨(R u76 Z172 76),(R Z1547 u78 78),Z2383,Z3522⟩,⟨(R u14 (R u10 Z683 10) 14),Z1782,Z2641,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R Z2853 u117 117),Z4126⟩,⟨(R u121 Z1268 121),(R (R Z2168 u74 74) u122 122),(R Z3205 u122 122),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1586,Z2425,Z3642⟩,⟨Z894,(R Z1817 u97 97),(R Z2695 u124 124),Z4027⟩,⟨(R u85 Z1112 85),Z2016,Z2909,Z4164⟩,⟨(R u92 Z1375 92),Z2250,Z3260,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u21 Z1467 21),Z2325,Z3321⟩,⟨(R u14 (R u10 Z476 10) 14),Z1724,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2794,Z4058⟩,⟨Z1191,Z2049,(R u121 Z3036 121),Z1191⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1514 14),(R u14 Z2348 14),Z3471⟩,⟨(R u92 (R u76 Z599 76) 92),Z1756,(R Z2591 u122 122),Z3903⟩,⟨Z992,(R u101 Z1936 101),(R Z2830 u53 53),Z4106⟩,⟨Z1222,(R u121 Z2093 121),(R u121 Z3138 121),Z1222⟩⟩,⟨⟨(R u76 Z178 76),Z1558,Z2390,Z3547⟩,⟨(R u14 (R u10 Z690 10) 14),Z1796,Z2645,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z2862,Z4134⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,(R Z3210 u122 122),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z376 u136 136),(R Z1600 u79 79),Z2435,Z3651⟩,⟨Z899,Z1825,Z2753,Z4034⟩,⟨(R u21 Z1131 21),Z2023,(R u57 Z2924 57),(R u21 Z1131 21)⟩,⟨(R u92 Z1422 92),(R u76 Z2256 76),Z3292,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1481 85),(R u14 Z2333 14),Z3327⟩,⟨(R (R u10 Z483 10) u12 12),Z1729,Z2547,Z3823⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2802 u117 117),Z4067⟩,⟨Z1197,Z2053,(R u121 Z3040 121),Z1197⟩⟩,⟨⟨Z141,Z1518,Z2361,Z3495⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1763 u97 97),Z2606,Z3911⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2839,Z4115⟩,⟨Z1235,(R u121 Z2106 121),Z3178,Z1235⟩⟩,⟨⟨Z183,Z1571,(R Z2406 u15 15),Z3608⟩,⟨(R u14 Z792 14),Z1800,Z2677,Z4017⟩,⟨(R u21 Z1082 21),(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4141⟩,⟨Z1352,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1352⟩⟩,⟨⟨Z403,Z1620,(R (R Z2457 u44 44) u176 176),Z3666⟩,⟨(R Z908 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2767,Z4041⟩,⟨(R u21 Z1144 21),Z2030,(R u57 Z2928 57),(R u21 Z1144 21)⟩,⟨(R u92 Z1431 92),(R u76 Z2264 76),Z3299,(R u92 Z1431 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
