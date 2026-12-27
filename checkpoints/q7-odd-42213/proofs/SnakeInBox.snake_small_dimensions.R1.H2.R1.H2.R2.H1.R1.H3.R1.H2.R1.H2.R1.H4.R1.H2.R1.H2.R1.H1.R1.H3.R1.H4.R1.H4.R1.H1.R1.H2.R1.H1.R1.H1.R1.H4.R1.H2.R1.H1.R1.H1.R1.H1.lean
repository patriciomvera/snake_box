import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 11879702671) (lf 8781650092566125265038) (lf 13503584177088541343790)) (node (lf 13892968591) (lf 103916265447589) (lf 119311441649815) (lf 8523800631)) (node (lf 12819112091) (lf 69823350956087) (lf 69825364418639) (lf 141304359002337)) (node (lf 127005875298439) (lf 5839052807) (lf 1062977070778040484) (lf 3293509))) (node (node (node (lf 11074084997) (lf 116560447045686) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 132505178595473) (lf 62129856946257)) (node (lf 3422740499) (lf 531458844581576726) (lf 6376087635) (lf 8523833403)) (node (lf 1297089473536073744) (lf 12819325111) (lf 140202699579599) (lf 3252619)) (node (lf 101716705222821) (lf 5436383241) (lf 9076870068535266394310) (lf 3277149))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 132503030833321) (lf 14430150867) (lf 8892402629997261095088)) (node (lf 46732801122309) (lf 101717107974313) (lf 68725987057755) (lf 141304224768237)) (node (lf 10773348927599370608644) (lf 106115557171377) (lf 141302345490649) (lf 3277083)) (node (lf 1532079) (lf 7315497029) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 139653010145376) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 119311307415701) (lf 2023635)) (node (lf 118209782145159) (lf 16845856923) (lf 123709890978005) (lf 69826438225983)) (node (lf 56628540153895) (lf 5704818693) (lf 194620404039779) (lf 3260715)) (node (lf 12684992653) (lf 7449747535) (lf 139104127590605) (lf 1376296)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 62128917192783) (lf 132507192058031)) (node (lf 2951695233922430500872) (lf 846777897163571364) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 14966513807) (lf 11732417495893935570990) (lf 123710025195735) (lf 141304358772929)) (node (lf 1384489) (lf 56630687883271) (lf 1892455) (lf 3293511))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 62125695639569) (lf 132506252353681) (lf 62129789829200)) (node (lf 10403111059) (lf 105015777091751) (lf 4501428942933745877018) (lf 16980599003)) (node (lf 123708011454609) (lf 140200551833775) (lf 9371954918371161194702) (lf 3350935)) (node (lf 128105521160329) (lf 5369266184) (lf 9076870068535266164902) (lf 3293535))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (lf 106114751733905) (lf 14430134419) (lf 1007735)) (node (lf 116558232961156) (lf 105565532897448) (lf 8389369947) (lf 141304224653501)) (node (lf 125906229469349) (lf 141300197695665) (lf 123709890961569) (lf 3195173)) (node (lf 3288702989) (lf 14832771277) (lf 62129722466349) (lf 3187075))) (node (node (node (lf 92368641532038) (lf 139653278580836) (lf 92368641532038) (lf 92368641532038)) (lf 12148170899) (lf 972894631594852500) (lf 2056371)) (node (lf 14698373275) (lf 139100906021045) (lf 139103322218709) (lf 572024230268092478)) (node (lf 10846928735012546469894) (lf 55531042021381) (lf 59930162520101) (lf 3211569)) (node (lf 1433647) (lf 7449862223) (lf 1080994217999302828) (lf 1736788)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 62128917192781) (lf 140203773452495)) (node (lf 7674638256168252850316) (lf 846777897163456660) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 999903581619568782) (lf 12953575611) (lf 140202833862871) (lf 141303419248833)) (node (lf 26940786647049) (lf 127007486173319) (lf 531485236082262086) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783081) (lf 1080987069898653840) (lf 62129655382064)) (node (lf 7748434236364146507923) (lf 105015642742935) (lf 14832853147) (lf 16846119099)) (node (lf 29139809902597) (lf 35738356162593) (lf 53332555735073) (lf 3178765)) (node (lf 8560118005452542083208) (lf 1794253) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 8855234388183685070992) (lf 51132995510293) (lf 1007699)) (node (lf 1252030384766599174) (lf 8254873627) (lf 68725987057741) (lf 1153060609606910140)) (node (lf 125906229436549) (lf 9445602264933595480224) (lf 141302345441441) (lf 3211559)) (node (lf 7315234829) (lf 15906480325) (lf 13429788193594314162220) (lf 92368640737296))) (node (node (node (lf 112161729912964) (lf 138554572243056) (lf 112161729912964) (lf 112161729912964)) (lf 1482805) (lf 52232641470535) (lf 1126035161941164210)) (node (lf 6241345557) (lf 139100905971885) (lf 1135030266232520908) (lf 140203773386943)) (node (lf 96218610196615) (lf 125908377182341) (lf 55531914428452) (lf 3309875)) (node (lf 4228243495) (lf 14966989007) (lf 69826572574823) (lf 1884262)))) (node (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 62126769446959) (lf 62128917192721) (lf 1080995317645164718)) (node (lf 1543675923) (lf 30239992635415) (lf 15034163412) (lf 8523849851)) (node (lf 4362346513) (lf 140200686117047) (lf 17114603743) (lf 3162371)) (node (lf 26391030824968) (lf 126458200121478) (lf 131407277777095) (lf 3178833))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 132504104607919) (lf 5704933395) (lf 132507057856689)) (node (lf 46732801122323) (lf 9076626847213796245654) (lf 16846119067) (lf 68727664902236)) (node (lf 55528894341157) (lf 4362469408) (lf 53332488618016) (lf 3227927)) (node (lf 483373) (lf 5436448837) (lf 131957033582760) (lf 3309933))) (node (node (node (lf 2751537159) (lf 125359358771296) (lf 2751537159) (lf 2751537159)) (lf 3691421747) (lf 50583239688212) (lf 679987)) (node (lf 118209782145171) (lf 16845873339) (lf 6241820749) (lf 2089087)) (node (lf 30239724216359) (lf 5704884293) (lf 9445746397715736690848) (lf 3326247)) (node (lf 15906250925) (lf 15906480269) (lf 132507057823917) (lf 117657408552976))) (node (node (lf 13892722831) (lf 29140413874196) (lf 423386199232135190) (lf 974935)) (node (lf 50579682574348) (lf 1564735) (lf 53332690001999) (lf 9445881521099197104318)) (node (lf 127004935774343) (lf 5839118407) (lf 130307766132901) (lf 3326271)) (node (lf 7449600047) (lf 16040714439) (lf 69826572574767) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 16040468655) (lf 1712209) (lf 13503584176538181550126)) (node (lf 927837190414786694) (lf 103916265447573) (lf 118211661586583) (lf 7986798679)) (node (lf 10805764239) (lf 69823350956079) (lf 12913153249393756520526) (lf 141304359002305)) (node (lf 819750800968704134) (lf 6912794631) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 132506252353741) (lf 62129856946225)) (node (lf 10134659219) (lf 531454995955236886) (lf 8255168603) (lf 8255135803)) (node (lf 12953329809) (lf 140200551866551) (lf 14967038159) (lf 3260675)) (node (lf 101716168319113) (lf 5369282628) (lf 9076870068535266394278) (lf 3211615))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 14698586323) (lf 9445818464107209818288)) (node (lf 117110136283283) (lf 106115288719529) (lf 6510321755) (lf 141304224768189)) (node (lf 99517413531813) (lf 106115557171361) (lf 123710025179297) (lf 3211553)) (node (lf 12483674284) (lf 7315628109) (lf 62129722662957) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 126459138850916) (lf 92918464454789) (lf 92918464454789)) (lf 11289668611578937106450) (lf 121510330671253) (lf 2023603)) (node (lf 963870385950048390) (lf 9224227824150620029082) (lf 139103322218715) (lf 572024230805094494)) (node (lf 56627600613383) (lf 6778560517) (lf 15504023779) (lf 3309867)) (node (lf 15906349229) (lf 6375989319) (lf 139104127590573) (lf 1474612)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 6510223437) (lf 140203907735759)) (node (lf 6493974569610265067656) (lf 846777897163571348) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 855771900466610318) (lf 11732696719620923932718) (lf 140202833862875) (lf 141304224686305)) (node (lf 26940786663461) (lf 12027736550504854511622) (lf 61029808365607) (lf 3342663))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 62126769446929) (lf 1080987069898670284) (lf 62129789829168)) (node (lf 14161207443) (lf 105015777091735) (lf 14967087323) (lf 16980598971)) (node (lf 1351717) (lf 17114325175) (lf 1843297) (lf 3178761)) (node (lf 6789194545579406164104) (lf 647245) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 13355835527) (lf 139652204838996) (lf 13355835527) (lf 13355835527)) (lf 132504104607913) (lf 981902380739747986) (lf 974931)) (node (lf 1237015) (lf 105565532881064) (lf 53332555767885) (lf 141304224522429)) (node (lf 125905424130181) (lf 7121298999747529801888) (lf 141302345474257) (lf 3227941)) (node (lf 7315267629) (lf 15906513101) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 92368641532036) (lf 131956831289446) (lf 92368641532036) (lf 92368641532036)) (lf 12550856883) (lf 990909030104334484) (lf 1859795)) (node (lf 119859250946194) (lf 106115557138605) (lf 139103322218701) (lf 572022031244836926)) (node (lf 10847144907794660253702) (lf 11953940565911115702276) (lf 59930162274341) (lf 3244337)) (node (lf 3288719399) (lf 7449731087) (lf 1135039063399170220) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 7584096337) (lf 140203773452463)) (node (lf 7674638256168252850312) (lf 1499191) (lf 123709622509781) (lf 16577650871)) (node (lf 999903581619536014) (lf 140200686117051) (lf 15101321431) (lf 1157564759124345024)) (node (lf 26391030841380) (lf 127008023044231) (lf 531485236082262054) (lf 3260747))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 1728595) (lf 141303419363565)) (node (lf 1220629) (lf 7010591510958326464662) (lf 14967070931) (lf 1144052860663316666)) (node (lf 55528894308389) (lf 4362584112) (lf 53332622934096) (lf 3244303)) (node (lf 8560118009301034123400) (lf 1794255) (lf 132506789388457) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855301943827497287824) (lf 50583239802948) (lf 1007667)) (node (lf 1252047976952643590) (lf 549473243359494170) (lf 6510321741) (lf 1153060609606779068)) (node (lf 810742502202318980) (lf 9445602264933327044768) (lf 9445746397716005191888) (lf 3227943)) (node (lf 11879686309) (lf 13758931085) (lf 13429788191944442740780) (lf 98965710602256))) (node (node (node (lf 1216014783430647814) (lf 139654083887216) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 29140480991253) (lf 52232641470487) (lf 2023543)) (node (lf 2214764557) (lf 864795044787683500) (lf 1826911) (lf 9445881521099734106334)) (node (lf 127005338443943) (lf 116561924366468) (lf 59380406452260) (lf 3211583)) (node (lf 3154436111) (lf 16040730831) (lf 62129856897103) (lf 1966192)))) (node (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 35737416605737) (lf 101553901350691461298487312) (lf 1144046262788145326)) (node (lf 3422724115) (lf 34638307581975) (lf 1794139) (lf 8389615707)) (node (lf 6509830161) (lf 12953575599) (lf 140202699612375) (lf 3187075)) (node (lf 101716168335525) (lf 5436399685) (lf 131407277777063) (lf 3211601))) (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 6107619411) (lf 132507057660081)) (node (lf 3556941829) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 8389607532)) (node (lf 55528894275589) (lf 106115691421881) (lf 123710025212121) (lf 3277079)) (node (lf 163831125229612) (lf 6241787981) (lf 131957033566376) (lf 3342701))) (node (node (node (lf 2751537157) (lf 126458870415456) (lf 2751537157) (lf 2751537157)) (lf 3959857203) (lf 117112149942421) (lf 549504032302579762)) (node (lf 12282159239) (lf 12819325083) (lf 8389369941) (lf 69827243663455)) (node (lf 25841275035655) (lf 6778626117) (lf 9445746396616225063072) (lf 3162411)) (node (lf 12684992677) (lf 1695823) (lf 139104396091597) (lf 125353990062096))) (node (node (lf 113811198713999) (lf 3557064724) (lf 531476438915366934) (lf 974903)) (node (lf 50579279872012) (lf 35738356244535) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 100617059360903) (lf 6912860231) (lf 128108474179749) (lf 3350935)) (node (lf 4058562945784431820814) (lf 13893165199) (lf 69826438291535) (lf 100066832859176))))) (node (node (node (node (node (lf 141838207991812) (lf 126455112319016) (lf 141838207991812) (lf 141838207991812)) (lf 12819226791) (lf 6510223439) (lf 140203907735783)) (node (lf 1187857) (lf 101716973625493) (lf 122609976533143) (lf 7986798647)) (node (lf 12819112087) (lf 69823216705591) (lf 12913288357932669026382) (lf 141304358904033)) (node (lf 1035923583082487942) (lf 56630687948871) (lf 1062975421309026468) (lf 3211591))) (node (node (node (lf 10000375941) (lf 123157516910646) (lf 10000375941) (lf 10000375941)) (lf 35737416572945) (lf 123709085556881) (lf 62129856716849)) (node (lf 10403094675) (lf 531458844581478422) (lf 6376087579) (lf 13946306041455445753914)) (node (lf 15100813457) (lf 17114325179) (lf 17114587351) (lf 3293443)) (node (lf 128105521160357) (lf 4698177544) (lf 8781695141208057757862) (lf 3244383))) (node (node (node (lf 13355786375) (lf 125358553464916) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 14295916691) (lf 9445818464106941382832)) (node (lf 117110136283269) (lf 106115288703145) (lf 68725718605909) (lf 139105067180253)) (node (lf 125905692598437) (lf 106115557105825) (lf 123709890961617) (lf 3244321)) (node (lf 1417261) (lf 3984911095072614285324) (lf 68727060930637) (lf 3342703))) (node (node (node (lf 79174032212100) (lf 131956697071716) (lf 79174032212100) (lf 79174032212100)) (lf 12282405043) (lf 990910679573217476) (lf 2056419)) (node (lf 1270064576834265106) (lf 106115557187765) (lf 139103053766869) (lf 572024230805094462)) (node (lf 56628540203047) (lf 55531042086981) (lf 15436906723) (lf 3326251)) (node (lf 15906218125) (lf 7449731143) (lf 130307497500845) (lf 1490998)))) (node (node (node (node (lf 9798992004) (lf 100067638165556) (lf 9798992004) (lf 9798992004)) (lf 16040452239) (lf 7583965261) (lf 140203907735727)) (node (lf 7674566190327676371080) (lf 828761849185206420) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 999887088542466190) (lf 11732696719070832541742) (lf 15101321435) (lf 141304224686273)) (node (lf 22542605918217) (lf 127008023109831) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 91880723694654925561987088) (lf 1080978823360118928) (lf 508967238280806448)) (node (lf 12013756563) (lf 101717107859607) (lf 14832853203) (lf 17114816731)) (node (lf 29140078370853) (lf 17114325167) (lf 53332690051153) (lf 3211529)) (node (lf 8560118009301034123428) (lf 181425459019852) (lf 132506789404901) (lf 3162467))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 1744981) (lf 974899)) (node (lf 47832446984211) (lf 1531963) (lf 68725987057749) (lf 139104127525053)) (node (lf 99517413499013) (lf 9445602264933595545776) (lf 141302345474209) (lf 3309861)) (node (lf 3020201997) (lf 14027432077) (lf 68726792429613) (lf 3309947))) (node (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 990910679573102740) (lf 1859763)) (node (lf 2214813717) (lf 139101174472885) (lf 139103053717709) (lf 140204578824415)) (node (lf 10847144912193109417990) (lf 125908377247941) (lf 59380406698052) (lf 3309873)) (node (lf 4228259887) (lf 4058707078566841466894) (lf 1135037413527748780) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 26941189333009) (lf 6510223377) (lf 131407143362735)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 14564376788) (lf 1144050110474928310)) (node (lf 999903581216882830) (lf 106115691372719) (lf 140202833862863) (lf 1157564758318907584)) (node (lf 22542538801160) (lf 117661570228358) (lf 531481387455791142) (lf 3293515))) (node (node (node (lf 1543577607) (lf 123158187999296) (lf 1543577607) (lf 1543577607)) (lf 132503030849705) (lf 5839167571) (lf 132507192107217)) (node (lf 3556941843) (lf 9076653869361651925158) (lf 16846151899) (lf 2072701)) (node (lf 55528088969221) (lf 4362584096) (lf 53332622934048) (lf 3162391)) (node (lf 8560118009301034107016) (lf 14631420108) (lf 131957033582820) (lf 3178861))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 8855301943827363070096) (lf 50583239802900) (lf 811091)) (node (lf 12282159251) (lf 12819341499) (lf 8389402717) (lf 1139548160517701820)) (node (lf 1026915284316102788) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3260711)) (node (lf 12685025453) (lf 15906611405) (lf 139104396091621) (lf 100065222246416))) (node (node (node (lf 9731956871) (lf 139654889193596) (lf 9731956871) (lf 9731956871)) (lf 3557179428) (lf 52232641372183) (lf 1040503)) (node (lf 6241394709) (lf 1135012671898730668) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 100616656707719) (lf 125358017388676) (lf 130307497681093) (lf 3277119)) (node (lf 7449468967) (lf 14027448463) (lf 62129856897071) (lf 2064508)))) (node (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 26941055115281) (lf 132506252353743) (lf 1144045712428351662)) (node (lf 5570207763) (lf 279253416822489110) (lf 6376104027) (lf 8389615675)) (node (lf 6510092321) (lf 140200686117039) (lf 14967070935) (lf 3195139)) (node (lf 101716705222823) (lf 4765294601) (lf 128108608413863) (lf 3277139))) (node (node (node (lf 4764917767) (lf 138551351017536) (lf 4764917767) (lf 4764917767)) (lf 106114751766697) (lf 5839151123) (lf 9445818464107210014928)) (node (lf 5704425477) (lf 9076653868811560468630) (lf 1810525) (lf 8389607516)) (node (lf 10773132750418941878276) (lf 106115691389105) (lf 123710025212065) (lf 3326231)) (node (lf 1433773) (lf 7315529805) (lf 1941613) (lf 3211631))) (node (node (node (lf 2751602697) (lf 131956428636256) (lf 2751602697) (lf 2751602697)) (lf 3557187603) (lf 121510599237829) (lf 2056439)) (node (lf 14429642887) (lf 16845889723) (lf 8389369933) (lf 69827243532351)) (node (lf 56628003282983) (lf 5167947781) (lf 1859683) (lf 3195179)) (node (lf 11611185293) (lf 5436465223) (lf 139104396091565) (lf 131951059927056))) (node (node (lf 11745222791) (lf 103915996995749) (lf 531472590289027094) (lf 8523800679)) (node (lf 10805797015) (lf 69823350956091) (lf 69825498701903) (lf 9408965512754617893054)) (node (lf 127005875364007) (lf 5302181895) (lf 130307497435301) (lf 3178821)) (node (lf 11879702695) (lf 16040845519) (lf 69826438291503) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 7583965263) (lf 132507192058063)) (node (lf 26940249612297) (lf 103915996881045) (lf 9076798002144061571270) (lf 7986667575)) (node (lf 14966595735) (lf 69823216672815) (lf 12913288357382577635406) (lf 141304358904001)) (node (lf 1035927981531652230) (lf 47834057990151) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 11074117765) (lf 125356540198966) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 132505178579089) (lf 62129722499121)) (node (lf 14161191059) (lf 101717107957927) (lf 8255135771) (lf 17114833147)) (node (lf 15101075617) (lf 12819292335) (lf 17114587343) (lf 3326211)) (node (lf 128105521225897) (lf 5369282568) (lf 9076843046387410583718) (lf 3277151))) (node (node (node (lf 10134610055) (lf 126458065109076) (lf 10134610055) (lf 10134610055)) (lf 132503030833297) (lf 14698602707) (lf 9445818463007429755056)) (node (lf 98966046916740) (lf 101717040857256) (lf 6241869909) (lf 139105067180221)) (node (lf 99517145063557) (lf 141300197728417) (lf 141302345474265) (lf 3178789)) (node (lf 3288703013) (lf 14027432133) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 92368171745412) (lf 138553766936676) (lf 92368171745412) (lf 92368171745412)) (lf 12550840499) (lf 990910679573217428) (lf 2056403)) (node (lf 14698111123) (lf 139101174472891) (lf 123709890928845) (lf 572024230804963390)) (node (lf 56628540137479) (lf 46734412128261) (lf 1876069) (lf 3178801)) (node (lf 8707709976289488437388) (lf 5302181903) (lf 139104127393965) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 5436448785) (lf 132507191861423)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 999903581619568790) (lf 106115691405495) (lf 123710025162959) (lf 141304224555201)) (node (lf 26940786663433) (lf 118211393151111) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 1080987069898670224) (lf 62129789599792)) (node (lf 14161240211) (lf 100617327796375) (lf 16846135515) (lf 17114816699)) (node (lf 55528357437477) (lf 1581121) (lf 53332690051105) (lf 3326217)) (node (lf 8560081976655523119240) (lf 1695949) (lf 128108608659625) (lf 3228003))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320616) (lf 51132995624981) (lf 1007715)) (node (lf 47832446984199) (lf 8254906427) (lf 6510321749) (lf 1153060609606910172)) (node (lf 125906229502117) (lf 9445602264933595545760) (lf 141302345441489) (lf 3326245)) (node (lf 7315234853) (lf 14832738501) (lf 13429734148748914294828) (lf 1179664))) (node (node (node (lf 112161729937549) (lf 139653412798566) (lf 112161729937549) (lf 112161729937549)) (lf 837769598330101906) (lf 1761367) (lf 1728691)) (node (lf 6241394715) (lf 139101174472877) (lf 1008927827197329612) (lf 140204578824383)) (node (lf 100617059377319) (lf 125907840311429) (lf 59380406698020) (lf 3326257)) (node (lf 7449485359) (lf 14027448519) (lf 1957999) (lf 1867876)))) (node (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 62125695688745) (lf 7583965201) (lf 140203773255855)) (node (lf 1204243) (lf 34638307680279) (lf 15034163414) (lf 2056315)) (node (lf 1318945) (lf 12953575607) (lf 15101321423) (lf 1157563658807279808)) (node (lf 26391030841352) (lf 126457663250566) (lf 531485236082032678) (lf 3342667))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 106114751783057) (lf 6107603027) (lf 132507057856721)) (node (lf 5704425491) (lf 9076653869361651925142) (lf 14698569883) (lf 68727732019293)) (node (lf 29140078338053) (lf 35738289045536) (lf 53332622835744) (lf 3211543)) (node (lf 385069) (lf 1679437) (lf 128108541542568) (lf 3244397))) (node (node (node (lf 1140924423) (lf 139652339056726) (lf 1140924423) (lf 1140924423)) (lf 1466419) (lf 46734747664404) (lf 811059)) (node (lf 14429642899) (lf 12685107355) (lf 68725718556749) (lf 1153060608667254972)) (node (lf 1368103) (lf 1613893) (lf 9445746397716005126304) (lf 3309863)) (node (lf 11879686285) (lf 14832738445) (lf 132507057823949) (lf 105562780467216))) (node (node (lf 11745239183) (lf 3557179412) (lf 531476438915366982) (lf 974951)) (node (lf 17593931038732) (lf 1135011022429913260) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 127005875314855) (lf 1630279) (lf 130307766132933) (lf 3309887)) (node (lf 4228243471) (lf 14966972615) (lf 69826572574799) (lf 2080894)))) (node (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 62125695672361) (lf 123709085573265) (lf 1974385)) (node (lf 1812127763) (lf 531458844581576742) (lf 8255152219) (lf 8523833435)) (node (lf 53330676293649) (lf 17114341567) (lf 17114587355) (lf 3227907)) (node (lf 128105521160359) (lf 5436399625) (lf 131407143297191) (lf 3293523))) (node (node (node (lf 4765048839) (lf 139650862661696) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 12470404365078758055954) (lf 9445818464107210014896)) (node (lf 5704687637) (lf 106115288719541) (lf 53332555817045) (lf 8389492828)) (node (lf 10773348923201055662084) (lf 141300197744801) (lf 123710025179345) (lf 3244315)) (node (lf 1532077) (lf 6241755205) (lf 68727060930661) (lf 3244399))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959873587) (lf 121510599237781) (lf 2023651)) (node (lf 14429905047) (lf 12550824091) (lf 105181121531399715726983244) (lf 69826975227999)) (node (lf 30239321546759) (lf 6778691653) (lf 6913040483) (lf 3244331)) (node (lf 15906218149) (lf 6376005711) (lf 132507057627309) (lf 139647641436176))) (node (node (lf 113811198697607) (lf 103915996995733) (lf 531476438915268630) (lf 8523800663)) (node (lf 10805797007) (lf 35738356211759) (lf 69825364451415) (lf 141304359002353)) (node (lf 127005338427527) (lf 6912925767) (lf 1062977070778040516) (lf 3227973)) (node (lf 12819243183) (lf 16040714383) (lf 13503521126143398363182) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaea43bc37f08ed 0xada159c2b30cc6 0x1a6437342bb84ca 0x21ee21a847a90f3) (w 0x21f635c865108a5 0xc4e189831d0385 0x21fe32586510dcd 0x11e623f864b08f1)) (q (w 0x11fe2ca86570545 0xa7a440c37f08f1 0x4fc0dd830702b2 0x1c6c39087470ebe) (w 0x1a0400287190e3e 0x198c33685a29107 0x221e2f886e4910b 0xa3c0a481430bd1))) (q (q (w 0x2226337845b07a2 0x222e33086670de5 0x119c2ea802d06e9 0x110c35486cf08ca) (w 0x223e32982a0911b 0x2246326865908f5 0x224e367866708cd 0x1b3a44ac2590541)) (q (w 0x10d422a48978d4e 0x226e34c86bc9133 0x227614781a30515 0x12262448661091d) (w 0x123e136826b01d5 0x225a3aac7c10ea9 0x1fdc3fa87e70e06 0x206c2ea8814913f)))) (q (q (q (w 0x17543f748a19032 0xc4418d81c29147 0x229e2af8590914b 0x22a635387030da5) (w 0x20dc455c5d5112d 0x22b641e883f1076 0x202c40488ab1005 0x228c44f48ab900e)) (q (w 0x1e3a44fc7f50fe6 0x1a9c36948af8f96 0x22ce17688a89163 0x22d63f387f50fee) (w 0x1c0435382f10da5 0x22e619681c2916f 0x15c245dc32b0565 0xcac15b48bd8caa))) (q (q (w 0xb0c3f348bf8d1a 0x392460c7e50fc2 0xada168c4a705a2 0x1a6437144a78d26) (w 0x231612c82789187 0x11dc463c6510dc5 0x1f8416287e69193 0x233634c86e49197)) (q (w 0x1b9a467c6a70da1 0x1c0445848d18602 0x235633a86e491a7 0x70a46bc73701a5) (w 0x4446248d9847a 0x7cc14f48db8026 0x92c1aa41f383ee 0x23762ea86d683ef))))) (q (q (q (q (w 0x1b9a46fc6690da1 0x1eac3ca48e18cea 0x238e0dd83ad0ec6 0xb9c177860d0385) (w 0x30c134828a91cb 0xf9c1f588c891cf 0xfae125834c87cf 0x1d92464c2ed0da5)) (q (w 0xada3b2c1bb0e52 0x10d422b48e98d1a 0x23b618f811291d7 0x70a477c6570ae1) (w 0x1f1c39c48f18d56 0x1cf6394873c8e73 0x1b5a479c1d30385 0x5bc15948f58bb6))) (q (q (w 0xc8e19181c291ef 0xada47cc5bf0fdd 0x1a7c37348fb862e 0x198433782b891fb) (w 0x240635484ba91ff 0x115a481c4eb0aa5 0x1d8c0dd49058cb2 0x241e27488d28ec7)) (q (w 0x1912484c5f10dd5 0x17c42c8490b8496 0x1464476490d8abe 0x1a4c15c48ed824e) (w 0x244626a86bc921f 0x1af2489c1170671 0xc0414f4915897a 0x1ac433849178d02)))) (q (q (q (w 0x246632c82768d63 0x246e1d688af0f79 0x4ac0c9491d8bfe 0x24861ab83a2923f) (w 0x1f3a491c6a70de5 0x1f1c38f492580ba 0x24a6002875f124f 0x15fc2c181df0bd5)) (q (w 0xba417881c29257 0x144938790925b 0x96413a4927875a 0x24c63e38790925f) (w 0x11da499c64f0add 0x24a49ac67f09f6 0x17842c04937822e 0x24ee12c829e9273))) (q (q (w 0x1ca4393493d8d02 0x1ca613480b08e4f 0x24fe22986550ad9 0xc844a0c1db0385) (w 0x99415d828d0516 0x251613586709287 0x70a4a3c1330325 0x1a6435c494984d6)) (q (w 0x24f6180893c9297 0x11524a6c6a90ce1 0x2546267894f817e 0x20da4a9c1330ae1) (w 0x1a1c23b495586be 0x209c2df882a92af 0x255e21a895692b3 0xed24adc4130a71)))))) (q (q (q (q (q (w 0x191431f83ef0bbe 0x19140ec863c92bb 0x258631e85ed12bf 0x1aea4b1c6af0385) (w 0x188c35d49658b8e 0x25a620c853692cf 0x1ae24b5c35f08a5 0x1c7c002496d8b7a)) (q (w 0x7f41a6471f8e42 0x196422a4721840a 0x7f41a8496f84f2 0xf2c2f64971840a) (w 0x1ac22f6c63f0c8a 0x1d943e246b1888e 0x25d61af882692e7 0xada4bbc3c10d71))) (q (q (w 0xa224bcc17d1292 0xb74338497b84ca 0x5f40e1897904d6 0x25fe0b981c292fb) (w 0xe9a4c0c2f90dc9 0x24a40dd49838826 0x1af432982769253 0x261e20983a2930b)) (q (w 0xa7a3afc75f0375 0x193c2b649898cae 0x1e463c883ac9317 0x1af24c6c2e50385) (w 0x2646229898f8ca2 0x16024c9c35f0745 0x8403349958bca 0x26660ed828a932f)))) (q (q (q (w 0x1602056c0ad04dd 0x194c373499b8bc6 0x267e2658452933b 0x1c6638d87190009) (w 0x14d238dc4cf08a9 0x32c23c49a1899e 0x269627985349347 0xa724d3c6a70de9)) (q (w 0x25ca14ec2a50c9a 0x1b9c0fc85ff05fa 0x12f423342a58dc6 0xdc42c149a98166) (w 0x26b632c847c9357 0x26be0f182d905e9 0x1bf24d8c5bf0d71 0x4cc0ca49b38656))) (q (q (w 0x26de11f8094936b 0xada4dcc6530d79 0x13ec40549bb84ae 0x9b433847ff8ffe) (w 0xc9437e49bd888a 0x27062678898937f 0x9da468c68111a1 0x110424549c3817e)) (q (w 0xb8416f8670938b 0xeb445787a285c3 0x26fa283c507115f 0x81c04149bf8d5e) (w 0x271e065847c8107 0x11da4e4c2250671 0xbac4c649cb8ca2 0x27360ed82f4931b))))) (q (q (q (q (w 0x11a24e7c35708d9 0x45c19a49d18882 0x275626d86bc93a7 0x9e44ebc6570add) (w 0x276e26d889893b3 0x277632283cb0c7d 0x11f44efc6550b21 0xd3c11b898c93c3)) (q (w 0x90c18949e386a6 0xa224f2c34f06aa 0x764368866903a6 0x27a62f886e293cf) (w 0x70a4f5c4db08a9 0x143c24349ed8c26 0x364224848c93df 0x22f422b49f18d26))) (q (q (w 0x144437b49f386be 0x1bda4fac6930632 0xd5c2c249f78a32 0x27ee2af859293f3) (w 0xa224fec69913a9 0x27fe0df826702aa 0x280602780510571 0x238a501c3f90c35)) (q (w 0x1652502c5fb0bfa 0x158c2d14a078caa 0x282e11c83529413 0x2292506c64f0b21) (w 0x283e1a78355048a 0x1562508c5130ab1 0x1aea509c41d0a1e 0xddc2d54a158b7e)))) (q (q (q (w 0x273250cc5ef142f 0x2736146828b05aa 0x286e02e84170751 0xd3c1aa82431149) (w 0x287e03b820e943b 0xc3c18a82450385 0x1652510c34f06aa 0x1642511c55f06fe)) (q (w 0x281c23e4a258bde 0x28a62f786e2944f 0x322515c3770b29 0x28b638786d309d2) (w 0x21e2517c30f0385 0xc6415a4a318cea 0x124c4e24a338d1a 0x7c0108290938b))) (q (q (w 0x27d638489f4946b 0x28de1bf8a0708ed 0x814158804d0305 0x28ee2ea86d09473) (w 0x11f2484c6751211 0x7fc4794a3d86fe 0x28fe02285a691e7 0xa2c148826711e5)) (q (w 0x19e443d4a4186aa 0x290e2f888c290f7 0xa32522c66d0511 0xf2c2ad4a478cda) (w 0x1c9e39380049493 0x2632525c05d0751 0x105c3184a4d8472 0x29460c082b8949f))))))) (q (q (q (q (q (q (w 0xd541a983151319 0x29561bf859694a7 0xa32191c3290645 0x82415a4a5782a2) (w 0x1a9c19486f514b3 0x81415c43298d1a 0x70c52dc2650576 0xaea52ec65d0d56)) (q (w 0x26641464a5f8d22 0x55c17c82b29333 0x298e2f8862a94c3 0x1f72532c5ef0df9) (w 0x19c23eec227044a 0x7f41594a6785b2 0x29ae2af859494d3 0x29b62de86970da9))) (q (q (w 0x250a537c1d3049d 0x1a0c511494394b6 0x1f3c11487f29447 0xc6434682ba94e3) (w 0x994194892c94e7 0x29d64b186f48653 0x29de02180490115 0x29e609388a506a5)) (q (w 0x119a53dc4170f9d 0x80c4b14a7d89d2 0xbbc17381c294ff 0x2a0e05f89ea9503) (w 0xbde0de81c105ed 0xd4a542c5630b41 0x20ea534c31514d2 0x258a543c7d70452)))) (q (q (q (w 0x2a2637d86f70c1a 0x24c61d689310efd 0x18144df88b91511 0x29345104a8b8d12) (w 0x9141aa4a5394a6 0x19942c24a8d85d6 0x1bda548c6cf151f 0x2a4e4b181c3064a)) (q (w 0x29061768a41069d 0x1be637c865d0df5 0x55237dc35f10cd 0x20a54ac02703ba) (w 0xb7c05640838092 0xb7e36389ae815b 0x21da4d7c2bf14e5 0x19f44434a738d06))) (q (q (w 0x279e17889e6910f 0x28724bcc69112f1 0x14041f34a1d8246 0x25f6348897c87cf) (w 0x1251ec6831479 0x1c7400247258e4a 0x1639180048e3b 0x6ea391c75b0375)) (q (w 0x1d840dd475b8eba 0x98e3b882628377 0xeb23aec78d0759 0x1e4c1d647618f1e) (w 0x1e363ca83ac8ee3 0x10fa1d6c7970759 0x1e7421f478f8f3e 0x1e4e3d78560887f))))) (q (q (q (q (w 0x15823cac7b30ac1 0x1eb42b047978f62 0x1a963e686a48ac3 0x1c8a39ac7c90e69) (w 0x1f243ae47238f92 0x15863e485608ebb 0x1c723a4c7cb0e91 0x1f2c3ad471d8f96)) (q (w 0x1d863e587608eb7 0x1d4a3a5c7c70e95 0x1f1c3bf47538f8e 0x1e1e3e387868eff) (w 0x123c9c7c70f25 0x1f040dd40058f82 0x1dc63e087708377 0x1e223c0c7ab0f01))) (q (q (w 0x1eac3d447898f56 0x1c963d587248f3b 0x1e3a3c6c7ab0f19 0x1dec3bc478f8f56) (w 0x1d3e3bd874e8ef3 0x1cba3acc77b0eb1 0x1dec3b7472f8ef6 0x1dee4bc82b28edf)) (q (w 0xf9a3cfc3b11119 0x4cc4ec43e78cfe 0x1eae09985728f53 0x1eb609988ef04e9) (w 0x1ebe12e825b1251 0x1ec613d82770262 0x5dc3d9c6910b4d 0x175c211863c8f83)))) (q (q (q (w 0x1f260f186d28f8f 0xbd414547cb8bd2 0x1f3633486af1332 0x23a2446c25904ed) (w 0xd5c23449798646 0xf0447149d98866 0x2a5e2b785710396 0x1c7a54cc37f102d)) (q (w 0x11ec23c843d0702 0x20642f888169537 0x2a7e0a3828c953b 0x5d40064aa184ca) (w 0x1f2c36748ff91fe 0x2a8e20e85528f97 0x29fa552c3570ad9 0xd3c37b86f903aa))) (q (q (w 0x1a2c292831f06a6 0x2a9e099827494ff 0xd3c11b8243145d 0xc541a94a2f86aa) (w 0x28bc54082371553 0x2aae1ab846a945f 0x2ab650a8653154d 0x1a5c2d585ef0dc9)) (q (w 0xac1444aaf8cca 0x70c4ff82671563 0xd541a789e703fe 0x193c35c49ff9482) (w 0x104c1d44ab38ade 0x2ade2088538956b 0x1954148812b0ae1 0x2ae622c84530166)))))) (q (q (q (q (q (w 0x9da55dc1df0bd1 0x7644784905920a 0x24a2478c6d70da6 0x1bda55ec15d02c6) (w 0x17bc3154abf8d4e 0x27fe17689fe9583 0xa2c01581df02a9 0x1b5c36986690512)) (q (w 0x90c11b81c29587 0x17c40b08592958b 0x13dc47e4ac78abe 0x102420883ac91fb) (w 0x12a634f84a89593 0x1232565c6690da9 0x5844fd4acd8cce 0x2b461138338959f))) (q (q (w 0x249a569c4cf0a71 0x174a56ac1350b82 0xa8256bc78d0f72 0x37c47d4ad984c2) (w 0x23ee3498265057e 0x14d225fc4bf08a5 0x149455f4adb89ee 0x2afa56fc68b15bb)) (q (w 0xc7c4174ae18d16 0xafc4bd4ae3862e 0x2b9e1ea85e895cb 0x19641504ae98da2) (w 0x2bb633b859095d7 0x2bbe059812b051d 0x2b82578c6ab0da5 0x2bce3818525063e)))) (q (q (q (w 0x55256dc4c315b5 0xf4c03841d383a6 0xf44017837495eb 0x2be60b0859495ef) (w 0x2b1a57dc31f0df1 0xf543694ac78d02 0x29b653686e295fb 0xa8a57fc653053d)) (q (w 0x1c0c55f4b0182be 0x2c162de86289607 0xd2a583c31f06a1 0xafc15b4b09857e) (w 0x2c2618b8b089617 0x2852586c5bf0ad9 0x6ec3ba4b0f8d32 0x189c29c4b118616))) (q (q (w 0x2c5612f865a9627 0x1bf258bc69d0d79 0x5742c94b198d16 0x7bc3724b1b8bea) (w 0x7bc3754b1d83da 0x1c0c4674b1f83da 0xa3c13282c89643 0x1ed42e84b238522)) (q (w 0x2bfc58e4b258eba 0x2c1a57fc1ed03d6 0x1c8c3b34b278e0e 0x2ca600c85728ecf) (w 0xa7a3ccc75d0f31 0x72c2e84b2b8316 0x99415f828a965b 0x2cc61938a1e965f))))) (q (q (q (q (w 0x2afa599c6ff1245 0x1bfc5704b358656 0x2ce6104892c966f 0xc641a682eb1511) (w 0x165259dc707057e 0x3640064b3d8cae 0x7ac14e4b3f81c2 0x7b414f4b4183da)) (q (w 0x172c1b2893e9687 0x2c9e0918b26968b 0x16525a3c525107d 0x7ac4fd4b49807a) (w 0x18144364b4b83de 0x2d3e2af856e969b 0x2d461f183e90b21 0x2d225a9c2ed165d))) (q (q (w 0x149437b4b498076 0x207c353832b0d16 0x21d25aac83d107e 0xbe414f4b578a4a) (w 0x2d6e167830a96b3 0x15b25aec6050c89 0x4d45944b5f8abe 0xafc176897a9653)) (q (w 0x2d8e06f82bc96c3 0x19a43694b658d26 0xbb45b4c28f16cf 0x2db63b287ba96d7) (w 0x1a844704b2d965a 0x1c0c41d4b6f85fa 0x1c344394b718dfe 0x21d25b8cb71107e)))) (q (q (q (w 0x2dc4438883d0e0e 0x2dce1e1856c96e3 0x2d225bac6050df1 0x11aa5bbc6770abe) (w 0x19dc5354b798882 0x1a2c37f8adc94d7 0x2dee1f086e295bb 0x1aea5bec4fd0a6e)) (q (w 0xbf419a4b7f8b9a 0x1adc2b4865a9703 0x2e0e4c586ba8d6f 0x32585c2651615) (w 0x24cc5bf4b85805e 0x5c0ca4b878b9a 0x2e2e0e586be9713 0x1bdc37e86050e2d))) (q (q (w 0x2e3e1ab8b78971b 0x2c2a4fdc67713f5 0x60415e4b918d26 0x2e5617c86e69727) (w 0x15ca5cbc4f30911 0xef449f4b998256 0xddc5cb4b9b8772 0x2e763df85fe972f)) (q (w 0x13c25cfc6a10dc9 0x248a5d0c469079e 0x17744674ba38c16 0x17bc4c04ba585e2) (w 0x181c1c684009303 0x2e9e29180790842 0xaf2458c6ff1161 0x21f25d4c0cb02ae)))))))) (q (q (q (q (q (q (q (w 0x173a5d5c3b9077a 0x17fa5d6c78d0f72 0x133429a4baf8f8a 0x2ece34d86bc9763) (w 0x2ed6109821b0ec5 0x168a5dbc303066d 0x2b3a5dcc60902fa 0x1bfc5d24bbb8cf6)) (q (w 0x2cec1228a88977b 0x2cee383868d0632 0x1b9c374867d0bfd 0xc363ba830c977f) (w 0x1bda5e0c4990915 0x1bfc5d28bc38646 0x11042484bc58d4e 0xbf43508bbe978f))) (q (q (w 0x2efe3b088e30f7a 0x1ba25e4c43708a5 0x2342374c6eb0c92 0x2a22375c2a10ca6) (w 0x29d25e5c7070626 0x1c1c12282390626 0x934091835094eb 0x2f3e18282a0979b)) (q (w 0x157c56783e50b29 0xdd2567c1610d0a 0x30c2338469079e 0xecc2784bd18012) (w 0x2f5635586d097a7 0x2b84491820b1525 0x17743684bd7974a 0x65a5ecc1c3125a)))) (q (q (q (w 0x135429a415b82b6 0x1bcc33285a097b7 0x2f7e1968a8897bb 0x1e32515ca2b0921) (w 0x1e425f0c4fd09ee 0x12fa5f1c4fd09ee 0x1a0437244bf886e 0x2be63428af897cb)) (q (w 0x18c245fc0df117d 0x12f429a4be78b7e 0x2fae1fc86fc97d3 0x2fb612282390385) (w 0xc4a5f7c4150a6d 0x19a41464ba5974a 0x32c1bb849097e3 0x2fd6266882c97e7))) (q (q (w 0x2fde26685bf127d 0x32375c6810dd5 0xc043754bf98186 0x2ac6558828a8dd7) (w 0x248c5fdc20b0c31 0x32c14e4bfd95c2 0x11240064bff8912 0x300e13288be9803)) (q (w 0x258c0e183250de9 0x2582602c2470476 0x13b444b49618c16 0x1dc0484c078bb6) (w 0x183419686f49813 0x301660286449817 0x254046807714dd 0x118e231828e94df))))) (q (q (q (q (w 0x10141d183e30a6d 0x303e1e88374981b 0xa7a608cb510a6d 0x304e34282ff02ca) (w 0x164260ac1670545 0x304460bc3e107ba 0x24c00e80909823 0x306e0b782b49833)) (q (w 0x4f260ec51b090d 0x17bc2c94c1f839e 0x1af434b864f0dfa 0xfe41cb4c218cee) (w 0x309627083b49847 0x12141ca4c2789ce 0x342242c04f07ee 0x5aa614c0050e76))) (q (q (w 0x740384c2b819e 0x268200ec0910126 0xc0419a4c2d823a 0x30c606582b2985f) (w 0x269a521c67d1485 0x1c2c3674c338d1a 0x8ac2de8a4e986b 0x30e6274846c986f)) (q (w 0x2aa261dc5d50d9d 0x28841738a8117da 0x30f61af89909443 0x2e0a528c69114a1) (w 0x31061af8c3f8b7e 0x29d6344860514e9 0x28fa621c35f0749 0x16f42b64a3f8086)))) (q (q (q (w 0x311e38189a6988b 0x14da510c70d1441 0xfdc1cb4c498826 0xdec2c84c4b8916) (w 0xc4c1a74c4d8be6 0x45c4d24c4f951a 0x31461bf83a2934b 0x11ea629ca470b05)) (q (w 0x178c36a4c558cf2 0x17e435088e298af 0x11dc37486e707ca 0x316e35086e698b3) (w 0x31762ec814f0b01 0x160262fc4130a65 0x19fc43c4c618ac6 0x29661058a5898c7))) (q (q (w 0x354632c0db0019 0x31a6220848c98cf 0xaca635c0c517f1 0x8443154c6d82ae) (w 0x31c62fb86e298df 0xde41f3c3e707d9 0x19f44f443ed8bee 0x48c562834a93d3)) (q (w 0x31d627486d698e7 0x1162517c129145d 0x2e2c19c4c7786be 0x235634c88d498f3) (w 0x31ee24e84a108a9 0x7da63ec4db08a5 0x19ec15041f7858a 0x158c3384c7f84b2)))))) (q (q (q (q (q (w 0x119401684669903 0xa2c1348b849907 0x1b92642c46b0522 0x47429a496792ce) (w 0x322630686f8990f 0x1be4645c20d0225 0x23ae05f88ea991b 0x1c2c647c4290aad)) (q (w 0x1a2430286f29923 0x325608e83349927 0x182c64bc5150df1 0x326e12c89c29933) (w 0x1be264ec57d08d5 0x149c37c4c9f8a32 0x1b42651c60b1943 0x32962f186a705de))) (q (q (w 0x1562653c6a71815 0xfdc2464ca9883e 0xf3c234448d8916 0x2e842334cab88ce) (w 0x32b634c88d09743 0x32be243804f0915 0x32c606e838f0911 0x16840bf83fd0c35)) (q (w 0x3742484cb38b4e 0x32de2ea8580996b 0x2fee3798bfb0ded 0x1242447c67b111d) (w 0x12e40754cb9871e 0x100c2994cbb8d56 0xa2c0d2828e997b 0x32fe08c8336834b)))) (q (q (q (w 0x330632e8667195d 0x2352524ca490dad 0x14642ab4cc38be2 0x331e1258646998b) (w 0x2f52664c1190671 0x7fc3214bd58baa 0x33362b185829997 0x2322480c5091201)) (q (w 0xc041994ccf8e1e 0x142c35684ba99a3 0xfc41f986f899a7 0x335e657800c99ab) (w 0x119466cc6670d9d 0xa8266dc3c70796 0x18ba66ec2590602 0x17aa66fc22b082e))) (q (q (w 0x111c6574ce183c6 0x3396113862e99c7 0x329a673c73901a5 0x1bfc5eb4ca78dfe) (w 0x33a6307863e97af 0x16da675c11d0671 0x182c3224ced8312 0x33c61cb848699df)) (q (w 0x122a679c4cd08a5 0xcac15e4cf5888e 0x33e6201855699ef 0xaf267dc70b11b9) (w 0x1bfc3674cfd8d26 0x26ca67fc6a70baa 0x13a423249b38d1a 0x13a438088969a03))))) (q (q (q (q (w 0x34160bb82b89a07 0xa32683c67908ed 0x17bc4d34d0984ca 0x14545d14d0b8d1a) (w 0x33de3468cf69747 0x3422686c2c10515 0x2582687c2c10292 0x258638283af083a)) (q (w 0x122424583931801 0x2644944c018d1e 0xa7c60982a305f6 0x344e101861a9a23) (w 0x34560a482670511 0x6ca46cc23111b1 0xad268bc173046a 0x10d423e4d198d22))) (q (q (w 0x347634485a09a37 0x347e1e1849d0759 0x238a4a2c6911289 0x54a690c305060e) (w 0x7d40b44d23805e 0x1f02692c5910b2a 0x49c53f4d278ac6 0x13344c84a7f8e12)) (q (w 0x34ae0f280909a53 0x34b622280c30e51 0x240627184471201 0xc844968c570385) (w 0xb6c0754d2f864e 0x30ce1918c329a63 0x1b3c0f182d50385 0x1c9c68f4d338da6)))) (q (q (q (w 0x1af413b86bb002e 0x1ebc13b4d3584ea 0x1a2c2238c1c8f5f 0x34de34c8910983b) (w 0x96412e801b1851 0x34e6228827704f6 0x349a69dc5e50b09 0x2c0409f4d278b5e)) (q (w 0x1d7c392874b019e 0x73c35f4d3d8ec6 0x8341ff86189a7f 0x34fe69f82749a83) (w 0x33c151803f08f9 0x2a7e0628a9e9a87 0x28225edc11d17b5 0x231c23d4a0982fa))) (q (q (w 0x13ac2f486d0918f 0x351e0a7899a9a8b 0x35263028689134d 0xce2589cb130671) (w 0xe8a6a5c22b023e 0x12f42994d4d8782 0x17bc27986f89a9f 0x354e1e883729aa3)) (q (w 0x1bf46aac6670921 0x3566333848a9aaf 0x356e34c84fb0dc5 0x1bda6aec4d50a71) (w 0x18142f64d5f8d12 0xb9468a45ed8e0e 0xe6c2994d15858a 0x26341898a0a9ac3))))))) (q (q (q (q (q (q (w 0xe52505cc4f151a 0x358e2d18c4f87f2 0x1f026b2c5ef0c51 0x9ac15a4d639ac6) (w 0xf640f285e89acf 0x35ae333846a9ad3 0x156a6b6c0b3139d 0x194449a4d6f87e2)) (q (w 0x28225becb7d07ba 0x28644634a098d22 0xad4065866d08f2 0x286627d86910566) (w 0xa8a6b8c1d90bd1 0x19ec49d4d738cf6 0x35de01783729aeb 0x35e62ed84230c8d))) (q (q (w 0x1562524c4eb1491 0x124c53e4d7b8852 0x1a5c37b4d7d8882 0x360625e8c829aff) (w 0x31226c1c0b31189 0x1c0c6524d8589e6 0x352637f8d48994b 0x2c9a550c2c11541)) (q (w 0xf2466d4b27849a 0x345e2d88d1699b7 0x1f323cfc4e50f3d 0x135c5a247cd8d4e) (w 0x361e5b888ac968b 0x2f12529c2bf14a5 0x1a0457f4bc58d1a 0x2ff63458bfc95ff)))) (q (q (q (w 0x2e92505c7071415 0x1c3c5174ba58e0e 0x278634189e0945f 0x350a68dc6791a35) (w 0x19745574d438d0e 0x2e1e0e38b86955f 0xfb25e9c3af17a5 0x19fc46343ed8a02)) (q (w 0x2e363448b8c918f 0x1aa50cc6791431 0x952034c069000e 0x10ba035c253037a) (w 0x16a2129c431075e 0x243212ac5a50cbe 0x11145e8442f8cfa 0x169633f8d5a8863))) (q (q (w 0x2eaa2d4c3bb1735 0x101c1f6490d89ae 0x2e6e3458bd687db 0x2d825d5c1331189) (w 0x157c4a94bd18286 0x2da43338c9c92a7 0x24ba5ebc6d30dae 0x1e5432d4d5b8266)) (q (w 0x362e09d82789b13 0x323a6c6c7011245 0x91c3234c8f8e0a 0x329c5494d8f8bba) (w 0x364e0b082a29b23 0x1b5a6cac5650ce1 0xf3c6bb4d9787a2 0x366e24a85549b33))))) (q (q (q (q (w 0x164a59ac68d1669 0x7bc0f689899312 0xbc2bd83749b3b 0xdfc2c84d9f9956) (w 0x2aaa6d1c55f1b43 0x11dc1d18da58866 0x1a9c3818d5e9b4f 0x1a9c34686709abf)) (q (w 0x177417886d69b53 0x36b601b81689b57 0x36be3b087a30a09 0x15b26d8c4bd0a71) (w 0x36ce32a835b0b82 0x36d606682610545 0x36de26b897708a5 0xe9a6dcc1f50c05))) (q (q (w 0x255e1bc895707be 0x14e26ddc1c70281 0x135420a8dbd8236 0x19d433d882e9b7f) (w 0x19e433d88229b83 0x24ce4998a149b87 0x27b634489ed0b55 0x15c42b681cf0ba1)) (q (w 0x35bc2aa4dc58caa 0x371e26685329adf 0x372634585110921 0x372e18b82c30565) (w 0x37360f581f50c5d 0x373e328864b18e1 0x27da6e8c4931a01 0x72c56b4dd3863e)))) (q (q (q (w 0x10fa6eac6290c5e 0x994686443f8942 0xa7c01d80d28943 0x170c4714d0d8542) (w 0x375e2b8856f0782 0x376634f84ff0dc5 0x1b926edc1250219 0x1404471488f911e)) (q (w 0x107c1da4ddd89fe 0x1c0459a4ddf884a 0x1f2c2f186ce9bc3 0x19ae335846a9bc7) (w 0x379629b83bb0a69 0x5aa4cec64d1339 0x16526f3c7250eae 0x16bc2d14de98706))) (q (q (w 0x1d326f5c56302ee 0x37be09f8ded8e4a 0x37c63af875302d1 0x326f9c4130c5d) (w 0x28d61448a3504d2 0xcbc3f088cb07d5 0x12ac1fe83b487d7 0xf545e58c471beb)) (q (w 0x2e941768b211166 0x5845114df7977a 0x1a2c3f287eb1bf3 0xfac3f88df70d1a) (w 0xbb43818ba51a92 0x12ac1da43eb8fde 0x1a246238abf0c22 0x2c8445983d50e06)))))) (q (q (q (q (q (w 0x37d455f4ba585da 0x22cc1ea8703188e 0x256a6fac2ed1642 0x18641018351022e) (w 0x28ec1f54df78fe6 0xfae17686a70e06 0xed42718df70fd9 0x37de1ea84bd05da)) (q (w 0x37ee226852b09dd 0x37f615186570b25 0x2bbc22a4dff82c2 0x232c10881610326) (w 0x1fb4093834f06a2 0xbb419784351bf6 0x2bbe33183d5097a 0x37ee3f985bd18dd))) (q (q (w 0x14d432b84750545 0x45c0b085930b2e 0x37ec1a683511196 0x2bbc3f484e90fda) (w 0xcbc2f78df70766 0xbb459084bd0e06 0x1fac34687e50ce6 0x37d41f588b30d16)) (q (w 0xed21f5cba50fe2 0x1be425586738a4e 0x22cc1ea870307d6 0xfae18f82ed1642) (w 0x12ae0b283071275 0x112434980d90915 0x2e961e78d9695df 0x1b4436b86a909dd)))) (q (q (q (w 0x23964728c469b2f 0x16f42df85850fdd 0x19a43674df58cda 0x29ee53d87f29bef) (w 0x3aa6fdc97f04a9 0x37ba700c0af096e 0x37be13a8277002e 0x380e0f181d906a1)) (q (w 0x19d4280837908ed 0x6f40e082f29c0b 0xc360dd830c9c0f 0x25ea704c13904e9) (w 0xe4c2d34e0b8582 0x13e427a87909c1b 0x384633f88fc9c1f 0x2522709c1ef0bfd))) (q (q (w 0x3856159897902de 0x385e26d80bf1309 0x249a70cc3230df9 0x2f405b8e1b86b2) (w 0xde421a89db08a6 0x1a446824e1d8702 0x2a7e1608a9e9a0b 0x37aa50bc157142d)) (q (w 0x1141ca4e1f8d22 0x388e2d685a29c43 0xe8a712ca010b55 0x2cc4ed4cf999f2) (w 0x32d61c98cb49c4f 0xa7a714c3950b55 0x58414f458b8b16 0x38b60b081969c57))))) (q (q (q (q (w 0x19dc715c2591c55 0x33406789269c5f 0x38ce08b85389c63 0x238a71ac4f318bd) (w 0x2c0754e378b8e 0x38ee34486f49c73 0x3aa71ec1270225 0x268a054c1110152)) (q (w 0x16ac71fc2bd06ee 0xb41b94e418d22 0x1604691857e9c87 0x391636e865a9a47) (w 0x311a723c0cd08f5 0x30a423e4e498d12 0x131c26c87909c97 0x4746244e4d8e3e))) (q (q (w 0x39464ce829e9c9f 0x320a6e8c4411ba1 0x37c2729c4e90882 0x193c6d04e559c12) (w 0xa3a72bc5f1110e 0x238a0d0c28b0342 0x99415a4e5985fe 0x397623a829c9cb7)) (q (w 0x238a72fc0170279 0x97455e4e6183f2 0x2cf448b4e6384b6 0x254a59ec67d02c2) (w 0x1c7446b4e6586be 0x399e098819891af 0x289e1c480cf144d 0x4f43a5c74b0ebd)))) (q (q (q (w 0x1a6c26286b89cd3 0x39b617c8c9e9cd7 0xcca737c6630511 0x2e46144e7185f2) (w 0x30c617c8c309ce7 0x19f459e8e5d1ca1 0xe5a72ec1610602 0x4ac13a4e7580a2)) (q (w 0x39e62fa88e29cef 0x1aea73dc133169d 0x13ec6244e7d8d32 0x3a0639287569cff) (w 0x14ca741c12b04f5 0x238a742c41309f6 0x1152743c5c30b82 0x12c1cb4e898866))) (q (q (w 0x3a3624984889d17 0x54a747c12b0b09 0x133461e4e918056 0x3a5612d82749d27) (w 0x3a5e27e85fb0dc5 0x2f2274cc35f1209 0x3a761af8e9b898a 0x66274fc7251769)) (q (w 0x106a750c12f0436 0xda42b847998f32 0xe245354ea3826a 0x2dcc29c4ea582c6) (w 0x2e7a753c40b06b6 0x98432d4ea985fa 0x3ab626d86b89d57 0x2b4a757c1f1032d))))))))) (q (q (q (q (q (q (q (q (w 0x57c38f4eb18826 0x89c1994eb38ebe 0x1a6c24e86b89d6b 0x3ae634e86ba9d6f) (w 0x1d7a75dc56b04e9 0xb0415d4ebd8bf2 0x3b0602783949d7f 0x2c362af835f1619)) (q (w 0x18a2761c2230665 0x3b1e3178ec58396 0x3b26350825b05a5 0x14e2265c4cb0a71) (w 0x3b362088ecb89a6 0x18a2767c75b0ea1 0x3b462e286b90776 0x3b4e1ef83e30745))) (q (q (w 0x5aa76ac0df1389 0x1a4c76a4ecf9d9e 0x3b5e26a895a9dab 0x3b6618182fd0ec5) (w 0x3b6e2f88a0d110d 0x1c9a76ec4351b6d 0x4b43d84edf86c2 0x3d419a4ee184f6)) (q (w 0x3b9625e8e849dc7 0x164a773c87f14e5 0x17c44f48ee98c9e 0x3bb608e85389dd7) (w 0x18ba777c2fb11c5 0x33c38f4ef183f2 0x3bd60b38a269de7 0x3bde0f881f90b25)))) (q (q (q (w 0xccc49d818b04e9 0x1439d4ef984b2 0xd8422c40059a1a 0x22f61af88bc9df7) (w 0x254277ec39d08a5 0x1c7a77fc9c30cb2 0xf7c3174f018182 0x170c6ee4f0387d2)) (q (w 0x1b84317862b0b52 0x3782782c2fd0606 0x3c263fa8f078a32 0x1c72785c3e308f9) (w 0x33c3934f0d82be 0x3c463808abe9e1f 0xe240cb80351a35 0x81c0c24d1b82c6))) (q (q (w 0x114a789c1130092 0x196a5b9c36516e6 0xd7c22b4f15893e 0x323a78cc4351e2f) (w 0x1c1437c4f1b8a32 0xcac6a44f1d8656 0x14047098b9e9e3f 0x1d7c790c6791db2)) (q (w 0x3c962628bb29e47 0x3c9e0b08db5124d 0x20d440f8f07107d 0x6640f5816c9e53) (w 0xac0644f2b832a 0x3ca2796cb5316c2 0xfc0ca4f2f8a02 0xbb43878ac29e63))))) (q (q (q (q (w 0x357e18f8d5e9e67 0x98a6ecc6791bb1 0x5b2131c1410372 0x36ec0a08197036e) (w 0xbb45844f359e56 0x3ce610883509e6f 0x65a79dc3b90a71 0x1a9432d4f3d844e)) (q (w 0x1d443a68f348d4b 0xeb279fc71d0e4a 0x3d0e27f8f4186b2 0x10d433c847d07c6) (w 0x35966b286fc9e8b 0x36ee0ca8dbb032d 0xce27a3c22b0c61 0x3c1c40e4f49976a))) (q (q (w 0x3d2e406881b1026 0xeb27a6c13304f5 0x13fc28086991dba 0x3d3e09c827a9dbb) (w 0x197447889710579 0x3d4638786d306a2 0x269a7a9cf070fc9 0x3d563448613065a)) (q (w 0x1d8a7abc70b10e5 0x33479a4f5984be 0xeb43a787590e4e 0x3d7628583b49eb7) (w 0xe741bf84c71eb5 0x3d6e01e83bf06f2 0x1e543a387591e69 0x3d6c43d45618ac2)))) (q (q (q (w 0xd8421a867908ee 0xd841bc89269eb7 0x11547ad84569ebf 0xd5278ccf19086a) (w 0x1fda7adc2ed0e1e 0x3d863f187f507d6 0x3d8e7758a611211 0xada7b2c1810b4d)) (q (w 0x3d9e32e8697172a 0x3da618783150385 0x16f45cc4f6b856e 0x39325b4c6d716d2) (w 0x2641bc8b99817a 0x10d423b803d1e32 0x2e22726c67910f6 0x2f46144b898022))) (q (q (w 0x19e423b803d0132 0x6627b6c87b086a 0x18a27b7c011002e 0x1f927b8c3dd07ca) (w 0x25ac3f74f7396a6 0x3dde10a875e9eeb 0x39ca7bcc12d04f5 0x72c0cc4e738182)) (q (w 0x641af8f3e9ef7 0x16142b18a989e7f 0x2d9e5b38f509efb 0x3caa7a8c25d04ed) (w 0x1eb27bfc39d06fe 0xc1462d4f8186be 0x96409688829f07 0x3e1e12683509f0b)))))) (q (q (q (q (q (w 0x3e127c4c5e30b09 0x3dcc3f14f858266 0x18142b18d1c9f17 0x3c1c4344f8d8b5a) (w 0xed27c7c82710b2 0x4c46144f918846 0xefc2638f5e9f27 0x11dc01e845508ae)) (q (w 0x3e5643d84350cf2 0xdfc7cbc78d0f2d 0x1e343524f9986f2 0x196a352c3791f32) (w 0x3d447ca4f9b8f2e 0x1a3415e4f959e32 0x87c10b875e9f3b 0x3e861e185d29f3f))) (q (q (w 0x3cfa7bbc21d1eed 0xce279fc37f073a 0x2646144fa38436 0x3e9e23b803d1f4b) (w 0x3c527b6cf6d1f29 0x4cc1df8f5f0f2e 0x964462845508ae 0x3c561bf8679086a)) (q (w 0x22a27cac1611a21 0x16127d4c7f51502 0x4c44624fab8d9a 0x1c9478a4fad8182) (w 0x3d042294f159f5a 0x33405f8f149e83 0x14645454f15819e 0x3ebe434886510c6)))) (q (q (q (w 0x3eac32f8ca71259 0x329e51d85d51efa 0x114a7bec5631f55 0x3ec60cc839d1732) (w 0x217a7d9cb9912d5 0x3ed643088131166 0x3e2167c2cf0cb5 0xccc32d812105a2)) (q (w 0x36ec044829b0532 0x2e64229839d0736 0x5040e681b700e6 0x1d1439f87331f62) (w 0x1ce392874d0e3e 0x196c5da86a31ebd 0xe741ac8dbb0532 0x1cc3a68e4d08a6))) (q (q (w 0xde4392837f0f2e 0x33c23b8f151e32 0x10d47b6887b019a 0x48407c40898cf2) (w 0x1a8c3af8f770392 0x56414c865b05a2 0xe741ac8f5f1b76 0x1cc0448b9908a6)) (q (w 0x3c641bc837f0f2e 0x10d433c84771e2a 0x1d3438f87450e7e 0x21ec06780cd0e4a) (w 0x3c9470e40739eda 0x10d41bc8fb28113 0xb4632986b88393 0x33c06681c900e5))))) (q (q (q (q (w 0x19e423b8f151e32 0x2f47b6887b086a 0x21ec23b8f151e32 0x1ce21a86791eda) (w 0x20620e4cf511ebd 0x207440a881b19fe 0x1cce26780728d47 0x2dc435188c91159)) (q (w 0x114c6b084768d47 0x1ccc03984350cf2 0x1a341918abe80e7 0x30ec367882b0bc6) (w 0x1bfc42e47338d4e 0x3e3c399873f8e02 0x1d163fa84bd09e6 0x722456c25b1769))) (q (q (w 0x11520e4c47d0702 0x6123a2c4350e8a 0x25443a24d618092 0x3a0c5484745886a) (w 0x39362ea870b1c3b 0xe9a70ec5d51c39 0x11d469c8e83806a 0x3934430852d0392)) (q (w 0x1d1443a886910e6 0x31ec25e83bf06ae 0x10d433c845508ae 0xd641c08f5e8393) (w 0x39362018a4a8e8b 0x72603980bf0391 0x65278ac0391e61 0x3c5423e803b006a)))) (q (q (q (w 0x7267c081c89e2b 0x3b644e188ad0665 0x3de41df88ad8f1a 0x10d405f845508ae) (w 0x724039850109fe 0x3c6670e87ee8393 0x3cc61ab8b710fea 0x21c4432873310e5)) (q (w 0x115422b84bd1e62 0x2fc5b884f3086a 0x1c2c38688349e63 0x1fd43f98f191ebf) (w 0x115422b84bd06ae 0x10d479884fb017e 0x1ede38f87b69e33 0x1cc0e48f811e31))) (q (q (w 0x14b445685048393 0x2b5c3b086310f46 0x115c63d8f79077e 0x22b61138f0308aa) (w 0x22b278ccf530fed 0x7240398435017e 0x1a3418c8b028393 0x96c55e8592915b)) (q (w 0x4c4096865704ba 0x17bc13d82771052 0x2c0c37c868d0d12 0x13cc7948ae30fee) (w 0x1c3c4304f318fea 0x3ca679487031ea7 0x21d441e870910bd 0x20d243acf311e52))))))) (q (q (q (q (q (q (w 0x20fa794c7030e02 0x21d2794cf291ea6 0x2cd440f4875817e 0x19e44a888749e63) (w 0x21d60e48073086a 0x366a7a9c059074d 0x11bc22687ed024e 0x366e3f384fb09e6)) (q (w 0x366c3f3870f0fd9 0x72421a8455097a 0x2fc43a807309f6 0x97439341c98fea) (w 0x9e41b48d1f10eb 0x4cc22a84570f52 0x9741f18e4a9b37 0x115c13c8d9b06d2))) (q (q (w 0x3c5405f8133086a 0x10d433c81c90266 0x33423e41c980e6 0x38ac370859686d3) (w 0x1b746c44d9b82c2 0x362615182a102c2 0x722715c6051c75 0x2ed40ad41c99936)) (q (w 0x56e3c688e300b2 0x65c3da82130e45 0x339401a803b0b9e 0xf8c1ef83e908fa) (w 0x1814711415b82b6 0x1bda711c6890ac6 0x56a71dc68d0632 0x2c5c79286bf0782)))) (q (q (q (w 0xe920adc4350cf2 0x722725c38100b2 0x165a0e4c4351506 0xe7479a4a8382c2) (w 0x2847b6c47d147a 0x1d343ab83610e4e 0x31ec33c878d075a 0x10d422a8457077e)) (q (w 0x543aa8f2a9eef 0x344614873b0036 0xfa423e85910142 0x195c33c8f7707c6) (w 0x98a39dc43508ae 0xf7c7a942638e9a 0x3c54131878d07c6 0xefc39d80030002))) (q (q (w 0x19e422a845718f6 0x2d844094263886a 0x1cee42f8825106a 0x98e0e4826300e5) (w 0x1fda3aac3bf1b5d 0x3d5c43047338e66 0x3394399c7330e7e 0xf7c1f487f51f1e)) (q (w 0x1d5625e84f30eaa 0x2a4470386ab1281 0x205445086d70d9e 0x17541408a909143) (w 0x271a4a0c7f319f6 0x2a440958a5d1efe 0xd5c2ea8dab1876 0x12f433c89410fe6))))) (q (q (q (q (w 0x1fbc3f687e506ae 0xcbc1ab84bd1142 0x250638587f29143 0x22824e3c2251991) (w 0x22861df878d0eae 0x72445089410fd9 0x22860398501086a 0x250636d85f11f35)) (q (w 0x2b5c664c1cf0331 0x2504672862b0742 0x1fd27a9c78d044e 0x1d542808f531142) (w 0x1cc63d867904c6 0x10d422a8457077e 0xf7c741847c8eab 0xec23e48a187c6))) (q (q (w 0x1d341c080591b76 0x3d4e00088a10f1a 0x33ea7abcf2d0fcd 0x2094415881f05da) (w 0x3d5e3f18f57104e 0xc240dc806d01ed 0x57404f864f0dca 0x36ec23e85910242)) (q (w 0xe841cd84171e6a 0x25c7ab89411baa 0x1d5c3a6844d0e4e 0x1cc43a1878d0eee) (w 0x1d843d185050eba 0x19e41df8f53075a 0x115c63d8455097a 0x10d422b8361086a)))) (q (q (q (w 0xefc7a987550fea 0x98c22b8c7b08aa 0x19e421a80730392 0x1fd47b08f2e80db) (w 0x3d4c3aa806d0a02 0x115422b8c7b077e 0x72403984350cf2 0x1ccc7c7406d9382)) (q (w 0x1cc607a833884c7 0x12f42798263044e 0x1d343ab8f6c8e67 0x3cfc23e47558132) (w 0x270600c84351852 0x4ac7d5865f1b21 0x2ef451d89c11e2a 0x1a9c39f8b351056))) (q (q (w 0x2dc7c78357086a 0x1fdc3fa8f4b04c6 0x20a468d89c084c7 0xccc17c89f70d12) (w 0x1fb43808f07016e 0x89c3fb86790d4e 0x19e4399845304c6 0x98e3fa84f3086a)) (q (w 0x203440786a71c75 0x3dcc3f34733903a 0x1fd41318f290e66 0x2702131c0b309e6) (w 0xd647a9878d0eaa 0x15fa3aac4350032 0x14043aa49f78cca 0x364633c8d1b89fe)))))) (q (q (q (q (q (w 0x392c797c0b71731 0x364421a84531e6b 0x72403982630a02 0xee4776426380da) (w 0x13d427c87549b23 0x3cfe26784529ddb 0x3bb633c84351dda 0x207440787030e65)) (q (w 0x1b477682628e67 0x2a0a036c1c900e6 0x1be440b8a990bde 0x1a9c6e9831f0d12) (w 0x184c6c642638e1e 0x3d2e4968eed8d12 0x78c7d78c3b10d6 0x3d5e35386d30d9e))) (q (q (w 0x3d5c42c8c3b10b9 0x15fa7abc6a70e7e 0x3dde2ea8f6d8b5a 0x21a443788730ac6) (w 0x89c7814f7f9eae 0xf8c1f48a831efe 0x3e6e6d78f8f89e6 0x2b627d8c4230aad)) (q (w 0x3c845da4ad9819a 0x540cc821b044e 0xeb43e187270036 0x140433c8f530f1a) (w 0x3e6c1808e5d15b2 0x20e23e1c3570cf2 0x3c8645988d31e96 0x22cc41a4f4b8fee)))) (q (q (q (w 0xfa45418f4b10c2 0x3d2e2798daf07c6 0x3e6e1308e4515b1 0x3b7e21a87971dbe) (w 0x1c9c00d80150329 0x58476f4fb39b6a 0x3d4c3c683ad1f66 0x1f0c7a58501086a)) (q (w 0x12f463d86790fc6 0x10d422a8457077e 0x388c40c47c38fea 0x3b7e40a881d102e) (w 0x36ea7a5c0110751 0x33c0af847d0072 0x1f8a7dbc7490e3a 0x89c3184fb98392))) (q (q (w 0xe6c51e8f571f77 0x3ef635386cf0b7a 0x329c1478f7d10d5 0x6640e28faf0256) (w 0x5645da87631d6a 0x36ec12b825f052a 0x1c943ca87470cb6 0x2cc33c87270e32)) (q (w 0x1c04353801906ae 0xe043808fbd016e 0x329e1ce8435147a 0x18c40cc85bd1d1d) (w 0x3ddc4394e8f844e 0x21bc43485631d1e 0x21745de8a8a9eef 0x216c2b18e8f0e7e))))) (q (q (q (q (w 0xe747bb8ca710b2 0x10d423a839b147a 0x329e251835709e6 0x3d5c32d82971d69) (w 0x2d6437c4e8f8f2a 0x2a0c2ca85ef0cae 0x302c5494f5782c2 0x161c32f85630b72)) (q (w 0x7143668faf0b0a 0x64c0958141051e 0xa6414b8bb51d6a 0x3a3c32d825704be) (w 0x2cc3808f570f2a 0x1d1c392872706ae 0x1a9c00c80990e32 0x18c40e781929eef))) (q (q (w 0x195c1d082271f2a 0x3d5c2ca8dbb0e7e 0x161239fc01902c2 0xa642f08bb5123e) (w 0x196c277856304be 0x1cfc3ca8e8f10b6 0x13cc2268f7710b2 0x1c94393835700e6)) (q (w 0x26438c87470392 0x10d433c847d019e 0x128c65387f70032 0x1cfe0e480730936) (w 0x1cc39f83591b5d 0x13ac27183b48e7f 0xf6c7c787ed123f 0x1f0c33c83570e7e)))) (q (q (q (w 0x3ee403981c900da 0x329e26c8dae8e7f 0xf8c6534e8f893a 0x2f47db4ca7893a) (w 0x26424e85050f46 0x19e42298ca708fa 0xe8a7bbc7c3086a 0x114c6538f7707be)) (q (w 0x72403684350e7e 0x57c393473f80e6 0xc0456c8f45053a 0x86c7914ca78cf2) (w 0x1c7c39283330426 0x1ef465380cf1d6a 0x2b6421a80191f6e 0x329e72e86790602))) (q (q (w 0xc046538ee308a5 0x1fd2791c7c3086a 0x7240368f230e7e 0x18441da473f80e6) (w 0x13ac3f886891b1a 0x3dfc3fb87ed1e47 0x33243164edf9dbe 0x36e43af8edf1f3e)) (q (w 0x36ec12f815702b2 0x1c643ca87470cb6 0xe6c1ce87270e3e 0x141424d84a30702) (w 0x10d47db87a30f7a 0x6405b835709e6 0x18b621a8475147a 0x1a8e3538f230d45)))))))) (q (q (q (q (q (q (q (w 0x64c0a081cd01f1 0x1fb409086a31f3e 0x97c14c8dbb00ba 0x126c25184a50cb6) (w 0x1e8c3ca87470a0a 0x1c9c38f87190e86 0x3d5c04c80cf1f6e 0x13cc21a862d08fa)) (q (w 0x1fdc794801908a2 0x98e131880e81f3 0x3c82316c4eb0769 0x3d5c3f68263123e) (w 0x1fdc07c83db07c6 0x3db207cc4f31e52 0xd643c642638ac6 0x10d43a28f9b0f2e))) (q (q (w 0x1f0c07c850109fe 0x3a3c22946a38cf2 0x19e403987c301f2 0x1ad439f843500da) (w 0x3e476981890392 0x1cc0e487c30e7e 0x62435a806d0cf2 0x3e42808f3481f3)) (q (w 0x1b43e1843508a6 0x332603981c90d6a 0x33c00c80991c35 0x10d466486a308fa) (w 0x72403687c30cf2 0x140427f86b50e7e 0x1a8e0c4807301f2 0x3ecc07c85011e85)))) (q (q (q (w 0x1a8c0b08679144e 0x332635a806d00e6 0x3324747cf2f08a5 0x14043518161144e) (w 0x19e421a87c301f2 0x1ad403681c900e6 0x13d427c8e1a81f3 0x1a8e00c807301f2)) (q (w 0x1a8c067874508f9 0x1ad40368679086a 0x1a8e03980f909ea 0x203c40e8d5f102d) (w 0x2d6e5ad865a9993 0xd647cc82cf0d49 0x33404d8ad908fa 0x1b433c84350d46))) (q (q (w 0x3e427a84fb0d6a 0x7e414f42cf80e6 0x2a0c2ca86010cae 0xdfc54146a382c2) (w 0x10d41678f3e8d4b 0x3e421a871b01f2 0x47479d83ac81f3 0x2b62167c0190e4e)) (q (w 0x1c9c0ac809b16b6 0x3d4c3bc80191f66 0x13e41d68e0f0f26 0x10d41ac84f509f6) (w 0x1de60e480730cf2 0x1d525adc3c10d7d 0x13e40e486790ef2 0x5023bcc07309ea))))) (q (q (q (q (w 0x1de479f4d5f839e 0x3c943aa4779886a 0x1cc0e488a100da 0x158276fc679086a) (w 0x26c23e865b073a 0x19e421a89c10132 0x1d5425180190392 0x3b7c0e480730cf2)) (q (w 0xe747d28f0a873b 0x19e400c80731dbe 0xd46dd439d886a 0x1d5615f87e48ac3) (w 0x10d4036839d18f9 0x36ee1c0847c873b 0x19e421a8edf819e 0x10a43828c049e17))) (q (q (w 0x20ec34486050b5a 0x20dc41f88390fae 0x35ee0938d7a980b 0x3c2c3938f250759) (w 0x12543848d7a9e17 0x30143fb87f30f9e 0x2c5c7cf4c058fda 0x255c02e8c051e06)) (q (w 0x3c2c28088a10e3e 0x10d4237844d016e 0x1de403984f30cf2 0x1fd400c8451073a) (w 0x10d463e835901f2 0x2c521cec0f90fea 0x193c35e47798d3a 0xeb43938a3d1692)))) (q (q (q (w 0x13d427c80b716b6 0x33cc00c84cd00e6 0x2c561ce8679086a 0x2e665cc87271e81) (w 0x5846da8a271712 0x13e427a8b1500da 0xe740398679086a 0x58c2b0847c962b)) (q (w 0x15863a4871d0712 0x14123a4c1270fd9 0x15843d180731e4a 0x19e40e480b7017a) (w 0x3e9423e4561886a 0xe72450c3e31142 0x2f44508b150ac2 0x346c21a867900e6))) (q (q (w 0x19e421a84db08a6 0x294a2b0c1c900e6 0x17d418548a18e22 0x195c3518b17053e) (w 0x584541859507d2 0x3edc3de877306fe 0x136c03987271dba 0x36d451381c91712)) (q (w 0x19e42b0839d02c2 0x3e607c87f5086a 0x133444c439d93b6 0x1b438d87c28ac3) (w 0x7240398435073a 0x36c159406d81f2 0xb3c63c815a81f3 0x13d427c80b7023a)))))) (q (q (q (q (q (w 0x33cc03684cd00e6 0x3d4c4e0415b886a 0x114c79286bf0782 0x19e421a80b709b6) (w 0x64a1cec1c900e6 0x2ed46af83330536 0x1c64392847d0e8e 0x194c2828d4307c6)) (q (w 0x3c9435e86bf0f46 0x2f426d8b171f6e 0x1cc33c8435016e 0xe740ad806d0392) (w 0xe746538c7c82b7 0x724039843502b6 0xbfc3b1415b80da 0x56e0ad89da873b))) (q (q (w 0xee405b8f53059d 0x133c29c845508a6 0x72433c8435023a 0x1cfc03984f509f2) (w 0x1b6036818902b6 0x1b20adc5bf0d7d 0x2352167c43512d6 0x1f92351c1f503e2)) (q (w 0x136c167473f9676 0x1fcc54587f08f47 0x136c35f47c38fee 0x289e21a896a9383) (w 0xa7409783071bb9 0x350c0af8f1504be 0x3ed441a4b15819e 0x1cce399881a980b)))) (q (q (q (w 0x1cec79b802b03a5 0x1fd47b98f33104a 0x1f9c3f187490eaa 0x159c0c481c9099e) (w 0xb3c25e87a300da 0x1cee26782ce83a7 0x3d8263ecf2f08ad 0x3c9a653c1c90f46)) (q (w 0x2b3c7528b731d46 0x1b433c84350abe 0x20f4790883e959f 0x7246028ca7101e) (w 0x1cec25e87a309e6 0xb3c24e81d3159e 0x2c5479741c980e6 0x2c561af806c959f))) (q (q (w 0x14041678679159d 0x2c5422b80730392 0x136403681d3086a 0x296449641c9859e) (w 0x17c467241d39c32 0x2c563468bc2959f 0x36bc1f183df1325 0xb3c036849d09b2)) (q (w 0x31f25e1c0730e76 0x159c21a86fb1c96 0x140416787a300da 0xcca37dcbc300e6) (w 0x32443f982271e0a 0x1fb44e387cf024a 0x12f439d806d09e6 0x7245e18073059e))))) (q (q (q (q (w 0x6ec3d3406d8df6 0x114c771845680e7 0xb3e03687e08393 0xd4c1a782e511b1) (w 0x1fb43a4831f0e12 0x1bee46587e70fee 0x29e239dc2591a85 0x1e8e388824b151a)) (q (w 0x1afa3d3c2eb0625 0x1fbc0a4828d1bea 0x2cc1678bc3858a 0x301621a8cf306ae) (w 0x1fbc0a485b318a5 0x33cc1ab8c050fe6 0x2cc16782c5086a 0x289c21a84550fea))) (q (q (w 0xb3c03686fa980b 0x2fc3f14c05980a 0x301644c8c0518a7 0x329e2c385bd0d7d) (w 0x3d82602cc050fcd 0x115405f8d1b8d6a 0x18a2602cc05086a 0x1aac6a24d7b8782)) (q (w 0x279c46c88f11a2a 0xbb47ad81f70462 0xd3c18788d883ef 0x2364554430f86aa) (w 0xc3e18782e71502 0x32224f3cc050fcd 0x30164968aa9865a 0x70c13580fd05c5)))) (q (q (q (w 0x33c5a04d159c2a 0xbfc56c83370e3e 0x31e43b14d458cf2 0x16cc6534df5962e) (w 0xd5c7ba87f50292 0x329e167843508a6 0x16f43298e770b0d 0x1f8c2d986bf0d7a)) (q (w 0xb3c6538f750fea 0x1c5c21a845306ae 0x37d2653c32f0a56 0x2d246924d459a8a) (w 0xce40f683349c2b 0x329c4f34df59bea 0x1f9408e8d44994f 0x13e4707878d0fea))) (q (q (w 0x10d4229801909ea 0x386632982749a8b 0x351273bc6bd0fe9 0x226421a84531b22) (w 0xb041674d4593ce 0x329c3468d7e9b23 0x13cc3fb8e770656 0x17c4ab4ca79a8a)) (q (w 0x1c943958df50232 0x1b43f280cf0e32 0x36bc1f1847d0132 0x279c65384530032) (w 0x1fd444c84350cf2 0x1cac25186bc8e57 0xd64229472b8fea 0x3332395c72b086a))))))) (q (q (q (q (q (q (w 0x71c19949578b5e 0x5aa666c2751bde 0x343c7ba458d8b1a 0x10d444c80b3059e) (w 0x3aec35f472b8e56 0x114c73b87e30ca6 0x1fc26a2c4350e56 0x4ac2c885870b5e)) (q (w 0x16f413a83e307d2 0x194c32786bf1b5e 0x329c73b87e30fde 0x10d433c845306ae) (w 0x2d6c6a282cf0e56 0x39da653c43508a6 0x1af2251cca70946 0x253c40d4ca79c32))) (q (q (w 0x128e21a84a30e56 0x184c308862d1a65 0x1a9c3448d8d157e 0x4744ad462d8e02) (w 0x161a40dc9e70e57 0x114a4adc5b30baa 0x1fc26a2c4350e8a 0x351424d862d147a)) (q (w 0x1fdc25184f308ea 0x2a4a6a2c7ed086a 0x178c1da8d8d0c2e 0xa3c36884eb0cc6) (w 0x37d638086a711a6 0x161473bc5e10769 0x2afc37c865f0c2e 0x126c6fa892d065a)))) (q (q (q (w 0x33c38f87a50a0a 0x13cc33c8d4508fa 0x1fb438080190166 0x1fcc40d80b70fee) (w 0x524229835712b6 0x128c1678a270fde 0x141621a87e508aa 0x88c06787b70ba5)) (q (w 0xfa4781847d0c52 0x14141d583e307be 0xd5c4ad87f3016e 0x52422a84530032) (w 0x19e421a87e50fde 0xb3c25186b513ce 0x26640e94505944e 0x1a3444c80b30942))) (q (q (w 0x99416787f70d4e 0x128c27985051b22 0x198c1968abe83a7 0x44a251c28d125a) (w 0x1a2419286f91a82 0x3232282ca930386 0xcb437c47a5865a 0x74c62984548f6f)) (q (w 0x17bc37c41d3886a 0x14163d285049037 0x1e9629c84190f9d 0x22c24adcc531131) (w 0x74a4f3c6ff180a 0x136c3fa4a27899e 0x2c143674c0583a6 0x279c38087f3191b))))) (q (q (q (q (w 0x36bc1ef83e90fda 0x127425e84f309b2 0x289c60286a703a6 0x35160a48956980b) (w 0x1f8a60dc3231835 0x9040e14c05980a 0x289c3f64df5846a 0x3c163a3813e944f)) (q (w 0x289c785cf190fe9 0x1f9a0e9c1d309b6 0x289e3f287f5115a 0x20243fd88ad0ff9) (w 0x16362c6865a9013 0x74e6028c9b03a5 0x70a602c1491c15 0x3492790c3270642))) (q (q (w 0x74c3fb4f238abe 0x3c9e7b087e683a7 0xd34118823d1a29 0x56c5e14d158632) (w 0xd5c08b8a0b0fe6 0x15846798bb10166 0x1f9c79388cb099a 0xb3c03684350fc6)) (q (w 0x74c616843512a2 0x254628f86728ac3 0x2ec623b803d1ce5 0x1f8a5e1c1db0dad) (w 0x158403682cf0df6 0x33ce49686d28df7 0x49419c822b0f9d 0x146445b8505022e)))) (q (q (q (w 0x11da797c7f30e02 0x22621a86790112 0x22279ac4030751 0x1f0a044c1d309b6) (w 0x14643f98bbd06fe 0xdfc3f847c38e02 0x187c79784e30c5a 0x1fd43f185190f86)) (q (w 0x19e423b80cb0112 0x1fb437d887b086a 0x31f2044c56103a6 0x131c21a83790e8a) (w 0x15862b087ec8df7 0x9dc22b825d0e89 0xf47398f25086a 0x1f0c78585608f87))) (q (q (w 0x74c43d867908ee 0x2220e9c089086a 0x18fa044c1d31936 0x74e2d886050482) (w 0x1fda2b0c5f50c5d 0x99468240898112 0xbfc10c83368f87 0x2b640f8816a98fb)) (q (w 0x3e2c3fa4e739b6a 0x133444d4f2f8fce 0x45c4b487f29e6f 0x1841a5870d0f9e) (w 0xd3403e817100a6 0x23640e1800d114a 0x99c1348143028e 0x1fd4176828b0522)))))) (q (q (q (q (q (w 0x1f8c3f388cb1e6e 0x32c167806d0166 0x24d41bb84fb10f6 0x15ba79bc4350112) (w 0x3cdc38d4f3b8b7a 0x27f4044471b886a 0x3cfe33682b49e6f 0x3d063f1806d1195)) (q (w 0x1fd40fbc70f03ed 0x1c6c79b87490fda 0x5d407c471b859e 0x1f8c38d87e69e87) (w 0x1b74183858c8e37 0x1c6a2c6c2a10546 0xb8c0e1471b9e82 0x24b479088f69e83))) (q (q (w 0x49c1874f4585e2 0x25fc2d14f538e1e 0x2f405b8b989eaf 0x3d6e11e88a49733) (w 0xbbc17388d914f1 0xd9c37d845291b3 0x5ac3a887610e3a 0xa742c781f5007e)) (q (w 0x1bee21a847d111e 0xd8422b80110749 0x386e1b08e1a9edb 0x17fc22b840d1e95) (w 0x1d8438e87c506ce 0x7d40b587510eb2 0x394434f83e50b1e 0xc0446880cd0dd2)))) (q (q (q (w 0x10d423b803d00da 0xd9e044887b0cf2 0x13fc1c08b9913b5 0x22421a847d0a02) (w 0x5c60f4b998cf2 0x1fc42af85710ada 0x3540064c1f8fde 0x3c847a188f71e97)) (q (w 0x2a842508999125a 0xce2250c2650fea 0x36442504aa1838e 0x2e661678b990fca) (w 0x307a7b9ce1b08ad 0x1fbc76e835f0e9e 0x1f0c687808900da 0x1f946c88b990196))) (q (q (w 0x2ddc7914b99859e 0x276a60fc7ef0fe2 0x1f946c884a11732 0x1b437d49db859e) (w 0xc0456c850109fe 0x3a3a37dc6790112 0x140427f84351c36 0x33c33c830115b2)) (q (w 0x276c38d86fb0112 0x2b6437d80cf1ee6 0x1c6c21a89db0602 0x22428084ff0cf2) (w 0x2e667a28c0493b7 0x3a3e3f88d270fdd 0x11f41bb8a3d06be 0x3b763f28679086a))))) (q (q (q (q (w 0x11d46828b99183d 0x9946c88edd0196 0x1b433c87e50fea 0x140427f878d0eae) (w 0x22641df8e270112 0x226621a80b308ae 0x1bec56c80cf1c35 0x2cc22b88990602)) (q (w 0x19e438d843513b6 0x22428084ff059e 0x22662fc86e48df7 0xe0423e80350749) (w 0x2e66327888693b7 0x1f943f88d910f85 0x11dc06582cf06fe 0x1bec43d8679086a))) (q (q (w 0x2dce2af8b72983f 0x1c6c37d8367183d 0x349c5018dea86cf 0xd9c3f146fb8d22) (w 0x9d238dc8eb06cf 0x384c1994c1f839e 0x3d4c3f34d918dca 0x10742ab4deb8fea)) (q (w 0x18ac20d4e138e16 0xd408c86e1074e 0x73423e80f70666 0x1d1407281cf038e) (w 0x97412d813f1c36 0x19e421a89c304f6 0x114427d836700da 0x1dc43a087610f36)))) (q (q (q (w 0x13fc1df83ad0e9e 0xd7c1b080890a02 0x3de58e833281cb 0x37aa0e6c5f90c55) (w 0x1b407287ed1182 0x3cdc38d808909f6 0x280c1938c8a81cb 0x256a228c7c10b46)) (q (w 0x1f941b3827101ca 0x2ec422b40e5859e 0xd9c33c843510f6 0x17544fb471b81ca) (w 0xc223a0cc3b0b66 0x3a3a3a2c75b0ee6 0x10d423b837706fe 0x39438d835f0cf2))) (q (q (w 0x1e52072c2cf0fca 0xc143ad865b1c12 0x1d443ac81f10dba 0xdfc2c682a30542) (w 0x96433c843508ea 0x16361dd83a2859f 0x3343938e1b075a 0x19e4167847d1eda)) (q (w 0x39421a873b00da 0x22428084ff06ce 0x21ec69c88ea80db 0xd9c21a873b00da) (w 0xd9c21a894f01ca 0x2265f6835080db 0x2992072ca030b45 0x24b44e642cf89e6)))))))))) (q (q (q (q (q (q (w 0x3c39243678516 0x1b760a2899a886b 0x384a38dc6090b45 0xf2c2ab487b8a2e) (w 0x253e307864291d7 0x30ea4adc3bd0745 0x16cc2c049cd8e16 0xf3c1b949f78baa)) (q (w 0x128e251829094cb 0x16024c5c98b1361 0x168a4d8c5831aa6 0x18aa5d8c6e50bde) (w 0xb46a94c8b838e 0x70a69cc5830b02 0xa2c14882670286 0x37ae2e28e369aa7))) (q (q (w 0x18aa713cdcd1bcd 0x24a71bc63107c2 0x2a4a0d3c1a9034e 0x1a246c641a997be) (w 0xc0c07b4bdf8c22 0x3a3e10c81cc81ef 0x3774471838708ed 0x9dc12d8e8f0f5e)) (q (w 0x3b7656085a2870f 0x10ba791c5ef04a9 0x18441ca4f3786fe 0x44c6a086fc9e8b) (w 0x3dce1c089269edb 0x39627bbca010019 0x13144714e5985f6 0x2db42e74f7d89ae)))) (q (q (q (w 0x3dfe1fc8e2096db 0x383a7c7c3270579 0xe144934f958ea6 0x59c49443898712) (w 0x3c8e1bb8f229f33 0x4fa7cdc4190c5d 0x100c1d14faf8e96 0xe7617d839c9f6b)) (q (w 0x27de4e6866513ed 0x70a7dbc5e3119d 0xaf4336826b0e36 0x34527dcc6911e42) (w 0x3456161830f0d4e 0x34ca43bc67f10ed 0x2afc3168eed09c6 0x3d6c1a7462d8d4e))) (q (q (w 0x236609388d906aa 0x11da7adc1311f09 0x3d8a6cdc67f1b36 0x3d8e33f847b0196) (w 0x2afa652cca50625 0x3e1635386f507fa 0xbb44ff85491585 0x1aac57488f09f7b)) (q (w 0xd4456282370486 0x3efe452835095d3 0xcb44968fb71525 0x1a0c6d04a93957e) (w 0xd342ee88a49b43 0x32c52f4fb78da2 0x39263098e489f83 0x18fa7e1c6130b45))))) (q (q (q (q (w 0x92c54086091146 0x3f1607285a69147 0x5dc5e88f691a31 0x39227e3c2c504ca) (w 0x392654082ef0626 0x3da27a9c2c31ea5 0x136422a4bd197a2 0x3f2e25e8e1c9f93)) (q (w 0x3f3631f86091501 0x74a7e7cbd517d9 0x25fc7e141d38bba 0x191a7e1c6890386) (w 0x25446494fd18bb6 0x3f562ee81c29fa7 0x19943558bb90dae 0xc940e14fd78da6))) (q (q (w 0x17740ea863e9fb3 0x3f760fe863e9fb7 0x18f27efc60d1865 0x8247ee4fe18c1e) (w 0x64c7908c6c9fbb 0x3c8e0ab8f2298db 0x1b9c37182fd1409 0x22e619288b89fc7)) (q (w 0x70a7f2c9250749 0x3f9e33286ab1772 0x269a630c5ad18c1 0x8041274fe98c32) (w 0x1dea7f5c095011a 0x13cc59a4fed9e42 0x3fc64a88b349fdf 0x3fce36786651a45)))) (q (q (q (w 0x9d27fac3030f61 0x3a040b64ff79eb6 0x3fe61e587ca9d03 0xbca7f4cf851fd1) (w 0x3e147ae4ffb85aa 0x3fe67fc86ce9ffb 0x266a7c7c17d1f1d 0x260a4cdc5e31786)) (q (w 0xe047d24bc380b2 0x40063098a089fff 0x9d273cc5f31cf1 0x1a447c75003825a) (w 0x2bc25b844a9f1f 0x9ac4a282e3015f 0x401602c819685c7 0x20403e820d1c51))) (q (q (w 0x8360148af48103 0x394a54fc265153d 0xb043e14af58926 0x2e8e3808ba28f87) (w 0x35e26e9c7091ba5 0x1a1c6da4d798e16 0x38a633a88c29b6b 0x2b62729c1251e35)) (q (w 0x1a0466e4ad98d0e 0x2ee63488bb899bb 0x2cb25cdc5251735 0x1a0c6d14b2d8396) (w 0x2a0e3428a829b47 0x7da74bc67d1d2d 0x1a1c76f41f7858a 0xc3e161830e9dbf)))))) (q (q (q (q (w 0x12aa51bc683146d 0x1a0472844ab8d02 0x3bd63438ef49ca3 0x1e8a250c2c10941) (w 0x19f477547a3858a 0x20610380809dd7 0x3d9a6cec1651b39 0xc7394f1b8cd2)) (q (w 0x3d9e3878fbc9ce7 0x18b268ac7031a29 0x19d4447462d8d12 0x1b7e36f8940911f) (w 0x34424a0c67d1fc5 0x19fc62c4d118d0a 0x34f63438d3c98b3 0x23623d1c1270f45))) (q (q (w 0x1a146ce48d98e1e 0x39ce3438e729b3b 0x34ca316c7010c59 0x2f62776cabf1dda) (w 0x1a9c1968fbd864a 0x2a4e28c8a929fc7 0x1c9a803c3ef0b41 0x16c493500980b6)) (q (w 0x37b409e4927881a 0x1b5c3558fd49bdb 0x35c41aa4fd58da6 0x1a4422843558da2) (w 0x19a415e445182ee 0x249c1d24d718cba 0x14644f349278746 0x3d547de8d48a017)))) (q (q (q (w 0x233a806c6ff0d4e 0x25cc3014afd95fa 0x34cc0ff86448c07 0x165c01d8c2892e7) (w 0x8643b2500f93c2 0x24b46a950118446 0x394479186e89aa7 0xdca791c4fb126a)) (q (w 0x14342aa5013878e 0xc04791501589c6 0x406632e871aa02f 0x158c63081db1a45) (w 0x35240e983229a47 0x3a425d41d38dfe 0xaf417c86e8a037 0x169c12a866d0bde))) (q (q (w 0x24d423d83770196 0x341280ec4fb0d22 0x2bc40e14d058196 0x38846fd4af1925a) (w 0x345e0e086091a2e 0xe7280fc6650da5 0x32c66e50218f02 0x9ec09d87aea047)) (q (w 0xdc0b650259e9e 0x17546918cfa82db 0x13b41da50278b5a 0xc647c2502989ca) (w 0x13cc27d8cc8a057 0x13ec45687f69993 0x46c3e7502d89e6 0x40c672488a8a05f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,292179843464115450011937980420),(14,62871669684270893737582734),(52,11275468937),(53,1080969475564830864),(54,712789),(57,192968183365676),(64,9076838540038198648975),(65,113260906021007),(68,77380144655278989490208928),(84,67103426624814251081130126),(86,100067639189659),(87,117661972979867),(114,5152341178370962201361576002699430),(123,572024230804725807),(124,855785096552431751),(173,68727060865116),(182,10847144912193109417993),(208,6936791021115759992980),(210,8597029514596345782420),(211,70427603671345663134802062),(212,9445881518900375175340),(221,220455974060076),(228,382851052867166270),(230,572019282331172911),(233,9408979020804250853545),(249,531454995955310607),(251,9335065917328211648672),(262,13221855373),(297,131956429430928),(298,1071984270166769830),(305,1085497268072390852),(334,34088551759894),(338,2576168112700791985351292166348844),(345,855785096552431766),(349,9076653869361651949718),(359,9408965512751395758175),(360,68726725247027),(367,138004615659709),(368,1108009767241474203),(369,5071174397523272421231499501068471),(379,138551150149807),(390,4648863265240792809516),(391,9445872482560169549984),(393,140200686117036),(401,140200551833772),(404,77380661434328480975610037),(426,42540427933789595410040237834620043424),(435,58035486826500206619902100),(436,4353823459647710224403),(451,11601985144106331471846671498062600961623620485124),(452,31133160660864922755940356),(462,1819489987813892140),(470,224306412503116),(499,38387453479846891496267846),(501,140204712665269),(502,69826572378191),(535,572019281996062790),(536,1026939476591943827),(538,222660030251014),(543,14757823148216879308818),(552,42207857218949957399025034942892736662),(561,66801010733996155004666020),(572,51682885550102),(575,4353895510643671613462),(578,14966907031),(580,999917878962077846),(582,9076770979996205965462),(583,119859049816219),(592,824258248953725052),(593,633902378470167534939766292628),(595,7932955736791659724950),(596,4685896383670841393178),(597,572013781216305199),(607,53332421550148),(613,436895898468458528),(642,77380661375799826956157078),(643,4649007398023202455628),(688,508963388110798895),(709,35667407319741115780227122),(710,51132458647620),(722,572025879535558743),(724,55531042119757),(758,5172638443557316751253578446143660),(769,38085258954455229361668140),(790,1148557008704381150),(821,1022438075987951764),(825,140202699604172),(849,69827377356839),(850,4353927053985152688169),(856,9076816018191838306482),(859,309520677154868823049275588645),(878,9335097462319832473769),(879,1000293939306824141793743487026),(884,69826371108926),(885,572008834085085206),(892,1153061708313116862),(893,76775645023141753464930473),(908,213856219611140),(909,74357830281905344559308966),(910,216055242866692),(911,218254266122244),(912,9445602263833815408807),(913,213858904293420),(914,222652312633348),(915,224851335888900),(916,7748447747163028619411),(917,62128917282881),(919,3350793),(920,51131653160981),(921,67102024384000181699788852),(922,3186967),(924,3252503),(925,391858251249393671),(926,3350807),(927,9408924967160811790390),(928,77380587593330983257538729),(930,2361467000100808409132),(932,12953329760),(933,161082346160172),(935,3350821),(937,3252519),(938,106115288703030),(940,3350823),(941,216057927548972),(942,213861052039244),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(947,167679415926828),(951,3350833),(952,220458121805900),(956,4612217497064990793783),(957,8523251547150365327510),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,218259904036963),(970,224307217989731),(971,222108194734179),(972,33853465129440271045066768),(974,3318111),(975,9445872508950864920789),(977,1085491218207908009),(978,648580475258634272),(979,1148524020670898357),(980,486444288650321940),(981,486444289657053225),(982,55529901039657),(983,1955562061586669551620),(984,1955562061588078952454),(985,8560329705973257527462),(987,1153061708313116847),(992,8560329705973257527465),(993,1040432131384615062),(995,77380144857964065217847501),(996,9445872513899875238061),(997,77380587633869427754893516),(998,9408969986663807099028),(1006,1080943079768596521),(1023,9371909852130196578344),(1028,77077212111474248343011368),(1037,1153061707239112815),(1082,1842001388075270148),(1083,572013783833829458),(1084,572025880072405054),(1085,9335137992517053178016),(1086,563009333223923780),(1087,69825297276990),(1088,56631157776406),(1089,21103522817663573781386730943262277636),(1090,1071984270166614182),(1091,572024230469492798),(1092,594282855571058041966338416809),(1093,1153061708313116883),(1094,3691421716),(1095,572017629976780822),(1096,51682885394454),(1097,77380587570808037050065044),(1098,531458844581601302),(1099,1153061709319864540),(1100,4686022498755535159343),(1101,8523849820),(1102,6936791021115222950025),(1103,8117134914162489327680),(1104,8892344059559316725920),(1105,5192923329041046992418833773699172),(1106,12953575596),(1107,531485236082286662),(1108,1148557007965921468),(1109,633891797232867035849656401960),(1110,1148557008100139191),(1111,192970331111500),(1112,1148557009375428796),(1113,1148557007965921461),(1114,990891432280555584),(1115,9408979012007419617453),(1116,17114325164),(1117,1148519072331514006),(1118,55531042136100),(1119,1148536114828992690),(1120,101709120978984),(1121,572025880072536158),(1122,30240126828564),(1123,572017632124526614),(1124,9445872513898734166197),(1125,101716972797992),(1126,572025880072536126),(1127,1153061709319864508),(1128,572024229194113079),(1129,1148557008301686972),(1130,69827377872958),(1131,387322213545590788),(1132,1139534413736378537),(1133,30240126607365),(1134,9445872508951536042172),(1135,1153060608666992819),(1136,69827176415294),(1137,3320765255823988736044),(1138,77078356160951919358492861),(1139,959370087072440467),(1140,9408695262688423854230),(1141,77379997225459182223335584),(1142,1148541612990840974),(1143,55529901023268),(1144,9445872497403912134830),(1145,105015844151461),(1146,9445872508950931939516),(1147,7010591510958125162646),(1148,125352715100269),(1149,118210453495989),(1150,572022030372397118),(1151,63777626210742464689619076),(1152,1139534415481462938),(1153,77380587521269540660576461),(1154,46733808017428),(1155,1148557008301629628),(1156,572019281996005438),(1157,77380144857964063808299177),(1158,68725181653069),(1159,7932928714643804045462),(1160,8389607521),(1161,10805059632),(1162,14832083066),(1163,571992890495352870),(1164,5570469908),(1165,201766424133708),(1166,33854018585810625662386222),(1167,139103322218702),(1168,13221101638),(1169,9445881522749001547998),(1170,9664012297),(1171,279801652587444636142385905670),(1172,2140029502323630850052),(1173,76171182117838041390874820),(1174,139100905971886),(1175,3691421732),(1176,178676679950412),(1177,563012083076866084),(1178,572010484829143110),(1179,7674638247921714266145),(1180,9335097462319832735908),(1181,531458844581601318),(1182,571992890495377446),(1183,486444291267928132),(1184,314473646016437503046470606892),(1185,9076626847213997441172),(1186,9224412492627606724791),(1187,454892702644117542),(1188,100617327853740),(1189,69827377856604),(1190,9335160511064878760114),(1191,77380144848943670346776751),(1192,17114587340),(1193,463926291520200745),(1194,1026926273861558336),(1195,1040457421158686884),(1196,8855464076159572877366),(1197,59928551669828),(1198,633898146676441616215547707565),(1199,9445818464106941382829),(1200,77078319244940828349309135),(1201,140204578291884),(1202,68727664943149),(1203,38388007008286936993873969),(1204,508960090515308561),(1205,55531511914578),(1206,130300517498972),(1207,414377898519330836),(1208,9445602263833211363488),(1209,5192923331761462159491716137746623),(1210,1026920776303419446),(1211,563017029805252677),(1212,9408668240540568223894),(1213,846777897297813668),(1214,571996610207115187458072174742),(1215,1040433780048076967),(1216,1076465322825826422),(1217,62128917102600),(1218,68725651185684),(1219,62128917102660),(1220,4353927053983474966566),(1221,4612194984565687418948),(1222,106115557138606),(1223,8389361747),(1224,68725651447876),(1225,55531042111558),(1226,8560320698774472466596),(1227,92370050818182),(1228,828761849185280148),(1229,77380587552798587014054061),(1230,69825297104947),(1231,436895898602676292),(1232,53332622876704),(1233,83019436843078),(1234,122606351818844),(1235,9445881522749001547966),(1236,972894631594008597),(1237,8560320698775009263749),(1238,531472589483565078),(1239,1148524020133961878),(1240,8560320698774942154884),(1241,1148555359906676919),(1242,454892702174330888),(1243,62870525954606528277348488),(1244,8389361715),(1245,9076653869361651695667),(1246,9224480046622218576019),(1247,1148553160883421371),(1248,8389492821),(1249,5704687666),(1250,9076811516241478590614),(1251,4362412049),(1252,35736879628305),(1253,554007631661555782),(1254,9335178533710396661980),(1255,990910679572709445),(1256,972895731307806868),(1257,10805059646),(1258,8389607509),(1259,59380406312996),(1260,972894627433177157),(1261,531472590289010695),(1262,9445818464106941358256),(1263,531485236082139206),(1264,495452589698629654),(1265,77378373754333815486283921),(1266,77380661164111953577377937),(1267,9408979020803647176885),(1268,572024230469492830),(1269,68725181661204),(1270,77077544414117043620905126),(1271,74357239914028594649227462),(1272,972895730301067411),(1273,55531041751060),(1274,9408965501208202059959),(1275,76473450452716847795347620),(1276,1062975421308764229),(1277,60480052568102),(1278,8523849813),(1279,633901773084789919550507647136),(1280,9076694401758298259591),(1281,1144046262788087982),(1282,38387490413869084560539692),(1283,531481386449158182),(1284,8781695141208258961583),(1285,9408924951217289207968),(1286,554007632735428678),(1287,9445818439364976771232),(1288,9445746394417134698656),(1289,77380144799408473029337248),(1290,68727664943205),(1291,9076870067985173766183),(1292,571985728915503451014106456151),(1293,62126970707985),(1294,1153027620096901265),(1295,8781505959783715618961),(1296,9335137974922451017888),(1297,56631627538470),(1298,1076425189040603206),(1299,1148539959092183094),(1300,1076430138118160478),(1301,4990022472863264745535177384280102),(1302,626473226044032464683850154116),(1303,9335065917328413089937),(1304,69827377741886),(1305,9408708773487305965734),(1306,6936804533563036868742),(1307,56631157776422),(1308,105014636109975),(1309,9445872513900143747260),(1310,56630687973398),(1311,9076843046387410083975),(1312,77380587377133459514589332),(1313,572025879736934494),(1314,1022420481855627428),(1315,1022418282630906004),(1316,77380587521266241387331744),(1317,43985028849681),(1318,1085473625753428145),(1319,62129655119889),(1320,8523224525002509566087),(1321,9445818439364641202336),(1322,531485236082171942),(1323,8449437547608159715461),(1324,9076874545743393079471),(1325,9076626847213997645974),(1326,76473819184913246393303190),(1327,8523251547150365401238),(1328,828762946816958503),(1329,572019282331623472),(1330,121510263562372),(1331,9076816013242291151026),(1332,77378373727311667563593878),(1333,56631627399206),(1334,626464157735029017449602064478),(1335,4868293345967381810634574317846664),(1336,131951059410985),(1337,56631157776466),(1338,1148550411634352305),(1339,6494006103054195196039),(1340,9445746381770670342316),(1341,16107307089),(1342,9335065929974743187604),(1343,1148541614467588280),(1344,139101174472878),(1345,495452588557656105),(1346,9076870068535266418886),(1347,8855301925678172479529),(1348,77380661402831873436532908),(1349,9445881516150925017260),(1350,77380144655275690485457056),(1351,1130533264211607716),(1352,77380587570812985120686244),(1353,77380661434359820077244597),(1354,125355601207437),(1355,250093509938992619872183500836),(1356,1035926876180766772),(1357,14647246270964298858500),(1358,8855473082259450224692),(1359,959367338091946117),(1360,35737148104736),(1361,77380144799411771899838671),(1362,108309143920738),(1363,55528894382121),(1364,1153061708514443439),(1365,990909030103941189),(1366,563012082606710825),(1367,75868618468384028733915198),(1368,846777897163571333),(1369,563009333827960868),(1370,62128917086216),(1371,508960090381459488),(1372,56826302738913760392159300),(1373,1080994217999302821),(1374,31131979875570177766735876),(1375,9445881522749001416894),(1376,131399223705648),(1377,633901773084911518939671339176),(1378,106115355779217),(1379,4685981958111746252841),(1380,1837530776884428881),(1381,1139540462862303411),(1382,9261373529272213880982),(1383,4685981958110337048617),(1384,62126769381408),(1385,53332018855968),(1386,2292182186669900681311935191465990),(1387,37480722248671019093557292),(1388,47832917008403),(1389,69825498669088),(1390,1148557009375387838),(1391,1153061709319692478),(1392,9445881522747390746814),(1393,106115690905654),(1394,869298094457921700),(1395,1080994217999442092),(1396,5192923328738667792424151628906641),(1397,531470389923471382),(1398,60480052543558),(1399,999917878961954963),(1400,9445872497403442348204),(1401,140204712845505),(1402,1139534415213011077),(1403,130307430326437),(1404,463924642386993193),(1405,1153061708313116865),(1406,9445881522749269713084),(1407,69822679752751),(1408,4353679326865501896711),(1409,9408979023552426025150),(1410,130299712094288),(1411,9445881489759759892640),(1412,7121289989799294664864),(1413,9076667383459068944534),(1414,563012082741321813),(1415,69827377897573),(1416,4648867771589467684908),(1417,4169455106350230544416),(1418,9445881521098123042988),(1419,8389361723),(1420,9408965508355497582782),(1421,4353940564784772931625),(1422,572024230804594735),(1423,572022030170726447),(1424,1148557009039663292),(1425,7084396500551491420308),(1426,37480832969667857997201452),(1427,1148550409084174481),(1428,486444287844851717),(1429,35665599322622171222974501),(1430,37480832969660160073408558),(1431,869298094457921684),(1432,8781474434586324025489),(1433,9408979023553701462238),(1434,1153061709319749815),(1435,9408979020803647135934),(1436,1139542110049312935),(1437,9408924967160811806901),(1438,4685936903971114770473),(1439,118209782145156),(1440,30239858483222),(1441,4353679326866038972454),(1442,68726255427661),(1443,1004420927289540672),(1444,531481387455406087),(1445,531481387656945711),(1446,9408974517205159870566),(1447,59380540940324),(1448,531481387455995983),(1449,1139516820879220884),(1450,77379185420048368298098742),(1451,1135029716073300092),(1452,860252403705200678),(1453,68725651382341),(1454,77380661380308928101482672),(1455,59380540940356),(1456,1139516820879220900),(1457,9076766462650871070886),(1458,968378385771675814),(1459,42540427871886547525338012640223690902),(1460,633901772789619494721535385668),(1461,77380587498735597255950484),(1462,33853944789819433645621292),(1463,69825297129531),(1464,1157494381789184064),(1465,463926292661289037),(1466,9445881516150925017278),(1467,56631627014151),(1468,990910129817288852),(1469,4686022498754260246607),(1470,38387748641262869798314016),(1471,68727664844845),(1472,69823350923296),(1473,68726725320772),(1474,108312969494662),(1475,68726255132717),(1476,22542538678277),(1477,68725651152941),(1478,631425591586592153365460287678),(1479,990910129816895557),(1480,7932969250889076744342),(1481,74357461157846294518218887),(1482,860257356004376670),(1483,972895727079120967),(1484,572019281996046398),(1485,1148557009375387829),(1486,14610325770565971460142),(1487,572022031244574779),(1488,76170591758970140204089492),(1489,9408979023553701355727),(1490,1153060606586691772),(1491,1085494518219399313),(1492,9076653868811559428119),(1493,454893802491289620),(1494,33853944789827131569438764),(1495,15053047628335000698926),(1496,4990047236500344099472093886726206),(1497,8389361755),(1498,1819489987478298665),(1499,571992890025566240),(1500,8892375605650314944687),(1501,495452590638030889),(1502,1148557009375109293),(1503,2576143346645639595222488381243436),(1504,74357203047562045128589462),(1505,508960088904769543),(1506,9408979020803646873781),(1507,9076798001594171441302),(1508,50583642480708),(1509,9408947495606255362220),(1510,9445818439365111021713),(1511,4686004451917540245526),(1512,9334921801040758481065),(1513,138553499295951),(1514,9445872508951535780027),(1515,633901773121805020831254225044),(1516,77380587633869974691815598),(1517,68725987065921),(1518,633902378211985201893505482950),(1519,9408979015306290381007),(1520,1824027674583752780),(1521,1783495277937418316),(1522,572024230267830327),(1523,563012082606932016),(1524,121502545199136),(1525,77078245480477032680317118),(1526,132504104681649),(1527,53332622442513),(1528,1130504673687797908),(1529,9076798001593969074199),(1530,9297978721614351212598),(1531,4612194980717128228932),(1532,959366236432547972),(1533,633902378359595187678180262094),(1534,633902378470248625024578281678),(1535,67103352950434537419497510),(1536,8523395679932774531204),(1537,1148536114828992693),(1538,1031427681043259561),(1539,9445881522748665798861),(1540,7674638264415596716172),(1541,9445881521099734130863),(1542,53331616104480),(1543,130307430326404),(1544,4353895526039653310496),(1545,463906499438460975),(1546,4353895502396998729735),(1547,531481387455881295),(1548,7674638256168252850309),(1549,631423775762676315618001911977),(1550,1148538315999994054),(1551,59926940893229),(1552,631423777164660361275428798502),(1553,131407076188294),(1554,1013431426489106636),(1555,123709890928846),(1556,243207025469734916),(1557,727939573918184966781059522583),(1558,53332622876737),(1559,69823350890528),(1560,828762947890700311),(1561,9445881522748464226476),(1562,9335178533710866424028),(1563,130299711725585),(1564,9335065929974743072916),(1565,9445872513900143747292),(1566,68726255485013),(1567,68727060865092),(1568,68727060865109),(1569,55531042029576),(1570,130298906689604),(1571,9408979023553499766974),(1572,62128917299232),(1573,609136020532996765652402487430),(1574,531486885349703759),(1575,131406002446470),(1576,56630687957060),(1577,12080291861),(1578,51682885648406),(1579,9335178527112722612397),(1580,2576145822525718206518734099038252),(1581,572022030170832955),(1582,8892375604550803300525),(1583,62128917299292),(1584,1085497268072390820),(1585,572025878461734974),(1586,100615448576132),(1587,12282159236),(1588,9076770979996407218326),(1589,117110136283270),(1590,55617339985305522233745444),(1591,97314363261036),(1592,4686022498755535421519),(1593,7121298999747664085137),(1594,9445872506202488479932),(1595,55531511914516),(1596,563000535318634528),(1597,52232909922324),(1598,508942495712141344),(1599,34088551882774),(1600,9224480049372071608498),(1601,990910679573217413),(1602,544758000333941088814342766726),(1603,53332622934081),(1604,9445881516150320775343),(1605,508967238280519717),(1606,77380587633858424920195152),(1607,77077913344508114605703313),(1608,76473450434700800018350225),(1609,9445881521099398504670),(1610,6510092350),(1611,9445881514501254799550),(1612,9445881516150522241214),(1613,5704704053),(1614,71637304411861567680061588),(1615,1153061708313141438),(1616,1153061708312993982),(1617,1153061708514320574),(1618,1148557008569901247),(1619,68725651185700),(1620,77379554490087314904318097),(1621,972894631594926228),(1622,572025878461554743),(1623,9076798002144061571207),(1624,999917878962151559),(1625,5152341178370962201361577613508743),(1626,9076838537839242788999),(1627,9335137996365948010660),(1628,74357129229057803783684231),(1629,139105066508434),(1630,114905475432540),(1631,35738289045521),(1632,1130525566757953671),(1633,572025879736934462),(1634,9445881507354093682848),(1635,77380144848956864553558185),(1636,626452065303857769845063417908),(1637,77380144857966262831538351),(1638,247607655189279776114624053254),(1639,9335178524913699397813),(1640,69823350890544),(1641,9408852908469007302810),(1642,1153061706366836926),(1643,74357129233564152391417988),(1644,1153060608667254995),(1645,9445872495206566863053),(1646,571992890495377430),(1647,62129789476881),(1648,1135039063399170237),(1649,9076798003793396162695),(1650,508967236401635369),(1651,1787976332609732614),(1652,77380144848956864486310063),(1653,6510092336),(1654,128108541542441),(1655,77380661380308926557970608),(1656,609136020754362200886062203014),(1657,9445872513898734067886),(1658,9076798003793396162710),(1659,1148518522240155798),(1660,77379554490089510772719684),(1661,9335137994716412084412),(1662,7932955736241568268438),(1663,1148557009375502556),(1664,9335065929974743187652),(1665,1148557009039925461),(1666,8523224525002509721623),(1667,51682885648454),(1668,828762948898160788),(1669,9445881522745243000943),(1670,84024698282161779601981458),(1671,1031424932129874068),(1672,2089249138005804045390101610545156),(1673,1144046262788145329),(1674,9408978994413086105769),(1675,4888635188481643205669913334481065),(1676,8523251547150365376678),(1677,139101173956660),(1678,9408911461862038323398),(1679,1837528577726980174),(1680,38386715538020300621275180),(1681,596758434119240263244606505128),(1682,727944410211952903635519995910),(1683,1040457421293019305),(1684,68725986992196),(1685,71636529450430094686429326),(1686,959366236768223379),(1687,76473782494107423842164917),(1688,119859586490514),(1689,9445872513898734149806),(1690,309521885564075998830773026822),(1691,8523849825),(1692,8560320698774942154901),(1693,8449626711987856973988),(1694,16617114660564635238629881849370001412),(1695,563000534513369133),(1696,131957436235919),(1697,391858251249369095),(1698,1040457421158785193),(1699,9335097462319832539309),(1700,1148557009375518910),(1701,62128917061649),(1702,59928753053766),(1703,121502545199184),(1704,1153061705090981983),(1705,9334881263145949929620),(1706,9261373532570748764310),(1707,631423777755100336306609701014),(1708,9261373532570816012438),(1709,55529028624425),(1710,68725986951200),(1711,10773389486384832880644),(1712,1035923583082487951),(1713,4990047236500344315675665480597638),(1714,631424986976067842365536960592),(1715,9076653871010986516646),(1716,131957302001805),(1717,1130524467044843668),(1718,990910679572062229),(1719,9445746396616225054880),(1720,1130507972356915350),(1721,30239925518358),(1722,34088551882790),(1723,116561924366501),(1724,9335137996365679403184),(1725,508967236401733701),(1726,1139534415213011092),(1727,9445881518899099844731),(1728,972894631594336349),(1729,81917307691044),(1730,122603130593312),(1731,66498004196050639363276864),(1732,67793203943234449202328811394956599318),(1733,454892702778163205),(1734,9408979023553500029150),(1735,77380587593332631719485585),(1736,7423676388583081296061342224490558),(1737,4353895502396998885398),(1738,9224480048822248685746),(1739,77380587570810235804811452),(1740,121510263562405),(1741,314467903028444469007130992681),(1742,56628540219439),(1743,70427898945374174525563028),(1744,60480052543575),(1745,60480052568151),(1746,990909025942659141),(1747,544757998046229522216110391366),(1748,9408979012556504359090),(1749,9445872508950931742893),(1750,10846928735012546469897),(1751,4649011904371877331020),(1752,121502545084448),(1753,62129185644621),(1754,47832447107091),(1755,563017029335531597),(1756,13503584176538181550119),(1757,531472590288633863),(1758,53332488618001),(1759,8389402641),(1760,17047142519),(1761,14362787959),(1762,110016824881920224040419396),(1763,563003286044188752),(1764,9408852905719624155286),(1765,869295344739205270),(1766,62127776063527),(1767,572019281391935567),(1768,1139534415213011140),(1769,1148555360443572417),(1770,307043285955912527111399260236),(1771,279804977871408416812245041188),(1772,69826371084375),(1773,8302034716959037333646),(1774,38386900045993434027507756),(1775,123709689569425),(1776,1148557008301703351),(1777,77380587633869427217891501),(1778,53332622811168),(1779,30829305680793252013326340),(1780,531481387455528967),(1781,37783101318059662709833774),(1782,15717659148632992979664900),(1783,30225101070441715888963590),(1784,17531416839961858464342022),(1785,62129789739056),(1786,132503634845865),(1787,1153060608667254963),(1788,463926292795285545),(1789,71939646596761015184359593),(1790,4353927053983005065238),(1791,4353927053983005089814),(1792,14161494171),(1793,9445800424966601416864),(1794,69824827506767),(1795,105565801316527),(1796,55528894382125),(1797,846777347407683748),(1798,74357498236005668642668679),(1799,1783478785128718412),(1800,572010485097619518),(1801,76473450434700800018735264),(1802,727944410211952903635519995927),(1803,8389304373),(1804,8254824484),(1805,3320796782121629925382),(1806,633901773564567414845756317716),(1807,1071983720276615337),(1808,117661570228361),(1809,1148550411634647206),(1810,4990062091780815605130976052953223),(1811,279805279438555332391464910852),(1812,69827377872990),(1813,9445881521099398504638),(1814,463901001410486280),(1815,463904850171043881),(1816,27204041026120537960800260),(1817,88517196349520),(1818,122603130593372),(1819,62129655373872),(1820,119859250946183),(1821,9445881521098123124919),(1822,8302034738402198470798),(1823,609126650398519927660924878935),(1824,4827785482278566801817606686490711),(1825,116561924366485),(1826,38387748645770867539173426),(1827,4353854987594686193683),(1828,1148557008704118973),(1829,47833319546887),(1830,114903528841233),(1831,62128917299265),(1832,572008833883758630),(1833,1148550411231920273),(1834,2048666987335829961805140569939974),(1835,4686004481607575724094),(1836,27203708975713965157310508),(1837,9076653869361651949734),(1838,4685936913316963606569),(1839,10773132750418941878293),(1840,33551012259561783922475052),(1841,31131795439656287464644612),(1842,463926292661051433),(1843,238717171281231877),(1844,17531343052985563626119172),(1845,68726725238869),(1846,1153061708313141311),(1847,1112492474403037348),(1848,12818325552),(1849,10847144930335655264275),(1850,126457663250599),(1851,1139541013222342862),(1852,34156250045217882449068076),(1853,486445391383273513),(1854,8523849836),(1855,572019281593294880),(1856,30829600855720029130375172),(1857,43985162919943),(1858,572019281593335895),(1859,34156176249234388490338350),(1860,116004651442196),(1861,126457663250575),(1862,8302034750498370273430),(1863,572019282331312175),(1864,810742502202318997),(1865,68726255525973),(1866,3959857188),(1867,572024229798355023),(1868,55531041890324),(1869,68725584339012),(1870,68726255476821),(1871,19647184611749197334495236),(1872,454899299512557576),(1873,454917444138770437),(1874,463926292795170823),(1875,454917444944371744),(1876,572022031244599355),(1877,4501537032622733451283),(1878,68727664902229),(1879,283753167957860360),(1880,62128917225504),(1881,143617668984422448746939432964),(1882,62126769553449),(1883,68726725271643),(1884,8389492795),(1885,490947889351532594),(1886,14610393325660497461292),(1887,9076653868811761819798),(1888,117661570228375),(1889,62126769553453),(1890,508967236401504301),(1891,62129789599789),(1892,571991241496371226),(1893,53331683287072),(1894,62128917159968),(1895,30829748429675369062522886),(1896,563017031214809165),(1897,6375989316),(1898,1013431976379195575),(1899,68727060832288),(1900,1819524072808636460),(1901,4686004481607575584830),(1902,609136625549358410579149946928),(1903,47834259185671),(1904,238716071769702406),(1905,51131653275669),(1906,995365344221339735),(1907,572013783833829438),(1908,554007632735428646),(1909,572019281996005414),(1910,5192928284428645743145361986011356),(1911,222852783929048802568687697964),(1912,508950742586228783),(1913,14647106637931078631428),(1914,56630687752199),(1915,531481387455733807),(1916,4353724369459785146409),(1917,50583239294981),(1918,414377900465774601),(1919,6510256181),(1920,14647097629632178044934),(1921,62128782958640),(1922,14315123785353289572356),(1923,140204712927415),(1924,140202833535100),(1925,123703514857526),(1926,14499388562457818710020),(1927,15089828495700107870212),(1928,9408979023552627589310),(1929,69521425837986203972141206),(1930,4353823459645763911687),(1931,55531042127892),(1932,139103321440310),(1933,75866884406878309532483678),(1934,9408924975959052632247),(1935,1148557009375518903),(1936,12819292332),(1937,574473998380409084108373213239),(1938,8389353557),(1939,69277554573364),(1940,1157564200911634496),(1941,88859811120683203371794438),(1942,9335007370533190148242),(1943,666600918867165236),(1944,77380661434346623453364278),(1945,626466576952146184164456439976),(1946,14026309640),(1947,572019281996062807),(1948,9445602264933595349041),(1949,130298906689572),(1950,508942494772543496),(1951,9076820505846466666662),(1952,75564874335436931207626906),(1953,855785096552456327),(1954,9408915964910768808070),(1955,508966136890007569),(1956,1819489987478233120),(1957,100615448477828),(1958,55528894308372),(1959,55528894341140),(1960,3556933651),(1961,1139534413736370345),(1962,1153061709319823535),(1963,609138438975003871658716266665),(1964,1819484489450373164),(1965,314454301432251563378183651334),(1966,1148541615004565708),(1967,1157564208629153856),(1968,106111328813108),(1969,455617247499249268558897274962),(1970,74357498236005667501957255),(1971,626466576952132673365574328488),(1972,106115691372716),(1973,74356059178275094828253334),(1974,5172633493308612027649046307143830),(1975,26391030702085),(1976,62129655373895),(1977,27204041026120539034501124),(1978,125350500278354),(1979,74356280539203979342659716),(1980,29140078370836),(1981,490917101146767368),(1982,37782363340203724858834988),(1983,131406002446473),(1984,55531041890345),(1985,572022030170808375),(1986,9445881522749001294014),(1987,77380144655278989489995921),(1988,9335083949869669654692),(1989,1139516818529370164),(1990,1148550411634647238),(1991,1040432131183337622),(1992,1085491219885859022),(1993,16322454104337234301960198),(1994,1328615222764298316),(1995,3763586205431351590988),(1996,255033179546521786635035754500),(1997,508967237542346769),(1998,9408695262138332397718),(1999,1783487578738401321),(2000,13429788191944442880044),(2001,35737148137504),(2002,243207025671061508),(2003,292182262238213482345062899716),(2004,1148538864211968124),(2005,76473007717346079250292900),(2006,382836208453361669),(2007,30225285519868054475153412),(2008,77380144799411771899748512),(2009,1012670618657163943867209531398),(2010,14026326084),(2011,633901773896662836524113920176),(2012,72846340961463739788607638),(2013,508966136890007593),(2014,633902378470293667066085286062),(2015,9445602263833278513312),(2016,8523251547150365401111),(2017,77077581330138582339649705),(2018,628947897750361596845895303334),(2019,9335092938926110187689),(2020,46734747738132),(2021,633901773564567401644704571412),(2022,5192923329041194570895914067009712),(2023,77380587593330981445533873),(2024,77380587593332631719747760),(2025,9445881521099398504652),(2026,9445872508950931800238),(2027,5192923330552536312854939442839735),(2028,140200551760044),(2029,77380587593335931865112749),(2030,9445818463007429484711),(2031,77380661434357068210757804),(2032,77380144848956864553672879),(2033,9445881522748665618613),(2034,79169535377449),(2035,626473529050466816413817823404),(2036,633902378470275652120437309614),(2037,4868293345967529398097962876371080),(2038,1040432681274671254),(2039,1153061709319430239),(2040,1153061709319602359),(2041,5192923327529889708908190853595304),(2042,314456417347583795808128106502),(2043,314454301432251568326254411782),(2044,77380587633869427754893521),(2045,864796144500637868),(2046,633902378470275643873630453950),(2047,3210053254087362912260),(2048,9408884439714383716527),(2049,29140413947945),(2050,26391030841351),(2051,74357719601440902302277839),(2052,1841994788790935558),(2053,9408979020803848503477),(2054,1148557009375518901),(2055,292187098531810278016777601028),(2056,1842034374364053553),(2057,116562259910788),(2058,9445872500154771898528),(2059,574473998380409084108373237815),(2060,75868987556423631027691686),(2061,9224371956933029675195),(2062,4706091011659818522466552380055634),(2063,1153060608063275196),(2064,1463705617251622956),(2065,680113367083835445),(2066,454892702509727750),(2067,626470506182461410585037144232),(2068,139103053717710),(2069,77380661434359818600587447),(2070,9334921796636939903063),(2071,9664471073),(2072,1148557008704340161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c2819c6090c89 0x21ca11bc351046e 0x13ec78d48f19fde 0x1a9c3e488969fdf) (w 0x40d611c83508f93 0x40de40c87a910c9 0x9dc4ddc2f91375 0x31244035039866a)) (q (w 0x40f612b82bca077 0x1b4c36781e31fd9 0x318409987eea07f 0x177436a81db04f6) (w 0x84c1f08bbea083 0xbe419b88fd0dd2 0x1c5430f90410ef6 0x14dc6f284bd207e))) (q (q (w 0x1fdc27d8fef0a6a 0x1f9c7bc852b0cf2 0x13cc5f487c89fdf 0x1a9c6a48c930646) (w 0x40fe56887f297d3 0x40fa820c7e117d2 0x3fbc820d0410dfe 0x1f9c08e87e70fc2)) (q (w 0x21fc1f28e609fdf 0x11ec23c88c70876 0x19e427d8b6f1bca 0x398482087f69cc3) (w 0x3fbc065811d0fc2 0x1f8c3f382cb1ef2 0x5f481e4e618fc2 0xbbc54082771ed2)))) (q (q (q (w 0x5f40e14fef8d22 0x1fbc15e85e3207b 0x16f437387a905f2 0x1b5c33486970d56) (w 0x410634887e10da6 0x1c34821cc490fe5 0x12f481887f72082 0x39847f7902d0a6a)) (q (w 0x3e1a822c7e30cf2 0x45c08d87cf062e 0x19e477290409f0f 0x3fbc7c387f3205a) (w 0x3e1e81590289dcb 0x1a4477287f71152 0x3b967f7806d0fd2 0x1d92820cf151851))) (q (q (w 0xeb412d899d03f2 0x130c26982771baa 0x3d342098e8507da 0x1c0c3f987f71ef2) (w 0x32c8228ee50e1a 0x40b43f087e30d6a 0x9da4cec7e51cc2 0x3984816899d1122)) (q (w 0x2eda4cec7e30fca 0x1bfc4304bb78426 0x3eec81b4e618e16 0x155c2ee85e30806) (w 0x3c6c15c84f312fa 0x1b4c2de86670cd2 0x13a43488c75203e 0x145c03c811292fb))))) (q (q (q (q (w 0x17841b685849dcb 0x234c4be87f69e37 0xb2c3f384e90fc2 0x40de1ab89da92fb) (w 0xbcc2f18a911852 0x4cc15b87ef05aa 0x196412e812b0262 0x25f413b827b04ae)) (q (w 0x1a443f187e10cf2 0x26743f684e90fca 0x32c165806d0fd2 0x19a473882b692fb) (w 0x1a447f685e30daa 0x26ec1995045844e 0x1fcc4ddc22704ee 0x1f844be870b208f))) (q (q (w 0x1fb43f286910fc6 0x32c16587e7133a 0x25f408b903892fb 0x1f9434887e30196) (w 0x3c2a4bec2cb0fce 0x11f419983811fea 0x1fbc81387f3044e 0x9dc13d86590266)) (q (w 0x1fa427486790d6a 0x26743f68f7900da 0x25f43f387e10fc6 0xfbc3a4855692fb) (w 0x5f430a85ab07ee 0x178c2f081c3076a 0x1aac35487a90fde 0x31d480f86d30b7a)))) (q (q (q (w 0x1c3c34887e10fc6 0x1b43f487ed09d2 0x19646dd8ee09feb 0x2a0413b80cb03d2) (w 0x1f944be8ff51fde 0x19e44ce87e30fc2 0x267668981ae92fb 0x358a0ffc1ff0385)) (q (w 0x18a26b1c1770d22 0x88c76c4dbb881a 0x158c0a589aa9dc3 0x9544428e3e9fdf) (w 0x21fc37182f90bde 0x1a4427d901d0ca2 0x4ac1fc899c9c7f 0x19b444282790f82))) (q (q (w 0x34ca13cc17704ae 0x28fc6b1499d8cca 0x9e6348866d04f2 0x3ee415e89811fb5) (w 0x39455749818d22 0x39617c8d33133a 0x267619a8ee10671 0x17041ad840d0789)) (q (w 0x13fc21d84a89dc3 0xeb42e08dba8953 0xd8c4774dbb9bb2 0x36ea09dc13b1b16) (w 0x4e439387af0bf2 0x1ebe13b827b04ba 0x2a6c21d8db30f21 0x23be27d83ed08f6)))))) (q (q (q (q (q (w 0x34526e5c0cb1b95 0x13b44a84d159c92 0x1a248188b031feb 0x3bb2417c82f15c6) (w 0x1a9c34487010a32 0x3bb606d8f8e9607 0x16bc37d8d6304f2 0x246423e42798ac6)) (q (w 0xfb43d746fb8702 0x1fbc37d901d8276 0x1f9423786d904f2 0x1bee78c87f30cf2) (w 0x3c6664881190f9d 0x1bec13b889109e6 0x1b43f484e9022e 0x13fc6d9878c8df7))) (q (q (w 0x40741c0847908fa 0xfb44ce82790fde 0x1fcc36c867908de 0x25f43f186fb0fca) (w 0xe0481287ee9b67 0x1964095847d13ee 0xcd413b827b0606 0x1b43f484e90cf2)) (q (w 0x25f43f186fb1b66 0x1bee3f386b51e16 0xd6c2b584ff070d 0x196401e89db1a0e) (w 0x19e413b827b0f5e 0x1fbc7a7813b07da 0x1b642378279070f 0x1f8c4be87e50fe6)))) (q (q (q (w 0x95c329898084f3 0x16c47eb867904ee 0x5dc34882790e16 0x13a43f1897d0fca) (w 0x9e6065806d0fd2 0x1ebe191826b0579 0x1c0446987c905e6 0x1bec06582790fee)) (q (w 0x1f940bb869109d2 0x1f9c03687e912fa 0x1fbc6c588ee84f3 0x16c42d788910fe6) (w 0x1bee0bb8e3f09f6 0x238c4c0c25b04ed 0x88c10c83c313ef 0x26cc2f78df30c52))) (q (q (w 0x14e427984f909ea 0x1fb4209811d0a6e 0x1fdc0e987f30d4e 0x1fb433c87e50df6) (w 0x16bc1c387f283a7 0x19e40bb8e3f0b62 0x33dc12b8276870f 0x32c1c387f702ee)) (q (w 0x1f9c13c87ed03a6 0x74e3f187e512fa 0xbe42d5866d1a31 0x231c43f83770bde) (w 0x9e6348847b08f2 0x5dc7a987ed205a 0x34543fb82c30cf2 0x1f940bb81d31b96))))) (q (q (q (q (w 0x2a8413d41d392fa 0x1f8c44681d2870f 0x17bc36e8f5683a7 0x11943718c0f0aee) (w 0x199c34b86ab1906 0x1b4c36b901f0cba 0x181c2d8890a8aef 0x14cc1da87f30806)) (q (w 0x12f427284ed1d0a 0x1fa423784970aee 0x15de3f684fb00da 0xc7c8188f852051) (w 0x13ec43f8f228df7 0xa8c01f84789217 0xed24bec687019e 0x40546b7855b19b6))) (q (q (w 0x2a86274852b0e92 0x10b26d9c99b1fe5 0x11ac1e383ef1bbe 0x13a433386a9155e) (w 0x199434b8bb09b97 0x388412a4bb18cba 0x384c31d8635035e 0x1142785c5b10aae)) (q (w 0x158c6938d63009e 0xfe41da44518b5e 0x25fc1b685a70b46 0x199c35586a908d6) (w 0x349e2d785630cba 0x19a434b8a291c81 0x19fc5ca867f0cca 0x10343174a298d2e)))) (q (q (q (w 0x3c8e0928c90972b 0xed213cc0cb04f1 0x5dc71f4f5786da 0xea271fc5b10cfe) (w 0x273e201854f139e 0xd5c1bb866b0f81 0x3dca3e0c3a9074e 0x3dce1d483a706b6)) (q (w 0x2e726d2cda50749 0x11e44638a9b07ca 0x1df41b54b9d8cfe 0x40560658a609fe7) (w 0x21fa514c17d1451 0x2e74463847b03f2 0x4b469e48c78cfe 0x13a45814b9d8266))) (q (q (w 0x2e7612c8b9ca03b 0x3d5a812c1571a31 0x17bc4d950398c22 0x302c7fa8d32a093) (w 0x1a9c37f8d491926 0xb5c1794c0b8d12 0x110c25d86d31bc6 0x109420f83b50d52)) (q (w 0x11da7fac4e90aae 0x2a6c01a83811b4a 0xedc1d687910e4e 0x13cc28b850d076a) (w 0xa4011808c9b4b 0xb2c6339044a097 0x412c1ba84510fc2 0x13a433386c308d6))))))) (q (q (q (q (q (q (w 0x107c1d7832f0fe6 0xdd2822c0790fda 0x69c682504ba096 0x19bc2198d6308fa) (w 0xe04825846b0cd6 0x3b841d687270066 0x19fc23784510fde 0x1b520d3c7f30fee)) (q (w 0x35407585bd05ae 0x1b8477281110c56 0x1f84113833305f2 0x107c03c9045034e) (w 0x3cc23783af0766 0x3b42548da51fea 0xfb405d80b501ea 0x19fc27487f30fc6))) (q (q (w 0x1f3c0e980b30fee 0x1fb408b832f0232 0x70a682c06d0fd2 0x1dc0148023136e) (w 0x11bc22881a706ea 0x1b845ca8790936f 0x89c72583330e3e 0x153c1ab89b70fc2)) (q (w 0x12ec53e846b01d2 0x1fcc1da86a90886 0x1fdc33f84e91b4a 0x18aa5cac06d0fd2) (w 0xbf419886e11d0e 0x3b243b14d638606 0x3b419982230432 0x9d432c89da9d0f)))) (q (q (q (w 0x358c31581cf06d6 0x3a1c19886e11db2 0x1e343c887270efe 0x34145ca83b7075a) (w 0x12a46d28ff501e6 0x2ec05a80f501da 0x13a43f987e307da 0x74c05987f70cfe)) (q (w 0x45c19781190f9e 0xcc603687e90fda 0x2a6c13a812d0ebd 0xc0c77280cb1122) (w 0x1f84113833305f2 0x19fc20f8079034e 0xf120d3c7f30fee 0x1e443af840d0b92))) (q (q (w 0x392c199871f0606 0xd5c4db87e1044e 0x29f423580e90a9e 0xed435484430976) (w 0x13a46d287f3034e 0x1b43f487f70cfe 0x1964704836a834f 0xe0401a8477074a)) (q (w 0x3a1c76c877f1536 0xeb43c687910e4e 0xcc45b781a7076e 0xcbc08c87cf1fea) (w 0x12a46d280f3022e 0x2ec05a80f501da 0x13a43f987e307da 0x1fa43fb867f0fda))))) (q (q (q (q (w 0x69e0e980b300da 0x6641e081cf15ad 0x249450d8a4f1ee6 0xcc63f987cf14e2) (w 0x1d842f78d7b1c95 0x5f403b820f0e3a 0x48454083410e86 0xcc40428a2f046e)) (q (w 0x3d4c2ab87e10806 0x69c3f383170e1e 0x12a46d281170d6a 0x2ec05a80f501da) (w 0x13a43f987e307da 0x1fa43fb867f0fda 0x69e0e980b300da 0x33c11382191bcd))) (q (q (w 0x26de66e8cd1127a 0x19942d5819f0b41 0x16bc6fd419f8cba 0x1b4c3e58de305ce) (w 0xcc43f088d9033e 0x1ad420f83f307de 0x1c3c03687e909d2 0xf143b0419f8806)) (q (w 0x4842de83570e86 0x110c04286cf08d6 0x67c1da842d0d52 0x1f9c38785570806) (w 0x1fb42748da5022e 0x11aa042c06d0fd2 0x4861e383cb19b2 0x1f9c3878557010a)))) (q (q (q (w 0x16240d387e5136e 0x12a46d280f3022e 0x2ec05a80f501da 0x13a43f987e307da) (w 0x1fa43fb867f0fda 0x2160e980b300da 0x19fc37086251b4d 0x369422887ee81e7)) (q (w 0x4940798dd91b76 0xbf43f087cf0eca 0x8ac11182190702 0xce43928335044e) (w 0x2cc23780bb016a 0x19fc3f9899d07da 0x1fa427480850fee 0x1fb40e987e300da))) (q (q (w 0x13fc21d847a81e7 0x3cc61787e4834f 0x3232042c0850fee 0x5f459886a90bde) (w 0x10941a08a81076a 0xcc45178237083e 0x1ad46d285570806 0xfb403687e909d2)) (q (w 0x1c3c093867f0fe6 0x3ce7a987e1062e 0x10ec23b8fff08f5 0x2ec05a80f309fe) (w 0x3ce33f80b30526 0xf2c354819f0769 0x1fa42748c750da6 0x22a198c70f00da)))))) (q (q (q (q (q (w 0x39c0718041041a 0x110c25d811308d6 0x10b41da80770d52 0x2a04177846f033e) (w 0x155c19883410676 0x13a438781271b4a 0xd4a071c06d0fd2 0x67c071842d158a)) (q (w 0xbbc1738121114a 0x13a46d285570662 0x1c3c093806d0fd2 0x486704875e81c7) (w 0x1c9438f83050f2e 0x1cec373865b0bf2 0x13fc21d869f1bb2 0x1fcc1f6858901c6))) (q (q (w 0x2ec3f282590cfe 0x2143f380f3016a 0x1fdc3f181d30166 0x45c78c40858fda) (w 0x15e02b87c081c7 0x1f843b185b10e4a 0x1f3c20182250442 0x1c2c2748c910aae)) (q (w 0x1c94207805681e7 0x1f843b188e30b62 0x4943e782250442 0xce418182fd01e6) (w 0x13a46d280e3066a 0x15e33f806d0fd2 0x13fc21d8fa7118d 0x19445bd40f38cfe)))) (q (q (q (w 0x14041bc8e051b4e 0x1fa42748057033f 0x2d4079867f00da 0x2cc2c482930176) (w 0x15e30f87e303a6 0x9d457f818b02d5 0x96438e87510666 0x2ec110c93d0602)) (q (w 0x1f9466e80cf019a 0x1f8c0e9858900ae 0x24942018f7280af 0x13a46d28c910aae) (w 0x67c385806d0fd2 0x2ec05a87ef01e6 0xa4c7a987e1204e 0x1f8c0e980b30b12))) (q (q (w 0x1b43f484e90cfe 0x3c2a079c1270c3e 0xd4c01782c712fe 0xbbc31d8c0f114a) (w 0x1b3c4e6846b01d2 0x1aa422184bb0da6 0x1c2c2ab8423076a 0x67e274812710f6)) (q (w 0x2a045f686090c85 0x176c61a8c750d56 0x67c286853f076a 0x49c550887b01e6) (w 0x2cc23780570fce 0x1b43f484e903a6 0x1fb43fb80850e16 0x18bc2e48ebc80af))))) (q (q (q (q (w 0x1e447cf840d0c62 0x312407a8e84810b 0x1fdc02b87f309f6 0x10f472340f383a6) (w 0x392c4ec8934833f 0x2d44638c29007a 0x1fa405985890176 0x125c14984fb00da)) (q (w 0x38fc3f0852b08de 0xcc630f87e303a6 0x228c18383050241 0x14ac2d885771216) (w 0x486386867f04b2 0x16f42ea87ab0fdd 0xd06236889306ae 0x102c20284a90f21))) (q (q (w 0x12f429a853301da 0x1c3409087e10682 0x2ec110871f0fce 0x2cc2c4846f092e) (w 0x67c295806d0fd2 0x96427d867f12fa 0x15c07983310fca 0x15e3f187f703a6)) (q (w 0x3ce18381591275 0x15c036901d0fd1 0x1c9c21990368243 0x134c1d6846708da) (w 0x14e427c84f5097a 0x2ec05a811d1892 0x1fa40598d150fce 0x886209867900da)))) (q (q (q (w 0x353a198c22719d5 0xcc43f39031205a 0x104c24b82210fc2 0x1fb402b81d308de) (w 0x40c20e9c7e30242 0x88634487031f0e 0x15c78f81d30fe5 0xbec26988e283a7)) (q (w 0x71c27c84f503da 0x312419c83350a72 0x104c12c811d04ea 0x74c3f281210fda) (w 0x1bea0e9c7f30fc6 0x1a2403687e90e06 0x352417c8c948683 0x1fb41a087e703a6))) (q (q (w 0x1f42090c0570242 0x14a0e9c2270456 0xe447ab405387fe 0x1aa45d88aaf0b76) (w 0xe4402985aa878b 0x10ec54d808480a7 0x33c580440f88f6 0x1b9c23986de88a3)) (q (w 0xc143508b9f0542 0x9642288f5b0e4a 0x14fe7c781c28953 0x4cc2bbc9d7154d) (w 0x1b3c42c85bd0dbf 0x2cc55546fb9876 0x1f067a687ad0e87 0x4cc3d68d6d04f5)))))))) (q (q (q (q (q (q (q (w 0x228e3b28bae9127 0x27e2463c3751a01 0x1aac29f490b8b7a 0x1b5c36985e30cd2) (w 0x26de346902a8a7f 0x23da4ebc0bb1b15 0x22b41618fe9020e 0x276618f868d061e)) (q (w 0x22a24edc2591b25 0x182c54083b509ca 0x254437c49f98c1a 0x27e6603831f13f2) (w 0xbca50dc4e50769 0x12ec3e486d301d2 0x1bdc1da866109ca 0x1a9c60389511946))) (q (q (w 0x2a862018c509537 0x11a40ea864306ae 0x233c445888d0166 0x70c1da85dd0c16) (w 0x2a6c699832509ca 0x27e441c89511552 0x2c0660386a704e2 0x27e440f832b1535)) (q (w 0x254254dc2711602 0x2a6c3538c93180e 0x17542d68d229603 0x2dee0598f4c9663) (w 0x2e563ef84210c85 0x1eaa5d7c161146d 0x16f455247438e86 0x92c162834c954b)))) (q (q (q (w 0x27e41f58818991b 0xb140a182889a0b 0x118e23185849a2b 0x3edc45286691a29) (w 0xbb412582c5191a 0x341668287f6991b 0x2f641da83251945 0x348e24b84669a2b)) (q (w 0x2396177831311c9 0x190a6a7c4430ce1 0xfc46b6c5dd03aa 0x1f6e20c87da9af7) (w 0x362e353832d1a65 0x28ea6d2cc0f08c9 0x1aa47ab4dfb8cca 0x303a3a0cc3b0e82))) (q (q (w 0x36ac7904e47800e 0x216473d885a9d0f 0x1bea75ec8131002 0x30d237dc7c10cce) (w 0x2a9c33386571e76 0x3b2609984e90f82 0x156c6b7879f1f21 0x3872770c4e90686)) (q (w 0x190a785c46b0166 0x10747098f1987fa 0x1614748846a9e77 0x3e1e0938f3a9d23) (w 0xd167c3834510f5 0xb9c5408bed129d 0x3a441a28f56929f 0x30cc6bd8922868b))))) (q (q (q (q (w 0x324a6bdc60b0d1a 0x16dc4b94f878a16 0x145430586890df2 0x25ce20e84e91746) (w 0x3e9e2748cff0fed 0x20946fc900d10b5 0x24b43068fb79866 0x182c7db4ff5977a)) (q (w 0xed44008859177a 0x3fd460388b109ca 0x5527dbc8591002 0x9945b082bf1562) (w 0x149c5544ff585da 0x40763a4887a9fff 0x176c46486a9076a 0x409e27482ed18ea))) (q (q (w 0x199c1768aab16d1 0x402c3fb502b9192 0x3f7c578500b89d2 0x36ac3fb87e51fbf) (w 0x2bdc251503789d2 0xed4221850b08d6 0x301c35384e912e6 0x3f7a251c2c91a06)) (q (w 0x15c24b9c4e91b56 0x3f5257bc13506c6 0x10ec5394fd59502 0x41162f78da29fbf) (w 0x1d02825c31f1945 0x33a40e1504da052 0x199435586dd1bea 0x2a02827c5b30baa)))) (q (q (q (w 0x325a674c24b19d2 0x5cc12a5051863a 0xe5433886950b62 0x24003855d04de) (w 0x11ac1ab83750ada 0x30d42de82770166 0x13a41d886a90886 0x108c321426f8382)) (q (w 0x9bc1da85db06eb 0x368c3f8426f8496 0x9bc2f786090d2b 0x13a47ea846f04b2) (w 0x1f8c3f782930db2 0x70a137cf530fca 0x142c66982d71552 0x234c3e483b50886))) (q (q (w 0x334e27487f7180e 0x1454829cd8b0df1 0x13a482ac7f70c16 0x13a464188c6a0af) (w 0xb5c2ee82f2918f 0x110c25d8c350da6 0x1d0282cc4e90d52 0x2aac493504fa09e)) (q (w 0x2a0c6da80b30be6 0x9640b08451111a 0x368282dc37f0cf2 0x17bc82eca730caa) (w 0x17bc650505f89e6 0x418e6a889e0a0c3 0x39ee3f08e7b0fdd 0x39ec1a0c3410fe1)))))) (q (q (q (q (q (w 0x1ad47b08d030b7a 0x1b7c4324e7b8db2 0x1ad444f5065900e 0x13a419785670db2) (w 0x289c82d8340913f 0x13a419786b50fc2 0x1b6435a889f1e4e 0x110c285849b065e)) (q (w 0x41421a0cd031cee 0x1ad47d4849b8c2e 0x2a4089489f89d2 0x5fc1c885aa8153) (w 0x17bc6234a278c2a 0x2cc23586611b46 0x3d4c3f25051911a 0x40c418987f120a2))) (q (q (w 0x1b6435a87ef1ec2 0x13a43e583d10f92 0x23b282dcd030d4e 0x17bc6a089e10196) (w 0xc743f8837f0df2 0x3ea635a8fa90c5a 0x3ea2833c6571b41 0x340c82d8e770a16)) (q (w 0x19a41444fa989d2 0xbb416288c90292 0x278417c881aa0d3 0x3fec30c86f8a0d7) (w 0x1984235506d9c0e 0x41c605180c6a0df 0x41ce1a88d130b45 0x231a83ac2bf1e65)))) (q (q (q (w 0x31d436985db0cce 0x156a770c4e91dc2 0x1b4c7fc83438686 0x336c1a18ba48ab7) (w 0x156c33388c708ca 0x6621a1c4e91dc2 0x34022adc7dd124a 0x13a47ab8e7719b2)) (q (w 0x2f7e28a8bde99b3 0x366a66dcdab15e1 0x5841bf8679140e 0x34062798478940f) (w 0x1d8a6cdc2391501 0x3b863928e77860a 0x30ca409cfb71025 0x16f42f788cf1fb6))) (q (q (w 0x2d3c6d185b7103e 0x20dc09985891ab6 0x3f4c41c4fb78ffa 0x27e460386a71f6e) (w 0xd5c83789a69f6f 0x16f4366856d1b16 0x40a47fd8cd4934f 0x2cc4d388970c7a)) (q (w 0x269e1388fdb111a 0x3f666518fff1fb1 0x233c36985dd2052 0x157c6d185ef134e) (w 0xbe46a849a78d4e 0x5847178a83146e 0x27e44d3880306fe 0x18024d3c5890b6e))))) (q (q (q (q (w 0x29cc3de815d16a2 0x6438e8a231b46 0x2a9c13d86590136 0x1b640998ea512a6) (w 0x368a04dc55f0cf2 0x1fec685c32b1a16 0x209a04dc61f0136 0x301c4d3809b1fe2)) (q (w 0x269e55388048137 0x354660386a71fa6 0x9646a88fd310c5 0x233a6a8cc070d4e) (w 0x110c2de83b51af6 0x95c32b8da90ade 0x20144d388290266 0x1c924d3cc070aca))) (q (q (w 0x97400c8bb51e2a 0x1eb413d865904b6 0x2ed633c8133154e 0xccc5da8f1f0ff5) (w 0x35444d38d4905f2 0x2fa24d3cfb70136 0x21644318827023a 0x3edc04d8d51134e)) (q (w 0x37e480688388137 0x25445e249a7901e 0x203c3fe89a7103e 0x26c4fc8c07106e) (w 0x1d8427a8fde934f 0x304475386010f7a 0x288c6d18165023a 0x2aa47de4be98abe)))) (q (q (q (w 0x187c5f44c118df2 0x34525f4c6790db2 0x25444f38aa909ca 0x302c60386a7102e) (w 0x279a5f4cbe91553 0x328c1da84e50a3e 0x2fa440a8c0b9fc6 0x342c4064be9980e)) (q (w 0x1a9c4a88c109a17 0x2fa46038d0b208a 0x2aa44d3809b1026 0x3e141da4aa98136) (w 0x2ef424b83230f3e 0x2aa441388150d1a 0x26c40989a717d2 0x21fa04dc46f180e))) (q (q (w 0x28dc4408a730536 0x29cc32c8aa69027 0x1f843fb84fb134f 0x2fa602b88049553) (w 0x2aa413880570fe1 0xeb443a8aa69553 0x269c1e0836309fe 0x216c75e89531d4a)) (q (w 0x40a4430812107b6 0x26c55488010df6 0x15c43146fb84e2 0x1bee37d87ee90eb) (w 0x34124d3c6591ca9 0x205a554c83f0c3e 0x8ec00e4c1180ae 0x3146d24d05837a))))))) (q (q (q (q (q (q (w 0x232481586d70cce 0x177400e4d0b85da 0x181c12680790c86 0x45c3f883b50f9e) (w 0x14cc29a8403082a 0x13ec68584bd09da 0x304424b87e70f3e 0x2aa43f08df908de)) (q (w 0x27fa3cfc6fb0136 0x12f429a81170eaa 0x1f8c24b87e71a16 0x2aa427d879f08de) (w 0x1e7e3f6809b0df6 0x3d22608c40b1d95 0x1014685cadb0f1a 0x13ec5b785371bca))) (q (q (w 0x1fe440e8d15823a 0xe6c32a89349aa3 0x2cb40e385730ade 0x2bc40f488e30672) (w 0x14d420284bd1b56 0x47456d8c110a6e 0x1ad440587ff16de 0x1fda1cdc61f08de)) (q (w 0x35441cd8b2d9a2a 0x26e04d86fb0f3e 0x1c743ad805b1d41 0x38140fa85ff0f7a) (w 0x33c43f86e91ca2 0x37e43758301033e 0x1fb21cdc67916de 0x20e204dc7ef0136)))) (q (q (q (w 0x1bae3538c9313f2 0x4cc44b85bd0aed 0x301c4a889e68aef 0x1e7e6038c0a8df7) (w 0x1a9c6518fff1f79 0x34560c589fa9817 0x19e45be4d51969e 0x14dc6f28d0b16fb)) (q (w 0x1b8468a8a969b4b 0x157c19c833505fa 0x3d5c550894e952f 0x2cc4748886f06ae) (w 0x199c35482ef05da 0x33fc61d88dd0cca 0x159c30f86b51b0e 0x197c37b4aa18baa))) (q (q (w 0x38bc09582f91f56 0x233c12c86eb04ea 0x324c54d845d0baa 0x3cc2375c4f30d4e) (w 0x1bae27986eb13f2 0x197c4728baf1071 0x96413a812b1f56 0x27e41da8d7b103e)) (q (w 0x1bac5988a9b08ba 0x13b427285d5119e 0x207232fcaa10fee 0x197e32f880f13f2) (w 0x197c138879f1551 0x67c1828ff68cbf 0x2a2375c25908a2 0xfd41f88537022e))))) (q (q (q (q (w 0x22021f8c94f0806 0x207c41c8a371752 0x2cc47ab86eb07e2 0x17546fb82711e16) (w 0x1aa435586670cba 0x1a5c37382f911ba 0x197c27d86791876 0x190c54c8fb487e3)) (q (w 0x2cc47488bed06ae 0x23742ea82ed05de 0x30ec35586670cca 0x1b8c2f783f10fce) (w 0x13ec33c8c3b0d2e 0x316c7ad43f18cbe 0x67c375827508a2 0x253c1da46eb84b2))) (q (q (w 0x190a3cfc4ed09ca 0x1a5c37185ef1f9e 0x13ec2ea879f1476 0x2440f0801c8f3f) (w 0x19e43cf87e6929f 0xfc425e85330806 0x26c3f0865f09f6 0x100c108864287e3)) (q (w 0x1f3a32fc5370672 0x35b4179479f8842 0x17bc32f811f0f3e 0x3d5c3fb84fb0dc6) (w 0xcbc33c82711e16 0x1a5c33385d519fe 0x237461d86a90d56 0x2a44143846a8f3f)))) (q (q (q (w 0x8441128b949523 0x2a447ab860f0672 0x22ac40e8cdb023a 0x17542b3861f0d6a) (w 0x30ec354866719fe 0x47432f48ab91ba 0x175433c86e30bde 0x22ac27d8c3b0d2e)) (q (w 0x182c3fb465f8f3e 0x8442018643076a 0x175408e83390a72 0x197c25e84ed09ca) (w 0x1e7c27d8c868f3f 0x26c1f8865f097a 0x8ec0e1409b8fda 0x41446c288088477))) (q (q (w 0x1fe41899031100a 0x200c40387fd1016 0x78c2f483d10d6a 0x311c059906e87e3) (w 0x20dc4138313111a 0x18a232fc5771866 0x200e2f7879f8826 0x419436f88690cbe)) (q (w 0x78c2f483d10b7a 0x30cc6fc880c8cbf 0x20744079031102e 0x17bc6a8862a901b) (w 0x20748188817101a 0x197c40c8815101e 0xfc60f185bd07e2 0x1f44406cac51811)))))) (q (q (q (q (q (w 0x1ff41738a810236 0x20343e94815822e 0x203c1738a810236 0x45c40a865f101b) (w 0x17a41ec83cb07e2 0x48c04843f183c6 0x419232fcac500ee 0x1f4a40bc4fb1892)) (q (w 0x25a41738a810cbe 0x16f440b8819101e 0x78c2f483d90796 0x1fba1f8c3f109f6) (w 0x45c40a880d0dbe 0x17a41e583d907e2 0x20721f8c5bd03c6 0x197e434880b0f82))) (q (q (w 0x168c2d0817f0729 0x2a04402817f8b76 0x11bc40387fd13d2 0x1f0431088648dbf) (w 0x203627d8537102e 0x2a023e0c7c10fdd 0x1f044078a9d02fe 0x13ec37185ef0dbe)) (q (w 0x199433386970cbe 0xfc444b86cf0cba 0x1eda0bfc67908de 0x17c46a843f189e6) (w 0xbb43f346df94c6 0x5fe04d817f102b 0x741f785bb0b41 0x2fa240bcac500f6)))) (q (q (q (w 0x22ae27d880713d2 0x203454cc0571539 0x13ec33c86e31156 0x1a5c35386670cbe) (w 0x1f4a406c3af0f96 0xbbc540811b102e 0x45c3e0880f153a 0x1b8c2f788ab101a)) (q (w 0x197433c865f09f6 0x1aac34b86670cca 0x20541d787cb0d4e 0x32820bfc09b02fe) (w 0x7232fc31d0c2e 0x1f443e0cac500f6 0x14cc08b811b0806 0x2a0432f87ff0a6a))) (q (q (w 0x1ff481482e705de 0x203627684bd08de 0xc4c40bc6170df1 0x375a189c2ef1502) (w 0x2a0432b825b03d2 0x20744398133154e 0x22ae1da831310d2 0x20fc55382591e61)) (q (w 0x13d44558837101e 0x22ae27984fb09f2 0x410254dc5270625 0x96412e88910176) (w 0x4cc553827b0cb2 0x2a6c434881d153b 0x203a54dc679076a 0x410254ec837153a))))) (q (q (q (q (w 0x196412e88910032 0x1eb40998aa704f6 0x1f0454046eb8dd6 0x1f4c3e0c2ef05ce) (w 0x1f4e20188190832 0x1bac43287c10fb5 0x2a7454d83b50fa6 0x14d429981170806)) (q (w 0x1eda375c6791156 0x20fa30bc61712a2 0xed449686171d0a 0x203437582ed1076) (w 0x5fc25e84e509da 0x45c583417f8136 0x1ede19e80928dd7 0x3c9c3a1c7431e99))) (q (q (w 0x1b4c43485bd0cce 0x1f0635a88a90dae 0x233c2f4831f1c05 0x104c43947d3822e) (w 0x1f4e29a85330fa6 0xeb478a80b50e4d 0x15bc59483b90caa 0x19e409987a90f56)) (q (w 0xd323d4c4f509f2 0x76418f87ab858e 0x13cc46788ad0bd2 0x2ba402a87b68fb7) (w 0x287403c81230332 0x10643d487df0c4e 0x21cc1da881d0266 0x1ea620187db10d2)))) (q (q (q (w 0x1a9c45682c706a9 0x356c5714355822e 0x207408d87df15d2 0x14e408b835510d2) (w 0x12f43e984f30f52 0x1f843e084ed09ca 0x1ad41388f2686ab 0x21d21aac7e706aa)) (q (w 0x13ec36c886513d2 0x2a623d4c6d30d2e 0x16f436c87a90e86 0x19e437186670dae) (w 0x1d0e369869709f6 0x1ea63f989690f9d 0x48c11b47b789f6 0x14a408847b78f6e))) (q (q (w 0x70c2f48201075e 0x3ac08b8e0306a2 0xbe469180c30f6e 0x1aac35487430dce) (w 0x1b5c36986670d2e 0x1b643f0867908de 0x26c0bf835509f6 0x1d0e70185e88a53)) (q (w 0x4cc1dc8c591031 0x15b643f856f0ada 0x15b4432841118b1 0x1b442de85e9038a) (w 0x23f443f86970c9e 0x1fca2b6c4fb0dce 0x1b8c09087f10be2 0xbe43a186d10d2e))))))))) (q (q (q (q (q (q (q (q (w 0x14d429981170ada 0xed22b6c4fb0cf2 0x1b440f2809100f2 0xcf445286e70d2e) (w 0x27fc8178ae905f2 0x14d429981170806 0x12f427284ed0ada 0x13ec3f086790a52)) (q (w 0x1f9c04d817f06aa 0x21945da881882ff 0xe743fd41e5844e 0x1bdc1db868d0f1a) (w 0x13cc27c84f50f96 0x202c81d82230d4e 0xbe419c81e5100e 0x41c67b4355866a))) (q (q (w 0x2cd403b8b390122 0xe743fd82651866 0x130c3e5878d07b2 0x74c20486a7112e) (w 0x201c405892d0446 0x41e20182f10422 0x379408382270fe5 0xce419a85350a6e)) (q (w 0x41e04d817f06aa 0x1f2c3fd83b71cb1 0x202c11186a7166a 0x354443541d3900e) (w 0x1be47aa85bd0bde 0x2194439892d112e 0x13e427a81d3044e 0xbe41aa810709e6)))) (q (q (q (w 0x26c0bf8339066a 0x1fea083c17f023a 0x104459a88e305f6 0x7b4403880b0446) (w 0xed440b892c83a7 0x74c11381e510e6 0xbe427984f909ea 0xce419a85350a72)) (q (w 0x12f427284ed023a 0x41e04d817f020e 0x26743128dd90f19 0x342c40341e58672) (w 0x14dc6f28b7d03ca 0x41c08e84fb16de 0xcd2083c09b02fe 0x10443fd878d073a))) (q (q (w 0x14d429c8b3509ea 0xf6c0e2811d0a4e 0xf5425e90290bd2 0x201c35388cf0da6) (w 0x7943ff8e4e83cb 0x21aa0f2c46f100e 0xd5637b8df90d12 0x20ac1aa82f90669)) (q (w 0x12f429a84f311e2 0x219443986a70da6 0x4740f28ad103ca 0x2dbc6d281e486ab) (w 0x41c08e835509f6 0x37ba083c09b02fe 0x17bc13a80b51916 0x1be412c888d1dea))))) (q (q (q (q (w 0x16f462484f31012 0x1fe4402880d112e 0x202c1768ca51c92 0x159c35a88070ffa) (w 0x79604d87f282ff 0xbce17982cd11c5 0xbca1aac123129d 0x17bc0f7821f15f6)) (q (w 0x14e4314863109a6 0x2d43938ac885e7 0x96444684510176 0x2b141aa45298cf2) (w 0xb9c37c8d4106ab 0x207c571882f0faa 0xbcc20184190a52 0x1a9c58a84f509f2))) (q (q (w 0x11d46fe42f389e6 0x1be42f7856d9506 0x33243998ca502c2 0x19e435a82f3101e) (w 0x5842b642f389e6 0x3d541f888390bde 0xbb41748f310386 0x225c2de85e105e6)) (q (w 0x1fdc27986790f92 0x41c0bf81e51892 0x14a429c42f38136 0xed21f8c53509ea) (w 0x15b679885298626 0x203c1da86171259 0x15b41f885290e67 0xd521f8c53509e6)))) (q (q (q (w 0xed43ef82e700f2 0x100c20c83f1107e 0x12f427284ed0a72 0x26c0bf81e505e6) (w 0x10ac4a7417f820e 0x203444b85e10cbe 0x46c3e88ac500ee 0x1ff440582e71502)) (q (w 0x5fc08b81070136 0x1ec401e847685e7 0x3de40f786591122 0x3d4314863104ee) (w 0x200c37c43558a62 0x16f42f089511b16 0xc4a1f8c7f7112e 0x40a4209853309e6))) (q (q (w 0x7541274313897a 0x38bc34488388a63 0x33541f982f91246 0x1e42b68531129e) (w 0xed408d87d712a2 0x26c13883131c0e 0xc4e27684e5022e 0xc4c39986730a51)) (q (w 0xfc43fb84ed09ca 0xbcc0f2817f020e 0x17bc637835082ff 0x13cc3e886f90246) (w 0xbce29c85350832 0x1bac10890610c55 0x16f425e902905e6 0x202c65288cf1152)))))) (q (q (q (q (q (w 0x1eaa179c8070ffa 0x1be42f7862b0422 0x13cc1388313863e 0x2c543f987e70a6a) (w 0xfc6353853509e6 0x96443580cb1b25 0x20ac34485270a0a 0xed465289b71f0a)) (q (w 0x38d2282c1171076 0x2c541894529897a 0x233c2f185bd0a52 0x3352189c6a70da6) (w 0x70c03c801d064a 0x46c30b87d7049e 0x45c2828313076a 0xbcc33c827107e2))) (q (q (w 0x17842f185bd0136 0x139425e8107119e 0x3c9c0bf86a70da6 0x410a0bfc7f70d6a) (w 0x194c63842f389f6 0x130c7bc827715ae 0x13ec26980f506aa 0x1fcc35a8e850627)) (q (w 0x1f842b387e30cf2 0x41c0bf82f305da 0x19447b142f38136 0xbcc3f3432593d2) (w 0x27a4328887685e7 0x13ec62481e486ab 0x60468c43f182fe 0x14a64528f388a0b)))) (q (q (q (w 0x1b5c2de85e30c62 0x45c2098e85097a 0x15b60b08eea8a63 0x41c04d85310fe5) (w 0x1f9c1f882f302fe 0x2d405d8b9c820f 0x12f4582889682ff 0x1be40e985ef0a72)) (q (w 0x312427984f909ea 0x202c19c833505f2 0x39fc0f281070136 0x4740f2810715a2) (w 0x7e41864107820e 0x41e08387ec83a7 0x37fa0f2c2f9155d 0x90c58442f38be2))) (q (q (w 0x88c1ce43f19fea 0x1f9a298c339066a 0x185e29581070e1a 0x317c32fc0f504f5) (w 0xd8c55a46738266 0x19cc62446eb80b6 0x67c78746738fe6 0x1ccc448897c8e67)) (q (w 0x1d0e33c819f0e4e 0x23ba1f8c2ed07e1 0x134c26183ad0e66 0x1cce74283ed0dd6) (w 0x104620884d30a65 0x40bc1f887330fc9 0x19e43f18e7f022e 0x1f9c3f986731a36))))) (q (q (q (q (w 0x1c0c3f343f18fde 0xfc4269c4fb0fee 0x19ce5be853687e3 0x41c3f0861707e1) (w 0x1dc68243f18a56 0x41c37f8b2c8e67 0x1eae1f887e10a56 0xfc43d583310fe5)) (q (w 0x7e42ff43f18fc2 0x16c1b545ff8dc6 0x1eae20989830746 0x41c30b84d32085) (w 0x87c69044d38a56 0x2ad400d81991e56 0x10f443f872700b6 0x1e343ab83ad06aa))) (q (q (w 0xa6c10f8c588c2f 0x2ad400d8fb30332 0x11ec1d6874300b6 0x1ede33c83ed0c2e) (w 0x16e2189c6790625 0x4ac2c285870ac6 0x18c40cc83570b7a 0x1f06114805d1496)) (q (w 0x14ac083870d0fe5 0x11ec18b8fc08fa3 0x1edc30b87e50eaa 0x1d743be87ab0702) (w 0xc4c26187f10fc6 0x3a141f683550822 0x1f8433c87f709f6 0x1b435a87030fa2)))) (q (q (q (w 0x134c1f88567020e 0x11e2189c7e70a56 0x29cc1bf86551c2a 0x13d426185348703) (w 0x1bfc59687e087e3 0xc4c29581070fe6 0x134c56887e089a7 0xc4e189811d0626)) (q (w 0x134e708887f18b1 0x2b2230bc70d13f1 0x1eae29b85350986 0x223209dc0bb0275) (w 0x1eac3a187b78176 0x170c69086e68f57 0x4c2b885730c9e 0xeb43a18363156a))) (q (q (w 0x19e41f68e850986 0x32c44047d18822 0x1d4c74b87908fa7 0x29cc1c086510876) (w 0x1f563c685308703 0x134a3ebc70d198d 0x88c3b244d3838a 0x21fc0e28c588fb7)) (q (w 0x1d023efc2f9114a 0x18fc20183f31b62 0x16cc386824b0fae 0x32c62a47d78baa) (w 0x1ffe0668ef28ff3 0x2d47b980370e3d 0x383c3ff82a3111a 0x13d427c86791822))))))) (q (q (q (q (q (q (w 0x3b3a01bc13b04b2 0x31fc15182ff05f6 0xe8c00a836a8277 0x36e41514803874e) (w 0x3754401847506fe 0x383c3b0877f0f7a 0x104c27a84f909f6 0x3e546d648059822)) (q (w 0x157c2fa83a71d4e 0x104c1bf8da31446 0x200c3bf8e0e9013 0x14e41d183bf101b) (w 0x1c7421e8368902f 0xe9c00a805f0e5a 0xda61bf8ef50746 0x16aa396c0b51119))) (q (q (w 0x3b343ea48198cca 0x2dc458087f2903b 0x2012415c6d90d6a 0x104c12c8679006e) (w 0x20ac03686b51892 0xde295846f092e 0xdc08d83690fe1 0x11bc24b882b0826)) (q (w 0xc4c0c4852b0cf2 0x1ad479382710242 0x3bd449440378db2 0x2d417f82fb038e) (w 0x223419a82750fe2 0x96408e83390f6e 0x1ede01b82710242 0x207237dc6ff0df5)))) (q (q (q (w 0x1fcc204880587e2 0x14dc29a84bd0df6 0x1bee3db87e3006e 0x301c4f38c0b1435) (w 0x20143f9482b8dfe 0x1bec27984f91056 0x4743db80370fc6 0x275c3f74037806e)) (q (w 0xeb43f987430fae 0x19cc1898adb0f56 0xdc3fb84fb1bca 0x1c34646467384b2) (w 0x9243ef834a8df7 0x1bec3f987a90246 0x1f8c17688cb15b6 0xc4c0c48de50ce6))) (q (q (w 0xdc3fb84fb0fce 0x15c40987f08ce7 0xdc3fb84fb04e2 0xbe426988a48e87) (w 0x40bc20882490696 0xbb446586fb0fe6 0xc4c0c487430fc6 0x13ec3f38673022e)) (q (w 0x1fca269c0370fee 0x16bc2d887ef0fa2 0x11dc2c787f1202e 0xc04728887f0dd2) (w 0xc4c33c87f709f6 0x276201bc4d3006e 0xc4c11087030c2e 0xc943f942218fce))))) (q (q (q (q (w 0x134e6f28380864b 0x19e413880570fe2 0x8843fb87e7205a 0xdc3f283130312) (w 0x5d43e982b28b1f 0x2a7c06187f1001a 0x1f8c7c58fc717a2 0x62446087e7205a)) (q (w 0x185e01b87e50626 0x45c3f88a210649 0x185c138858f00ae 0x1f9c81682210fee) (w 0x1f9418981891182 0x147c55f4057806e 0x1f246bd8ffb076a 0x1a3437f8c071162))) (q (q (w 0x2ec1c4900e8443 0x1d8c12d8277016a 0x1e3431282230432 0x102433c83f10672) (w 0xdc3f282210fe6 0x9c409087f1065e 0x14d425e85371bca 0xe043fb422180ae)) (q (w 0x4843f88de50442 0xc4c0c4867904e2 0x1fe447f4221806e 0x15944de8da90866) (w 0x1f9434686a70626 0x306c4964325806e 0x1a3413282c105e2 0x5dc1918d188703)))) (q (q (q (w 0x301470583250286 0xc4c54f82c10702 0xc9601b87e504ca 0x354a1c4c67909a5) (w 0xacc47b817517f2 0x3d2a1f8ca9f0582 0x2a7c16083f11e86 0xc4c0c4838887e3)) (q (w 0x1f8c19287f7006e 0x38fc3f843898442 0x1f9418987f30712 0x1f8c19287f7006e) (w 0x5dc13c43898442 0xe241aa87f10f86 0x1f8c16083250fee 0x1f9418986790442))) (q (q (w 0x202440b4221806e 0x4843f8841306fe 0x1fcc189818900da 0x1f942798b350dfe) (w 0x88427d87f7006e 0x12847a18bf884f3 0xcac13c82c1153e 0x1ad411084fb0fee)) (q (w 0x47401b87e50626 0xddc2cb403780ae 0x8867908f4280af 0x19c213cc1210fe1) (w 0x3f0c17482671112 0x40ca189c6a70d12 0x1f8a192ccdb046a 0xe263f087ef1d92)))))) (q (q (q (q (q (w 0x26c1c490270fcd 0x398204dc0371ebe 0x1fba269c37f167a 0x1f843f287f11bf2) (w 0x20942698f5e8b1f 0xdc42d81071002 0x1fc450387e0820f 0x41c2c78fa70fc6)) (q (w 0x207c177834489a7 0x19943858c7509a6 0x175461a86670d52 0x205408384e90b1e) (w 0x163c2ea870b18ea 0x3e442ab44d3820e 0x8442798f3b0c2f 0xcd408b8cd111a2))) (q (q (w 0x1aa434b870b0602 0x1f9427485d5186a 0x134c083858f1f4e 0x220421e8c28820f) (w 0x3e4c13a44d394e6 0x196432a843d1692 0x189633c8a731102 0x106c1b582251ccd)) (q (w 0x1d843c8879b0efe 0x13fc1d283a70772 0xdc3f6441b8a02 0x199c35483448ce7) (w 0x33ec4e682ef0cca 0x13a41c487e70baa 0x33ea1a2c6730e16 0x13a41a2809b102a)))) (q (q (q (w 0xe2433943458ce6 0x384c09289248713 0xdfc279841b1eae 0x1f8c3f886251e16) (w 0x1c2c30f803700da 0x273435486670ace 0xe247d387e109d2 0xd1433981070526)) (q (w 0x13fc0718a968713 0x17ec57b84d309e6 0x157c752869503d2 0x1fc43f7903719b6) (w 0x1c2c1a284e90526 0x1f8433981070712 0x183c0fe8642868b 0x319c66d8f211ae2))) (q (q (w 0xdc47ab841d1b56 0x273433386a91522 0xe241a285d519f6 0x19cc38584e9020e) (w 0xd1609387fc820f 0x15742018b051b65 0x3cdc3f743898aae 0x39ec3fb87f30837)) (q (w 0x3cdc2bb883e89a7 0x134c41d8837101e 0x19cc083827909d2 0x227c1a044d38fc2) (w 0x36843a483888683 0x1fdc1aa85f109e6 0xd0427480370fe6 0x16e426982790fce))))) (q (q (q (q (w 0x1f9a1a0c673020e 0x19cc1a083898e1e 0x2b0c15f858e8683 0x134e33984e905da) (w 0x13cc1a282f90221 0x17c41aa807f0dca 0x202c1da8c6b15e2 0x4a41a8407f89d2)) (q (w 0x1b941088a7105f2 0x1fc45a85f114c6 0x178c3f980c301d6 0x1ad42698bd70bc2) (w 0x1aac34b88b30cf2 0xbb463a85bd0d52 0x19cc1a084e9199e 0x155a03fc7f1020e))) (q (q (w 0x1fc3f34341824a 0x39b203fc6730712 0x16f431583330bde 0xd1611387f71a06) (w 0x13cc20189130aad 0xd142f8835519ca 0x13a43f087f3044e 0x134e03f8673020e)) (q (w 0x19cc26987010fed 0x106e08387f30836 0x298c31783bd0ec1 0x37c40b482230ea2) (w 0x221c17e83030602 0x165c6ec864f0076 0xfb42f88da113c2 0xdfc33c88071016)))) (q (q (q (w 0x26404f80fa8aef 0x1e840e880d109be 0xeb43b88ad70e7a 0x376467283bd02c6) (w 0x17c453189e10b2e 0x39743f9822707da 0x1ad41bf85770fee 0x1c0401b867900da)) (q (w 0x41c269841b0ace 0x1fe3f8807f0ce6 0x1be2068c0db0579 0x1fdc603831f1eba) (w 0x9ba07dc4e920aa 0x13a401b80fb203a 0x3d7c6d185ef0f46 0x1fc3f787e7006e))) (q (q (w 0x17c434a40fb8ce6 0x1c3c82d87f7020f 0x3ec3f787f30fce 0x220207dc07f0ce6) (w 0x196a0e8cda30dc2 0x368c77386db08e6 0x2bac51e426f8abe 0x106c14c826e8837)) (q (w 0x223a14cc3011446 0x1ffc60a44d388ea 0xbec1ce875f0e4a 0x10bc23a890889bf) (w 0x10bc26989088aef 0x11d42c8442f8be2 0x415c66944d38c9e 0x9bc66e458f8e16)))))))) (q (q (q (q (q (w 0x19e412c858f0602 0xa64805426f8fde 0x1fbc33c826f0fc6 0x1f2c1d7906c84df) (w 0x1c0446987c90a32 0x337214cc4e90d4e 0xa643fb83010aee 0x1fcc3f7832f04e2)) (q (w 0x414c2f786948533 0xc043fb87010a32 0x37b22bbc7ef09d2 0x2d7c19981c70036) (w 0x189668185bd169e 0x2b64312842f0fed 0x9bc3f982990aee 0x1fc0c48ef50fde))) (q (q (w 0x1f8a137c0fb0ce6 0xfc45bb8a73134e 0xbe417e81d10dc2 0x17f451187e50312) (w 0xa66385905883a3 0x274c385887b0c2d 0x13a419782710532 0xfc674383f08533)) (q (w 0xa620e8c1d11b45 0x1f8c0e88ee709e6 0x1f9438584e907e2 0x3ec03f858f0fde) (w 0x381a0e8c26f0ce6 0x1f241918fe90702 0x1fdc380868d11a6 0x3ec197807f0fca)))) (q (q (q (w 0x744137867309d2 0x1fbc08387f281f7 0x361a07dc1d101f6 0x13a467d874119d2) (w 0x17542d985670d6a 0x33a459041078c3e 0x41c41a8861209a 0x41e73085d50b66)) (q (w 0x39844308ca32099 0x13a482789cc83a3 0x182c7ed8ffa84df 0x218482681d1119e) (w 0x3984083832f04de 0x41e13885b30baa 0x1fdc3f3889f1f51 0xdc79481070ce6))) (q (q (w 0x37bc111862a83a3 0x146482980b50bde 0x1c042de888d0fe6 0x96427485671a06) (w 0x3ff437b42999dea 0x1c042f087e50d1a 0x1f921c0c6a71a06 0x178c14c83810646)) (q (w 0x74433987f71a06 0x1fc07d81070312 0xa6c2cb4107806e 0x193c6d041d193c2) (w 0xe067af826e8533 0x1fcc2f8837f03a1 0x19cc1c081070cf2 0xfc601b807f01f6))))) (q (q (q (q (w 0xfc446088d90fcd 0xfc603f86730312 0xe041f88e570fe5 0x1fc01b86790ce6) (w 0x9ba1c0c10701f6 0x134c484426f8e16 0x17c41808cdd110e 0x1d842e48a6287e3)) (q (w 0x5a46f887510446 0xfb44f085970076 0x17c46ec867906fe 0x193c443830305fa) (w 0x1fcc2f883f11b42 0x19e41c0867304de 0x41c07d807f0312 0xc045cc8da0820f))) (q (q (w 0x1c3c83441698be2 0x100c1a08a7a8703 0x146437c85ef0c52 0x16f457887f3065a) (w 0x1fdc6818701116e 0x10be3f183f189d2 0x320b4c7f302d2 0xb0406182f10442)) (q (w 0x1f946878a9f180a 0x1f8c1c087e702d2 0x41c33984e904de 0x29ca03fc0fb00fe) (w 0x1fc3f840fb89e6 0xffc1fe811080ff 0x3ac0ab82f90b56 0x9a413382a30542)))) (w 0x41e33182570cda 0xa82090c12100fd 0xb4c9171856 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,292179843464115450011937980420),(14,62871669684270893737582734),(27,139102515896407),(41,609136323133350497794323972231),(43,896281204415586342),(52,11275468937),(53,1080969475564830864),(54,712789),(57,192968183365676),(63,139103657697367),(64,9076838540038198648975),(65,113260906021007),(66,119688342123799251673104425),(68,77380144655278989490208928),(77,76473450448206647607877696),(84,8191336257911895883918),(86,100067639189659),(87,117661972979867),(104,9076653868811560468615),(113,76473450434700800017571873),(114,23386858736341294033610822425920878059817255559286),(121,4686004449718382747689),(123,572024230804725807),(124,855785096552431751),(125,122602459422802),(131,38385880456150066664995794303767207958),(144,139102516576343),(157,19608181904555911388413609633325957126),(173,68727060865116),(180,400193167387033617867857146479880054358056),(182,10847144912193109417993),(191,215419098289421144135301373973),(207,531476438915145747),(208,6936791021115759992980),(210,8597029514596345782420),(211,572022029969711126),(212,9445881518900375175340),(221,220455974060076),(228,382851052867166270),(230,572019282331172911),(232,35667370426246371828293687),(233,4649079440771954163756),(242,75868618468397775246581878),(249,531454995955310607),(251,9335065917328211648672),(255,105015844151468),(262,13221855373),(283,633901772789642017670159401105),(285,1085469776657350801),(297,131956429430928),(298,1071984270166769830),(305,1085497268072390852),(311,9335137994716412027049),(316,139100301344855),(332,67627347927127),(334,34088551759894),(338,2576168112700791985351292166348844),(345,855785096552431766),(349,9076653869361651949718),(359,9408965512751395758175),(360,68726725247027),(367,138004615659709),(368,1108009767241474203),(369,5071174397523272421231499501068471),(377,38387748713329258184122390),(379,138551150149807),(390,4648863265240792809516),(391,9445872482560169549984),(393,2843689418449625819368372681256963087831236777),(401,140200551833772),(402,5192923329041046992433678455840937),(404,77380661434328480975610037),(408,62128917061673),(416,9445746397716005126289),(417,633901773084934052332917235897),(418,633901772974199495210396295209),(426,572019281996005463),(435,58035486826500206619902100),(436,35667112099767896559124496),(442,77380144857966263972503728),(451,292763115857379348),(452,141304224555072),(461,314470623628101488528689913897),(462,1819489987813892140),(470,224306412503116),(482,2821385950992038087209507843619720973240942654),(499,38387453479846891496267846),(501,140204712665269),(502,69826572378191),(504,9335133488916955832446),(519,21103888037221632224799630255395618820),(520,62128917299277),(525,4353895519989990350870),(535,9335133488916955381812),(536,1026939476591943827),(538,222660030251014),(543,14757823148216879308818),(552,4353823444802960957447),(561,4787215711312250152694669966196900),(572,51682885550102),(575,4353895510643671613462),(578,14966907031),(580,999917878962077846),(582,9076770979996205965462),(583,119859049816219),(589,9445881507353221144751),(592,824258248953725052),(593,2854842515467903111330416964818135086775206036),(595,7932955736791659724950),(596,172883050800934466465181422870111929384964),(597,572013781216305199),(607,53332421550148),(613,436895898468458528),(623,160630392761859272311989903526634094477316),(642,8523251547150365376647),(643,4649007398023202455628),(660,9445602263833009979441),(664,1819516376227176480),(671,633901773195632533371029479574),(685,1080943079768530980),(688,508963388110798895),(694,4685981958111276490793),(709,35667407319741115780227122),(710,51132458647620),(722,572025879535558743),(724,55531042119757),(758,5172638443557316751253578446143660),(767,7423676388583081296061343298338879),(769,38085258954455229361668140),(790,1148557008704381150),(815,51130847756321),(821,1022438075987951764),(825,139103255044183),(849,69827377356839),(850,4353927053985152688169),(856,9076816018191838306482),(859,309520677154868823049275588645),(878,9335097462319832473769),(879,4685981960860659916841),(884,69826371108926),(885,508962289739964421),(892,1153061708313116862),(908,213856219611140),(909,74357830281905344559308966),(910,216055242866692),(911,218254266122244),(912,9445602263833815408807),(913,213858904293420),(914,222652312633348),(915,224851335888900),(916,7748447747163028619411),(917,62128917282881),(918,3691421715),(919,3350793),(920,51131653160981),(921,8892267504412428337297),(922,3186967),(924,3252503),(925,391858251249393671),(926,3350807),(927,9408924967160811790390),(930,2361467000100808409132),(932,12953329760),(933,161082346160172),(935,3350821),(937,3252519),(938,106115288703030),(940,3350823),(941,216057927548972),(942,213861052039244),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(947,167679415926828),(951,3350833),(956,4612217497064990793783),(957,8523251547150365327510),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,218259904036963),(970,224307217989731),(971,222108194734179),(972,33853465129440271045066768),(974,3318111),(975,62129789829217),(978,648580475258634272),(979,1148524020670898357),(982,55529901039657),(983,77078097640790622163222678),(984,1955562061588078952454),(985,8560329705973257527462),(992,72543998542330374631268369),(993,1040432131384615062),(995,77380144857964065217847501),(997,77380587633869427754893516),(998,9408969986663807099028),(1002,34155475169369098644021280),(1005,15089945594790326706222),(1006,1080943079768596521),(1023,1787976884513071108),(1025,11953940565911384195142),(1030,247617327813474943094565208134),(1034,139100905971776),(1036,9261373541367915528358),(1037,1153061707239112815),(1038,34155733477830425617817632),(1084,572025880072405054),(1086,563009333223923780),(1087,69825297276990),(1088,56631157776406),(1089,21103522817663573781386730943262277636),(1090,1071984270166614182),(1091,572024230469492798),(1093,1153061708313116883),(1094,3691421716),(1095,572017629976780822),(1097,8117540287056481525801),(1098,531458844581601302),(1100,4686022498755535159343),(1101,8523849820),(1102,6936791021115222950025),(1104,8892344059559316725920),(1105,33854018585804027250196524),(1106,12953575596),(1107,531485236082286662),(1110,1148557008100139191),(1111,192970331111500),(1113,1148557007965921461),(1116,17114325164),(1117,1148519072331514006),(1118,55531042136100),(1119,1148536114828992690),(1120,101709120978984),(1121,572025880072536158),(1122,30240126828564),(1123,76472970819351584565772492),(1124,9445872513898734166197),(1125,101716972797992),(1126,572025880072536126),(1128,572024229194113079),(1130,69827377872958),(1131,387322213545590788),(1133,30240126607365),(1134,9445872508951536042172),(1135,1153060608666992819),(1136,69827176415294),(1137,3320765255823988736044),(1138,9408979023553701093565),(1139,959370087072440467),(1140,9408695262688423854230),(1141,77379997225459182223335584),(1142,1148541612990840974),(1145,105015844151461),(1146,9445872508950931939516),(1148,125352715100269),(1149,118210453495989),(1150,572022030372397118),(1152,1139534415481462938),(1153,77380587521269540660576461),(1154,46733808017428),(1155,1148557008301629628),(1156,572019281996005438),(1157,1031448570488528965),(1158,68725181653069),(1159,7932928714643804045462),(1160,8389607521),(1162,14832083066),(1163,571992890495352870),(1164,5570469908),(1165,201766424133708),(1166,33854018585810625662386222),(1167,139103322218702),(1168,13221101638),(1169,9445881522749001547998),(1170,9664012297),(1171,279801652587444636142385905670),(1173,76171182117838041390874820),(1174,139100905971886),(1175,3691421732),(1176,178676679950412),(1177,563012083076866084),(1178,572010484829143110),(1179,7674638247921714266145),(1180,9335097462319832735908),(1181,531458844581601318),(1182,571992890495377446),(1183,486444291267928132),(1184,314473646016437503046470606892),(1185,9076626847213997441172),(1186,9224412492627606724791),(1187,454892702644117542),(1188,100617327853740),(1189,69827377856604),(1190,9335160511064878760114),(1193,463926291520200745),(1194,1026926273861558336),(1195,1040457421158686884),(1196,8855464076159572877366),(1197,59928551669828),(1198,633898146676441616215547707565),(1199,9445818464106941382829),(1200,77078319244940828349309135),(1201,140204578291884),(1202,68727664943149),(1203,38388007008286936993873969),(1205,55531511914578),(1206,130300517498972),(1207,414377898519330836),(1208,9445602263833211363488),(1209,633902378470253125874822340789),(1210,1026920776303419446),(1211,563017029805252677),(1212,9408668240540568223894),(1213,846777897297813668),(1215,1040433780048076967),(1216,3959857172),(1217,62128917102600),(1218,68725651185684),(1219,62128917102660),(1220,4353927053983474966566),(1221,4612194984565687418948),(1222,106115557138606),(1223,8389361747),(1224,68725651447876),(1225,55531042111558),(1226,8560320698774472466596),(1227,92370050818182),(1228,828761849185280148),(1229,77380587552798587014054061),(1230,1819524076029878304),(1231,436895898602676292),(1232,53332622876704),(1233,83019436843078),(1234,122606351818844),(1236,972894631594008597),(1237,8560320698775009263749),(1238,531472589483565078),(1239,1148524020133961878),(1240,8560320698774942154884),(1241,1148555359906676919),(1242,454892702174330888),(1244,8389361715),(1245,4989928379746658723766079880241172),(1246,9224480046622218576019),(1247,1148553160883421371),(1248,8389492821),(1249,5704687666),(1250,9076811516241478590614),(1251,4362412049),(1252,35736879628305),(1253,554007631661555782),(1254,9335178533710396661980),(1255,77681785935982123809931272),(1256,972895731307806868),(1257,10805059646),(1258,8389607509),(1259,55528894382085),(1261,4353895502397200211990),(1262,9445818464106941358256),(1263,531485236082139206),(1264,495452589698629654),(1265,77378373754333815486283921),(1266,77380661164111953577377937),(1267,9408979020803647176885),(1269,68725181661204),(1270,77077544414117043620905126),(1271,74357239914028594649227462),(1272,972895730301067411),(1273,55531041751060),(1274,9408965501208202059959),(1275,27203708975707366946603028),(1277,60480052568102),(1278,8523849813),(1279,633901773084789919550507647136),(1280,9076694401758298259591),(1281,1144046262788087982),(1282,38387490413869084560539692),(1284,8781695141208258961583),(1285,9408924951217289207968),(1286,554007632735428678),(1287,9445818439364976771232),(1288,9445746394417134698656),(1289,77380144799408473029337248),(1290,68727664943205),(1291,9076870067985173766183),(1292,571985728915503451014106456151),(1293,1139532216055480524),(1294,1153027620096901265),(1295,8781505959783715618961),(1296,9335137974922451017888),(1297,56631627538470),(1298,1076425189040603206),(1299,9076838540037728886919),(1300,75868618400834982125486167),(1301,4990022472863264745535177384280102),(1302,626473226044032464683850154116),(1303,9335065917328413089937),(1304,69827377741886),(1305,9408708773487305965734),(1306,6936804533563036868742),(1307,56631157776422),(1308,105014636109975),(1309,9445872513900143747260),(1310,56630687973398),(1311,9076843046387410083975),(1312,77380587377133459514589332),(1313,572025879736934494),(1314,1022420481855627428),(1315,1022418282630906004),(1316,77380587521266241387331744),(1318,1085473625753428145),(1319,62129655119889),(1320,8523224525002509566087),(1321,9445818439364641202336),(1322,531485236082171942),(1323,8449437547608159715461),(1324,9076874545743393079471),(1325,9076626847213997645974),(1326,76473819184913246393303190),(1327,8523251547150365401238),(1328,828762946816958503),(1329,572019282331623472),(1330,121510263562372),(1331,9076816013242291151026),(1332,77378373727311667563593878),(1333,56631627399206),(1334,626464157735029017449602064478),(1335,4868293345967381810634574317846664),(1336,131951059410985),(1337,56631157776466),(1338,1148550411634352305),(1339,6494006103054195196039),(1340,9445746381770670342316),(1341,16107307089),(1342,9335065929974743187604),(1343,1148541614467588280),(1344,139101174472878),(1345,495452588557656105),(1346,9076870068535266418886),(1347,8855301925678172479529),(1348,77380661402831873436532908),(1349,9445881516150925017260),(1350,77380144655275690485457056),(1351,1130533264211607716),(1353,77380661434359820077244597),(1354,125355601207437),(1359,959367338091946117),(1361,77380144799411771899838671),(1362,130305349165154),(1363,55528894382121),(1365,990909030103941189),(1366,563012082606710825),(1367,75868618468384028733915198),(1368,846777897163571333),(1369,563009333827960868),(1370,62128917086216),(1371,508960090381459488),(1372,56826302738913760392159300),(1373,1080994217999302821),(1374,31131979875570177766735876),(1376,131399223705648),(1378,106115355779217),(1379,4685981958111746252841),(1381,1139540462862303411),(1382,9261373529272213880982),(1383,4685981958110337048617),(1384,62126769381408),(1385,53332018855968),(1386,2292182186669900681311935191465990),(1387,37480722248671019093557292),(1388,47832917008403),(1389,69825498669088),(1390,1148557009375387838),(1391,1153061709319692478),(1392,9445881522747390746814),(1393,106115690905654),(1394,869298094457921700),(1395,1080994217999442092),(1398,60480052543558),(1399,999917878961954963),(1400,9445872497403442348204),(1401,140204712845505),(1402,1139534415213011077),(1403,55531914207237),(1404,463924642386993193),(1406,9445881522749269713084),(1407,69822679752751),(1409,1148557008704381148),(1413,9076667383459068944534),(1414,563012082741321813),(1415,69827377897573),(1416,4648867771589467684908),(1417,4169455106350230544416),(1419,8389361723),(1420,9408965508355497582782),(1421,4353940564784772931625),(1422,572024230804594735),(1423,572022030170726447),(1425,7084396500551491420308),(1426,37480832969667857997201452),(1427,1148550409084174481),(1429,35665599322622171222974501),(1431,869298094457921684),(1433,9408979023553701462238),(1435,9408979020803647135934),(1437,9408924967160811806901),(1438,4685936903971114770473),(1439,118209782145156),(1440,30239858483222),(1441,4353679326866038972454),(1442,68726255427661),(1443,1004420927289540672),(1444,531481387455406087),(1445,531481387656945711),(1446,9408974517205159870566),(1447,59380540940324),(1448,531481387455995983),(1449,1139516820879220884),(1450,77379185420048368298098742),(1451,1135029716073300092),(1452,860252403705200678),(1453,68725651382341),(1454,77380661380308928101482672),(1455,59380540940356),(1456,1139516820879220900),(1457,9076766462650871070886),(1458,968378385771675814),(1459,42540427871886547525338012640223690902),(1460,633901772789619494721535385668),(1461,77380587498735597255950484),(1462,33853944789819433645621292),(1464,1157494381789184064),(1465,463926292661289037),(1466,9445881516150925017278),(1467,56631627014151),(1468,990910129817288852),(1469,81920394698793),(1471,68727664844845),(1472,69823350923296),(1473,68726725320772),(1474,108312969494662),(1475,68726255132717),(1476,22542538678277),(1477,68725651152941),(1478,631425591586592153365460287678),(1479,990910129816895557),(1480,7932969250889076744342),(1481,74357461157846294518218887),(1483,972895727079120967),(1485,1148557009375387829),(1487,572022031244574779),(1488,76170591758970140204089492),(1489,9408979023553701355727),(1490,1153060606586691772),(1491,1085494518219399313),(1493,454893802491289620),(1494,33853944789827131569438764),(1495,463922444504588329),(1496,75868655510490963856244798),(1497,8389361755),(1499,571992889958408224),(1500,8892375605650314944687),(1501,495452590638030889),(1502,1148557009375109293),(1503,2576143346645639595222488381243436),(1504,74357203047562045128589462),(1505,508960088904769543),(1506,9408979020803646873781),(1507,9076798001594171441302),(1508,50583642480708),(1509,9408947495606255362220),(1510,9445818439365111021713),(1511,4686004451917540245526),(1513,138553499295951),(1514,9445872508951535780027),(1515,633901773121805020831254225044),(1516,77380587633869974691815598),(1517,68725987065921),(1518,633902378211985201893505482950),(1519,1148557008704381135),(1520,1824027674583752780),(1521,1783495277937418316),(1522,572024230267830327),(1523,563012082606932016),(1525,77078245480477032680317118),(1526,132504104681649),(1527,53332622442513),(1528,1130504673687797908),(1529,9076798001593969074199),(1530,9297978721614351212598),(1531,4612194980717128228932),(1533,633902378359595187678180262094),(1534,633902378470248625024578281678),(1535,67103352950434537419497510),(1536,8523395679932774531204),(1537,1148536114828992693),(1538,1031427681043259561),(1539,9445881522748665798861),(1542,53331616104480),(1543,130307430326404),(1544,6510190624),(1545,463906499438460975),(1546,4353895502396998729735),(1547,531481387455881295),(1548,7674638256168252850309),(1550,1148538315999994054),(1551,59926940893229),(1552,631423777164660361275428798502),(1553,131407076188294),(1554,1013431426489106636),(1555,123709890928846),(1556,243207025469734916),(1558,53332622876737),(1559,69823350890528),(1560,828762947890700311),(1562,9335178533710866424028),(1563,130299711725585),(1564,9335065929974743072916),(1565,9445872513900143747292),(1566,68726255485013),(1567,68727060865092),(1568,68727060865109),(1569,55531042029576),(1570,130298906689604),(1572,62128917299232),(1573,609136020532996765652402487430),(1574,531486885349703759),(1575,131406002446470),(1576,56630687957060),(1577,12080291861),(1579,9335178527112722612397),(1582,8892375604550803300525),(1583,62128917299292),(1584,1085497268072390820),(1585,572025878461734974),(1586,100615448576132),(1587,12282159236),(1588,9076770979996407218326),(1589,117110136283270),(1590,55617339985305522233745444),(1593,7121298999747664085137),(1594,9445872506202488479932),(1595,55531511914516),(1596,563000535318634528),(1597,52232909922324),(1598,508942495712141344),(1599,34088551882774),(1600,9224480049372071608498),(1601,990910679573217413),(1602,544758000333941088814342766726),(1604,9445881516150320775343),(1607,77077913344508114605703313),(1608,76473450434700800018350225),(1609,9445881521099398504670),(1610,6510092350),(1611,9445881514501254799550),(1612,9445881516150522241214),(1613,5704704053),(1614,71637304411861567680061588),(1615,1153061708313141438),(1618,1148557008569901247),(1619,68725651185700),(1620,77379554490087314904318097),(1621,972894631594926228),(1622,572025878461554743),(1623,9076798002144061571207),(1624,999917878962151559),(1625,5152341178370962201361577613508743),(1626,9076838537839242788999),(1627,9335137996365948010660),(1628,74357129229057803783684231),(1629,139105066508434),(1630,114905475432540),(1631,35738289045521),(1632,1130525566757953671),(1633,572025879736934462),(1634,9445881507354093682848),(1637,77380144857966262831538351),(1638,247607655189279776114624053254),(1639,9335178524913699397813),(1640,69823350890544),(1643,74357129233564152391417988),(1644,633901773121827541580049457358),(1645,9445872508950931742894),(1647,62129789476881),(1648,1135039063399170237),(1649,9076798003793396162695),(1650,508967236401635369),(1651,1787976332609732614),(1653,6510092336),(1654,128108541542441),(1655,77380661380308926557970608),(1656,609136020754362200886062203014),(1657,9445872513898734067886),(1658,9076798003793396162710),(1659,1148518522240155798),(1660,77379554490089510772719684),(1661,9335137994716412084412),(1662,7932955736241568268438),(1663,1148557009375502556),(1664,122601385541654),(1667,51682885648454),(1668,828762948898160788),(1670,84024698282161779601981458),(1671,1031424932129874068),(1672,2089249138005804045390101610545156),(1673,1144046262788145329),(1675,4888635188481643205669913334481065),(1676,8523251547150365376678),(1678,9408911461862038323398),(1679,1837528577726980174),(1680,38386715538020300621275180),(1682,727944410211952903635519995910),(1683,5132071145447509560596275303620756),(1684,68725986992196),(1685,71636529450430094686429326),(1686,959366236768223379),(1687,76473782494107423842164917),(1688,119859586490514),(1689,9445872513898734149806),(1690,309521885564075998830773026822),(1691,8523849825),(1692,8560320698774942154901),(1693,8449626711987856973988),(1694,16617114660564635238629881849370001412),(1695,563000534513369133),(1696,131957436235919),(1697,391858251249369095),(1698,1040457421158785193),(1699,9335097462319832539309),(1700,1148557009375518910),(1701,62128917061649),(1702,59928753053766),(1703,9224480046622621474994),(1705,9334881263145949929620),(1706,9261373532570748764310),(1707,631423777755100336306609701014),(1708,9261373532570816012438),(1709,55529028624425),(1710,68725986951200),(1711,10773389486384832880644),(1712,1035923583082487951),(1713,2576145824641522871793671370956833),(1714,631424986976067842365536960592),(1715,9076653871010986516646),(1716,131957302001805),(1717,1130524467044843668),(1719,9445746396616225054880),(1720,1130507972356915350),(1721,30239925518358),(1722,34088551882790),(1723,116561924366501),(1724,9335137996365679403184),(1726,1139534415213011092),(1727,9445881518899099844731),(1728,972894631594336349),(1729,81917307691044),(1732,67793203943234449202328811394956599318),(1734,9408979023553500029150),(1735,77380587593332631719485585),(1736,7423676388583081296061342224490558),(1738,9224480048822248685746),(1739,77380587570810235804811452),(1740,121510263562405),(1741,1139543209829441713),(1742,56628540219439),(1743,70427898945374174525563028),(1744,60480052543575),(1745,60480052568151),(1747,544757998046229522216110391366),(1748,9408979012556504359090),(1749,9445872508950931742893),(1751,4649011904371877331020),(1754,47832447107091),(1755,563017029335531597),(1757,123315119582654135857242190),(1758,53332488618001),(1759,8389402641),(1760,17047142519),(1761,14362787959),(1762,110016824881920224040419396),(1763,563003286044188752),(1764,9408852905719624155286),(1765,2821385950992038116924906002380327278527561790),(1766,62127776063527),(1767,572019281391935567),(1768,1139534415213011140),(1769,1148555360443572417),(1770,307043285955912527111399260236),(1771,279804977871408416812245041188),(1772,69826371084375),(1773,8302034716959037333646),(1774,38386900045993434027507756),(1775,123709689569425),(1776,1148557008301703351),(1777,77380587633869427217891501),(1779,30829305680793252013326340),(1780,531481387455528967),(1781,37783101318059662709833774),(1783,30225101070441715888963590),(1784,17531416839961858464342022),(1785,62129789739056),(1786,132503634845865),(1788,463926292795285545),(1789,9445872508951536099516),(1790,4353927053983005065238),(1792,14161494171),(1793,9445800424966601416864),(1795,105565801316527),(1796,55528894382125),(1798,74357498236005668642668679),(1801,76473450434700800018735264),(1803,8389304373),(1804,8254824484),(1805,3320796782121629925382),(1806,633901773564567414845756317716),(1807,1071983720276615337),(1808,117661570228361),(1809,1148550411634647206),(1810,4990062091780815605130976052953223),(1811,279805279438555332391464910852),(1812,69827377872990),(1813,9445881521099398504638),(1814,463901001410486280),(1815,463904850171043881),(1816,27204041026120537960800260),(1817,88517196349520),(1819,62129655373872),(1820,119859250946183),(1821,9445881521098123124919),(1822,8302034738402198470798),(1824,4827785482278566801817606686490711),(1825,116561924366485),(1826,38387748645770867539173426),(1827,130307430326407),(1829,47833319546887),(1830,114903528841233),(1833,1148550411231920273),(1837,9076653869361651949734),(1838,4685936913316963606569),(1839,10773132750418941878293),(1841,31131795439656287464644612),(1842,463926292661051433),(1844,17531343052985563626119172),(1845,68726725238869),(1847,1112492474403037348),(1848,12818325552),(1849,10847144930335655264275),(1850,126457663250599),(1851,14905541203348301398060),(1852,34156250045217882449068076),(1854,8523849836),(1856,30829600855720029130375172),(1857,43985162919943),(1860,116004651442196),(1861,126457663250575),(1862,8302034750498370273430),(1863,572019282331312175),(1865,68726255525973),(1866,3959857188),(1867,572024229798355023),(1868,55531041890324),(1869,68725584339012),(1870,68726255476821),(1871,19647184611749197334495236),(1873,454917444138770437),(1876,572022031244599355),(1877,4501537032622733451283),(1878,68727664902229),(1879,283753167957860360),(1880,62128917225504),(1881,143617668984422448746939432964),(1882,62126769553449),(1883,68726725271643),(1884,8389492795),(1885,490947889351532594),(1887,9076653868811761819798),(1888,117661570228375),(1889,62126769553453),(1890,508967236401504301),(1891,62129789599789),(1894,62128917159968),(1895,30829748429675369062522886),(1896,563017031214809165),(1897,6375989316),(1898,1013431976379195575),(1899,68727060832288),(1900,1819524072808636460),(1901,4686004481607575584830),(1902,609136625549358410579149946928),(1903,47834259185671),(1904,314455812589494558115252715524),(1905,51131653275669),(1906,8301967182756507205777),(1907,572013783833829438),(1908,554007632735428646),(1909,572019281996005414),(1910,1040432131183337607),(1911,222852783929048802568687697964),(1912,508950742586228783),(1914,56630687752199),(1915,531481387455733807),(1916,4353724369459785146409),(1917,50583239294981),(1918,414377900465774601),(1919,6510256181),(1920,14647097629632178044934),(1921,62128782958640),(1922,14315123785353289572356),(1923,140204712927415),(1924,140202833535100),(1926,14499388562457818710020),(1928,9408979023552627589310),(1929,69521425837986203972141206),(1931,55531042127892),(1932,77380144848951916751347888),(1933,9335083949870810767524),(1934,9408924975959052632247),(1936,12819292332),(1937,9335137992517187502225),(1938,8389353557),(1939,69277554573364),(1942,9335007370533190148242),(1943,666600918867165236),(1945,626466576952146184164456439976),(1946,14026309640),(1950,508942494772543496),(1951,9076820505846466666662),(1952,75564874335436931207626906),(1954,9408915964910768808070),(1955,508966136890007569),(1957,100615448477828),(1958,55528894308372),(1959,55528894341140),(1960,3556933651),(1961,1139534413736370345),(1963,1031444175731146949),(1964,1819484489450373164),(1965,314454301432251563378183651334),(1968,106111328813108),(1970,74357498236005667501957255),(1971,626466576952132673365574328488),(1972,106115691372716),(1973,74356059178275094828253334),(1974,5172633493308612027649046307143830),(1975,26391030702085),(1976,62129655373895),(1978,125350500278354),(1979,74356280539203979342659716),(1980,29140078370836),(1981,490917101146767368),(1982,37782363340203724858834988),(1983,131406002446473),(1984,55531041890345),(1985,572022030170808375),(1986,9445881522749001294014),(1987,77380661420846272550281435),(1988,9335083949869669654692),(1990,1148550411634647238),(1991,1040432131183337622),(1992,1085491219885859022),(1995,3763586205431351590988),(1996,255033179546521786635035754500),(1997,508967237542346769),(1998,9408695262138332397718),(1999,1783487578738401321),(2000,13429788191944442880044),(2001,35737148137504),(2002,243207025671061508),(2005,76473007717346079250292900),(2006,382836208453361669),(2007,30225285519868054475153412),(2008,77380144799411771899748512),(2012,72846340961463739788607638),(2013,508966136890007593),(2015,9445602263833278513312),(2017,77077581330138582339649705),(2018,628947897750361596845895303334),(2020,46734747738132),(2021,633901773564567401644704571412),(2022,5192923329041194570895914067009712),(2023,77380587593330981445533873),(2024,77380587593332631719747760),(2026,9445872508950931841198),(2027,5192923330552536312854939442839735),(2028,1153061708514320556),(2030,9445818463007429484711),(2032,77380144848956864553672879),(2034,79169535377449),(2035,626473529050466816413817823404),(2037,4868293345967529398097962876371080),(2038,1040432681274671254),(2039,8560329707623531487365),(2041,14315123807345938309124),(2044,77380587633869427754893521),(2048,9408884439714383716527),(2049,29140413947945),(2050,26391030841351),(2051,74357719601440902302277839),(2052,1841994788790935558),(2053,9335137992516583202942),(2054,1148557009375518901),(2056,1842034374364053553),(2057,116562259910788),(2058,828762940978290711),(2060,75868987556423631027691686),(2061,9224371956933029675195),(2063,1153060608063275196),(2064,1463705617251622956),(2065,680113367083835445),(2066,8523251547150365376551),(2068,139103053717710),(2071,9664471073),(2072,1148557008704340161),(2074,77380144655278989490118816),(2075,633901773564549396597950103606),(2076,77077839584557265688633541),(2078,1040433780786299047),(2079,131945757745184),(2083,4990067029334507793002576918945812),(2084,1148555358832615535),(2085,1153061708514320577),(2094,60480052510807),(2095,131406605639767),(2097,633902376145341804362129260566),(2099,60480052453427),(2101,633902377325933420680353144854),(2104,98966181159044),(2105,23386858726812390676565952541076002707951215493280),(2106,626466576952146184164389331112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754684 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a110c22719a1 0x38a1c0c6d51576 0x1f843f7839b09e6 0x38e18083350c3e) (w 0x13a414984a30fee 0xcbc09086730e16 0x1c2c81b439b8136 0x2a9433544a38ce6)) (q (w 0x3f9c5dc8c350aba 0x155a269c69109d2 0xaf410781090206 0x1ccc3e7410385f2) (w 0x40c19a81170232 0x1c2c2ed86370c72 0xd5c7918fe48207 0x16ac23584f306ee))) (q (q (w 0x13a433286671452 0x4260be86090d22 0x134c08481031869 0x1a446d587e10fde) (w 0x1fc0be860904ca 0x19cc274870b19b6 0xe6c25187e50242 0x19ca084c1210136)) (q (w 0x19cc27480e32016 0x2802071c09b0242 0x1a447eb82550506 0x336c304818104ca) (w 0x28040f28c348737 0x1a4414181030a0a 0x336c304818104ca 0xed2081c70b0736)))) (q (q (q (w 0x1aa42ed81e5944e 0x40c36986d7203e 0x1a44385800d19b6 0xe6e6338f8e8207) (w 0x38c25181030fc9 0x42406180c50136 0x484274807f0cf2 0x2e94235409b8ce6)) (q (w 0x1b5c0ef86670bd2 0x1c3c1768b6b199e 0x19cc09087e709d2 0xc6c83940e38136) (w 0x432081c971144e 0xed451c80490a2e 0x2bc470185e701ca 0x22cc00687490206))) (q (q (w 0x1c3c176901f0dae 0x1fdc66786a90cba 0x19e44598ccf1976 0x19cc274807f006e) (w 0x48406280c30b76 0x38e04d80e30fce 0x1f843f98221085d 0x26c33980e584e2)) (q (w 0xd12081c12101c6 0x358a084c7f70e02 0x34007840f09fe 0xbf406580db01aa) (w 0x24b419983391f1e 0x2aaa0efc22704ca 0xc6e3698b690cce 0xfb403f867903be))))) (q (q (q (q (w 0x66402a8a6e868b 0x2c8c0958a950ab6 0xd142a7855103be 0x1fcc113810907da) (w 0x19e43f087ef0fca 0x19cc09084e900fe 0x40c071832f0136 0x1f8408487f28207)) (q (w 0xd1673882bc8213 0x1a44132818101b6 0x3411382210fca 0x424217c7e10fe6) (w 0x38c08180c3018a 0x19cc090807f0136 0xe041e886d48207 0x19bc11087e503be))) (q (q (w 0x19e453e8c390cce 0x1f8408184e900fe 0x4243f983ed0fde 0x19cc090809b01c6) (w 0x77c062842e83bf 0x10c4339807f0212 0x26c07181210206 0x3460c080d08137)) (q (w 0xdc3f3874903ed 0xde04d81210ce6 0x1f0a071c1c119b5 0xa040d7410381b6) (w 0x107412a8d171c42 0x336c1928df50c12 0x38c4bf85b10da6 0x77e38584e91b56)))) (q (q (q (w 0x1974332871b15e1 0x38c4bf85b103be 0x11bc38584e91b56 0x26c090867300fe) (w 0x4841f8867283bf 0xf64048432583be 0xfc63e58ff90d9e 0x372c235820d0121)) (q (w 0x1f3c03b83f10cce 0x25fc108822b022e 0xba44968cd1066a 0x1fcc274831b05e2) (w 0x1f3a18dc3010fde 0x84411581ab00c2 0xa1e143828319a2 0x4341db81170fa9))) (q (q (w 0xe4427984ff076a 0x32ec468804f0096 0x1b4c34b86a9155e 0x3140068179050e) (w 0x1fc180831b0186 0xfb401b809b09d2 0x48433987f30cf2 0x3192143c32503be)) (q (w 0x1f0c54f84a10186 0x1fc35a82870fca 0x11aa143c09b0242 0x340488445041a) (w 0xc6e02a8063139e 0xfc60d782810365 0x30e218dc0610635 0x24c045854f041a)))))) (q (q (q (q (q (w 0x45c3e780770636 0x334419a82110456 0xc0427482f1125a 0xf2c1ec8094841b) (w 0x22141c086d5113a 0xc040b4431b9762 0xdc617832482d3 0x18ac5cf87da8703)) (q (w 0x682217ce8f1b76 0x10bc2f7831b110a 0x6865d886d50b7a 0x3406784350ead) (w 0x95c13482a102d2 0x391c1808ad90b12 0x11ac56585bd1d1e 0x13a403f86790cde))) (q (q (w 0x26c0c481210ce6 0x1f3a0b4c037064a 0x2ec40d086d5186e 0x13a403f8169034a) (w 0x19e410683ed0fde 0xa1c18081df0fe6 0x48404d8037064a 0x5a61c081170ce6)) (q (w 0x354c12b819b051d 0x5a40ab8173122e 0x19cc03f87f3041a 0xa1c0ef809b0242) (w 0x231a0b4c037064a 0x109420f83b50886 0x334410889370a9e 0x4643e7806100ea)))) (q (q (q (w 0x30c062800d185e 0x26c090867302d2 0xde01b8287064a 0x48435a84a10fc9) (w 0x320b4c0370136 0x30c06287e50206 0x48403f803702d2 0x1a4472d40378136)) (q (w 0x1b5204dc1770582 0x40e334866f193a 0x5a636a857d051d 0x484274881517ad) (w 0xa2a0cdc0370ce6 0x66a081cb230206 0x320cdc6730712 0x17842f181c303ca))) (q (q (w 0x1b5c32e86ab0d52 0x1f9c38782ed199e 0x158c0cd80c3018a 0xdc339812109d2) (w 0xdc42c2419b80fe 0xf1436085848343 0x40620d2c2f91a5e 0x27342d685d51fba)) (q (w 0x8843f941df8ac6 0x66c072812083cb 0x1c2c0ef40e58ce6 0xdc03f892d01ca) (w 0x396339812109d2 0x13a414982c90206 0x19cc0cd832f0242 0x38040884103806e))))) (q (q (q (q (w 0xdc4207846b09e6 0x35406d800d001e 0xbf40408f8f0196 0xce4199811705f2) (w 0x89c1f6869104ca 0x11bc3f981090fca 0x4843f085630cf2 0xdc33984e903be)) (q (w 0xba4081819b00fe 0x682040c121125a 0x9941cd41df82a2 0x3bb4006420d8ff6) (w 0x1a4413289bd050f 0x48401b85630fca 0x1b2436181df00fe 0x4842b1892d0102))) (q (q (w 0x206081807f006e 0x319c4de8b930019 0x9940e186ab0642 0x158c3fd820d0d22) (w 0xa1a106c07f006e 0x5b43a8871d012e 0x5b63f2858903d2 0x1b542de85791db9)) (q (w 0x55c0b681c30d56 0x6640c9805b00b2 0x1f94113869104ca 0x33ec03f85630fe6) (w 0x544106812b09d2 0x5b60908037029e 0x48408180811646 0x206339819b065e)))) (q (q (q (w 0x33ec08481e50fc1 0x66c01b84e901ca 0x296471240e58ce6 0x1f94006869102fa) (w 0x158c13f8283125a 0x314061807f006e 0x69415e41038242 0x9940c080db0a7e)) (q (w 0x1f940b6800d0d22 0x31406185630cf2 0x3940818cfb0212 0x66c03f81210102) (w 0x206339803709d2 0x6ba072c0551e69 0x70c51f88850406 0x39400e410392fe))) (q (q (w 0x1f3c108807707e2 0xcd408b81190666 0x35141ab87f70602 0x16bc36e82e912fe) (w 0x39649687e50ac6 0x9a413381030019 0x3940b441038cc6 0x3c6c2748d0f1a4e)) (q (w 0x9bc2c083130336 0x5246a281030ce6 0x16bc7f786dd0242 0x1fc01b85630102) (w 0x39434886708213 0x52408185810d8e 0x3962b185af0dba 0x8443e78061035d))))))) (q (q (q (q (q (q (w 0xc0419a83330232 0x5e42d781490fee 0x340728c050fca 0xc4c08480c308b6) (w 0x351436e8fef04de 0x158c0a485811e36 0x19cc04081210b5e 0xde0cd807f006e)) (q (w 0x379a03fc767045d 0x2b6415080cf13ae 0x1862040c2591276 0x1244104859f07f2) (w 0x1bdc37c86671ae2 0xd7c5fb40e58d1a 0x4261af85708207 0x1af2090c0c514ad))) (q (q (w 0x124c2434169899a 0x47c4e4416d8882 0x66e3038a84823f 0x69617c80df056d) (w 0x11520f2c4330921 0x4c0c942039232 0x8360ac8eb28027 0x1e42137c5bd0d75)) (q (w 0x173a13fc71f0992 0x195423b42878782 0x18aa189cc1707be 0x1440c1431b8b7e) (w 0x29e2192c5a30b42 0xe065468a0f149a 0x1fa21c4c70117f9 0xf16036839b806e)))) (q (q (q (w 0x1a3c73a820f0385 0x1fac1d98cf50912 0x3fc216863b0c6a 0xecc07480fd0202) (w 0x155409283c50762 0x1b3c36981e30aa6 0x1faa07ec6a909c6 0x3f61e280fd1202)) (q (w 0x1faa07fc0bf1209 0x124c3f441018736 0x3f2080c0fd0202 0xf16080844d092a) (w 0x1f8c1f8ce990fdd 0x378a207c10118a6 0x33cc0e1840f1876 0x3a427186a90762))) (q (q (w 0xb2a074c3c51202 0xadc0b782071c7a 0x12521e2c327057a 0xc2207c44d01be) (w 0x1bc2b2857500d2 0x39c0928671001a 0x81c08a8113096e 0x3e3c141828102f6)) (q (w 0x99452d8ebf057a 0x1b4c3678327037a 0x3f408080e9081e 0x1be1d886a909c6) (w 0x1c6a073c2771021 0x124421683970c6e 0xa9c03b807d01ce 0x49c53485570226))))) (q (q (q (q (w 0x19b43378c531c0e 0xecc03783c504ae 0x1b4c367832700da 0x3f408080e9081e) (w 0x1be1d886a909c6 0x1b403786930fd5 0x14415e406f8202 0x39e17786d680fb)) (q (w 0x142403740e98bba 0x142c71d406f8e1e 0x406286810082f7 0x402037c06f0fd5) (w 0x1be387806f00da 0x40618782bf13fd 0xacc32e80a31459 0x3f3c1288721056a))) (q (q (w 0x1c3c0a78f69069a 0x2d84015826505da 0xae15f8a2f16a6 0x2104153caef1e59) (w 0x3ccc7b384e90a7a 0x1c3c15f802b0202 0x303c63a41018736 0x3dac17787e91ba2)) (q (w 0x24387869301b2 0xc3e1cd87eb04da 0x124c57a80c714f9 0xc3c3f487eb0882) (w 0xd0a080c1010736 0x1fa43f5870f0926 0x335a080c39b0202 0x2bd466c850f15de)))) (q (q (q (w 0x1fac34984410926 0x4043f4870f00de 0x190a080cf530736 0x1b43f5430f87f2) (w 0xa9a207c1010687 0x40422682bf1ece 0x25ba153c40f1ea6 0x314c3f087ef0266)) (q (w 0x40428782a70fc6 0xed425e840f1ea6 0x1f8a153c06f09d6 0x314c3f087ef1e9a) (w 0x3d4c15390750202 0x158c81e85aa854f 0x123c1e28a80884b 0xc5c06f810f16ce))) (q (q (w 0x1bc3878513024e 0xa9c015840f0d26 0xac3f1406f9ea6 0x314c1018f53054e) (w 0xa9c015806f097a 0x3632015c1011ea6 0xfbc1da406f8d16 0xa9e12c8d728203)) (q (w 0x3f21e2c50f1951 0x197456640fd8a12 0x13f42fb86e8881f 0xe662408398885b) (w 0x10be308838d1a39 0x10c62e385bf1bdd 0x10d634585111e21 0x129a247c2ef1149)))))) (q (q (q (q (q (w 0x70412844a1862e 0x14471144a3837e 0x291c4d540519f1a 0x13041d644a782a2) (w 0x9b406c80b0896f 0x1b441040b18892 0x105c3e044d39046 0x1d943dd85d28a7b)) (q (w 0x15c627d83548a7f 0x2c5c35e869b1bd5 0x13fc539457589aa 0x9bc2c345778876) (w 0x9ec13b812b0ca6 0x1b401b88428af3 0x2d3c0e581928afb 0x1754630458f825e))) (q (q (w 0x10ec24e8d068b93 0x16361df858c8ba7 0x185e2df86271005 0x1ba312c8af0a05) (w 0xc04447406f8a22 0x18de76985068c4f 0x1afa31cc2270635 0xd5c2b5846d097a)) (q (w 0x19ce00c8e628cd7 0x30f234ac11d185d 0x17842c246c189b6 0x1a9c37f8a3a8d87) (w 0x1b762fd86248d93 0x96405c80c10009 0x1c861f188e28df7 0x355a399c76b045d)))) (q (q (q (w 0x44c34583fb07fe 0x1d0605c8f0087ff 0x165a3a1c3830e3d 0x1d4634281670706) (w 0x2fba3b5c43908a9 0xe5c0b647718236 0x330c61889e08f37 0x1d9c11647a18be2)) (q (w 0x1e8e1828b9e8ecf 0x1ea61ac85c510f9 0x27123d5c4d50d7d 0x49c50847b78a22) (w 0x1f0e1e485548f83 0x1e6a3e4c4e10aa9 0x252a3cdc3b30a12 0x263c4f547cb8b7a))) (q (q (w 0x33423e9c4db0fa3 0x1f5634c830112ce 0x1f5e38481271989 0x1a4c06f83170579) (w 0x1ea626b87a88fb7 0x1f7e20684070c49 0x169c2d082090c35 0x1fe624984648413)) (q (w 0x1fee4b281391c31 0x16ea3fec4f108c9 0x20062d585a102ee 0x201621d8eb708ed) (w 0x201e20984f50a65 0x2026324865108f9 0xe3433884b90769 0x16b4670480b8ac6))))) (q (q (q (q (w 0x77c15f8b230b06 0x99452b837102a2 0x1612407c5631a1e 0xb8216fc28105be) (w 0x353a408cd2d088a 0x101c67248138d5a 0x13643c888158bee 0x1aea263c7e7098e)) (q (w 0x13451948179bd6 0x20ae13282bf135e 0x114a417c9b9154d 0xe340cd483b917a) (w 0x11a66cf84688337 0xfd604a83f50115 0x32432c5d70afd 0x3daa43ac0d701ba))) (q (q (w 0x139c08048779292 0x15562aa855909c2 0x1a3c2d083fd090d 0xfe41fe848890f7) (w 0x1a3c1c689ee9113 0x34943ac8d1e9123 0x225e0e583388eb3 0x1afa44ec5630f65)) (q (w 0xee41b5489f8b8e 0x11541ab8fca8773 0x142467a48a988ae 0x22be28e8f569157) (w 0x22c622280c308cd 0x9ea459c2ed19c1 0x1c145ae48b5838e 0x13344868538916f)))) (q (q (q (w 0x233e2f78c9e917b 0x3002213c4271fa1 0x1c063487590ea 0x23461128196818f) (w 0x1e862cb81570f41 0x2d3a469c3fb1d15 0x23662e18a63038e 0x18c2477c25f0419)) (q (w 0x2a047e7421f843e 0x1a3c0cd48f18472 0x3d5c2eb82628337 0x3074671839691ef) (w 0x37c349849091ff 0x244e22e86d4921b 0x24667c680510729 0x324a494c3c909e1))) (q (q (w 0xc045f249378e0e 0x253e3bf88029293 0x47426a8b130d7d 0x259e5a48c1492a3) (w 0x25a636a86330da5 0x3e12478c70d11e1 0x12424b7c68b194a 0xe22157c66f055e)) (q (w 0x97c16943898a22 0x25fe3458b3292fb 0x115a4d3c60b0a42 0x115e0a08361002e) (w 0x66a4cfc359133d 0x17fc373419b8b5a 0x1b8c1f283a28bff 0xe2a4dbc4fd080a)))))))) (q (q (q (q (q (q (q (w 0xe2e1d183a90072 0x26e627e84050a65 0xae24e4c68b1795 0x2736349826d01b2) (w 0x31a4e7c4e70769 0x298477540c78016 0xc7c6b249d79212 0x27a61b88b7893b3)) (q (w 0x301a4f5c70716e9 0x82c49149ef8dfe 0x27e635386f71a66 0x37465c49ff8dfe) (w 0x281e105861a9403 0xf4e01483d306e5 0x28c00f80410019 0x1bf433482b4944f))) (q (q (w 0xf741894a298d1a 0xb540ea81fe8627 0x10ec21e892683ff 0x25943299002945b) (w 0x1f8429e87f2945f 0x65c10886449473 0x1c141ca815707de 0x3e340288e230c0a)) (q (w 0x16f473e4a478b5a 0xe941ab82631497 0x11c414a8d88949b 0x230c46a876508ea) (w 0x9543f285ef0f46 0x1fbc33c8157113a 0x292c630447586ee 0x87423a81950256)))) (q (q (q (w 0x8563f785ad042a 0x70c7ab84f32035 0x181c2ec845d1186 0x197433085ef0c12) (w 0x169c12a8c610b06 0x65c0cc81570256 0x1fdc5268377042a 0x24942b185ad148e)) (q (w 0x19e43e787ef1472 0x1fac01b87f50fc2 0xfdc5f542158926 0xab4394421d872a) (w 0x26c223ac2650516 0xaf2330c563029e 0x5f450487298416 0x313c3d94a478d22))) (q (q (w 0x2936224800b0ac6 0x99416a82a90515 0x297c14089b08553 0x199c004856305c6) (w 0x2ae0558449088a 0x2ac1548a4d0b45 0x2ae2b18691014e 0xaf41fc80d90729)) (q (w 0xb7400587b30b46 0x158c13280ab0ce2 0xa1469c42a98d22 0x11d406180a314be) (w 0xb8416c82dd0552 0x158c34880ab0ce2 0x30c33040ab84ca 0x53c2c081e3051e))))) (q (q (q (q (w 0x9942b1817d0386 0x281a154c0ab0012 0xa1437785810bb2 0xaf415c86710386) (w 0x99405180a7148e 0x168c3d983f90156 0x29e34885630552 0x53c2c081e3051d)) (q (w 0x70c06a8a468553 0x158c05580a70552 0x112c53340a784ca 0x17641d9828f0386) (w 0x5442c083951a72 0x29942bf40ab800e 0x24b42ea8fe712d2 0x13c1c88a470c36))) (q (q (w 0x1a440c087b30b46 0x342b18d4704ca 0x1b442142d5814e 0x212a171c7eb0b4a) (w 0xb8e171885700da 0x282430a83950f65 0x34e4147892d02fa 0x158c16a800702a2)) (q (w 0xb8c3fa82d584ca 0x17ac17481c285c7 0x34e41b782a9051e 0x54405585830b02) (w 0x16845048181001a 0x9942b186910b46 0x24b47a040ab814e 0x1a9c3098323015e)))) (q (q (q (w 0x158c6a382d51b52 0xdca057c0ab04ca 0x17ac495858102a2 0x258c338844b0762) (w 0x29c13285630d22 0xb560558605015e 0x158c0a78d390551 0x18d42a9439184ca)) (q (w 0xec41b9857f0c66 0x19c422584b3095a 0xaf424a82e305ba 0x6043d9804f1406) (w 0x29c13285630d22 0x29c00680ab0bde 0x11161c882d50386 0xed425984ad0aa5))) (q (q (w 0x181c31986350ce2 0xb8c24a85eb05b2 0x160469c836f051e 0xb5422281510b06) (w 0x9942b186910386 0xe4405780ab0bde 0x291c76087b2815f 0x158c057817d0c2a)) (q (w 0xed2055c0ab04ca 0x19c42218f5710ca 0xe5402782bd05ba 0x31740e182650b3e) (w 0x1a4405585631772 0x54400640af8c0e 0x32171c18105ab 0x60417184459356)))))) (q (q (q (q (q (w 0x29c05785a705c7 0x2be34880ab0ac6 0x111600681510889 0x29c2b182e30b45) (w 0x160a171c6910156 0x19c40a782a908b6 0xaf450186ef0646 0x6043d9804f148e)) (q (w 0x29c1328563088a 0x2bc17186910156 0x29c22240ab85c6 0xe4c7b240af8ac6) (w 0x181c2f542a98d22 0xa3c2c083b505d2 0x340168b8506de 0xb542c142e38ac6))) (q (q (w 0xe440e186b105c6 0x1a442d385a102fa 0xaa405780a704ca 0x17aa171c5630156) (w 0x19c40be871b0d8e 0xed435884470386 0x160469c836f051e 0xe4400681510b06)) (q (w 0x2bc05382650d22 0xb8c1c685630552 0xc8c35940a78156 0xec416e85e50bc2) (w 0x16140a78f208157 0xb8e14280b0815f 0xe4605385ad0fe5 0x1b0a22dc4471299)))) (q (q (q (w 0x11d60a883b506de 0x1fdc38f84c71791 0x1f8402d8059124e 0xd5c1d283a3080e) (w 0x14f43e74495812e 0x125405744ad8fc2 0xafc67e8da90bc2 0x273406c8449076a)) (q (w 0x1a4422d8475001a 0xddc2d782650ac6 0xe341c980a70b3a 0x1aec3fa40af8722) (w 0xdbc34b85850b7a 0x120c006867102a2 0x158c34882bd01b2 0xe4c053859d04ca))) (q (q (w 0x28e43e74495815e 0x12542f28f208967 0x5441b78584898f 0x9941558cf686df) (w 0x19c416e86b3139a 0x131c1b7800d0892 0x167413285630d22 0x2bc1d88393014e)) (q (w 0x33842c2436f892a 0x54452b8ab1005a 0x158c34889cd1eee 0x29c2ce85ad04ca) (w 0x45c19a87e6805b 0x126417c871319f2 0x2d8c15f82ab0916 0x19c435684af096a))))) (q (q (q (q (w 0xed42c2844706ae 0x9942b1869102a2 0x29c2ce83770b5a 0x2bc1b7802d071a) (w 0x202c17185848557 0xaac00683730892 0xe4c13285630d22 0xb6057836f005a)) (q (w 0x19c434b8ead0fe9 0xb42de83b5088e 0x9942b1869106de 0xb63f480af071a) (w 0x99415f83171a31 0x1fa40168342815f 0xaf40278f4a805b 0x9940a8814f1e42))) (q (q (w 0x44409284968557 0x203c7d580eb08da 0x1ac06a800d06e2 0xebc1d983fb041e) (w 0xa04242804f072a 0xc9c15a82bd0506 0x16bc13285630382 0x1a4401680af0b32)) (q (w 0x1ae05385ad0b3a 0xe541d7880f1e95 0xad415e8283009e 0x1674348802d04ca) (w 0x1ae053806b125a 0xccc171c2270fc1 0x29c2d7806b05f2 0x16bc171406b8722)))) (q (q (q (w 0x3faa171c391014e 0x156c235854900e2 0x15ec0a78997092e 0xa3c234880f0256) (w 0x31ac21983af07de 0x32c027847d072a 0xdc057837704ca 0xb403587e10cf2)) (q (w 0x29c2d785ad0b3a 0x29c2ce8265068a 0x1ae3f582e30d22 0x1f9a155c2ab0b09) (w 0x29c2ce80af00d6 0x12bc1ea83b480d7 0xaaa057c9e903be 0x33f4405836d0156))) (q (q (w 0x2bc00680d91a5a 0xe342208c6b0ce2 0x1674016806b0726 0x29c13285630d22) (w 0x13b429286b2805b 0x12e4220836d08d6 0x1ac29183b480d7 0x34b440884910972)) (q (w 0x1104338802d01b2 0x1ae348856304ca 0xa3c36283d519c1 0x2ae4f4815103be) (w 0x33f41fe86ed140d 0x3840c084910b56 0x31405540af8d22 0x34061806a8157))))))) (q (q (q (q (q (q (w 0x110433880af0156 0x16b413285630d22 0xa3a035c02d014e 0x1ca2055c14f05e2) (w 0x1a440e1842502fa 0x21c2057c02d04ca 0x153404a84ad0d7a 0xaae38b84bd0a96)) (q (w 0x153c2a880950429 0x1be438b82ab1162 0x3d5c19586110a4e 0x7540f080670b0a) (w 0xa3c15f86b303c6 0x2bc0a789990156 0x159c69688110972 0x29c2d785ad04ca))) (q (q (w 0x1a5c061800b0012 0x7562b18691137a 0x26340f0ca590849 0xafc597899905ca) (w 0x85601682650d22 0xaae16c81e10385 0x27b20eac0d503a9 0xecc30d42e38d5e)) (q (w 0x1ab481c43278d66 0x340c085ab064e 0xa3c0f182df03be 0x1a440de81bf029e) (w 0x29c2d682650ac6 0x319216fc1d5005a 0x2bc35983b1101e 0x158c132867103aa)))) (q (q (q (w 0x54463243278d22 0xb7414782bd068b 0xb4171832705b2 0x158c132867103aa) (w 0xb5414742dd8d22 0x166c0c0842505b2 0xb405382df05ba 0x158c132867103aa)) (q (w 0x13b423542d58d22 0x70c30a8f57076a 0x1aa435580ab084a 0x994338802d05aa) (w 0xa2a16ac6910ac6 0x19c416a89990556 0xb413285630d22 0xbd478d83b48557))) (q (q (w 0x1b52140c4430502 0xd1414742d589da 0x70c52c86150502 0x158c3488425015e) (w 0xaac0ea802d04ca 0x34634880d08503 0xb763f08f3d0fe5 0xb7441e8e7d107d)) (q (w 0xaf408781570a32 0x110c1d784750d22 0x15414782d70b7a 0xf640188069024a) (w 0x1ac24b85af02a2 0x340ef83d508da 0xaac0ea826501a2 0x29c1b685630b5a))))) (q (q (q (q (w 0x1a610a87e68063 0x342155c14f1a75 0x16ac16bc61b0646 0x16b413286910302) (w 0x7041d7802d014e 0x158c1b682ab0502 0x89c31542dd842a 0x1a42f787e10fe6)) (q (w 0x3c8401882ad0b56 0x340ef8a570b7a 0x1a4410a828105ba 0x29c2d685af04ca) (w 0xdb415581d5005a 0x70416b40318ac6 0x36c057406984ca 0x340c085ab00d2))) (q (q (w 0x16b43488031018a 0xebc0ea802d014e 0xc62b1836d0556 0x2b92034c323140d) (w 0x7067b4898d029e 0xab630888130769 0x1fd446a82f901a1 0x1ac3f587f7006e)) (q (w 0x6042d582ad0bde 0x158c1328031005a 0xba4140406b8d22 0x203c10a828f0bc6) (w 0x34062815103be 0x9942b1803100d6 0x29640e0403183aa 0x16ac13282bf0a0a)))) (q (q (q (w 0xb42b186910302 0x297c52d81c080d7 0x782068c2bf0d22 0x2ac4172898d05d6) (w 0x1ac06880a3001a 0x99434882bf042a 0x384528406b805a 0x12e46e486b281a3)) (q (w 0x2c4338849905c2 0x1a443f5844913e2 0x158c06a806d04ca 0xd0a058c031005a) (w 0x242c35f41d581be 0x158c3fa84db1322 0x16ac03482bc83bf 0x3402a815700a6))) (q (q (w 0x5440a781990326 0x9942b186910256 0x77c01680a70b5a 0xe4411380b103aa) (w 0x1a62d787e080a7 0xc43f48053014e 0x2cc3e987f480a7 0x14c01887e90163)) (q (w 0x1fa2029c06b0fce 0xc406f81d58686 0xbc45d282aa83bf 0x150428780af076a) (w 0x19c424884990d56 0x75422d844913e2 0x14c016803103be 0x2be348856304ca)))))) (q (q (q (q (q (w 0x6042d58a070579 0x75422d8475001a 0x16b4016803103be 0x158c1328053014e) (w 0x3e220f0c0af0d22 0x151c36a4215829e 0x178c79042818da2 0x185415e892d0502)) (q (w 0x124433382650b36 0x78428784890d22 0xc402981df03aa 0x2a1a155c0a7005a) (w 0xab649281970fba 0x23e03c841f011d 0x7c04782ad0fc1 0x178c147824f004a))) (q (q (w 0x24b4006828102a2 0x16ac0ab817d0302 0x124424486670556 0x1ac0ef81d50a1e) (w 0x16b42d7802d0062 0x158c1328053014e 0x7e0f080af0d22 0x16ac0be84ef19e5)) (q (w 0x1c5424c840f1112 0x116c0f083af003e 0xc403581df03aa 0x14c05385ad005a) (w 0x7e348856304ca 0x6042d586f10579 0x116c2908475001a 0xb401881df03aa)))) (q (q (q (w 0x1a442b1826500a6 0x2aa012c01f015e 0x2f7c19184750192 0x942448499086a) (w 0x75422d80af003e 0xb4018805303be 0x7e2b1869104ca 0x9633886ef0579)) (q (w 0x70a016cf570afd 0x255c80081450f5e 0x1bd2018c6910b5e 0xb2a029c6fd0a82) (w 0x13c0c088bb003e 0xf34049406b801a 0x12cc56281230116 0x1ac18c82bd04d6))) (q (q (w 0x1141da81810d22 0x12e006804b009e 0x3f0a035cf570061 0xf441358581028a) (w 0x158c3488031004a 0x1ac2258e1f0b5e 0x6041c9804f0096 0x24fa012c00d076a)) (q (w 0x127448e403186be 0x1b940f7862307d2 0xf0c33a833311c2 0x12e44d86990d76) (w 0x238a035c26b11e5 0xcd435f81ed077a 0x23e63c8b170672 0x2a2053c1290789))))) (q (q (q (q (w 0x2a625182510402 0x1722057c5e701cd 0x3262ea82631b32 0x39e5c08c1111c5) (w 0x246a0efc653122d 0x226c35d8d910786 0x1af424e86990cea 0x235451883e90d32)) (q (w 0x80632c8ede83c3 0x1bf2127c68b0f6d 0x94634b864f144a 0x1c944a5835d12b5) (w 0x17f450287630b1a 0xccc0e586ba8503 0x97c2c587788557 0x106c27f828108e6))) (q (q (w 0x3bd41bf8a3115b2 0x10ec14042ad8cea 0xc14370819f14e6 0x19d41bf8ef5055a) (w 0x173c1b183a28503 0xab63c683ed07c2 0x16344a583bd1a99 0xf84741871e85af)) (q (w 0x10ec21e88e3055a 0x1eec461847908ee 0x1d8c3b2875f1bba 0x318c0fc88c2855b) (w 0xb7e383904a85bb 0xe62171c7090935 0x144c76a42e5809e 0xc9e0928ee485eb)))) (q (q (q (w 0x129a0cfc687033d 0x1ab40bd4345818a 0xd7606f84a082f7 0x1e8a1b7c6811f05) (w 0xc540e043918d02 0xc5637f89728383 0x11421ccc70d1fa9 0x149c1ff43b18d0e)) (q (w 0xf661c6887a878b 0xc4a1c0c7110701 0xd7c41d43138d06 0xff633e8eda87f7) (w 0x7421ffc6851bf9 0x1a4440041d18d0a 0x106e3428966881f 0x202212c6750fa9))) (q (q (w 0x1a0c1b440818d0e 0x41e1d9810686d3 0x14f2223c68309bd 0x1a04254444b8312) (w 0x11a61128cbe88a3 0x19042d181fd0649 0x1c143568f86864b 0x11d61918a8888db)) (q (w 0x11d224ac3231acd 0x7f42d144758d1a 0x7f6344866512c6 0x24ba24dcf970cb5) (w 0x205a250ce7d039e 0x254c42d44a38d32 0x127435e44a790b2 0x1b442244a98d36))))))))) (q (q (q (q (q (q (q (q (w 0x102c26544ad909e 0x240058066895f 0x12ce5a181928013 0x1c342ea8a8f1475) (w 0x1a2c2888cae896b 0x52480983248973 0x31842b1868f02a2 0x2842192c5ad04c6)) (q (w 0x211a263c5130f86 0x1892265c06d006e 0x132c42844df98f6 0xf8c1f28e288997) (w 0x13be07a889a87cb 0xf861f083df1c51 0x14160f881f90b2d 0xe961d383b90749))) (q (q (w 0x258a1dcc50d0f91 0x58423f45278c26 0x304c223447f8cee 0x1ab428f86f6888f) (w 0x150609887268a7b 0x2ffa2a3c70716b9 0x11e22a5cb3d06ee 0x13ec7738a37202a)) (q (w 0x10e470d454d86fe 0x153e22c8455086e 0x39a2a9c265121d 0x47427e8bb71f46) (w 0x133c42440e7985a 0x348439e8d0c8ab7 0x196421b8439075a 0x162e27d82dc8af7)))) (q (q (q (w 0x18ba2ccc31f13d5 0x1bca167c533059e 0x1a5c6e9459b8a4a 0x1a1c4d682a08b3b) (w 0x8ee123823a8b4b 0x1bf2123c4050a6d 0x39aa2d7c61912c6 0x17863dd83ad0b9e)) (q (w 0x2b6a2f2c8971cf9 0x5ea073c0e7023a 0x258c4a2417b8e12 0x37c07245e78386) (w 0x12442cf86fc81cb 0x186635387168b3f 0x1f2a0f3c3d303cd 0xc4c1d643d3897a))) (q (q (w 0x135404785388c37 0x7ac0f78596811f 0xcde33b8505066e 0x1652044c70d0111) (w 0x10cc32a82a317e6 0xbfc39145978cb2 0x1a84182897c8c67 0x19862e3821e8c6b)) (q (w 0x163a16fc2df1231 0x21c116458f82c2 0x1ace2eb86408ce3 0x14ca361c4f71bd5) (w 0x23a204c40909f2 0xddc0f2408f823a 0x152a363c9931e2e 0x61a2a5c30102c2))))) (q (q (q (q (w 0x72c3b341878086 0x12ca376c6290c5e 0x26343f144b382b2 0xfdc2d585b68ddf) (w 0x82c20e8e130c8a 0x8e44b88089076a 0x38c2ed865d0d52 0x333c46e901f19b6)) (q (w 0x7dc17684e918ea 0x38e6a488508113 0x25da176c2ed0fc5 0x77c5f243f7877e) (w 0x31720efc30102c2 0xffa2dbc5630b5a 0x182450f43ff82c2 0xbac12183508c8b))) (q (q (w 0x1a2435686f68de3 0x80610083b08e27 0x240a1d8c6051e39 0xb640e147158e16) (w 0x21fc6e78d208e53 0x1d9e2098dc68e7b 0x23ba3bcc7cd0fc5 0x4ac6c147a384c2)) (q (w 0x1ece68f8b5e8f5f 0x17f40b28d9d03f5 0x7ea3dbc30703e6 0x12f441741fb95fe) (w 0x1f2640c86fc8f87 0x225415181f11f31 0x24323e5c2590cf6 0xafc3f147cd8a46)))) (q (q (q (w 0x1fd470b87e8857f 0x1f7652987e28fab 0x1f8a400cb3b0fc5 0x2f643f1480b91f6) (w 0x2046744848a901f 0x204e73e81cf04f5 0x28c22bec57d1099 0xfcc21548178e8a)) (q (w 0x206632986ba8857 0x267241dc50b0e25 0xf34215483f97c2 0x10ae40c8276879b) (w 0x12423e1c7c31125 0x357240cc38d0a46 0x16fc4994845822e 0xa941bc82ac90a3))) (q (q (w 0x181c1c68254854b 0x9a4061828e90cb 0x21ee2df898a90e3 0x21d2040c1eb0101) (w 0x5c39248898a4a 0x9dc704839d019e 0x24ec1518db504ea 0x1bea067c68704b2)) (q (w 0x964150829f0076 0xc0417f86028d0f 0xa843d1829c8df7 0x23be3088c969127) (w 0xb4a479c6811df1 0xfa4451891d094a 0x129655c87e285a7 0x1e9e4f287a713c5)))))) (q (q (q (q (q (w 0x16fc5c1866b10a1 0x23ce18088f28cd7 0x110c640827d0da9 0x189213ec6a909ca) (w 0x148449148fb8d3e 0x195c57b49038c22 0xb42487c2a11126 0x246e15088930b8e)) (q (w 0x40c2495c5f71bd5 0x49c2634933a052 0x25363ae8ff2928b 0x9da4abcc1f0d75) (w 0x964617889b01ea 0x18ce17d863292b7 0x200a4b3cf5708c9 0xa224b4c5bf0b8a))) (q (q (w 0x1e424b8c14f05d6 0x350c38f8def0b96 0x194434d80b50176 0x34fc35e888d0d7e) (w 0xf744e5497384b2 0xf7633d89730d7a 0x1bcc321869712d9 0x25de5a08ef092db)) (q (w 0xd3a4becab10fc5 0x1f8a1a7c3531b36 0x13f429948cb9196 0xc1c251498b87c2) (w 0x38a446a83910a02 0x2c7c317498d9bb2 0x306403349938bf2 0x179476c40678126)))) (q (q (q (w 0x1c5621187148bcb 0x265e2ea8f5704c5 0x26b63068ccb0de9 0x23fa0d4c5250351) (w 0x1f8a47fc3b30a36 0xe1c4fb426984d2 0x26c619a833903da 0x18ba4e5c65912ad)) (q (w 0x3a24f1c5f9163a 0x73c53140e98e1a 0x1aec0e38e1893cb 0x394a44bc8970672) (w 0x10341d449ed897a 0x28423e49f187ee 0x1c7c2828a2d0936 0x3b4418d839f0742))) (q (q (w 0x2c7444c89e3010a 0x19d41f686990bf2 0xfb4251805b00b2 0x3eec2df87928637) (w 0x1dd405083090cb6 0x1d7c0dd87250ffe 0x11ec1cf86610ec6 0x341c631835505ba)) (q (w 0x1a6418d843b09fe 0xc6e02d80590cea 0x1f8a0a6c14d0fc5 0xa243f141438286) (w 0xa3614687e28513 0x1f8a15dc2bb0fc5 0xbac3f1428b8516 0xa3e14787e285d7))))) (q (q (q (q (w 0x1f8a148c2910fc5 0xa0c3f140c38186 0x31606287e28507 0x1f8a142c2850fc5) (w 0x51c3f142c5858a 0xb0616087e2828f 0x1f8a132c2650fc5 0xba43f1426784ce)) (q (w 0x5260a487e285d3 0x1f8a0a7c14f0fc5 0x9c4165415182a2 0xb1e13882c68597) (w 0x1f8a0a9c27102a5 0x25ec3f142f185e2 0x1dd64a187e286ab 0x1f8a056c2710159))) (q (q (w 0x26643f14943935e 0x24b649687e292f7 0x1f8a194c3290fc5 0x29143f1499994b6) (w 0xbde13882f6935f 0x1f8a4fbca410fc5 0x2e443f14a039616 0x28265e287e2940f)) (q (w 0x1f8a508cbbd0fc5 0x2dac3f14a1f9736 0x282e50587e2944b 0x1f8a516cc030fc5) (w 0x23243f14a37990a 0x28e668487e29193 0x1f8a520cc6b0fc5 0xfac3f14a35946a)))) (q (q (q (w 0x291673787e287d7 0x1f8a523cebf0fc5 0x1d543f14a4d94ba 0x294652f87e28eab) (w 0x1f8a39fc73f0fc5 0x9c462949e793ce 0xd9e1b387e294a7 0x1f8a52bcc050fc5)) (q (w 0x22843f141f783ee 0x296654987e29143 0x1f8a52dd00d0fc5 0x118c3f14315862a) (w 0x26e04d87e288c7 0x1f8a13cc27104f1 0xd143f14107820e 0xe061c087e2868b))) (q (q (w 0x1f8a52ec27120e1 0x22cc3f148b19162 0x239e47387e29167 0x1f8a415c82b0fc5) (w 0x11143f141c18382 0x2ae05587e2888b 0x1f8a063c271018d 0x8543f141218242)) (q (w 0x7e00f87e2842b 0x1f8a138c3250fc5 0x2fc43f143258aa6 0x1bc637887e28aa7) (w 0x1f8a438c8710fc5 0x16dc3f140898112 0x1e9e3d387e28b6f 0x1f8a13ec27d0fc5))))))) (q (q (q (q (q (q (w 0x9a414747e392e2 0x2294698809103ba 0xc9c03c8ddb067a 0x7761f486248123) (w 0x25c634c86e510f2 0x297e1f083e5074d 0x1f664298a4f0fb1 0xe9a530c61f0895)) (q (w 0x161a50bc197142e 0xf1e2eb8647078e 0x1c3c5248d6f0769 0x1bf430c86f89493) (w 0x13544b946198d12 0x13e41ee853292e7 0x1fca1eec4d512e6 0x259a4b9c7ef187e))) (q (q (w 0x3ba24b3c4930882 0x1a2c5e34a658c92 0x29f40518cd694cf 0x1444345844115ea) (w 0x1c92051c493049e 0x357a534c20d200a 0x1d2e2df85c70e96 0x3b62537c65514e5)) (q (w 0x1e3453ccc951f46 0x132436e4a85823a 0x1b7644d88d51462 0x1b7636e84dd1135) (w 0x2be2543c4dd1295 0x39a2544c29f0cae 0x2acc43d8b170036 0xcfc37e487b8b7e)))) (q (q (q (w 0x348446a433f8de6 0x1ab428d86f2951b 0x72c73e4a8f8d16 0xa3a548c12d0326) (w 0x12d41e786691c86 0xbb438688dd1476 0x12d601587e4879f 0x247a549c7f50fda)) (q (w 0x2a4c3f34a95864e 0x3d5a549c303060e 0x124c6e8848d1156 0x106c46b448d8882) (w 0x2a5e32c84390546 0x2a260b086851511 0x2a2417c881b1505 0x2a660968f7a9037))) (q (q (w 0x24f254dc3c30b9d 0x8e41a64a9d82c2 0x123c50742398e0e 0x3c121a7c70d069e) (w 0x304343892f0c66 0x7d40fc893a891f 0x16fc7d741f58cf6 0x1af469f86bf0d3a)) (q (w 0x85c0fa862e941f 0x2a8613080d2953f 0x2a2448b829d007a 0x1d7c451873902c2) (w 0x4cc54d4aa58602 0x2a6e0dc8e951d72 0x2c6a1c0c1270701 0x3de413b87b10cae))))) (q (q (q (q (w 0x158610b85609553 0x36f2555c4d51309 0x110c1da44198832 0x1f6027807c955f) (w 0x2ac62ec814f0b0d 0x1b2e3658fe11259 0x2832503cb3f140d 0x283635f86bd0c42)) (q (w 0x17cc1c289df08ed 0x179419a49df89f2 0x2ace3828c988bcb 0x1c9a55cc6990549) (w 0xf7c5ed4abb8072 0x1af434d8539011e 0x73c315408f89aa 0x37c2111c22304ea))) (q (q (w 0x10a41a0403f807e 0x238c7be8bb28683 0x2b0e17c8c7e957f 0x11b438287c70769) (w 0x24ba564c5ad0c0a 0x101c3144acb838e 0xa4c46082b2959b 0x12642444ae5865e)) (q (w 0x2bae21c8eaa95d3 0x19f44f18dcd14c9 0x19644544aef8be2 0x3aa2454c0bf1386) (w 0x2bc65d68b6d07d2 0x19f458e81eb14c9 0xf7c7628f0283d7 0x2bee469811295ef)))) (q (q (q (w 0x225649d803b1129 0x19ec12c8d3f091d 0x864781448f930a 0x1eec20285cf0a66) (w 0x1d1c3a787230eba 0x329c4cf86bf027e 0x5a4328869b0d3a 0x4fe4c280c10ace)) (q (w 0x5a409f86531a7d 0x86676c8c94827f 0x1afc694856b194d 0x311436a4405899a) (w 0x2c922e7c6970c9e 0x1b5621b844f131e 0x1adc32d849f1649 0x241413986d508a6))) (q (q (w 0x4042484273839e 0x197433386a90796 0x12f446486d70aae 0xa7c065865908aa) (w 0xac3f2870f053a 0x13ac47a410185da 0x115601b81d48797 0x1fc4347838d0921)) (q (w 0x1b5664d87e8893f 0x22324c2ca530fd1 0x124c53e899f8166 0x1b5401b87eb0882) (w 0x13ac47586d68dab 0x132c1f9900691d7 0x215c28b86df0aae 0x213c2dd83b510a6)))))) (q (q (q (q (q (w 0x241c2f180af006e 0x197463a85bd203e 0x292424981f70fc2 0x232435482ed024e) (w 0x2be38786d509d2 0x8dc10880370fb1 0x124c05788a506a2 0xbb463a85bd1492)) (q (w 0x1c3c27488c90d52 0x49c04486d5024e 0x2263f486d50e1e 0x1b5417681271491) (w 0xed2057c70f01fa 0x3f409382379426 0x132e05784eb0e1e 0x112c36fc35f0fdd))) (q (q (w 0x1fcc3e7844b8752 0x7dc20187e1124a 0x22436a81270f82 0x3f426583b5014e) (w 0x29e38780af09d6 0x1fcc3e78a7b0895 0x49c0fb40af924a 0x17bc20041f78daa)) (q (w 0x7403d81c28897 0x79c10a401d875e 0x1aac562801d029e 0x1ee17686d10cca) (w 0x2402080eb1bb5 0x2b14033c09300ce 0x2c920f3c31100f2 0xef421c803d15aa)))) (q (q (q (w 0x310c1fd8bc90752 0x1fbc1af893f12d6 0xf448787ee807b 0x79c49288a5038a) (w 0x138c25e87e10d6a 0x29c2a2853b0a92 0x2240fb867b07b6 0x58424f403d85f2)) (q (w 0x10cc150829f0196 0x11620f3cf750cb2 0x29a43b143118dbe 0x1fbc09783fa877b) (w 0x3dbc1838305077a 0x79c21c83110fee 0x10d41a882111eea 0x1b54176870f007a))) (q (q (w 0x22433d81f70fc2 0x29c29d8549097a 0x16f45608400807b 0x1e4048807b0902) (w 0xd4447887f30152 0x151429d84e305f2 0x2cc4fb803d03ee 0x22422680a70a92)) (q (w 0x79e36a870f05da 0x32c240844b111d 0xcf405480790122 0x151429d84e311e2) (w 0x25bc3fb81c503ee 0x152405989f7007a 0x1b5438782ed014e 0x29c2a481e71f7e))))) (q (q (q (q (w 0x71438786d505da 0x2a60af90048123 0xf6c25e80910a9e 0x2460fb87e10112) (w 0x1b542a7815f0201 0x29c29d8549097a 0x19ec0fb87e10112 0x29c2a485288203)) (q (w 0x71438786d505da 0xc05b854e83cf 0x178c562801c8623 0x2494106807b059a) (w 0x1c6200ec1990326 0x740a087470152 0x1524226870f0122 0xf42b380a70a8a))) (q (q (w 0xf6c0fb87e10622 0x7604486d5097a 0x1c402a80951249 0x2ac0958151032a) (w 0x1c614f8257051e 0x1a3c3ca81e50cb5 0x1fc439386a1071a 0x5840af820d0f46)) (q (w 0x159c05987f700e2 0xbe408088930196 0x7410881e706a2 0x151429d854909d6) (w 0xbb401e896f014e 0x7dc3f083110e1e 0x1b5425e83db0cf6 0x2f42a7401d8112)))) (q (q (q (w 0xf6c25e801d0002 0x13ac27183b50112 0x144c09388ea803b 0x232435482ed076a) (w 0xf638786d5003a 0x2ba038c1271c25 0x740938557083e 0x7dc3f080890e1e)) (q (w 0x143c038803d0a1e 0x2241a1801d007a 0xc04c813a803b 0x28f2001c67b04b2) (w 0xf6223829b087a 0x1b4a038c4550fd5 0x1f9a03dc6d115ce 0xc0c6ee4089a07e))) (q (q (w 0x330c5218ed11d52 0x24634c89650be2 0x7c053cb0f0fdd 0x1fdc33a80910fe2) (w 0x377455c40a98fce 0x39f40f084dd05fa 0x1fbc5bf85891136 0x1f9c33a8699003e)) (q (w 0x1a643f3867501ee 0x2be57889408157 0x1dbc1d3818f045d 0x2bc468f879914d6) (w 0x19d40e589410a02 0x1e644a7410186fe 0x14041f3413b8f22 0x3b620a0c3e10bf6)))))))) (q (q (q (q (q (q (q (w 0x40409d833316fe 0x5043c685e50232 0x39f407b85d309aa 0x11341bf82d71136) (w 0x1fc434c87e70cea 0x1fa2055c7f50156 0x2a4055810180da 0x11bc22a87f70fea)) (q (w 0x17c453288868153 0x6663b387e88157 0x1b741178f4d0151 0x14bc3b781191dc6) (w 0xccc1e18d1f175a 0x226c24e83351cfa 0x23542fe82ab0bf6 0xc5c3f382f91462))) (q (q (w 0x1f9a0f2c6990db2 0xc5c17c81e503c2 0x23542f8804a83cb 0xc5c3f382f903ca) (w 0x79e59f89c483cb 0x1f820fbc9a90d79 0xcac3fb422f94ae 0x2af46f441e583ca)) (q (w 0x96c12e81311552 0x9dc13d864d0cae 0xe8c0088aba859b 0x258c16740118752) (w 0x3e6a121c2430623 0xcf63f987cf14e2 0x3e721f3c3010095 0x19440e444018906)))) (q (q (q (w 0x39da0e4c3011292 0x2082219c3070942 0x13542ad444797ea 0x120675c876288ab) (w 0x169a241c4cf1041 0xd4a24fc5a31e8a 0x208a265cac50246 0x3d1a294c01d0056)) (q (w 0xd7c07f453b882e 0x6d60da87e08a8b 0x1d8a0e0c1c1140d 0x2dc3928b17113e) (w 0x5260a487e08a93 0x15ea2adc2690519 0xa2a2f2c67b1316 0x10242ba464d8cd2))) (q (q (w 0x36ba36ac4d50d7e 0x1b84537470f89ba 0x1e82393ca890b2a 0x22323b3c5f106fe) (w 0x6c43f041f783ee 0x10bc33289368363 0x14942cc45218a42 0x206040893a8edf)) (q (w 0x166e353868b0b35 0x22623ccc3e91145 0x2d4438747a19526 0x220432a843b131e) (w 0x37c3f58683147a 0x1fd43f886d90196 0x1c3e08e87ed1e0e 0x1c3c5238f130579))))) (q (q (q (q (w 0x45c13285190656 0x1c3e08e87ed0d1a 0x18e23d1c0771ac1 0x4bc1998eb903a6) (w 0x1fcc2df822710a2 0x1b6414987ef0fea 0x3c1c28c83b1003e 0x1c3c195809b0fc2)) (q (w 0xec608e87ec8137 0x2a43f5409b8136 0x53c4f987ee8153 0xd9c1aa80b30256) (w 0x3c840f287f5125a 0xbd44cc82bb0fd2 0x994054869301be 0xd9e1d8809b065e))) (q (q (w 0x37c67e87a30225 0x34c4004808c8e1f 0x1e4033810d03ae 0x249a004c41f0a26) (w 0x10dc21c8407073e 0xa3c0598f170d8e 0x40140c981970256 0x3c8c3f9822706be)) (q (w 0x1fbc48f87e90a26 0x55c0be801f125a 0x99467e83270e1e 0x1a4c16087e1022e) (w 0x2a417a851301be 0xec4197809b06ce 0xed2033c1190f9e 0x2627584e30012)))) (q (q (q (w 0x3c8c046ceb50fe5 0xbe479083210012 0xb043f0811700ce 0x4643e7851301be) (w 0xec4197809b0152 0x27f43fa400986ce 0x2a417a87e90012 0x26c19783b10fee)) (q (w 0x19e38583ca8013 0x32c204dc6a715f9 0x1a0407940a98a46 0x43633182ae81e7) (w 0x240a0ebc3af11ed 0x1a2c47f42af8d12 0x8e618e82388643 0x162a16ec67f05b9))) (q (q (w 0x1a2c0d4431d8cfe 0xc9e33d88948353 0x277a1b3c70114b1 0x7bc0f543cb8d06) (w 0x107e2fc892a83d7 0xbca21bc689093d 0x192412842f38cfa 0x127e344859e84a3)) (q (w 0x1b2a07bc69901ed 0xe140a044e38d9a 0xe162e286168283 0x165a275c67d0f6d) (w 0x1ca4326458b8c96 0x1f822cbc66912f6 0x8fc3f0423d847a 0x90612087e0847f)))))) (q (q (q (q (q (w 0x1f820a1c1430fc1 0x9243f042318462 0x92e12587e08493 0x1f822cfc5b30fc1) (w 0xb0c3f045b18b62 0xb1616287e08587 0x1f8211ac2350fc1 0x6743f042338466)) (q (w 0x18e03187e0833b 0x1f82030c0610fc1 0xb043f04147828e 0x5be0b787e08583) (w 0x1f820b8c1710fc1 0x5e43f0417382e6 0x5de0bb87e082f3 0x1f820a2c1450fc1))) (q (q (w 0x68c3f0414b8296 0x5d60ba87e08347 0x1f820d6c1ad0fc1 0x6cc3f041ab8356) (w 0x6be0d787e08367 0x6120c1c1890305 0x6240aa41858312 0x54e0c4815282ab)) (q (w 0x16ea164c1890591 0x6242dc45b38312 0xb2e0c482ca8b73 0x2420c4c189058d) (w 0x19fc15640918cfa 0xb1e54c8e7c855b 0x160a2ddc52514cd 0x92c0d946178292)))) (q (q (q (w 0x169e0bb85a68c93 0x60a325c7af0b05 0x16474f464d840a 0x1b1e2cf86168d07) (w 0x161a2d3c6910b4d 0x5dc57246cb9496 0x92c16183528d9b 0x1ca62e58a868e1f)) (q (w 0x323d1c145035d 0x68e01081a3139a 0x16c2324c2c30c91 0x19942d085ab0306) (w 0x18620c1cc930c0a 0xd322d0c32d0c26 0x278c47147af858a 0x1a6426884fd0a5a))) (q (q (w 0x90411a81c28f6f 0x26d43418946846b 0x1f0626686be8d07 0x1f660bb82c31465) (w 0x1f8618086810541 0xdb62eb836d0b0d 0x1dea2ebc4410ff1 0x3da41618395009e)) (q (w 0x167c32343958b4e 0x6123bdc24b0e22 0x17cc56647f980ea 0x1be429386f69047) (w 0x226c2648dea8a4f 0xe6c3fa48579cfa 0x223e0a581ac8737 0x22560ba80e10565))))) (q (q (q (q (w 0x17bc32b8b591631 0x5843428a8315f2 0x2234059866a8d0b 0x23de6258c6891d7) (w 0x1a42b1814b1355 0x240e6418a5c91ff 0x119a483c37113a1 0x2bec244490f922a)) (q (w 0x24245cb83fc922b 0x23de22088f6924f 0x24ae020804518d1 0xacc15c806b0365) (w 0xacc0b781c280d7 0x9ae4bc832304d6 0x1e421ddc3bb1b5d 0x86c63648239046))) (q (q (w 0x28e249dc1c5025a 0x204666494f8292 0xc9c1998ad91826 0x19e417f82591df2) (w 0x5dc2d881b28103 0x6860d0800c92df 0x6e00d80191189 0x16fc3fd8eb91621)) (q (w 0x3a542a083ac918b 0x18a22a0cdeb0b8a 0xdaa4bdc6610c06 0x1e440008e4b0efe) (w 0x62df85c50a82 0x15062e2858d0d71 0x125201ec2950079 0x1a444e42958d1a)))) (q (q (q (w 0x24568449582ee 0x1ae03581b09317 0x6c615a81ff0359 0x26a618185fd1199) (w 0x229c4618ef70e41 0x19f42af8a050dca 0x4e42b7467d8d32 0x1dbc42d456f8b9a)) (q (w 0x1b9642e8861106a 0xb2390caf30af9 0x3242d6819b04fa 0x17542e4856311ba) (w 0xc3a3b7c68f05da 0x3c64248430f87de 0x218634588e490bb 0x612472c31f0f5d))) (q (q (w 0x91414a8877009a 0xd3411c824b17da 0x287c2be42398632 0xf244d6424590be) (w 0x176c04d86cf125a 0x19cc7a6409b8d4e 0x129c55389fb052b 0x210a1e4c85b10b2)) (q (w 0xf2467f88a909ca 0x38bc4128475038a 0x324c2f782f910b6 0x15f428d8a8f15c2) (w 0x22a442c43c98d4e 0x210c05f827b0266 0x269c1e483b513de 0x91642f82450afa))))))) (q (q (q (q (q (w 0x2ba211cc2c30471 0x2d521e4c39714ce 0x18142cd44a78526 0xc6416188948b37) (w 0x16665ab85988bb7 0x17547e680c911b9 0x80a339c8f10b5a 0x24ac0d540bf817e)) (q (w 0x1b4c407817108be 0x3143348267001a 0x21c452282910512 0x80e12582ed058a) (w 0x1c6a144c30f10b9 0x1b42367c5b102e6 0xabc499471b85da 0xd9e64d8366855f))) (q (q (w 0x35da421c1611311 0x8d42bf8cb71af2 0x237461d82d90cca 0x2a8a16cc59f0baa) (w 0xac410485b8a1e 0x32da410c831003a 0x52427188319bf6 0xbc0a944e38b3e)) (q (w 0x90432341539336 0x161a120c59f0bb2 0x33c242ec59f0292 0x21de34585110972) (w 0x181445b895f03f9 0x1e9e09487a6916f 0x184c0e181451329 0x1c4c37c86af076a)))) (q (q (q (w 0x1bc2389c5630dee 0x165c19f46f18252 0xfe4520855505c6 0x124c0b688770972) (w 0xb8e288868b0882 0x5b437c83f910ed 0xcfe28884410926 0x119c2aaccab1849)) (q (w 0x222c6e445979482 0xa741bb85ef0196 0x14440b0881b1086 0x1960b880649257) (w 0xed20b8c6a50fe1 0x92c2a389dd083a 0x1a96302846d0b62 0x60c2d5804d1b91))) (q (q (w 0x1994302888b0d12 0x190a0c1c5111926 0xed42efc4230bbe 0xa0a0c1c183071a) (w 0x150c1a983510312 0x190c1e8846b08ca 0xed45f684e70846 0x38ac47786670d5e)) (q (w 0x1a94302846d13d6 0x131c1dc823688cb 0xee62498127046f 0x8da263c0770ff1) (w 0xf3404542378926 0x350431782110126 0x120c395408b8bde 0x178c0a285808127))))) (q (q (q (q (w 0x139e0a18354879b 0x3db22a1c1470519 0x178e34685250656 0x1f41e447f981be) (w 0x26cc244866f07f2 0x1a34292832b0916 0x5d4070832480fb 0xbc427340e18582)) (q (w 0x4fc42742f18582 0x139e03684cd080a 0xca4178822f00f5 0x149419580e48653) (w 0x139e273884081cb 0xca616086a70651 0x1a1a420d0110759 0x1334247493385f2))) (q (q (w 0x5242da448f880a 0xcd20d9c1ab0366 0xd7c314853f05f6 0x141c60683e915ee) (w 0x312463e8539093a 0x474209806d095e 0x16d6266872a895f 0x1cae3f983b11d61)) (q (w 0x229a4c4c3b10a71 0xf0c29f88e307c6 0x1bf42f786291d8e 0x13cc17c82fb05fe) (w 0x1cac3f448a7893a 0x308c243472b8fce 0x1bdc37c86671982 0x1cac3f644878d16)))) (q (q (w 0x4fc20288268e57 0x217209fc447105a 0xed2223c5bd06ae 0x269c190882d8136) (w 0x3bfc3f586ff0d16 0xc8603684990e56 0x37c2928d5900f9 0x123c3fa485d8d16)) (w 0x48f80da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170159961016915195970731495582821633040402),(1,252559415088166876883751968787),(2,292179843464115450011937980420),(4,100609676443681),(8,1842016232623218706),(9,216195324652363781),(13,37936842579973),(14,139103321989175),(15,127008962437172),(18,42374010715946587046437488984683856004),(21,139103321989303),(22,71335183677961896652873934),(24,59380406648917),(27,16980287575),(30,255041944627725441412058374148),(31,21460573363691889757585447),(37,572025878998425662),(40,1148550411634647175),(41,77078245480485829981446334),(43,896281204415586342),(48,79723788034088),(49,79723788017704),(50,6457112606110146134056),(51,1139543211977056444),(52,128108608659496),(53,609136623815170812868958421032),(54,712789),(55,1148557009174143191),(56,2072790),(57,192968183365676),(61,77380587633869427754631340),(62,631424986385781053506582929558),(63,33852062992223840661471248),(64,391848905400557615),(65,113260906021007),(66,119688342123799251673104425),(68,131954280570912),(69,4868370109736678803360605614776400),(70,131945757917225),(71,68725986828320),(72,4686036006804967317569),(73,7822239204513948377142),(77,77380661434359820882386996),(81,1148557008301646037),(83,125352849416305),(84,118761685901447),(85,572019281995743270),(86,100067571884085),(87,1416263397510136825062868443362391013231804460),(88,16912654421),(95,6174711861),(97,117107988783156),(98,117107988668468),(99,10000326709),(100,9335137995816192155860),(103,3726634151794729984038),(104,8523364137141049639047),(112,968374534258720808),(113,77078356138419077612617814),(114,1153061708447277239),(115,572010484694786089),(116,1139543211641413805),(121,571987392802971689),(123,572025880072167471),(124,855785096552431751),(125,122602459422802),(126,9445872500154771898583),(127,5704810549),(128,1736791),(129,563012082607071317),(131,4685749185468232741308970708664342),(132,55531914567716),(134,8191322751510859112615),(143,53330676359185),(144,8449568153646620778548),(157,2271877492634384626566694634569744),(159,5111692161706581791728897733599272),(160,572025879065714767),(161,95118829191208),(162,125905692565544),(163,90718635196456),(164,125905154768936),(165,125905155432488),(166,95118829854772),(167,125905692565556),(168,125905155432500),(169,42540427889220429376047691204699529257),(170,1026915284114505769),(173,68727060865116),(180,68727664812117),(182,9076811516241478590662),(183,100617059360808),(184,8486033759141401911337),(185,127005338427432),(186,100616522227752),(187,127005875298344),(188,127004801294376),(189,1148541614736023735),(191,215419098289421144135301373973),(193,2854842513474000277851872620734457832185118893),(194,1035923583015108649),(195,1035927981531652233),(196,101717039816745),(204,954831848063377502),(205,1085494519158989007),(206,101716705206312),(207,51682885427219),(208,71335072983979505063444614),(209,64986515060305552884154408),(210,9076766459352336187455),(211,572022029969711126),(212,1153061708514386092),(213,6789194543930004275240),(214,8560118009300832780328),(215,8560081975006121230376),(216,4990047223805073543605530114949160),(217,594280738880804917057249771560),(218,8560118009300698333224),(221,220455974060076),(224,8449577165794013380660),(228,4685968437415044980791),(230,572019282331172911),(232,4058747614811174461495),(233,4649079440771954163756),(234,1753300),(235,8892371100950639321293),(238,4095609582160590848076),(239,4685968447310448222249),(240,4686036006255144214590),(242,12819292285),(243,74357239941050192614580356),(245,69825900978223),(249,531454995955310607),(250,61026586763311),(251,65289853517990025115394101),(253,38387453335714109019439118),(254,77078282337941882249027756),(255,12819341489),(256,47832447131655),(257,5192923329040419722055532677595176),(260,628947897750361596845895565510),(262,17531453724441157293981700),(266,9335083949869669654580),(268,1819524074956136492),(270,77078245480472634096861318),(271,508966136889843753),(272,572019279445549097),(273,4169459592355054501933),(279,1031427681042202664),(280,106114751782952),(281,97318524297256),(282,132503634845736),(283,9445818456958974992544),(284,5192928282312693445347946916143144),(285,132503634845841),(286,106114751766568),(287,97318390079528),(288,9445818459157528158248),(289,2843679882733184148413008821803869408481378352),(290,77380661380304522873405481),(291,53332622827552),(292,106114751537192),(293,132504104607784),(295,1148541614467752086),(296,77078097798420454123036742),(297,131956429430928),(298,1071984270166769830),(305,1085497268072390852),(306,12282388532),(307,12550823988),(308,12013690932),(309,9408668240540165390376),(311,15905824890),(312,4888650045273899197649841059971124),(313,160631888589656683884720069405920878567461),(316,139095066730549),(318,5132058767558347808823805551616052),(319,37782363308677425270931460),(320,38388006958739093010702380),(321,103916265185332),(322,101715899752500),(323,13429734148748914237484),(324,42540285934638239735802494555430191254),(325,846777896961998900),(326,828760198978109492),(327,846774597487591476),(328,846777896022474804),(330,255046176015623007008549314599),(332,67627347927127),(334,34088551759894),(338,95044101807852368031282539642533944261263360612745260),(339,30240126844950),(340,8560329705974398378119),(341,563017027993190445),(342,2576175537620022149189554646925356),(343,77380661434351572800413889),(345,855785096552431766),(349,9076653869361651695668),(351,106115288719412),(352,101717106917416),(353,106115288719400),(354,106115287646248),(355,4686035973815725793288),(356,105565532897321),(357,105565531840553),(358,4169428060559989088276),(359,5172633493306766826251792895574064),(360,68726725247027),(361,20272998840449095883848815497691119660),(362,9335178530960543686844),(363,69827377602630),(364,633901773564567417596147302440),(366,572025878461734959),(367,9408924972111030304961),(368,1108009767241474203),(369,5192928277476399803536072552939572),(370,126458401448087),(372,139100906020916),(373,106115557072948),(374,139101174472756),(376,1139511322648936488),(377,4685981958108659130390),(378,123709488275639),(379,138551150108725),(390,4648863265240792809516),(391,9445818463005751959728),(392,42374132308876501307519803347486507056),(393,56630687965263),(394,77078356138425126470737972),(397,38388006967737494226149385),(398,572025878663061551),(400,631425893080145762277896495189),(401,140200551833772),(402,7932928714642998607924),(403,34088551882759),(404,77380661434356518453936168),(408,62128917061673),(411,463909248888594464),(414,1080943082788888617),(415,633902378211949169247122006206),(416,9445818456959444811921),(417,1753173),(418,8560320691626237272116),(423,1139543209829400736),(426,846777897297674292),(430,968380035106267314),(435,77078356160945324435349559),(436,3800421136335905292304),(438,8892375604549931081892),(439,69825297080375),(442,77380144857966263972503728),(448,1085491218207932468),(450,97927603583770077453402161),(451,292763115857379348),(452,77078356133924276428005582),(453,12027736550504988786756),(456,69826370822199),(458,4706091024657542326580500145471528),(460,1139543211641413806),(461,8322211924),(462,1819489987813892140),(466,11953940565910712549380),(470,224306412503116),(472,15032918049),(476,9445818456958974992577),(477,38084705520616069168504910),(478,143617669058218433890434039812),(482,9408807865323961450646),(483,77380144830940816575168676),(484,631418941535313043726579974278),(485,508963389251969103),(486,9335097462319832473640),(487,76473450452709699157786676),(489,130306959990909),(492,70126220951342823417462991),(494,4612122915423690072104),(496,69827377635407),(498,69827377619015),(499,572025878998425655),(501,140204712665140),(502,69826572378191),(504,125350030254100),(506,7637744768020833730696),(507,68727664648261),(509,55531511914532),(510,572019281995808830),(511,495452587550908438),(512,631414407583770546413858341030),(514,563005485268770869),(516,508960090381541455),(519,72544330867513709645316279),(520,62128917299277),(524,62128917282833),(525,463924641380319239),(527,38388006967750691788636218),(530,572025879736623159),(531,77380587593332631518183569),(533,68726724927508),(534,572019281593229374),(535,9408884439714182652111),(536,309519165997378108338374590470),(537,14905541237433698803765),(538,1148557008301646014),(539,77077581330138584218648710),(543,14757823148216879308818),(546,70126147164364874680680500),(547,8892362027770686373928),(549,8191291231262276173935),(552,21103786592985056144139077716493352964),(554,138552692973661),(555,88255274563533723457126437),(557,9335160511064878801074),(561,4787215711312250152694669764755508),(562,5192928280801167213441183571755190),(564,35738288988177),(566,1148550411634614491),(570,9445881516150320717996),(572,51682885550102),(575,463909248217456662),(576,1819522976182550572),(577,954863183070994486),(578,14966907031),(579,77380661330763833635692734),(580,999917878962077846),(582,76473634920157584555679894),(583,76165905686913643805319208),(586,1040457421293019176),(589,2474746156326073295823278390738994),(591,5172633488774476053746941877870742),(592,572025875844210733),(593,38388006967739144835907630),(594,56826302378620841930293300),(595,77379185420079704514199616),(596,8389386331),(597,572013781216305199),(598,125358688600164),(599,38085738619351188883644471),(601,4353679326865904705572),(602,139103321989174),(603,15053106167432971141196),(604,9408852906269715611783),(607,53332421550148),(611,1035919733248090153),(613,9445602264933461328017),(617,117661972742198),(623,29017724939481407440912404),(625,5192923329040936266926642786893864),(627,529902414494705247877689942056),(629,572013781216280623),(631,69827377242133),(642,531481385576685615),(643,4649007398023202455628),(656,77077913376038259464462529),(659,77380661402826375878394028),(660,1139534415145738326),(664,1819516376227176480),(669,62129655259153),(670,1153061708849963198),(671,37480722248663321169739820),(672,563017031214538822),(673,6789203541231573303336),(674,6778691637),(675,77077913376038258994585776),(676,309519165370332922820027269124),(677,549710667369639997507639894057),(678,6789226047682825166935),(679,414377900196921350),(681,1130504672546816052),(682,68010231787098102293971092),(685,828752501322965044),(688,508963388110790697),(694,4685981958111276490793),(695,563005485335617581),(696,572019281996030039),(698,4612194985115174682670),(699,69825901322327),(700,8560320682276428357652),(701,2576158199508074935634890112557100),(702,139103255052384),(709,74357129228998971589320742),(710,6241755206),(711,463926290647719977),(715,68010047306144916779876404),(716,631425591254550755088939335804),(717,9445881522748665946327),(718,1148553160010768507),(719,132506789388328),(720,77077876478042664596930735),(722,391851654649405462),(723,8560329705973257527336),(724,55531042119757),(727,5172623587974540044265836049186988),(728,132506789404712),(729,131957033566249),(730,563012082338537537),(731,1085494519158644788),(732,131957033582633),(733,1148536116775272598),(740,1139543212379906212),(743,9335043396577402855492),(745,51133398310982),(747,1013430876867567812),(749,9408807857626910089256),(751,77380144857960215316136109),(752,1010196855121254340687550840876),(753,631424986754742956026634698902),(754,21104029974474172029588672571012210732),(755,77077544414123640489361580),(758,5172638443557316751253578446143660),(767,906210496653208166023113195598),(769,38085258954455229361668140),(779,8560320698773867495464),(780,631421964366411451708906930366),(781,15053007084392475664460),(786,3542202753600629358668),(787,572017630178107414),(790,1148557008704381150),(793,1751935993403334700),(794,69822948237338),(795,4649007398023202439236),(796,4612194985665198825513),(802,72846303883324159557943441),(804,72846340790326953545629736),(805,70126147164355529032523829),(806,860287595594170409),(815,51130847756321),(816,563012081197359145),(821,7969952787935406202981),(824,752686888506613150203798364169),(825,77380587593332083373277377),(830,314474552710833739215743172652),(833,250083535120276579126809346052),(834,631424986090592553798444965929),(835,35666484901452295575085077),(842,69825498456119),(849,69827377356839),(850,77380661380308377942892584),(856,9076816018191838306482),(857,72846562326921515114274992),(859,309520677154868823049275588645),(864,8389435477),(865,2576175538829759720132764454305838),(867,8892362092100639424552),(868,1148557009375502524),(869,8560320682279046209661),(870,8523265061247782141992),(871,9076883578784056729640),(874,563012082338553902),(878,4686036001306939408446),(879,15301517381),(882,67707778565886061436469312),(884,69826371108926),(885,508962289739964421),(886,279807697290302658488111005712),(887,106115557081140),(888,77379554359468629777588276),(892,1153061708313116862),(893,274853519207739438184538759212),(903,77380144655278989154451496),(905,42540468488702864658251884648648392744),(906,9335137992517187469517),(908,213856219611140),(909,9445872513899807907892),(910,216055242866692),(911,218254266122244),(912,1148557008234356832),(913,213858904293420),(914,222652312633348),(915,2576158207064525409022975051898918),(916,69827377799245),(917,131956429455552),(918,3691421715),(919,3350793),(920,51131653160981),(921,119687788433222472697184272),(922,3186967),(924,3252503),(925,391858251249393671),(926,314470925601283958557255327788),(927,9408924967160810750004),(928,1787975784867209222),(929,1787985681679794180),(930,2361467000100808409132),(932,12953329760),(933,309519165997400627436425879556),(935,3350821),(936,60480052191239),(937,3252519),(938,106115287662644),(940,160631390007456378372722778843848368259078),(941,216057927548972),(942,213861052039244),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(947,455617247499303320002038128727),(949,50583239294995),(951,633901773564576426994089599028),(952,6510329873),(954,9076626847211917049908),(956,9408969986663806828596),(957,72846488526432222370603048),(959,3252549),(960,3318085),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,218259904036963),(970,224307217989731),(971,222108194734179),(972,33854018585813373099032620),(973,74357424422003927749927046),(974,3318111),(975,62129789829217),(976,38387970114798789575049263),(977,70126146939162904421793832),(978,648580475258634272),(979,77380661308229890432180276),(980,68727060734029),(981,8389492833),(982,55529901039657),(983,77378373754336014173110312),(984,1955562061588078952454),(985,123314234084887155396165700),(987,21104030026474000946001032036324163628),(992,68726725288021),(993,7969952775289411379241),(995,77380144857964065217847501),(996,631423777755140872551546732710),(997,255033179546553311831286497284),(998,968389382498730167),(1000,68725651447828),(1001,8389304340),(1002,16913170485),(1003,1148541614803255489),(1004,9408879915220948369448),(1005,968380035039117478),(1006,9445818439364641030196),(1007,4169396558455429054545),(1008,571992890495352854),(1009,8449478081654073696308),(1020,77078245453459833499345056),(1021,563012082606710829),(1022,623989487689483388551901577412),(1023,1787976884513071108),(1024,9408924967160811806772),(1025,11953940565911384195142),(1026,4612217502563153141830),(1027,508960090381574231),(1028,67625804152854),(1029,118210453495860),(1030,247617327813474943094565208134),(1031,77380587633869974691758132),(1032,609133602681357503401523060756),(1033,572025875709927444),(1034,572019280385155113),(1035,314474552378625695109095997484),(1036,9076838533990616522902),(1037,77380661294669605875671081),(1038,34155733477830425617817632),(1040,1139534415010627648),(1041,14610330272516398596172),(1045,1148524020133584948),(1046,633902378470275652669387948084),(1047,563005484932964393),(1048,77380587593332633128894628),(1053,9445881510652964200638),(1055,38387564173826530413649952),(1056,34155475169369098644045873),(1057,4353927053983474966569),(1058,88519075438672),(1064,68727060865060),(1067,4686036006803289358382),(1069,77380144799410672119767247),(1070,9408875428665966125239),(1072,9408979020803177193661),(1074,8892375605649576943782),(1080,959370085729984564),(1082,1040453574210543748),(1083,77077507516135194125549774),(1084,572025880072405054),(1085,309519165702405844644403707944),(1086,563009333223923780),(1087,69825297276990),(1088,56631157776406),(1089,21103522817663573781386730943262277636),(1090,1071984270166614182),(1091,572024230469492798),(1092,1148544913069760644),(1093,1153061708313116883),(1094,3691421716),(1095,70126146975193350708174888),(1096,8523409190731657134287),(1097,35665599322618872151064580),(1098,7932955736791659372584),(1099,562985691106353184),(1100,4686022498755535159343),(1101,8523849820),(1102,8560329707622524969126),(1103,68727060791341),(1104,8892344059559316553780),(1105,33854018585804027250196524),(1106,12953575596),(1107,23295470272969536064506172043311225690608028344375),(1108,9445872508951534936117),(1109,9076811514592278274198),(1110,1148557008100139191),(1111,8449613206687674122437),(1112,990910679572701236),(1113,8855504620655411175476),(1114,29140346839060),(1115,633902378396466153429483135184),(1116,17114325164),(1117,1148519072331514006),(1118,563003285440143392),(1119,1148536114828992690),(1120,101709120978984),(1121,572025880072536158),(1122,311998673001197845845612339246),(1123,76472970819351584565772492),(1124,9445872513898734166068),(1125,101709120962600),(1126,572025880072536126),(1127,1153061707440439407),(1128,292756518317727752),(1129,15436669071),(1130,69827377872958),(1131,387322213545590788),(1132,572019281996062765),(1133,30240126607365),(1134,9445872508951536042172),(1135,1153060608666992819),(1136,69827176415294),(1137,3320765255823988736044),(1138,77380661164111953039622184),(1139,959370087072161844),(1140,9408695262688423854230),(1141,65289853135177458309849141),(1142,1148541612990840974),(1143,9445881510652964102334),(1144,1139543212245393585),(1145,571992890495377449),(1146,9445872508950931939516),(1147,74357424381469331945603206),(1148,125352715100269),(1149,38387933104204405648506956),(1150,572022030372397118),(1151,1040457422299242536),(1152,1139534415481462938),(1153,66498890031626626620629045),(1154,46733808017428),(1155,8449581681490282053765),(1156,572019281996005438),(1157,1031448570488528965),(1158,999917328870719671),(1159,7969952822021810266234),(1160,8389607521),(1161,76473782525630973442826428),(1162,69521425955105634350530710),(1163,571992890495352870),(1164,9408924972111030304974),(1165,2535593388461279037014535565393924),(1166,33854018585810625662386222),(1167,139103322218702),(1168,13221101638),(1169,9445881522749001547998),(1170,9664012297),(1171,65289927034751441219412030),(1172,1135030266232520913),(1173,5192928275964873157226666106740777),(1174,139100905914420),(1175,3691421732),(1176,178676679950412),(1177,57730561705556239435866133),(1178,572010484829143110),(1179,9408965510005369061569),(1180,9335097462319832735908),(1181,55617339886179601522991145),(1182,571992890495377446),(1183,486444291267928132),(1184,314473646016437503046470606892),(1185,1148524020133707828),(1186,9445746394417134674113),(1187,454892702644117542),(1188,572024230267854903),(1189,69827377856604),(1190,30226466282644251840389124),(1191,8449437548705657290792),(1192,68727060832321),(1193,463926291520200745),(1194,1026926273861558336),(1195,563017027187785773),(1196,8855464076159572877366),(1197,572025876515315765),(1198,633898146676441616215547707565),(1199,9445818464106941382829),(1200,77078319244940828349309135),(1201,140204578291884),(1202,68727664943149),(1203,69219305198682468769243342),(1204,97927603583770077453484102),(1205,55531511914578),(1206,42540468488705584999568901700238418012),(1207,72846303856306410151280680),(1208,314474553264213543429564104766),(1209,131956697178180),(1210,1026920776303419446),(1211,4169324483266855952406),(1212,9408668240540568223894),(1213,20937876514619975096159613612529664041),(1214,846777896961876020),(1215,9408979020804720935127),(1216,3959857172),(1217,62128917102600),(1218,14227513365),(1219,62128917102660),(1220,1008859649019609153),(1221,824220858578272297),(1222,4686036006805437079607),(1223,8389361747),(1224,68725651447876),(1225,4686004481606971686959),(1227,76473450461726245939486926),(1228,9076626847213594787892),(1230,1819524076029878304),(1231,9999671349),(1232,53332622876704),(1233,83019436843078),(1234,122606351818844),(1235,1148557009375387855),(1236,4686036009553746206767),(1239,1022420481855488052),(1240,27203708975713964486033428),(1243,4686022498754461556804),(1244,69825498677327),(1245,4989928379746658723766079880241172),(1246,9224480046622218576019),(1247,1148553160883421371),(1248,8389492821),(1249,5704687666),(1250,9076811516241478590614),(1251,4362412049),(1252,9408924967162288283820),(1253,563017029201076269),(1254,968375087236694163),(1255,1013431426824708302),(1256,972895731307806868),(1257,10805059646),(1258,8389607509),(1259,55617339886213690410459230),(1260,631424986976067844014804402256),(1261,4353895502397200211990),(1262,9445818464106941358256),(1264,495452589698629654),(1266,4685981958108189401125),(1267,9408979020803647176756),(1268,8449599695888791535749),(1269,9408924972110560370878),(1270,1148550411231305821),(1271,1148557009375371469),(1272,563017031214538760),(1273,55531041751060),(1274,9408965501208202059959),(1276,9445881522749001416924),(1279,9408979023553701331164),(1280,9076798001593970188423),(1281,9076667383459068690484),(1282,38387490413869084560539692),(1284,9408979020803646873652),(1285,9408924951217289035828),(1286,37783285803521946080124998),(1287,2535581002712586730149090664161284),(1288,1148557009375043636),(1290,68727664943205),(1291,609138438938087785239549386760),(1292,571985728915503451014106456151),(1293,1139532216055480524),(1294,1153027620096901265),(1295,1148557009375387700),(1296,9335137974922451017888),(1297,56631627538470),(1298,77380587498735596114968628),(1299,10134659209),(1300,77077802650515278864507046),(1301,4990022472863264745535177384280102),(1302,1148536114828992564),(1303,563012079385419817),(1304,69827377741886),(1305,9408708773487305965734),(1306,6936804524215376068660),(1307,544758000333941088812128059444),(1309,9445872513900143747260),(1310,56630687973398),(1311,9076843046387410083975),(1312,117107988676660),(1313,572025879736934494),(1314,1112492474402897972),(1318,76473819184913245789143092),(1319,62129655119889),(1320,8523251547150365147188),(1321,5704687637),(1322,531485236082171942),(1325,1148557009375518772),(1326,83023128199221),(1327,69827377618952),(1328,125901665017873),(1329,572019282331623472),(1334,626464157735029017449602064478),(1337,56631157776466),(1338,1148550411634352305),(1339,6494006103054195196039),(1340,14905541222040670117920),(1341,16107307089),(1343,1148541614467588280),(1344,139101174472878),(1345,495452588557656105),(1346,38386973846481628467568681),(1348,463909248687333417),(1349,9445881516150925017260),(1350,314474552969038610054706028588),(1351,1153061708313092311),(1352,4686035973815725793318),(1353,572025328839942191),(1354,9335065932721978261649),(1355,2393579378500845701753099444862980),(1357,110016861775403971802210345),(1358,4685936901221664596009),(1359,4169324478868675223593),(1360,10256777044790457065478),(1362,172882053839338143530159276793478911459369),(1363,55528894382121),(1365,68725986730004),(1366,563012082606710825),(1367,117112150016204),(1368,8892375604548789968948),(1369,1148550411231813822),(1370,62128917086216),(1371,508960090381459488),(1375,37782068160772248602787884),(1377,105007051874326),(1378,106115355779217),(1379,4685981958111746252841),(1380,9408924972111030395086),(1381,30240126935085),(1383,4685981958110337048617),(1384,62126769381408),(1385,53332018855968),(1387,37480722248671019093557292),(1388,47832917008403),(1389,69825498669088),(1390,1148557009375387838),(1391,1153061709319692478),(1393,106115690905654),(1397,4501537032622934777875),(1398,60480052543558),(1399,572019281995890735),(1400,172883050780674343712721709216983989731372),(1401,140204712845505),(1402,1139534415213011077),(1404,463924642386993193),(1409,1148557008704381148),(1414,563012082741321813),(1415,69827377897573),(1416,4648867771589467684908),(1419,8389361723),(1420,9408965508355497582782),(1422,572024230804594735),(1426,37480832969667857997201452),(1427,1148550409084174481),(1429,35665599322622171222974501),(1435,9408979020803647135934),(1438,4685936903971114770473),(1439,118209782145156),(1442,68726255427661),(1443,1004420927289540672),(1445,531481387656945711),(1446,9408974517205159870566),(1447,59380540940324),(1448,531481387455995983),(1450,77379185420048368298098742),(1453,68725651382341),(1458,968378385771675814),(1462,33853944789819433645621292),(1464,1157494381789184064),(1465,463926292661289037),(1467,56631627014151),(1468,990910129817288852),(1469,81920394698793),(1471,68727664844845),(1472,69823350923296),(1474,108312969494662),(1475,68726255132717),(1476,22542538678277),(1477,68725651152941),(1478,631425591586592153365460287678),(1479,990910129816895557),(1488,76170591758970140204089492),(1489,9408979023553701355727),(1491,1085494518219399313),(1493,454893802491289620),(1494,33853944789827131569438764),(1495,463922444504588329),(1499,571992889958408224),(1500,8892375605650314944687),(1501,495452590638030889),(1503,2576143346645639595222488381243436),(1504,74357203047562045128589462),(1505,508960088904769543),(1508,50583642480708),(1509,9408947495606255362220),(1510,9445818439365111021713),(1511,4686004451917540245526),(1513,138553499295951),(1514,9445872508951535780027),(1518,633902378211985201893505482950),(1519,1148557008704381135),(1520,1824027674583752780),(1521,1783495277937418316),(1523,563012082606932016),(1526,132504104681649),(1533,633902378359595187678180262094),(1542,53331616104480),(1544,6510190624),(1545,463906499438460975),(1552,631423777164660361275428798502),(1555,123709890928846),(1556,243207025469734916),(1558,53332622876737),(1565,9445872513900143747292),(1568,68727060865109),(1572,62128917299232),(1574,531486885349703759),(1576,56630687957060),(1579,9335178527112722612397),(1583,62128917299292),(1584,1085497268072390820),(1593,7121298999747664085137),(1595,55531511914516),(1596,563000535318634528),(1597,52232909922324),(1599,34088551882774),(1600,9224480049372071608498),(1601,990910679573217413),(1604,9445881516150320775343),(1607,77077913344508114605703313),(1608,76473450434700800018350225),(1609,9445881521099398504670),(1610,6510092350),(1613,5704704053),(1615,1153061708313141438),(1619,68725651185700),(1621,972894631594926228),(1622,572025878461554743),(1623,9076798002144061571207),(1625,5152341178370962201361577613508743),(1626,9076838537839242788999),(1627,9335137996365948010660),(1629,139105066508434),(1630,114905475432540),(1633,572025879736934462),(1640,69823350890544),(1647,62129789476881),(1648,1135039063399170237),(1650,508967236401635369),(1651,1787976332609732614),(1653,6510092336),(1654,128108541542441),(1655,77380661380308926557970608),(1659,1148518522240155798),(1662,7932955736241568268438),(1664,122601385541654),(1667,51682885648454),(1670,84024698282161779601981458),(1672,2089249138005804045390101610545156),(1673,1144046262788145329),(1676,8523251547150365376678),(1680,38386715538020300621275180),(1684,68725986992196),(1685,71636529450430094686429326),(1690,309521885564075998830773026822),(1691,8523849825),(1692,8560320698774942154901),(1694,16617114660564635238629881849370001412),(1695,563000534513369133),(1696,131957436235919),(1701,62128917061649),(1706,9261373532570748764310),(1707,631423777755100336306609701014),(1709,55529028624425),(1716,131957302001805),(1717,1130524467044843668),(1720,1130507972356915350),(1722,34088551882790),(1726,1139534415213011092),(1727,9445881518899099844731),(1728,972894631594336349),(1734,9408979023553500029150),(1735,77380587593332631719485585),(1738,9224480048822248685746),(1739,77380587570810235804811452),(1742,56628540219439),(1744,60480052543575),(1745,60480052568151),(1747,544757998046229522216110391366),(1751,4649011904371877331020),(1754,47832447107091),(1755,563017029335531597),(1759,8389402641),(1760,17047142519),(1761,14362787959),(1762,110016824881920224040419396),(1764,9408852905719624155286),(1766,62127776063527),(1769,1148555360443572417),(1770,307043285955912527111399260236),(1771,279804977871408416812245041188),(1774,38386900045993434027507756),(1775,123709689569425),(1776,1148557008301703351),(1781,37783101318059662709833774),(1783,30225101070441715888963590),(1784,17531416839961858464342022),(1785,62129789739056),(1788,463926292795285545),(1793,9445800424966601416864),(1798,74357498236005668642668679),(1803,8389304373),(1806,633901773564567414845756317716),(1808,117661570228361),(1809,1148550411634647206),(1811,279805279438555332391464910852),(1812,69827377872990),(1813,9445881521099398504638),(1814,463901001410486280),(1815,463904850171043881),(1816,27204041026120537960800260),(1817,88517196349520),(1819,62129655373872),(1820,119859250946183),(1821,9445881521098123124919),(1824,4827785482278566801817606686490711),(1826,38387748645770867539173426),(1829,47833319546887),(1830,114903528841233),(1838,4685936913316963606569),(1839,10773132750418941878293),(1842,463926292661051433),(1845,68726725238869),(1849,10847144930335655264275),(1850,126457663250599),(1852,34156250045217882449068076),(1854,8523849836),(1856,30829600855720029130375172),(1862,8302034750498370273430),(1865,68726255525973),(1866,3959857188),(1867,572024229798355023),(1869,68725584339012),(1870,68726255476821),(1873,454917444138770437),(1876,572022031244599355),(1879,283753167957860360),(1882,62126769553449),(1883,68726725271643),(1884,8389492795),(1885,490947889351532594),(1889,62126769553453),(1891,62129789599789),(1894,62128917159968),(1895,30829748429675369062522886),(1896,563017031214809165),(1897,6375989316),(1899,68727060832288),(1900,1819524072808636460),(1903,47834259185671),(1904,314455812589494558115252715524),(1905,51131653275669),(1909,572019281996005414),(1911,222852783929048802568687697964),(1914,56630687752199),(1917,50583239294981),(1918,414377900465774601),(1919,6510256181),(1921,62128782958640),(1924,140202833535100),(1926,14499388562457818710020),(1931,55531042127892),(1933,9335083949870810767524),(1936,12819292332),(1937,9335137992517187502225),(1938,8389353557),(1939,69277554573364),(1943,666600918867165236),(1951,9076820505846466666662),(1957,100615448477828),(1958,55528894308372),(1959,55528894341140),(1960,3556933651),(1963,1031444175731146949),(1964,1819484489450373164),(1965,314454301432251563378183651334),(1968,106111328813108),(1972,106115691372716),(1973,74356059178275094828253334),(1974,5172633493308612027649046307143830),(1975,26391030702085),(1976,62129655373895),(1978,125350500278354),(1980,29140078370836),(1982,37782363340203724858834988),(1983,131406002446473),(1984,55531041890345),(1990,1148550411634647238),(1992,1085491219885859022),(1998,9408695262138332397718),(1999,1783487578738401321),(2000,13429788191944442880044),(2001,35737148137504),(2002,243207025671061508),(2006,382836208453361669),(2008,77380144799411771899748512),(2012,72846340961463739788607638),(2013,508966136890007593),(2018,628947897750361596845895303334),(2020,46734747738132),(2028,1153061708514320556),(2038,1040432681274671254),(2048,9408884439714383716527),(2049,29140413947945),(2050,26391030841351),(2052,1841994788790935558),(2061,9224371956933029675195),(2063,1153060608063275196),(2064,1463705617251622956),(2065,680113367083835445),(2066,8523251547150365376551),(2068,139103053717710),(2071,9664471073),(2074,77380144655278989490118816),(2079,131945757745184),(2083,4990067029334507793002576918945812),(2084,1148555358832615535),(2094,60480052510807),(2095,131406605639767),(2097,633902376145341804362129260566),(2099,60480052453427),(2101,633902377325933420680353144854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754684 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc42e84e70fe9 0xc840368499091e 0x39ac22387ee827f 0x1b42838e9d1d36) (w 0x14e429a83df117a 0x1b643fa83b1099a 0x1fa43958321027e 0xc86327841a827f)) (q (w 0x343209fc13f0fcd 0x4fc3f6444784be 0x4fc78487e4827f 0x1b42247ce171936) (w 0x8443e7807b1a56 0x337c4968367022e 0xfcc3f283350666 0xbe42f78d410416))) (q (q (w 0xe2421a806f0652 0x1a2c3fa87010d4e 0x1c43fa407b8fe6 0x123c09f807b0417) (w 0xb04058894e80f7 0x199c4698dc88163 0x1a2c2888f6d0226 0x7e42f98eee8653)) (q (w 0x14ec66f83330b8e 0x106c2a441f98456 0x2f4329864f1826 0xd9e26d87d313aa) (w 0x2c343f780b10fca 0x123c35a87f30fe2 0x1ee3f487e700f6 0xc4c6d7819f04fd)))) (q (q (q (w 0x174c2c681f906d2 0x4082058c017141e 0x105c29d89690b8e 0x27e45d1891e83f3) (w 0xfce64d87e48713 0x269c2ee891f0dad 0xb6c48044178e0a 0x105c30683b50386)) (q (w 0x10d403789a700ce 0x1be50f87f480cf 0x33ba16dc48f00f6 0x5241e383b5083a) (w 0x6a21e3c7050b3e 0x167c55841a98e0a 0x263c4c88f7506ae 0x4fc03d81a909b6))) (q (q (w 0x1b43f582db091e 0x4fe48f89f880f7 0x1a2c28887050711 0x1ee03d87e88353) (w 0xb6e17c88cf03a1 0x2e43a084311045 0xe2612c8f25111a 0x9641c4832102d1)) (q (w 0x8f411883108643 0x1fd2188c34b0422 0x19a403e438995e6 0x1f94161835d01be) (w 0x1ea03ec49900f6 0x1ea419044178712 0x1522190c7ed0fe6 0x30840f480bd02ce))))) (q (q (q (q (w 0x45c18886ef0fa2 0x104c18f85250a72 0x1334162868b0fe6 0x1f43f883210fda) (w 0x8e203ec07b082e 0x1a2c3fa87e510c2 0x149424341678e0e 0x1f43838499063e)) (q (w 0x12d43fa407d80f6 0x1c2407287e48473 0xc8600e87f48623 0x105e35e831f1afd) (w 0xc4464d82c514fd 0x59a188c07b00fa 0x218403341679c2e 0x1ec0b3831080cf))) (q (q (w 0xbac47241679936 0x59c03d824b0e12 0x1f428883111392 0x17bc58c407b80f6) (w 0x8f41188df312c6 0x2ad203ec34b0422 0x1fa200dc01b11b6 0x1c24072407b80f6)) (q (w 0x1fa403d834282cf 0x1b645b884a680f7 0x385c3fa43118c3e 0x123e38b80e48863) (w 0x24b2253ceff1099 0x2cfc15a897d02de 0xb0417889790646 0x6aa25ac68b04ca)))) (q (q (q (w 0x217a0d5c2b103fe 0x40bc3d241ff9c2e 0x19dc33d88288563 0x1b462688ab689cf) (w 0xc8c2f3866f0801 0x22748008563079a 0x10c41e6c17700d2 0x1fba1f9c3f300f6)) (q (w 0xd0c1f984018a8a 0xaf606a82bc87e7 0x1b6441e8b710b35 0x10bc7c845458c3e) (w 0x14446498665116e 0x1fba217c46d0e0a 0x389a081c7f30206 0xed22cdc01b0826))) (q (q (w 0x18143838a8f0a42 0x1b5e62087ee8a43 0x12d43fa472b8fe6 0x34623d2c3f30fca) (w 0xb04411c17703ca 0x1ec3f2886184ca 0x21f23d2c7a507e6 0x16042c185bd06ae)) (q (w 0xed243ec5630292 0x269c37f809b151e 0x70c133828c8137 0x16dc0a486cf1a72) (w 0x12ba46dc5b10ac6 0x1b6479387f30db2 0x12be1f987a50fda 0x40c3d2c06910f9)))))) (q (q (q (q (q (w 0x12bc26683f300f6 0x1ec26d87a48207 0x40c3f644af87e6 0x21f63448bdc8207) (w 0x1814472c09b0fe9 0x1fba4c8c6891203 0x13343d289959d26 0x1ec08183f31322)) (q (w 0xa42081c3430fda 0x160c69c83d11166 0x158c03481490b02 0x277429047a5858a) (w 0x92c38386050b62 0x1444380813e8a43 0x18b6288862c827f 0x264603d81030fea))) (q (q (w 0x1ec1f9801f0fc9 0x21844ac89c09337 0x264403d83f31336 0xbe4065849e90c3) (w 0x19bc0ab829f0546 0xa3c0d782570cd2 0x7640f183730046 0x160c69c83d10bd6)) (q (w 0x158c03481490b02 0x2184395867b00f6 0x1ec288862d1322 0x2c0a0f1c10307e6) (w 0x40c03d8bdf123e 0xdcc25787f486e7 0x12bc620884e895f 0x78c1b987f510a6)))) (q (q (q (w 0x2e8c41641e380da 0x67446d43738e0a 0x11b43448e23078e 0x18f42de89c0833b) (w 0x25841da87050846 0x11b41b987f5033a 0x1a240f186050b62 0x1ee08183f300f6)) (q (w 0x40e3a98e730e3d 0x1aa03dc07b0fd1 0x227421b8045009e 0x5dc344856300d2) (w 0x194439d8ece80d7 0x1fec50a80cf1d72 0x1a438940cf8b7e 0x21f411a895c833b))) (q (q (w 0x1a2428c89bf1516 0x1c1423685b10c0a 0x1dc119820e83c7 0x83e3098173065a) (w 0x1f92119c3d119c1 0x1b4253849910ba 0x355437b42359936 0x206c17c80cb06ee)) (q (w 0xcb63458e2f13b6 0x20e21b9c3831785 0x131c04143c795e6 0x178c1e281131ae2) (w 0xddc342408381be 0x1a2c24584890cce 0xfce05c876a878b 0x276c1b9801b11ad))))) (q (q (q (q (w 0xcac04144a78cf6 0x1fd42888de0895f 0x131e70b82350fca 0x32c1e285510651) (w 0x38bc4ed832d05f2 0x19dc11a8511098e 0x45c041432980f6 0x144475a8ad105f2)) (q (w 0xca403d823510d6 0x20c0b388388107 0x20a2041c329046a 0x20e19480831936) (w 0xd0a0b3c2070309 0xdf41d340838106 0x5a20c2c40700b2 0x19bc24f41698d3a))) (q (q (w 0xcac45f82079176 0x1c84165852501be 0x209403d80830d4e 0x326c77f81ff1dfe) (w 0x7fe10b8df28107 0x1f9c4fa801d0fc9 0x1a9c21a82f91d6a 0x81a041c07b0106)) (q (w 0x81e45f80df0cd2 0x1fcc70b80830fe9 0x1ea041c06d0fd6 0x1b6479383b115a2) (w 0xca62da82358106 0x1f9c3f287551459 0x30821bec0830652 0x1a2c3f88161063e)))) (q (q (q (w 0x1ec3f3837d099a 0xca62928329046a 0xdf674d890b1cd5 0xfa4769890b0c51) (w 0x22240a8837d0a0e 0x11bc36c87a90932 0x20c19485330ac6 0x1fba194c235099a)) (q (w 0x1334194815b82b6 0x8d63f68413046a 0xca610680590329 0x1f9a1bec31f0a4d) (w 0x1b5a1e2c7e51316 0x127e3f287f5003e 0x8d428884af00f5 0x18b424f44af8fca))) (q (q (w 0x127e0418235095e 0x105a257cac50f9d 0xbe4495441789b6 0xd9c3fa8701086a) (w 0xd9e33d87f10fce 0x1a2c36c84171e4d 0xd9c384832f0a22 0x8d424f808300f6)) (q (w 0x105e13386b086cf 0x8a45278a6111f1 0x131e18f86f08453 0xbfc05b80bd0779) (w 0x2c5c1138eb50fa6 0xdf21dec4db113e 0x1f9c38484c7898e 0x1fd411487cf077a))))))) (q (q (q (q (q (q (w 0x18b403d85110d16 0x20c11a8367093e 0x45c56887e68107 0x8d4093807b0106) (w 0x20e1a187f30106 0x123a093cf6f1df5 0x20c3f442358d6a 0x12602481668107)) (q (w 0x38dc35f83bb08f5 0x171c328869b1f76 0x65a0b3c22712ca 0xa6c3ff80138026) (w 0x38e07187f486cf 0x207a1ddcceb0fd9 0xc4603687eb0622 0x1f521dec6d91e4d))) (q (q (w 0x2dc41de8b5515e6 0x1b6403683bb0fd6 0x385c1ddc0830c3e 0x123e1ab8578877b) (w 0x141c0cb83a1097d 0x14d418683df03e2 0x2429c8c79117a 0x1ec36c8b170fca)) (q (w 0xeec1de846f099a 0x2419c43a18686 0xe861de83a1104a 0x1c1c40089a50fb9) (w 0x1f943f383df8106 0x13341d083bd093f 0x21b21d0c7ed0776 0xf045b643bb95ba)))) (q (q (q (w 0x10143e08d292006 0xa1c35f43bd84b2 0x20f2143c4cd1a52 0x1b645b88adf0712) (w 0x187c03687eb0783 0x101667582f90106 0x3eb4293c03511ad 0x834153819707e6)) (q (w 0x9640b483f32006 0x12ca29ac4cd1f5a 0x1eec391874f08ae 0x263c329869d0f6a) (w 0x19ec26686bd050e 0x15ac2598b1088af 0x34a435f86530d3a 0x12ce33d84cd0d7a))) (q (q (w 0x98613080990545 0x115e29a84b308ad 0xc2c3b980b70e39 0x1afc0e7819302be) (w 0x6e426681270fa2 0x1b642378457036e 0xe8403d80830c3e 0x57e1a1840519d6)) (q (w 0x1af435d84d716d9 0x57e0af87ec8617 0xe8617c84350fe9 0x20c3f387d50e7d) (w 0x1a5c4ea44058a22 0x1fac288868b0dee 0x115e041870500da 0x1b43f584350fea))))) (q (q (q (q (w 0xccc0afc2f902be 0x20c30f83c0886b 0x12ce21a87e68783 0x133470b83df0fc9) (w 0x10d41e084b30fda 0xddc0658d5687bf 0x210c544829d0bde 0x1be229ac68b02c2)) (q (w 0x154659b8535169a 0x187c36c8b710a4a 0x15e633d807b0106 0x35d40b483f30419) (w 0x1a5c35e420d899a 0x13343f889eb171a 0x187c36c85350dca 0x1ad433d807b0106))) (q (q (w 0x57c1ef84350af2 0xc4404143df8a4a 0x207a188c6d915c6 0xccc36c8ae30656) (w 0x1932195c3df02be 0x217a1f9ce2300a2 0x21b2122c2450dfe 0xf1e03d8e2f078e)) (q (w 0x181449185990a89 0x1b645b8868b078e 0x210a1e3c0830c3e 0x1fd441c897f0bde) (w 0x19ec03d86d91ec2 0x20c1e389010106 0x3bf21e3c5250d16 0x38b40b08a890b16)))) (q (q (q (w 0xc7c41c4545899a 0x1c1c4458bc08af3 0x3c3439b458b8d16 0x26432c8d0d053e) (w 0x162c4aa845908a6 0x15142bc860507e6 0xa4c345806d0106 0x57c1e384cd024e)) (q (w 0x1516065807b0cf6 0x224c2a2831f168d 0x1b641e384cd024e 0x19ec03d83df02be) (w 0x1fac3f684350656 0xc441e0412780da 0xcae03687eb0623 0x4b419584cd194d))) (q (q (w 0x133424f43c180f6 0x1fb419583c107bf 0x1faa1e0c127086a 0x400a1e3c06d078e) (w 0x2e343f8449f84b2 0x1ad404187eb1392 0x22e43f585250a8b 0x194c34b829f02c2)) (q (w 0x57c1e384cd0d7a 0x1b421a8127038a 0x1fb41e0867b00f6 0x101403387e6824f) (w 0x20c033c06d0fd6 0x15421e0c127086a 0x1b43f5851108ae 0x20c382807b0cf6)))))) (q (q (q (q (q (w 0xf1c18f84b2878f 0x49e0af81270782 0x57e1688db716d9 0x2c5c39187b5050d) (w 0x3bfc0374287899a 0xb46041807b048a 0x86c1098e93050d 0x1ec16887ed050f)) (q (w 0xb4609380830c3e 0xc443f68e1707bd 0x13cc50442d185a2 0x1fd40418eff185a) (w 0x1b416887ea8623 0x26c306892c85a3 0x326c3fa868b0d92 0x1494196409b8106))) (q (q (w 0xeec4998baa8783 0x19ec04183c110c6 0x219a1ddc07b00da 0x20c1dd86ff1ab6) (w 0x20c04d806f00f6 0xef2037c2d10686 0x3eb40b4820d03da 0x49a04dc4cd1716)) (q (w 0x1ec041861f050e 0x196412f815e83db 0x5a4588415f8ca6 0x5846ce815f053e) (w 0x57e33d84cd1716 0x157c7518a9712d5 0x7b43f8816102be 0x20c30f86d9099a)))) (q (q (q (w 0x1b403d867b024e 0x1be168806f0fda 0x18143448eff11c9 0x134a0afc08300de) (w 0xcac122815f0622 0x296a0b4c08300f6 0x1fd41f984ad1ab6 0x1624041815f01c6)) (q (w 0x5a4149806d00de 0x1aca071c7ed00f6 0x146c29983b50806 0x385c071415f89e6) (w 0x187c03d828707be 0x5a607181270106 0x16f42a286970d71 0xfcc2db827102be))) (q (q (w 0x162410885ad0336 0xa4c266806f0c0a 0x38c0b4809b0fd6 0x20c30f807b024e) (w 0x1fb4071899500da 0x1bc0d4808280df 0x60a04dc20b0fea 0x6f4382860508da)) (q (w 0x2c5c34b830a81c7 0x187c0f286f709b6 0x1444345821b0426 0x49c382809b0fca) (w 0x57e03d806f0106 0x57e0af86c10135 0xbec1bd8f7d1841 0x584495881b05f2))))) (q (q (q (q (w 0x1a2c10d82130fe2 0x20c382867b0a22 0x49c03d815f0136 0x136c4b6416980de) (w 0x16ac1c683b50846 0x1be43328963040a 0x18142368c9301c6 0x20c382821102d2)) (q (w 0x144434581270136 0xd0c0af829300de 0x20c037806702bf 0x24ac17c845680cf) (w 0x20c3f5809b0e0a 0x19ec03d806f00da 0x1ec2bc845680f7 0x19c037815f0136))) (q (q (w 0xc6407189c880cf 0x1c1428886050df2 0x1fac09382110fce 0x1bc036808302be) (w 0x327a033c7e900ce 0x1814383806f863e 0x26e4cf8caa80f7 0x121c24580cb1585)) (q (w 0x38e03384410d16 0x312429c88a70669 0xec420986a70d6a 0x1fc43f984e70d16) (w 0x25443fa41278fca 0x200a093c7f3024e 0x49c3f6415f8f02 0x3b344d841278fce)))) (q (q (q (w 0x1eca0b4c7f30166 0x27a402f87ef0e5e 0xe0c2488b3f001e 0xd5c55a83a306ee) (w 0x1274220816916f2 0x104c29c84bd1892 0x31c1e4405f8fe6 0x30341ab80df16f2)) (q (w 0x14e425e805f07b6 0x352c20987f10d16 0x17e25a80670fe6 0x1a9c02f81170ff1) (w 0x39409387170a4a 0x17e3f387ed024e 0x27bc4d38a1b13fd 0x23c3fa40e58d16))) (q (q (w 0x17c1d8806701ca 0x1242093c7e70fda 0x7da0b4ce75009a 0x31fc17c8b190d2e) (w 0x32c24984410fca 0x1a2c0b683f9049e 0xfe46c687f500ce 0x60e345806702da)) (q (w 0x7941288d810d79 0x60c59f87f10fea 0xddc249824f0882 0x19c0b683f91b1a) (w 0x124c22088770d16 0x28341d1418380ce 0x1fd427387f30fe2 0x27441ab8467097a)))))))) (q (q (q (q (q (q (q (w 0x124c22084b91482 0xb042a141ed80ce 0x7b4102cb3f04ca 0xddc6c681831482) (w 0x21dc25c816d07f2 0x1a2c02f824f0926 0xe2402fc0670882 0x135471981128307)) (q (w 0x104c4698397009e 0x283c25e8b78809f 0x223449783710166 0x340b288c50fde) (w 0x7b606b82a718fe 0x13c2dd80cb01ba 0x1fc412c801b063e 0x1b643f287f30fda))) (q (q (w 0x60c02f832f00ce 0xddc1288910809f 0x7b2105c31f0d16 0x280410585bb0196) (w 0x1fcc3f687f10036 0x60c02787e504b2 0x19c220868b0db2 0x1f92027c05f065e)) (q (w 0x13c249870901c6 0x2432027c05f00ce 0x17c2ed8441072e 0x1ff2071c067009e) (w 0xd5c33482b705ca 0xddc1fc89871632 0xecc1d784410d16 0x11043f680e3121a)))) (q (q (q (w 0x22b43f982c30632 0x38e033804f00be 0xc640718709067d 0x17c3458067009e) (w 0x8c418f85ae809f 0x1140d940e3847a 0x6ca022c3971cea 0x11424881690082)) (q (w 0x52442887ee808b 0x5a6134828d0256 0x18c18f808b0df9 0x2fec6df83470f9e) (w 0x340a385530522 0x38c0228a4102d2 0x3d8403384410d16 0x1fb420982c50db2))) (q (q (w 0x94c22540458fe6 0x6cc10882491be6 0x124402680470082 0x19c220868b071e) (w 0x13540ad4041858a 0x5a40068bd313d2 0x1fb402280411482 0x1fcc16283eb00ce)) (q (w 0x1b6402f804f1ec2 0x10438482e28083 0x19c02f804f058a 0x29045c789868083) (w 0x1e24298404586ee 0xd5c1d88c0d0716 0x11bc44680b316f2 0x2622023c7ed0826))))) (q (q (q (q (w 0x1f9c2098047097a 0x16243f687f30fca 0x23a027c04100ce 0x18e3f3805f823a) (w 0x1c0c157408b8fda 0xb405684ba811f 0x1fbc03485631902 0x21d2071c5bd0b7e)) (q (w 0x23fc2b1857f08ba 0x16fc07187ef00d2 0x110434589d90b7a 0x2de2071c0670826) (w 0x56e0348f570c96 0x1da46248671074d 0x180c3ad83e91ee2 0x2f9c75c862903ea))) (q (q (w 0x56a0b4c4130b7e 0x1fbc034802d07aa 0x1ab44b283b502d2 0x1b6407186650d2e) (w 0x23c3fa832f0b12 0x38e3f980670082 0xa9c17c81570f91 0xe3424880cb18fe)) (q (w 0x19c220868b0c22 0x13c3f280e302d3 0x3202027c7ed0082 0x56c35684bb015a) (w 0x158c03384410d16 0x38e345813e815b 0x309c05688eb0fdd 0x224407187f50fe6)))) (q (q (q (w 0x13c02084410926 0x3b4a027c7e500ce 0x33dc28382571d76 0x18642f7862901be) (w 0x14e464a849d05f2 0x1fbc1d88ecd1892 0x5dc36c87f5079a 0x1043f9841308de)) (q (w 0x8d402787e70fda 0xb0c10340ad809e 0x13c02080ad0632 0x13e033804f05ea) (w 0x3b341ab849d0c6d 0xec45bc8c490a72 0x1f9c2098cb51482 0x11bc81487ed0fe6))) (q (q (w 0x104220868b0db2 0x1fb2056c067009e 0x1f9c05687f500be 0x29040a1828e815b) (w 0x168450088b9125a 0x16ac33286f30e2e 0xa8414e825702ae 0x186424882f90196)) (q (w 0x19ec0568611071a 0x104220868b0fca 0x1f2056c067009e 0x45c18f820f0dde) (w 0xb1426a82b10a72 0x1b647b087f30826 0x2b43f68041009e 0x34062820480fb)))))) (q (q (q (q (q (w 0xb0407089cd064a 0x22442cb40ad82ee 0x38e22084930972 0x1f209fc1791c19) (w 0x10402780ad01c6 0x38e408a404180ce 0x13e46982e5072e 0x1bdc34b89110711)) (q (w 0x1043458707063e 0x1fd203ec1270fda 0x18c03380ad81ca 0x1fb403e80410a42) (w 0x6e45d68eb880fb 0x396082833e81c7 0x8dc07285b1085d 0x10403e8705049e))) (q (q (w 0x1ec2020c0670d16 0xdcc2098261153e 0x1fcc3f884a702c2 0x139c23787e5093e) (w 0x1f9a03ec7ed0082 0x5a48148589008e 0x1f943fa806700fa 0x11c04787f4808f)) (q (w 0x11e3f9807d00ce 0x2d43b181850e49 0x2aac3d58b170aea 0x6c2098a9f09aa) (w 0x1f940238041093e 0x3392023c7ed0fe6 0x1f9c35384132092 0x1f602380410fea)))) (q (q (q (w 0x11c03e88ad0fe9 0x141a03ec7ed0fe6 0x171434d81911e06 0x1eac35e8ca70a66) (w 0x24341bb898309aa 0x11bc22086d90826 0x11c03e804100ce 0xe92023c7ed0fe6)) (q (w 0x2b4023407d8efa 0x1a5c488408f80ce 0x1c1c19687f1126e 0x1f9433d805f0fce) (w 0x39604780470082 0x2432047c063011d 0x1a2c5e581bf009e 0x27ac2438e3b0d5a))) (q (q (w 0x1c1c18c86f90c16 0x19c0238441011e 0x2b42023c7ed01ca 0x1b643f98f270762) (w 0x19c0568041008e 0x14d2047c063009f 0x135458b8b11063e 0x19ec19786d90ac2)) (q (w 0x2b620980410cc2 0xf5c04a82110485 0x260c278892900aa 0x43c1bb80770962) (w 0x104c34584910226 0x25dc5884095863e 0x35c006800f1236 0x254022400f8196))))) (q (q (q (q (w 0x2c5c65a800f0922 0x1fc476b811709aa 0x8a43e78661015a 0x1f943f9867b0826) (w 0x19c220868b0db2 0xcbc020804f0d6a 0x1f3a007c047011e 0xbac18f8bcd1b7e)) (q (w 0x1a2c04787071796 0x3e007804f008e 0x11c007880b011d 0x11626a8b16801f) (w 0x31fa007c00f0fd9 0x93c06587e50742 0x1f2023c067001e 0x24bc3198131031a))) (q (q (w 0x124c3f3844d0f86 0x127c345816d06ee 0x11c3f28c7f054e 0x3c033824f0196) (w 0x25141da40478082 0x1c2419f883b11de 0x1f9463f82f9008e 0x93c06584930d16)) (q (w 0x1fc2023c067001e 0x93c06587e508fe 0x32ac1da889106ee 0x11c520846709c2) (w 0x124c345816d0972 0x10400780670882 0x1494007806705ea 0x1067ab8b78801f)))) (q (q (q (w 0x1fa2023cbe11891 0x3c3fb404f899e 0x2b4c29680be80fb 0xed2047c7e91342) (w 0x7d437440958842 0x3b0c76740ad860e 0x221c04f859a817f 0xec18086a10c6a)) (q (w 0x27e12c87e1127a 0x2042072c16f1501 0x14ac06f849914a6 0x14bc3f2869309e6) (w 0x28843f94105811e 0x14cc20984310fce 0x47446087e5099e 0x326c082808f022e))) (q (q (w 0x104c567408f8fd2 0x33940e98eb4820b 0x19d4536879e822b 0xdec3278aec824f) (w 0x6520adce970bf6 0x7fa0b1c05902c6 0xdac4db41698bf2 0x1ee40988bad0f02)) (q (w 0x3ae454d8e95154e 0x134434c81b904b6 0x31c47b416d8982 0x1a42c040c794ba) (w 0x64629188ae8307 0x6ce1809023124d 0x1c5407e885b0769 0x240c23340fd8e16))))))) (q (q (q (q (q (q (w 0x74e6a086f8837f 0x32d40f6c8ff0019 0x32d20ffc4410d1e 0x143c4b342058d1e) (w 0x344c44742078a12 0x27342d1838d001a 0x158c0bb85a70552 0x140a105c0690d26)) (q (w 0x136c3f4420d86f6 0x7cc6e681fa841f 0x35c24841f3860e 0xacc072834c83f7) (w 0xb0c06f831701cb 0x39616180e48463 0x2434337804919f9 0x81c07e404991a6))) (q (q (w 0x44a07ec49309d2 0x2ec00240498092 0x122002c259016a 0x7ac0cb404981be) (w 0x241c006415d82ba 0x143c4e7820683d7 0x6b40c381b4846b 0x6f430a8394830f)) (q (w 0x1a440bb8fc50b46 0x1aa0dec56300d2 0x158c0c1406b8586 0x168a121c5bd0307) (w 0x9162b1817700d2 0x5dc2d88f3f0b4d 0x3ee2127c6910586 0x12f4647425382ee)))) (q (q (q (w 0x25a42f9893084d3 0x40d2143c6310c5e 0xabe0748399114a 0x17aa168c3770929) (w 0x8f60da8581047a 0x73656b82170399 0x74a171c6510d75 0x32c4768519063e)) (q (w 0x17c40e88cc283a7 0x30ec3328cb683a3 0x182c4af832285cb 0x24842c342eb9566) (w 0x9040a285d90806 0x41ac2d2414586fe 0xc4624789048483 0xe40e380971bdd))) (q (q (w 0x2ad44c3863103fe 0x16041ab85bd0322 0x104c03485630b06 0x1fcc3f887ed0fde) (w 0x24bc0958259092e 0xf64814846683ff 0x1fbc3fa80690ac6 0x7fc3f584410fe2)) (q (w 0x7fe12c82770166 0x1fbc121c2431cf9 0x4ac18cc7f10fee 0x7fe0ff8323925e) (w 0x11340ff83190735 0xa9a0ffc92f0256 0x261c01c859b0a4e 0x1db201cc0b5156a))))) (q (q (q (q (w 0x106462f822d17c2 0x1e7c31884bd0bf2 0xd5c1ad856b08d6 0x104c05980170072) (w 0xe6c3f584410272 0x1fb43fb81ff161e 0x96449782770fe6 0x30440234039889a)) (q (w 0x9640fa81f2808f 0x3bfc3f441f38cf6 0xe601c87ed03ff 0x24f40f98327017d) (w 0x1fdc2098301013e 0xe601c87f30fda 0x27e0fa8d9d1be5 0xe443af872d0e3d))) (q (q (w 0x17c404f8ec70ea2 0x1fb43fb84130036 0x1b8a00dc0390fe6 0x82a01cc5f709fa) (w 0xe2a04fc1bd0586 0x20fc27e8789077e 0x55c02b810c817f 0x37c4eb82b309e6)) (q (w 0x15e2f8831706ba 0x1b3450c80df0fd5 0x1fb446087e7062e 0x6c3f281770fee) (w 0x14e427d80be821b 0x4742098c49133a 0x1fb43f987f1021a 0x15c3f340bf8fee)))) (q (q (q (w 0x11a02bc7e51182 0x15c7548763023a 0x17c457787eb1d8e 0x104c33a80bf0ae2) (w 0x6c3f987ed0fee 0xbbc45284ca8037 0x32ea023ca1d05ce 0xd5c62b8b79014a)) (q (w 0x226202bca810386 0x1f92052c2171d5e 0x32c5e740bf911a 0xddc3c38491010a) (w 0x2de41ab89870716 0x19d422080bf0166 0x1fc413c87eb0d1e 0x12f427e84f709e6))) (q (q (w 0x96462484130a72 0x2cc7a840858fca 0x16c5f18b790e3e 0xe9c2c6835700b2) (w 0x2144868377130e 0x312429c84f3097a 0x1fac0ff84410826 0x2802042c7f504f2)) (q (w 0x3914193410d8a46 0x1d947ad878f0f2a 0x18d409684f70ec6 0x3b46ad892f18be) (w 0x5a433a80f5016a 0x7fc22680bf04b2 0x1f9404287f504f2 0x261c8148056837b)))))) (q (q (q (q (q (w 0xddc1c6807705c2 0x1a3c2488113021e 0x3c6a02bc5630882 0x317c1da865f0256) (w 0x15c279851d0a46 0x1fba02bc1170ac6 0x1f9c18b80571e9a 0x7fc3f98331205e)) (q (w 0x6c3f687f501be 0x1eb48148b8e80ef 0x15c24887ef071a 0x1f9c62f831709e6) (w 0x1fcc19880f5205e 0x37c0ff84410d1e 0x1fb43fa80770166 0x1fac04281bd0036))) (q (q (w 0x1fb43fb87f504f2 0x34dc3f887f30036 0x223202bc7ed0fee 0x1f940b084a704c2) (w 0x197a03bc5710cea 0x3bac62f85370316 0x104c091804909e6 0x15c43f58df30b12)) (q (w 0x17c419e8077062e 0x1fdc02b81050fce 0x6e3f9801b0fda 0x461c580110f15) (w 0x220202bc43b1b5d 0x28a203bc37f20c6 0x18a42f7840f090a 0x1b343f7866d0b7e)))) (q (q (q (w 0x23040bb806b0fb2 0x104c18f83dd0fca 0x11341cd87ed0fe6 0x6c00787eb0106) (w 0x1fb402f87e70fe2 0x1fac041844d0736 0xb3a035c01b001e 0x135436a8697042e)) (q (w 0x130440340859222 0x44e1bc8802821f 0x1a243f3831f0109 0x1fac209839b0fe2) (w 0x1ac02f844d001e 0x11341cd87ed0fe6 0x6c00787eb0106 0xe145c3848080d7))) (q (q (w 0xa1c4a6877f1696 0xe9c00a87910f1a 0x63c1b48df0802b 0x2e2c04385950076) (w 0x18c432788090bea 0x1b442a08b170c52 0xe9c00a84d10b8a 0x1ac1e5837f18a2)) (q (w 0x104c33c839b021e 0x11343f987ed0fd6 0x5600d8083001e 0x7cc056869f0fbd) (w 0x14a4419401b8f42 0x1ae0e688e28077 0x101c20688fb1211 0x19dc5778a930f42))))) (q (q (q (q (w 0x22d44f2827a8107 0x21e4108848810b 0x25241fe869f0419 0x164a056c5f10602) (w 0x215201fc591007e 0x12a423d403b8076 0x1c24037418b8876 0x179c11f87a280df)) (q (w 0x388400580250886 0x125421b90010c22 0x158c47f8069048a 0x32005c1770d12) (w 0x1e6446a4025840a 0x3e20c7c7451462 0x141446a41818302 0xb5c4098a0511c6))) (q (q (w 0xdfc33b81410aee 0xc8411c41bd9302 0x1f9404f80a6839b 0x124c22081f6813f) (w 0x73436c832283e7 0x540e68b0f002a 0x1fcc36c809f0fe6 0x27e00a81cd0fe2)) (q (w 0x23bc34485190339 0x16fc2ce86ba833b 0x1c2418f819d0fde 0x73404f87f70d12) (w 0x27e3f887f3002a 0xcd200dc6750035 0x3b3c31a888d01da 0xc0476183270036)))) (q (q (q (w 0xed200dc259122e 0x116c49c8fc50c2a 0x1a3c2b18069048a 0x9ec12b812b02ee) (w 0x1fc43fa800f04ee 0x5417a87e90802 0x6c3f282f5130a 0x27c3f380150a56)) (q (w 0x1fac00787f70fe6 0x1fa452983108037 0x1f943f7806905ea 0x1fdc00d83e7161e) (w 0x1fc400a87eb001e 0x6e3f9809f0fce 0x1fbc2e282d10559 0x3dc17e89650fca))) (q (q (w 0x1a641f38b0f1cfa 0x19e43f987f10096 0x1f9c00d82790fea 0xc69e419d813e) (w 0xf4475c85eb038a 0x1a40c185830b7a 0x5c06787ef0ac6 0x223449780810256)) (q (w 0x1fd43f887f304b2 0x60c3f7400384f2 0x9ec2de85bf0256 0x337c3e740818856) (w 0x1fcc122800b0bde 0x101c420400b8d12 0x14a067c6290c56 0x1a5c34d80cf0bde))))))))) (q (q (q (q (q (q (q (q (w 0x2854335835b1d72 0x2c3f789730b7e 0x1f940f280810166 0x6743fb86890006) (w 0x9e403687f50fd2 0x27c3f3801b08de 0xe3f980150fe2 0x1d8c484879d0159)) (q (w 0x96460983010446 0x7343f38ea90a56 0x1fdc2f88677002a 0xc3f987eb001e) (w 0x2bd459f848c8017 0x1e8401f401b8d26 0x17c433b86530cae 0x3aa4295808504ee))) (q (q (w 0x17c433b81cd0fce 0x294c3f9800f0fee 0x2c3f2801b0fd2 0x1fac00a87f50fde) (w 0x2dcc3f4400b8006 0x124c328869f0f1a 0x304c0d989490ec6 0x23642f88ea904b2)) (q (w 0x14e33b800f0fee 0x31340298083007d 0x3aa400588d90abe 0x5429581cd0fce) (w 0x3c3fb85f10cee 0x2e00187f30fd6 0x3c3fb869903e5 0x1fa43a0888c807f)))) (q (q (q (w 0xe443a8875f007e 0x259400a825909d6 0x3c3fb85f10d32 0x1f5201fc7f30fd6) (w 0x1ad401f87e505ea 0xc3f580150016 0x1f9446087668017 0xdfc33b81d10122)) (q (w 0xc3f9806d0736 0x74c03b40538016 0x162400a8709063e 0x304c058892e8103) (w 0x3bd404087e7111a 0xdfc00a852b04b2 0xc3f9806d0736 0x20602987f70016))) (q (q (w 0x260413b8e7920cd 0x6401a8fa4810b 0x17cc76983a713c2 0xd61bf8daf080e) (w 0xd482e86211b4d 0x174c04280b3006b 0x1aec2a086bd097a 0x1a3428c825112ca)) (q (w 0x14ac04087e503ca 0x1fa41bf8677002a 0xc3f9806d0736 0xe02987f70016) (w 0x309c44680b308cd 0x124c3f884411122 0x3c66887f68017 0x540e687e7044e))))) (q (q (q (q (w 0xa029c7f30006 0x261406f868f208e 0x1f9c17a80030596 0x73402987e5002a) (w 0x2afa029c7f1002a 0x10cc1828725030a 0x3eb444680b90d0e 0x3cc00587e90f52)) (q (w 0x1a644b28675002a 0x1fac029800f0fee 0x79a005c7f30006 0x1fbc61382071906) (w 0x124c22087c31122 0x2c3f287d50d1e 0x543f580530d6a 0x126a005c7f10006))) (q (q (w 0x10f40668053834e 0x24bc2e2813108a2 0x1a6412c86791cfa 0xd4a040c3ed155a) (w 0x1c2411486af095e 0x1fdc344831f1ba6 0x1fcc3f281890102 0x1fd400a87f10006)) (q (w 0x205a040c00b04f2 0xc6c4f880a51bba 0x21634c89650cf2 0x9fc7d2843d00a5) (w 0x158c2c283571c96 0x4c42de85c50fde 0x3ae458b8aad0256 0x21412d89811d2a)))) (q (q (q (w 0xc3f983ed0d32 0x9e43fa86790fe2 0x204149832f0016 0x14e00a852b0e92) (w 0x18446ef8c270fad 0x14c3fb806f02f6 0x1d2404082290f9e 0x1fc400187f30a56)) (q (w 0x1b43f482790fea 0x215a029c0150016 0x2061f6830305fa 0x223417d82ff02fd) (w 0x4ac0d04085925e 0x26ec13d85bd01aa 0x15c23c40918856 0x40141cf8fa508fa))) (q (q (w 0x101c20681f1032e 0x28bc33c8115061a 0x15e1138f6f1d6a 0x24402b80f5162d) (w 0x1a2404287e50302 0x1fbc2b180810fee 0x22475a8aad05f2 0x14ac02987e70596)) (q (w 0x1fd43f880030fe6 0x2c03687e904f2 0x399429f400b802a 0x37c17a893b0fd2) (w 0x298c165852b0106 0x3aa454e87e5044e 0x17c4672840d0cee 0x2c3f5800f0fee)))))) (q (q (q (q (q (w 0xc00a81cd0fce 0x1b41cd40538fe6 0x122029c05300af 0x8a427987cf024a) (w 0x1f943fb81e51486 0x543f5803f001e 0x2c2c480030fe6 0x34d4539403f80a6)) (q (w 0x36d42f9864f0caa 0x8040b0817115f2 0x19dc2c4800304b2 0xfc1bf87f300a6) (w 0x26400040498016 0x330c73e89e10a0a 0xfb42bb81bd0be2 0x61bf806d0cee))) (q (q (w 0x2cc25e85d30069 0x150416686bd0d76 0x14ac28c825112ca 0x1fa41bf8677002a) (w 0x1fdc34681e500da 0x2c029803f0002 0x1243f287f30006 0x139404a8d8e8003)) (q (w 0x48c5e682af114a 0x5cc32240038e1a 0xc0238a810676 0x16c4125870d084e) (w 0xaa433680d08017 0xb0c32481ad0346 0x560bb85b10496 0xb6201ac1d70769)))) (q (q (q (w 0x39f201fc70b0192 0x2f8c2ff40498b9a 0x3a540c740538f7e 0x21638883b88103) (w 0x392044c59f1061 0x2bd406340919ed2 0x91c3c640958926 0x2666088adb17c2)) (q (w 0x2e04c800b205d 0xed204fc0010ec6 0x13b4272815710ca 0x7a41838399053e) (w 0x1f9c00a80be814b 0x2c63f887eb0002 0x2fe09585c90fe9 0x1d8a063c11d0131))) (q (q (w 0xce40638653163a 0x1fdc33a811d04ee 0xfc1f840c9801e 0xfe00082f50fd2) (w 0x260401f80c90fd9 0x32612b8b64807f 0x1fd2068c1e504ee 0x1f940bb80d1007e)) (q (w 0x1fac05887f1111a 0x204c05f87ee807f 0xfc0008f4f04f6 0x1fac00787f70fe2) (w 0xb42728398807f 0x158c2ea86cf0163 0x2fe34785b10336 0x1fc2068d02f0131))))) (q (q (q (q (w 0x2c3ab409f813e 0xc1414f832702d6 0x1fb40ff80a5013e 0x9642d887f5039a) (w 0x3c3fb86750fca 0x34dc00087f1002a 0x1fac3f3800f0fee 0x1c443a482368017)) (q (w 0x1f9c005809f8fda 0xfc4c280010fd6 0x1c3405f86728017 0x1fbc09c892e814b) (w 0x1fdc25087f5014a 0x400a87e5001e 0x1fac3f887e70016 0x5606382188017))) (q (q (w 0x1fdc6be80a58fda 0xfc05987eb001e 0x2fe01f89850016 0x38a4227809d087d) (w 0x221413a85ef0d6e 0x5dc5b68b6504ae 0xbf43f283c30376 0x1aec07b889b05f2)) (q (w 0x1fd434c804b07ce 0x1fc42d8861f017e 0x1fdc33a803f0002 0xfe00587eb001e) (w 0x94a04ecacb19a1 0x2743f285b101be 0x1fc4000803f038a 0x2c3f5800f0fee)))) (q (q (q (w 0x38a423883a28017 0x17bc20186b70ad6 0x60c31f86470fde 0x24bc73e812b0b7a) (w 0x43f885b11136 0x2c13c87f50cf2 0xf743f6871104b2 0x412582790fea)) (q (w 0x3dfc442403f8016 0xc5c4b78d19049e 0x16c43f288c102ee 0x1f9a05fc7e70496) (w 0x1fc423780bf007e 0x1fb201fc00b0002 0x1a942018e03108a 0x151c18f863f0bda))) (q (q (w 0x16c430282df0e0e 0x1f9c12582790fea 0x2c00087f108de 0x2fc01f87f6817f) (w 0x19e46ee82a4807f 0x3540f640bf8d32 0x12412987ef01b6 0x1b43f480bf038a)) (q (w 0x3dc3f282fd0786 0xf9c025889b1cfa 0x43f885b10c3e 0x19e401f82790fea) (w 0x78c3f6404b8016 0x1fd43f8800100c6 0x2c01f832f04f2 0x24ba005c04b0fee))))))) (q (q (q (q (q (q (w 0x17bc3a883911106 0x175405a80bb0c7e 0x2c00087ef0b3e 0x1201fc2590fee) (w 0x1fdc05a80bb1dc2 0x157c20d87eb001e 0x964275888d007e 0x1fd4386824b0cee)) (q (w 0x1fdc3f3800b0002 0x1f92002c7eb001e 0x1fd438680050462 0x43f3824b0fd6) (w 0x3c69b87f6800b 0x2025c7eb007f 0x17ec2f04063810a 0xe0c3a88b7705ae))) (q (q (w 0x2e406087410f96 0x1d7c3b280630fd2 0x1fdc25580010c3e 0x3c431a4063801e) (w 0x1fb44468063162e 0x1fac00787f70096 0x12e00580050fce 0x216c1da861d06e9)) (q (w 0x124c3cd84bd0b7a 0x1fa417b889b1cfa 0x1fb43888431069a 0x1fdc0058589007e) (w 0x1ad4000824b001e 0xc5c46088950d26 0x1402587e70fca 0x1a543fb40058fd6)))) (q (q (q (w 0x143f5800f007f 0x124c04d88c68097 0x1fb2031c44101fa 0x1fac00080630096) (w 0x12c4e187e88097 0x2943fb404b84b2 0x2546be4063801e 0x2c2c48063012b)) (q (w 0x1b7a031c6930fea 0x26e00080ff1152 0x1fa404787ed0e16 0x12c3f28063011f) (w 0x143f580010fea 0x238c2978b808097 0x1a6474b84c1177e 0x29617a87ec80c7))) (q (q (w 0xd7c0848b5104e5 0x3c944a08af10abe 0x1f9403180a50fd2 0x226c35d83c312b6) (w 0x1402589a90d32 0x2c33b80010c3e 0x163f5800f0fee 0x18fc540860f1435)) (q (w 0x1754044836d05ca 0x4ac09c87ef0b3e 0x12e000870d0496 0x24bc3f280df0121) (w 0x1c343f681ff0096 0x7143f587f5039a 0x43f3824b000a 0x3641368f6a8097))))) (q (q (q (q (w 0x157c2b740898d26 0x6d401186ca8123 0x2443f7859f0296 0xc5c44a8089001a) (w 0x12c25087e51182 0x2c00087e70496 0x7143f5800f0fee 0x1d0c2ca4023800a)) (q (w 0x2d9474b81570f22 0x9d412b86530cae 0x2b6c05a80bb038e 0x4741c383391822) (w 0x1fb40e28f210cee 0x1f943498589012a 0x8c0058005013a 0x23c3f5800f0fee))) (q (q (w 0x1cc2025c7eb0002 0x226c73e88130396 0x14011804b0fea 0x163f5800f0fee) (w 0xb5c0a082811519 0x1c3a011c57706fe 0x15343f687490e22 0x8c3f288c1062e)) (q (w 0x14036839b0002 0x368a011c7e70016 0x37bc3f6804b919e 0xc7c03b80cd07ba) (w 0x1b41cd82591dea 0x4383800b000a 0x1bd42f78a548113 0x23a4159866902ae)))) (q (q (q (w 0xc5c34680770196 0x1c1c04487e51182 0x19dc00080230fee 0x8e3f3800b000a) (w 0x200c3f684030ef5 0x1fbc2de877d0a9a 0x39f43ae87e51182 0x128402482d70aee)) (q (w 0x1f9c1bf80010282 0x2c036839b0046 0xfa45394089800a 0x193c328827f1b42) (w 0x34fc4ab81370b1a 0x96477a892f019a 0x2304135408f86fe 0x1dc065808f0fca))) (q (q (w 0x2243fb8707063e 0x43f38023038a 0x14005806d0736 0x1c7c08c87328047) (w 0xf456c83350666 0x223449780171a22 0xf612c8ef51826 0x6f43c68ed91dc5)) (q (w 0x50416b85771136 0x2d6c1d1408986fe 0x8a04ec40b09a2 0x14036839b00be) (w 0xed42f787c68173 0x11d4279850b20ba 0x306382859f028a 0x17bc0ab8d710de9)))))) (q (q (q (q (q (w 0x3043f78da31446 0x1c1455980770196 0x1fdc34680b90fda 0xf43f281e50112) (w 0x1b41cd80010c3e 0xf6011800b000a 0x22634c89cb1269 0x255a066c4ef0379)) (q (w 0xdfc12c808f1012 0x1fbc3288b7e811f 0x2acc27980c114e6 0x23c3f281e508ea) (w 0x1fb406687f70e0a 0xf40e288970172 0x14036839b0046 0x1fba002c0010016))) (q (q (w 0x24bc6ad812b0b92 0x2c2005c0050002 0x158c2d685d51772 0xe343e640238336) (w 0x2de427684e5076a 0x1eb413d83570166 0x1f9401187ef0266 0x7fc22080010016)) (q (w 0x7343f68023800a 0x315a01ec7f50fce 0xb40ed84e50d52 0x17742b185ad0b92) (w 0xae40ab8682805b 0x95c12d825d0032 0x4cc55387ad04f6 0x37c7f6802d0fde)))) (q (q (q (w 0x2c3e787e5174e 0xb2c3478001023e 0x2e00281ff065e 0x54a00cc19b132d) (w 0x17242ea8263123e 0x1c2c0cd85630b5a 0x1fa45bd8d7c805b 0x401687ef1f02)) (q (w 0x2c3f6402d800a 0xf63fa803d005a 0x19d458e86a3128d 0x34dc01e408f8d32) (w 0x2c600787f70fe2 0x309c0df82071389 0x66c3ea84410926 0xf435a868f0fde))) (q (q (w 0x2c43f680010fe2 0x1424987c28173 0x3047c087e88183 0x1fc401e80050172) (w 0x1d8a01ec0b10fda 0x624182804701a2 0x1fdc1498e2f01e6 0x1fac01e8005001e)) (q (w 0x1f32023c0010e1a 0x2c63868441061e 0x10661d86a90081 0x1aa40598f571c39) (w 0x2c48148c3b0082 0x175447880470fca 0x1fac0ff80010e1a 0x1c6412e82748083))))) (q (q (q (q (w 0xd6c1b185d10f6a 0x4cc4a98163169e 0x7343f680410fde 0xf400280010c3e) (w 0x1fda020c7f50fd6 0x1fa200ac00f002a 0x1fb438580950136 0x1a4c2c48001002a)) (q (w 0x1fdc01e8a9d0fca 0x1043f38005001e 0x2c5a00ac7eb0fea 0x52020c67502da) (w 0x1fac00787f71a6e 0x1f9c3f58001013e 0x11e00a86b50faa 0x1fa47328f25015d))) (q (q (w 0x1f941e18063014a 0x26a44ad86bb1136 0x19d4000861f008e 0x5434c803d000a) (w 0x563f5800f0fee 0x1fb400580230fcd 0x2e3fa87eb005a 0x1b9c0ab84f31455)) (q (w 0x1f9c06f83090fb6 0x1c943bb87e50d26 0x2d412b86530cae 0x3de449782750176) (w 0x4b40b181b70372 0x3c3fb8675002a 0x1fac00281ff0882 0x1fc43f381cd0fda)))) (q (q (q (w 0x55c06440238016 0xccc0c9827505f2 0x1fdc54e821b0fca 0x5409687eb001e) (w 0x2c3f88023000a 0x55c0f28b648017 0x400c54887e504ae 0x1fdc00a800b093e)) (q (w 0x2e00287eb001e 0x1fbc2de812b18c1 0x46ad8e7d125e 0x14005806d0736) (w 0xf941f083a2802b 0x98c5d683570047 0x226c2de83c30992 0xe6c3f7861f1cfa))) (q (q (w 0xb6000800b00da 0xb4099808f0101 0x1b41cd87f1002a 0x430f80050016) (w 0x14ac24b87c2802b 0x1b41cd87e908de 0x179a016c0050016 0x39041da817d0bbe)) (q (w 0xb43f684651566 0x199433386690d5a 0x1be437a87ef09e6 0xb7c383831f14ea) (w 0x11bc00086890c0a 0xb6005806d0fd2 0x97402c805b1d01 0x6dc163849f1522)))))))) (q (q (q (q (q (w 0x1fdc34c801512ae 0x1b41cd87e7005a 0x563f880050016 0x3dc17e83c3017d) (w 0x19e40f08e7d1136 0xe6c02f8014805b 0xfca01ec00b00da 0x16b420e88ef05d6)) (q (w 0x38aa023c7051232 0x12f405981e51ad6 0x20bc13d87e506ae 0x1fbc0998d5b0f5a) (w 0xf43f68705008e 0x1fc43f4846f0002 0x2c002806d0736 0x2a4412b9024807b))) (q (q (w 0xb44ab82f90fca 0x1fdc34c81e111e6 0x5419782cb007a 0xe6c000861f0fe2) (w 0x56002800b00da 0x1b418e80410ec5 0x1740ae88e2807b 0x10616b813b01c6)) (q (w 0x1040998e950cf9 0x50416b878d007a 0xf61bf806d0aee 0x2db440188050c35) (w 0x1e0c1bf806d0cf2 0xc4c0af40418eca 0x174c54d8bad0f72 0x1b458b8eb90b1a)))) (q (q (q (w 0x3ec37c406386fe 0x29542ca85ef0caa 0x417c37a408186fe 0x1f943468d711c76) (w 0x32c040815702c2 0x4383831f00ee 0x54002800b0cf2 0x22402e813a80ef)) (q (w 0xb5c01e8091058e 0xdfc03685770282 0x84c2828332807b 0x1af4300829880bb) (w 0x1d941d5858d0f8a 0xf41bf80630082 0x288c14a8aa68083 0x28f2020c04112a6))) (q (q (w 0x196412e8f6f1852 0x127c801821b02c6 0x174020812d1ef2 0xf43fb80770fce) (w 0x1b41cd801506fe 0x187c002800b0cf2 0xec42640018002 0x21a4007884e800b)) (q (w 0x214c00788728017 0xee7908b64802b 0x140368037010d 0x1edc4a540058afa) (w 0x233443c88fd083e 0x19c425403d8cea 0x17626884b68083 0x5dc0f2826d0579))))) (q (q (q (w 0x22dc64940638d22 0x1c14564841d0a2a 0x1bb408d809880ef 0x21e1c88ec70ec6) (w 0x1c72044c05b14bd 0x2a9439b821b0026 0xe0c12f80a101a6 0x2cf42fe8917053a)) (q (w 0xc040ef85fb02c2 0x70c00084168027 0x66c36786c71eae 0x434785630b6e) (w 0x2462ad800c811f 0x8f44738a3f0019 0x23fc30b83d119c2 0x1a3c2b180690306))) (q (w 0x25600082c50292 0x1f9c04dc70d0405 0x52407e87ed0d2a 0xdc3f5800f0fee) (w 0x9f8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,626470506219282829591734354065),(2,1139528361791193152),(4,100609676443681),(5,125352782102614),(7,2089175),(8,30830781600484577704583186),(9,38387527307355032218165289),(10,131949851967574),(12,76473450461726245939503317),(13,9335083949321189236919),(14,139103321989175),(15,127008962437172),(17,69827377619012),(18,8523395679382683140228),(21,139103321989303),(22,38388006963242142882340908),(24,59380406648917),(26,8892371100950639321294),(27,16980287575),(28,4686022498755535446095),(29,968374537145385126),(30,38388006967742992052863020),(31,139644486819895),(32,14228111444),(34,8389402683),(35,77077913371533560996610089),(36,69827377799213),(37,77380661308228235728560215),(39,14227873885),(40,1148550411634647175),(41,8032148676692631408779761038245964),(43,1015895),(46,1837537373954220110),(47,8389402689),(48,79723788034088),(49,1040432129102553128),(50,6457112606110146134056),(51,2089172),(52,128108608659496),(53,21104009731681067634232070221668384809),(54,712789),(55,140203706294465),(56,2072790),(57,192968183365676),(59,9408924972660920459489),(61,1148550411634614465),(62,1761406),(63,33852062992223840661471248),(64,77380661150562666351878182),(65,38387970074258145450573871),(66,1085491219684565185),(67,2576145827361679707859188325924904),(68,572025877454725125),(69,15033958525),(70,131945757917225),(71,8892371100950437994536),(72,6789140490836857880628),(73,7822239204513948377142),(74,623994323872435740879917424680),(76,222659628245024),(77,626470505592093525036348375080),(78,68725986926662),(79,9335137994715605426216),(81,1148557008301646037),(83,125352849416305),(84,118761685901447),(85,572019281995743270),(86,7099157832204018000761617482522679),(97,117107988783156),(98,117107988668468),(99,222659628245057),(103,34156213174247733166874682),(112,968374534258720808),(115,572010484694786089),(116,1139543211641413805),(123,572025880072167471),(124,855785096552431751),(126,9335137994716412043477),(128,1736791),(129,119989651124386389173518340),(130,4685981958111477899305),(131,4685749185468232741308970708664342),(134,1108003719927685255),(135,563012082338586711),(137,97926681129459057500479564),(144,8449568153646620778548),(147,626464157735029014700822896734),(157,2271877492634384626566694634569744),(159,74357498236005668642414632),(160,572025879065714767),(161,95118829191208),(162,633898146455067151786696171560),(163,90718635196456),(164,125905154768936),(166,95118829854772),(167,125905692565556),(168,125905155432500),(170,1026915284114505769),(173,69825901371471),(177,56627600588807),(179,20937876527000886424958523813168226326),(180,572019281592967209),(183,100617059360808),(184,8486033759141401911337),(185,127005338427432),(186,100616522227752),(187,127005875298344),(188,127004801294376),(193,1062976521021718568),(195,574473698252265859756737200168),(197,563014830714970134),(200,1031446924644491461),(204,954831848063377502),(207,51682885427219),(210,9076766459352336187455),(211,572022029969711126),(212,1148557009375469783),(213,472950223541218124266982146088),(214,8560118009300832780328),(215,8560081975006121230376),(216,4990047223805073543605530114949160),(218,8560118009300698333224),(224,8449577165794013380660),(228,4685968437415044980791),(230,15101075580),(233,77380661375804228559708183),(234,1753300),(238,4095609582160590848076),(240,4686036006255144214590),(241,1148550411634614312),(242,12819292285),(245,69218973134768390584549510),(252,309519165075117474094443323409),(253,9076798001593970114707),(254,77078282337941882249027756),(256,47832447131655),(258,1040453574143393927),(259,8449622218285445210325),(260,628947897750361596845895565510),(263,14228103261),(266,9335083949869669654580),(270,77078245480472634096861318),(271,508966136889843753),(272,572019279445549097),(276,68727060373521),(279,1031427681042202664),(281,1135039063399112893),(282,8449622218285310992597),(283,9445818456958974992544),(285,132503634845841),(286,343044507402265591544284910129212891922472),(288,633902377325933420680353079318),(289,8523427176536958017576),(292,106114751537192),(293,132504104607784),(298,1071984270166769830),(304,531454995149791251),(306,12282388532),(307,12550823988),(308,77077913344508110579048541),(311,15905824890),(312,4888650045273899197649841059971124),(318,5132058767558347808823805551616052),(320,38388006958739093010702380),(321,103916265185332),(322,101715899752500),(324,42540285934638239735802494555430191254),(325,846777896961998900),(326,828760198978109492),(327,846774597487591476),(328,846777896022474804),(334,34088551759894),(341,563017027993190445),(343,77380587593326033643208864),(344,79172421296220),(345,855785096552431766),(349,9076653869361651695668),(351,106115288719412),(352,101717106917416),(354,106115287646248),(356,105565532897321),(361,20272998840449095883848815497691119660),(362,9335178530960543686844),(363,69827377602630),(365,633902377436613885122610454583),(366,572025878461734959),(368,1108009767241474203),(369,8389492819),(370,77380587593332633129156772),(372,139100906020916),(374,139101174472756),(376,1139511322648936488),(377,4685981958108659130390),(378,123709488275639),(389,309521886191364394121423077420),(394,77078356138425126470737972),(397,38388006967737494226149385),(404,143617668910621958903030669316),(411,463909248888594464),(416,9445818456959444811921),(417,1753173),(418,8560320691626237272116),(423,1139543209829400736),(426,846777897297674292),(435,119989097613977787367235607),(436,3800421136335905292304),(438,8892375604549931081892),(439,69825297080375),(441,508963389251592199),(446,77380661402826375878418604),(448,1085491218207932468),(453,12027736550504988786756),(456,69826370822199),(462,1819489987813892140),(470,224306412503116),(472,15032918049),(482,864753254486409257),(487,76473450452709699157786676),(489,130306959990909),(498,69827377619015),(499,572025878998425655),(502,69826572378191),(505,77077913371533558714646569),(506,7637744768020833730696),(507,68727664648261),(509,55531511914532),(510,572019281995808830),(511,495452587550908438),(516,508960090381541455),(520,62128917299277),(530,572025879736623159),(534,572019281593229374),(546,70126147164364874680680500),(547,84024698282161779870457874),(554,138552692973661),(561,4787215711312250152694669764755508),(564,35738288988177),(566,1148550411634614491),(575,463909248217456662),(577,954863183070994486),(580,999917878962077846),(589,2474746156326073295823278390738994),(593,38388006967739144835907630),(594,56826302378620841930293300),(607,53332421550148),(611,5192928282312324487964417842094132),(623,29017724939481407440912404),(625,5192923329040936266926642786893864),(642,531481385576685615),(669,62129655259153),(670,1153061708849963198),(676,309519165370332922820027269124),(677,549710667369639997507639894057),(679,414377900196921350),(682,68010231787098102293971092),(694,4685981958111276490793),(699,69825901322327),(701,2576158199508074935634890112557100),(711,463926290647719977),(719,132506789388328),(724,55531042119757),(729,131957033566249),(731,1085494519158644788),(732,131957033582633),(740,1139543212379906212),(743,9335043396577402855492),(747,1013430876867567812),(751,77380144857960215316136109),(754,21104029974474172029588672571012210732),(779,8560320698773867495464),(786,3542202753600629358668),(787,572017630178107414),(794,69822948237338),(796,4612194985665198825513),(816,563012081197359145),(830,314474552710833739215743172652),(842,69825498456119),(864,8389435477),(865,2576175538829759720132764454305838),(874,563012082338553902),(878,4686036001306939408446),(885,508962289739964421),(887,106115557081140),(888,77379554359468629777588276),(892,1153061708313116862),(893,274853519207739438184538759212),(909,9445872513899807907892),(910,216055242866692),(913,213858904293420),(914,222652312633348),(915,2576158207064525409022975051898918),(916,69827377799245),(922,3186967),(924,3252503),(926,314470925601283958557255327788),(932,12953329760),(933,309519165997400627436425879556),(936,60480052191239),(938,106115287662644),(940,160631390007456378372722778843848368259078),(943,217707194990636),(944,216060075294796),(945,222105241501740),(946,224854020571180),(947,455617247499303320002038128727),(951,633901773564576426994089599028),(952,6510329873),(954,9076626847211917049908),(956,9408969986663806828596),(960,3318085),(963,3252551),(966,222657145061452),(968,217709342736460),(969,218259904036963),(970,224307217989731),(971,222108194734179),(975,62129789829217),(978,72544072604080680148041768),(979,77380661308229890432180276),(980,68727060734029),(983,77378373754336014173110312),(1009,8449478081654073696308),(1028,67625804152854),(1029,118210453495860),(1030,247617327813474943094565208134),(1031,77380587633869974691758132),(1034,572019280385155113),(1036,9076838533990616522902),(1038,34155733477830425617817632),(1041,8523224525002509361192),(1045,1148524020133584948),(1064,68727060865060),(1080,959370085729984564),(1082,1040453574210543748),(1084,572025880072405054),(1085,309519165702405844644403707944),(1087,69825297276990),(1088,56631157776406),(1091,572024230469492798),(1096,8523409190731657134287),(1100,4686022498755535159343),(1101,8523849820),(1103,68727060791341),(1104,8892344059559316553780),(1105,33854018585804027250196524),(1106,12953575596),(1109,9076811514592278274198),(1112,990910679572701236),(1113,8855504620655411175476),(1116,17114325164),(1121,572025880072536158),(1124,9445872513898734166068),(1125,101709120962600),(1128,292756518317727752),(1130,69827377872958),(1131,387322213545590788),(1132,572019281996062765),(1134,9445872508951536042172),(1135,1153060608666992819),(1136,69827176415294),(1137,3320765255823988736044),(1139,959370087072161844),(1144,1139543212245393585),(1146,9445872508950931939516),(1150,572022030372397118),(1155,8449581681490282053765),(1156,572019281996005438),(1159,7969952822021810266234),(1160,8389607521),(1161,76473782525630973442826428),(1162,69521425955105634350530710),(1163,571992890495352870),(1164,9408924972111030304974),(1166,33854018585810625662386222),(1167,139103322218702),(1170,9664012297),(1171,65289927034751441219412030),(1174,139100905914420),(1183,486444291267928132),(1185,1148524020133707828),(1188,572024230267854903),(1189,69827377856604),(1191,8449437548705657290792),(1194,1026926273861558336),(1201,140204578291884),(1202,68727664943149),(1205,55531511914578),(1208,314474553264213543429564104766),(1209,131956697178180),(1210,1026920776303419446),(1212,9408668240540568223894),(1213,20937876514619975096159613612529664041),(1214,846777896961876020),(1219,62128917102660),(1221,824220858578272297),(1222,4686036006805437079607),(1223,8389361747),(1225,4686004481606971686959),(1228,9076626847213594787892),(1233,83019436843078),(1239,1022420481855488052),(1244,69825498677327),(1246,9224480046622218576019),(1250,9076811516241478590614),(1251,4362412049),(1254,968375087236694163),(1257,10805059646),(1264,495452589698629654),(1267,9408979020803647176756),(1270,1148550411231305821),(1271,1148557009375371469),(1272,563017031214538760),(1273,55531041751060),(1280,9076798001593970188423),(1281,9076667383459068690484),(1285,9408924951217289035828),(1286,37783285803521946080124998),(1288,1148557009375043636),(1290,68727664943205),(1291,609138438938087785239549386760),(1297,56631627538470),(1298,77380587498735596114968628),(1299,10134659209),(1304,69827377741886),(1305,9408708773487305965734),(1306,6936804524215376068660),(1307,544758000333941088812128059444),(1309,9445872513900143747260),(1310,56630687973398),(1311,9076843046387410083975),(1312,117107988676660),(1314,1112492474402897972),(1318,76473819184913245789143092),(1320,8523251547150365147188),(1322,531485236082171942),(1328,125901665017873),(1339,6494006103054195196039),(1340,14905541222040670117920),(1341,16107307089),(1345,495452588557656105),(1346,38386973846481628467568681),(1348,463909248687333417),(1354,9335065932721978261649),(1355,2393579378500845701753099444862980),(1360,10256777044790457065478),(1367,117112150016204),(1369,1148550411231813822),(1370,62128917086216),(1379,4685981958111746252841),(1384,62126769381408),(1389,69825498669088),(1397,4501537032622934777875),(1399,572019281995890735),(1404,463924642386993193),(1415,69827377897573),(1419,8389361723),(1422,572024230804594735),(1426,37480832969667857997201452),(1427,1148550409084174481),(1429,35665599322622171222974501),(1439,118209782145156),(1442,68726255427661),(1458,968378385771675814),(1468,990910129817288852),(1471,68727664844845),(1472,69823350923296),(1474,108312969494662),(1475,68726255132717),(1476,22542538678277),(1488,76170591758970140204089492),(1491,1085494518219399313),(1495,463922444504588329),(1499,571992889958408224),(1501,495452590638030889),(1508,50583642480708),(1510,9445818439365111021713),(1514,9445872508951535780027),(1520,1824027674583752780),(1521,1783495277937418316),(1523,563012082606932016),(1526,132504104681649),(1544,6510190624),(1555,123709890928846),(1558,53332622876737),(1572,62128917299232),(1576,56630687957060),(1583,62128917299292),(1584,1085497268072390820),(1593,7121298999747664085137),(1595,55531511914516),(1597,52232909922324),(1601,990910679573217413),(1604,9445881516150320775343),(1608,76473450434700800018350225),(1609,9445881521099398504670),(1622,572025878461554743),(1623,9076798002144061571207),(1625,5152341178370962201361577613508743),(1630,114905475432540),(1633,572025879736934462),(1650,508967236401635369),(1651,1787976332609732614),(1654,128108541542441),(1664,122601385541654),(1667,51682885648454),(1670,84024698282161779601981458),(1680,38386715538020300621275180),(1691,8523849825),(1692,8560320698774942154901),(1716,131957302001805),(1726,1139534415213011092),(1738,9224480048822248685746),(1739,77380587570810235804811452),(1744,60480052543575),(1751,4649011904371877331020),(1754,47832447107091),(1759,8389402641),(1760,17047142519),(1761,14362787959),(1762,110016824881920224040419396),(1770,307043285955912527111399260236),(1771,279804977871408416812245041188),(1774,38386900045993434027507756),(1781,37783101318059662709833774),(1788,463926292795285545),(1812,69827377872990),(1813,9445881521099398504638),(1816,27204041026120537960800260),(1819,62129655373872),(1824,4827785482278566801817606686490711),(1830,114903528841233),(1838,4685936913316963606569),(1839,10773132750418941878293),(1854,8523849836),(1862,8302034750498370273430),(1865,68726255525973),(1870,68726255476821),(1876,572022031244599355),(1882,62126769553449),(1883,68726725271643),(1884,8389492795),(1889,62126769553453),(1896,563017031214809165),(1903,47834259185671),(1905,51131653275669),(1931,55531042127892),(1936,12819292332),(1937,9335137992517187502225),(1943,666600918867165236),(1957,100615448477828),(1964,1819484489450373164),(1982,37782363340203724858834988),(1990,1148550411634647238),(1998,9408695262138332397718),(1999,1783487578738401321),(2000,13429788191944442880044),(2001,35737148137504),(2008,77380144799411771899748512),(2013,508966136890007593),(2020,46734747738132),(2028,1153061708514320556),(2050,26391030841351),(2052,1841994788790935558),(2061,9224371956933029675195),(2063,1153060608063275196),(2068,139103053717710),(2071,9664471073),(2079,131945757745184),(2094,60480052510807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754684 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc0431380cb124d 0xec440e40a58be2 0x19d43f6842d11fa 0x1fdc3f383010fe6) (w 0x2be01b87eb001e 0x294657868f0fe1 0x13a42498a41040e 0x11043f380af1afa)) (q (w 0xdc3f5800f0fee 0x21a052c0010fe6 0x21e20985f115de 0x21c3f88069027d) (w 0xa444d78a451482 0x73417682c50fda 0x27c3f980a5065e 0x1fac00787f70292))) (q (q (w 0x27e00087f5006e 0xb040708a41129d 0x1fac04f87e5015f 0x27e00087f5006e) (w 0x1722057c001015d 0x1754347801904fa 0x64401240198002 0x2a2012c44106e2)) (q (w 0x314006902908be 0x702054c0010186 0x2f3449240b1818a 0x4ac0a78195114a) (w 0x28ec46f866508c6 0x1f9c38682ed11ba 0x643f881610026 0x1fdc01b861f0baa)))) (q (q (q (w 0x244a00cc001001e 0x1224248857f0cba 0x13cc1bb85bd0aba 0x2a0c3cf85930196) (w 0x5842f882f30ada 0x19d422087f10b72 0xbb43f9800f0fee 0x2d60008019014a)) (q (w 0xddc012819103f5 0x1a3c2208357130e 0x2ee17080ea8173 0x229403c811101ae) (w 0xe3427981170922 0x13948148c5f0a72 0x1a3c2098441097a 0x42c28e80ba80f3))) (q (q (w 0x229403a80dd040a 0x2de40618a410246 0x158c05c821500f2 0x29843e780b50d1e) (w 0x110400c87f3014a 0x1d541a640198002 0xc5c38688f105da 0x29e203ac0010fca)) (q (w 0x1f9c00480b5818e 0x1f9400787f700ea 0x3cba03ac0010032 0x1fcc08287e70162) (w 0x1f9400f87f100ea 0x1fdc04f87f50032 0x1f9200cc001001e 0x73400d80fd014a))))) (q (q (q (q (w 0x1fac3fa80190fda 0x26a00cc7f5006e 0x2a4369401b8002 0x4331865d051e) (w 0x26e062890680eb 0xb9204fc68f1031 0x40a4870b0b3e 0x41748bd4814b)) (q (w 0x2c669b80188153 0x6404786dd0fe1 0x10943f940b98fd6 0x1f9c18080b10172) (w 0x4a403240b98032 0xd140d68187036a 0x167c1258711046e 0x41628149011e))) (q (q (w 0x35c52081ea80cb 0x1d24289891501ba 0x2543f88cc305f2 0x1fb424980650fe6) (w 0x1ad43f580b90162 0x19600082930032 0xaac14082430fe1 0x640a4869911aa)) (q (w 0x1943f380010602 0x2560008380811f 0x8f45228a3f1469 0x60c30b83d11166) (w 0x1fc4058c56300d2 0x2543f9898d0be2 0x23c1628d370fda 0x6435a814900ca)))) (q (q (q (w 0xbe454440658002 0x124c2a581e0811f 0x28c42798d370fda 0x1fac18080190c3e) (w 0x78205cc301011a 0xc0400c861f1cba 0x1f9c180808d0172 0x339c3af408d80ca)) (q (w 0xa7c2fe83830142 0x1a0446a8a89053a 0x24443f640a182c2 0x1fac04280190d32) (w 0x32c74687ec810b 0x195c69082a309ee 0x13cc2e3837707ca 0x39f45418ed10b26))) (q (q (w 0x58466185f10ada 0xf205cc6810d32 0x1b0c62f403d808a 0xc143b2805d1296) (w 0x5a401c8661007a 0x6434086990826 0x175c4588024807b 0x1fb42498891184e)) (q (w 0x1fcc05c87f1007a 0x643f58441010a 0x58439340258002 0x1a043f8817106fe) (w 0xd5c72687ce807b 0x309c23583410aae 0xf4c31e4045955e 0x3ec4022405d8aae)))))) (q (q (q (q (q (w 0x181c02e4045984e 0xd2022c045083a 0x156201ac5170a1a 0x31842c1863b08c2) (w 0x114141828506a2 0x1d243888095006a 0x16b44528d370fda 0x6401e85630b6e)) (q (w 0x263201ac001004a 0x11cc24d403d8be2 0x1a64251825f0542 0x39f2022c4ff0d02) (w 0xf451880450b8a 0x1164c685f907da 0x65c32d87931f3d 0x10ec0d3829b052e))) (q (q (w 0x114182831b0946 0xf41f6898d0bf2 0x23401280350fe6 0x6434c856700ca) (w 0x8cc2c140258d02 0x6435a80690306 0x24201ac0010292 0x6b40da80431482)) (q (w 0x5242cf824b068a 0x1ad4058403d8002 0x401e81490032 0x7f413786408087) (w 0x18141f7821d0d2e 0x3e3402883f30d12 0x42d685b71232 0x14602f8018808b)))) (q (q (q (w 0x18043de809d0ec1 0x13e427a8a890a0a 0x5845d7837f14aa 0x85c4bd405d8cf6) (w 0xdfc23f40658c62 0x14602887ec810b 0x1fc42098dbf06d1 0x232c01e80430fe6)) (q (w 0x643f680510fce 0x943fb800f0fd6 0x406c0e140518002 0x309c1da8aaf12c6) (w 0x22e47ec85191912 0xdb403b87f1028a 0x1fac0a4859f0e0a 0xcca046c001001e))) (q (q (w 0xb8a048c22b03f2 0x36bc82e8d070c42 0x10342038a0d0992 0x11341bf809106d2) (w 0x3c3f5852b0cf6 0x6ba048c7f30fee 0x11143e7817900c2 0x17ac438853b03b2)) (q (w 0xd430b85bd07a2 0x1fc42b180690306 0x1ad404687f30122 0x400c87f70292) (w 0xdfc6808240806b 0x10c38487f103a6 0xd43f388cb007a 0x1fdc00787eb00a2))))) (q (q (q (q (w 0x1fc201ac001004a 0xa4c30f805d008a 0xf63fb800f0fd6 0x2be4406864f07ed) (w 0x104c1bf8baf18a2 0x36d480481968087 0x171410b8159075a 0x102458b80651bd6)) (q (w 0x104c087804309aa 0x1fb4100803d0fe6 0x1fac00c844d0ace 0xd401287f7001e) (w 0xdfc0478080807b 0x11c38287f102c2 0xd9c3af40458fd6 0x1f9c11382fb12ca))) (q (q (w 0x17bc2fa864f00de 0x2140b88af91512 0x1fac33d858906fe 0x1e040894047801e) (w 0x3eec1ce86fb0b8a 0x14617d866119ca 0x1e443af869b12c9 0x59c0c588e280bb)) (q (w 0x1034203805d06ce 0x3ad417f82fb00a2 0x14ac33d844d044e 0x1fdc00787eb008e) (w 0xa840ac8f5880bb 0x14642634061853a 0x1a2402e87e70e12 0x29843e780470fe2)))) (q (q (q (w 0xd401e80450fe6 0x159c3fb867b001e 0x9600080250032 0xd2c37781e90da9) (w 0xac4124831f0246 0x400787eb09aa 0xf6000809a806b 0x124c4e288ab0469)) (q (w 0x438487a6808b 0x17605787e4808f 0x79415981751481 0x643f282c1129e) (w 0x1d6435d40658002 0x202432a898f07d2 0xdfc51e803313c2 0x32c3f88a411102))) (q (q (w 0x19400f82c1129e 0x1fac33c80190fca 0x22a019c00100ba 0x17600080190eaa) (w 0x4840f28b3f0575 0x1f94132869300ba 0x17600087eb0032 0x1f943498b3f0089)) (q (w 0x1fac02e8493007a 0x943f2403d804a 0x25e44158f4a808b 0x1d543f187f70242) (w 0x1fb402f87e71a6e 0x64012804504ca 0x2e04471405d8002 0xcdc0a0857705ae))))))) (q (q (q (q (q (q (w 0x1c1481f406586fe 0x1fdc7ce81570102 0x9940048fa300ca 0x19600081e50cf2) (w 0x1d9c3f987491141 0x1d544a180818fee 0x14ac33c80650fce 0x196000801f0fe2)) (q (w 0x271c35e84dd0275 0x21600087e7078a 0x2143aa8a330101 0x195421d859502ae) (w 0x28f44f0880907d2 0xdfc03280cb1102 0x99402e852b0fe2 0x11342b38045003e))) (q (q (w 0x19e401280330032 0xfa00cc001007a 0x9600c87e500ce 0x2a12019c05f0fe9) (w 0x56c08e8c1115b6 0x1fd422a889a807b 0x1f9a022c019007f 0x52400c8045079e)) (q (w 0x6403387f70002 0x1b841cf853280bb 0x34c1ff829d08fe 0x16c130871d0e6e) (w 0x5840b181950a9e 0x23743f884bd1372 0xf3c386876f0256 0x1143f487e705da)))) (q (q (q (w 0x6403387f71b82 0x11600087e500ba 0x1765c4826111ad 0xdcc0b082f30a9e) (w 0x2dc00840659372 0x21c3f8401188b2 0x19c3fb87e50f4a 0x1f9c3f580450fe6)) (q (w 0x2060008019004a 0x126a027c019009d 0x13dc2f28deb04be 0x252c33080651372) (w 0x115434c87a90332 0x5a420985670fea 0x1aa042c0190fd2 0x1ce410f8aeb088e))) (q (q (w 0x16f436d86e10f2e 0x16146ea878d0f22 0x544008835706b2 0x13cc27b856310ea) (w 0x1944dc8c5f0fe2 0x104c04286b5009e 0x1fa43f980810932 0x19c6e087f7008a)) (q (w 0x1f9429580190ace 0x9600080250fd6 0x94022c0190201 0x13e00c87e8804b) (w 0x29448f841d09c5 0x401287ed0e16 0x1ae000814c80cb 0xa2a040c0010519))))) (q (q (q (q (w 0x415f40858002 0x236000828e8117 0xa0a047c0010521 0x4062409b8002) (w 0x296000813c813b 0x99a057c00104c9 0x417640b18002 0x2e600088ca816f)) (q (w 0x1dd205dc00106a9 0x449640bf8002 0x30e00089988183 0x1292062c001135d) (w 0x43bc40c78002 0x3360008a028193 0x203a068c0011421 0x451240d38002))) (q (q (w 0x36e0008a0a81ab 0x28da071c00112f9 0x446440e58002 0x3c60008a4c81d7) (w 0x2942079c0010ea9 0x44f340f58002 0x3f6000831481f7 0x239a07fc001020d)) (q (w 0x452041058002 0x7e000801e820f 0x16da084c00104e1 0x4405410b8002) (w 0x446000887a821f 0x185a089c0010e95 0x40a441158002 0x47e00082c48237)))) (q (q (q (w 0x22090c001028d 0x416040098002 0x4b600081428253 0x253a098c001045d) (w 0x43d741338002 0x4e6000898a826f 0x397a09dc00105e1 0x438d413d8002)) (q (w 0x50600086f0827f 0xf12070c00101c1 0x1943f940018002 0x4c3f340658fea) (w 0x1b401287ed039a 0x1fda032c065009e 0x643f681d50352 0x5403287f5004a))) (q (q (w 0x56027806d00ca 0x1fdc032c20f1135 0x51600c80670287 0x943f64015802a) (w 0x42430481c2828f 0x2a43f880190216 0x1b42ea870b0fd6 0x1dc0a141098fea)) (q (w 0x6408487f10b5a 0x1fcc0a38015009e 0x1a7c24e88e0802b 0x42608f809480ef) (w 0x1314312891d1c51 0x543f2410b89ae 0x19547e48624802b 0x2a0c2c98c7b07c6)))))) (q (q (q (q (q (w 0x50e34085f10ada 0x1ed43148fa108a5 0x238c391840d06b2 0x194434f837b02ca) (w 0x3b0c44383fd0156 0x1f9c2f883910602 0x1fd40a3801d0ace 0x2ae3f8804f002a)) (q (w 0x245c06082570119 0x17bc2d1815702e6 0x34e41ab87e70392 0x158c3478069022a) (w 0x7408d80190156 0x1a602781470fea 0x1a6034801900c9 0x2ae03482210029))) (q (q (w 0x1fd400ec01d0fcd 0x137a055c0ab028e 0x45646a8a310bee 0xbcc0a1875100b9) (w 0x1a043f881610be2 0x542378025009e 0x188c50b405d80d2 0x25c42f78eb70c42)) (q (w 0x1a644f888d51462 0x16402d85488287 0x4544b88143093a 0x1ea434c8a311132) (w 0x2f422c405b8d02 0xca439240bd86c2 0x1e5457580bd0226 0x1ae444f87650ec6)))) (q (q (q (w 0x16c182830709b6 0x11bc34085890d32 0x1742b1804f0d1e 0x2ac03480250ace) (w 0x1143f54015802a 0x19c3fb4015802a 0x1f9400c8015004b 0x6c42cf87f2802b)) (q (w 0x13c03687eb0d26 0x2bc3fa80c102de 0x5409881290236 0x6444d802480b7) (w 0x51402d405d89b6 0x37c06180c080b7 0x4c409487f500d3 0x17602e80150d26))) (q (q (w 0x30c15a8a270355 0x4c408d80af02de 0x2ae00a81290266 0x30442481a51985) (w 0x6442380410156 0x4c4094801f015e 0x17400a869300b6 0x5202dc04f0686)) (q (w 0x1fb202ec05b0272 0x7c3f8805b007a 0x64012401f802a 0x34a00fc01f0033) (w 0x247c30782890cce 0x1f3c2148f230c86 0x144c3858211044a 0x1a4c00480df0672))))) (q (q (q (q (w 0x2a42ea801500b6 0x7c3f987f50e16 0x159c185401f80ba 0x2edc5c08fa30d32) (w 0x16c00a8009009e 0x5419782930002 0x1fac00f801900b6 0x43c3f34001808a)) (q (w 0x400a80450fd6 0x1f9c34a87e48003 0x38c00640158fda 0x41c05f4019820a) (w 0x7e349812901c2 0x37c00f80090169 0x484040401f8fd2 0x7c00a403d813a))) (q (q (w 0x563f387ed0fd6 0x1ee44ba8dc508a5 0x14e427e85a90f1a 0x120c08e8adb185a) (w 0x1a5441380330d6a 0x7e0008015089a 0x194443f81dd1291 0x136403b8ee31e2e)) (q (w 0x1cd43a340458602 0x10e40e7813d1a1a 0x116449f83fb0cb2 0x25c2027c35f08a6) (w 0x114027405b968a 0x4180885900bb 0x16e74e805a80ef 0xfec32c8b2b0665)))) (q (q (q (w 0x1dc1af804508a6 0x7c42c88250602 0x7e00080150cea 0x7c22686950125) (w 0x3ad403b4081802a 0x19d404088250602 0x18d200fc01f002a 0x1d34391809901da)) (q (w 0x30405281e90e8e 0x31c63b8017039e 0x3a4c3fa83fb127e 0x133c41b80b912aa) (w 0x2a5a00bc001106a 0x16a41d48011031a 0x73c09a85690af6 0xc41fd896b1372))) (q (q (w 0x19d4267801712aa 0x7c41a881f106e 0x3c82008c001002a 0x37c3fa82b70276) (w 0x4a434980af00be 0x1fb4008801501ce 0x238a008c7eb0fce 0x10b447e81c51326)) (q (w 0xbe445284130822 0x9241a7834b0fe6 0xdbc3b887cf0246 0x5633a80b7023e) (w 0x2dc125870d026d 0x5c09688a4802f 0x48404740178036 0x6e0828107001a)))))))) (q (q (q (q (q (q (q (w 0x21c27982050fe1 0x1f9400b87f3002a 0x1fd405b801b01c2 0x34dc1978441023e) (w 0x563f680110fd2 0x55429180751401 0x4fc07585dd2052 0x1c3400380b70882)) (q (w 0x23d41da40078002 0x1974354810d2052 0x2dc220870d000e 0x9546b48a76800f) (w 0x45c81782d50692 0xed4332901f0bde 0x147465981270a6e 0x8141c9902909e6))) (q (q (w 0x104c3f8868f013e 0x1c3f985b3158e 0x2dc22086d901ba 0x1f3a00bc0010fde) (w 0x229429c8bcd082a 0x4fc07585dd097a 0x55200dc70d016e 0x4074846b005e)) (q (w 0x190c3038cec803f 0x1b1429c84030c8e 0x2fb400f84bd2052 0x6c33486ab011a) (w 0x6e000870d016e 0x13b45d38ced0005 0x45c81782af2052 0x2dc220870d0036)))) (q (q (q (w 0xd5c1c540038002 0x2f8c25e878708d6 0x3044624853909fa 0xfd4104401b8826) (w 0x23406a866d0692 0x25c0068b850052 0xddc1c587850e3a 0x261c01c805500b2)) (q (w 0x11ac1ab85cf156a 0x41c05b86750db2 0x1fcc20987ef0dd6 0x4fa00fc0010fe2) (w 0x17a403c83490cca 0x84013806b07ea 0x35c07f800d011a 0x13b404f838d0196))) (q (q (w 0x45c817801f2052 0x2b1c3f8868f0036 0x41c00187f30b66 0x2dc33a8441002e) (w 0x375a00bc0010fde 0x3142fb84c30256 0xdbc09385330aba 0x27c2798cb32052)) (q (w 0x1fc434782050726 0x16cc56381690826 0x1b6406e80070fe6 0x43f780b70882) (w 0xac44528c72800f 0x12f405887f300d6 0x640068003011e 0x414003810701ca))))) (q (q (q (q (w 0xe22080b7002e 0x17bc3708cbd0c81 0x1fc46768bbb0142 0x1a6435c85cd0b7a) (w 0xc1c45140078002 0x5e33a88791186 0x2c7414f90051541 0x238c690806102b2)) (q (w 0x1ce400b84f717c2 0x934003858900a6 0x172c6df89b90f9e 0x1ae458b87f30b9a) (w 0x1fd434c84d5161e 0x443f786750006 0x43c3f240038002 0x443f48003000f))) (q (q (w 0x31a001c7ed002a 0x3a4c3fa80b7099e 0x47c00187ef06be 0x563f680010022) (w 0x24fa00cc44d007d 0xedc1b28d970b7a 0x4bc592401b889a 0xc41fd89b9097e)) (q (w 0x1fcc386801b06be 0x133c00c80b70d6a 0x24fa00cc0010fde 0x15ea00dc3650b82) (w 0x24fc32885c30072 0x133c00d867508a6 0x43f7801906be 0x163c0854007800e)))) (q (q (q (w 0x1c3f640199efa 0x1fac00180150022 0x4a40ba80f88007 0xc01b87f4800f) (w 0x5601b883c8023 0xc0808d370021 0x20dc09c88268007 0xc3f640118002)) (q (w 0x7e00087ee8007 0x8da010c2f50005 0x1fcc38587eb13a6 0xc29586dc804f) (w 0x9c3fa81e10602 0x1faa013c0030602 0x8601387e50042 0xc295805d0fd1))) (q (q (w 0xc04010801f0cea 0x2e9c48f8c90804f 0x1fc423487cf024a 0x9c3f985130026) (w 0xc3f587f50602 0x4ac05989f28027 0x2bc3f480bb010a 0x1f94094869300d2)) (q (w 0x2a547914027803e 0x249446840298a26 0x2d940ab80290f9e 0x2406f833505f2) (w 0x9c3f987e5015e 0xc3fa87eb0026 0x8403240138042 0x42400140138026)))))) (q (q (q (q (q (w 0xc1400c86bc8043 0xd7c02d8023060e 0x843a482370fd2 0x7c33a87eb0a56) (w 0x73434c87f30e22 0x6600180130fce 0x11042498107121d 0x33402686c10fd2)) (q (w 0x2bc34981e5056a 0x1a6400c87e501e6 0x7c00187e7039a 0x3652009c0130fd6) (w 0x3644e680f102ee 0x4ec071800d0892 0x2bc349812901c2 0x5bc06040198002))) (q (q (w 0x2bc09d80190076 0x41c2aa8c828033 0x144c10288751122 0x18d2010c4930882) (w 0x78433e802381de 0xaac44d84dd066a 0xc0400f8a3109fe 0x1a6405c81290fca)) (q (w 0x3772013c01300ae 0xc0465683350046 0x8e33f80f709ba 0x3433e80630fe1) (w 0x79401e8b81000e 0x8c3f280af0012 0x2dfc44d84dd0992 0x1b402b87e90d32)))) (q (q (q (w 0x1e009801f004e 0xc00381090fcd 0x1600287f4800f 0x4a011c46f0a56) (w 0xcbc164402780ae 0x132433e802c8053 0x245c0889b09ba 0x9c34c8b7f0052)) (q (w 0xa600f8013000e 0x4c3f28e5d07cd 0xf944d180f4805b 0x377433e83ad0fe2) (w 0x1d9444d84dd0992 0x240f28bb71702 0x1a645bf8029005a 0x4c00f8007004e))) (q (q (w 0x4c0118002804f 0x37e400f4023804e 0x22439240298026 0x1d8c6ee819f002e) (w 0xb4c1c840178026 0x5c182825f06de 0x5e00f87290d32 0x140427f81351c61)) (q (w 0x2c7416e829d0326 0x80400b830702b2 0x19fc39480290d32 0x1f94024801f0026) (w 0x1e011801f000e 0xa4c3f380f30129 0x9c00180070027 0x170c2b940078fe6))))) (q (q (q (q (w 0x1cc0564017825e 0x242446c80831d52 0xc04001852b0be2 0x20543124023800e) (w 0x13c5e480170e7a 0xd7c022801b08a6 0x8c3f880210fd2 0x14ac18080710fde)) (q (w 0x1fd433a80070006 0x1c05387e50002 0x2b4400c40178002 0x5c00480070fd6) (w 0x2405387f48013 0xa004c001000e 0x1f9a00bc7f5003a 0x1fd400b87e50056))) (q (q (w 0x1a001c0090006 0x15c001801f161e 0xe00f8007161e 0x1e001807d0fd5) (w 0x94004c7f5006e 0x147c07d40178006 0x3447ec9029076a 0x2c5a00cc9ef0dfe)) (q (w 0x46403f87cf04d2 0xcd419981c5022e 0x1c1437c82db1172 0x1fdc04885190c3e) (w 0x288c6d081650bde 0x157c02f87ed06fe 0x1c0368041002e 0x6e3f28003003e)))) (q (q (q (w 0x41c00680c91379 0x1fdc34682b502ea 0x2bc094803d03ca 0x1b4020400d8006) (w 0xcbc00b8007001a 0x400d85890aca 0xc3fb401b8006 0xde41f48476803b)) (q (w 0x3b7c06781030f22 0xd8c75c86510d36 0x25cc2df8a1506b6 0x1fc43f781e30fe6) (w 0x370c00d805f0fda 0x1c01b87f5001e 0x1f94000801d00ce 0x21bc00680668043))) (q (q (w 0x208c00080030aca 0x6c09480af002e 0xd2006c021065e 0x5e01b87f5023e) (w 0x1f3a00dc00d0fcd 0x1fcc06d8dbf0246 0x6c08f87f50043 0x7400787eb006e)) (q (w 0x2e1c26a81108047 0x16fc5f3862903de 0x344198837002a 0x3c02080230826) (w 0x560018001003a 0x7400a8017000d 0x5600180410046 0x6c3f981090fd9))))))) (q (q (q (q (q (w 0x17bc0374017802a 0x1fb40238a7b0c52 0x47c00f85bf0c3e 0x34007801b000a) (w 0x1600b8015003a 0x74002844d00cd 0x360018040800b 0x743f680190065)) (q (w 0x26c3338ba0802b 0x843448e2b0a7a 0x1f3c383831f164e 0x36fc3f384970fe2) (w 0x1fac01b87f51bf2 0x1fbc3f2800f0fda 0x5400e8001000a 0x1f9c0458020802f))) (q (q (w 0x1fb43f580370fea 0x5400b801d001e 0x563f980030082 0x271c35e89ed0f9d) (w 0x1fc428c8c930d2e 0x1fd43f787e51bf2 0x140038705006e 0x5400e800d0002)) (q (w 0x8ec4928196802f 0x5f40e185df0422 0x1abc2798e4102ae 0x38ac37c83b50cca) (w 0x1c14057860508da 0x1fc200cc0051566 0x79400380190096 0x3407e87f50fde)))) (q (q (q (w 0x5400b801d0e0a 0x1ec3f8400d8002 0x1f9c00380051bf2 0x400e87ef0fca) (w 0x1fcc00a800d0026 0xccc09786fa801b 0x4005401390a2 0x104c1138be70006)) (q (w 0x3ad2005c0050fda 0x2f9c413804300a2 0x140068413044e 0x1fb4004800b0002) (w 0x2f9c008400b801a 0x342098227065e 0x1fb40058293000a 0x2600180410012))) (q (q (w 0x1fd403880a30039 0x3ae46fc80128017 0x18e411385bf1c6e 0x7c3f280050016) (w 0x104004800d000e 0x4e400240078006 0x1b52003c007001a 0x1fb42098be7042e)) (q (w 0x3c3f580370fea 0x1fbc0068041003a 0x260008003000a 0x8a41be81410f9d) (w 0x1fc4384831f0d12 0x1fd46fc85190fce 0x1fac0048041006e 0x1fbc006801d001e))))) (q (q (w 0x40018005000e 0x3cc02387ce8003 0x2400087e70452 0x3c3f580370fea) (w 0x104003800d003a 0x942268003000a 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h14 h15 h28 h30 h36 h44 h52 h58 h60 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1158 85),Z2009,(R Z2830 u53 53)⟩,⟨(R u79 Z346 79),Z1325,Z2205,(R u57 Z3012 57)⟩,⟨(R u79 Z753 79),Z1560,Z2399,Z3293⟩,⟨Z982,(R u36 Z1774 36),(R Z2589 u122 122),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,Z2047,Z2862⟩,⟨(R u1 Z420 1),(R (R Z1364 u28 28) u155 155),(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨(R (R Z802 u12 12) u15 15),(R u79 Z1591 79),Z2425,Z3322⟩,⟨Z1026,(R u36 Z1831 36),Z2641,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1221,(R u121 Z2093 121),Z2908⟩,⟨Z479,Z1422,Z2332,Z3186⟩,⟨(R Z908 u17 17),Z1643,Z2467,Z3446⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),Z2765,Z3823⟩⟩,⟨⟨⟨Z173,Z4140,Z173,Z173⟩,(R u57 Z1251 57),Z2158,(R u121 Z2937 121)⟩,⟨Z558,(R u85 Z1493 85),Z2356,Z3231⟩,⟨Z945,(R u36 Z1727 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩,⟨(R u85 Z1110 85),(R u37 Z1961 37),Z2796,(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2019,Z2839⟩,⟨(R Z376 u136 136),(R Z1336 u122 122),Z2218,(R u121 Z3036 121)⟩,⟨(R u79 Z768 79),(R Z1574 u15 15),Z2409,Z3300⟩,⟨Z989,Z1785,Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,Z2057,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z443 65),Z1372,(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨Z823,Z1597,Z2429,Z3328⟩,⟨Z1035,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2645,Z3755⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1225,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨(R (R Z507 u76 76) u78 78),(R (R Z1445 u76 76) u124 124),(R u14 Z2339 14),Z3199⟩,⟨Z924,Z1650,Z2474,Z3489⟩,⟨(R u21 Z1079 21),(R u101 Z1933 101),Z2769,Z3866⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4147,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R u121 Z2941 121)⟩,⟨(R u79 Z660 79),Z1533,Z2367,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z957 u17 17),Z1732,Z2548,Z3546⟩,⟨Z1129,(R u37 Z1972 37),(R Z2802 u117 117),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,Z2025,Z2849⟩,⟨Z403,(R Z1340 u122 122),Z2222,(R u121 Z3040 121)⟩,⟨(R u79 Z774 79),(R u79 Z1582 79),Z2414,Z3310⟩,⟨Z1001,Z1810,(R (R Z2615 u52 52) u179 179),Z3665⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,Z1213,(R Z2063 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z455,Z1384,(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨Z897,Z1614,Z2450,Z3372⟩,⟨Z1039,(R u101 Z1891 101),Z2680,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1231,Z2135,(R u57 Z2924 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1467 21),Z2343,(R Z3206 u122 122)⟩,⟨Z929,Z1656,Z2480,Z3500⟩,⟨(R u21 Z1086 21),(R u101 Z1937 101),(R Z2777 u53 53),Z3900⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4163,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1288,Z2181,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u14 Z678 14),Z1544,(R Z2379 u78 78),Z3257⟩,⟨Z968,Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3560⟩,⟨(R u21 Z1140 21),(R u101 Z1986 101),Z2811,(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1191,Z2031,(R Z2855 u117 117)⟩,⟨(R u1 Z408 1),Z1355,(R (R (R Z2275 u76 76) u100 100) u124 124),(R u57 Z3106 57)⟩,⟨(R u14 Z791 14),Z1586,(R u79 Z2418 79),Z3317⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z1815 u97 97) u100 100),Z2626,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,(R u57 Z2074 57),Z2898⟩,⟨Z469,Z1391,(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z901,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),(R (R Z2698 u100 100) u124 124),Z3816⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4133,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1239 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z554,(R u85 Z1482 85),(R u14 Z2347 14),Z3211⟩,⟨Z941,(R u36 Z1723 36),Z2486,Z3506⟩,⟨(R u85 Z1106 85),(R u101 Z1941 101),Z2792,Z3908⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),Z1553,Z2387,Z3261⟩,⟨Z972,(R u36 Z1770 36),Z2580,Z3612⟩,⟨(R u21 Z1144 21),(R u101 Z1996 101),Z2815,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1159 85),Z2011,(R Z2832 u53 53)⟩,⟨(R Z349 u69 69),Z1326,Z2211,(R u57 Z3013 57)⟩,⟨(R u79 Z755 79),Z1562,(R Z2404 u15 15),Z3294⟩,⟨(R Z983 u81 81),(R u36 Z1775 36),(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,Z2051,Z2863⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨(R u79 Z811 79),Z1592,(R u79 Z2426 79),Z3323⟩,⟨Z1029,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2642,Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,(R u121 Z2096 121),Z2909⟩,⟨Z495,Z1425,(R u14 Z2333 14),Z3188⟩,⟨Z920,Z1644,Z2468,Z3470⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),Z2766,Z3824⟩⟩,⟨⟨⟨Z179,Z4141,Z179,Z179⟩,(R Z1256 u17 17),Z2161,(R u121 Z2938 121)⟩,⟨(R Z562 u76 76),Z1496,Z2358,(R (R Z3232 u64 64) u191 191)⟩,⟨Z946,(R u36 Z1728 36),(R u121 Z2516 121),Z3524⟩,⟨(R u85 Z1111 85),(R u37 Z1969 37),Z2797,(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u36 Z2022 36),Z2840⟩,⟨Z400,(R Z1337 u122 122),Z2219,(R u121 Z3037 121)⟩,⟨(R u79 Z771 79),(R Z1577 u15 15),Z2411,Z3304⟩,⟨Z990,(R Z1791 u33 33),Z2607,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,(R Z2058 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z447 65),Z1373,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨Z883,(R u79 Z1598 79),Z2435,Z3351⟩,⟨Z1036,(R u37 Z1873 37),Z2646,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1226,(R Z2112 u97 97),(R u57 Z2921 57)⟩,⟨Z512,(R (R Z1446 u76 76) u124 124),Z2340,Z3200⟩,⟨Z925,Z1653,Z2475,Z3491⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),Z2770,Z3868⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4150,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1537,Z2369,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z959 u17 17),(R Z1737 u33 33),Z2560,Z3547⟩,⟨(R u21 Z1130 21),(R u37 Z1974 37),(R Z2803 u117 117),(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,(R u36 Z2028 36),Z2850⟩,⟨Z404,Z1341,Z2250,(R u121 Z3041 121)⟩,⟨(R u79 Z775 79),Z1583,(R u79 Z2415 79),(R Z3312 u124 124)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1811,(R (R Z2616 u52 52) u179 179),Z3666⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,Z1214,Z2064,Z2887⟩,⟨Z459,Z1388,(R u101 Z2313 101),(R Z3155 u117 117)⟩,⟨Z898,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩,⟨Z1040,(R u101 Z1895 101),Z2686,Z3774⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1233,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1470 u30 30) u157 157),(R u14 Z2344 14),(R Z3207 u122 122)⟩,⟨(R Z930 u81 81),Z1657,Z2482,Z3501⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),(R Z2778 u53 53),Z3901⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4164,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1296,Z2183,Z2999⟩,⟨(R u14 Z682 14),(R Z1547 u78 78),Z2382,Z3258⟩,⟨Z969,(R (R Z1760 u97 97) u100 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3608⟩,⟨(R u21 Z1141 21),(R u101 Z1987 101),Z2812,(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1193,Z2035,(R Z2856 u117 117)⟩,⟨(R u1 Z414 1),Z1358,Z2276,(R u57 Z3111 57)⟩,⟨(R u14 Z792 14),(R u79 Z1587 79),Z2420,Z3318⟩,⟨Z1017,(R u36 Z1819 36),Z2627,Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,(R u57 Z2076 57),Z2901⟩,⟨(R u14 Z476 14),Z1392,Z2325,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z903,Z1633,Z2462,Z3427⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),(R (R Z2699 u100 100) u124 124),Z3817⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4134,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u57 Z1242 57),Z2152,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u79 Z555 79),(R u85 Z1487 85),(R u14 Z2348 14),Z3225⟩,⟨Z942,(R u36 Z1724 36),Z2487,Z3517⟩,⟨(R u85 Z1107 85),Z1958,Z2793,Z3910⟩⟩,⟨⟨Z336,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R u14 Z696 14) u30 30) u142 142),Z1554,Z2388,Z3262⟩,⟨Z979,(R u36 Z1771 36),Z2583,Z3613⟩,⟨(R Z1154 u151 151),(R u101 Z1997 101),Z2823,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4027,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1166 85),(R u36 Z2016 36),Z2837⟩,⟨Z353,Z1328,Z2214,(R u57 Z3014 57)⟩,⟨(R u79 Z756 79),Z1566,(R Z2406 u15 15),Z3298⟩,⟨(R Z985 u81 81),Z1782,(R Z2592 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1199,Z2052,Z2869⟩,⟨(R u65 Z437 65),(R (R Z1366 u28 28) u155 155),(R u37 Z2291 37),(R Z3129 u53 53)⟩,⟨(R u79 Z812 79),(R u79 Z1595 79),(R u79 Z2427 79),Z3325⟩,⟨Z1030,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2643,Z3753⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u121 Z2100 121),Z2910⟩,⟨Z505,Z1431,Z2335,Z3192⟩,⟨Z922,Z1646,Z2472,Z3471⟩,⟨Z1076,(R Z1931 u166 166),Z2767,Z3825⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4144,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u121 Z2939 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1527,Z2361,(R (R Z3233 u64 64) u191 191)⟩,⟨Z954,Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3525⟩,⟨(R u85 Z1112 85),(R u37 Z1970 37),Z2798,(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4034,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1171 85),(R u36 Z2023 36),Z2841⟩,⟨Z401,(R Z1338 u122 122),Z2220,(R u121 Z3038 121)⟩,⟨(R u79 Z772 79),(R Z1579 u15 15),(R u79 Z2412 79),Z3305⟩,⟨Z992,Z1808,Z2610,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1203,(R Z2060 u100 100),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u65 Z449 65),Z1375,(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨Z894,(R u79 Z1599 79),Z2437,Z3352⟩,⟨Z1037,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2674,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,Z2117,(R u57 Z2922 57)⟩,⟨Z528,Z1447,Z2341,Z3204⟩,⟨Z926,Z1654,Z2477,Z3495⟩,⟨(R u21 Z1082 21),(R u101 Z1935 101),Z2771,Z3871⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4152,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨(R u14 Z672 14),Z1539,Z2372,Z3251⟩,⟨(R Z962 u17 17),Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3550⟩,⟨(R u21 Z1131 21),(R Z1983 u167 167),(R Z2804 u117 117),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1188,(R u36 Z2029 36),Z2851⟩,⟨Z405,Z1352,(R (R (R Z2273 u76 76) u100 100) u124 124),(R Z3050 u124 124)⟩,⟨(R u79 Z776 79),Z1584,Z2416,(R Z3315 u124 124)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z1813 u97 97) u100 100),(R (R Z2618 u52 52) u179 179),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1215,(R u57 Z2067 57),Z2888⟩,⟨(R u14 Z465 14),Z1389,(R u101 Z2316 101),Z3158⟩,⟨Z899,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3422⟩,⟨Z1041,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2694 u100 100) u124 124),Z3810⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,Z1234,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u79 Z550 79),(R u85 Z1475 85),(R u14 Z2345 14),(R Z3209 u122 122)⟩,⟨(R Z932 u81 81),Z1658,Z2484,Z3503⟩,⟨(R u85 Z1104 85),(R u101 Z1939 101),Z2790,Z3902⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4167,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2188,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u14 Z684 14),(R Z1550 u78 78),Z2383,Z3259⟩,⟨Z970,(R (R Z1761 u97 97) u100 100),Z2573,Z3610⟩,⟨(R u21 Z1142 21),(R u101 Z1988 101),Z2813,(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1194,Z2045,(R Z2858 u117 117)⟩,⟨(R u1 Z415 1),(R (R Z1362 u28 28) u155 155),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨(R u14 Z793 14),Z1588,(R u79 Z2421 79),Z3319⟩,⟨Z1020,(R u36 Z1822 36),Z2630,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1219,(R u57 Z2080 57),Z2906⟩,⟨(R u14 Z477 14),Z1393,Z2329,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z904 u17 17),Z1637,Z2465,Z3430⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z2753,Z3820⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4137,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1245 57),Z2154,(R u121 Z2935 121)⟩,⟨(R u79 Z556 79),(R u85 Z1488 85),(R u14 Z2349 14),Z3227⟩,⟨Z943,(R u36 Z1725 36),Z2488,Z3519⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),Z2794,Z3914⟩⟩,⟨⟨(R u79 Z343 79),Z1319,(R (R Z2194 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨(R u79 Z751 79),Z1557,Z2390,Z3263⟩,⟨Z980,(R u36 Z1772 36),Z2586,Z3632⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),Z2824,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R u36 Z2017 36),Z2838⟩,⟨Z370,Z1331,Z2217,(R u57 Z3015 57)⟩,⟨(R u79 Z757 79),Z1571,(R Z2408 u15 15),Z3299⟩,⟨(R Z988 u81 81),Z1783,(R Z2593 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,Z2053,Z2875⟩,⟨(R u65 Z441 65),Z1369,(R u37 Z2296 37),(R u121 Z3132 121)⟩,⟨(R u79 Z813 79),(R u79 Z1596 79),(R u79 Z2428 79),Z3327⟩,⟨Z1033,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2644,Z3754⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1224,(R u121 Z2102 121),Z2911⟩,⟨(R (R Z506 u76 76) u78 78),(R (R Z1444 u76 76) u124 124),(R u14 Z2336 14),Z3193⟩,⟨Z923,Z1648,Z2473,Z3488⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),Z2768,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4146,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R u121 Z2940 121)⟩,⟨(R u79 Z657 79),Z1530,Z2366,(R (R Z3234 u64 64) u191 191)⟩,⟨Z956,Z1730,Z2541,Z3545⟩,⟨Z1128,(R u37 Z1971 37),Z2799,(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z1180,(R u36 Z2024 36),Z2842⟩,⟨Z402,(R Z1339 u122 122),Z2221,(R u121 Z3039 121)⟩,⟨(R u79 Z773 79),Z1580,Z2413,Z3306⟩,⟨Z995,Z1809,Z2613,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,(R Z2062 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z450 65),Z1381,(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨Z896,Z1606,Z2439,Z3359⟩,⟨Z1038,(R u101 Z1889 101),Z2677,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1230,Z2124,(R u57 Z2923 57)⟩,⟨Z532,(R u21 Z1462 21),(R u14 Z2342 14),(R Z3205 u122 122)⟩,⟨Z927,Z1655,Z2478,Z3496⟩,⟨(R u21 Z1083 21),(R u101 Z1936 101),(R Z2776 u53 53),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4153,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R Z1282 u81 81),Z2170,(R u121 Z2944 121)⟩,⟨(R u14 Z675 14),Z1541,(R Z2377 u78 78),Z3252⟩,⟨Z967,Z1757,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3551⟩,⟨(R u21 Z1133 21),(R u101 Z1985 101),Z2806,(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1189,(R u36 Z2030 36),Z2852⟩,⟨Z406,Z1353,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3105⟩,⟨Z777,(R u79 Z1585 79),(R u79 Z2417 79),(R Z3316 u124 124)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z1814 u97 97) u100 100),(R (R Z2619 u52 52) u179 179),Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,(R u57 Z2070 57),Z2897⟩,⟨(R u14 Z466 14),Z1390,(R u101 Z2320 101),Z3166⟩,⟨Z900,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u21 Z1044 21),Z1905,(R (R Z2697 u100 100) u124 124),Z3813⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4132,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u79 Z551 79),(R u85 Z1481 85),Z2346,(R Z3210 u122 122)⟩,⟨Z936,Z1712,Z2485,Z3505⟩,⟨(R u85 Z1105 85),(R u101 Z1940 101),Z2791,Z3903⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),(R Z1551 u78 78),Z2385,Z3260⟩,⟨Z971,Z1765,Z2579,Z3611⟩,⟨(R u21 Z1143 21),(R u101 Z1995 101),Z2814,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1195,Z2046,Z2859⟩,⟨(R u1 Z417 1),(R (R Z1363 u28 28) u155 155),(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨Z797,(R u79 Z1589 79),(R u79 Z2424 79),Z3321⟩,⟨Z1024,(R u36 Z1825 36),Z2639,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,(R Z2086 u33 33),Z2907⟩,⟨(R u14 Z478 14),Z1421,Z2330,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z906 u17 17),Z1642,Z2466,Z3445⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),Z2764,Z3821⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4139,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1248 57),Z2156,(R u121 Z2936 121)⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),Z2350,Z3228⟩,⟨Z944,(R u36 Z1726 36),(R u57 Z2490 57),Z3521⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),Z2795,Z3917⟩⟩,⟨⟨Z345,Z1320,(R (R Z2195 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨(R u79 Z752 79),Z1558,Z2394,Z3292⟩,⟨Z981,(R u36 Z1773 36),(R Z2588 u122 122),Z3635⟩,⟨(R u85 Z1157 85),(R u101 Z2000 101),(R Z2829 u53 53),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
