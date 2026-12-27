import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 1098999269653364932) (lf 141304291885280)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 140202833862875) (lf 3293515)) (node (lf 6241345557) (lf 17114325175) (lf 1908841) (lf 139650191573046)) (node (lf 127005338443943) (lf 5436448837) (lf 1040503) (lf 127005338443943))) (node (node (lf 13221568645) (lf 106114751783081) (lf 1108003719927611542) (lf 3211535)) (node (lf 3556941843) (lf 4094124085) (lf 53332690051105) (lf 3309933)) (node (lf 4362346513) (lf 869299194305052832) (lf 139104127590573) (lf 123159664394326)) (node (lf 468400752277356552) (lf 1695823) (lf 2056315) (lf 468400752277356552))) (node (node (lf 13355786375) (lf 12148170899) (lf 53332555817045) (lf 3309863)) (node (lf 47832446984211) (lf 106115557138605) (lf 6913040483) (lf 105562780467216)) (node (lf 55528894308389) (lf 125908377247941) (lf 1007735) (lf 138553901154406)) (node (lf 1532079) (lf 16040714383) (lf 68727664902204) (lf 1532079))) (node (node (lf 11342585993) (lf 34638307680279) (lf 139103322218709) (lf 3277119)) (node (lf 14429642887) (lf 11732696719620923932718) (lf 9003074083391570215076) (lf 139649252048936)) (node (lf 1026915284316102788) (lf 14027382981) (lf 2023651) (lf 1026915284316102788)) (node (lf 12684992653) (lf 6107619411) (lf 572024230805094494) (lf 12684992653)))) (node (node (node (lf 1106053) (lf 16040583343) (lf 9003002017000365523092) (lf 3162371)) (node (lf 1204243) (lf 8254906427) (lf 15101321431) (lf 3342673)) (node (lf 6241624097) (lf 35738356260897) (lf 7047258153) (lf 125357211287616)) (node (lf 127005875364007) (lf 7315497029) (lf 8523800679) (lf 127005875364007))) (node (node (lf 11074183301) (lf 106114751733905) (lf 6376104027) (lf 3293463)) (node (lf 5704425477) (lf 4362575925) (lf 53332622934048) (lf 3309935)) (node (lf 1297089473536073744) (lf 1153027620096835744) (lf 138554371571884) (lf 138552827412566)) (node (lf 792726454291169416) (lf 6375989319) (lf 8523833435) (lf 792726454291169416))) (node (node (lf 13355901063) (lf 32988906012708) (lf 53332555767885) (lf 3260715)) (node (lf 1237139) (lf 864795044787683500) (lf 59930162520133) (lf 1179664)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 1007699) (lf 139654889193596)) (node (lf 7315267629) (lf 1513254010252525584) (lf 141304224653533) (lf 7315267629))) (node (node (lf 112161729937549) (lf 531458844581576742) (lf 1826911) (lf 3227973)) (node (lf 87970997764232) (lf 140200686117051) (lf 56631493189671) (lf 126455917625396)) (node (lf 25841275035655) (lf 114362498449544) (lf 2056403) (lf 25841275035655)) (node (lf 3288719399) (lf 14295916691) (lf 572022031244836926) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 26941189333009) (lf 531476438915366982) (lf 3252619)) (node (lf 3025491222364862709779) (lf 16845873339) (lf 140202699612375) (lf 3342687)) (node (lf 414364153214615564) (lf 35738289143856) (lf 15638241449) (lf 139650862661696)) (node (lf 1035927981531652230) (lf 14832771277) (lf 7986798647) (lf 1035927981531652230))) (node (node (lf 1105927) (lf 3691421747) (lf 8255135771) (lf 3195173)) (node (lf 14295408787) (lf 8389140541) (lf 123710025113761) (lf 3187075)) (node (lf 15100813457) (lf 1459212463857246212) (lf 1648378493358686254) (lf 1835104)) (node (lf 1044931881915957384) (lf 6375989263) (lf 16980599003) (lf 1044931881915957384))) (node (node (lf 1188959098322862084) (lf 846776247694688404) (lf 8389402717) (lf 3211569)) (node (lf 1499287) (lf 35738356244535) (lf 486445941139456068) (lf 100066832859176)) (node (lf 99517145063557) (lf 14430101703) (lf 679987) (lf 99517145063557)) (node (lf 3984766962290204639244) (lf 15101206733) (lf 9445872513900345131196) (lf 3984766962290204639244))) (node (node (lf 11745239183) (lf 105015642742935) (lf 69825498701911) (lf 3211591)) (node (lf 10738647176) (lf 12953575599) (lf 4353900032388126785574) (lf 105565330604086)) (node (lf 56627600613383) (lf 647245) (lf 1728691) (lf 56627600613383)) (node (lf 3154436111) (lf 1744981) (lf 9445881521099733975230) (lf 3154436111)))) (node (node (node (lf 4630814725) (lf 35737416605713) (lf 531476438915268630) (lf 3326211)) (node (lf 10403111059) (lf 1548349) (lf 14967038159) (lf 3309923)) (node (lf 999903581619568790) (lf 106115691421873) (lf 68726792429613) (lf 126458065109076)) (node (lf 26940786663433) (lf 13758931085) (lf 17114783927) (lf 26940786663433))) (node (node (lf 4764917767) (lf 3691405331) (lf 14698569883) (lf 3326245)) (node (lf 14295670933) (lf 8389107757) (lf 1153045214564941984) (lf 3342715)) (node (lf 1351717) (lf 13758931077) (lf 140203773255855) (lf 1867876)) (node (lf 483375) (lf 14966972615) (lf 2072701) (lf 483375))) (node (node (lf 11342520455) (lf 9002857884217955877012) (lf 123709890978005) (lf 3326259)) (node (lf 14429905047) (lf 69823350956079) (lf 9003074085041039229124) (lf 125355600674856)) (node (lf 125906229502117) (lf 14430036103) (lf 2007267) (lf 125906229502117)) (node (lf 15906250925) (lf 1728595) (lf 9445872510601273245884) (lf 15906250925))) (node (node (lf 26940249612297) (lf 1107986125593821334) (lf 12913153249393756520526) (lf 3342663)) (node (lf 14698373275) (lf 140200551866551) (lf 8781695141208057757862) (lf 125356540198966)) (node (lf 10847144907794660253702) (lf 1695949) (lf 16980549813) (lf 10847144907794660253702)) (node (lf 4058562945784431820814) (lf 46734747664404) (lf 141304359002337) (lf 4058562945784431820814))))) (node (node (node (node (lf 155653) (lf 11745419407) (lf 990909030104334484) (lf 141304291885248)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 15101321435) (lf 3342667)) (node (lf 6241624091) (lf 17114325167) (lf 7047274597) (lf 116561118134336)) (node (lf 100616656707719) (lf 6241787981) (lf 974951) (lf 100616656707719))) (node (node (lf 10000375941) (lf 106114751783057) (lf 1108007568553853078) (lf 3244303)) (node (lf 5704425491) (lf 68723570860085) (lf 53332689952801) (lf 3342701)) (node (lf 6509830161) (lf 1153027620231151776) (lf 130307497500845) (lf 125358687682646)) (node (lf 92919941079177) (lf 5436465223) (lf 8523849851) (lf 92919941079177))) (node (node (lf 11208351879) (lf 12550856883) (lf 6510321755) (lf 3162411)) (node (lf 47832446984199) (lf 139101174472885) (lf 194620404039779) (lf 116557896908816)) (node (lf 55528088969221) (lf 125908377182341) (lf 974931) (lf 139653412798566)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 68727664771132) (lf 12483674284))) (node (node (lf 1187977) (lf 30239992635415) (lf 139103322218701) (lf 3326271)) (node (lf 14429905047) (lf 11732696719070832541742) (lf 9003074085041038983332) (lf 100067638165556)) (node (lf 1026919682631049348) (lf 15638077639) (lf 2023635) (lf 1026919682631049348)) (node (lf 15906349229) (lf 5839151123) (lf 572024230805094462) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 1098999269653250196) (lf 3187075)) (node (lf 1543675923) (lf 8254873627) (lf 140202833862863) (lf 3211615)) (node (lf 4093812749) (lf 35738356162593) (lf 15638257893) (lf 126456722931776)) (node (lf 127005875298439) (lf 5167947789) (lf 8523800663) (lf 127005875298439))) (node (node (lf 13221666949) (lf 797232803100295312) (lf 8255152219) (lf 3277083)) (node (lf 5704687637) (lf 68723839311925) (lf 436900847076114464) (lf 3342703)) (node (lf 1319057) (lf 1613893) (lf 1957999) (lf 139652339056726)) (node (lf 1044931881915957412) (lf 7449731143) (lf 8523833403) (lf 1044931881915957412))) (node (node (lf 13356032135) (lf 32988906012692) (lf 68725987057749) (lf 3309867)) (node (lf 12282159251) (lf 1135012671898730668) (lf 55531981545509) (lf 138548129792016)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 1007667) (lf 10773348927599370608644)) (node (lf 4094009381) (lf 15101206735) (lf 141304224653501) (lf 4094009381))) (node (node (lf 112161729912964) (lf 531458844581576726) (lf 53332690034775) (lf 3293509)) (node (lf 87970997764232) (lf 106115691372719) (lf 61029808136231) (lf 1474612)) (node (lf 56628003282983) (lf 127556637982856) (lf 2056371) (lf 56628003282983)) (node (lf 4228259887) (lf 14698602707) (lf 140204578824383) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 35737416622097) (lf 423386199232135190) (lf 3260675)) (node (lf 10134659219) (lf 12819325083) (lf 14967070935) (lf 3162467)) (node (lf 10805797015) (lf 35738289143840) (lf 128108541542568) (lf 117661971955796)) (node (lf 1384489) (lf 15906513101) (lf 7986667575) (lf 1384489))) (node (node (lf 1543577607) (lf 3959857203) (lf 4501428942933745877018) (lf 3227941)) (node (lf 117110136283283) (lf 4094074925) (lf 141302345474257) (lf 3195259)) (node (lf 15101075617) (lf 1459221259950268420) (lf 1648386740299874350) (lf 138553498501216)) (node (lf 1044931881915941000) (lf 14027448519) (lf 16980598971) (lf 1044931881915941000))) (node (node (lf 9731907719) (lf 1098981675319574692) (lf 68725718556749) (lf 3227955)) (node (lf 1761431) (lf 69823350956091) (lf 486445941139456036) (lf 105564391079976)) (node (lf 125906229469349) (lf 15503843527) (lf 549504032302579762) (lf 125906229469349)) (node (lf 11879686309) (lf 123709085556881) (lf 9445872513900345000124) (lf 11879686309))) (node (node (lf 13892722831) (lf 855784546461073558) (lf 69825498701903) (lf 3227975)) (node (lf 10738630792) (lf 140200686117039) (lf 4353927054535982366758) (lf 116560447045686)) (node (lf 56628540203047) (lf 745549) (lf 9224480056518695862450) (lf 56628540203047)) (node (lf 7449468967) (lf 51132995510293) (lf 9445881521099197104318) (lf 7449468967)))) (node (node (node (lf 9463472261) (lf 35737416572945) (lf 1108007568553951430) (lf 3350935)) (node (lf 14161207443) (lf 35738222026805) (lf 17114587351) (lf 3342691)) (node (lf 999903581619536014) (lf 106115557105825) (lf 1639370194458083372) (lf 1736788)) (node (lf 468400752277372964) (lf 15906611405) (lf 16577781975) (lf 468400752277372964))) (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 16846119067) (lf 3162407)) (node (lf 117110136283269) (lf 106115557187765) (lf 1153045214564843680) (lf 92368640737296)) (node (lf 29140078370853) (lf 15369674949) (lf 139654017630414) (lf 138553766936676)) (node (lf 163831125229612) (lf 16040714439) (lf 68727732019293) (lf 163831125229612))) (node (node (lf 9731907717) (lf 1098981675319459988) (lf 139103322218715) (lf 3162431)) (node (lf 12282159251) (lf 69823216705591) (lf 9003074085041039229092) (lf 126455112319016)) (node (lf 125905692565637) (lf 15503777927) (lf 2007251) (lf 125905692565637)) (node (lf 12684992677) (lf 5839167571) (lf 2089087) (lf 12684992677))) (node (node (lf 2951695233922430500872) (lf 1107989974220062870) (lf 12913288357932669026382) (lf 3162443)) (node (lf 119859250946194) (lf 17114325179) (lf 9076843046387410583718) (lf 126456051843126)) (node (lf 10847144912193109417990) (lf 1794255) (lf 16443547861) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 50583239688212) (lf 141304359002305) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 1098999269653364884) (lf 141304291655872)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 123710025162959) (lf 3178833)) (node (lf 4093911061) (lf 1581121) (lf 57731273498665) (lf 117660629778496)) (node (lf 127005875314855) (lf 7315529805) (lf 974935) (lf 127005875314855))) (node (node (lf 11074117765) (lf 106114751766697) (lf 9076798001593970114710) (lf 3211543)) (node (lf 46732801122323) (lf 8389107771) (lf 53332622934096) (lf 3211631)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 139104127393965) (lf 126458199326806)) (node (lf 97318121808009) (lf 6376005711) (lf 8389615707) (lf 97318121808009))) (node (node (lf 13355835527) (lf 12282388627) (lf 68725718605909) (lf 3195179)) (node (lf 1252030384766599174) (lf 139101174472877) (lf 15504023779) (lf 123154966773776)) (node (lf 55528894341157) (lf 1026937276964839556) (lf 974899) (lf 2064508)) (node (lf 3288703013) (lf 1712209) (lf 563017030879117372) (lf 3288703013))) (node (node (lf 11342585993) (lf 34638307581975) (lf 139103053717709) (lf 3350935)) (node (lf 118209782145159) (lf 106115691405495) (lf 1892455) (lf 105565196386356)) (node (lf 1368103) (lf 14027366537) (lf 2023603) (lf 1368103)) (node (lf 15906218125) (lf 14430150867) (lf 572024230804963390) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 1450033) (lf 1761367) (lf 3195139)) (node (lf 3422724115) (lf 4501284810151336230938) (lf 15101321423) (lf 3277151)) (node (lf 6241296397) (lf 35738221944865) (lf 128108608659625) (lf 1572928)) (node (lf 819750800968704134) (lf 7315628109) (lf 8523800631) (lf 819750800968704134))) (node (node (lf 13221798021) (lf 864788446912544912) (lf 6376087635) (lf 3211553)) (node (lf 46732801122309) (lf 4362575917) (lf 53332622835744) (lf 3252619)) (node (lf 1581217) (lf 55531042086981) (lf 69826438291535) (lf 125359358771296)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 13946306041455445753914) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 29140413874196) (lf 6510321749) (lf 3326251)) (node (lf 14429642899) (lf 1135011022429913260) (lf 59930430971973) (lf 139647641436176)) (node (lf 99517413531813) (lf 1468220762757849094) (lf 811091) (lf 99517413531813)) (node (lf 7315234853) (lf 14027448465) (lf 139104127525053) (lf 7315234853))) (node (node (lf 1216014783430647814) (lf 531454995955236886) (lf 69825498701915) (lf 3342661)) (node (lf 10738647188) (lf 12953575607) (lf 4353927054535982596166) (lf 138550545711156)) (node (lf 30239321546759) (lf 127557309087880) (lf 1859795) (lf 30239321546759)) (node (lf 7449485359) (lf 14430134419) (lf 9445881521099734106334) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 531476438915366934) (lf 3293443)) (node (lf 10403094675) (lf 16845889723) (lf 17114587355) (lf 3195235)) (node (lf 12819112087) (lf 35738289045536) (lf 1941613) (lf 123159530176596)) (node (lf 26940786663461) (lf 14832738501) (lf 17114783975) (lf 26940786663461))) (node (node (lf 4764803079) (lf 3557187603) (lf 14967087323) (lf 3260709)) (node (lf 12147925125) (lf 68723570810925) (lf 1153045214564942032) (lf 3219847)) (node (lf 15100813457) (lf 14295867589) (lf 140203773452495) (lf 139653010145376)) (node (lf 385069) (lf 14966989007) (lf 17114816731) (lf 385069))) (node (node (lf 11342520455) (lf 1098981675319574676) (lf 6241820749) (lf 3277107)) (node (lf 12282159239) (lf 35738356211759) (lf 468429893160960036) (lf 117659019165736)) (node (lf 125905424130181) (lf 13893165191) (lf 2023669) (lf 125905424130181)) (node (lf 12685025453) (lf 15101206673) (lf 9445872513899808129212) (lf 12685025453))) (node (node (lf 113811198713999) (lf 1107989974220161190) (lf 69825364451415) (lf 3260743)) (node (lf 1270064576834265106) (lf 17114341567) (lf 9076870068535266394310) (lf 117659958689846)) (node (lf 56628540137479) (lf 745551) (lf 16980549861) (lf 56628540137479)) (node (lf 4228243471) (lf 50583239802948) (lf 9445881518900173848766) (lf 4228243471)))) (node (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 999917328870719638) (lf 3178761)) (node (lf 14161240211) (lf 4362575931) (lf 17114587343) (lf 3178861)) (node (lf 999903581216882830) (lf 141300197728433) (lf 1639378441399271468) (lf 138552693194836)) (node (lf 468396903785332744) (lf 14832738445) (lf 16577781943) (lf 468396903785332744))) (node (node (lf 10134560903) (lf 12282405043) (lf 9224371956933029675162) (lf 3211559)) (node (lf 954862087049461892) (lf 139101174472891) (lf 1153045214430625952) (lf 98965710602256)) (node (lf 55528357437477) (lf 14295801989) (lf 131407076245678) (lf 139653278580836)) (node (lf 1433773) (lf 13893165199) (lf 68726792364093) (lf 1433773))) (node (node (lf 11342520453) (lf 1499191) (lf 139103053766869) (lf 3211583)) (node (lf 14429642899) (lf 69823216672815) (lf 8707908163813707907236) (lf 1376296)) (node (lf 125906229436549) (lf 127008023044231) (lf 2007219) (lf 125906229436549)) (node (lf 11611185293) (lf 6107603027) (lf 69827243532351) (lf 11611185293))) (node (node (lf 2951695242168969052172) (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 3195211)) (node (lf 2214813717) (lf 12819292335) (lf 9076870068535266164902) (lf 1490998)) (node (lf 100617059377319) (lf 14631420108) (lf 16443547829) (lf 100617059377319)) (node (lf 12819243183) (lf 121510330785941) (lf 141304358772929) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 12819226767) (lf 1098995421161226388) (lf 141304157438144)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 140202833862871) (lf 3293521)) (node (lf 6241394709) (lf 35738356260913) (lf 7047274537) (lf 123158187999296)) (node (lf 127004935774343) (lf 6241755205) (lf 974903) (lf 127004935774343))) (node (node (lf 13221601413) (lf 106114751766673) (lf 1794139) (lf 3277079)) (node (lf 3556941829) (lf 35738221977645) (lf 436900847076114464) (lf 3285391)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 130307430383788) (lf 1753174)) (node (lf 128104447385737) (lf 7449747535) (lf 8389615675) (lf 128104447385737))) (node (node (lf 11208417415) (lf 1482805) (lf 6241869909) (lf 3244331)) (node (lf 1252047976952643590) (lf 139100905971885) (lf 1876069) (lf 125353990062096)) (node (lf 55528894275589) (lf 1630279) (lf 1007715) (lf 2080894)) (node (lf 4094042157) (lf 53331750395921) (lf 68726725247036) (lf 4094042157))) (node (node (lf 1384585) (lf 279253416822489110) (lf 1135030266232520908) (lf 3178821)) (node (lf 10805764245) (lf 12953575611) (lf 61029808365639) (lf 123157382692916)) (node (lf 30239724216359) (lf 127557309087940) (lf 2056419) (lf 30239724216359)) (node (lf 1433647) (lf 14698586323) (lf 572024230268092478) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 35737416622121) (lf 52232641372183) (lf 3227907)) (node (lf 3422740499) (lf 12819341499) (lf 17114603743) (lf 3318163)) (node (lf 6241624085) (lf 292768064666468384) (lf 15638257833) (lf 138551351017536)) (node (lf 1035923583082487942) (lf 14027432133) (lf 7986798679) (lf 1035923583082487942))) (node (node (lf 7231862348606289805445) (lf 1466419) (lf 8255168603) (lf 3178789)) (node (lf 12147925139) (lf 68723839311917) (lf 53332488618016) (lf 3162491)) (node (lf 1843361) (lf 55531042021381) (lf 69826438291503) (lf 126458870415456)) (node (lf 1044928033423917192) (lf 7449862223) (lf 17114833147) (lf 1044928033423917192))) (node (node (lf 22541129293831) (lf 32988905898004) (lf 6510321741) (lf 3178801)) (node (lf 1237127) (lf 1564735) (lf 59930162274341) (lf 98967321215016)) (node (lf 95119098552453) (lf 1468229558850871302) (lf 811059) (lf 95119098552453)) (node (lf 7315365933) (lf 123709085573265) (lf 9445872513900345131228) (lf 7315365933))) (node (node (lf 9731956871) (lf 531458844581478422) (lf 53332690001999) (lf 3162439)) (node (lf 10067542152) (lf 140200686117047) (lf 4353927054535982596134) (lf 139650057355316)) (node (lf 56628540153895) (lf 127557309071496) (lf 1859763) (lf 56628540153895)) (node (lf 4228243495) (lf 981902380739747986) (lf 9445881521099734106302) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 531472590289027094) (lf 3318163)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 140202699579599) (lf 3228003)) (node (lf 999887088542466190) (lf 35738154827808) (lf 68726792429645) (lf 125358553464916)) (node (lf 22542605918217) (lf 15906480325) (lf 17114783959) (lf 22542605918217))) (node (node (lf 2617434119) (lf 3959873587) (lf 14832853147) (lf 3309861)) (node (lf 14295408773) (lf 8389107765) (lf 1013431976714698912) (lf 3309947)) (node (lf 15101075617) (lf 15369609413) (lf 140203773452463) (lf 126459138850916)) (node (lf 483373) (lf 16040730831) (lf 17114816699) (lf 483373))) (node (node (lf 1122439) (lf 1098977826827436180) (lf 8389369941) (lf 3309875)) (node (lf 14429642887) (lf 69823350956087) (lf 486445941139210276) (lf 123156577386536)) (node (lf 99517413499013) (lf 15503909063) (lf 2056437) (lf 99517413499013)) (node (lf 11879686285) (lf 1008921229322190992) (lf 9335178535360133824700) (lf 11879686285))) (node (node (lf 927837190414786694) (lf 1107989974220161174) (lf 69825364418639) (lf 3293511)) (node (lf 14698111123) (lf 12819325111) (lf 9076870068535266394278) (lf 123157516910646)) (node (lf 10846928735012546469894) (lf 181425459019852) (lf 16980549845) (lf 10846928735012546469894)) (node (lf 7449600047) (lf 50583239802900) (lf 9408965512754617893054) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 11215908654132681342992) (lf 1108007568553951382) (lf 3326217)) (node (lf 1220629) (lf 68723839311931) (lf 1843297) (lf 3244397)) (node (lf 1318945) (lf 141300197728417) (lf 139104127590605) (lf 139652204838996)) (node (lf 468400752277372936) (lf 8707854109071898083468) (lf 16577650871) (lf 468400752277372936))) (node (node (lf 11208302727) (lf 12550840499) (lf 1810525) (lf 3227943)) (node (lf 1237015) (lf 139100906021045) (lf 1859683) (lf 100065222246416)) (node (lf 29139809902597) (lf 15369543813) (lf 139654017433774) (lf 1884262)) (node (lf 1532077) (lf 16040845519) (lf 68727664902236) (lf 1532077))) (node (node (lf 1122437) (lf 34638307680295) (lf 123709890928845) (lf 3244351)) (node (lf 118209782145171) (lf 11732417495893935570990) (lf 9003056068993060733092) (lf 138549740404776)) (node (lf 810742502202318980) (lf 1035945575865442438) (lf 2056439) (lf 810742502202318980)) (node (lf 15906218149) (lf 5704933395) (lf 69826438225983) (lf 15906218149))) (node (node (lf 114910844690577) (lf 4228358203) (lf 123710025195735) (lf 3244363)) (node (lf 4093911067) (lf 140200551833775) (lf 9076870067985174806694) (lf 138550679928886)) (node (lf 96218610196615) (lf 1679437) (lf 16443416757) (lf 96218610196615)) (node (lf 16040468655) (lf 121510330671253) (lf 141304224555201) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce139856504f5 0x946128855d04b5 0x179213dc23d04ed 0xf6c20a474b8b46) (w 0x16fc2a483f48e9b 0xba417981c28e9f 0x150c2a485e485d3 0x10642a184128ea3)) (q (w 0x17642ab85d48827 0x13c42a7826c8833 0x13742ac84e28a87 0xb740b3826889bb) (w 0x18bc32381490376 0x1824307860b0c22 0x1da271c58d000e 0x15bc27b45d58416))) (q (q (w 0x152c13545d98aca 0x1234241837c8ea7 0x15142a884148eab 0x102c2ad84028eaf) (w 0x102e118826a8807 0x1d662bb85af0b9d 0x107a3adc3db07ed 0x1d7e069875d8b2e)) (q (w 0x3a3b0c5a30b85 0x1d960648763819e 0x107620e85630845 0x101a211c48506a2) (w 0x1da605d8767867a 0x1dae39981330e1d 0x70a3b6c12f01e1 0x3c2173c2e705e2)))) (q (q (q (w 0x17ec2e942f1825a 0x2e4202476f8b5e 0x1dce35a867c8ee3 0x1dba3bac5af0ba5) (w 0x12e23bbc2c30af2 0x1dee24787798bfa 0x17e42d782c70ba5 0x4bc17887068efb)) (q (w 0xc04139477f81e2 0x166418082768f03 0x1e161ab84fa8f07 0x3d6218828b01e9) (w 0x1782145c3570841 0x8c412644318b46 0x1e26244841e8f0f 0x10023c5c5490bc1))) (q (q (w 0x168c2f1478d866a 0x1e462d785d08f1f 0x10723b8c57f0ee1 0xb5c2f2479386b2) (w 0x1dd62fc87748f2b 0x9a23cbc2250385 0x100a0f8c1f503e2 0x11a425541f5866a)) (q (w 0x1b8c05c86f28957 0x185e30b86288f33 0x18a637780b90e3d 0x1c6a3cdc5810bc9) (w 0x1a023cec6eb0172 0x6ec1bb864b0d1e 0x1e861ac800e8f3f 0x174a3d1c2cf04ed))))) (q (q (q (q (w 0xbd419347a58586 0x186c32647a7825a 0xf94202464d8376 0x1eae2cc82768f53) (w 0xfe23d6c18304e5 0x153c26a47af87b6 0x1d7e24d875e8f63 0x1ece1b5838f06d9)) (q (w 0x3a3dac1d30385 0xbe40e147b7848a 0x1b9c09b86e485f3 0x1c8409b87048f73) (w 0x1ef628a84188f77 0x10723dfc47f0f25 0x16a42f247c18912 0x1f162d8843c8f87))) (q (q (w 0x9e23e3c12d01d1 0x15441fc47c98b32 0x192e32581ba8f97 0x1f36097848f0975) (w 0x1f3e28781870361 0x9e2116c1d30459 0x6142ce835b0f6e 0x6bc17f822c8fa3)) (q (w 0x9e2116c2730362 0xadc2e147d38b3e 0x3aa3ebc4510fab 0x10fc2e147d980c6) (w 0x163416b82688fb7 0x1f7e2a8824a8fbb 0x14c41bb87730d49 0x1f8e2d785ec8fc3)))) (q (q (q (w 0x191c3f2c6ad0c1d 0x77c29447e7800e 0x70a3f4c4d909be 0x19fa3f5c2bf058e) (w 0x1f961bb80070fca 0x9223f6c2b10b85 0x1ab433f47ef8462 0x162c23884108fe3)) (q (w 0x1fd628f84d88fe7 0x16343fbc23104d1 0x186630d86188ff3 0x186e1fa854d09a1) (w 0x95417b81db0385 0x1fee11e827b04ae 0x13623fec2430ae5 0x66a3ffc3f50656))) (q (q (w 0x90c0e148018282 0xf6c2c584109007 0x201e2d185be900b 0xfda3fcc2d70ff1) (w 0x202e22688098156 0x20361ed85930821 0x1a407c5b70385 0xfda307c6110c1e)) (q (w 0x170a308c24d0aa2 0xe242df48118556 0x62440182769027 0x205e11e8252902b) (w 0x6ea40cc1810385 0x152c12547e78fce 0x6ea408c8110556 0x19fc1bb46478c8e)))))) (q (q (q (q (q (w 0x206e15d81c28cff 0x20761fa85490b85 0x136a0edc1db04a9 0xcac1fc481f8a42) (w 0x208e2a585e49043 0x18263058609000d 0xfda305c2ed0641 0x11342544825889a)) (q (w 0x20162388804904f 0x17ba414c0bf0825 0x1514133482b8b5e 0xd0c26f426784de) (w 0x20b618085f684df 0x92c417c54b0b85 0x20ce11782769063 0x1b5636a84710dc1))) (q (q (w 0x20d61f482450ae5 0x20de37881850da5 0x2ac41cc44d0eb5 0x1e562c687949077) (w 0x20f615b80ab0495 0x1a2a41fc3e5083d 0x11f43b9c3770ee6 0x2106101807688fb)) (q (w 0xc5a421c06701e5 0x152420848458436 0x206e160881a908f 0x101a424c32b0805) (w 0x153c269484b87ca 0x1d6a427c24d109b 0x214e055885188ae 0x17442b581d304a5)))) (q (q (q (w 0x115c1fb485583b2 0xfac23f841a90af 0xca40e9825090b3 0x217624785f090b7) (w 0x170a42fc4c109dd 0x94a430c5a308ae 0x218e0df823f02c2 0x2196024804b04f1)) (q (w 0x13c2433c3bb0a7d 0x131427b48698a9a 0x2194100818e90d7 0x364210827904ee) (w 0x21be1e884bc90db 0xd1c27f487188c6 0x7407648738a56 0x15ac12a487581e2))) (q (q (w 0xfe421f809f0ba6 0x62413a487787ea 0x21ee1ec841690f3 0xda2434c869082d) (w 0x16043a5487d8656 0x9c4023818c90ff 0x7f43da418d8402 0x1ed602084fa84e3)) (q (w 0x95412d823f04e1 0x16143a6425b8652 0x220e05c84069103 0x22162ac856f04a5) (w 0x221e2ac856f04ad 0x107230cc619000d 0x142439c4889890e 0xbe617f82f89117))))) (q (q (q (q (w 0x22362be815d04ad 0x17bc447c20504e9 0x22462cc85af05fe 0x8f413d820104f1) (w 0x21e62ce88788403 0x1042449c59d04f5 0xa644304895868e 0x22661ad836c912f)) (q (w 0x1d720edc1db04ad 0x86c364475d890e 0x9cc101811a9137 0x7ec139489d85fa) (w 0x228617c827a913f 0x1fea451c4c109e1 0x166445047fb8402 0xbbc2cc827a9143))) (q (q (w 0xf0e03983c2914b 0x224611e88910fd5 0x95c203833b02c1 0x4cc1738326914f) (w 0x22ae23084049153 0x70a456c1ff101d 0x215a457c2c5057a 0x70416648b18156)) (q (w 0x7fc41542cd837a 0x227c19348b3915e 0xbb4139489f85d6 0xddc3f88668916b) (w 0x3443c147f18666 0x159c27048b7847a 0x70c17d85f08acf 0x96c19148b9901e)))) (q (q (q (w 0x157c2fa425b8586 0x215c3a245f38be6 0x940ee81608beb 0x17561e085d49177) (w 0x1df2420c0431081 0x1643e7477d8af2 0x207e2ba881e8f9f 0x220a137c57b04dd)) (q (w 0xb1c42a48838afe 0x20562ce881490ab 0x21da18ec31d1165 0x185400348778af2) (w 0x183630680068c2b 0x6ea003c613000d 0x19140dd46138c86 0x6ee32481ba8c87))) (q (q (w 0x8ea322c6530475 0x195c11d46498caa 0x8ee32c823a8ca7 0xdda32ac67b06ed) (w 0x1a041bb46578cfa 0xdde34183768cb3 0x130a33dc6970985 0x1a54261467d8d36)) (q (w 0x1a0e34c84c28d03 0x16b2261c6930985 0x1acc2d646938d72 0x1a5e35b85ac8d2b) (w 0x196a2d6c6af0b59 0x1ac431d465b8d62 0x19be358866e8c77 0x1952309c6b10c25))))))) (q (q (q (q (q (q (w 0x1ac426146558d62 0x16b635885ac8987 0x1832318c6b50c61 0x1ad4321460d8d6a) (w 0x195e35a86568c87 0x1a52340c6b50d01 0x1ab431946958d6a 0x18fe356863e8c67)) (q (w 0x19ca334c6ad0cd1 0x1ab432246738d5a 0x19ee356867a8c8b 0x19d231ac6a70c69) (w 0x1a9c00346758d4e 0x6ee35381ba800f 0x19da335c68f0cd5 0x1a3c34346778d1e))) (q (q (w 0x185634786148d0f 0x198a32cc68f0cb1 0x199431c46638cca 0x187e332861e8c73) (w 0x215211dc6650475 0x205413946658af2 0xc6618c831c8d1f 0x213a18ec59f10d9)) (q (w 0x145427046998282 0x10fc2b6869b8b8e 0x1a9e2bd8403080e 0x922356c14109ad) (w 0x3a357c1410f62 0x8cc3f346b1867a 0x92c09f86b3846a 0x7c0b046b5849e)))) (q (q (q (w 0x3a00fc25703b6 0x1ae606a86b78196 0x13ea3d8c2a9062d 0x213e0c288158b3a) (w 0x149c42ac1e30ba5 0x6bc0e9816290db 0x1f3e0c3850f0f9e 0x16dc0ed82cb04a9)) (q (w 0x8c412542cb8ad6 0x22f617c87aa9167 0x3a45fc0ab07f1 0x230e05888c1816e) (w 0x13540e483890f3d 0x54412b48c589a6 0xb2e2ab82ca918f 0x173a464c5030e7d))) (q (q (w 0xfa4007486d90da 0x75445648cb8ee2 0x50412448ad8be6 0xc641798326919b) (w 0xcac2044319915e 0xc6618c83228813 0x218c11f802904a5 0x19940fe81c310c7)) (q (w 0x199612d83290646 0x94c1cd81df0a4d 0x157c2b285d10ba6 0x1f2e3e5824a919f) (w 0x23460b581710fcd 0x1992469c5af0be1 0x582332c2c30af2 0x94c12a802903be))))) (q (q (q (q (w 0x77e20c85d30ad6 0x218e11f886304a9 0x88e11382230385 0x10ca113c46d0f85) (w 0x15a421044338b52 0x23560b7885e8f87 0x154a46bc23904d5 0x11041fa48d98992)) (q (w 0x11b623684a891b7 0x234a46ec17b0335 0xbd438048df8b2e 0x1cc04248e185da) (w 0x126c17a88de91c7 0x110c23648df8bf6 0x23960e9816088db 0x13c21ccc39900d5))) (q (q (w 0xd541b448e782de 0x23ae232878c91d3 0x9b2476c54b04d1 0x17ec46948ef82da) (w 0x386070879291e3 0x9fc17081bb0cc1 0x198604f84048377 0x1072479c2370aa5)) (q (w 0x169c2e148f58932 0x17da47cc2a511ef 0x15fc3b448fb8b2e 0x7ac0f685e28ed3) (w 0x23fe2fd879091fb 0x1a7632a869d0a39 0x23b447e49018392 0x193a476c1eb03d2)))) (q (q (q (w 0x1a12327c21f0c26 0x9a2342c3c90caa 0xd5c20d490385b6 0x8dc48149058b36) (w 0xcc430c866c9207 0x8f412a4907802e 0x242e18088d29213 0x99a486c54f09e1)) (q (w 0x154a487c1eb03d2 0x7ac13449118502 0x24560e385c69227 0x245e28b832d0c35) (w 0x23da343c6870791 0xe4278429f853e 0x7b40f4885e91ef 0x246e16182589233))) (q (q (w 0x13b248ec4c109a5 0x242248fc3a9075e 0x23da490c5790586 0xe0419848f7806e) (w 0x248e16782688663 0x1342492c28905c1 0xb0c40b49278982 0xe3426b49298af2)) (q (w 0x38c13e492b870e 0x15ac2e9492d8b3e 0x16ac3cd492f84b2 0x17ec386493185a6) (w 0x24d63a287471267 0x24ba49bc38d09a1 0xd5c27a492f8af2 0x24ee26088f69273)))))) (q (q (q (q (q (w 0x160c451493d8b06 0x24fe14e83129147 0x12b44a0c3a70bc1 0xb4007494388e6) (w 0x251600a819c805b 0x24524a3c38906ed 0xf9414549158392 0x252e2c1885e9293)) (q (w 0x228a26bc13909ad 0xe1430d494d82de 0x16ac2f1461b8702 0xe041c2874e929f) (w 0x254622584a88e9f 0x192a4a9c5a50b85 0x23524aac20f042a 0x76c45349578b0e))) (q (q (w 0x1da42bf82410166 0xd6407284208167 0xf741fa48a78b3e 0x17a42a085e692b3) (w 0x23541d584f08bcf 0x5bc2c884c10a0a 0x23560e484d28bd3 0x12a24adc37b08cd)) (q (w 0x11443f6495d88a2 0x236e1ee88da92bf 0xdf24b0c52b0bcd 0x239a4b1c4930932) (w 0x10fc25448e78b22 0x259e1a8837c92cb 0x106a4b4c3570839 0xdaa4b5c3510932)))) (q (q (q (w 0xd9a1a2c7b3068a 0x14f24b6c36d0042 0xf41b4496f8412 0x107405f826692e3) (w 0xd64072841c92e7 0x25de1f6800e92eb 0x1a8248fc91f0959 0x25e628d83330cd6)) (q (w 0x25ee1fb81cf002e 0x164416a817304d1 0x25fe0ba826c92fb 0x247c1d383a309d9) (w 0x2606248841a923f 0x151c2fb852b09dd 0x260e2c185c30b42 0x9524c2c2ab0b81))) (q (q (w 0x189c06249878586 0x6c0354989800e 0x209a00dc085010e 0xb5c1894085824a) (w 0x26361e584ba9317 0x81c03b498f891a 0x1aa03bc119022e 0x21c0eb8023073a)) (q (w 0x15c00740238102 0x3b407880af00d7 0x17c05a80f2840f 0xba4160885a873b) (w 0x15e412d485b8bfa 0x100a4c8c5ff04b7 0x22bc191499388c2 0x344176889f132b))))) (q (q (q (q (w 0xbbc2cc8318932f 0x1e2606987888633 0x3ba3dac03f0f69 0x107a4ccc279007e) (w 0x17ec18c499b81b2 0x26762fd882a8633 0x14c09580cf01e1 0x267e064800e80a7)) (q (w 0x2686076803d01e5 0x10524d1c88709bd 0x2fc44049a58b0a 0x18243338332934f) (w 0x17562ea85f69353 0x1d6a0b0c1db02c1 0x16740c749ab813e 0xeac1a742038406))) (q (q (w 0x26be08f84a8935b 0x17524d8c5ab0bc9 0x15fc12a45d58ad6 0x26d622587609367) (w 0x1082447c209111d 0x3ec08e49b787ca 0x26e619d8400823b 0x26ee1578915062d)) (q (w 0x10b6214842d07ed 0x9aa4dec45707e9 0x2124dfc2310b0e 0x82c08d49c188e2) (w 0x2ac3d749c38be6 0x271e15b88b2938b 0x8c44e4c2a90495 0xf5409884b69397)))) (q (q (q (w 0x14d41a984f48263 0x16c07549cd8b2a 0x27460a98250939f 0xc4a4e9c1250625) (w 0xa0c47949d58562 0x27661f2875e93af 0x8c44edc0ab1391 0x277e19d840693bb)) (q (w 0x277a4f0c59b0841 0xcec35349df8af6 0x279609680f293c7 0xa2a4f3c06701dd) (w 0x12742f9428b8b36 0x16bc16285d093d3 0x22aa4f5c5210aea 0xee421048ab8aee))) (q (q (w 0x4ac3ec49ed883e 0x4ac03080e893df 0x10141ca840680c3 0x876328821c872b) (w 0x1e524f8c21b0629 0x12420f47958b46 0x25bc2f849f38836 0x11c43ca496f8bda)) (q (w 0x4e404f86a68f2b 0xbc2353c2490496 0x15dc47549f5817e 0x1d4a4fbc3e511d7) (w 0x10ec07d47538b0e 0xb9c190443b8b66 0x27ee1ac87b293f3 0x257a070c49901c1)))))))) (q (q (q (q (q (q (q (w 0x48418a495f8b46 0x17fc09b84b893fb 0x280604f89ca93ff 0x1e4e06b84890f25) (w 0xda2501c2b11165 0x1eba502c3d1066e 0xcec2014a07813e 0xdf2505c0b91413)) (q (w 0xc5a3dfc4230f7e 0x28143df4a0d8242 0x281602b80d706b2 0x12da507c3e913bd) (w 0x11fc3e24a11891a 0x1e962ff87a48f8b 0x271a509c2d70621 0x17c1b44a15813e))) (q (q (w 0x8c416b826a942f 0x46616781189433 0x7a50dc3ed0515 0x4e426e4a1d80ce) (w 0x15c1da8368943f 0x3aa510c0d7083a 0x112c1fa4a2381a6 0x1ea62bb87a8944b)) (q (w 0x107a513c2cf04f9 0x124c20f4a2987d6 0xaa42e34a2b87d6 0x28be1548312945b) (w 0x283a518c185035d 0x15c0784a0f8162 0x266251ac0d51467 0x1664416499981aa)))) (q (q (q (w 0x28de0b284f0905b 0x9e251cc2ef04e5 0x15fc12b4a3b830a 0x8bc1254a3d8172) (w 0x290610d87b0947f 0x95a521c59f107d 0x95a522c23d0afa 0x291e2be8153015e)) (q (w 0x3ba524c06701e1 0x15c3b64a1d943a 0x293614483109497 0xc4a0afc1dd02bd) (w 0x54c52241dd8512 0x293e1558312948b 0x294605780b5001d 0x107420f835d12ed))) (q (q (w 0x7fc29f49778b36 0x54c11f825294a7 0x1e5e110879694ab 0x105a52bc59d04e9) (w 0x166c4a44a5987b6 0x1ff62ce87fc9293 0x296e16d82dd0f3d 0x13b427881f302ed)) (q (w 0xf0e1e683c294bb 0x297e05280ad0c31 0x1f12530c44b1039 0x3ea3e2c45b07d6) (w 0xf441be40fb8526 0xa3c0e142938796 0x298e2e985cf03c6 0x92a532c0d104e5))))) (q (q (q (q (w 0xfac4c046b38d66 0x168c3eb49818b2e 0x299e15a85c28faf 0x8c411a80191311) (w 0x29a61f9824b049e 0x1e32535c0d90839 0x23bc0a4478d88be 0x191c30a86330186)) (q (w 0x7342e34a6d8c96 0x82c1e0853c94df 0xad453782488417 0x9b401d841694df) (w 0xe8c1a74a718186 0x29d608f80ea94e7 0x231a53bc0b51119 0x2572463c57f0176))) (q (q (w 0x121c5354a79824a 0x21ae0c4886a94d7 0x95a3c5c78b0829 0x1341784a7b8ae2) (w 0x29fe0ac881e94fb 0x277a540c12d0645 0xa642eb4a8387ca 0x131449c4a858a2a)) (q (w 0x17dc2b484249273 0x2a1e225875a884b 0x2ca544c5950be1 0x4b44fc40b387d2) (w 0x15f415d8a5493f3 0x35402a80e89517 0x13661c984d8951b 0x3a23dec2990f79)))) (q (q (q (w 0x19c0744a8f81a2 0x212604f88489523 0x2a4e097848f0971 0x12a225ec3b50979) (w 0x15243f94a9588e2 0x21aa4a1c9430746 0xd1c1b5486b8b3a 0x2a6602e80f2952f)) (q (w 0x286a451c5031145 0xf943b34a1b819a 0x2a6e05587868ecf 0x252a4f5c5fb13d5) (w 0x140c49e494b8a06 0x2a762bd89b8927b 0x29523d2c5790f49 0x16bc1654a558afa))) (q (q (w 0x2a7e281891c8597 0x233a3e7c0090f9d 0x163447648cf8aaa 0x77e2bc81de91db) (w 0x29c252cc58514b1 0xde44ad4a718b26 0x1e2e2c5878a92b7 0x13e627c856109f9)) (q (w 0x255a27ec241148d 0x1643e749578a0a 0x245e22989168f9f 0x1d3a30dc3830c35) (w 0xac1a2474f88a6 0x5043c3434586d6 0x11042248376948f 0x13040a084d49543)))))) (q (q (q (q (q (w 0x51c1264aa38a06 0x2a9e2fc87e2954b 0x242a554c16f04d9 0xa04134490b8b32) (w 0xbb413d4aab84fe 0x16bc2fd8a88955b 0x1bfc45b87489513 0x3340074aaf8dda)) (q (w 0x2405e4ab181ae 0x1a2c23d400d801a 0x11141fa4ab38cae 0x2ad630c89a906ee) (w 0x2ade060823904d9 0x204e229881307e9 0x3b255cc1c50295 0x28f255dc0cd015e))) (q (q (w 0x58605c857f02c2 0x12ba51ec13701e5 0x15c43b44abd8246 0x161c3804abf918e) (w 0x161c37a4ac18b02 0x5fc0d44ac38b0a 0xc6c0d280f282ff 0xc6c03381b08637)) (q (w 0x5fc0e1431b8172 0x90400780550f2e 0x94412b82c10576 0x5fe55f80b90afe) (w 0x5fc05c81a313c9 0x3c09689a08347 0x2e42bf82550482 0x69c4f24abf957e)))) (q (q (q (w 0x5fc0d18abf0636 0x12f425c417f8172 0x69e17a885c8347 0x9ac1348037018d) (w 0x11c025841c818f 0xf4020841c8637 0x122406e8976897b 0xd5c42c400b8016)) (q (w 0x11d42f048598b36 0x1d4c2f1485d8b52 0x2b1633c834e957f 0x2b1e23a84770f3d) (w 0xf3e1e983cf06f9 0x12a21e9c5f91215 0x208a1c1c4ad0706 0x140c37d45458a8a))) (q (q (w 0x142c49c48238df2 0x1a1410c879e9273 0x2b2e304861c9593 0x2b360a486150c6d) (w 0x5de323863f02ed 0x3c2567c4770bcd 0xb444aa4ad180aa 0x13ba569c313062e)) (q (w 0x107a56ac26d0a9e 0x2b5e1f6859f01be 0x1d0a56cc1410499 0x13da56dc5810b06) (w 0x2b762b785650a1e 0x9da56fc81909f1 0x2b862b8856301b2 0x2b32521c0d91485))))) (q (q (q (q (w 0x2b8e124824b002a 0x19fa572c1450491 0x14c2573c46f08d6 0x5f4401453183da) (w 0x20c2401c273117a 0x17da574c4570156 0x167451d4aeb85f2 0xcf405b84029477)) (q (w 0x2bbe04f885095db 0x2bc633f8673069d 0x67a579c16f04d1 0x35c5194af582de) (w 0x160c1188af295ef 0x2be61ed880895e7 0x2bee078809301e5 0x28f257ec0c30fc9))) (q (q (w 0x2bfe02f8a3d816e 0x2b12580c09f1085 0xd1c4144ac58c32 0x4b4421482984fa) (w 0x2c1602680f29607 0x22ca583c5dd0aa5 0x30420a4b09813e 0x26762ca899c9617)) (q (w 0x2c3605780c901d9 0x2c3e06680b101dd 0x3a588c0d901e1 0x582015c02b012a) (w 0x115433f4161847a 0x9a2589c60f088e 0xaa43e54b158a8a 0x19c068876c962f)))) (q (q (q (w 0x2b961538ae49633 0x99a58dc0bf1491 0x2c7e4518b1d881e 0x2c860e581cf09a5) (w 0x2c8e02e8151035d 0x1f72592c55d04e9 0x24362c4816f121a 0x1e261f2859f0f11)) (q (w 0x142593c6190cf1 0x30c4344acb9596 0x11142df48698696 0x34c20e4b298b4a) (w 0x2cb605289889657 0x16244868b1d1629 0x170258ec16f05ae 0x4e41274b2f8b46))) (q (q (w 0x11cc29685e09663 0x2cd649e86149667 0x68259bc8d109e1 0x135259cc13d042a) (w 0x228a26ac143065e 0x24e259dc1710696 0x5b430749398b36 0x10a42df4b3d8c8e)) (q (w 0xb3c2f94b3f8b4a 0x2d0e22784ae9683 0xc4a5a2c6430c79 0x2d140bc4b47859e) (w 0xb64169864a968b 0x2d2e1ed88129693 0xc4a5a6c13701d9 0xeac1bb4b4f820e))))))) (q (q (q (q (q (q (w 0x2d4e15885c696a3 0x2ba25aac5fd0f4d 0x151c2774b578556 0x2d6e08388b296b3) (w 0x183a5aec125095d 0x5d44344b5f8186 0x7bc0fb84ee96c3 0x2d9605b80ee96c7)) (q (w 0xc443fb81950491 0x1c3134b678462 0x49c4f84627818e 0x276c2a8880a93e3) (w 0x2dae056860e96d3 0xd3c01a803b033d 0x2dbe42886de96db 0x2dc618b82ad1691))) (q (q (w 0xc421e9c48f07a5 0x105a5b9c315020a 0x2c9c5394b758752 0x2dde0618618964f) (w 0x25625bcc5f911a5 0x19b41bb83330852 0xa14140831096f7 0x24dc1fa4b7d8ca6)) (q (w 0xeac2184937865a 0x10425bfc4770822 0x14c44a74b8194e6 0x2e0e2c28b4908ee) (w 0x11144a94b858c8e 0x2e1e30d84ae92a7 0x2e260b78ab70fc9 0x1dbc3a188930e01)))) (q (q (q (w 0xf4c3884b8b91c2 0x2e2a5c6c7070de2 0x2e2e2bc8b8d0586 0x2ab25c7c2850ca5) (w 0x1d0437f870f0b3a 0x6840f4817a955b 0x11dc5c64b91833a 0x105c05f8b8a9727)) (q (w 0x6725cac3a908ee 0x17fc0ef4b978076 0xbd454441df8586 0x2e662c2885c9513) (w 0x5ea5cdc5a70b81 0x2ae40a5819f036a 0xb8c1874b9d9722 0x52c0db81b50396))) (q (q (w 0xb0c30542e39572 0x182e45a86fe861f 0x178a5cfc381095d 0xc2c0ce85ab09d6) (w 0x2e8631b8ab912aa 0x154c0e585dd0621 0x6845be84e90296 0x2b1431b8ba1033e)) (q (w 0x24425bec3a90c2a 0x16ac4a7831309ce 0x244610a89551692 0x2c74133816d1589) (w 0x161420b83a905ae 0x2ae40ce4ba187b6 0x2b1431b816f15ea 0x1ddc3804ba38c2a))))) (q (q (q (q (w 0x2ae40cf4ba58dfe 0x7dc1704ba7833a 0x2ea600989a885c3 0x25545b8cb710629) (w 0x1bba5d6c9311757 0x1b8c37686e707a6 0x504154824e975f 0x2ece27585e69763)) (q (w 0x2ed621883ab0f3d 0x194a5dbc3490f3d 0x2d2c1bb4bb98c2a 0x2eee23a84770b46) (w 0x93a5dec3811351 0x2d420a2c2a7028a 0x2d243cd85e70856 0x7dc5da4b518c2a))) (q (q (w 0xb7a5dac43110fe 0xb7e0fb83770cc6 0x1441888b391691 0x25545d681210212) (w 0x24c41bb86590c3e 0x2f0651a800e977f 0x304378812f073a 0xb3c5674bc38112)) (q (w 0xeac378859d04f6 0x161420883490e16 0x23540cd4bc587b6 0x99416e864b027a) (w 0x178456785470b56 0x18641bb83ab178a 0x2fc3838bc30c2a 0xf6c2c284110072)))) (q (q (q (w 0x21d45e048d5865e 0x4f40cd4bc1825e 0x2f065e086fc978b 0x2f0437b88930e5d) (w 0xb3c16b89890112 0x2efc1d58349159e 0xe41c380bf11aa 0x22041ed85850822)) (q (w 0xfdc22386eb065e 0x20aa46ac3db07f2 0x20ae2ca85370606 0x14cc54f819510bd) (w 0x17e4549485f9202 0x1f32549c7111203 0x16bc2e7886d0726 0x131c2bc87470bf2))) (q (q (w 0xfdc21f85f5177f 0x1bac39883db11aa 0x4dc1ce82068beb 0x220405f873111ab) (w 0x154a2fac5f50dd6 0x10ac42e834f09ce 0x484028485d86ea 0x1fc41a48bad173a)) (q (w 0x19bc31c861f10ba 0x199c336866b0c76 0xe1c4d48333011e 0x2eb62c284110072) (w 0x2eb65d680c11351 0xe1c3728bc31351 0xe1c5d64bc18072 0x2eb62c284110072)))))) (q (q (q (q (q (w 0x2eb45e0cbc10e0d 0xf6c2c284111102 0x16745d9870a975b 0x8f41398279059e) (w 0x258427c4bb382ca 0x9940b7870b0a16 0x1b943848bb30de2 0x16142088347017e)) (q (w 0x2eda4b0c16507b6 0x191c322817b10ba 0x179a0bdc6430c7a 0x5ec16b8b1d135a) (w 0x24c410a89550cee 0x6840ce81e912c2 0x2eb400180130032 0x16142088039070e))) (q (q (w 0x1fc20bdc88107b6 0x21761c38349088e 0x16b417181b911b9 0x1442a9821b0242) (w 0xd3c5ce868306ea 0x19ac04783db10ba 0x196c01c89a90182 0x18e4333866f0c76)) (q (w 0xe1c199866d0c3e 0xb8e45b86f68373 0x1c3a0dcc1b91781 0x31230fc7071526) (w 0x19dc34146178c2e 0xdd4215834f0aa6 0x226c1ea87cc86eb 0x1cc43a387450bf2)))) (q (q (q (w 0x4c00c81a10c3e 0x104421f88810372 0x5ee0bd83db0b0a 0x6720dcc14b0335) (w 0x2ea40b789a90032 0xfe4428817a87ab 0x5ee2fa83db07ee 0x154c31c84e9174d)) (q (w 0xccc047842b0cda 0xe41c389a90fe2 0x206c44f86fe8cb7 0x1d123e6c3290586) (w 0x1cc409b87cd0bfe 0x640d0820d0dd6 0x220405f865b0f9b 0xf6c2c284110692))) (q (q (w 0x154c2738b988cb7 0x2ea43f8808f0856 0xe1c1a4865b0026 0xf6c2c284110072) (w 0x18e45ce408f9102 0xccc333866d0c76 0xe41c380bf0f9a 0x104405f808f14fa)) (q (w 0x23e44083db0b0a 0xdd457883ab159d 0x640ce826504c6 0xf545d485851352) (w 0x23c1c380390182 0x22041ed85850822 0x1d242af87a4811f 0x8f445282790e6a))))) (q (q (q (q (w 0x28e43714375974a 0xcca1bac3750dde 0x2ae431dc6370cd6 0x196e0cf819d0032) (w 0x2abc5d7885d1715 0xdd40b2865b0026 0xc141c3843f017e 0xb0c2ff83288cb7)) (q (w 0x1e945aa87488f4b 0x1ddc39a47cd826e 0x27fa42ec7cd0e66 0x1b9c37686ef091e) (w 0x640d0820d10ba 0x196c0608ba91352 0xe41c3843f011e 0x22041ed85850822))) (q (q (w 0xfdc1fc817b10a2 0x2d42047c5f507b6 0x5ac3cf417b8c32 0x2f1432345f58692) (w 0x2bc4354885e8cb7 0x1bf242ec20f0cb2 0xa0c526485f916e 0x65426948dd8d2e)) (q (w 0x8dc14682690a8e 0xc364aa830b061a 0x192c18882830aa5 0x59c13282630996) (w 0x1474186819f0342 0x1134047430d9672 0x13ea047c3db07ee 0xbac0e149618316)))) (q (q (q (w 0x28e613b89ad85ca 0x1064497851509ad 0x24be0548b1289af 0x1c3a4a2c0111289) (w 0x2a44c44a4d88ae 0x104401c8a7d8116 0x2c4e44083db0b0a 0x2ce600880150341)) (q (w 0xb5c2f383ab125d 0xf6c20880390116 0x25525a8c5851102 0xe40458b390c2e) (w 0x24c45a886179312 0xe4047808b0e1a 0x22041ed85850822 0x1c1c21f8a9296ab))) (q (q (w 0x41c5694a4d949a 0x22c0548615021e 0x22041ed84110072 0x2d545268b130b0a) (w 0x17fc3984a93811e 0xf6c1f982c310ee 0x21dc5a6873290ef 0x220454980bf08ae)) (q (w 0x21de123808f013e 0x161420880391311 0xb5c4aa8b7296ab 0x5bc5624b8b9262) (w 0x2d545c5870c9733 0xfd400b808b0c2a 0xf6c208803910ee 0x1614123808f1102))))))))) (q (q (q (q (q (q (q (q (w 0xae40fb86469717 0x2184218887f11f2 0x22041ed8b5490c3 0x1bdc09b899096ab) (w 0x84432349919242 0x1e9609b87a4973b 0x27e4074815700d5 0x9541208251025a)) (q (w 0x1cba0abc5790586 0x5bc27f80e9026e 0x66c0ff81fb009a 0x74c111822b0342) (w 0x15bc11f8157041a 0x94412a81390aca 0x27c2bc82c31322 0x220405f8247011e))) (q (q (w 0xf6c2c28411068e 0x2184399422b9716 0x220405f8b4c90c3 0x183c5c5822b10c2) (w 0xfd420880170072 0xf6c2c288810116 0x21dc123808f013e 0x4ec153824e8457)) (q (w 0x684183854490c3 0x4c00c824d049e 0x21de0568b2c860f 0x21841c3830702f5) (w 0xe430b417b87f2 0x2b12183c9310116 0xfd41d58617802e 0xb5c58e8b510bce)))) (q (q (q (w 0x23c372808b060e 0x161420880390456 0x93a183c88107b6 0xdda4fcc13b038e) (w 0x179c2f283ab0b52 0x8d44ed870c8b53 0x5044d44b2d96aa 0xe40608787169b)) (q (w 0xe1c44085850822 0x2d461ed83f707f2 0x5ec3864b2d965a 0xe41fb8b2d0006) (w 0x161444083db0822 0x2cb40558306965b 0x2fc0764307860e 0xc143dc8881013e))) (q (q (w 0x8ae1158307011e 0x1a6412781cf0a39 0x4fc5a841cf8282 0x15ac51c4b2d8f0e) (w 0x14842e986fd0abe 0x17fc20c87390aea 0x2d4617683229473 0x50451cc2991471)) (q (w 0x2d5411a824d0496 0xfdc21f8881017e 0x28e41274b8b87b6 0x2fc5c5813f065e) (w 0xfdc21f83f91102 0x2b2a51ccb2d07b6 0x2e2e0d0807d80fa 0x2e96118813b09c5))))) (q (q (q (q (w 0x8ac18380ab1471 0x28e60a08ba4860f 0x1c3a183c3070e61 0xa8c5da4ba593b6) (w 0x92c5d282a3888a 0x4fc09d8b55046a 0xfdc1fc83870822 0x2ed25d2c58507b6)) (q (w 0x5ec3878445056a 0x93412782350466 0x16142088039174a 0xfdc1fc83871102) (w 0x134078417b87b6 0x9cc1068165033e 0x1bfc3b582ed0642 0x92c14c82a3060a))) (q (q (w 0x104444080bf046a 0xfdc1fc83870b0a 0x17d20bdc17b07b6 0x191c31f8b91088e) (w 0x8cc151c1e913f2 0x4c126819d0342 0x16142088039027e 0xfdc1fc83871102)) (q (w 0x4ec0bd42b587b6 0xad45aa8235049a 0xf6c208803910ee 0x2cb20bdc5851102) (w 0xc1c115817b0156 0xe8c1c083c882f7 0x1a241fa84a50246 0xe430c844d104e)))) (q (q (q (w 0x22c1ed85850822 0x1aa4298422b9102 0x11242f383ab0cb2 0xfd446d826502de) (w 0x5c00a8b39033a 0x23c589822b0022 0x16141ed84111102 0x9fc2f2401182f6)) (q (w 0x202c008422b8b56 0x1cf2008c17b07b6 0x5ee37c872d07a6 0x9fe1c3813f1699) (w 0x1a6459085bd0a39 0xe1c30c86a31352 0x104401c83f707f2 0x93c44083db0b0a))) (q (q (w 0x68215ac24d0a9e 0xad4009819d0546 0xe1c13f824d0466 0x104401c83f707f2) (w 0x9fe44083db0b0a 0xd242d686830aa5 0xccc3f886670cd6 0x50445884470542)) (q (w 0xc11a824d0496 0xfdc1fc838704fe 0x23c1ed85850822 0x111433f427f8022) (w 0x85c5ce42a388a6 0x7a4565819c842f 0xad63078647042e 0xa962d382a50b89)))))) (q (q (q (q (q (w 0xc1e11e889104a9 0x262203ec07d033d 0x2c4c13f43c98116 0x66c0b3864684ff) (w 0xfe41c389a88a3b 0xa0c349453187ee 0x4fc3c3442b8856 0x291c29845ad815a)) (q (w 0x171a2dec5ad07b6 0xa8c55a83f50712 0x2ac2de42a38c1e 0x1f22dec0c30182) (w 0xfd44d4838114ea 0x1b4497816f009a 0x104405f8ac51746 0x188c04f83db0b0a))) (q (q (w 0x220406180c10c1e 0x188e2ca81a68beb 0x1cca31fc6e70dd2 0x19ae39a86e70eee) (w 0x1aac562853312ad 0xa242a946898c32 0x118c1be428984d2 0x55c39946ab88b6)) (q (w 0x191a0abc7070dce 0x4f42678167054a 0x1f1a448c1a1033e 0x2fc3868891009a) (w 0x30c060860f013e 0xf6c22b83f51102 0x2b1448c86889123 0x236e09481108d13)))) (q (q (q (w 0x17d40b781b50371 0x26a41b8838b158a 0x18dc1ed85850822 0x220406180c10c2a) (w 0x154c0db8692836b 0x2e2c34182630296 0xe8c1d6834900fa 0x4342238107125e)) (q (w 0x161420881b507ea 0x185431b861907b6 0x43644080c30182 0x2e8c1fa83711351) (w 0xc1410d8acb1526 0x23c08680c30182 0xf6c2c284110b7a 0x6d6008827f1102))) (q (q (w 0x2aac13482870221 0x2b2c03c8217046e 0xe2c5628ba302de 0x183c1f989a906e2) (w 0x16bc2fe862280f3 0xd2437786e90dda 0xfd4526892f0f9a 0x8340da815700f2)) (q (w 0x30c06080bf021a 0x10442de808f013e 0x4444083db0b0a 0xae40dc410d84fe) (w 0xdc45b682a302de 0x115c1fa89a900f2 0x10442de808f021a 0x186433c83db0b0a))))) (q (q (q (q (w 0x30c06086150c6e 0x196a03cc27f1102 0x2dcc13282d505a2 0x9441618744821b) (w 0x1bac02681a10272 0x2fc086870d0f8e 0x23c03c860f013e 0x220406080c30b7a)) (q (w 0x3f418641b584fe 0x2b2c168829d0626 0x1a8c30a821b12aa 0x1f3437540fd8c32) (w 0xcb407e81570e1a 0x23c03c809f017e 0xf6c2c280110b7a 0x9fc44080c10186))) (q (q (w 0x1bba07ec1b5041a 0x55c3e6812d0ef6 0x43c0838ad3149a 0x83407e83f5087e) (w 0x185404f80bf036a 0xf6c00885bd011e 0x9fc44080c10186 0x183c086889081fb)) (q (w 0x41e44080c10186 0x9a4086c54b0b7d 0x59c0f584cf02af 0x85c4aa864f056a) (w 0xfd447c8107122a 0x185403c80fd08ae 0x23c06180c10c1e 0x22041ed85850b7a)))) (q (q (q (w 0x16f404780a904fe 0x20ec03cc27f1102 0x41e226807881fb 0x6d601c80170791) (w 0x2e8c25381231595 0x6d44d483710702 0xfd420880170072 0xf6c2c288810116)) (q (w 0x41c07e808f00f2 0x2b2c3448af4836b 0x129409183a314e6 0x186433c8b130952) (w 0x4408383f5065e 0x23c04581b500f2 0x1614208803901fa 0x234a008c88107b6))) (q (q (w 0x1bf4290859905f2 0x1e62ba85af0b9e 0x1e4047c5f90e61 0x1d1421f846902f6) (w 0x41e119895481fb 0x202c1ed80fd07ed 0x44055874707b6 0x5ee01a8b9681fb)) (q (w 0x105c01b80330339 0x2ac5d8417b82f6 0x41c18840fd81fa 0x19645a482a913b6) (w 0xfdc1fc8861070e 0x11dc23a83db0156 0x1d1a07ec0fd0022 0x1e63a2873900f2))))))) (q (q (q (q (q (q (w 0x11a41ed83f7087e 0x265a083c0ab126a 0x1c3437e812d0bfe 0x41c23887450e62) (w 0x73c307869e820f 0x934495832f046a 0x2ac0a083f707f2 0x3f4083814102f6)) (q (w 0x3f61ed85850022 0x96270802502bd 0x41e2cc82ef11e1 0x1c1a0afc5ff0e69) (w 0x1c420dac5fb0bf2 0x1bc20afc1b502be 0x4bc25c41b99216 0x246060809084cb))) (q (q (w 0x29c42d681030a62 0xf6c1fb82310496 0x103c5cc826c84ff 0x3f4055827e850f) (w 0x9fc0a08a9a84ff 0xbbc2f840fd81fa 0x22c407e427f8b32 0x5bc27940fd87b6)) (q (w 0x1c1c49486e68547 0x1d1a186c7330dee 0x11a45578079011e 0x4845b84079887e) (w 0x2d244a743498436 0x105c10a895509d6 0x3145c881a1033a 0x190400180190026)))) (q (q (q (w 0x196432b86250fe2 0x161407e807908ee 0xfe41c38011085a 0x2e9a001c3db07ee) (w 0x105c01980370c76 0x1fc403cc0010752 0xe1c3f840c58002 0xf6c1fc842d07ee)) (q (w 0x1bf4096830e875b 0x684106870d0dd6 0xfe41d680190026 0x10c10143ad87b6) (w 0x34408d860b04f6 0x1bfc387876b05da 0xc23483ad0dda 0x10b41fb8387018a))) (q (q (w 0xf6c00880fd07f2 0x5941ba40438b0a 0x2fc5ca8b9309e6 0x11dc20b8baf155e) (w 0xc02183a9075e 0x10b421f8387018a 0xf6c2c283f707f2 0xe41c80fd0022)) (q (w 0x22340ed86b91141 0x1bfc3a4857d047a 0xc1a021c6ed0e76 0x2ebc37e808f0af2) (w 0x10e3a3809f0086 0x1b8c37285af04fd 0x5c3f842038dde 0x2df448881a0860f))))) (q (q (q (q (w 0xd2420b8051069e 0x18544c4861d0ce2 0x4e40bd86090c1a 0x11dc04f82570146) (w 0x15e42c283db047a 0x3b2028c6fd002e 0xeb60688375825e 0x5ec223c0a3125d)) (q (w 0x27c1ed82570272 0xfd42c2823d0af2 0x11dc02886fd07b6 0x3b2021c6eb0086) (w 0x1b8c3dc805181a2 0xeb438344a7813e 0x27c25389910de2 0xeb439940438086))) (q (q (w 0x27c02184a78dfe 0x10e00180fd0022 0xc1c279c38116b9 0xfcc298c46b08de) (w 0x16f622683f48b5b 0x1c422d6c3db0b5a 0x17d649085bf916e 0xb0c09685fb0645)) (q (w 0x17d4378870111c2 0x11c404f86eb0b5a 0x1b942fd82028b5b 0x16b455742038dde) (w 0x44001804308e2 0x27fc372400381fa 0x165429b8aa68087 0x174c39f85ad8fd6)))) (q (q (q (w 0x23c39885790b5e 0x23e1d782a30e8e 0x17d655984690752 0x2552305c0c111ad) (w 0x4c0d082151706 0xddc35486190032 0x11dc2c280c50cb2 0x17d416b8b1d0c16)) (q (w 0x16b438545f58b0a 0x16b62bc87770eea 0x18762d689ff0e21 0x187439a87770e0d) (w 0x2acc1d483af0546 0x2c1c305461d88d2 0x4c0ce42398472 0x188e55b86190032))) (q (q (w 0x83439887a50e19 0x6400981a10c6f 0x5bc34182390c32 0x31432c83770c46) (w 0x17d430e847707b6 0x10fc21685850dd6 0xf6c1fb83f9070e 0x4dc12d40138e8a)) (q (w 0x17d60af87350e22 0x187609b885b0645 0x5b401ac035174d 0x5b401a84168caf) (w 0xd6318860d0186 0xd3a32dc0fd0dd5 0x188c337868982de 0xccc31c86670cae)))))) (q (q (q (q (q (w 0x161431cc37316f6 0x248c2f9466f802e 0xa8c278852b0a9e 0x30c4d4469f82de) (w 0xdcc33784170116 0x3f400883db0b0a 0x1a2420b466f802e 0x19d400280c1156e)) (q (w 0x11ec345868d006a 0x441ed85850cde 0x26a2337c01701fa 0xea403c84170116) (w 0x5c337868986e2 0xc00983db0b0a 0x2aca337c01101fa 0x10a41d486a988aa))) (q (q (w 0x1a2c05480348eeb 0x105c045842908f6 0xf6c2c283f50eea 0x10fc3ba808f0026) (w 0xf6c2c2866f07ea 0x4407e800308d2 0x182c5d0408f8cb6 0x2e1232dc58505ae)) (q (w 0x18545b9820f042a 0x1a9432d80c30c1e 0x182c1ed8017006a 0x19be58e858505ae) (w 0xfd43bac10f169d 0x4c1ed82d70cde 0x1dee31c847a8cdf 0xcca3d2c0350d16)))) (q (q (q (w 0x1a2c336847b06e6 0x22c06180350c32 0x23c3a247c7882e 0x4407e80030cde) (w 0x19be29a837c811f 0x1bba3d2c3db0f49 0x28c3d245f58bea 0x19bc55347a5802e)) (q (w 0x1e943e3466f8b2a 0xf6c344801707b6 0x7143274689802e 0x8dc319890f042e) (w 0x29c40bd865716da 0xf6c01a86710c2e 0x19dc1a747a5802e 0x1411c86830f8f))) (q (q (w 0x103c23b83db0f4a 0x8e62c280130d12 0x18fa354c4290d51 0x16bc0af861f0eee) (w 0xfd421f809f0bea 0x3f4009808f0d12 0x16e400185850022 0x24ba31fc3db0326)) (q (w 0x1a7c55b88690752 0x1a241fa863f02de 0x16141ed815f0bea 0x4c04f808f08d2) (w 0x4407e85b90006 0x22c49745f58326 0x4c2c284170186 0x442fa847701fa))))) (q (q (q (q (w 0x64c2dc800307ea 0x18dc59c463f87b6 0x243c0e286468c6f 0x195c5b682370c66) (w 0x2b143388a7102f6 0x11dc2c28637006a 0x18fc20783db0bea 0x16e40018013011e)) (q (w 0x28c0c9801101fa 0x16e400180fd0026 0x1b9a31bc1930022 0xfd421f86370086) (w 0x23c07e846907b6 0x10e0c980110b72 0x2b2c0cc8903042d 0x71c46d41998c1e))) (q (q (w 0x16ac07a82b5042e 0x6645d382630aa6 0x1c315860f1572 0x7420e3c6090c5e) (w 0x1b43258b8b020a 0x17741348167032e 0x65e30a85530b56 0x66c09c891b0e19)) (q (w 0x7462bc822f04c6 0x1b4088807b0251 0x67c27181670396 0x65c2d580f50342) (w 0xe2c0e381d10aa6 0x27c1bb83810712 0x1c315861907e6 0x19f437580170116)))) (q (q (q (w 0xd430c86210c5a 0x8e420b808b0186 0x16141ed8043002e 0x23c07e80030026) (w 0x17d423b84750b72 0xa8a021c1930022 0x8bc14382690bbe 0x4e438682c304b2)) (q (w 0x23c2bc81990336 0x2e9c2fa8477013e 0x2adc43486090c5e 0x5c021816f0b0a) (w 0xc00880fd0026 0x3f437581930b72 0x111c1fa406d8326 0x10c0b7886900da))) (q (q (w 0xf6c00985f508ee 0xc07e80110b0a 0xa22021c1930b72 0x7442a9406d846e) (w 0x2b2c0368693042e 0x183c30c85b9174e 0x68203dc6090c5e 0x4440918acb043e)) (q (w 0x3d40db82830296 0x59c13185530d26 0x18ac30c85b900f6 0xe2c304862f000e) (w 0x185c33e8377082e 0x11ac238846f0c32 0xfcc04f80110086 0xc00b80350ca2)))))))) (q (q (q (q (q (q (q (w 0xf6c0c980fd0b72 0x1e9420b40078b0a 0x16141ed80070186 0x11bc2dc800301fa) (w 0x1e0c980110086 0x1b943778a890dd1 0x3d6492855280f7 0x19c433c86810cc6)) (q (w 0x182c20b8167069e 0x14060808d156e 0x16141ed807b000e 0x16e4001846901fa) (w 0x44021847108de 0x7dc13440078326 0xa8c27885330a9e 0x2af4565411182de))) (q (q (w 0x11ac23783770702 0x188c1f980110086 0x21a4304862f174e 0x5bc07e8585156e) (w 0x64c2dc8003002e 0x10c1ed85bd000e 0x1e02183db104a 0x18640928b9f06ed)) (q (w 0xc2c5b64129802e 0x105c1338381095e 0x4a4061816d018a 0x16141ed80350ce2) (w 0x11bc2dc800301fa 0x1c0c9801108d6 0x65e00b83f30086 0x66634086950aa5)))) (q (q (q (w 0xb440cc8671069d 0x304046860b082e 0x16141ed8197000a 0x11c423785b90006) (w 0x64c008804308d6 0x97c2a94197800e 0x275c4aa8697062a 0xf6c0cb85bc8333)) (q (w 0x66431141978086 0x1964062868315a6 0xfe425084491542 0x16141ed819707ee) (w 0x11bc2dc800301fa 0x64c008846b08e2 0x12ba0cbc043000e 0x113409283f5177a))) (q (q (w 0x11241ea4199928a 0x21a40cc83f707f2 0x1c0cb816f156e 0xf6c2dc80030086) (w 0x1fa2003c1930b0a 0x15f4195837f0a16 0x3d43054043898a 0x188c30c8167011a)) (q (w 0x31407ac663002e 0x11bc1bb8ae70cf6 0x1d020cbc46b08e2 0x10e376873b0086) (w 0x6662e38105095d 0x3f41c083890086 0x65c1f98193000e 0x3f4008858507b6))))) (q (q (q (q (w 0xe240cc40438326 0xc18381978702 0x44235846f0086 0x52a021c3f30326) (w 0x10c2de414b839a 0xa04324404387b6 0x18bc31a84c30aa6 0x10bc59f89530296)) (q (w 0x1400b8003060e 0x4407e807902f6 0x52e2c283db0326 0x23433384c30aa5) (w 0xc1c2178ab50666 0xc008858507b6 0x6660a580170326 0x52c0cc83c916e9))) (q (q (w 0x16140c980170022 0xcc5d3414b87b6 0x2db420b80370333 0x105a0d0c17b1572) (w 0x6841e481b7869e 0x1a2c34686310cea 0xdcc1c4880708f6 0x16141ed814b06e2)) (q (w 0x64c00180fd0022 0x52e021801707e6 0x71e068859d0ff5 0xf6c001814b1379) (w 0x18e420b414b8326 0x16141ed80c3018a 0x26a40c980fd0022 0x73403c89a8839b)))) (q (q (q (w 0x3f42c283db0146 0x5c0a581930022 0xc8c29b881a839b 0x7462fe82f50be6) (w 0x1a0433a81a101e9 0x1a2c34686910c62 0x3b207ac01708f6 0xe740d0c9a1133e)) (q (w 0x201c376876b03ef 0xdc41b9838901ea 0x442c283db039a 0x27c003819301fa) (w 0x10e1f9814b0086 0x187419381ff1035 0x26f207ac5fd026e 0x1c3a283db0086))) (q (q (w 0x52e2d388f28087 0x11ac23781970fe1 0x5c22581930022 0x66a0cbc3db144a) (w 0x9441908139041a 0x1c0cb8744839b 0x85e2df86f0832f 0x23840e6829912a5)) (q (w 0x5c44d441cd825a 0x64c0088ab3039a 0xfd405480a3013e 0x105a0e6c3db08ae) (w 0x18341a581710332 0xdcc0e641998c62 0x664345801108f6 0x64c07e80a30152)))))) (q (q (q (q (q (w 0x105a0ccc3db0b0a 0xdc41d480790792 0x10c0cc821680f3 0x115c1fa8079032e) (w 0x64c00880fd0152 0x46a03cc3db0b0a 0x7362f981998416 0x1bbc06883010bfa)) (q (w 0x1b9c37186e50f72 0x4423480fd00f2 0x65c02184e50326 0x168c5a5830680f3) (w 0xfd403c847508ee 0x64c00883db08ae 0x3d607a85f280f3 0x44615183af0221))) (q (q (w 0x65c08883a90ef5 0x2eec01a86a50d16 0x115c1fa80110c32 0x21a40c980fd128a) (w 0x1e4021816f156e 0x2e9a01ac3db0b0a 0x21a4304862f160a 0x1dac0b78ab7128a)) (q (w 0x10c0cb80350006 0x64c07e8585013e 0xd64288007800e 0x10e37382e30e69) (w 0xd400188250025 0x64c07e801107b6 0x3144d44003800e 0xfd44a985c70712)))) (q (q (q (w 0x28c05484570562 0x3f4008858507b6 0x192a003c0030326 0x1c428401385aa) (w 0x28c0628128800f 0x12bc1fb83f50702 0x16141ed8125089a 0x44235846f01fa)) (q (w 0xc0c98007011e 0x1e10886848007 0x2db40cf8033082d 0x5a408284af000e) (w 0x4f4267879f0b8e 0x19cc3078b3b02f6 0x23e4237846b15ce 0x2ee42a940078b0a))) (q (q (w 0x2cfc26784c902f6 0x1ee40764033885e 0x133c2e3829904a2 0x2fc1e4817b0272) (w 0xcc55983a9082e 0x64c00880fd000e 0x245c05480a3013e 0x23e41ed83f50006)) (q (w 0x8ec46c40078b0a 0x1c2d18bbb100e 0x16141ed83f511f2 0xc0c980fd0022) (w 0x2362003c75b0146 0x115c00340338b76 0x66c0f78646800f 0x5ec15a860f16e6))))) (q (q (q (q (w 0x28c05484cf0a32 0x23e442883f50b8e 0x16141ed84570562 0x1702003c0070006) (w 0xad428e40358a96 0x132428c814b00f3 0x183c03c408f8c1e 0x151c15c85c480f3)) (q (w 0x23c15284d300f2 0x19fa03cc58502f6 0x4448b84cf167e 0x28c05480790c1e) (w 0x64c22b83f510ae 0x23e003800307b6 0x55a062c4570b8d 0x414085807d03d6))) (q (q (w 0x23c1d283b1018a 0x44307864702ce 0x1614265814b027a 0x28c0548079099e) (w 0xf6c1fa819310ae 0x1f6001800708ae 0x133c03e810d14e1 0xfd405180a900f2)) (q (w 0x1c1ed845710ae 0x28c1fb40078006 0xb0c128407987b6 0x80c0bd82170272) (w 0x11c45738aaf0c1e 0x26445c6407d88d2 0x161403e8aaf175e 0x1bfc0688aac811f)))) (q (q (q (w 0x14437140c59322 0x71a028c12d018a 0x1c3c378870b0af2 0x183c59d80510dca) (w 0x23c23a84770cfe 0xcbc196807900fa 0x64c07e80110b0a 0xfdc04f80070006)) (q (w 0x1461ed83f507b6 0x140608b89036d 0x2db40f5864a80f3 0x105c11b8267027a) (w 0x29c40b6817b1676 0x19cc03c860f0186 0x11bc2358ae70cb2 0x1ec376407d8b0a))) (q (q (w 0x1b41708b1e80f7 0x1614260895702de 0x1d240e8874080db 0x57c332408f8e66) (w 0x1ee03d812d011e 0x118c097898f06f9 0x1c1c0af808f88b6 0x1b403d870f0c3e)) (q (w 0x131c234819307b6 0x1b203dc65f00db 0x2db40f586430cba 0x8dc133813d0752) (w 0x5b40bd8b3b082e 0x19cc30780c314e2 0x1f4051858500f6 0xfdc1fa832d065e))))))) (q (q (q (q (q (q (w 0x1c028800307b6 0x1b60c9801101fa 0x99c09e82dd158d 0x29c40b6817b046e) (w 0x11dc33f860f0186 0xcb4051806d08ea 0x1441fb83f5065e 0x64c008858507b6)) (q (w 0x19ac38340518006 0x1ee1ce800e80db 0x1bfc39980d111a9 0xc3c01488e4818b) (w 0x26440ef86f7061a 0x1bb2014c12d018a 0x42e37380c593fe 0x2bc00740298052))) (q (q (w 0x4bc51a839d01da 0x1bc4383811181a2 0x113426380290dca 0x64c008846901fa) (w 0x14421f80070006 0x4f622680508053 0xc26381df0e89 0x14421f813d00da)) (q (w 0x3140c980fd000e 0x4f4036801108d2 0x3f40038051087e 0x13545c440c58326) (w 0x13042f48b3b126e 0x52e001858507b6 0x1b9438785ad0e21 0x11a407e806d018a)))) (q (q (q (w 0x52c09e843f000e 0x4402884290052 0x33c03d406d8326 0x1c39988d50192) (w 0x94a03dc13d025a 0x29c40bd822f0272 0xcbc03c860e818b 0x19cc062844707f2)) (q (w 0x16141ed84550cfe 0xc01480510852 0x64c008806d08ee 0x42c03d85790586) (w 0x10fc003846901fa 0x64c008813d00a2 0x23742a940298e1a 0x23442e8af10982))) (q (q (w 0x16141e48129082e 0xa740ee40518cb2 0x2e3c49f406d8d2e 0x49403685530c8a) (w 0x144002817b0996 0xcbc1968ae70cb2 0x16141ed83f707ea 0x11bc003800301fa)) (q (w 0x64c008846b08e2 0x1f2028c44d0052 0xf6c1fa832f065a 0x1440c980030022) (w 0x3f45574051889a 0x149a036c193000e 0x1df425a85cf07a2 0x1e62bc85f90b5e))))) (q (q (q (q (w 0x1c0411e80d11439 0x17e4047807880f7 0x15e4021807b00fb 0x131c008846901fa) (w 0x64c1fb809f00a2 0x2ebc036800307b6 0x64c028800701fa 0x3a409586c480f7)) (q (w 0x8f4068801f0692 0x3162bc81930dee 0x4e40bd80a30c1d 0x15e437e823d04ae) (w 0x11dc33f832f0b0a 0x129c23a83f5065a 0xf6c1fb809f00f6 0x4400380510006))) (q (q (w 0xd2435e410b8326 0x42c37180d113de 0x1ec23a84770cb2 0xfdc1fa809f065a) (w 0xc07e801107b6 0x228203dc1930052 0x105c05f87470efa 0x1bf435485850752)) (q (w 0x10fc1ed806d0086 0x3f4008805100f6 0x1c07e8baf0326 0x1db2021c19300a2) (w 0x19641a486cb00c6 0x1bfc39980d108aa 0x1ec2148051000e 0x10c0c9801108ee)))) (q (q (q (w 0x18142e9406d8052 0x45c17e843b0fd6 0x3c095806f0236 0xd2405780b50d8a) (w 0x34422a8659018a 0x176c21f83050dee 0x7c54740c58af2 0x14c364401f847a)) (q (w 0x7c05780b5001e 0x19641a4812f0dfa 0x11a42bc80c508aa 0x10a40288003098e) (w 0x64c008847700f6 0x1bac03680290086 0x1d1200fc19301fa 0x1443984007800e))) (q (q (w 0x1c5df80028087 0x10c00386ab0086 0xfd41968ab30742 0x44028800307b6) (w 0x64c07e86eb0326 0x14ac5a08b1e80db 0x1ee234895702de 0x1cfa062c5f90971)) (q (w 0x4bc06284630cde 0x109c3a385f900f6 0x7c008846900da 0x64c0218003000e) (w 0x1b61c9886c8087 0x14439880790e8d 0x1c021843f098e 0x64c00884690006)))))) (q (q (q (q (w 0x1e0c980fd0dd6 0xcbc1968afd0cb5 0x4423b84750006 0xa400382d70c16) (w 0xe2c2801f0326 0xc1fa877507f1 0xa400f800705ae 0x206c191400387b6)) (q (w 0xc8c15d8796800f 0x4617a85fd064e 0x183a00fc5fd0e61 0x105c05480a30696) (w 0xf6c48b83f70cfe 0xc36e40298b0a 0x14642d3864c8087 0x206c2e385c303ce))) (q (q (w 0x3c0a882510532 0x4b454880c9019e 0xf6c512832d06ee 0x11ac237809f0e8a) (w 0x3d2028c75b0086 0x26ac00f873105ea 0x1b3a028c46900a2 0x8c453840798156)) (q (w 0x3d605586ea80f7 0x144001884300f1 0x1463ad809f025a 0x1c3207ec0ab0dc9) (w 0x1ec52f405180a2 0xc58086e08217 0x144388812d0eb6 0x4f62be89a280a3)))) (q (q (q (w 0xc8c194822505d1 0x33c02e800e8297 0xc7c1028a910352 0x15ac17485f10bee) (w 0x95c160881b0aca 0x54c2be89d10f2e 0x11a439c84fd1516 0x14402180f5013e)) (q (w 0x57e05586ee82af 0x274444382990d35 0x57c0b4c1530afa 0x1d2439e83f50656) (w 0x1441ed809f02ae 0x200a0abc75b0086 0x67e06881978602 0xc043c1856b0be1))) (q (w 0x3f20d4c59901a2 0x46a07ec32b02d2 0xc043c180610baa 0x71e2cc8a8d01a2) (w 0x27c1ed80fd07e9 0xc369870f0e12 0x1463ad805102ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(3,9445602264933125701792),(5,127008694263955),(6,116560313360519),(8,9408852893623049855136),(9,14905261980171605827628),(13,62871669684270893737582734),(15,141304358510688),(17,66800826099900788803485832),(18,604186074244249544311061151885),(20,20771297059784267152185963210376593430),(21,108312298430598),(22,108312969494662),(25,309520677154868823049275744306),(26,68726724984883),(33,92365956767829),(40,623959864800500179247722831936),(41,1187975),(48,92918800089233),(53,9799016580),(54,633901773896676371514936492241),(59,67102983767830900373586054),(60,810740297608003605),(61,391858251249393671),(62,9408979013657022939317),(66,53332622876737),(71,140754468741341),(72,26297162090371741957390355),(89,117110136438931),(98,9408979012007554154656),(99,84024698282161779601981458),(112,14430101639),(122,12080291861),(125,119859586490514),(131,1148557008100139191),(133,123615875171915710570340373),(134,68726725247027),(136,15100993717),(140,999887088542466111),(142,67103426624814250410000526),(148,1967621539725149485282229760442374),(152,123709958094993),(158,8560320682280187363476),(162,454899300049461268),(165,9445881489759759835296),(175,1144013269855019029),(176,8412674664949647474820),(180,69218235111858865615904860),(187,17531416839961858464342022),(189,35667148993257142550298631),(191,117110941851817),(198,105014636109975),(203,1148518521837527190),(204,8818579617206003564694),(207,140200014872745),(208,10738630788),(209,1153045214430617760),(211,9445881521099733999809),(212,140754602934455),(218,1157565308946088000),(219,807172572689274220084423999494),(220,77380661434346623453364278),(221,4648867771589669011500),(227,9408839377325804224660),(230,77380661330763831890411670),(231,901257829137542566309928443924),(237,1098977826827509908),(248,531454995955310607),(250,120960574922900),(251,12148015252),(256,1107986125795221654),(259,99516540960900),(261,16040902799),(270,14462468055461750177808),(273,106115355779217),(275,572022030372397118),(277,572022030170824763),(278,5172588911144595985586886911590536),(296,103366241058964),(301,9445872482560035258516),(306,140752589668572),(307,34088551759894),(311,8560320698775009263749),(312,105015844151461),(313,104465886920854),(317,1107989974220185750),(319,9445881521098123124919),(325,127008023134358),(329,15101280465),(335,68725651284027),(337,35667370430758767548620841),(357,1148555906575147156),(358,138551150149807),(367,274849892430330134443007098934),(371,12953575596),(372,140200686117036),(376,12953239688),(380,140200551833772),(387,3689754181594427990037),(396,1148557006153900192),(397,122060220457095),(398,8486470663287281696936),(408,1459212464192790532),(418,8560316187477793742984),(442,15100723348),(443,224306412503116),(449,53332622811168),(458,1098995421161300116),(460,108313439215748),(462,12148015237),(470,15100993684),(481,1071978770998018193),(487,123709689569425),(489,140204712927415),(513,120960574849172),(516,9003002017000365129797),(517,531458844581601302),(521,51682885550102),(524,1153060608667254972),(526,122060220711062),(529,123709488226454),(530,631423777755100336306609701014),(533,15053110685878018875453),(534,52232909922324),(536,572025880072536158),(537,4685896383670841393178),(566,69825498669088),(574,4649007398023202455628),(595,1134988478280106038),(597,1004356049392238624),(606,122060220211335),(619,5192923322692562900758818080989252),(620,73753035317191154398240964),(622,1062977070777794724),(633,436899746557763649),(636,1071984270166769830),(664,247617327813497462741231214613),(673,35667149065308140458000406),(674,69825297104947),(691,9261364533069014925476),(724,123315119605163336223219774),(748,1071984270166614182),(755,69826371108926),(761,1153061708313116862),(772,213856219611140),(773,531472588946726931),(774,216055242866692),(775,218254266122244),(776,414377898519330836),(777,213858904293420),(778,222652312633348),(780,224851335888900),(781,468429892288651341),(785,8295797713178085907367099583741958),(787,292179843464115450011937980420),(788,1143996227424780340),(793,3252517),(797,1319609671501783044),(801,216057927548972),(803,217707194990636),(805,222105241501740),(806,224854020571180),(807,2361444477154332344336),(809,14905230450026009223186),(810,213861052039244),(812,222657145061452),(816,1098999269653364757),(818,77380587534764394274947232),(820,3252549),(827,3318087),(831,217709342736460),(833,222108194734179),(834,405368501919383568),(835,1824002384541089808),(839,1040435979809554582),(841,15053110685878018850874),(844,3984965149811403989012),(846,4575283472122610548780),(851,69218862368687170989236274),(853,139103322218702),(854,3984965149812410720297),(855,3837377668281373466665),(856,117111210000518),(857,18135842856281024290144260),(858,18135842856281025699545094),(859,100615448477828),(860,12282159236),(874,9371909852130196578344),(933,572025880072405054),(934,531476438915391510),(935,68725181653069),(936,69825297276990),(937,67624126308374),(938,15101321420),(939,51682885394454),(940,9445881522748330311893),(941,50583374045204),(942,1148541614467727510),(943,17114521810),(944,69827377725500),(945,10134634628),(946,1237124),(947,1098996520873787525),(948,117112082702469),(950,15100723336),(951,9408979022452780179644),(952,120960574963893),(953,192970331111500),(955,1148557007965921461),(956,9408852909568585900192),(958,9408979012007419617453),(959,82472499675200),(960,140200014823574),(961,140200014921878),(962,9076843046387410722982),(963,30240126828564),(964,123709488275639),(965,572017632124526614),(966,1099002018432434381),(967,572025880072536126),(968,9445881522748867313852),(969,15101255815),(970,4686035998007800373303),(971,106115355779241),(972,819737051435286580),(973,69827176415294),(974,9999908916),(975,3320765255823988736044),(976,118210855846020),(977,1107986125593690175),(979,140754602696880),(980,1139531666433941652),(981,1148522370866495638),(982,855784545856962695),(983,47834460618772),(984,35737685065760),(985,127557107761288),(986,9076843046387410083975),(987,100617327526020),(988,810736450055700532),(989,963858837386477632),(990,1153060607592603709),(991,1013428127349784711),(992,123709488152726),(993,1130538760830238870),(994,1139534415481462938),(995,1824013929413140486),(996,1148518522240155798),(997,382843355748802580),(999,1040456870329131143),(1000,8523292078996316143748),(1001,968374537145335958),(1002,68727664771125),(1003,69827377766453),(1004,87970997764241),(1005,121504424476732),(1006,571992890495352870),(1007,45633759518740),(1008,4095636601008770613294),(1009,9445881522749001547998),(1010,3320765255821304053764),(1011,2140029502323630850052),(1012,76171329691790631067287748),(1013,139100905971886),(1014,68727664771137),(1015,32989040255012),(1016,3689754181594427990020),(1017,572010484829143110),(1018,76473561146694288360972484),(1019,531458844581601318),(1020,571992890495377446),(1021,9076897063191639670932),(1022,75566866777478066511241399),(1023,604186074354943536038968729682),(1024,3837377660034230853670),(1026,572010484829167686),(1027,69827377856604),(1028,50583239802933),(1029,53332018872373),(1030,423386199433461815),(1031,140204578291884),(1032,563000535318700052),(1033,563017029335531597),(1034,8560329705973257527462),(1035,1098981675453816996),(1036,1040433780048076967),(1037,106115557138606),(1038,563000536661000252),(1039,9335097462319832473764),(1040,108307600261140),(1041,1035953270835454006),(1042,53332018872340),(1043,53332622876704),(1044,609126650398519927660924878935),(1045,1153061709319823535),(1046,1148555359906676919),(1047,68725651243059),(1048,563000534983155732),(1049,1107989974219931699),(1050,75566940623001156706558099),(1051,8523260544995784310824),(1052,53332153114644),(1053,53332153114677),(1054,68725181423666),(1055,1108007568553975958),(1056,113260906021007),(1057,11342708884),(1058,292766963879641105),(1059,554007631661555782),(1060,120960573808661),(1061,1098996520874180756),(1062,486445941139071012),(1063,8560329705973257527465),(1064,68725315903508),(1065,68725315903541),(1066,77380587633871627382128813),(1067,68725181661204),(1068,127008694296791),(1071,17114243126),(1072,292763115857453076),(1073,9003038032051945513128),(1074,1107994922022486151),(1075,139654017376430),(1077,8781695141208258961583),(1078,77380587633871626778149068),(1079,1153045214430601376),(1080,1153060607928934560),(1081,9076838540034976899143),(1082,10738647173),(1083,3136189716049103593478),(1084,1040435979809603759),(1085,950324398400258070),(1086,114362497957957),(1087,69827377741886),(1088,51682885672982),(1089,117112082825397),(1090,124807187701924),(1091,124806717800596),(1092,1148541614467629206),(1093,15301681193),(1095,1108016912255041711),(1097,1040435979809628310),(1098,896281203341713490),(1099,103912372674645),(1100,1044962121102721159),(1101,79169199677481),(1102,999899734335553686),(1103,9445602261084432236694),(1105,56631627399206),(1106,1148524020133961878),(1107,118211594346631),(1108,1153045212618424492),(1109,1139534415078768788),(1110,77380661425339424065429681),(1111,139101174472878),(1112,68725181661237),(1113,32989040254996),(1114,106115154362518),(1115,17114259637),(1116,9445881518899099713708),(1117,125355601207437),(1118,1148518522240204950),(1119,46734747664437),(1120,117107988775046),(1121,14295408774),(1122,2109620692289712716710386317246500),(1123,959366238378991749),(1124,15435898981),(1125,990909028157669508),(1126,454896551270432809),(1127,9445872512250003554485),(1128,31131979875570177766735876),(1129,9445881522749001416894),(1135,140204712845505),(1137,7674777876553801015436),(1139,3837386691973973729321),(1140,936862535100989575),(1141,139102516822221),(1142,69822679752751),(1143,4353679326865501896711),(1146,118211393142934),(1147,4353900032388126400519),(1149,9408965508355497582782),(1150,572024230804594735),(1151,9408979022453853921468),(1152,140204712927452),(1154,127008492937426),(1155,3099395315889445421062),(1156,1098981675453816980),(1157,1153061709319749815),(1158,38387232159441056772317225),(1159,30239858483222),(1161,4353679326866038972454),(1166,486445941273698340),(1167,35667149065323536439697440),(1169,860252403705200678),(1171,486445941273698372),(1174,968378385771675814),(1176,69825297129531),(1177,141304359002176),(1178,141295700901952),(1180,130857387729111),(1181,4353900032388327727111),(1182,56631627014151),(1184,4686022498754260246607),(1185,38387748641262869798314016),(1187,1837528577391312965),(1188,127008023158934),(1189,60480052568102),(1190,3837386693623241170985),(1192,563003286044188704),(1193,68725584339004),(1194,1819489987478298665),(1195,495452590638030889),(1196,50583642480708),(1197,138553499295951),(1198,68725987065888),(1199,69827377766465),(1200,74357498236005667501957255),(1201,14967038156),(1202,121502545199136),(1203,119861197504711),(1204,127008492937366),(1205,135254360342735),(1206,127557309087877),(1207,77380661420849021262217422),(1208,936857587298787463),(1209,8191322751502737924134),(1210,122060220588167),(1211,1040453574142902404),(1212,4021840609817492029444),(1213,269901155104287026273338302525),(1214,463906499438460975),(1215,4353895502396998729735),(1216,140202431144134),(1217,42374132388109497791028127430919815206),(1218,563017030878896181),(1219,9335151485721131761812),(1220,243207025469734916),(1221,571992890830938144),(1222,1153045214564835488),(1223,140752589545632),(1225,1139534415078654100),(1226,9445872482560639352992),(1228,1107986125593673863),(1229,1108007568553951415),(1230,9408979019154983493822),(1231,10134536324),(1232,10738630791),(1233,73753035317174659844440212),(1234,51682885648406),(1235,83019436843093),(1236,3689691126247949647876),(1237,81919790997589),(1238,106115691372716),(1239,88517196365916),(1240,572022030170832955),(1241,959370086871089300),(1242,572025878663045180),(1243,1108003720128938134),(1244,1099004217925476562),(1245,563000535318634528),(1246,68725181661252),(1247,34088551882774),(1248,572010484829167681),(1249,77380661294717441678770326),(1250,47834460618805),(1251,68723168157716),(1252,35737685082132),(1253,35737819324436),(1254,1148545463832297679),(1255,720658413684662405),(1256,1031427680908943508),(1257,53330676531260),(1258,68723839320096),(1260,17114521813),(1261,46733606690866),(1262,46733606707253),(1263,125908377288852),(1264,1040449725517054102),(1265,8449568142649491169340),(1266,12953223304),(1267,11342626964),(1268,1153061708312993982),(1269,1148557008569901229),(1270,1108003719927685270),(1271,10067542161),(1272,436884902143926289),(1273,1108007568553951367),(1274,12953124887),(1275,139102651064525),(1277,1044953324808372359),(1278,35738289045521),(1279,1139534415682830529),(1280,81917978796085),(1281,562985691240636436),(1282,125909182636167),(1283,81919455436868),(1284,125908847075476),(1285,125908847075509),(1286,35738154827793),(1287,15369674899),(1288,1013430876397756576),(1289,571992890830938160),(1290,81922005327925),(1291,114362498449541),(1292,4686004455216075153430),(1293,15503909011),(1294,9003038028203050582164),(1295,1062977070777794597),(1296,968387732627292295),(1297,118208238616712),(1299,9076622340864584368191),(1300,1108007568822427798),(1301,135254628819094),(1302,563009333223759925),(1303,35738289086496),(1304,8560329682331811217544),(1305,10738647175),(1306,12282232967),(1307,6161744002556537618502),(1308,2576009637333004807194080471728132),(1309,1040432131183288470),(1310,1013427027099844741),(1311,98410317651988),(1312,292763115588943889),(1313,122060220833975),(1314,1031424932129874068),(1315,454893802491289620),(1316,11342708886),(1317,15100723335),(1319,562985691710398496),(1320,12147925126),(1321,139654017433777),(1322,1031427681311695017),(1323,1040435979809603750),(1324,47834460635158),(1325,38386715538020300621275180),(1326,5963320608758734235036160794886150),(1327,1842018980395655174),(1328,563003285440069692),(1329,77380587633871626241040558),(1330,12752183462),(1331,563017029805056045),(1332,28110661563314022130049030),(1333,1148541614467629239),(1334,160629894301343519389951444589643965808644),(1335,563000534513369133),(1336,391858251249369095),(1339,125906229543045),(1340,68725987065921),(1341,1098994319703179412),(1342,382835656684118022),(1343,9335097462319832539309),(1344,140750441922748),(1345,125908511531156),(1346,9335178535359059173437),(1347,563003285574426644),(1349,1031430430090764457),(1351,100616052572296),(1352,92919471194260),(1354,572010485164728352),(1355,127556503273543),(1356,92919471177861),(1358,125908847075538),(1359,59380540940324),(1361,463926291520200745),(1362,454892702778163205),(1363,9408979023553500029150),(1364,4353895502396998885398),(1367,1134976383651856436),(1368,14429642884),(1369,4649011904371877331020),(1371,531472588476825619),(1373,118209648001171),(1375,4686004479955556556822),(1376,17047142519),(1377,14362787959),(1378,3763487110841554223108),(1379,38386900045993434027507756),(1380,222853690697250030531020988462),(1382,30224768984008543076139012),(1383,572017631654699070),(1384,92919471194247),(1385,14905261978522136944672),(1386,35667370430758766541848598),(1387,122060220588179),(1388,454892702778335252),(1389,17047535735),(1390,1071983716921057446),(1391,71939646596761015184359593),(1392,118211661512887),(1393,247606143699950350403966746630),(1394,454899300049502253),(1395,1783478785128718412),(1396,68725181481013),(1397,77078245480485829779841196),(1398,14765695109),(1399,81922005590101),(1400,3763541157889266212870),(1401,463904850171043881),(1402,3837386668332997222408),(1403,14429716615),(1404,50583374045237),(1405,10738622600),(1407,123709353894021),(1408,11342708757),(1409,12953395348),(1412,81917643251765),(1413,4353854987594686193683),(1414,12148015251),(1415,118211795378312),(1416,118209782218888),(1418,4686004471159463534630),(1419,382843356084346900),(1420,15100993705),(1421,11342708759),(1425,1044934630695026821),(1426,1108020211259728038),(1427,3763500621640436334596),(1428,68726725238869),(1429,14899929286),(1431,69827377856572),(1432,90713736257556),(1433,4686022498754864357455),(1434,14942326625993236824068),(1435,19608222563471558257229542987000856580),(1437,463926292795170823),(1438,143617668984422448746939432964),(1441,53331683287072),(1442,30829748429675369062522886),(1443,105007723020320),(1444,1819524072808636460),(1445,563017029469773901),(1448,1153027620096893088),(1449,68726725247041),(1451,68725181521973),(1452,4538430527368699109414),(1453,418867754385711137),(1454,53332488618049),(1455,14647106637931078631428),(1456,4353900032387388465159),(1457,4353900032388126728239),(1458,117108055801989),(1459,35665710034617308832768041),(1460,53332018733109),(1461,14647097629632178044934),(1463,9297915665721472647188),(1465,35738289045525),(1467,15089828495700107870212),(1468,9408979023552627589310),(1471,4686036009552672604239),(1472,807172572689305748030863581190),(1475,31435797989182994966487072),(1485,68726724984891),(1493,14905541204448014311456),(1496,454899300049428500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c0a582bd0f2d 0x52e2fd812d01fb 0x3f20abc797064d 0x7463dc80fd8bf6) (w 0xfdc04f825b00f1 0x17ec00183db025a 0x3a03cc0510296 0x94412080cf02a2)) (q (w 0xb0c4d582551522 0x4b400186e10af2 0x57e3ad815f03bb 0xca419182e50f2d) (w 0x14403c815e83bf 0xbe42f840518e1a 0xf6c08540798b32 0x183c061890e8217))) (q (q (w 0x161416a860b062a 0xa7c4dd864a82bf 0x1b44101c15f03cf 0x127c30342118dbe) (w 0x52210bc051060a 0x9245378633099e 0x170c1c4854b15ce 0x1b7c36782ab0b8e)) (q (w 0xc5c0f58312843f 0x8ee155823983ce 0x1bb2129c6e30dfe 0x94c085815f03ce) (w 0x1d6c1ed83f5002e 0x6144c186e883cf 0xc043c082b102ca 0x94e2cc86ed01a2)))) (q (q (q (w 0xddc32c81e716d2 0x11a41c084a315ce 0x5c10f846b08de 0xc1ed83f50eb6) (w 0x171c184875283cf 0x79c5ae425f9696 0x1964092821083cf 0x5c235846f15ce)) (q (w 0x11a400181a909e6 0x1443ad83db07ea 0x49410141a9842e 0x5c10187448423) (w 0x4943ad83db07ea 0x11bc57386590dfa 0x1be2101c05108d6 0x97a10bc6ff02d2))) (q (q (w 0x97e1ed83f50712 0x1cec0a985110279 0x2fc10b825f027b 0xe04257811f1522) (w 0x1d6c04f8203065a 0xf6c02883f50656 0x9220d4c8b70352 0x6a40f342038a96)) (q (w 0x196410841a980a2 0x5c235846f15ce 0xcb40b4873c83cf 0xfd4195809f03ce) (w 0x5a63a486e107b6 0x1bbc08589471459 0x6a43a4870102d2 0xf6c1fa875b0006))))) (q (q (q (q (w 0x42e028846f08d6 0x28c014893d0251 0x34439e8a3b0e86 0x2abc0d486e1148a) (w 0x27c0018247047a 0x11ac1ed83f50eb6 0x42c12e805108de 0x18409386cc82d3)) (q (w 0x1d2437780d10476 0x87c085809f0352 0xfd43ad801702d2 0x186001805107b6) (w 0x1bbc32c83891459 0x5a40d480610e92 0xf6c237846b07ea 0xdd436b406180a2))) (q (q (w 0x47c548410b8006 0x185411c810b02d3 0x2fc04580c30562 0x5c04f83a9082e) (w 0x1d6c1ed858507ea 0x2acc15889528217 0x18402886fd0216 0x6a609788428217)) (q (w 0x1cca0f3c0030dbe 0xc08586df0352 0x8463ad809f00c2 0xf6c1fa838916a5) (w 0x87e28889a2842f 0xcac04f82170279 0x4f61ed83f5065a 0x84409e82170dbd)))) (q (q (q (w 0x4f63ad80510006 0x42e02882170215 0x1bb2108c4e902f1 0x4f41fb810b0156) (w 0x22dc370410b87b6 0x85e0858003027b 0xdac28780290e7d 0xf6c1fa832b00ce)) (q (w 0x85c1a383a9081e 0x594451873e8053 0x105c05f8a3b0f92 0xf6c10b823d0052) (w 0xa63a385850216 0x291401488b70e79 0x42c3ad809f042e 0xa421787ec8053))) (q (q (w 0x80c2e1402980a2 0xaac10bc4cf0407 0x1b6a11cc6eb145a 0x4e427684dd0a16) (w 0x2acc12483a9075e 0x170c4a9854b0a8e 0x28b415585150712 0x8e419586cf0db2)) (q (w 0x16141ed83f50052 0x8ee001805100c2 0xa423482530ddd 0x8ee085823b00a2) (w 0x29bc124863b0291 0xaac1c485c30a96 0xa411c823b145a 0xf6c3ad83f5002e)))))) (q (q (q (q (q (w 0x14f2014c0510006 0x9d44478379030a 0x78417c8aeb00d2 0x3c0a8802f04a2) (w 0x3bc09a80cb0596 0x8f42cc88431332 0xc1419589ab00ce 0xf6c1fa80030dbe)) (q (w 0x1ccc3a4805108d2 0x18608580610052 0xa403088090dd9 0x231418b402987b6) (w 0x95412b82990272 0x29c4117854f046e 0x494051815f0252 0x5c04f80290af2))) (q (q (w 0x2b9c235846f0eb6 0xf6c02883f5065a 0x14c41fa40618dfa 0x184028875b07b6) (w 0x1b8403e86d680a3 0x14401484690006 0x1a60d4873080c3 0x1cd403ec0670ed9)) (q (w 0x14404f80688217 0x1863ad84c700c2 0x1fac2b2830311a5 0x54c2bc89d104ae) (w 0x165417d81cc80d3 0x270a094c8b90386 0xc0c2f9415f8606 0x221c2e584e0839b)))) (q (q (q (w 0x15e40a989d100d2 0x1a40d4872c80d3 0x1cf40a9821e80d3 0x15e4234804300d2) (w 0xfdc1fa832b013e 0xa41ed805100c2 0x5f417e8a648087 0x27c12a87eb027a)) (q (w 0x8f42bc80030eb6 0x4a2014c0290086 0x2be4375404382be 0x14622680298052) (w 0x1faa030c8430dbd 0x15e42fc85d302be 0x4a636f80698b5e 0x105c05f806903cd))) (q (q (w 0x11a41ed85850752 0x3c02a876c80d3 0x105c05f8129027b 0xc23485850752) (w 0xf6c03480b5015e 0x11545598731025e 0xa4214843f08ae 0x2fc52c406980a2)) (q (w 0x79e22b802883c3 0x1a4014844d0dcd 0x8e62148ab2843f 0x1bb411dc5f904c9) (w 0xa421f846903ce 0x1eb2034c069043e 0xdec08e421f81aa 0x614122820b0a7a))))) (q (q (q (q (w 0x1e0c2fb81bd037e 0x344180819f0f02 0x47637b85990b5e 0x1ccc00186d708d2) (w 0x1c1a0cfc1e700a2 0x67c11889db0296 0x79c02886d70e66 0x5220cfc0690006)) (q (w 0x89440741bf8c5e 0x77c13f8327059a 0x28fa0f3c5fd05de 0x3440e38783013e) (w 0x94e097819e838f 0x97e36f83d30da1 0x98e37880fd0dfd 0x1b7c36881070da5))) (q (q (w 0x3140f3870e820f 0x11a4001810704c6 0x1a40cf8247087e 0x41e129802908ae) (w 0x1bfa0f3c00304bd 0xaa40f381c7018a 0x11a422b8253020e 0x67c0348029087e)) (q (w 0x41e1088552818b 0x18bc2a984cb0291 0x24430c86090d26 0x6415081030566) (w 0x115c3c3824b07f2 0x31403d82310156 0xc2c283db00d2 0x205a034c0290852)))) (q (q (q (w 0x70a048c57d02a6 0x8e2062c2fd05ee 0xa6014845500a2 0xea420b80bf0215) (w 0x1b842c283db0052 0xa602880690006 0xd7c1dc83bb0bd9 0x27c0b484a880a3)) (q (w 0x48c35d40698eb6 0x1b4c254812d0fb2 0x11341ed83f7013e 0xa40018881017e) (w 0x220405f80688207 0x132c215855280d3 0x12741be41498c32 0xa4034419f892a))) (q (q (w 0x522081c44d0206 0xfe4126824b154a 0x71e01c88768293 0x21408141e78822) (w 0xa444041038052 0xbd40af80068423 0x4dc2fe80bf091e 0x1b5c36986cf1102)) (q (w 0x27c54840078006 0x8e6096875b02bf 0x2fc11c807d0e0d 0x4dc00842399102) (w 0x4422b87328023 0x1f2008c43f0eee 0x1c1c1088253817e 0x40c00382390022))))))) (q (q (q (q (q (q (w 0x2c043ad40118052 0x744376821188ae 0x1c00887b90dca 0xfda003c1030052) (w 0x9a2008c3db14fa 0x4416a8b7303d2 0x152c4d485190c8e 0x183c2e385c30712)) (q (w 0xa7c04580a90562 0x104401c83f707ea 0x115c44083db0b0a 0x4bc04781288023) (w 0x279c36f85f9091e 0x220405f83f7013e 0x4400183db0e62 0x23e0148103000e))) (q (q (w 0x2fc1fb812f02bd 0x23c36786e71102 0xa4081800307b6 0x123c0978042811f) (w 0x4a636f85f90efa 0xc21f80bf13ce 0x2bc05a813c82bf 0x10fc05f812902be)) (q (w 0x4439888810006 0x23c0148103000e 0x1b9c48086ec8253 0x44047843f0252) (w 0x1e0818029000e 0x4b407e88b10e65 0xc36b83db0e0e 0xdf429285d68023)))) (q (q (q (w 0x125424e82990aba 0x16bc08e8a690f06 0x10fc37b80bf032e 0x1ccc43b83f707f2) (w 0x1614208803910a6 0x220400186d707b6 0x277401480070206 0x4600381030022)) (q (w 0x28ea047c853000d 0x2ac00340fd848a 0x1b7c09b8318823b 0x1f8a094c6d30da2) (w 0x143c1e584b10a7a 0x1664410836b06d2 0x4f60338197037a 0x14441b850f0459))) (q (q (w 0x19c4f3800d027a 0xc1ed840d07e2 0x4dc3788599026a 0x1c3c0da89a70b5e) (w 0x1460018129026e 0x14409ecb1b1101 0x2b32028c0030252 0xfe400c81cb0292)) (q (w 0x3043c3824b07ee 0x144118807b1102 0x16141ed811d011e 0x91c08180290006) (w 0x29a2008c011000e 0xfdc028c0390552 0xdf2047c3db07f2 0x23c208410390e2))))) (q (q (q (q (w 0x47401488810b0a 0x1e003801107b6 0x772008c44b00d1 0x1cd40088749089a) (w 0x1c4400186e10052 0x4f2008c0070dde 0xa4008808f826e 0x1c38880030dc2)) (q (w 0x4441d87348023 0xa4388808f000e 0x4600380030dc2 0xc37080850215) (w 0xa40088881017e 0x15bc4274007800e 0x2542008c50f1476 0x15e44c340298246))) (q (q (w 0x3c12080290dbe 0x3a435d805f00ae 0x220405f812d0fb2 0x27c00186cf08e2) (w 0x1b5c09b81f68053 0xc367809f0052 0x10fc4ff8b6e8053 0x23e00183db07ee)) (q (w 0x11a444080bf040d 0x1b5c09b839d011e 0xc36780291072 0x182c0f781788053) (w 0xa4369408f956e 0x41a014c0070006 0x9ac13685dd05ba 0x154c2738682820f)))) (q (q (q (w 0x8ac5cd82850066 0x2bc2019c5a30bc2 0xb7a085c55309ce 0x161420885e10756) (w 0x984085411d87b6 0xeac32c8033023a 0xfe420885e10072 0x1d6c4408453088a)) (q (w 0x16141ed85a310fe 0xb0c0304033800e 0x14443cb81b280c3 0x1cc2085c1531516) (w 0x1dfa08ec00708e2 0x11c40078055019e 0x2c0c05a80af000e 0x6a438341298052))) (q (q (w 0x29220a4c00708e2 0x2d4007815f819e 0x1c1c0978149015e 0x1c23880290252) (w 0x1ee442180288253 0x526094800708e2 0x2a04194822505cd 0xaf43cb88a8832f)) (q (w 0x6d62ff8197058a 0x6d43768aef0291 0x4a437387b90dca 0x4a6014800708e2) (w 0xc82034c44d00d1 0x225c0a4c251034a 0x220416780bf01d2 0x4a4096800710fe)))))) (q (q (q (q (q (w 0xb9c0a441a58052 0x9440a680bf01d2 0x4b40d280611102 0x18601480030252) (w 0x220405f8ad1001d 0x4b403080af016a 0x1c1a030c1290052 0x4a4014812f00d2)) (q (w 0x4a4014813d00c2 0x4f603487b880c3 0x4a409e89a71521 0x1b9a0a4c0610052) (w 0x184094802900d2 0x27c01986ed036a 0x184372813d0292 0x7da014c0290252))) (q (q (w 0x1c23886d7025e 0x33c51940338006 0x2bc05a800f00c3 0x11c436b812f0066) (w 0x1902019c003000e 0xec034c1790f8e 0x2afc13384eb03e6 0xb5c23b83db082e)) (q (w 0x4a62c28003000e 0x4f600389c10051 0xeac27581f300d1 0xc16b85e7162a) (w 0x16141ed84110072 0x1b42034c0071102 0x4f436b80690222 0xce01480030066)))) (q (q (q (w 0x13242a9808d0ca5 0xfcc3f8829f100e 0x23632c85a3002e 0x232088c1c5062d) (w 0x168c5a5858507b6 0x11dc23a83db137a 0x23642880070052 0x299209ec1a90ded)) (q (w 0x76c3f5817d018a 0x4f42bc823d1212 0x1c238808d094e 0x534062408d8066) (w 0x4f63f5821f102e 0x5260c3850d035d 0x4f20bcc07d0e65 0x3c10f82fd0af2))) (q (q (w 0x57a09ec0d102f2 0x4f437b800f025e 0x27c05780b510a2 0xcc0038471011a) (w 0x57e05f89e6811b 0x4a405f89e70065 0x28da0bcc08d0052 0x137c0d7872f097e)) (q (w 0x15f40a985110292 0x3c02a876d0e5a 0xddc30c832f0656 0x2d43ad83f9070e) (w 0x30c0bc809f015e 0x4a430580bf081e 0x11d423b808d05ae 0x1c01483db08e2))))) (q (q (q (q (w 0x2202046c0330b0a 0x4a6019808d02be 0x115c09e807d0ded 0x1d6c4e08881017e) (w 0x4a404f80af016a 0x1c014808d0066 0x1bac014808d00d2 0xc42019c9c50053)) (q (w 0x5145a48ac711fa 0x1f6429802880d3 0x23637e8b190239 0x8cc00c80690665) (w 0xaa44ed824f0a96 0x19641f980290b0a 0x11dc1c386550cce 0x2652034c00708ea))) (q (q (w 0x1b4c44e82ed0bfe 0x47636880d1025e 0x1b7c08e80691011 0xcc04686d700fa) (w 0xc1ed846908e2 0xfe2019c029000e 0x16141ed888103ce 0x1042034c0330052)) (q (w 0x1461ed858500a2 0x14452481370e19 0xcc0148881017e 0x1f44008405180d2) (w 0x14422687308023 0xcc0f3888080a3 0x1441ed83f70b0a 0xce00186dd0052)))) (q (q (q (w 0x19dc2a984e9069d 0x9b413586410bba 0x14623b840f020e 0x9341c380190fc9) (w 0x105c06080ab07f2 0x161423a847700a2 0xf6c03d82310006 0xe0198029000e)) (q (w 0x183c32382dd0b51 0x8ac00c81cb0c32 0xfcc1c38a69049a 0x203444080c1117e) (w 0x1ec11885850006 0xcc014800707b6 0xe01483db1012 0x70a003c86709ed))) (q (q (w 0xd6c1a24029903e 0x221401440338a1e 0x6cc0fd87eb14aa 0x54c0338511035e) (w 0x14652984f48053 0x2b12034c1210d89 0x5340e1407b8076 0x1f612a8251047e)) (q (w 0x2a9a046c5390bed 0xdf2083c5350b2a 0xecc1af411d86aa 0x13e2094c36b06de) (w 0x82c2fb413d8a56 0x643e541498236 0x15542b084de82bf 0x9b41d4807a82f3)))))))) (q (q (q (q (q (q (q (w 0x1ee1ed84170e9a 0x6420d2c865001d 0x7bc0dd419183f6 0x2e0425241a984da) (w 0x5d60ba87e6836b 0x4a09ec3470279 0xb9c0ab401385a2 0x4b40cb82c5057a)) (q (w 0x65e290879082af 0xc8a032c0650365 0x4fc51c41bb85ce 0x7764f582e883a3) (w 0x16bc2f783bf11a5 0xe743b2820683cf 0x93c3de869883d3 0x1fac0cb88b883f7))) (q (q (w 0x6ea0cbc8d30606 0x4b45a842078266 0xcfc0ae84de8417 0x6d452f8678845b) (w 0x6d62c283db07ee 0xc942aa855900a1 0xb3c2d0811f0ba6 0xe8c56785e1095a)) (q (w 0x110457883a10756 0xe40da843f0892 0x11c43f98881068e 0x1462ed858507b6) (w 0x174a0dac88b0db9 0x263c1be85b108b6 0x6d42ba873110e2 0xc2808051025a)))) (q (q (q (w 0xcac59884de80a3 0xa6405582398f5e 0x6d42ba84c500a2 0x1cfc0ab80030a02) (w 0x79c21a837c80a3 0x1e441cd81dd11a6 0x15d43a385950ede 0x14dc4ce423f836a)) (q (w 0x1d1c0ee88af04bf 0x13da11fc23f036a 0x55c11f42618a6e 0xc028823f8e7e) (w 0x131453f81ba80a3 0x14042268471135e 0x81c39841bb836a 0x14040dd84c514fe))) (q (q (w 0x14400186eb036a 0x6ec16186ea8377 0x113454a405180a2 0x1cfc0ab80508377) (w 0x2c9a028c003047e 0x129404580a90072 0xf6c1fb87f31102 0x17fc398844d08e2)) (q (w 0x14602885fb0e8e 0x1baa045c1570db9 0x1ce439880291016 0x140c04585ff0dba) (w 0x1441ed80030a0e 0x4b4068889e80a3 0x1e00384fa8117 0x22bc16282e904bd))))) (q (q (q (q (w 0x146028870c840f 0x16540e1881904c1 0x97e19b87f4847f 0x2472019c0590065) (w 0x59409e40598a0a 0x98608f8b46827b 0x242a131c0d101e1 0x67c485426588d2)) (q (w 0xa060e8824884ff 0x20b2036c06d0b9d 0x66618080d10332 0xa5c04e843907dd) (w 0xe6204ec2430ffa 0x8f453b4027804e 0x69e2fe81a68507 0x2862142c5810861))) (q (q (w 0x15f411642878b1a 0xa262838af4845b 0x2cca14bc5910545 0x163458a42a38b12) (w 0xad62c98b60854b 0x29b2002c005011d 0xadc574408f8b26 0x162c980048573)) (q (w 0x65a03dc59300f5 0x4bc4c742bb891e 0xb2e1d984f48583 0x40e097898f0205) (w 0xb362af856b04f9 0x3140e185b30139 0x14d41e1409d8fd6 0xafc43142df893a)))) (q (q (q (w 0xc0c04642bf8af2 0x1fac03e408d893a 0xb8628386dc80fb 0x1fcc152813d0bcd) (w 0xaa411c413d88e2 0x8e600185010156 0xe941c0846b0fe1 0xfdc2578827002e)) (q (w 0xf6c226812507ea 0xc0da84c700a2 0x1cc42fc82ba85c7 0x1cfc3a3859505c6) (w 0xaee0da857505c2 0x40c22d84830971 0x17243ff4103825e 0x27f2172c575087e))) (q (q (w 0x4c2173c6c91136 0x2842098c2e70eaa 0x4c436e42ed8796 0x9da081c10305ca) (w 0x142098c5610ade 0x6d426285750472 0x1bac00182e10e7e 0xd1c0f0868e8473)) (q (w 0x62443584fb0412 0x131400185010b3a 0xbde1ad800e85cb 0xaee11c82bb0005) (w 0xfc420682e50139 0x131411c8a7f0aea 0x14040da82e10e7e 0xb5c081409d8006)))))) (q (q (q (q (q (w 0xb8c398809d0dfa 0x1cfc262825f0576 0xf6c0da82e10aea 0x276001850100a2) (w 0x40e39e85030e85 0x14ac13e82cf0bcd 0x2fc27d84f90ade 0x16743f98415068e)) (q (w 0x344098423988e2 0x1f62bc807c8263 0x2a5a15dc8c90e71 0x14043d78a590656) (w 0x20e439882530006 0x8fa129c09d00ce 0xbe452b856f0486 0x3d4129423f830a))) (q (q (w 0xc5c05f816881eb 0xd1c12a829914b2 0x8340ff8adf15ba 0x6f40e081810362) (w 0x27c07a857900fa 0x14415d806704a6 0x14604e80030a02 0xdf20b4c0c504f9)) (q (w 0xa404e41bd8902 0x7ea028c0f500a2 0x51c359409d8282 0xdf207ac145049e) (w 0x79a0a2c45d08ca 0x9943a3414785de 0x16bc42a87588383 0x28bc37741fb8aee)))) (q (q (q (w 0x94e16783010e22 0xc4c12582cf1065 0xddc4a184ac84cb 0x110c227861908e2) (w 0x2622171c585126a 0x142434c42e582f6 0xbee09f861485df 0x9ba0fec1fd0385)) (q (w 0x20a2137c4c502aa 0xb3c29584f90bb2 0x8e42a487510bc2 0x192a11cc59d08e2) (w 0x10ca17ec29d055a 0x192a184c47507c2 0x92a185c2a10566 0x15bc52b430d8466))) (q (q (w 0xd1c29582cf09fe 0x1054209878b0ea2 0x444127430f8b3a 0x1d4409e4111854e) (w 0xec209413d88e2 0xc7e2c980c304da 0x8e2190c34106f9 0x23a11cc58b030a)) (q (w 0x23e11881410276 0x4ee05f834710f5 0x1fda193c3e31615 0x274a194c2dd02ce) (w 0x1042197c2a9059e 0x32c07e433790e6 0xd06576800e81fb 0xcde3a883370bcd))))) (q (q (q (q (w 0x3a1a2c9cb0df9 0xd2605b80b11496 0x264c0758021001d 0x3ac02b88ab07d2) (w 0x1d8a010c349025e 0xd2e0588349816e 0xd3e1c783b706f9 0x118406480cf0681)) (q (w 0x30c47740218042 0x8601087308683 0xdd60a0884d1199 0x1abc1c3c09f0811) (w 0x93a1c5c577013a 0xe3e0a086af1092 0xe4e05080a70c29 0xe6602880210e35))) (q (q (w 0xd041c9c3930615 0xec611888cc8743 0x51a1dcc0b10809 0x29c55241478b32) (w 0x93c11a8906877f 0x23fc14c82490787 0x2a7c59d85150712 0xf260288aa30282)) (q (w 0x15dc22e83e70801 0x119428f87588797 0x2fc021849d06fa 0x1bf4118816f04da) (w 0xcec1e5812d0632 0x15dc1e4873913d6 0x3443c043198b0a 0xf4e058800e8793)))) (q (q (q (w 0x9d21eac2311551 0x9d620385630ae2 0x105412583d90cc1 0xe1c35643e18eae) (w 0x17cc19884aa870f 0x255c311852b0cda 0x2a7c0a184d1056a 0x1304281858502de)) (q (w 0xb0c26388ce8287 0x2fc0968042856b 0x1b74170816f15aa 0x1ce44f581c31516) (w 0x14ac29c873f056a 0x79c37e85f30b2a 0x11941be827f093a 0xbd4375877708ba))) (q (q (w 0x2e412d42b58b0a 0xaa4378425b825a 0x16bc1818a6287c7 0xca41d087868607) (w 0x9521d0c58b0462 0x102426b42558172 0x1b741ba873887df 0x41e245810686eb)) (q (w 0x5c4aa817b0c29 0x93c2a88233046a 0x14240a088cd0d5e 0xaa43d883f98b0a) (w 0xbf45694409824a 0xb541078314881f 0x19645d54413881e 0xfa4035442788da))))))) (q (q (q (q (q (q (w 0x1d94576840501d6 0x2bb40b0442b95da 0x10be08f866482c3 0x16602c81951295) (w 0x27c418b8b6305f9 0x49432c86850436 0xe041c284d0832b 0x65628484c1032a)) (q (w 0xa0217ec5851285 0x8c41a0832705b6 0xd044d881d08503 0x8c419382810492) (w 0x20e03180828503 0x14540da829906e9 0x22c45743758dd6 0x10c6475837c8117))) (q (q (w 0x6d414c838b0e71 0x15a42d884308717 0xdd61ba85770b9e 0xe5c218c0b90805) (w 0x10c2219c2c70a4e 0x173c2d8837d066a 0xdd62bb83750866 0x15a436e838b0dd5)) (q (w 0xe2e2bb837910da 0xdd41c582c30e19 0xbcc29c89e886eb 0x88c03a801a85e7) (w 0x47c09183c50d76 0xbcc36a84a9094a 0x51415e82c5115e 0x119421f840d0da6)))) (q (q (q (w 0xaf629c85f280eb 0xb1616288af05d2 0x6e2174c37d0e8e 0x1b9438888cd0462) (w 0x11a423882e90e12 0x127416241b98532 0x1d5c05382e4858b 0x93c2a88231046a)) (q (w 0x1bbc174c141119a 0x16141be82c50e7a 0xba437242c58532 0x5c17242e98e12) (w 0x93c2a882350eae 0xa043578141119a 0xb143758739046b 0xa642c281b905d2))) (q (q (w 0x14e40cf81cc8373 0x26941ec8768833f 0x2e44f780bf0eca 0x11c425481230d82) (w 0xdf43f5819f0e22 0x119403a81b90586 0x6d41ba843f08ba 0x15dc1c3809c80eb)) (q (w 0x27412a86ee813b 0x1cf428a85690ad6 0x15dc3b784190ba6 0xbd40968324833f) (w 0x1d1c3c8852703b2 0x1b740cf84650aee 0x10bc254419f836a 0x20e03980828373))))) (q (q (q (q (w 0x1baa0cfc19f0e19 0x106428a8739013a 0x15dc2e981b50ad2 0x15dc2e9856b04aa) (w 0xc8a12ac0750dba 0x50437542c5823e 0x174428a873909a6 0x11c42f285a10a8e)) (q (w 0xb9416782c485cb 0x6e423885850952 0x6d42bb8255087e 0x1d40cf84710dba) (w 0x1b9405c83ee8373 0x174c28a8569013a 0x27638485770832 0x149c20385690ba1))) (q (q (w 0x21c01181d7004e 0x1b0403180730102 0xdf408f8123078a 0x117423284a9094a) (w 0x11c40dc809d087e 0x15dc03a86dd033e 0x22541b44027836a 0x23ac03183d900eb)) (q (w 0x1ce41fc86ea8103 0x27618b86dd010f 0xc5c44d83c50101 0x16bc3ac886d072e) (w 0x15dc25686dd0e8e 0x20601382990b0a 0x145429580590e7d 0x1fac3ac85f31056)))) (q (q (q (w 0x11a436e87390e8e 0xc4c167809d0102 0x49414c8027062e 0xaf43f54059804e) (w 0x1b74043874706fa 0xc4c25482cf08d2 0x11940928299062e 0x9c02c843f08ba)) (q (w 0xbf421386dc80b3 0x11c449884ad0706 0x9c02c81250103 0x50c2ca873e80b3) (w 0x20c17340878be2 0xf1437e8087059e 0x7640f284690382 0x149c1be84a9095e))) (q (q (w 0x14541cd843f08ba 0x1d1c2d787910ba6 0x1b742bb80510e72 0x1640928081024a) (w 0xc6439f4027804e 0x1d1c16182070dd6 0x2b5202cc6dd0e1a 0x46c170816f017e)) (q (w 0x14ac1e0873f025a 0x7740f385f30b2a 0x1614386837d0dfa 0x6e095801a8107) (w 0x12a423480790105 0x2fc55440798b5e 0x127402182310e7e 0x51c0f386fd0b2a)))))) (q (q (q (q (q (w 0x47c386837d03ba 0x148436e858500f2 0x10fc01387910a3e 0x15dc2d785d308ba) (w 0xad4386405980b2 0x1bf202cc74700b2 0x11c414c82810116 0xb0c36e86eb0b0a)) (q (w 0x20e06888b480f3 0x1e6386807900b1 0xc9c11581d10741 0x11c41408231063e) (w 0x22e36e80878b0a 0x1bf4045825b0dd5 0x1c3403c80590416 0xc7c17d824880b3))) (q (q (w 0x161400983270462 0x1e413f86fc80f3 0x147c18b82150626 0x282c37540798eb2) (w 0x16401380790117 0x1e64b286dd0532 0x226c05f812b0085 0xb840b7831715aa)) (q (w 0x17cc2ca852b0e7e 0x15dc0fd83030be2 0x23a021c5af0dba 0xb44047c0a1014e) (w 0x83c18983450492 0x27637e8231062e 0x1bac3f585390399 0x1174232837d013a)))) (q (q (q (w 0x11a40e086fd0086 0xa6402c858500f2 0x16409287470dba 0x2d2417e86868087) (w 0x86c18984ad0706 0xa642388317042a 0x16402181250dba 0x226c039801a8087)) (q (w 0x158c4ef401b841a 0x1ec4375879d032e 0x4942bb80510036 0x12bc2548469078a) (w 0xdf421f85210dba 0x4943c8851f08ba 0x15dc3a385af0ba6 0x16401380430102))) (q (q (w 0x6e3988059024a 0xcc2013c02301e5 0x10e0e786af014e 0x152c1c289410d39) (w 0x1661598ad905de 0x1443ce812d0855 0x43c02140798aee 0x1a843348079039e)) (q (w 0x24d417e86590cfe 0x10fc02885b90e72 0x14c00740438886 0x127c021801a8103) (w 0x12b425483830dba 0x162021c70d036a 0x41407f84a50612 0x1662c282350212))))) (q (q (q (q (w 0x88c45d83c511c5 0xafc12884a506fa 0xb0c21f845d08ca 0x164375879d00f2) (w 0x1ce438689350d92 0x127c00d80510b72 0x48c08f81b50dba 0xf0c35740438086)) (q (w 0x3ca02cc141119a 0x11c449a407980c6 0x6c02185b9013b 0xc9c5bb4043893e) (w 0x10441ec877081ff 0xb54207410f8746 0x1a140b089f10dfa 0x10fc25683830cb2))) (q (q (w 0x1bac09284a90886 0x1024375810f0812 0x12a421f84ad0dba 0x43e2c28043024a) (w 0x104c0a1c85f0dd5 0x494257844f0cb2 0xd0405f81b6828f 0x6542a7854d13de)) (q (w 0xe141c086c909a2 0x104c33b8659078e 0x1024092879d0286 0x18140a385850a12) (w 0x127c00d80510812 0x11bc36e8043060a 0x10e39c810f08d6 0x3c1ec805700e9)))) (q (q (q (w 0x2bb4507840100eb 0x10fc2c285770676 0x43e25683c50952 0x2bc208ec11d06d1) (w 0xe620884150072 0x6c2dc809d021d 0x20204ec043093e 0x9a0a3ca0f15da)) (q (w 0x12941be83c500e6 0x18c0a3843f08ca 0x11c408f81230d92 0xcec1e585b9126a) (w 0x274021849f0036 0x27605b8080804f 0x1bf412980d10235 0x1cc095841310be))) (q (q (w 0x1b741be86c90cb2 0x110c2544147860a 0x1ac1b4416188d6 0x2bb403a89b8832b) (w 0x12a4256843f078a 0x1d6507833b0b0a 0x1ec4088820f0d69 0x27c01882a9032f)) (q (w 0x282c201800f0dd6 0x67e507833b15da 0x86c20987b10285 0x51e36e81470cb2) (w 0xda44f7813b080d 0x18c09580730046 0xf140a383c70d92 0x10fc23284af06fa))))))))) (q (q (q (q (q (q (q (q (w 0x5842c286dd033e 0x11c4234833b0796 0x10c013807508de 0xc1430240438aee) (w 0x9c24f801b0086 0x55c00dc027024a 0x10e0848b5a804f 0x12a439c83bf05c5)) (q (w 0xc7c2c28327060a 0x2bec04e40758462 0x19c09188430d92 0x6c2dc8075023e) (w 0x6c0bf86eb004e 0x16e449a8156804f 0x27606882f080eb 0x3c2084c6fd00ce))) (q (q (w 0x47c03388430696 0x9c084801a8277 0x71416887e6804f 0xc5c189801503d6) (w 0xaa411888b30492 0x1bac3ce807c8213 0x55e013870c828f 0xc9c118831f0211)) (q (w 0x3ba084c1570b0a 0x1e7457688cb019e 0x1440abc0670dd6 0x424254843f0036) (w 0x232c06a80ee8213 0x19c375879d15da 0x24ec07a419f8dfa 0xf840f5809f0e7e)))) (q (q (q (w 0x34407780110626 0x67c57682a90f62 0x161439c86fd00ce 0x12a421f81090e1a) (w 0x9c00d857700a2 0x9e09d801a8023 0x14441b740118022 0x4207ac0670676)) (q (w 0x4600d813b021e 0x2d7a084cb47043d 0x1d4386410f8182 0x1d600d801108e2) (w 0x19320cfc56d04bd 0xddc16a82d1038a 0xaa422783130492 0x11ac23782310f62))) (q (q (w 0x6de25780750022 0x2b2432183c70439 0xb5416881c50373 0x1ec415483130492) (w 0x6c0c981b70462 0x1d4008846b08de 0x231a03ac075024a 0x33c046800f0aca)) (q (w 0x1194077837d0192 0x55c3ce814708ba 0x14403385af0dd6 0x210a03ac0750036) (w 0x4b41788afb0692 0x1d43a3408d80ce 0x3ba03ac01108e2 0x87c09888351182))))) (q (q (q (q (w 0x19c180859901a2 0x16bc2bb814b0de2 0x3bc04f82648193 0xaa437e859901a2) (w 0x6c03a80c900ce 0x3c180821e8263 0x51e05b80b10f32 0x1b8c4418571118d)) (q (w 0x3bc3b280d1067a 0x4940988067028e 0x1d400d80510192 0xaa4084800e8193) (w 0x3bc05b80b10c52 0x23406887110276 0x1d4064870100ce 0x6c028801108e2))) (q (q (w 0xcec17b836a8023 0x1d61378067141e 0x236386808d0035 0xd1421f809f1411) (w 0xaec07a83c5095e 0x4400d84e50dd6 0xfa41dc40c9811a 0x2bb41b6835b001e)) (q (w 0xf1421f850100ce 0x6c2bb84ad0952 0x6e45a141098022 0xc4c16a82d10f3e) (w 0x1ce457282a9062e 0x6c0c986fd0462 0x11bc2358075011a 0x44280801b0212)))) (q (q (q (w 0x236064873f0dd6 0x7fc27c835b133d 0x3bc0c08b230362 0x1f605c806700fa) (w 0x44280801b0576 0xa6046801b0052 0xecc1be819f11d5 0x19c07a83cb06d6)) (q (w 0x6c15d833b0aee 0xa2046c0110a02 0x8e43a34027804e 0x28c4007814f047e) (w 0x3f403e80670f9e 0x23401385010036 0x140404680750022 0x982008c01b0022))) (q (q (w 0x43c4bf401b8552 0xb4400986470c2a 0xa624581bc804f 0xc42008c0110041) (w 0xd0c270402185b2 0xe4c466407582ba 0x121c20d407d95b2 0x32602f8b64811b)) (q (w 0x211207ec44b0b85 0x156c20d4109824e 0x4c611789da824f 0x2cf209dc7df07ed) (w 0x116425b414782ce 0x4438d414b8906 0x574007415780a2 0xd841b18a2902f2)))))) (q (q (q (q (q (w 0x1b43938793083a 0x44c07b84b502ae 0x12e409980f90592 0x116c2e985cf03c6) (w 0x1f14393406d8b62 0x1c9a036c15700da 0x156c21e8113083e 0x16c40ab806d0aaa)) (q (w 0x2c5a036c45b0972 0x4438240f78156 0x48452040f98e06 0x4ce2aa8b248227) (w 0x5e62ff848300d9 0x178a0c0c3510835 0x1604395419f96b2 0x6062428180836f))) (q (q (w 0xdf40dec4851319 0x14439341c1826e 0x21c40e0871b039b 0x4dc2ff846102f2) (w 0x7040d1837c8383 0x4dc0bc85ff10e2 0x106c2b684fe82f3 0x11fc03641a38b36)) (q (w 0x49e2aa812680db 0x21c40de806d06f9 0x232036c1370bfe 0x157c3e1408d8b2e) (w 0x165c2438b78837b 0x73e28a85c68383 0x1bca0ebc2130d09 0x1c520ecc6f500a2)))) (q (q (q (w 0x11e20eec0510022 0x4944c541e78ee6 0x7fe15589b483f7 0x8c405280ad0c4d) (w 0xef41e08424840f 0x2daa105c11b0b2e 0xf7c1fb4213814a 0x1dc1de8116842b)) (q (w 0x117c4374077883a 0x87e2268610843b 0x1f02111c4590971 0x81429f422b81a6) (w 0x20f211ac4fb09ea 0x10fc3ea42398462 0x94624289f2847f 0x1de2129c47f13e5))) (q (q (w 0x13643f44255826e 0x2dc203425b86ce 0x98605c89b2816f 0x1d22137c82f1199) (w 0x9fe02883db1162 0x9aa140c2b70405 0xac450641a98352 0x11fc51442b58436)) (q (w 0x2de19e80b6857b 0xafe225874f095d 0x1082161c3b507ad 0x27dc41f849312ce) (w 0x25da162c0e307ca 0x128418a42c99562 0xd9420142e38bce 0xb9e2cf899a85cb))))) (q (q (q (q (w 0x45a174c39108cd 0x11a4595411780de 0xbce47b897e85df 0x27ba178c0d305e1) (w 0x81427d42f781a6 0x166c1ab84c50a16 0x1aa102c53b0a7e 0x8dc146406b80be)) (q (w 0xa2e069828a851b 0x9e217dc35d13c1 0x37e2cf824501be 0x10f217ec45f06f9) (w 0x25ba015c4010056 0x8243f143038b6a 0xc262d785f114c6 0x14fa18cc2d713e1))) (q (q (w 0x7540fe431f8412 0x941cf41d5851e 0x6de2c281b6804b 0x7f62ce835b12c1) (w 0x56426d81e3102d 0xc9e285857d098a 0x624435820904f9 0xa3c48442098b3a)) (q (w 0xa3c04d8892851f 0x224a04dc57d012e 0xa4414a89090126 0x13142ce809b0ae6) (w 0x70a04dc57d047a 0x62604d8189064e 0x9f42b985eb063d 0x15f411e8093012e)))) (q (q (q (w 0x62427b88150776 0x962049c59d098a 0x15f40ac84db03c6 0x70c06d8208812f) (w 0x131404d8093012e 0x62c0074093847a 0x167411681a509f6 0x142c049823d098a)) (q (w 0x206c0ac88168127 0x1c3a04bc57d135a 0x10a43f0409b8572 0x1e6c2f181ed075e) (w 0x26141c685810622 0x36e15587610b46 0xf4a0c4c24304e1 0x1e7a0c5c0ed10ea))) (q (q (w 0xc4c2e381eb070a 0x78e4dd829f062e 0x17020f5c2bd079d 0x72615783110392) (w 0x97a0f6c2e10e7d 0x15f403a42098aea 0x8b61f5825280eb 0xd0204bc2eb012d)) (q (w 0x127410542538b26 0x3fe2c980fe8417 0xbca12fc59115a9 0x162c18742718b22) (w 0x75e0eb8ac884fb 0x1baa013c58f004d 0xf6c02887451162 0x2bc0f080ec851f))))))) (q (q (q (q (q (q (w 0x7b41a3835b001e 0x281c4d041e18006 0x96c1958b0d001e 0x7b4262857d03c2) (w 0xc2808051036a 0xaec019800e83c3 0x19c421810b15f6 0x4dc147839d03c2)) (q (w 0x26f2019c00307e2 0x29641a3825b0656 0xc28083db00a2 0x171c1c489a88217) (w 0xac4054845707ea 0xf6c08580c10186 0x1c3426380510e8a 0x1bf4262857d0066))) (q (q (w 0x7b40da86eb0126 0x1d141ed88570006 0x145450f403380a2 0xcac1f98a2d0406) (w 0x22c401940a98556 0xce02883db0e8a 0xcc02882110e89 0xc1c1fb4033825e)) (q (w 0x25ec4ac40c187ea 0xdcc22289531652 0x13344ac40c387b6 0xc2228b290186) (w 0x169421485c28187 0x6d602887168217 0x1e120cdc9130335 0x7862cd84c50a16)))) (q (q (q (w 0xa12108c59f0df5 0x19212dc3a90756 0x7b415d81530452 0x120c11140658a02) (w 0x88e2b5878283db 0x160c283816f0a85 0xf9c22c8a9c8453 0xa3e0698968850b)) (q (w 0x1e1a013c97d004d 0x1dc2148c7ef0726 0x25ca14ac3e708b2 0x692157c90d068e) (w 0x69611e80b5015e 0x1f4a170c55b14f5 0xfb43ae42f3847a 0x140c4934307819a))) (q (q (w 0xddc28d8b28861f 0x11a417343118d46 0xc9e2388a78863f 0x114415881e3095d) (w 0xcc657082e683c7 0x184a188c64d0621 0xb6c146434185aa 0x4940f1428d8b56)) (q (w 0xd16334833285b7 0x42c25783a503c5 0x5bc28382ae8217 0xdec18141e385ae) (w 0xc0e0978a22855f 0x178415983a714b5 0xf741c088b30ea2 0x2ac40583fb0a92))))) (q (q (q (q (w 0xd2622684a50b02 0xdf20b3c1670335 0x97a0cdc22d04a2 0x158c3fd422d82de) (w 0x440da42518ab6 0x97e06b82fa836b 0xe62388b7f0071 0xdf21a5c061133d)) (q (w 0xaba1adc029131a 0x1e4c007435d8922 0x5cc47681f886c7 0x5ce16e81f10a5e) (w 0x2a0c36e83b10e71 0x10fc13741f19522 0x2bb439c86dd03f3 0x230c0078a831532))) (q (q (w 0x1b721b2c0cd01ae 0xe244bc436793ce 0x80c2e384cf06e7 0x152405683f514de) (w 0x8c422580fd1062 0x9bc58186dc86eb 0x278c39c84510e8a 0x1fbc1258139013e)) (q (w 0x1d1411883750e36 0x652137c745056e 0xa2a0caca1b06ae 0x5d2145c80b07b2) (w 0x161c205826d03de 0xd243a341758462 0x108420e859708d2 0x1e7a0f7c80b07b2)))) (q (q (q (w 0x1d1a136c1730546 0xa2c39f826d11be 0xa84405854907ba 0x2ac3c388b30396) (w 0x55c393823106fe 0x24cc1ae42a38b0e 0x140426f435d8b2e 0x1ce413885550ac2)) (q (w 0x11a419686151452 0x5cc1a4826d0616 0x7bc4b3835d0e8e 0x6439f8175017e) (w 0x72c150828b0656 0x15341ef83dd0272 0x1e1c45983fb0a92 0x8c4055844d1016))) (q (q (w 0xa8c2c381570e4e 0x1d9c0074173860a 0x33606b80cd1186 0x1ce41958aa306cd) (w 0x252439f8a831096 0x2a1445941cb819a 0xcec1ff8739061e 0x27c39f85770656)) (q (w 0xda41da837c83df 0x10740de81ef0796 0x72c461805706b2 0x15dc4fb80cd1292) (w 0x55c39381730e36 0x8e438d40cd84de 0xd940f8417388b2 0xadc11c871b1186)))))) (q (q (q (q (q (w 0x4dc03683590e8a 0x2c24201406d8e62 0x5cc0a58361037b 0x1f6c176414b856e) (w 0xcd40de4173826e 0x52c0b9837d08be 0x4dc3a385a3056e 0x55c3a280330e36)) (q (w 0xd6c22c82548297 0x52c00f821d0052 0x1b439380330e36 0x1d8a014c731026e) (w 0x155c075843d0132 0xf9c50a842b05ca 0x27fc25b874515da 0x1b62418459026e))) (q (q (w 0x52e019822b0e4d 0x52a036c06d0e36 0xd6a0a5c7310052 0x7e398801f043a) (w 0x1d1409b823f05d9 0xb042ff87450b46 0x100c02b88c282e7 0xf4422f833506d2)) (q (w 0x7c3a3817306fa 0xa4036814b0e36 0x7e0668731026e 0x2e4014c45f03e9) (w 0x2aec57b800e80db 0x268400740cd873a 0x1c6c3ce817f0166 0xe7406687270066)))) (q (q (q (w 0x108a059c6eb026e 0x7c059414b81ba 0xe8c09186848167 0x1294254880d0e9e) (w 0x55c3a2844b0186 0x1f6409186c882e7 0x5fe04f8731017e 0x1942a584e500f5)) (q (w 0x28c08286c901fa 0xc00f86eb0246 0xf6c1fa8a87002e 0x1cc40ab87450896) (w 0x4b4543817f0166 0x1cc439381570e8a 0x43403d40658166 0x140c28484cd000a))) (q (q (w 0x19fc0608641021e 0x11bc03282bf0cb2 0xfd4543801702e6 0x2cc398844b0186) (w 0xf6c00181570e8a 0x4b40fb40058e4e 0x7c37580050f3a 0x1bac09680cc800b)) (q (w 0x1c6a002c005003e 0xfb418e401f8572 0x21d400782451436 0x19606c8af71492) (w 0x1b7404b888b0005 0x9840ef83230e36 0x55c300889f1036 0x229411e80cd0e4e))))) (q (q (q (q (w 0x25e51a818a80f7 0x55c3758745003e 0x194068872700f6 0x55c3a2401f825a) (w 0x1400f86fc80f7 0x12c01f8368803f 0x25c57f86b68147 0x19439380330e36)) (q (w 0x1bf400f8137146a 0x160c3924005800a 0xae4389401f8b0a 0x1cac019871e80cb) (w 0xfc01e8272812f 0x2ce00e800e807f 0x1c8a060c59f0589 0x7ac25b40fd836a))) (q (q (w 0xe3a082c48901c6 0xd3c1b6410d83f2 0x81a087c36b09f2 0x1fe41268173806e) (w 0x8c416b858d050e 0x9ac0b9826882ff 0x94c03e41738462 0x1f60a0823102ce)) (q (w 0x1f20c5c0d311e9 0xd4c16f407d8b26 0x6f63da8898836b 0x43a0e5c29312d9) (w 0x1c1201ec03d008e 0xd02023c70300a2 0xcf4094410f85a2 0x77e2cb82ae8253)))) (q (q (q (w 0x11742bb802b0809 0xc84200402b8b62 0x2b8c28b867e83d7 0x2840538a710c1e) (w 0x22cc2e385490b4a 0x8c415b8a6f0b86 0x170c1d1884683df 0x7c62c382b703de)) (q (w 0x10720c5c3510315 0xd4451040dd81ba 0x7de09589ce83eb 0x159a0fcc2410dd5) (w 0x35c4a442078aae 0x5360a686ea8473 0x1baa11fc2570dd5 0x2e4375424184f6))) (q (q (w 0x95612c86ea8173 0x1baa05ec2470179 0x2d437540af815e 0x2ee05d86ea816b) (w 0x1baa12bc5790dd5 0x15f437542598afe 0x5460a886ea84c3 0x1baa11ec23d0dd5)) (q (w 0x564375415382a6 0x5760ae86ea82b3 0x1baa0b1c24702c5 0x205c3754269858e) (w 0x9b63fd86ea84d7 0x1baa137c8830dd5 0x1fac37541db83b6 0xa1e1ce86ea84f7)))))))) (q (q (q (q (q (q (q (w 0x1baa145ca510dd5 0x1da437542a3943a 0xafe55d86ea855f 0x1baa006c2470019) (w 0xa0c37542018402 0x24604886ea8507 0x1baa0f4c1e90dd5 0x91c012407580ea)) (q (w 0x24e04986ea804b 0x1baa123c2950dd5 0xb84375429585e6 0x6960d286ea8583) (w 0x1baa066c0cd0dd5 0x1b4375425184a2 0x1d2c1d781e680db 0x93a0f3c5a30bc6))) (q (q (w 0x7ba0afc0ad02be 0x7c425241ef88a2 0x7be22881ef08de 0x12ec149885903bd) (w 0x15ec0f541df890e 0x15045ac41eb87ca 0xd5c50b819483e3 0xb1624d8b2a832b)) (q (w 0x143c0d1818d0bed 0x15a420e89cd0a6a 0xd5c2cd841b0ada 0xd644b889b6831b) (w 0x68c57683d28347 0xcd41f2878d0aaa 0x1efa014c02907a2 0x2bb4058800f01ae)))) (q (q (q (w 0x1ac420141a38052 0x68c20285550336 0x10f20cdc02907ca 0xdf423f8a290132) (w 0x15542ab81810336 0xf9401481a3080a 0x11640a5837c8053 0x2ca04cc02908be)) (q (w 0x2ce1ff8369097a 0xd8a0a5c0050e19 0x49c0598407067a 0xdf41498967090a) (w 0xa422f845907ca 0x118c4b340298132 0x4b40f4409988b6 0x7740bc80f88167))) (q (q (w 0x1e2437f4127881a 0x60638e87330e52 0x5e4381878901f1 0x1bcc01486f481f3) (w 0x1bda07cc0f90337 0x3e439087150182 0x1438740f98302 0x1d1207cc0f9024e)) (q (w 0x1224198412780a2 0x1437880470e0e 0xb7407c83f10e8a 0x94207cc2cf05b2) (w 0x1fe20d1c2e701b2 0x43c0df41dd82de 0xaac0548a60821f 0x14a2054c44b1022))))) (q (q (q (q (w 0x79401741bf8b9a 0x1d12017c15b09c2 0x14a427081390406 0x56e393857b0022) (w 0x1c3a0f2c2a90e09 0x138409c82a90502 0x56c0f280110a52 0x28241bc843f0af6)) (q (w 0x3c2bd856d005e 0xcec1b483551186 0x56e1f28a0f00d6 0x1c9c57f801112b5) (w 0x3c50483e502b6 0x1ac1b483551186 0x9520adc33b141e 0x56c0ae8075037e))) (q (q (w 0x230c0078a09005e 0x15c42bd837906aa 0x283c03583690ada 0x2e4077402f8676) (w 0xf94017835f0092 0xcec1b4836f0a16 0x3ba03aca0f00d6 0xf941af804907fa)) (q (w 0xcec1b4836f0a16 0x56e507802f00d6 0x5761af804902d1 0xaa40ae88b30df9) (w 0xd437f415d813e 0x1c3a01ac8b30496 0x9e401a82b7025a 0x15c42b180f1013e)))) (q (q (q (w 0x1454291851f02ba 0x1d40ad8a09004a 0xdf41af80a30092 0xdbc1b4850b005e) (w 0x158c19d857b01ea 0xf941f3856d0ae2 0xba2012ca0f00d6 0xbe1f380250526)) (q (w 0x1cc415b84511061 0x282404f80358e8a 0xf9c0128293005e 0x1260088726805f) (w 0xba2017c02f07ca 0xbc04587270022 0xf9c1f280250526 0xf5c024895a804b))) (q (q (w 0x51401a402f8722 0xbe017836906aa 0xa1422f82930239 0x3c02b8a9d0676) (w 0x15ec01280b7141e 0x1d61e688e8806b 0x1161b480450045 0x10d421b80cf022d)) (q (w 0x514095804505d2 0x15c04f802f00ea 0x51421a82e8805f 0xd640fa841d06d2) (w 0x9bc017805701ae 0x283c007803513be 0x9454e857b016e 0x73c26e40258676)))))) (q (q (q (q (q (w 0xd611787aa805f 0x12bc16d83a514f1 0x11622885c30b4a 0x1fba01dc03b02ed) (w 0x2ac09d4075838a 0x1fdc01b840a8117 0x28e2a58a6e806f 0x2de05582a90275)) (q (w 0x2982067c8ed0371 0x112c1558a2d042e 0x45e1ab822a81eb 0xb2a08ec4870475) (w 0x24436e412b876e 0x56e16b80da8123 0x57638f80510e55 0x1b720b4c3570119))) (q (q (w 0x204c18841778366 0x54e0a986dc8367 0x6e605781f9047d 0x3ba0dfc0d90401) (w 0x1c6a0e7c0b500be 0xa1c1a541e58066 0x186096806083eb 0x1b720fcc5070005)) (q (w 0x9437c405580aa 0x6be0d786dc8403 0xa42101ca1b001d 0xaac584421782ce) (w 0x27dc01589668477 0x28d2015c35907ca 0xa2c1d64251823e 0x494034425184a2)))) (q (q (q (w 0x47c05a80e900b6 0x1b1202dc0d104a2 0x47c06881210fb2 0x2bc040406984a2) (w 0x94409086c500d2 0x76202dc12500b6 0x289a034c6f50022 0x163419440818b3e)) (q (w 0x48624b818c81d3 0x49a0c6c951024d 0x161c01b42519696 0x30e0618126806f) (w 0x1b72082c59f0209 0x53c36e4225844a 0x5360a686dc829f 0x1b72110c2210db9))) (q (q (w 0x143c36e42558a22 0x19e03386dc84df 0x1b7202ec05d0db9 0x5f436e415182a2) (w 0x61e0c386dc82fb 0x1b720c2c1850db9 0x60c36e415582aa 0x6ae0d586dc8307)) (q (w 0x1b720d8c1b10db9 0x64c0c741ad835a 0x64e0c98512831f 0xdaa01cc58b0071) (w 0x94381428180ce 0x16643a342858e12 0x1bc40c1800e850f 0x1642a8817a858f))))) (q (q (q (q (w 0x53c4d640598492 0x28b20a7c1af14ae 0x24094417b8896 0x2ec41a286468013) (w 0x1bc0c7412990c2 0xb2e02e8a3c80df 0x9e4167856f066d 0x61413e80bf04e6)) (q (w 0x154007427d8b3a 0x6f44b6800e85b7 0x142c2628205076e 0x6f61ab859b1272) (w 0x81628482ab0219 0x37c3d582ff031d 0x15c0078a1b048a 0x364077805f00ce))) (q (q (w 0x63e4ba818e81bf 0x14ac2a7892311f5 0x5bc2c8829711ce 0xb3c0988276852f) (w 0x53a098c5970626 0x8840b181c30486 0x6140d881af044a 0x286c0de414f84de)) (q (w 0x78c23482a482c7 0xfb43d041e382de 0x5dc0c881ae854b 0x9e40c481b08323) (w 0x5f40e1418984e6 0x22f417c824304e6 0x18446180f282fb 0x20a121c06700c3)))) (q (q (q (w 0x5c3c34083830a 0xea420a40198032 0x6240d74279882e 0xb64297878e8313) (w 0x674027864e85bb 0xa4405081471002 0x2b640b382b30542 0x8c41df83b10282)) (q (w 0x504055821e809f 0x13c41b8834c828f 0x153446889a90ce2 0x202c1fd82150c1a) (w 0xacc1508611027e 0x141c2c180ab0276 0x59e03382f0827f 0x68a0cec21b0511))) (q (q (w 0x45444441a3834a 0x77c0e0811d0132 0x45612282c68133 0x16dc29b82250385) (w 0x4762f885f3064a 0xdf2037c07100dd 0xa4a038c1ed091a 0x69625d84b908b2)) (q (w 0x15602a805d001d 0x9aa01ac2cf0069 0x1e8c189414d829a 0x126c18081488383) (w 0x39414a41498b32 0x9a40a640e58306 0xc37a414d84ae 0x2cd40ba41c38de6))))))) (q (q (q (q (w 0x4e1688013021e 0x15c4078801b0f55 0x121c37f82e701b2 0x88a00dc30700aa) (w 0x666247819901a2 0x2c442b8811f0381 0xc0a0e0c0d905ce 0x70437988b3013e)) (q (w 0x165c243830700aa 0x66609781988383 0x23ea0efc6ab0611 0x2da437b41ed8a56) (w 0xf6418f421b8de2 0x1c1c10fc80b104e 0xaa40984223823e 0x2c4408f80d90446))) (q (q (w 0x1c32098c21b00ce 0x5d2098c13113ba 0x17e404c421b817e 0x26415c801a8133) (w 0x26a00dc13113ba 0x6e00d81310132 0xaa44e4803513a5 0xd606c80df013e)) (q (w 0x1c0a04dc2ab0e39 0x71400940df8552 0x4943d889d30142 0x37c45987ef002a) (w 0x1c5438180350de6 0x702009c01b0e32 0x1c0c00980990136 0x112c08540138036)))) (q (q (w 0x1cc200dc127031a 0xae43a2403596d2 0x37e01987268137 0x26a085c013006a) (w 0x1c6c009810b008e 0x1d7c0e782a48027 0x42e00980d3058a 0x29aa098c0030e4e)) (w 0x63624385970346 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,193),(3,76775866388575340004229286),(4,8560325195777566638213),(5,127008694263955),(6,116558232870965),(8,16980287575),(9,9408875422067284418600),(12,37936842579973),(13,3579060210200840994848),(15,15436791927),(16,571992890830880815),(17,66800826099900788803485832),(18,1876181),(19,2089303610390326816050881071562756),(20,15101255893),(21,1139532765945569479),(22,108312969494662),(23,70126147029229946415054908),(25,15100207189),(26,123151007096885),(27,34088551882759),(28,314474552673922236670552981580),(29,21460573363691889757585447),(30,8560329701575210754183),(31,104465886683271),(33,51130982113313),(34,563003284097826848),(35,1139528367697559616),(36,16980295893),(39,35667149056297642668498985),(40,16979255381),(41,1187975),(42,9799016488),(44,19608222558516474070673989311232548900),(45,100609676443681),(46,9195003944),(48,117110941679752),(50,963886876879142965),(51,1122344),(52,139102583701558),(53,1196169),(54,123709353992244),(55,1035919733248090153),(56,9445746398265291145376),(58,270246217769164845),(59,67103315809224227145515142),(60,10738630801),(61,1015895),(62,3837377678726398386217),(64,7932924208294592167999),(65,127006546518056),(66,53332622876737),(67,4685909891718528278569),(69,50583239622709),(70,1148541614467727558),(71,215419098289421144135301373973),(72,1031427681042202664),(73,127008962437172),(75,1144038014773264510),(76,140204712927447),(77,16912130101),(78,12953510024),(81,563017579560869933),(84,70126146709437536547643445),(87,10000425012),(89,1581108),(90,10000310324),(91,50583239663669),(92,14295408692),(93,117107988668468),(94,954845044417790005),(96,139102651064503),(97,6107619413),(98,12819292332),(99,84024698282161779601981458),(100,14295416965),(102,14429716532),(103,172879561110903065735819649449599818891304),(109,4686036000755103023157),(110,122060220711059),(111,15101247573),(112,14430101639),(114,968374534258720808),(116,571987392802971689),(122,4612140935321771057205),(123,46733808115765),(124,572025328839942191),(125,119859586490514),(126,139103523487844),(127,15089860038491833032708),(129,1144040764491153513),(130,8302025743297101955217),(131,1148557008704381135),(132,436884902009708561),(133,9408875423717895176232),(134,64379912048927321551708201),(135,247607655226182268162763169796),(136,292763115857379348),(137,35737685008401),(138,475424290046519946943859703848),(139,15503990999),(140,999887088542466111),(142,42540468488702562094593440484603199528),(144,140203236450511),(147,8322211925),(148,1541633985250132964464273343545348),(149,9076843046387410673871),(152,77077507457575197380091944),(153,134702926586022),(157,414377898989232148),(158,70126220505421030774784055),(159,2089335806503824843642167506575366),(161,17113202740),(162,139103053717710),(163,454916894383054889),(164,77078245408415588740759702),(165,64),(166,1139511322648936488),(167,69823878667337788918505512),(168,90718635196456),(169,125905154768936),(170,125905155432488),(171,2072663),(172,125905692565556),(173,4686036000755102965813),(174,1144053407936053374),(175,46733271146501),(176,53332421566496),(177,139653480751319),(179,14429986856),(180,1148544913673740498),(185,35666484901452295575085077),(186,255033179546553311831286497284),(187,1044931881580167208),(188,16980385985),(189,4612172460519162650677),(190,1148518521837371432),(191,38386567995586860485615652),(192,9297717512285738139702),(193,100616522227752),(194,127005875298344),(195,127004801294376),(196,74357498019799896817729576),(197,1761487),(198,1148541614467506228),(199,69521425950584441463431209),(200,70126183859667699789512744),(201,128108541542441),(202,127008023118020),(203,19647258416739891621822470),(204,140203169423543),(205,1013409977488539702),(206,3800322043399268081672),(207,38387748699819012279222310),(208,10738630788),(210,1153045214564884640),(211,1148555360443572417),(212,311996555573052452087250911254),(213,1044931881714614312),(214,8560081975006121230376),(215,1044926384022028328),(216,1044931881714384936),(217,2535603288052326241976796079046700),(218,140203236384913),(219,17047404663),(220,134151425646644),(221,572010484829167648),(222,1144041314314805394),(223,1108003718115483700),(225,963886880704495670),(227,3136266277794537988117),(228,563017027993190445),(229,1044958823239434373),(230,16980295765),(232,314454301432251563378183651334),(234,12819341489),(235,27203819665191654117556273),(236,1139528367697477686),(237,1098976177224319028),(238,4685936901221664596009),(239,633902378470275654319125283022),(240,127008962699430),(241,64984448741187540274831401),(242,15101231191),(243,314474553264213543429564104766),(244,1310772),(245,8449599697538193727694),(246,9408965499558934593647),(247,4612122915423690072104),(248,554003234286264358),(250,10738655284),(251,82473305383045),(252,56630687997993),(253,572010483352567863),(254,1044962122311065735),(255,4686035998007666155573),(256,117110202990646),(257,127008022511748),(258,7858875980883390013481),(259,1130533264211607716),(260,1139538264443338957),(261,9408807865323961450646),(264,1112515566226948150),(265,1787975784867209222),(266,50583239294995),(267,292185283372040291613579444230),(269,373889023844109959390608637956),(270,1153045213960839328),(271,7932924163758934630432),(272,106114751782952),(275,572022030372397118),(276,463909248217456662),(277,15101255878),(278,4058752127205888040982),(282,76775866388575340004491462),(284,127008023158919),(285,671105068317466677),(286,12282388532),(287,1098976176620339252),(288,1107989974219931700),(289,117110941679656),(291,123709756710964),(296,67076048461901),(297,391843407506776071),(298,15638241320),(299,16980549684),(300,16443416628),(301,69827377619015),(303,127008023134343),(304,16443547700),(305,12282232968),(306,609121813218970453612662358036),(307,34088551759894),(309,1098981675453677620),(310,9076897063189559279668),(311,15638257704),(312,3837386691972967055367),(313,104465886920854),(314,73752334192277772777603220),(316,531472590289100822),(317,139100905914420),(318,69822218163097842706210856),(319,1143983580423823413),(320,127556637982760),(321,125906363392052),(322,105559827841088),(323,16577388670),(325,10000318516),(326,571990141984759834),(327,15503966423),(330,968374536339898420),(331,5172633486054134205238603736866857),(335,68725651284027),(337,9003038026551904075828),(343,117112082309172),(346,68723839148049),(348,8389304373),(349,15436906601),(350,1108009218089869462),(351,118208238608436),(352,116009483796532),(353,1008928926104912016),(356,127008492937348),(357,1013427027099820072),(358,1130507972356915350),(365,80273543823400),(366,4686036009553746206767),(369,38387453493360987906490416),(371,122060220809399),(375,14430027871),(379,14429618321),(380,140200551833772),(381,1040449725516660871),(382,1013431426824708302),(390,32989308690452),(396,4685909879623900274705),(397,122060220457095),(403,572025878663061569),(407,105009870544949),(435,10067542056),(441,490947339595644932),(457,274748717414916102),(458,1098995421161300116),(460,16979329111),(470,15100993684),(479,55528894382085),(484,17114259622),(487,123709689569425),(489,117107988676740),(490,4353895502397200211990),(497,864791188107345973),(526,122060220711062),(534,52232909922324),(574,4649007398023202455628),(674,69825297104947),(774,216055242866692),(776,414377898519330836),(778,222652312633348),(781,468429892288651341),(787,292179843464115450011937980420),(801,216057927548972),(803,217707194990636),(805,222105241501740),(827,3318087),(851,69218862368687170989236274),(853,139103322218702),(858,18135842856281025699545094),(860,12282159236),(944,69827377725500),(946,1237124),(950,15100723336),(959,82472499675200),(960,140200014823574),(961,140200014921878),(964,123709488275639),(970,4686035998007800373303),(976,118210855846020),(979,140754602696880),(980,1139531666433941652),(984,35737685065760),(985,127557107761288),(987,100617327526020),(989,963858837386477632),(1003,69827377766453),(1006,571992890495352870),(1012,76171329691790631067287748),(1015,32989040255012),(1016,3689754181594427990020),(1020,571992890495377446),(1026,572010484829167686),(1032,563000535318700052),(1038,563000536661000252),(1041,1035953270835454006),(1042,53332018872340),(1043,53332622876704),(1048,563000534983155732),(1051,8523260544995784310824),(1052,53332153114644),(1053,53332153114677),(1056,113260906021007),(1068,127008694296791),(1072,292763115857453076),(1082,10738647173),(1084,1040435979809603759),(1086,114362497957957),(1087,69827377741886),(1088,51682885672982),(1092,1148541614467629206),(1093,15301681193),(1105,56631627399206),(1107,118211594346631),(1110,77380661425339424065429681),(1113,32989040254996),(1121,14295408774),(1122,2109620692289712716710386317246500),(1126,454896551270432809),(1135,140204712845505),(1141,139102516822221),(1154,127008492937426),(1158,38387232159441056772317225),(1167,35667149065323536439697440),(1174,968378385771675814),(1181,4353900032388327727111),(1188,127008023158934),(1190,3837386693623241170985),(1198,68725987065888),(1199,69827377766465),(1201,14967038156),(1203,119861197504711),(1204,127008492937366),(1205,135254360342735),(1206,127557309087877),(1214,463906499438460975),(1216,140202431144134),(1243,1108003720128938134),(1247,34088551882774),(1251,68723168157716),(1252,35737685082132),(1253,35737819324436),(1257,53330676531260),(1258,68723839320096),(1260,17114521813),(1262,46733606707253),(1266,12953223304),(1270,1108003719927685270),(1271,10067542161),(1274,12953124887),(1277,1044953324808372359),(1280,81917978796085),(1281,562985691240636436),(1282,125909182636167),(1289,571992890830938160),(1290,81922005327925),(1293,15503909011),(1301,135254628819094),(1313,122060220833975),(1315,454893802491289620),(1319,562985691710398496),(1326,5963320608758734235036160794886150),(1330,12752183462),(1331,563017029805056045),(1335,563000534513369133),(1351,100616052572296),(1376,17047142519),(1377,14362787959),(1387,122060220588179),(1389,17047535735),(1394,454899300049502253),(1398,14765695109),(1401,463904850171043881),(1412,81917643251765),(1415,118211795378312),(1416,118209782218888),(1418,4686004471159463534630),(1431,69827377856572),(1435,19608222563471558257229542987000856580),(1442,30829748429675369062522886),(1451,68725181521973),(1459,35665710034617308832768041),(1460,53332018733109),(1475,31435797989182994966487072),(1496,454899300049428500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xac440e832b005d 0x54c0e6874508ae 0x4c428080130576 0x582009c70d0216) (w 0x4c38d402f824a 0x4bc0fa876c8027 0x6bc02581908217 0x4e00280128097)) (q (w 0x4c62c185870df5 0x9bc140833f0405 0x5860f0818706ae 0x260409087b306f9) (w 0x4c1ab826f00ce 0xfb401e800e830f 0xd5c0b488890396 0x49c393403d90b2))) (q (q (w 0x68e15c8169830e 0x6a01ec26f0079 0x1c3439381250562 0x2cc398818702d2) (w 0x41c0ef401b8346 0x121c2ca85f904ae 0x6c01e8012820f 0x1c6c00d80330e4e)) (q (w 0x1e9c456811c8037 0x165424782f5034e 0x237c386403d8bfa 0xd601a80510e4e) (w 0x46c166806f1081 0x1be07181490416 0x10742b48347052d 0x85208ec597083e)))) (q (q (q (w 0xd404d40a5814a 0x4bc180806e806b 0x6c04c84870dfe 0x472037c2b9006a) (w 0x121c03783d5017e 0x6c2838583006a 0xa3c01a80df0e7e 0x142c10440358936)) (q (w 0x2a40a5406f898a 0x49c39885011116 0xd439380330006 0x34c08e40358036) (w 0x8b416781ec8133 0x23204dc16f04ce 0x8a404d83470ad2 0x121c08e80bf090e))) (q (q (w 0x26e01a8142811b 0x141c04284690131 0x26638687310e7e 0xb244c0833906f9) (w 0xf141ab8121032a 0x49404284af08d2 0x26c3988099089a 0xd4059801b0e1a)) (q (w 0x26e01a818d0133 0x23639f85070119 0xad436480d303ed 0x1d1424382c9016a) (w 0x1bf401a808d020e 0x1c3400d80990136 0x3fc336408d800a 0x1fc4199846f04f2))))) (q (q (q (q (w 0x20e43f4801706fe 0x1bf406183f50656 0x1cfc13084c50126 0x141c284888b0896) (w 0xf6c02887310a02 0x16140198003024e 0x6c01a808d0e4e 0x161c1188216802f)) (q (w 0x5e00b871a8037 0xd6537837302f5 0x2752028c0d90481 0x50402c408d859e) (w 0x2661558b6680b3 0x1e8204dc9d9002d 0x19c0648421161e 0x112054c3e501b2))) (q (q (w 0x5540bb40458562 0x112059c05d04aa 0x2e41ca4045824a 0x1c2206fc25907ca) (w 0x113438f40ff821a 0xfec00c860c820f 0xdc06381730c4a 0x151200cc0a50462)) (q (w 0x1e02040c22f0102 0x12140f540a5830a 0x28ac1be40c788fe 0x486259836e823b) (w 0x189a058c0b100a9 0x29e11880a1014e 0x290c24282fd018d 0x50e15481fa818f)))) (q (q (q (w 0x1eda0a4c7890e59 0xbac11088790166 0x9bc26281fd000e 0xd2003c59d030a) (w 0x2b4155881d01ea 0x98a01ac44b1022 0x2b609783ad0162 0x66202ac0cb00a9)) (q (w 0x932052c0d1014a 0x1cea059c2490726 0x9439b40f5804a 0x28401389d282ab) (w 0x5ee01b8b4482d3 0x13ba0c3c59b0421 0x1c0201dc4ed0076 0x1ca20c6c6f50136))) (q (q (w 0x1c120cac7490136 0x1cd20ccc7110136 0xc320d1c7210136 0x1a437f41a78536) (w 0xa9c03a8a1280d3 0x406080828c80eb 0x5ee16b817b0ff1 0x706393809b0e8d)) (q (w 0x5720e5c0290e35 0x3e40cf41cd802e 0x141c2c1852f02d6 0x2974296834c81f3) (w 0x18f432586770076 0xa438f403b8c86 0x17820cfc09b0e6a 0x5ae297816b03e2)))))) (q (q (q (q (q (w 0x1c60d2821d00e1 0x299a0d2c0170e3d 0x2c0de40a38146 0x38406e800e8017) (w 0x51419e89670932 0xf943d4840708ba 0x4ac11a40dd8aee 0x2414164856d12da)) (q (w 0x2722070c3570b36 0xb5c01b8231014e 0x1cfc08b8726806f 0x277438f40a78e62) (w 0xb3c0c28a648257 0x1c940ad80db0dea 0x1cc405686fc81b7 0x29c39880330e36))) (q (q (w 0x1d140ad814a837b 0x1c6c0de80a70022 0x6f605387310066 0x1bf2099c13304e9) (w 0x1d12052c747014a 0x4820e7c0110476 0x3aa090caed067a 0x1c40908765039e)) (q (w 0x1cc401981a5025e 0x2941378067014e 0xf2052c731037a 0x2943a3870d026e) (w 0x3c201ec731037a 0x1d94052c0ed0162 0xf601e873e814f 0x2c61a1812f0341)))) (q (q (q (w 0x622053c2cb014d 0x4862ce818501a2 0x4de13780670dea 0x8e4140833d0405) (w 0x4dc0d0c26f06ae 0x6f64f786be826f 0x4dc206804500d1 0x9ca09bc4e5007a)) (q (w 0x4dc0c280d1065e 0xf209bc4e5007a 0x50c01e418583de 0x1d120e7c13709ca) (w 0x4dc27281df830a 0x4de0e781c10022 0x6a20d0c1a10e4d 0x161c11882b313ea))) (q (q (w 0x27c4f241a98e1e 0x61438781a90496 0x8c40d0801100ce 0x4ca0c2c13709ca) (w 0x35407382f9005a 0x98c0c481d30196 0x1bc42ca81b1035e 0x9bc0338711106e)) (q (w 0xb40a786fc805b 0x4dc0c2802500ce 0x440f7870e805b 0x4b412140cb807a) (w 0x139409b80cb01ab 0xf43eb802c8197 0x9f437f40e789ca 0x4423880cb01ce))))) (q (q (q (q (w 0xb42c084e5007a 0x10144b58144805b 0xf942cd825f1186 0x4dc38787050aee) (w 0x182016c0e7005a 0x3540164061825a 0x20e04186f4805b 0x1c42065c0db0e09)) (q (w 0x8c400b871f006a 0x30c1288038806b 0x56c381870507b6 0xb8a01ac0350b46) (w 0x6b40bd820d03e6 0x5cc00c8139034e 0x4f40b2871302fe 0x57416b80750fba))) (q (q (w 0x9bc01a8745008e 0x5c272803d00ce 0x662c38231005a 0x1ecc00b896301c1) (w 0x64033826f06ae 0x9fc3954019805a 0xd601680170e3e 0x1bca00cc0050031)) (q (w 0x6413e86f103fe 0x11c40168017036e 0x1c0201cc4e5007a 0xb400c80170242) (w 0x1d12023c26f00ce 0x1d1406580470072 0x76201cc04709ca 0x19c13780390242)))) (q (q (q (w 0x53a01cc02d0032 0x19c0168017000e 0x20e40e38880800f 0x1c379880508e2) (w 0x6401684e5007a 0xe404180350072 0x62c08e40078032 0xd63d9802d81a6)) (q (w 0x19c137803986ae 0x640038187007b 0xa7c10d400789ca 0x47c02180ed0146) (w 0x6615588b30142 0xc5c52781c5004d 0x1fbc00a80a10032 0xaac1188a011166))) (q (q (w 0x6600881df0e1a 0xaa44e483bf02d1 0x10e387823115ca 0xefc0508027137d) (w 0xaa407688b3017e 0x2b940218731025e 0x6438780f51402 0x184008823103be)) (q (w 0x29200cc1c100ce 0x1cc2013c26300aa 0x32408a4043815a 0x1bc406883c90f06) (w 0x1bf2023c0190e22 0x11402140198032 0x1d1200cc019008e 0x35400c80438022))))))) (q (q (q (q (q (q (w 0x11405687208033 0x640e040478dea 0x1c202ac7d70033 0x442ed812f0c06) (w 0x18400c87d70e62 0x79a021c04300ce 0x21fc1c684290942 0xaac1898b2f0ec2)) (q (w 0x7c00c804705ae 0x29a023c043000e 0x1c1402a87210f76 0xda023c043008e) (w 0x1c0218019003e 0x6403087048033 0xf4a00cc04300ce 0x9cc06480ef0306))) (q (q (w 0xaa418982cf01a2 0x1a4013811f00ce 0x1c1200fc0470032 0x1a4033801f013a) (w 0x6602180470032 0x1c00c80130e8d 0x79439840138fae 0x1c6a009c0190026)) (q (w 0x1c9c00c8013024e 0x43c49d86148027 0xb440e2864b02ea 0x4944e980a1062e) (w 0x543a1823112fa 0x66415487ef1166 0x634003809b15b6 0xfc40cf8013081a)))) (q (q (q (w 0x663eb80158026 0x23ac4b1802b0839 0x4c00fc3e501a6 0xdc013c0190e1e) (w 0x54003809b15b6 0x6f2015c013081a 0x10e0888219013e 0x130446180310075)) (q (w 0x10c10088eb01ba 0x274c18b82d905a6 0x1bfc06983e3024a 0x9c00c802b0df6) (w 0x1c04d8adb081a 0x6600a801307ca 0x1bda013c0290e0d 0x2b6c01b40298336))) (q (q (w 0x4c20680070136 0x6401380290057 0x541f88013081a 0x1c3401586fc802b) (w 0x6344ee81988033 0x5404d80190e3e 0x1bca00ac013081a 0x94095402796ae)) (q (w 0x640c681990206 0x26c2068007002a 0x59c00940078026 0x2a438d4007800e) (w 0x5600980070b3e 0x11a417383d91049 0x2c4408f8015104e 0x36403380ef013e))))) (q (q (q (q (w 0x99200ac013000e 0x27c00a877f0552 0x19c58880ef023e 0x4c00380d90b3e) (w 0xf8c0278284800f 0x802009c0070552 0x4c459824f0282 0x4e04f800707e2)) (q (w 0x1bcc38183190d85 0x1bcc0a18702802b 0x26c56080128033 0x2da4386401381de) (w 0x662009c0130032 0x1034009818d1396 0x4e06980ef013e 0x50c15481090d7d))) (q (q (w 0x7c3874019800e 0x4fa00cc7d70032 0x1bc42a8854d04e2 0x209422681470e16) (w 0x6400a80ab16d2 0x286c0318007081a 0x4c02f8057001e 0x6640ce86cc802b)) (q (w 0x286c00a8743031a 0x18c02f8057001e 0x26c2068013009a 0x84c5234013800e) (w 0xa6c39687150c8e 0x1cbc5b381e11292 0xb5c069816502da 0x1d43fc80e903ba)))) (q (q (q (w 0x4c37b81a30e0e 0x1c04d8ac1081a 0x1b1c10286ca8027 0x30417b82a90212) (w 0x1c01288a71186 0x2ca00ac01307ca 0x5ac0b281710102 0xa1438581411146)) (q (w 0xfc400385811292 0x26dc1a38a4308d2 0x5400980d90b3e 0x545b4871a802b) (w 0x1b04091821e8033 0x1742014c0d913de 0x15d428f82070c0a 0x1c2409c832b0532))) (q (q (w 0x1c3c30883fb0276 0x27c3eb844d028e 0x64381802d0052 0x1c009859f0136) (w 0x8140c04015802a 0xfc401280c10292 0x6612e840d000e 0x1c4f781130d89)) (q (w 0x3e4397402981b2 0x57c396812900de 0xaa407b8bb10e66 0xa404f81a70572) (w 0xb41bf80190e2a 0x1c1c00380130b3e 0x83c0104015802a 0x25740ca4019800e)))))) (q (q (q (q (q (w 0x41c04540218aee 0x41c09d40298e3e 0x841ca402b8e3e 0x290c4f6846906fa) (w 0x3642cf840d07ca 0x1cd409282a90052 0x10340cc8a2b0136 0x4c2cf80d9002a)) (q (w 0x230c01881968027 0xac154809f000e 0x4c04f81250552 0x103400a81990e6a) (w 0x6435a40138136 0x12e200ac00710c2 0x66244809b0c06 0x1bfa010c113000d))) (q (q (w 0x10401b88c3004e 0x8ac206876d01da 0x1604009812f01a6 0x1d8405b871c804f) (w 0x9c3c48019087e 0x66009812f0552 0x224000854f166d 0x69c43089c90df6)) (q (w 0xaa401b800f002a 0x3b443a8041013e 0x4bc06981170eda 0x1604009822b068e) (w 0x3aa000c40d000e 0x34c56b812f00d6 0xef442040158912 0x1dc07d811b125a)))) (q (q (q (w 0x1cc355402795ae 0x9c08283cf0046 0x3405e8029803a 0xb9c15e8571002a) (w 0x42cf878915ae 0x4bc069822b0032 0x3b2000c0130912 0x65200cc18d1612)) (q (w 0x10fc03986ab1062 0x7408283cf0046 0x27c00680bd004e 0xb9c00a82bd0ae2) (w 0x642cf878915ae 0x4bc24480010552 0x4c206822b01a6 0x1c0c06380fe8003))) (q (q (w 0x400382b70572 0x4c06c859f057a 0x2bcc04a81188033 0x21d43858041001e) (w 0x1bc408b876d01da 0x34c11580070002 0x760098489025e 0x1c3c00785710051)) (q (w 0x2b5c17382bd001a 0x167c3c480150032 0x34c0978489003a 0x600980010456) (w 0x14241f282fb02a9 0x3406b80070a0e 0x3606b805701de 0x1cbc3a181430df5))))) (q (q (q (q (w 0x17c10140138136 0x4c2cd8038802b 0x6600385070a02 0x141c00c80150025) (w 0x1cfa006c00d000e 0x4283800d022e 0x15c4fd400d800e 0x141c39f40138a02)) (q (w 0xd5c3d94019800e 0xb40098019002a 0x34000859f0a02 0x1a000c0050e1a) (w 0x1f407a400d810e 0x403480070e52 0x1c12009c0010092 0xa1200ac001008a))) (q (q (w 0xfc400a804500fa 0x1bc200ac013000e 0x560098015008a 0x81439180b10d4d) (w 0x43828a150556 0x1fba00cc231000e 0x280c16a82d1011e 0x1c3400380990556)) (q (w 0x1cc40098ac30032 0x1e2009c001002a 0x1afc09a80531186 0x1cc400986f10042) (w 0x1c9a009c005002a 0x57400680158002 0x1cc40e180170e8a 0x194006c0010026)))) (q (q (q (w 0x1c7a00cc0010026 0x3400c80030fae 0x3600980170e62 0x127c3a283990029) (w 0x4040e84019801a 0xadc00d80a10ec2 0x541188253138e 0x5c04b80070386)) (q (w 0x4c000800d0032 0x153c11988c4801b 0x50402c88cd06e2 0x1143d880f5041e) (w 0xc01782a9024a 0x5400880070b0a 0x2a3a009c7310296 0x1b2c04f813500c6))) (q (q (w 0x1c3c07a80211762 0x1400a8011000e 0x1ce2006c013001a 0x3415b810d004a) (w 0x54001871b000e 0x1c012888a801b 0x55c00a4007801a 0x1c032400d8e8a)) (q (w 0x1f5c00640018002 0x4c41d871e8027 0x3400380170002 0x1cc40f280148003) (w 0x78a000c0070002 0x72c393400785ae 0x6bc0ea803e801b 0x642009c1830356)))))))) (q (q (q (q (q (q (w 0xb0a00ac00f00ba 0xc6c1b687b300fe 0x540bb81af0096 0x58412a8067019a) (w 0x40a982610372 0x2c5200cc49f0e4e 0x5bc486834705de 0x58c39f82d70a0e)) (q (w 0x5c3a38025002e 0x5c5608019004a 0x52c37e8727004a 0x1d1c3ca807a8033) (w 0x9400b80190dfa 0x9438d40198296 0x76000823e8037 0x2d2010c001015d))) (q (q (w 0x405d40238002 0xa60008258804f 0x8f2015c00104c1 0x40ac402f8002) (w 0xde000826a8063 0x76a01cc00104d9 0x413d403b8002 0x10600082a2807f)) (q (w 0xafa021c001055d 0x414140478002 0x13600081e88097 0xa52027c0010125) (w 0x416040538002 0x15e000828a80ab 0x91a02cc00100d9 0x405c405f8002)))) (q (q (q (w 0x196000815280c3 0x16a034c00102a1 0x40df405b8002 0x1b600081b880d7) (w 0x532037c0010121 0x408540718002 0x1d600080e480e7 0x14203bc00101bd)) (q (w 0x281400a40018002 0x194015806d04aa 0x139400c87270e62 0x14600d8127002b) (w 0x1c9c0bc80070e19 0x1d1400c80510e62 0x49c0e0801b024e 0x8dc0d940078036))) (q (q (w 0xb7412d81c90aa2 0x5bc48682d70fba 0x14628385910b46 0x1cc400d80330029) (w 0x1443a340158032 0x1c3401284c7002e 0x6c0038015000a 0x5600c8730800f)) (q (w 0x5c019800b0e4d 0x6c00380150e7e 0x1ca003c6fd004a 0x5c395400b80ce) (w 0x5c0198734802b 0x146097804c8033 0xac025806d001d 0x1d4007c00700ca))))) (q (q (q (q (w 0x4c007404b800e 0x1bc03280030a02 0x6c0258727000e 0x16c0468000801f) (w 0xc401b40138b3e 0x403580c5007e 0x1c2cf802b0e8a 0x400980068003)) (q (w 0x13c0fc87428003 0x940d2800f000e 0x7343a2400f802e 0x600087268027) (w 0x16c0dd80330e61 0x9400d800f000e 0x1d12000c14b0002 0x102003c01f12be))) (q (q (w 0x1dc069802d0aca 0x3e000802900c2 0x1e39380070e35 0x1c381800f0e09) (w 0x1c540078720800f 0x1143a24007800e 0x9c034801c801f 0x167c054401b8052)) (q (w 0x11cc30d81d6803b 0xa7404284af062a 0x89c226812503f6 0x1c2c0873905ae) (w 0x33a012c6fd0002 0xc54156829d08e6 0x4940fd8085095e 0x160416b8227089a)))) (q (q (q (w 0x4012888b000e 0xd5c0338034804f 0x1be441185090b36 0x40128501004e) (w 0x11245c340258e62 0xae08f804c804f 0x107401080230f41 0x209c23480d301de)) (q (w 0xae38380670056 0x8c1fd87a110f9 0xbdc031809f0042 0x129409183c50d82) (w 0x1c2a010c44d0952 0x10744b48347129a 0x34c384802108d2 0x1c2401585090002))) (q (q (w 0x1c01287070de2 0x15c07740238002 0x9603a80d900ce 0x1d1413b80710189) (w 0x167c017804501c6 0x25a40c780528057 0xb6234859f00d6 0x1c01580e3010a)) (q (w 0x82015c7310046 0x1c1c06c8025005a 0x1c9c01180070056 0x8603d8007800a) (w 0x1c01083270e19 0x3f439d4007800a 0x1c39840218002 0x3cc02e8764800f)))))) (q (q (q (q (w 0x21d416d402381da 0x4bc069804701e2 0x4bc03080228057 0x1e02880068047) (w 0x8402880450e59 0x1c000873d0136 0x1a402a80428043 0x18403380ef0eca)) (q (w 0x10b404f8366805b 0x214013891f08fa 0xac0698731024a 0x130427281310a06) (w 0x840d281270026 0x114009c007005a 0x9c00581a2804f 0x8c398400b800e))) (q (q (w 0xc0d28013008a 0x1c01085030016 0x1cac35c817c8017 0x74030801b0076) (w 0x4e003802f0052 0x1c00980250029 0x34414380388027 0x56003802900c2)) (q (w 0x69400b81030005 0x2c2728013002a 0xf2001c0070002 0x1cac00187430b36) (w 0x1143984003800e 0x694008874900a2 0x11400c400b800e 0x2c00383f1024e)))) (q (q (q (w 0xb400b40038006 0x1caa001c14b0006 0x3c0038011003e 0x1cd438f80050e22) (w 0x26c024400b800e 0x692005c00b0e8a 0x114386400f800e 0x14007800b0e62)) (q (w 0x1e00387468017 0x22006c00d0015 0x27bc0da87650326 0x1c3415a86c900c6) (w 0xdf400680110e8a 0x17c030800500b2 0xc003809b0016 0x61f8800f0002))) (w 0x8017000d 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R Z2164 u108 108),(R (R Z3311 u120 120) u124 124)⟩,⟨Z401,(R u21 Z1452 21),Z2411,Z3668⟩,⟨(R u14 Z678 14),(R u79 Z1598 79),Z2647,Z4064⟩,⟨Z969,(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60),Z969⟩⟩,⟨⟨(R u65 Z65 65),Z1213,(R Z2220 u108 108),Z3384⟩,⟨(R u14 Z465 14),(R u14 Z1506 14),Z2439,Z3816⟩,⟨(R u14 Z791 14),(R Z1653 u92 92),Z2797,Z4124⟩,⟨(R (R Z1015 u28 28) u148 148),Z1958,Z3105,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),Z2330,Z3505⟩,⟨Z528,Z1537,(R u57 Z2490 57),Z3903⟩,⟨Z898,Z1755,(R u57 Z2919 57),Z4152⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1353,Z2367,Z3610⟩,⟨(R u79 Z556 79),(R Z1577 u15 15),Z2592,Z4033⟩,⟨(R Z932 u81 81),(R u100 Z1845 100),(R u121 Z2936 121),(R Z932 u81 81)⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2168,Z3317⟩,⟨Z406,(R u21 Z1462 21),(R u79 Z2415 79),Z3696⟩,⟨(R u14 Z687 14),Z1609,(R u60 Z2662 60),Z4071⟩,⟨Z980,(R u37 Z1911 37),(R u57 Z3010 57),Z980⟩⟩,⟨⟨(R u65 Z69 65),Z1225,(R u37 Z2278 37),Z3428⟩,⟨(R u14 Z477 14),(R u14 Z1512 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1658 u92 92),(R (R Z2803 u117 117) u120 120),Z4131⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u57 Z3117 57),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3522⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1547 u78 78),Z2547,(R (R Z3914 u56 56) u120 120)⟩,⟨(R Z906 u17 17),Z1782,(R u57 Z2924 57),Z4167⟩,⟨(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),Z3198,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z1363 u28 28) u155 155),Z2382,Z3635⟩,⟨(R (R u76 Z612 76) u92 92),Z1583,Z2610,Z4043⟩,⟨Z942,(R (R u100 Z1866 100) u108 108),(R u121 Z2940 121),Z942⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R (R Z3236 u64 64) u191 191),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1188,(R (R Z2191 u44 44) u171 171),Z3322⟩,⟨(R Z429 u137 137),(R u85 Z1482 85),Z2420,Z3757⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2689 100),Z4078⟩,⟨(R Z988 u81 81),(R u101 Z1933 101),(R u57 Z3014 57),(R Z988 u81 81)⟩⟩,⟨⟨Z88,(R u57 Z1239 57),(R u37 Z2296 37),Z3489⟩,⟨(R u76 Z489 76),(R u14 Z1516 14),Z2470,Z3866⟩,⟨(R u79 Z812 79),(R (R Z1734 u33 33) u36 36),(R (R Z2829 u53 53) u56 56),(R (R Z4137 u56 56) u120 120)⟩,⟨(R Z1040 u92 92),(R u37 Z1973 37),(R u121 Z3137 121),(R Z1040 u92 92)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1335 u92 92),(R u14 Z2345 14),Z3546⟩,⟨(R u79 (R u76 Z544 76) 79),Z1554,(R (R Z2562 u58 58) u178 178),Z4018⟩,⟨Z923,(R u100 Z1796 100),(R u57 Z2928 57),Z923⟩,⟨(R Z1102 u150 150),(R u100 Z2048 100),Z3206,(R Z1102 u150 150)⟩⟩,⟨⟨(R u79 Z334 79),Z1384,Z2388,Z3644⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u79 Z1587 79),(R Z2618 u179 179),Z4050⟩,⟨Z946,(R u37 Z1873 37),(R u121 Z2944 121),Z946⟩,⟨(R u21 Z1141 21),Z2117,Z3260,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1196,(R (R Z2195 u44 44) u171 171),Z3327⟩,⟨(R u65 Z443 65),Z1500,(R u79 Z2426 79),Z3773⟩,⟨(R u79 Z773 79),Z1634,Z2771,Z4117⟩,⟨Z995,(R u101 Z1938 101),(R u121 Z3038 121),Z995⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R u101 Z2320 101),Z3496⟩,⟨(R u76 Z501 76),(R u14 Z1520 14),(R Z2484 u108 108),Z3872⟩,⟨Z883,(R u100 Z1751 100),Z2852,(R (R Z4144 u56 56) u120 120)⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),Z3158,(R u21 Z1050 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1339,Z2356,Z3561⟩,⟨(R u76 Z548 76),Z1562,Z2588,Z4026⟩,⟨Z927,(R u100 Z1800 100),(R u121 Z2932 121),Z927⟩,⟨(R u85 Z1106 85),Z2064,Z3210,(R u85 Z1106 85)⟩⟩,⟨⟨Z370,(R Z1391 u92 92),(R Z2404 u15 15),Z3651⟩,⟨(R u79 Z660 79),Z1592,Z2643,Z4057⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),(R u121 Z2979 121),(R Z959 u17 17)⟩,⟨(R Z1154 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1167 85),(R Z2165 u108 108),(R (R Z3312 u120 120) u124 124)⟩,⟨Z402,(R u21 Z1456 21),(R u79 Z2412 79),Z3670⟩,⟨(R u14 Z681 14),(R u79 Z1599 79),(R u60 Z2649 60),Z4068⟩,⟨Z970,(R u37 Z1907 37),(R u60 (R u57 Z3001 57) 60),Z970⟩⟩,⟨⟨(R u65 Z66 65),Z1216,(R Z2221 u108 108),Z3385⟩,⟨(R u14 Z466 14),Z1507,Z2444,Z3817⟩,⟨(R u14 Z792 14),(R Z1655 u92 92),Z2798,Z4125⟩,⟨Z1018,(R u37 Z1959 37),(R u57 Z3106 57),Z1018⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1274 121),(R u14 Z2333 14),Z3517⟩,⟨Z532,Z1539,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3907⟩,⟨Z899,Z1758,(R u57 Z2921 57),Z4153⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1355,Z2369,Z3612⟩,⟨(R u79 Z557 79),(R Z1579 u15 15),Z2593,Z4034⟩,⟨(R Z934 u81 81),(R u100 Z1850 100),(R u121 Z2937 121),(R Z934 u81 81)⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R Z2169 u108 108),Z3318⟩,⟨(R u1 Z408 1),(R u21 Z1467 21),Z2416,Z3752⟩,⟨(R u14 Z688 14),Z1614,(R u100 Z2676 100),Z4072⟩,⟨Z982,(R u37 Z1912 37),(R u57 Z3011 57),Z982⟩⟩,⟨⟨(R u65 Z70 65),(R Z1231 u120 120),(R u37 Z2284 37),Z3446⟩,⟨(R u14 Z478 14),Z1513,(R (R Z2459 u64 64) u176 176),Z3825⟩,⟨(R u79 (R u76 Z808 76) 79),Z1712,Z2806,Z4132⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u57 Z3118 57),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,Z3524⟩,⟨(R u76 Z541 76),(R Z1550 u78 78),Z2551,Z3916⟩,⟨(R Z908 u17 17),Z1785,(R u57 Z2925 57),(R Z908 u17 17)⟩,⟨(R u21 Z1081 21),(R u100 Z2042 100),Z3199,(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1364 u28 28) u155 155),Z2383,Z3639⟩,⟨(R (R u76 Z613 76) u108 108),Z1584,Z2613,(R (R Z4046 u56 56) u120 120)⟩,⟨Z943,(R (R u100 Z1868 100) u108 108),(R u121 Z2941 121),Z943⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),Z3252,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1190,(R (R Z2192 u44 44) u171 171),Z3323⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),(R u79 Z2421 79),Z3765⟩,⟨(R u79 Z751 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2695 u120 120) u124 124),Z4114⟩,⟨Z989,(R u101 Z1934 101),(R u57 Z3015 57),Z989⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),(R Z2299 u173 173),Z3491⟩,⟨Z495,(R u14 Z1517 14),Z2475,Z3867⟩,⟨(R u79 Z813 79),(R (R Z1735 u33 33) u36 36),(R (R Z2830 u53 53) u56 56),Z4139⟩,⟨(R Z1041 u92 92),(R u101 Z1985 101),(R u121 Z3138 121),(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1336 u92 92),Z2346,Z3557⟩,⟨(R u79 (R u76 Z545 76) 79),Z1557,(R (R Z2563 u58 58) u178 178),Z4019⟩,⟨Z924,(R u100 Z1797 100),(R (R (R u57 Z2929 57) u58 58) u185 185),Z924⟩,⟨(R u85 Z1103 85),Z2052,Z3207,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1388 u92 92),Z2390,Z3645⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1588,(R Z2619 u179 179),Z4054⟩,⟨Z954,(R u37 Z1875 37),(R u121 Z2945 121),Z954⟩,⟨(R u21 Z1142 21),Z2135,Z3261,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1199,(R Z2217 u108 108),Z3328⟩,⟨(R u65 Z447 65),Z1501,(R u79 Z2427 79),Z3774⟩,⟨(R u79 Z775 79),Z1646,(R (R Z2776 u53 53) u56 56),(R (R Z4120 u56 56) u120 120)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),(R u121 Z3039 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u17 17),(R u101 Z2322 101),Z3498⟩,⟨Z505,Z1527,(R Z2486 u108 108),Z3900⟩,⟨Z894,(R u100 Z1752 100),(R (R Z2853 u117 117) u120 120),Z4146⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),Z3166,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1340 u92 92),Z2358,Z3606⟩,⟨(R u79 Z550 79),Z1566,Z2589,Z4027⟩,⟨Z928,(R u100 Z1801 100),(R u121 Z2933 121),Z928⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3211,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z376 u136 136),(R Z1392 u92 92),(R Z2406 u15 15),Z3661⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1595 79),Z2644,Z4058⟩,⟨(R Z962 u17 17),(R u101 Z1895 101),(R u121 Z2980 121),(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),(R Z2166 u108 108),(R (R Z3315 u120 120) u124 124)⟩,⟨Z403,(R u21 Z1458 21),Z2413,Z3689⟩,⟨(R u14 Z683 14),Z1606,Z2651,Z4069⟩,⟨Z971,(R u37 Z1908 37),(R u60 (R u57 Z3002 57) 60),Z971⟩⟩,⟨⟨(R u65 Z67 65),Z1219,Z2222,Z3424⟩,⟨Z469,(R u14 Z1510 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u14 Z793 14),Z1656,Z2799,Z4126⟩,⟨Z1027,(R u37 Z1960 37),(R u57 Z3111 57),Z1027⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1277 121),Z2335,Z3519⟩,⟨(R (R Z533 u12 12) u15 15),Z1541,(R u121 Z2516 121),Z3909⟩,⟨Z901,(R Z1763 u97 97),(R u57 Z2922 57),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u21 Z1077 21),Z2011,(R (R Z3183 u58 58) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1358,Z2372,Z3613⟩,⟨Z558,Z1580,Z2594,Z4035⟩,⟨Z936,(R u100 Z1857 100),(R u121 Z2938 121),Z936⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R (R Z3234 u64 64) u191 191),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2170,Z3319⟩,⟨(R u1 Z414 1),(R Z1470 u157 157),(R u79 Z2417 79),Z3754⟩,⟨(R u14 Z689 14),Z1620,Z2677,(R (R Z4075 u56 56) u120 120)⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),(R u57 Z3012 57),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1232 u120 120),(R u37 Z2287 37),Z3470⟩,⟨Z479,(R u14 Z1514 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 (R u76 Z809 76) 79),Z1729,Z2823,Z4133⟩,⟨Z1038,(R u37 Z1971 37),(R Z3129 u53 53),Z1038⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3525⟩,⟨(R u76 Z542 76),(R Z1551 u78 78),Z2553,Z3917⟩,⟨Z920,(R (R Z1787 u33 33) u36 36),(R u57 Z2926 57),Z920⟩,⟨(R u21 Z1083 21),(R u100 Z2044 100),Z3204,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1365 u28 28) u155 155),Z2385,Z3641⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u79 Z1585 79),(R Z2615 u179 179),Z4048⟩,⟨Z944,(R (R u100 Z1869 100) u108 108),(R u121 Z2942 121),Z944⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),Z3258,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R (R Z2193 u44 44) u171 171),Z3325⟩,⟨(R u65 Z437 65),(R u85 Z1488 85),(R u79 Z2424 79),Z3767⟩,⟨(R u79 Z756 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4115⟩,⟨Z990,(R u101 Z1936 101),(R u121 Z3036 121),Z990⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),(R u101 Z2304 101),Z3493⟩,⟨(R u76 Z499 76),Z1518,(R Z2482 u108 108),Z3868⟩,⟨(R u76 Z821 76),(R u100 Z1749 100),Z2849,Z4140⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z3143 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1337 u92 92),(R u14 Z2347 14),Z3559⟩,⟨(R u76 Z546 76),Z1558,(R (R Z2565 u58 58) u178 178),Z4024⟩,⟨Z925,(R u100 Z1798 100),(R u121 Z2930 121),Z925⟩,⟨(R u85 Z1104 85),(R u100 Z2055 100),Z3208,(R u85 Z1104 85)⟩⟩,⟨⟨Z336,(R Z1389 u92 92),Z2394,Z3647⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1589 79),Z2641,Z4055⟩,⟨Z956,(R u37 Z1879 37),(R u121 Z2977 121),Z956⟩,⟨(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3262,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1205 u56 56),(R Z2218 u108 108),Z3351⟩,⟨(R u65 Z450 65),(R u14 Z1503 14),(R u79 Z2428 79),Z3810⟩,⟨(R u79 Z776 79),Z1647,(R (R Z2777 u53 53) u56 56),Z4122⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1940 101),(R u121 Z3040 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1265 121),Z2325,Z3500⟩,⟨(R Z510 u78 78),Z1530,(R Z2487 u108 108),Z3901⟩,⟨Z896,(R u100 Z1753 100),(R (R Z2855 u117 117) u120 120),Z4147⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3178,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1341,Z2361,Z3608⟩,⟨(R u79 Z551 79),Z1571,Z2590,(R (R Z4030 u56 56) u120 120)⟩,⟨Z929,Z1811,(R u121 Z2934 121),Z929⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),Z3227,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z377 u136 136),Z1393,(R Z2408 u15 15),Z3663⟩,⟨(R u14 Z672 14),(R u79 Z1596 79),Z2645,(R (R Z4061 u56 56) u120 120)⟩,⟨Z967,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2981 121),Z967⟩,⟨(R u85 Z1157 85),Z2150,Z3300,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1169 85),(R Z2167 u108 108),(R (R Z3316 u120 120) u124 124)⟩,⟨Z404,(R u21 Z1461 21),Z2414,Z3694⟩,⟨(R u14 Z684 14),Z1608,(R u60 Z2656 60),Z4070⟩,⟨Z972,(R u37 Z1910 37),(R u60 (R u57 Z3003 57) 60),Z972⟩⟩,⟨⟨(R u65 Z68 65),Z1222,Z2276,Z3427⟩,⟨(R u14 Z476 14),Z1511,(R (R Z2457 u44 44) u176 176),Z3823⟩,⟨Z797,(R Z1657 u92 92),(R (R Z2802 u117 117) u120 120),(R (R Z4129 u56 56) u120 120)⟩,⟨Z1031,(R u37 Z1961 37),(R u57 Z3112 57),Z1031⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u14 Z2336 14),Z3521⟩,⟨(R (R Z534 u12 12) u15 15),Z1544,Z2541,Z3910⟩,⟨Z903,Z1765,(R u57 Z2923 57),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u21 Z1078 21),Z2026,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z1362 u28 28) u155 155),(R Z2379 u78 78),Z3632⟩,⟨(R u76 Z592 76),(R u79 Z1582 79),Z2606,Z4041⟩,⟨Z941,(R (R u100 Z1865 100) u108 108),(R u121 Z2939 121),Z941⟩,⟨Z1129,(R u121 Z2096 121),(R (R Z3235 u64 64) u191 191),Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1187,Z2188,Z3321⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R u79 Z2418 79),Z3756⟩,⟨(R u14 Z690 14),(R (R Z1627 u28 28) u160 160),(R u100 Z2683 100),Z4077⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),(R u57 Z3013 57),(R Z985 u81 81)⟩⟩,⟨⟨Z87,Z1235,(R u37 Z2290 37),Z3488⟩,⟨(R u76 Z488 76),Z1515,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3865⟩,⟨(R u79 (R u76 Z810 76) 79),Z1732,Z2824,Z4134⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),(R u121 Z3132 121),(R Z1039 u92 92)⟩⟩,⟨⟨Z147,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3545⟩,⟨(R u79 (R u76 Z543 76) 79),Z1553,Z2560,Z4017⟩,⟨Z921,(R (R Z1788 u33 33) u36 36),(R u57 Z2927 57),Z921⟩,⟨(R u21 Z1085 21),Z2046,Z3205,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1366 u28 28) u155 155),Z2387,Z3642⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1586,(R Z2616 u179 179),Z4049⟩,⟨Z945,(R (R u100 Z1870 100) u108 108),(R u121 Z2943 121),Z945⟩,⟨(R u21 Z1140 21),(R Z2112 u97 97),Z3259,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,(R (R Z2194 u44 44) u171 171),Z3326⟩,⟨(R u65 Z441 65),Z1496,Z2425,Z3769⟩,⟨(R u79 Z772 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z4116⟩,⟨Z992,(R u101 Z1937 101),(R u121 Z3037 121),Z992⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),(R u101 Z2311 101),Z3495⟩,⟨(R u76 Z500 76),(R u14 Z1519 14),(R Z2483 u108 108),Z3871⟩,⟨(R u76 Z822 76),(R u100 Z1750 100),Z2850,Z4141⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z3144 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1338 u92 92),(R u14 Z2348 14),Z3560⟩,⟨(R u76 Z547 76),Z1560,(R (R Z2567 u58 58) u178 178),Z4025⟩,⟨Z926,(R u100 Z1799 100),(R u121 Z2931 121),Z926⟩,⟨(R u85 Z1105 85),(R Z2061 u120 120),Z3209,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1390 u92 92),Z2399,Z3649⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),Z2642,Z4056⟩,⟨(R Z957 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2978 121),(R Z957 u17 17)⟩,⟨(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3263,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1206 u56 56),(R Z2219 u108 108),Z3359⟩,⟨Z459,Z1504,Z2435,Z3813⟩,⟨Z777,Z1648,Z2796,Z4123⟩,⟨(R (R Z1014 u28 28) u148 148),Z1957,(R u121 Z3041 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2329,Z3501⟩,⟨Z512,Z1533,Z2488,Z3902⟩,⟨Z897,(R u100 Z1754 100),(R (R Z2856 u117 117) u120 120),(R (R Z4150 u56 56) u120 120)⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1352,Z2366,Z3609⟩,⟨Z554,(R Z1574 u15 15),Z2591,Z4032⟩,⟨(R Z930 u81 81),(R Z1817 u97 97),(R u121 Z2935 121),(R Z930 u81 81)⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3231,(R u85 Z1109 85)⟩⟩,⟨⟨Z399,(R u21 Z1449 21),Z2409,Z3665⟩,⟨(R u14 Z674 14),Z1597,Z2646,Z4063⟩,⟨Z968,Z1905,(R u121 Z2982 121),Z968⟩,⟨(R u85 Z1159 85),Z2161,Z3306,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
