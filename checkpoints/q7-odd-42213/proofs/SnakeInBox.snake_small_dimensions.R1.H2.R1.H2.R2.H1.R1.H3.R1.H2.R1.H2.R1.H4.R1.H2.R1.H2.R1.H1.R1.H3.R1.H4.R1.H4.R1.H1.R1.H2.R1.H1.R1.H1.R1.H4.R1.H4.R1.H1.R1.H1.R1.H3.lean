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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1098981675319574692) (lf 12913288357932669026382) (lf 3326259)) (node (lf 10182981059645083369476) (lf 1581121) (lf 7047258153) (lf 12080930868)) (node (lf 125905424130181) (lf 1794253) (lf 2056437) (lf 138551351017536)) (node (lf 15906250925) (lf 50583239802948) (lf 9335178535360133824700) (lf 15906250925))) (node (node (lf 11074084997) (lf 4228341787) (lf 141302345474257) (lf 3293511)) (node (lf 4093812749) (lf 1153027620231151792) (lf 2056427) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 16980549845) (lf 17046683715)) (node (lf 12819243183) (lf 1794139) (lf 9408965512754617893054) (lf 12819243183))) (node (node (lf 9731907717) (lf 8389140541) (lf 486445941139456068) (lf 3162467)) (node (lf 1843361) (lf 55531042021381) (lf 8523735143) (lf 12080144436)) (node (lf 128104984289445) (lf 6375989263) (lf 17114783975) (lf 17046683734)) (node (lf 4362477613) (lf 8389369947) (lf 3326211) (lf 4362477613))) (node (node (lf 2951695242168969052172) (lf 69823350956091) (lf 4353900032388126785574) (lf 3309947)) (node (lf 1351717) (lf 126457663250626) (lf 7315529777) (lf 15033172022)) (node (lf 1433763) (lf 14027448465) (lf 68726792364093) (lf 16912449643)) (node (lf 864788446912544912) (lf 139103322218701) (lf 3326245) (lf 864788446912544912)))) (node (node (node (lf 1335429) (lf 1098981675319459988) (lf 15101321423) (lf 3309887)) (node (lf 117110136283269) (lf 35738289143840) (lf 128108608659625) (lf 1335363)) (node (lf 6641602578041397330052) (lf 1925327) (lf 2056439) (lf 704579)) (node (lf 12684992653) (lf 121510330671253) (lf 69827243532351) (lf 12684992653))) (node (node (lf 13221601413) (lf 1548349) (lf 1153045214564941984) (lf 3244363)) (node (lf 1319067) (lf 1153027620096835744) (lf 7315693613) (lf 13087604776)) (node (lf 126455515504802) (lf 15906480325) (lf 16443416757) (lf 125358553464916)) (node (lf 16040583343) (lf 4501428942933745877018) (lf 141304224555201) (lf 16040583343))) (node (node (lf 11342585993) (lf 8389107757) (lf 130307497435301) (lf 3342691)) (node (lf 12953329809) (lf 15369609413) (lf 8523735087) (lf 123157382692916)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 8389615675) (lf 15772418144)) (node (lf 4362477585) (lf 68725987057741) (lf 3326217) (lf 4362477585))) (node (node (lf 7674638256168252850312) (lf 69823216705591) (lf 8781695141208057757862) (lf 9664118800)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 59380607877168) (lf 1925174)) (node (lf 1925307) (lf 123709085556881) (lf 563017030879117372) (lf 139654889193596)) (node (lf 3557187603) (lf 1135030266232520908) (lf 3326247) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 64875347238962) (lf 1843297) (lf 3195205)) (node (lf 1270064576834265106) (lf 141300197744829) (lf 1925227) (lf 1335382)) (node (lf 30239724216359) (lf 1679437) (lf 2056419) (lf 15301640259)) (node (lf 3288719399) (lf 1098995421161226388) (lf 572024230804963390) (lf 3288719399))) (node (node (lf 7231862348606289805445) (lf 4094124085) (lf 1859683) (lf 3211601)) (node (lf 999903581619568782) (lf 680003) (lf 68726792429645) (lf 125355600674856)) (node (lf 468400752277372964) (lf 15906480269) (lf 974935) (lf 138552693194836)) (node (lf 35737416622121) (lf 14832853147) (lf 141304157438144) (lf 35737416622121))) (node (node (lf 9887797121270329483268) (lf 106115557138605) (lf 9003056068993060733092) (lf 3285391)) (node (lf 303139) (lf 125908377247941) (lf 140203773255855) (lf 15772057652)) (node (lf 385069) (lf 16040714383) (lf 114248139091603012690067514) (lf 15301697636)) (node (lf 106114751783057) (lf 6241820749) (lf 3326229) (lf 106114751783057))) (node (node (lf 1220629) (lf 11732696719070832541742) (lf 1908841) (lf 9664380944)) (node (lf 55528894275589) (lf 647245) (lf 1007715) (lf 13087801408)) (node (lf 4094042157) (lf 6107603027) (lf 141304224653501) (lf 4094042157)) (node (lf 12550840499) (lf 53332690034775) (lf 3260715) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 53332622934096) (lf 3162439)) (node (lf 6241624091) (lf 141300197728433) (lf 1007723) (lf 1335403)) (node (lf 56627600613383) (lf 6241755205) (lf 1859763) (lf 1925187)) (node (lf 7449468967) (lf 51682885648454) (lf 9445881521099734106302) (lf 7449468967))) (node (node (lf 1122313) (lf 4362575925) (lf 1876069) (lf 3277151)) (node (lf 6510092321) (lf 1728707) (lf 139104127590573) (lf 138549740404776)) (node (lf 97318121824421) (lf 7449747535) (lf 8523800631) (lf 15435874390)) (node (lf 3288719377) (lf 68725987057755) (lf 3227907) (lf 3288719377))) (node (node (lf 11745239183) (lf 864795044787683500) (lf 56631493189671) (lf 3187075)) (node (lf 1351843) (lf 56630687883271) (lf 7449976913) (lf 548918)) (node (lf 1433773) (lf 6510223437) (lf 17114816731) (lf 15435915366)) (node (lf 106114751733905) (lf 139103322218715) (lf 3195173) (lf 106114751733905))) (node (node (lf 3556941829) (lf 140200686117039) (lf 860263) (lf 15771762704)) (node (lf 99517413531813) (lf 876635) (lf 811059) (lf 125357211287616)) (node (lf 7315365933) (lf 14698586323) (lf 9445872513900345131228) (lf 7315365933)) (node (lf 32988906012692) (lf 69825498701903) (lf 3326257) (lf 32988906012692))))) (node (node (node (node (lf 155653) (lf 1098981675319574676) (lf 140202833862875) (lf 3211583)) (node (lf 12147925125) (lf 35738356260913) (lf 7047258153) (lf 442403)) (node (lf 125906229502117) (lf 1925325) (lf 2007267) (lf 139650862661696)) (node (lf 12684992677) (lf 50583239802900) (lf 9445872510601273245884) (lf 12684992677))) (node (node (lf 13221568645) (lf 8254906427) (lf 123709890896033) (lf 3342663)) (node (lf 6241624085) (lf 1153027620231151776) (lf 1941613) (lf 11274731560)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 16980549813) (lf 17047249022)) (node (lf 16040468655) (lf 6376104027) (lf 141304359002337) (lf 16040468655))) (node (node (lf 11342520453) (lf 4094074925) (lf 486445941139456036) (lf 3195235)) (node (lf 12953329809) (lf 11953868503918561476612) (lf 7449927759) (lf 13087703092)) (node (lf 128104447385737) (lf 14027448519) (lf 2056315) (lf 125359358771296)) (node (lf 35737416572945) (lf 53332555767885) (lf 3350935) (lf 35737416572945))) (node (node (lf 7674566190327676371080) (lf 35738356211759) (lf 4353927054535982366758) (lf 10939924496)) (node (lf 29140078370853) (lf 15637995717) (lf 60480388137040) (lf 15301640246)) (node (lf 1532079) (lf 123709085573265) (lf 68727664902236) (lf 16913358972)) (node (lf 1466419) (lf 139103053717709) (lf 3211559) (lf 1466419)))) (node (node (node (lf 1597573) (lf 34638307680295) (lf 17114603743) (lf 3326271)) (node (lf 116560313360516) (lf 35738289045536) (lf 15638257833) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1794243) (lf 2023651) (lf 1597526)) (node (lf 15906349229) (lf 1098999269653364932) (lf 69826438225983) (lf 15906349229))) (node (node (lf 11074183301) (lf 35738222026805) (lf 9445746397716005126304) (lf 3293515)) (node (lf 1564833) (lf 1597507) (lf 8389501005) (lf 116559507521576)) (node (lf 1384489) (lf 13758931085) (lf 2023543) (lf 126458065109076)) (node (lf 16040452239) (lf 14967087323) (lf 141304291885280) (lf 16040452239))) (node (node (lf 1187977) (lf 106115557187765) (lf 9003074085041039229124) (lf 3309933)) (node (lf 15100813457) (lf 15369674949) (lf 110621361574202983892762670) (lf 125356405981236)) (node (lf 1044928033423917192) (lf 16040714439) (lf 8523833435) (lf 138553498501216)) (node (lf 91880723694654925561987088) (lf 6510321741) (lf 3178765) (lf 91880723694654925561987088))) (node (node (lf 7674638256168252833928) (lf 69823216672815) (lf 9076843046387410583718) (lf 105562780467216)) (node (lf 55528088969221) (lf 127556637982856) (lf 1007735) (lf 16912449590)) (node (lf 1053944579064430754) (lf 15101206673) (lf 68726725247036) (lf 1053944579064430754)) (node (lf 3959873587) (lf 1135028616763703500) (lf 3162411) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 64874877435942) (lf 53332690051153) (lf 3227973)) (node (lf 14631256219) (lf 106115691323553) (lf 893035) (lf 15033720928)) (node (lf 56628003282983) (lf 5436448837) (lf 2056403) (lf 15302418532)) (node (lf 4228259887) (lf 9003002017000365523092) (lf 572024230268092478) (lf 4228259887))) (node (node (lf 2617319431) (lf 68723570860085) (lf 6913040483) (lf 3293521)) (node (lf 1318945) (lf 811075) (lf 68726792429613) (lf 126455112319016)) (node (lf 468396903785332744) (lf 1695823) (lf 974903) (lf 139652204838996)) (node (lf 26941189333009) (lf 9224371956933029675162) (lf 3162371) (lf 26941189333009))) (node (node (lf 112161729912964) (lf 139101174472885) (lf 9003074083391570215076) (lf 3309935)) (node (lf 319523) (lf 125908377182341) (lf 1076488969238724782) (lf 138550545711156)) (node (lf 483373) (lf 8781650092566125265038) (lf 17114833147) (lf 15772450916)) (node (lf 106114751766697) (lf 8389369941) (lf 3277083) (lf 106114751766697))) (node (node (lf 3556941843) (lf 12953575611) (lf 7047274597) (lf 123154966773776)) (node (lf 88253503491431971867082756) (lf 745549) (lf 1007699) (lf 116561118134336)) (node (lf 7315267629) (lf 5704933395) (lf 141304224522429) (lf 7315267629)) (node (lf 1482805) (lf 69825498701915) (lf 3309867) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 4094124083) (lf 53332622934048) (lf 3211591)) (node (lf 4093911061) (lf 141300197728417) (lf 1941739) (lf 1925283)) (node (lf 56628540203047) (lf 7315497029) (lf 1728691) (lf 1925315)) (node (lf 7449600047) (lf 64877494984786) (lf 9445881521099733975230) (lf 7449600047))) (node (node (lf 22541129293831) (lf 68723839311925) (lf 59930162520133) (lf 3293535)) (node (lf 53330676293649) (lf 1859779) (lf 1067481769849749676) (lf 139649252048936)) (node (lf 92919941079177) (lf 6375989319) (lf 7986798679) (lf 876630)) (node (lf 35737416605737) (lf 6510321755) (lf 3252619) (lf 35737416605737))) (node (node (lf 13892722831) (lf 1135012671898730668) (lf 61029808136231) (lf 3195259)) (node (lf 1368227) (lf 12027664488512300269574) (lf 7449976881) (lf 1597494)) (node (lf 1417379) (lf 6510223377) (lf 17114816699) (lf 15772467302)) (node (lf 7084346957107568115856) (lf 139103053766869) (lf 3227941) (lf 7084346957107568115856))) (node (node (lf 5704425477) (lf 17114341567) (lf 7047274537) (lf 138548129792016)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 679987) (lf 126456722931776)) (node (lf 11879686309) (lf 1744981) (lf 9445872513900345131196) (lf 11879686309)) (node (lf 29140413874196) (lf 69825364451415) (lf 3227955) (lf 29140413874196))))) (node (node (node (node (lf 155655) (lf 1098977826827436180) (lf 15101321435) (lf 3244351)) (node (lf 14295408773) (lf 35738356260897) (lf 860201) (lf 1335350)) (node (lf 125905692565637) (lf 1695939) (lf 2007251) (lf 14227767363)) (node (lf 11611185293) (lf 46734747664404) (lf 2089087) (lf 11611185293))) (node (node (lf 10000375941) (lf 12819341499) (lf 1153045214564942032) (lf 3162443)) (node (lf 414348759649124364) (lf 9445602264933595480224) (lf 8389501029) (lf 105564391079976)) (node (lf 127005338443943) (lf 15906513101) (lf 16443547861) (lf 14227783764)) (node (lf 12819226791) (lf 6376087635) (lf 141304359002305) (lf 12819226791))) (node (node (lf 1122437) (lf 68723570810925) (lf 468429893160960036) (lf 3228003)) (node (lf 15100813457) (lf 11953940561512599404548) (lf 7449927727) (lf 116560312827956)) (node (lf 792726454291169416) (lf 14966989007) (lf 8523849851) (lf 126458870415456)) (node (lf 4362477609) (lf 68725987057749) (lf 3178761) (lf 4362477609))) (node (node (lf 7674638247921714299016) (lf 69823350956087) (lf 9076870068535266394310) (lf 92368640737296)) (node (lf 55528357437477) (lf 127557309087940) (lf 60480388137008) (lf 15435874358)) (node (lf 1925295) (lf 15101206733) (lf 68727664902204) (lf 17046683755)) (node (lf 3691421747) (lf 1008927827197329612) (lf 3227943) (lf 3691421747)))) (node (node (node (lf 13020446852) (lf 34088551858214) (lf 17114587355) (lf 3350935)) (node (lf 1319061) (lf 35738154827808) (lf 15638241449) (lf 14228414548)) (node (lf 8412526040113556504708) (lf 1925339) (lf 2023635) (lf 15033172035)) (node (lf 15906218125) (lf 990909030104334484) (lf 572024230805094494) (lf 15906218125))) (node (node (lf 13221666949) (lf 4362575931) (lf 1153045214564843680) (lf 3342667)) (node (lf 1564815) (lf 565315) (lf 8389500973) (lf 11274993704)) (node (lf 26940786663461) (lf 15906611405) (lf 1040503) (lf 14227955796)) (node (lf 8781505959783715618958) (lf 14832853203) (lf 141304291885248) (lf 8781505959783715618958))) (node (node (lf 11342585993) (lf 139101174472891) (lf 9003074085041039229092) (lf 3342701)) (node (lf 15101075617) (lf 14295801989) (lf 140203773452495) (lf 126455917625396)) (node (lf 1044931881915957384) (lf 13893165199) (lf 8523833403) (lf 139653010145376)) (node (lf 106114751783081) (lf 8389402717) (lf 3326221) (lf 106114751783081))) (node (node (lf 3422724115) (lf 11732417495893935570990) (lf 9076870068535266164902) (lf 13087408144)) (node (lf 29140078338053) (lf 127557309087880) (lf 974931) (lf 17046683702)) (node (lf 1417261) (lf 1728595) (lf 141304224768221) (lf 1417261)) (node (lf 3691405331) (lf 1135030266232471756) (lf 3195179) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 64875347238950) (lf 53332690051105) (lf 3293509)) (node (lf 2214813717) (lf 141300197744817) (lf 909419) (lf 15302156388)) (node (lf 30239321546759) (lf 6241787981) (lf 2056371) (lf 15436636262)) (node (lf 7449485359) (lf 1098999269653250196) (lf 572022031244836926) (lf 7449485359))) (node (node (lf 4764803079) (lf 8389107771) (lf 106993846205060452603936802) (lf 3162463)) (node (lf 4362346513) (lf 1614019) (lf 110016824868412175078228012) (lf 11275165736)) (node (lf 468400752277372936) (lf 5436465223) (lf 8523800679) (lf 15033172054)) (node (lf 3288719401) (lf 1810525) (lf 3187075) (lf 3288719401))) (node (node (lf 1216014781417381894) (lf 139101174472877) (lf 9003074085041038983332) (lf 3342703)) (node (lf 417827) (lf 1630279) (lf 1144045712696787118) (lf 139650057355316)) (node (lf 876603) (lf 1712209) (lf 16980599003) (lf 138553766936676)) (node (lf 97318390276241) (lf 8389369933) (lf 3326235) (lf 97318390276241))) (node (node (lf 5704425491) (lf 140200686117051) (lf 7047274597) (lf 125353990062096)) (node (lf 88255274378863047984037892) (lf 876621) (lf 1007667) (lf 12885606464)) (node (lf 4094009381) (lf 6107619411) (lf 139104664395965) (lf 4094009381)) (node (lf 33538661720085) (lf 53332690001999) (lf 3326251) (lf 33538661720085)))) (node (node (node (lf 9463472261) (lf 8254890043) (lf 53332622835744) (lf 3227975)) (node (lf 6241394709) (lf 141300197630113) (lf 1958123) (lf 16912769148)) (node (lf 56628540137479) (lf 5167947789) (lf 9224480056518695862450) (lf 16912449603)) (node (lf 4058562945784431820814) (lf 64877025181766) (lf 9445881521099197104318) (lf 4058562945784431820814))) (node (node (lf 1188959098322862084) (lf 4362575917) (lf 55531981545509) (lf 3318163)) (node (lf 1319057) (lf 1613893) (lf 1135037413930401964) (lf 12080037940)) (node (lf 128104984289447) (lf 7449731143) (lf 7986798647) (lf 1925206)) (node (lf 26941055115281) (lf 68725718605909) (lf 3260675) (lf 26941055115281))) (node (node (lf 113811198713999) (lf 1564735) (lf 4353927054535982596166) (lf 3219847)) (node (lf 1466531) (lf 12027736546106338197510) (lf 7449747505) (lf 14227767350)) (node (lf 1532077) (lf 12396644407632502292496) (lf 2072701) (lf 138553901154406)) (node (lf 864788446912544936) (lf 123709890928845) (lf 3260709) (lf 864788446912544936))) (node (node (lf 5704687637) (lf 17114325179) (lf 7047274537) (lf 139647641436176)) (node (lf 99517145063557) (lf 1695949) (lf 549504032302579762) (lf 12885778496)) (node (lf 12685025453) (lf 51132995624981) (lf 9445872513900345000124) (lf 12685025453)) (node (lf 32988905898004) (lf 69825364418639) (lf 3277107) (lf 32988905898004))))) (node (node (node (node (lf 9518817198302440767492) (lf 9002857884217955877012) (lf 140202833862863) (lf 3277119)) (node (lf 14295670933) (lf 35738289143856) (lf 15638257893) (lf 12886237248)) (node (lf 125906229436549) (lf 1794255) (lf 2007219) (lf 14228676692)) (node (lf 15906218149) (lf 50583239688212) (lf 69827243663455) (lf 15906218149))) (node (node (lf 11074117765) (lf 12685107355) (lf 1013431976714698912) (lf 3195211)) (node (lf 414364153214615564) (lf 1153027620231053472) (lf 7315693645) (lf 11274838056)) (node (lf 95668787273890) (lf 14832738501) (lf 16443547829) (lf 123159530176596)) (node (lf 16040452263) (lf 8255168603) (lf 141304358772929) (lf 16040452263))) (node (node (lf 11342520453) (lf 8389107765) (lf 486445941139210276) (lf 3309923)) (node (lf 15101075617) (lf 14295867589) (lf 8523735119) (lf 12080300084)) (node (lf 1044931881915957412) (lf 16040730831) (lf 8389615707) (lf 15033262176)) (node (lf 3288670225) (lf 6510321749) (lf 3293449) (lf 3288670225))) (node (node (lf 7674638256168252850316) (lf 69823350956079) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 29139809902597) (lf 114362498449544) (lf 60480119504944) (lf 876598)) (node (lf 1532067) (lf 14027432081) (lf 68727664771132) (lf 17047576702)) (node (lf 3959857203) (lf 1135030266232520916) (lf 3309863) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 531458844581576742) (lf 17114587343) (lf 3178821)) (node (lf 10738630792) (lf 106115691421873) (lf 128108541542568) (lf 704547)) (node (lf 1368103) (lf 1053962173398220994) (lf 2023603) (lf 15033983072)) (node (lf 1433647) (lf 1098999269653364884) (lf 572024230805094462) (lf 1433647))) (node (node (lf 13221798021) (lf 68723839311931) (lf 1153045214430625952) (lf 3178833)) (node (lf 1827007) (lf 581699) (lf 7315497005) (lf 123156577386536)) (node (lf 22542605918217) (lf 14832738445) (lf 974951) (lf 15772319828)) (node (lf 1450033) (lf 16846135515) (lf 141304291655872) (lf 1450033))) (node (node (lf 1384585) (lf 139100906021045) (lf 8707908163813707907236) (lf 3211631)) (node (lf 123708011454609) (lf 15369543813) (lf 140203773452463) (lf 12080472116)) (node (lf 1044931881915941000) (lf 16040845519) (lf 8255135803) (lf 126459138850916)) (node (lf 97318524493969) (lf 68725718556749) (lf 3211535) (lf 97318524493969))) (node (node (lf 369322658980069395) (lf 11732696719620923932718) (lf 9076870067985174806694) (lf 116557896908816)) (node (lf 55528894341157) (lf 127557309071496) (lf 974899) (lf 12885450816)) (node (lf 3288703013) (lf 5839167571) (lf 141304224653533) (lf 3288703013)) (node (lf 92484965266054652776169490) (lf 1826911) (lf 3244331) (lf 92484965266054652776169490)))) (node (node (node (lf 2483200005) (lf 1531963) (lf 53332689952801) (lf 3342661)) (node (lf 4093911067) (lf 106115557105825) (lf 876643) (lf 15436374118)) (node (lf 56628540153895) (lf 7315529805) (lf 1859795) (lf 876611)) (node (lf 4228243495) (lf 531476438915366982) (lf 9445881521099734106334) (lf 4228243495))) (node (node (lf 4765048839) (lf 35738221977645) (lf 15504023779) (lf 3211615)) (node (lf 6509830161) (lf 1630403) (lf 139104127590605) (lf 15771959336)) (node (lf 468400752277356552) (lf 6376005711) (lf 8523800663) (lf 15301640278)) (node (lf 4362477615) (lf 53332555817045) (lf 3195139) (lf 4362477615))) (node (node (lf 1216014783430647814) (lf 139100905971885) (lf 1892455) (lf 3252619)) (node (lf 811043) (lf 56630687948871) (lf 7449976937) (lf 12885426230)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 16980598971) (lf 139653278580836)) (node (lf 106114751766673) (lf 123709890978005) (lf 3178789) (lf 106114751766673))) (node (node (lf 46732801122323) (lf 12953575599) (lf 57731273498665) (lf 9664552976)) (node (lf 88255274414894044026257412) (lf 876623) (lf 811091) (lf 123158187999296)) (node (lf 7315234853) (lf 5839151123) (lf 139104127525053) (lf 7315234853)) (node (lf 32988906012708) (lf 69825498701911) (lf 3211569) (lf 32988906012708)))) (node (node (node (lf 10000343173) (lf 4228341811) (lf 53332488618016) (lf 3260743)) (node (lf 6241624097) (lf 869299194305052832) (lf 1925347) (lf 17046986878)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 16980549861) (lf 16913031292)) (node (lf 11879702695) (lf 64877494984774) (lf 9445881518900173848766) (lf 11879702695))) (node (node (lf 9731907717) (lf 68723839311917) (lf 59930162274341) (lf 3342687)) (node (lf 1581217) (lf 55531042086981) (lf 1957999) (lf 105565196386356)) (node (lf 97318121808009) (lf 7449862223) (lf 7986667575) (lf 16912449622)) (node (lf 3288703017) (lf 6241869909) (lf 3293443) (lf 3288703017))) (node (node (lf 1187857) (lf 35738356244535) (lf 4353927054535982596134) (lf 3277179)) (node (lf 1859747) (lf 15503843527) (lf 7315726385) (lf 704566)) (node (lf 1925293) (lf 15101206735) (lf 68727732019261) (lf 139653412798566)) (node (lf 797232803100295312) (lf 139103322218709) (lf 3309861) (lf 797232803100295312))) (node (node (lf 46732801122309) (lf 17114325167) (lf 860261) (lf 11275624488)) (node (lf 125906229469349) (lf 1679555) (lf 2023669) (lf 15772155968)) (node (lf 11879686285) (lf 51132995510293) (lf 9445872513899808129212) (lf 11879686285)) (node (lf 846776247694688404) (lf 12913153249393756520526) (lf 3309875) (lf 846776247694688404))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b922a8c4990aa1 0x141c104476b88f2 0x15142c841ff83fe 0x1dbe1b7839a8edb) (w 0x1dc62b184f30701 0x9d613a827902d5 0x1dce27684f30b21 0x10ba3bac48b05d1)) (q (w 0x13b41cc47778b4e 0x14042bf4399873e 0x13e4109439f8b06 0x140c22a457f88c2) (w 0x444107444f889e 0x17bc07a815704d6 0x16e42da85bb0bae 0x115629c80070b66))) (q (q (w 0x165a2c1c4c10b1d 0x8423bcc50d0a26 0x13ec1cd477b89ea 0x14141c6477d89de) (w 0x144c1c7438d872a 0x8421cac5210af2 0x154c2bc477f83ca 0xdbc1c147818a42)) (q (w 0x1e162a285668f07 0x1e1e04482cd0721 0x1e263a580c70e01 0x9ce139827702d5) (w 0x15f23c5c43308b9 0xe3a3c6c5530b4a 0x1974313478f810e 0x1e4e2a9857c8f23)))) (q (q (q (w 0x1e5612985230f19 0x102c3cbc5a70851 0x95c2be4799818e 0x139a3cdc5a30aa6) (w 0x123437c479d88f2 0x1234225479f8d4a 0x1e8e2a2858c8f43 0x16323d2c1e503f5)) (q (w 0xb1c1c547a789e6 0x1eae2a9857a8f53 0x5aa3c7c5290f1d 0x36407c80ff0ea6) (w 0x1ebe13285908f5b 0x1d0a3c9c5a30f25 0x14b42c747b188ea 0x1ed60e9816a8f67))) (q (q (w 0x16023dbc2c70719 0x1a823dcc3b50946 0x1b723ddc6ab010e 0x1b123dec6bd010e) (w 0x21c39947bf8a42 0x148c3df47c18daa 0x1f0e29685908f7f 0x18aa3e2c5430b21)) (q (w 0x55c17d85f30c7a 0x1f26129857c8f8f 0x1f2e05f827b054d 0x17d60ab85c30be9) (w 0xe123e6c773072d 0x9d415047cf86de 0x1112150c25301f2 0x155c0b547d189f2))))) (q (q (q (q (w 0x1f561f7841c8fa7 0xa2a3ebc17b02d5 0x33435f47d984ca 0x33437947db8d92) (w 0x33437a47dd8e4e 0x36c0a547df8e6a 0x128c1cf47e181b2 0x1f962a585908fc7)) (q (w 0x55a3f3c4fb0709 0x102c21645f38be6 0x13042ca47e98182 0x1fb6260845c8fd7) (w 0x3e40a747ef8866 0x1c2c00647f183a6 0x1a34006470b8d22 0x91c2b347078e0e))) (q (q (w 0xa323fac3cd0fe7 0x72414647f78166 0x1fee16584508ff3 0x4c23fec4fb03f1) (w 0x154c2cb47ff81c2 0x17bc32b85b88b2f 0x61c25e4801800e 0x53a401c44b08a2)) (q (w 0x201625e8181030e 0x201e127825702d5 0x7da404c2410acd 0x195c314480b83ca) (w 0x203e2788442901b 0x204629b83f7072d 0x80a409c4b70895 0x79410748158452)))) (q (q (q (w 0x17062e185c0902f 0x170e1c084f70881 0x20661c082bd0895 0x1f1240dc4d90b19) (w 0x3a409847c584ba 0xe5a40fc481103b 0x158a410c36f0a6e 0x1f41c148238a8a)) (q (w 0x7ea413c3c7104b 0x1294371482981c2 0x20b62ad816a9057 0x1592417c23b0519) (w 0x136c2b24831895a 0x20d61ad841c9067 0x16e62dd85b9000d 0x16ee0fd84fb0705))) (q (q (w 0x158a41bc23b0acd 0x6bc14548398636 0x20f6092816a9077 0x7e2400c80102ad) (w 0x20dc11d883f89ea 0x17be2f78156906f 0x158a420c4f9041d 0x1102421c38309e6)) (q (w 0x18a417d484589e2 0x211e125816a8c53 0xe04424c4f30acd 0x21361f785a09097) (w 0x1132427c1830405 0x13d42c848518972 0x16d42d9800690a7 0x16d61e383828b67)))))) (q (q (q (q (q (w 0x208242ac3c70835 0x1284416482187ee 0x215e20685a0905b 0x83242cc5530b31) (w 0x84a106c21509de 0xb4c228421583ca 0x2176252856290b7 0x7e442fc4f50acd)) (q (w 0x218e038839290c3 0x219635683f70d75 0x1f4433c3c70f05 0x1ebe29c87ae90d3) (w 0x21ae123807d03f1 0x1592436c0710705 0x18da437c4ad048a 0x23a3c8c2fb0f22))) (q (q (w 0x70c1464871809e 0x21d6279839690e7 0x211a049c0930161 0x2dc20d484784a2) (w 0x1144194844c90ef 0x21ee15e838c90f3 0x110a43ec4a309c9 0x22060fd887f89f2)) (q (w 0x1f4441c3d30f05 0x221e27b845c910b 0x7444234889873a 0x9d2445c2a70546) (w 0x94c2bd82a30972 0x75c13a488d8aa6 0x802447c2a30552 0x6042bd851502f6)))) (q (q (q (w 0x224e02c80689123 0xe0a44ac4c10b19 0x133c0b5489787a6 0x68c0be81de9133) (w 0x7fa44dc2a70546 0x211a44ec2a902f6 0x80a44fc2530ec6 0x102c2cd48a180e2)) (q (w 0x2296219845e9147 0x159a308c65d0c21 0x802453c54507a6 0x5760ae81f10216) (w 0x1352454c0e103fd 0x13dc23044d58696 0x23c01082049157 0xd9421748ad8106))) (q (q (w 0x1592458c3e1115f 0xed41c648b3894a 0x22de0cf82a6916b 0x22e6128884704e6) (w 0xa8c15481d704e5 0x74402c81ac9177 0x94442388b904e6 0x22ac1ce41ad9176)) (q (w 0x22e61da87849157 0x7fa45ec52d0ed9 0x49a45fc01f0042 0x130439548c1834a) (w 0x1fae29687ea9187 0x7c43ebc1a10fad 0x82615482030412 0xe423b7c5310edd))))) (q (q (q (q (w 0x13043d148c5810e 0x232614c8892918f 0x232e28185190401 0x146628185190409) (w 0x119a2e0c5c1000d 0x19f2466c4370a82 0x41c10248cf838e 0xb541cb48d18a4e)) (q (w 0x23561da878291a7 0x1392427c84f0409 0x8a445448d78982 0x236621984609153) (w 0x19d246dc05b06a5 0x9cc15348dd838e 0xf7c1c748df818e 0x238e0d1882c91c3))) (q (q (w 0x239612a824d02d5 0xe42473c07d112d 0xb5417348e98046 0x90437548eb873a) (w 0xbec406861291db 0x1294255880d858a 0x15e4288845291df 0x5ac13e859a91e3)) (q (w 0x126c2bd482d905a 0xa8c10182090a2a 0x14242cf420984a6 0x36c460459d8b3a) (w 0xb8615b82e08b3f 0x49a269c49d09a5 0x36c094412781b6 0x12ee24d84ba8253)))) (q (q (q (w 0x42a25ec49b0979 0x364084410b81b2 0x43606c810c8213 0x13523ebc0d90fad) (w 0x124c25a44d5893a 0x47e069811e896b 0x482091c0d30245 0x3540f7412181a6)) (q (w 0xb1615682c483df 0xb7216dc2af05b5 0x34407942dd855e 0xb0e15682c281e7) (w 0x10d2265c4950995 0x34407a4435892e 0x3de06880f681eb 0x1fea3cdc5230f35))) (q (q (w 0x147c42847fb8a4a 0x216e292885a90a3 0x160a460c5291189 0x147c47845838a6a) (w 0x224612b8890918b 0x572402c49b1009 0x30c45d415d82ce 0x23be24988ee9177)) (q (w 0xa820d6c0c30359 0x147c44642a181b2 0x3460688454911b 0x1a22ac5bf000d) (w 0x16f400345b78b6e 0x16f62f58156800f 0x55a2dfc5ed02ad 0x17ec0f741578be2))))))) (q (q (q (q (q (q (w 0x17b62fe81ee8bd7 0x7ba2f8c5ff03dd 0x189417d41ef8c02 0x17f631382fa8bf7) (w 0xbea2ffc62b05f5 0x191421a42fb8c5a 0x189632484348c03 0x10d2313c6430869)) (q (w 0x190421a462b8c8e 0x18b632f8550886b 0x1542320c65b0aa1 0x196430c45518cc2) (w 0x18d632c86348c33 0x17ea2dec6590b79 0x196421a45fb8cb2 0x176632e85d8886b))) (q (q (w 0x16fa2dbc65d0b6d 0x19742fe45bf8cba 0x189e32e86268bfb 0x176a320c65d0c81) (w 0x195c2f245db8cae 0x184e32b86128bcb 0x17aa30ec6570c39 0x195c30045eb8cae)) (q (w 0x177632885dc8c03 0x1a30fc6510c3d 0x19440ab40078ca2 0x171e31e85c682af) (w 0x188230ac63d0c29 0x18f431946218c7a 0x18ee31e863a8c67 0x17fa22ac63d08a9)))) (q (q (q (w 0x183430545ff8c7a 0x178630685e08c17 0x17a22eac60d0ba9 0x18342e445e98c1a) (w 0x174630685d08b93 0x17e22e6c60d0b99 0x18340f745f98c1a 0x183638d800c83df)) (q (w 0x32182c3050019 0xad400642b98572 0xaae155800c856b 0x3215bc2b70019) (w 0xbfc00642bb8576 0xc2e185800c85ff 0x3231ec6a90019 0x1bc400646438e26))) (q (q (w 0x191e38f800c8c8b 0x32324c7230019 0x1c5400646518db6 0x1966387800c8caf) (w 0x3232dc6c30019 0x1a2c187400d8cda 0x2e005830e8cbb 0x1832187c69b0cb9)) (q (w 0x1a24155460d8d36 0xaee06f82ba8557 0x18aa312c0d70c49 0x35c21a462b81ae) (w 0x189e06b8626886b 0x18f206bc0d70c01 0x1a5432146018cfe 0x190e34386448c7b))))) (q (q (q (q (w 0x1922322c69d0c8d 0x1a1432846478d3e 0x194634b86568c93 0x196a32bc6930cb1) (w 0x198c00646598d02 0x196e2918890801b 0x223232ec2ad11dd 0x3a4440465f8b4a)) (q (w 0x15ac25184528cc3 0xe441da85170cc7 0x111a336c525071a 0x1f440fb468981d2) (w 0xb3415c468b81d2 0x14841ef838f071a 0x7a40f388008d53 0x1b6e11c828c8d87))) (q (q (w 0x12ec378c18b0af9 0xe3419485130e1f 0xf7c1ca8521071e 0x1c4e0f281f8872b) (w 0xdb438ac2bd0721 0x1c7e04286008e37 0x124c0b9831b0f8d 0x1b32391c443088a)) (q (w 0x72414547d18982 0x223607e82049103 0x1d5a448c47f0d95 0x11fc37148ef88fe) (w 0x23ce23f875491e3 0xe32387c70f0af1 0xca438748f5856a 0x14843c085530716)))) (q (q (q (w 0x5f447148f787be 0x3a40fb48e38b3a 0x23ee15e839291f3 0x23f645984f511f1) (w 0x80247fc2290519 0x5740f889018056 0x196c0d0816b02bb 0x240e10482a90546)) (q (w 0x158a482c60f0585 0x107a483c44309e2 0x61c25d490986b2 0x7e2486c32d1217) (w 0x6043e947e78fce 0x20023e9c39f0afa 0x166a487c1130232 0x148c48149118aa6))) (q (q (w 0x61c085490384a6 0x145410082030056 0x80a085c39f0afa 0x5aa0aec1f102ba) (w 0xa7a489c1d703a2 0x45c22f491584ba 0x1f9248bc4330982 0xd6417d47e587e6)) (q (w 0x45c452491986ae 0x107c3dc84e89237 0x24760e2828c8f73 0x247e249849509c9) (w 0x19a437486851225 0x248e1e3841e9243 0x192e2ff864b0969 0x13f2492c1ed0421)))))) (q (q (q (q (q (w 0xedc1c049278876 0x24ae1f9841a9253 0x1c8422084a30f55 0x24b615682b30e22) (w 0x12ea497c27b0dd9 0x24ce2bd8931865a 0x242249ac05b00cd 0xeec49549098786)) (q (w 0xcae19580529257 0x118249bc23d0519 0x24ee2198939822e 0x245a49ec27b0b39) (w 0xf8c3d449178a72 0x25060058642927f 0x84a4a1c4f5041d 0x2c3234945822a))) (q (q (w 0x169448849478ece 0x252e1da83829293 0xa924a6c4a309c5 0x1254271494f84f6) (w 0x129422049518926 0xab415987110e3a 0x12642b287608e3b 0x151445949538926)) (q (w 0x12941e2890692ab 0x25661e6890692af 0x86413781570c0d 0x2576038838e92b7) (w 0x107a4afc4990ac5 0x7ac27e496189c2 0x25962a4856692c7 0x14a43c34967846a)))) (q (q (q (w 0x64c0ca858e8f0f 0xac4156838092d3 0x25b62d287aa92d7 0x25be24c84950b1d) (w 0x25a24b8c2730549 0x250e0c981911286 0x185a4b9c019088d 0xab400c82c30b82)) (q (w 0x25de24b844292eb 0x36c24e81a7100d 0x64c0c8820c92f3 0x25f60c9820e92f7) (w 0x13f24afc49312bd 0x5c42b5497f8866 0x12c415f85c282e3 0x259611789649303))) (q (q (w 0x12c418988450ac5 0x261621984429307 0x261e19d833f08b9 0x25c24c4c3130585) (w 0x1a7c3b3867d0186 0x262e12e820e92e3 0x11024c6c22304dd 0x3ac4b9498f8866)) (q (w 0x81c28a857c92e7 0x126424a858c9323 0x9842a687c29327 0x1bf43ca87648f87) (w 0xdfc4ba49958ec2 0x266618f8440932f 0x23624c8c5231321 0x8b414448d98a5e))))) (q (q (q (q (w 0x267625185789337 0xfe420e83390b19 0x25de2498976933f 0xad2422c8450ac9) (w 0xdf427e49a1805e 0x269600b81329347 0x5c24d3c00b0c79 0x14bc452417182e6)) (q (w 0x94c34e889e9353 0x268606c89a0913f 0x25024d5c051014d 0x90414649418dfe) (w 0x111e0708446935b 0x170e18983170b85 0x26be24984970881 0x29a4d8c54d0b1d))) (q (q (w 0xc9c1f449b38122 0xc5c3b849b58722 0x187431449b78626 0x200611f88009373) (w 0x159a4ddc3c50835 0x3ac22249bd8a8e 0x6c40dd85f2937f 0x270e299891a9383)) (q (w 0x271639e800b0e15 0x181c13849c7881e 0x272628885a084e3 0x164a4e5c3710701) (w 0x1eba275c59509d6 0xa922c9c21109ea 0xcf423045958186 0x14f421984771236)))) (q (q (q (w 0xc1c1f4491b822e 0x27361e6841a860f 0x24e2494c3711251 0x129427449398a7a) (w 0x222c0d48846939f 0x6a606188bb035a 0x6b606e80d90401 0x164a4e8c5150409)) (q (w 0x151c2b145938a72 0x164e132859293a7 0x11ac23281a7024d 0x2406480820293ab) (w 0x19a4ebc1170261 0xe2410349d980b2 0x34c06a821293b7 0x3564c3841c81a7))) (q (q (w 0x83a4c3c03705b5 0x277629e82630236 0x11724efc11d0425 0x3544f0c339066a) (w 0x1a400e806681ab 0x279611d856493c7 0xc061f6830107cd 0x19c034801d00a5)) (q (w 0xf9e05c8854803b 0x1aa1f6c2650511 0x10b2035c04b00a6 0x231a4f3c40906be) (w 0xcbc02948c78a6a 0x18c034817f004a 0xcbe041808e804b 0x94444e49e9808a)))))))) (q (q (q (q (q (q (q (w 0x82244ec5a704ea 0x27ae2d482098a46 0xe3246ac8d50b01 0x129442249ed87be) (w 0x11fc35849ef8476 0x27ce2d2885893e3 0x13a24fac03f011d 0xd6c20f49f786b6)) (q (w 0x27ee28c845093f3 0xb124fec5310735 0x1e0a4ffc5b30c1e 0x2cc20d4a0180e2) (w 0x281623c88d69407 0xcf4264854d0f8d 0x281e1cb84eb0b22 0x80a504c54d0b21))) (q (q (w 0x8a43c24a0b8a52 0x6bc2724a0d879a 0x2846263858c941f 0x18a244ac5351129) (w 0x244c14f4a138bb6 0xb2c1c54a158186 0x10cc2398442942f 0x8fc0b8828c9433)) (q (w 0x1ece2a287b282e3 0xe961d183a50705 0x1c76388847f0e39 0x84250dc3d30701) (w 0x23f250ec1e50a66 0x26840ff4a1f8476 0x20ce419858e9343 0x1c4a510c1e509f9)))) (q (q (q (w 0x8e40fc4a23848e 0x109a513c1e5144b 0x109a514c36b018a 0xabc1ce4a2b86d6) (w 0xb7c2324a2d8562 0x28c62a084cd145f 0x292516c5331459 0x3fc0ff40818102)) (q (w 0xac41578810814b 0x1b6651686d89467 0x258a516c0b90511 0x1b643844a35843a) (w 0x28e61aa8426946f 0x167209cc13908cd 0x1f45124a3b880e 0x23a51fc1e5147b))) (q (q (w 0xb2c1c84a418042 0x61c0844a438a4a 0x291e165866c948b 0x23a524c0bf011d) (w 0xe4a525c0bf008a 0x121c4ea44498892 0x2936205859c93ab 0x15ea527c40f0b39)) (q (w 0x294628f855304aa 0x2942529c25d0421 0x91c0fc4a518972 0x238629088e094ab) (w 0xc9e1c783270721 0x1eba4dac9b5071d 0xed42134a578a8a 0xf741c64a5986aa))))) (q (q (q (q (w 0x157e2af844094b7 0x295a52ec2cb0895 0x1c43364a5f87ee 0x29860fb81f901c2) (w 0xe3428d85730405 0x24fa531c0871182 0x14cc3bd493f8a42 0x2996139829e8ef7)) (q (w 0x724533c0b50515 0x16a4066842894d3 0x29b60388a2694d7 0x26b605a81c91359) (w 0x109a537c2410e25 0x13043d94a7186ca 0x29d607f820494e7 0x21c53bc2cb0719))) (q (q (w 0x29ee060842e94f3 0xa3253ec04f05dd 0x63425e4a7f816a 0x2a0e21b84509503) (w 0x1f22542c409084d 0x99414347c98b52 0x100c2ac83b2950f 0xd141a3859c9513)) (q (w 0xe2c28985789517 0x2a362908321064a 0x10b2547c0711445 0x8fc4184a91819a) (w 0x79413282109063 0x2a560e284e69527 0x113a54bc23b03ed 0x2e436d4a9981c2)))) (q (q (q (w 0x1f6605c87d89537 0xe0254ec2df05d9 0x146c3c74a9f878a 0x2a8e05d88809543) (w 0x145c2288a450895 0x8e42b54a458a0a 0x20a60388828954b 0x714553c239050d)) (q (w 0x2aae25184e89553 0x10aa556c25d050d 0x2ac61f78aaf86aa 0x2ace1ef85210715) (w 0x2ad61ef85a30f01 0x2ade04385290409 0xa1a55cc5270409 0x88c1444abb8446))) (q (q (w 0x2afe11d8288957b 0x84a020c04105cd 0x2c3834ac18efa 0x20c3834ac38e5e) (w 0x3fc0f88200958b 0x1ed60e687b4958f 0xb82564c36f0739 0x1192565c2e50696)) (q (w 0xe8c17d4acd8a82 0x9ac3e34acf863e 0xbc0844ad184d2 0x236e1b088da95a7) (w 0x2b5603b807f0b81 0x5aa56bc3c51095 0x15f42bc818b044a 0x5c2e08ace95b3)))))) (q (q (q (q (q (w 0x7dc2b381f90aca 0x1b0e36181f895b7 0x159a3fac5450fe9 0xf743d44add848a) (w 0x176c4a280f48f53 0x2b7e2f985ef08aa 0x134a570c1770ad5 0x7da0d5c1ab06a2)) (q (w 0xe721a8c24515c2 0xb72570c213006e 0xb541cc4ae3866a 0x14a4044888c95cb) (w 0x273605c89cc95cf 0x14c42d083ef0735 0x1e9e3d3839a95d3 0x34a575c51b0409))) (q (q (w 0x34e341868f0a7e 0x1a0e1f084bb0af5 0xa8a081c10310a1 0x2584146468f817e) (w 0x128c114858092c3 0x107c274828d076a 0x7241ad80bb15db 0x2bc605b883495df)) (q (w 0x2bce25f83ef0b39 0x166a57ac3c50f05 0x21c4384af78a82 0x299605f8a6495f3) (w 0x92e293824b158d 0xe4a57dc4bf09c5 0x2b2a57ec5250596 0x8e40fb4aff86aa)))) (q (q (q (w 0x1f8e11487e29603 0x10a243dc07110f5 0x224a581c0c10816 0xd142174893839e) (w 0xcd42798810960b 0xb54175499f933e 0x2c2606482a8960f 0x2362585c043011d)) (q (w 0x14cc10948d988ea 0x2c3e03e87a4961b 0x35a315c2b30c55 0xacc31240d78566) (w 0x10d615984348c4b 0x2a02159c2b30c4d 0x169452846278662 0x2a060438ac494a3))) (q (q (w 0x285a4d4c4751351 0xc8c5464ac58a4a 0x1f2629187c8951b 0x2b1a567c493159d) (w 0x11ec48b4ac78a4e 0x1fbe23987ee922f 0x23da150c5a50541 0x21c47a48f78b46)) (q (w 0x192e249864a9623 0x42a4a1c5391285 0x14a4531410b8a46 0x222629d888894c7) (w 0x2b82564c5311591 0xbf41834ae18a7e 0x2b0629f8ac0860f 0x11b23d3c5370f4d))))) (q (q (q (q (w 0x270a234c4690a16 0x14d43f7446d88ee 0x26061e789808fdf 0x260a2e1c3150b85) (w 0xf3c4db4983862a 0x270e07487a4936f 0xede1db83c305f5 0x2c4e21980e90889)) (q (w 0xe7c4c885130891 0x11d458944498afa 0x45c29e82149627 0x2c5e31284fc962b) (w 0x27fa58cc0f103f5 0x168c2cb49ff81a6 0x2c7608b82129637 0x1aba420c84108bd))) (q (q (w 0x2c7e370874508da 0x2bde2a985a515ed 0x10024d3c753134d 0x1102590c5fd0c6e) (w 0xef41c04b23894e 0x34c2e089ff05f6 0x2c9e0f68212964b 0xf3e1e788390701)) (q (w 0xe042b380191001 0x3da400c0d30706 0x175c07b483982de 0x27d604189f49653) (w 0x107a595c0cd011d 0x146c3c34b2d816e 0xe4a598cae7165f 0xbfc18582b507d2)))) (q (q (q (w 0x2cd626784689667 0x2cde29885330dbd 0x168259cc4a51431 0x203c4594b3b899e) (w 0xa5c09f808e901f 0x2cf6027814c827f 0x2cca09fc087027e 0x81412980dd0a36)) (q (w 0x2cc4043852903fe 0x21c09d8a489667 0xad41c8413b9666 0x21c29482030a36) (w 0x2cfe59980d91662 0x2cfc09f81431491 0x4ee0438b330276 0x226209fc8490735))) (q (q (w 0x50e2a0846f093a 0x226633c800b0019 0x139a582cb050851 0x2842599c1910332) (w 0x228a59fc4f309da 0x5cc3254b4184f6 0x1f1a5a1c4e309ce 0x1114221831b0952)) (q (w 0xb340204b4581a6 0x152c1fd858c8083 0x2d263bd858e968f 0x109a5a5c62305b9) (w 0xff43e3494b9296 0x106a5a6c0d307f6 0x243a5a7c41d062a 0x34c391490f81a6))))))) (q (q (q (q (q (q (w 0x16ce06985b28e47 0x16da003c0d3000d 0x34c2e045b781a6 0x16e606985b88b83) (w 0x17ca22ac0d308a9 0x34c2fa45f381a6 0x17be06985ee8beb 0x16fa2dec0d30b79)) (q (w 0x34c0ab45bf81a6 0x1f1e06987c682af 0x265a4e0c0d31381 0x34c4ba499781a6) (w 0x256e069895a92eb 0x2b42503c0d3140d 0x34c3614ad181a6 0x2b6e0698ada8d87))) (q (q (w 0x2b7a56ac0d315a9 0x13bc42940d381a6 0x214e25384e889df 0x1ab256fc4550be5) (w 0x17125a8c73701d2 0x11542ef45c58b66 0x179408f4b5381ea 0x2c32b4b558bde)) (q (w 0x170417d4b578e92 0xa3412f89c096b3 0x7d44244b5b8512 0x117a5aec3c5070e) (w 0x7ea5afc21309f2 0x12c43e34b6181d2 0x159c2b585490a8e 0x20f606d883c96c7)))) (q (q (q (w 0x5c5a94b6588d2 0xa925a9c1f703f2 0x113a5b3c18b0302 0x7e436a4b69820a) (w 0x2dae2b384f50a8a 0x131c2c6833709c5 0x5640b1825896db 0x9c60ab827096df)) (q (w 0x18a25b8c0ef03ed 0x1f925b9c3f507e2 0x1f44304b758a6e 0x2141c64b7787a6) (w 0xe7c3b14b79859a 0x2dee24d83b5078a 0x149452ec48714b9 0x1ba25bec49f0936))) (q (q (w 0x97439e85310efe 0x11fc5be875296ff 0x2e0e24286b69703 0x23025c2c4890899) (w 0x80c4d08b878a36 0x4e24d0c529010e 0x4e624f849d0282 0x220a5c4c13d024d)) (q (w 0x187416e4b8b80e2 0x22fc1974b8d8c52 0xa4c5bf86d10c1a 0x143c480428f851e) (w 0x148c2bd429389fe 0x2dfe24d84a1065f 0x2e3e0438b8b0e5d 0x4d25c8c117041d))))) (q (q (q (q (w 0x7945c84b93822e 0x20925cac52f1723 0x1c452a482586de 0xb2c292844a94ab) (w 0x248a5cbc49f0936 0xc245ab8b99816e 0x2e6e397830d0606 0x1ba25cec9d70dd1)) (q (w 0x2d741c04b9f822e 0x7d42b34b5d878a 0x20341b885470706 0x10641ac835716ba) (w 0x16ac1e285a107de 0xe942fe4b5d96ae 0x2c941ae80770c62 0x12ac19b803509ee))) (q (q (w 0x139c231845f0b1a 0x1d9c26088d70a8a 0x12845ae84110b4e 0xc341848303093a) (w 0x14bc3b187190922 0x1cbc098813501ce 0x149428f8b9f0da2 0xa3c0d784ff0a4e)) (q (w 0x77c02f86b708f6 0x2d760b2815f0ea6 0xc2418187cf1389 0x7fc3684ba1861a) (w 0x1cbc5d0807100fa 0x38422982bd0596 0x11ec24f849b0262 0x6bc5ae8b9f0d6e)))) (q (q (q (w 0x2d7614c86b70ea6 0x1e1411480c30545 0xfbc3b7873c973f 0xf145cf87670b3a) (w 0x15e25cfc72f093a 0x2e7c3b1851f07ca 0xc3418184a10822 0x12745264b9f8936)) (q (w 0x1f43c189c49743 0x94c2bc86d1076a 0xc2418184a10a3e 0xfaa5d1c49b061a) (w 0x16321f5c30d0606 0x13042a284e71562 0x1d8c1f58ba10ece 0x1d2406782a31746))) (q (q (w 0x1cbc297847b173e 0x57c0ef828f035e 0x2d7435b875302ca 0x2d7616584529563) (w 0x2e7e292849f0936 0x2e7c070847b1739 0x1adc3a981af1562 0x2e7e25687c69563)) (q (w 0x2e8e05f89e90c19 0x1145d2c0851655 0x1b440748b9c974f 0x2ac423b81af1746) (w 0x169c5264ab18d6e 0x1294274835b0e92 0x1c44384b9d893a 0x2ea61ef872e9747)))))) (q (q (q (q (q (w 0xa5c5d5cba30e25 0x13fc2bd86e90452 0x2ac424d85a513e6 0x2eb6250849d051e) (w 0x6bc5d68b9d0ec5 0xc3418481d91132 0xa3c23c8ab10606 0x2ebe25289f6973b)) (q (w 0x6bc2d389f716ad 0xc3418481d91132 0x2ac425284790606 0x4ec1ad8b9a9763) (w 0xc34184830316ae 0x22645d8859d0816 0xc0c186830903b2 0x1b4424e828f1562))) (q (q (w 0x16945bf4b9b973a 0x2ec60b28763113e 0x2e6e5ce86d11736 0x1dbc397848d172d) (w 0x16741f7873d173b 0x1d4a5d9c49d0ea6 0x8cc0fb4bb5973a 0x3c14980f50da2)) (q (w 0x1f1c2ed81eb0c1a 0xfbc1f88b730b42 0x12b426284c3176a 0x1244274879d0956) (w 0x128424e812b0e32 0x2ecc2d38b5706b6 0xc0c18683091132 0x2ecc14c873d0dd2)))) (q (q (q (w 0x11e455881d9035e 0x1b42149cb9b051e 0xa4c3b18bb1175a 0x2d5c1ad879c8527) (w 0x15d42174b9b8b52 0xd6c3a480cd0546 0x1ba22bac79d06aa 0x1b4443880710e26)) (q (w 0x15ec1148297113e 0x59425081af0aea 0x76444c828f0936 0x1304181830d0612) (w 0xa4c3b38ab10ec6 0x76444c81af1736 0x1304181830d0612 0x1d8c55882930ece))) (q (q (w 0x31c1f5842a851f 0x1d4c3a4848d172e 0xfbc252835506b6 0x130444a88d70f3a) (w 0x1d9c23c85450aba 0xc240ec88990526 0x6bc5588303061a 0xb430643eb851e)) (q (w 0x1234027887105de 0x1e7425283550ea6 0x11e43b384c111ae 0xa3c1498ab1035e) (w 0x1662016c3eb053a 0x17045a5428f8a82 0x112c27f81388527 0xfae24f849b089e))))) (q (q (q (q (w 0xa7414b8b7b16ad 0xe04038808f019a 0x13c1f582bd070a 0xb43ad8b7d0e5e) (w 0xa5e1818309061a 0x1d8c0b2889f16fd 0x1d4c27f844c853b 0x43c07080e908ce)) (q (w 0x126c24e8135026e 0x2b4c22543eb893e 0x127c24d815f089a 0xa5c1b7873c8aeb) (w 0x1d4c35b82978e5e 0x1d6c23f84851702 0x2df414b4ab1805a 0x21c214bc02d0eb6))) (q (q (w 0x4340158ad3817e 0x13c0f9815f0296 0x2d2e10a86e8821b 0x1cf4298810d021e) (w 0x594093410d852e 0x2dee01c808e852f 0x1ba44d389c300e2 0xa5c23384ff0aea)) (q (w 0x1adc0ef80c907d6 0x57c0d78ab1021a 0xc241818165093a 0xb43ad849f061a) (w 0x1dc397410d83e6 0xc262438752852f 0x23a1f5c75b103e 0xe409787a500e2)))) (q (q (q (w 0x57c0ef80c907d6 0x6bc016810d02ca 0x162427e412f8d6e 0x4dc074830883bf) (w 0xb43ad81af025e 0x1ba408686b708e2 0xc262a089f2825f 0x1d6c086848b025d)) (q (w 0x20c306410d805a 0xada1f5c871025f 0x15d605f869b13d2 0x15d62ba810d0da1) (w 0x2ac62378b8908c9 0x1d6c24f8165093a 0x1e3a5c0c575005a 0x227c2a28567076a))) (q (q (w 0x150410187670452 0x21c5c0850d0a1e 0x59408686d10a52 0x227a5c0c02d0eb6) (w 0x1d8a453c229114e 0xe0c44183b50b02 0xdbc453820300e2 0x143c2a087670e7a)) (q (w 0x126c0b284a109fe 0x148c1f28580914f 0x12843b1829d0b52 0xc0e24d830d0606) (w 0x43436888a71561 0x1d6c24f8165093a 0x2e043978575005a 0x57c24581dc805b))))))))) (q (q (q (q (q (q (q (q (w 0xa1a086c02d02ca 0x9043b1430d8482 0xb40af81dc8aeb 0xf4431448a782ca) (w 0x1bfa1dfc5b9077e 0x20ec37f4ab18172 0x14842bc483b805a 0x11325c0c49b0942)) (q (w 0x5a40b287530f5a 0xa2a3d6c49f0936 0x1f643744b898172 0x1bfc3a481af0ece) (w 0x13bc1074b97805a 0x2e6e12e8b8889df 0x1d245cb85410b42 0x1bfc0d7849d0942))) (q (q (w 0x9741864b97805a 0x2c6c2d08763175b 0x6bc24e84a10a82 0x2e5e5cb802d0dfe) (w 0x1d9c5d9c2650419 0xb437f810f172e 0xa2c05983ea972f 0x119c2a0876704ca)) (q (w 0x6bc24f849d172e 0xfae01686ff114e 0xb437f81af154d 0x1d9c2a085a0972f) (w 0x1274250825d04ca 0xfac5cb86d0976b 0xfae01686ff176a 0x1b440ff8083056d)))) (q (q (q (w 0x127409c846f0472 0x8a409e849f0d36 0x6bc45383eb050e 0x4e601686ff176a) (w 0x143c10082390da1 0x8a409c814109fe 0x229c0d783eb050e 0x4e601686ff176a)) (q (w 0x1ba21f5c2390fcd 0x9943e641398272 0x164a3e6c5410ece 0xb437f813907de) (w 0x1d9c13284ee8fcf 0x50c3f38766976f 0x127c0b4869b02be 0x14ac5db47e78dd2))) (q (q (w 0x43c09e8465159a 0x127c24e86e90fce 0xfbc453802d0dfe 0xfbc560413d8272) (w 0x1ba409c810f0e7a 0x11943e6846688cb 0x43439e86e90a7e 0x4e41f7813d05aa)) (q (w 0xb437f849f093a 0x4e611b8b70821b 0x5e44f089dd0f8d 0x13d4278854b062e) (w 0x160c46b84e71362 0x1c6424884790982 0x4343ad852f035e 0x2a1c01686ff04ca))))) (q (q (q (q (w 0x1ba401686ff035e 0x1cbc46a8762827b 0x80c03880870482 0x1196114849b0942) (w 0x2ce2295c02d0dfe 0x1d6c027814b01c2 0x152e27f87ad021a 0x2d122c1cae70c19)) (q (w 0x52c3a480e107e2 0xb5c2ce804f0b46 0x1d8c3b78ac907de 0x1c64248849d0a96) (w 0x1cbc131825f0866 0x1d6c23a825d0b06 0x1bfc37487ad021a 0x1d9c39e850f005a))) (q (q (w 0xa1a2a5c4ff027a 0x143c0d7854b08ca 0xb437f84ff0e7a 0x100420a8b6288cb) (w 0x13f416b83a70c5a 0x16e41bb839d0736 0x14bc38c8213023a 0x18dc0ab85ef0866)) (q (w 0x3bc07884910b7e 0xa1c14681f704be 0x1d6c0f289dd035e 0x152e01686ff021a) (w 0x160e01686ff0472 0x1d4c22680e11601 0x119436881e50b06 0x13fc09e873d0dd2)))) (q (q (q (w 0xb437f849f0936 0x7dc0f286e888cb 0x2ddc3b147cd81c2 0x1134292851f0e5e) (w 0x127c24d82390f9a 0x1bfa3e6c02d0dfe 0x1ba23f3c02d0472 0x229e01686ff04ca)) (q (w 0x1d9c46ac40b0b41 0x1274250825d114e 0xb437f81af154e 0x1f9c2a586e891af) (w 0x1d4c39e8b97114e 0x3f4306454b8f9a 0x1f9e05c828c8f9b 0x1d2401686ff035e))) (q (q (w 0x127425085a10816 0x1bfc0d78aad08ca 0x2a1c37448a7805a 0x1bfc0d788a70ece) (w 0x149c3d648a7805a 0x148c2ba47ad8ea6 0x15d6368802d0dfe 0x1d22553c0e10295)) (q (w 0x16841f7840b083a 0x97413282850ece 0x842566c49d0942 0x14bc374852b03c6) (w 0x229c2ba810d0eb6 0x2ce62a586d10e7a 0xfbc16a8375072d 0x27842d082e90bfe)))))) (q (q (q (q (q (w 0x2b342f9876706aa 0x2ce412e825f04ca 0x110c15e831b02f2 0x12742508aa7088a) (w 0x277421987190922 0x15d4374852b03c6 0x14bc3d68475114e 0x152c368810d0eb6)) (q (w 0x1cf401686ff08ca 0x119445f860c88cb 0x152c36888a70452 0x5d40bc844288cb) (w 0x152e20984e88a57 0x52a2bac02b0c19 0x802453c04301fa 0x2a9e0b4815f04b6))) (q (q (w 0x22aa2e2c5c50079 0x2c9c2e288ab85b2 0x14bc02f87190e7a 0x2b36009810d0eb6) (w 0x57c016846503b9 0x2b34098446582ca 0x6bc37481171726 0x1d6c0b2815f03b6)) (q (w 0x11c4016812b021a 0x6bc5cd41db88ca 0x1f9a566c02d0dfe 0x160c36882010452) (w 0x13fc287873d0dd2 0x12343a98acd0b32 0x16140d7849d0942 0x11940ed86b70282)))) (q (q (q (w 0x106a0edc02d0dfe 0x8041da850f109a 0xa3429182290b02 0x9742d886db0da2) (w 0x7740a08ab11076 0x12840af841103b6 0x6bc24d8165093a 0x506232802d0dfe)) (q (w 0x158a0edc5db0bdd 0x26242c1c547077a 0xd7431886110bfa 0x13a400d831313c2) (w 0x1c6424884430882 0x4343ad8433035e 0x11c42468753094a 0x17c086875b0a5e))) (q (q (w 0x97446a405f8ec6 0x78402f81dc8c23 0xb40b2815f0b46 0x17e0a0874908ca) (w 0x78624e825d1499 0x1bfc0f081af0619 0x5043a4805f005a 0x13fc46b86d088cb)) (q (w 0xa1c114857b16fe 0x7840d7849b0942 0x1d2402f802d0dfe 0xb623287630282) (w 0xb6016813d0ecd 0x195202fc1171765 0x434094413d8bea 0x23a016c02d02ca))))) (q (q (q (q (w 0x13143e3410d8166 0x11962a285648283 0x7f232ac1970f8d 0xfdc20c47e781c2) (w 0x146c2b9878e9077 0x129c3e3484d83fe 0xaf445a48d58952 0x2ac6070845291af)) (q (w 0x7e2566c02b0211 0x1eb435b4b398452 0x2dc60f381f68f5b 0x4da5bfc1eb041d) (w 0x11125cbc0e50376 0x23625cdc0eb0582 0x26c25d9c11905b2 0x10fc0984bb784c2))) (q (q (w 0x17bc08a85b89773 0x2ef60e282869777 0x2e862d3827b1741 0x158a5dfc1170eb5) (w 0x15925e0c5470746 0x7825e1c5490466 0xf7c5c041e18b46 0xed4114839e9703)) (q (w 0xa1a5e2c38303f2 0xc0a5e3c23f0382 0xf2c20f4303913e 0x12445904bc986b2) (w 0x16fc2f14bcb8e32 0x2f3e18a84e8979b 0x1d6c19d833f1111 0x2f2e1f78bb51796)))) (q (q (q (w 0x12ac2b1831509c5 0x2f365e6812097a3 0x2f4e13382610be5 0xa763b185a90539) (w 0x27c2c087831751 0xa2c14382290136 0x22325d4c49b0942 0x844097860d03c6)) (q (w 0x148c5d481c50d6e 0x14b414e86ff0ec6 0xa7437f86e904ca 0x2f3c2b1429d8e7a) (w 0xa1c1178b4d0956 0x132441887190922 0x223629685450b1e 0x136c2b183b50851))) (q (q (w 0x15742c285ad111a 0x14b42a2858f0dfe 0x4c2dc44db87de 0xf3e1b783ce911b) (w 0x99452b80c109b5 0x1cf414e86ff0dd2 0x2b445a68a1089b7 0x15941e084ab095a)) (q (w 0x9ac14f82290ace 0x1c64248825d04d2 0x3342a2852d005a 0x2d1445488b29423) (w 0x23443a987190922 0x78c27c81eb0332 0x2e3c108820d0c1a 0x22f42c7833f07f6))))))) (q (q (q (q (q (q (w 0x136c37485451422 0xa7639e829d0a5a 0x1b4437f8a930dd1 0x136e2968749053a) (w 0xa22508c0230719 0xdbc5e24ba9813a 0x1cf45e2c1e50936 0x2e0439786e900fa)) (q (w 0x2f3e14e86d10b52 0x34431582691721 0x1dc27e8ae108aa 0x14b438c849106de) (w 0x2f56074801703ca 0x1d4c5ea8a770e5d 0x1c41da854501d2 0x23c021860c97ab))) (q (q (w 0x1c40bb8bd50d6e 0x159c389856503ee 0x1d8c0f28545019a 0x1ba414e86d1179e) (w 0x1b445e78763048e 0x1d2426d873d053a 0xdac5348678853b 0x1bfc2d181e10fd2)) (q (w 0x8342378bbe83c3 0x12842d0825d0b3e 0x136e35b849f093a 0x20041e783bd1795) (w 0x84c12f826309ea 0x45c16c8b27041a 0xb5426d85410eb6 0xdbc3b78ac907de)))) (q (q (q (w 0xa743b387190922 0x15aa26dc6b70a62 0x12941da859f8482 0x2df41718753071a) (w 0x127c24e846f08ce 0x45c308820c8cf3 0x127425086790eb6 0x84c120885e8c23)) (q (w 0xe3c3ad83b5022e 0x49c308850d0a82 0x1adc26d872f0a52 0x7843b18b8f02ca) (w 0x1d9c37485310dfe 0x3044388749053a 0x1d240f08763171e 0x1f2a093c29d0ece))) (q (q (w 0xb409381e18b4e 0x49e14e87670e92 0x2e04397807d1789 0x296427444db8b46) (w 0x18460bb835102de 0x136c3b1823b16ed 0x49c36886ff0dd2 0x19e63a4829d0ece)) (q (w 0x13fc286871513dd 0x97c13185a101a6 0x1284308877f04ba 0x1c438c8491093a) (w 0x1c4c0fb80170182 0x136c3b1840b0476 0x1cbc03981e50a62 0x1d8c11d87130cf2))))) (q (q (q (q (w 0x1d2437f86e909b6 0x49c368829d0ece 0xa743b387491742 0x12143d641278e7a) (w 0xa76093847108fe 0x49a26dc485024d 0x1dfc368461188f2 0x1ba4132852d053a)) (q (w 0x21c42ba814e8cf3 0x49c238802d009e 0x136c35b8749019a 0x136c33c86fe89b7) (w 0x102c5da88168aeb 0x1bfc14e86d10e92 0x43c374853309b6 0x15d43b3854108ce))) (q (q (w 0x1274308875b093e 0xcba093c12708e2 0x295c54387630452 0x16bc374849b0942) (w 0x1d9c2088281038a 0x26e4571429d824e 0xd641ab81151022 0x13bc3b987eb16ea)) (q (w 0xa7c1da825d0832 0x128429182530b02 0xb438c849b0922 0x49c29880bf07ee) (w 0x16ac50682a8865f 0x49c208802d0ec6 0x1ba405f832f0ece 0x1d9c1fb829d0dfe)))) (q (q (q (w 0x283448a429d824e 0xcbe093802d117a 0x1ba214ec29d0d6d 0x49c3b383f70b26) (w 0xcbc05989ba89b7 0x1cbc181812707ee 0xa7426d86ff0276 0x49c3b3841102ca)) (q (w 0xa7605c812682cb 0x130444a84f108bd 0x34c5be82968607 0x5c07480e30ea6) (w 0x1c64248871303ee 0x2c9a14bc1e50a62 0x38c3ad80d3022e 0x7dc14b801701d2))) (q (q (w 0x14c438c84910e26 0x3c56f429783ca 0x1834121811506ee 0x1c6424882130736) (w 0x79409383f70a62 0x9ac13481650da2 0x9a414b432f8ece 0x1b443b3832f04d6)) (q (w 0x3a45a2429782ca 0x1c6424884870ea6 0x15d604e8712865f 0xb5419e832f08d1) (w 0x2044278854d0eb6 0x16445c8810f0222 0x205c3b984eb16ea 0x14c424e86e9052e)))))) (q (q (q (q (q (w 0x1b44093876707ee 0x2eaa14bc6b702ca 0xcbe016829f0452 0x43c3ad848b0299) (w 0xcbc12e88170fd6 0x2fc0278767005a 0x1d9c1fb85310dd2 0xa5c0b286d1024e)) (q (w 0x49a0b2c4db0dfe 0xa5e35b81c51536 0x1f1c3ad817513ad 0x106c1f783f1176a) (w 0x16043dc83b506ae 0xa741468bc90452 0x1244250825f04c6 0x49c37487190936))) (q (q (w 0x2e240e286d10a46 0x107a197c127038a 0xd541da849b8172 0x8a405d8b5a89b7) (w 0x4c10384550b8a 0x2e4c593813101c2 0x13fc28781171156 0x128414785990eb6)) (q (w 0x14c438c8491093a 0x2eb409386e902ca 0x2e3c20885b1038a 0x164e09386ff0ec6) (w 0x57c0878ae50285 0x50e24f81690d36 0x1f1a0afc04b00d1 0x107420d83570776)))) (q (q (q (w 0x49c5e487190922 0xfd41f887c682d3 0x64c0e0825f02d2 0x1c64248828d0512) (w 0x5a609386e91792 0x8a409787cd03fd 0xcbc35b829d02d2 0x1f34553412f8da2)) (q (w 0x9742cc84ff0a1e 0x59424e84a10512 0x1adc14e82410dfe 0x4bc3b185930b62) (w 0x49c37f86d10822 0x8a4298813e825f 0xb413d829f079a 0x5940978bb1017e))) (q (q (w 0x139a09fc1270da2 0x2ccc0da820f0336 0x4fc1fa84170f8e 0x259c37487190922) (w 0x13d42b584ad0956 0x14c41e685670a8e 0x9ec14f8229024e 0x4bc5d880bf005a)) (q (w 0x1d6a09fc6d102ca 0x1f1c2a0811108be 0xfbc1fa84d90b42 0x151c09f841b083e) (w 0x159c25584ad09e2 0x8a41e6856b12ce 0x128413d80bf053e 0xb438c8491093a))))) (q (q (q (q (w 0x4bc5d885310dd2 0x4fe09386d102ca 0x5a608b81430eb5 0xe6c2a383f50cb9) (w 0xa7c11485670ad6 0x14c4016827b017e 0x1cbc1e2836f0702 0x49c5d884110276)) (q (w 0xf143c183810032 0x1adc09d872f06de 0x1b440978bb1027e 0x4be0b281270822) (w 0x2b0209fc6ff052e 0x5a60b286e902d2 0x16842a08b1d0eb5 0x4fc13d816907de))) (q (q (w 0x794298849d0942 0x594374812f0d6e 0x1d4c07785f2827f 0xddc16c8b9d08aa) (w 0x50c1cd83990eb6 0x59429887190922 0x7e40fb8017027e 0x2b0409786e903ca)) (q (w 0x28b4374825f04c6 0x50e0978239024e 0x2b04087804f0289 0x7dc070813f005a) (w 0x5a609786e903ca 0x5a214bc02d0f95 0xa5c2d28763048e 0x4bc0b281430dfe)))) (q (q (q (w 0xddc4bf80f48287 0x55c22a85db0c5a 0x1c6424885f30bde 0x105c27441698a62) (w 0xa5e0e08177051a 0x5a414ec11d1155 0x16743ad85b10aba 0x97412f8263176a)) (q (w 0x16142988411093a 0xfbc09f812b02ca 0xa5c0fc801707e2 0x50c37f81e503ee) (w 0x28b409386e9025e 0x3d20b4c1270dfe 0x17bc1e485db16c6 0x49c38c84910f8e))) (q (q (w 0x1bfc11c8168852f 0x17845674169825e 0x22cc2b2856701ea 0x66c22f432f8e32) (w 0x152414b8491832e 0x4ac298832f09e2 0x16943b183f107ea 0x16842a0875b0b3a)) (q (w 0x5c24e84a107de 0xa7c11481f903ee 0x9ec0168143017e 0x49c09f816902ca) (w 0x127e09786e903ca 0x5dc0b7854b06a1 0x83c08d82968a97 0x152c197849f0a92)))))))) (q (q (q (q (q (q (q (w 0x1d6c0fc81f7002e 0x16942a082290ec6 0x2fc2ce85a1053e 0xfd41f8816904f6) (w 0x4fc095814307de 0x594374812f03ca 0xb424e84a10a62 0x4b40fb4127824e)) (q (w 0x4be0f28287102e 0x4fe51e84fb104d 0x2e0c093c1270e79 0xb43e6814e8287) (w 0x5960a1812708e2 0x43c0b28b4b0da1 0x49c238802d029a 0x50c02781430a62))) (q (q (w 0x3942f9402d8e7a 0xa1a0a1c5ff024f 0x4d20b2c28b013e 0x5a616e8035006e) (w 0xa5e19f833709cd 0xcbe146823d17a5 0x13942e184a91699 0x984133858b09ce)) (q (w 0x6c09b449d923e 0xa2c04d8286893f 0x152e19d839c8943 0x272a2c9c1c50941) (w 0x185c17d82c50746 0x170e16c8ac88b57 0x183615f89990701 0xff41cb833d0f45)))) (q (q (q (w 0x18465718396867b 0x2d621dec3bd1379 0x45c2368b27092a 0x87e10f85f08c2f) (w 0x4cc09b81910245 0x18b601b81328247 0x42a33cc4cb09c5 0x2bda085c2530b52)) (q (w 0x14c45a3469b84f6 0x3dc0a985f08d6f 0x16042a1858c82a7 0x1ba62a485648da3) (w 0x163a37fc313083d 0x163a38ac54d08b6 0x454149471984ca 0x1b64132805f041a))) (q (q (w 0xdbc298839d0676 0x1b6657d85a080bf 0x1cbe09988390269 0x9ba39ecafb0b39) (w 0x544ff47498336 0x10dc2a089d48ea7 0xb641fd86b30d76 0x1ad435389ff101a)) (q (w 0x1d6e19d82d50d62 0x2704197c32f0515 0x3a411c81fc8ec7 0x1eb622d81228ecf) (w 0xbea3e6c4550be1 0xfec1fe8545079e 0x2d0c2f487ac9003 0x17a609982af05f6))))) (q (q (q (q (w 0x7f23d6c31313fd 0x216248ac23701de 0x25fe2a084cf04fe 0x266638185a31605) (w 0x15e438783250fd1 0x266438049b98aa6 0x6c09949998dee 0x1d4e3a9811713fe)) (q (w 0x4dc2f481c706b9 0x26ee30a82c48bd3 0x26f612985a90551 0x3344de81e10ed1) (w 0x272e0e2891e83c3 0x80415185570fad 0x94c3e485a9137a 0xb5c08987c68f93))) (q (q (w 0x154410e8aba8faf 0x127e00a849e843b 0x1f162be87c50545 0xe7c4c884a3088d) (w 0xefe03d83be9323 0x4da4d2c0111349 0x13f2008c011002e 0x8224eac499092e)) (q (w 0x1b8406685a9035a 0x17ba506c2530a46 0x8dc0fe41b38366 0x641494a5781c6) (w 0x2a9e26484ea94b3 0x282255dc0610b89 0x38c0684ac184d2 0x1642068c0e903ca)))) (q (q (q (w 0x18aa571c54d0432 0x18ac27e4af78bfe 0x2c0e4e586fc95f7 0x2d1e0df81b50bdd) (w 0x4ca0d9c1bd0365 0x17bc0d981910b8a 0x2dc20c8ca370b72 0x8d42b441b38466)) (q (w 0x2aec09a41bd8a92 0x24de0dd89369577 0x17ba55dca371575 0x27fa5a5c1310222) (w 0x2d8e1c183850632 0x2dc628f857708a5 0x2dd603f80e70f49 0x1b345bec5411681))) (q (q (w 0x1e543a54b818d92 0x13f25c1c74d0d92 0x1b3a5c4c20f0446 0x169c5be4995932a) (w 0x2e3e27a856296fb 0x227c0ff4b91841e 0x2e860f389c0973b 0x18b61ce80350c59)) (q (w 0x8e451e8ba1050d 0x104c20085ff17a6 0x192c2fe84e90c6e 0xe141d28a570632) (w 0x71414b89cb0706 0xc4c18d84e8947b 0x28f25d0c80d14af 0x1dbc51b836f00fa)))))) (q (q (q (q (q (w 0x1b8c28f857c947b 0x243c22f4bad8aa6 0x38c27c81e903ce 0x7f40fc86e501ce) (w 0x16741148541097e 0x24bc3768bad1292 0x1bac1f78a370dae 0x16a43a64bad876a)) (q (w 0x2ed636b85a51763 0x1da438085a70e95 0xdbc1c18bad176a 0x168c37b4bad8dce) (w 0x2ec43814bb58b4a 0x1f45d64bb1976a 0x2efe2d286d6975b 0xdbc29888271759))) (q (q (w 0x10a25d6ca3d0ede 0xfdc1f786f70182 0x138c05f8aae978b 0x2abe24984950e8e) (w 0xfbc5e28a6b0dc1 0xd544a54bc587ee 0xfec1f78a371686 0xe0c1c2831907fa)) (q (w 0xfdc37b80c106de 0x38c12181fc9797 0x35c0f384fc979f 0x13242c384c1169a) (w 0x2f3c37e86291796 0xdbc1c183850632 0x14c451b83fb07fa 0x2f2c2d486e09797)))) (q (q (q (w 0xdbc1c183b5178a 0x2eb43b783f7147a 0x2abe2d48aae947b 0x28f6375807d1479) (w 0xb0456781e90b81 0xe0c1c2866103f6 0x28dc1b7854b01d2 0x28f4074862d00fa)) (q (w 0x28f63b7836f0a62 0x2dd404c806f16c5 0xe0c0f281f915c2 0x162458b4acf86de) (w 0x2c5e1098211022e 0x28f451b807d159d 0x2b3c0748b0e959f 0x7d42b54a3d947a))) (q (q (w 0xdbc4738a3c959f 0x118e08b8462947b 0x14c420087150739 0x179c09185fd0c6e) (w 0x1c560998a370bfe 0x104c1ce845b1685 0x87c09981230e2a 0xc00d80150be2)) (q (w 0x17ec2f3860f058a 0xe9451b85310bfe 0xdbc1c183850632 0xe1b785310a96) (w 0x18b44dd85df02a5 0xc6400180050002 0xdbc2988383070a 0x1bf2001ca3d0ede))))) (q (q (q (q (w 0xf1c3a389cb155e 0xfbc1b78383076a 0xe001876f0ec2 0x48e19b833f1529) (w 0x54e0e180b5065d 0xcbe2c384c115f5 0x161e000854b1019 0x28dc4ea83191019)) (q (w 0xe141d283830a62 0x17a41ce45df86de 0x18c42ef801b002a 0x275418c85870bfa) (w 0xe941c18531146e 0x1dbc001836f070a 0x1dbc1b785310a96 0x177e0e28aec8007))) (q (q (w 0xa32001c8670005 0x7142f4c0a3013a 0x1b942e189fe8be3 0x128412e88a30a82) (w 0x154c37085a300ea 0x1bb452b8019146e 0xdbc2f88381038a 0x283436b45f18dd6)) (q (w 0x1bac2f886318d7a 0x28dc5d045f180e2 0x17a41c047158022 0x20322f4c1c50e2a) (w 0x26ee00c8715946e 0x17a2506c075077d 0xff41fd836f1396 0x1c431845e98be2)))) (q (q (q (w 0x28f43b786eb0bd2 0xc4c24d45e98006 0xdfc37389bb0be3 0xe0252bc3f107ea) (w 0xdbc52b8aaf878e 0x2fc2d282a294af 0x1b5c376892f04a6 0x1bac1fb86bd14ae)) (q (w 0x28f43b780030bd2 0x15e41aa8aaa8007 0x154c2d181c50856 0x1b2c28f86c90daa) (w 0x2a1c04f828a8857 0x3042158265038a 0xe0c36483b507de 0x29ac35f442b86de))) (q (q (w 0xfbc364842b0bd3 0x10ae1b78383076a 0x295e2a084cf1635 0x272c5904aed900e) (w 0x71409b4afb8246 0xbec2e0801b002a 0x25bc1fe85310b0e 0x14c457d8265124a)) (q (w 0x1a1c57686fa92df 0xb429187950f26 0x2bb4535870295db 0x1d343ca86f695f7) (w 0xcec19f846315f6 0xfbc51b89951642 0x7b40ef892495f7 0x2c3e16e839c83bf))))))) (q (q (q (q (q (q (w 0x4ca5bac3fd06de 0x2c9c2e0801b002a 0x2e8408b8b749743 0x2dd62fe82fb0c36) (w 0xff451b836f0b0e 0x78c06087c8975b 0x2eb44ea87470dfa 0x10ac291896f15f6)) (q (w 0xc641da83a50a62 0x28dc1b78383070a 0x152c590442b805a 0x25be3b085310f93) (w 0x161c4b783fd16e9 0xe9418c842b0ec2 0xdbc2988383070a 0x334104442b946e))) (q (q (w 0x2ec434f874d0e06 0x33444e82a295f7 0xd43974b75805a 0xe725e2c115175b) (w 0x17642db8115175a 0x2f2e25c8108975b 0x13a22c9c2650b25 0x45c16e4bd5838a)) (q (w 0x2f145d0861917af 0x16ac16285e10c1e 0x2ac22d5c2f305f2 0x14c42d546198946) (w 0x16725ecc019146e 0x118425f84f91316 0xe724c5c11708c6 0x1dbc1b7853117b2)))) (q (q (q (w 0x2f5c1ce4bd9947a 0x2eb430f8005164e 0x2f6420086370c72 0x1dbc51b836f0a62) (w 0x14c42a58019147a 0x28f4001842b06de 0xf445904bd78ede 0xe7419d83a31396)) (q (w 0xdbc2988a370702 0x17a5ebc76f17ae 0x17e2988265124a 0x10aa5d4c0a31751) (w 0x16ac2004bd98b26 0x2f765d6863717b7 0x28f40018bd917ad 0xdbc5ee4bd78ede))) (q (q (w 0x2bec36a4bd9946e 0x6403a8bd895f7 0xdbc2a5836f073a 0x9d6016827497b3) (w 0x9ca0b5c02d02d5 0xb41504273805a 0x200e01688028543 0x197a423c02d108d)) (q (w 0xb445d465f805a 0x237e01688de9177 0x201a472c02d11c9 0xb44164807805a) (w 0x222e016888a905b 0x240a005c02d0015 0xb44474903805a 0x1f4e01687d2911f))))) (q (q (q (q (w 0x2272489c02d1225 0xb40d4489d805a 0x28560168a148353 0x1ed256cc02d15b1) (w 0xb453247b5805a 0x2d960168b6494cb 0x27aa016c02d1079 0x1a643a386fd0182)) (q (w 0x27ae31082dc907b 0x5a40f585db168d 0x2f1630d8ae1178a 0x641b78bad14b2) (w 0xff4367807514b3 0x17fc25784e497bb 0x18ac06b85ef168e 0x77c088858b04d2))) (q (q (w 0x20f452c8b27124a 0x1c451b836f17ba 0x10ac5ec83fd07f6 0x1e545c044af8a62) (w 0x2bec2a98bb11332 0x2f641c083b500e2 0x1dbc51e842b17ae 0xdbc2ae80030a62)) (q (w 0x22ac19d83be9703 0x2e0408b898b164e 0x2f641c083b5132a 0x14c41b78bb115f6) (w 0x1c45eb83ef146e 0x28f42ae80030856 0x15344b1498b8ede 0x186c31085f30566)))) (q (q (q (w 0x4416e897b037e 0x2f1414940018002 0x28dc2988001175a 0x2b241b7898b07fa) (w 0x10ac0388bd7107a 0x1dbc51e855d0006 0xc51e842b00ea 0x1b22000c76f0aba)) (q (w 0xe041da80010bd2 0x2f5c51e83ef06de 0x2d1a000c76f0aba 0x138c274832f03d6) (w 0x4617d83130636 0x1b3c008432f907a 0x4257839c8023 0x28f4001853106de))) (q (q (w 0x63b7855d17ae 0x1c45eb836f065d 0x2e844c583fd07f6 0x28dc45584550b72) (w 0x408b8531164e 0x1dbc51e842b0032 0x1154008855d0006 0xdbc00c8ba10b72)) (q (w 0xfec51e842b146e 0x2c9c3b7898b07fa 0xc00081171156 0x1b3a008c5310aba) (w 0x441c08a0d107a 0xff400081171156 0x10ac5eb80711316 0x28f43b7853106de)))))) (q (q (q (q (q (w 0x62ae8003146e 0xe72008c1eb1711 0x28f4298836f14b2 0xfd42ae8003146e) (w 0x197a197c76f0002 0x1d9437e84af817e 0xfdc19786990ea2 0x1b322f4c76f0002)) (q (w 0x197e35f86d50d36 0x182c34dc98d09f9 0xb7430d86230566 0x2c9c492839d0222) (w 0x197c2f4800500da 0xfbc51e853106de 0xfdc1fa855d0006 0x17122f4c76f0002))) (q (q (w 0xfd417d8313165a 0xdfc3b7800107e2 0x16cc2eb872f1742 0x28dc2988b271156) (w 0xc00c8117147a 0xbd43a9498b8aba 0x45c59388ab1316 0xc51b85310bd2)) (q (w 0x41b78aaf0aba 0x17a6000836f0b6a 0x170405c86ff05f5 0x13f237fc019146e) (w 0xb72320c2b30c82 0xe7412f86410c36 0xcbc002806d124a 0x1574001853106de)))) (q (q (q (w 0x41f883f707ea 0x13f2197c5e90ede 0x27042a8828b0416 0xcbc557420b946a) (w 0x42f489cb06de 0x2d6c1058ba0865f 0xedc2ff85870c56 0xe0c1c284150786)) (q (w 0x14c41b789cb065e 0xfd42ae8003146e 0x17a43b783f107ee 0x1eb420f420b8002) (w 0x26941e380b90702 0xf0c3a9432f946e 0x22ac1978383070a 0x17a41058117164e))) (q (q (w 0xdbc2ae80030002 0x200a000ca370a62 0x149c15e8311090e 0x1a6c492420b886e) (w 0x2e842e0811100da 0x161c197c60b0032 0xfd417d8b7301ae 0x1d721dbc3f107ee)) (q (w 0x82e36987550416 0xf0e2b5809b083d 0x28f4189831b0416 0x1d82105c37f0002) (w 0x82c1db45e992be 0x28dc3b7853106de 0x82e000837f0bd2 0xede189831b0785))))) (q (q (q (q (w 0x17a410580031376 0x1dbc1f883f50002 0x5dc07b420b86fe 0xdbc1058aae8787) (w 0x13f410d85ec8417 0xf0c2eb85dd086a 0x26ec1d38bc1077a 0x641bf800312be)) (q (w 0x28f42a5862d000a 0x1776298836f0ede 0x1b4307843509f9 0x26ec1d38b25058a) (w 0x28dc3b7853106de 0x152c2ee80190006 0xdbc29886e70ede 0x17760b4839c886b))) (q (q (w 0x2c3c2f6c62d1072 0x18dc31c85d90c3e 0xbcc18d88230802 0x14c41b7843505e2) (w 0xdfc0018a3d0ede 0x13a221ac20b0032 0x18ae27184cb036a 0xdbc00184351435)) (q (w 0x161c2d5839c886b 0x28f43b7853106de 0x152c51b89ff146e 0x1dbc298836f00ea) (w 0xdfc4af8019086a 0xa8c267889e8b57 0x19062d3827b0b3a 0x18a42e080d703bd)))) (q (q (q (w 0xfec1fe858705f6 0x1d2c3c486410ed2 0x1d8436987010eba 0x28f4298836f0b56) (w 0x43b783ef146e 0x35e00c84350416 0xacc30f85ed065d 0x18dc31c863f0bb2)) (q (w 0x19120efc0190802 0x1b4c3c482b393d2 0xbcc18d81df1046 0x14c41b780d705e2) (w 0x451b8a3d0ede 0x35e1bf84350416 0x2dd415381a3108d 0x20520efc5a7019a))) (q (w 0x1d442b481e30a4e 0x124c24c86cf13aa 0x1ec2f68a0c865f 0xbec31485e10c3a) (w 0xe8c51b8a3d0a62 0xf443b7836f0702 0x10d61b780d70702 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9334520930639700205609),(1,37480537781228633200181289),(3,1805979735667294212),(5,119860593524869),(6,9664757776),(8,4353872999242873102374),(14,62871669684270893737582734),(18,66800826099900788803485832),(22,1040433780048076967),(32,959381083127947397),(47,314465485176818747798884524036),(53,62871669684270893737582724),(64,5598172856964450364400384191070212),(73,8191336257911895883918),(82,1031427680908943508),(104,172881056005563541084963187352185109266436),(105,1315888263053569973222074402470783355667496964),(106,35667149065323536439697440),(107,2109623168774143548345054157676565),(121,10773132750418941878276),(122,10773348923201055662084),(123,10773348927599370608644),(129,9335097462319832539309),(132,810742502202318980),(133,76472970819353782246613160),(134,9933226017),(143,10846928735012546469894),(144,10847144907794660253702),(145,468426593350983721),(147,122105418945716624359235621),(148,15436464295),(151,35665710034617308832768041),(156,454899300049502253),(157,1008923427472842921),(158,1652879341253935148),(159,53332018733109),(160,2251609940426824538008949281472556),(161,17614319690372888063741565640026431525),(169,14905541226988472442897),(171,1806001728584532012),(174,9003038032051945513128),(175,936845490254913678),(178,51131653275696),(180,98531291680769657035685929),(181,102266259734690),(184,563000535318634528),(200,17614380458364770611592071022116913156),(212,1153027619626958993),(213,16040902799),(214,134153036538019),(217,68723436593188),(222,68726725247035),(237,1319612968828518444),(239,631421661655170046654875451540),(240,8301904127414995239036),(247,15089697890763104739346),(255,103366241058964),(260,77380587377131808972079252),(261,2109623168774512492242523696472085),(262,4161200166),(266,64874877460518),(270,122106156919098101251711024),(271,14905252968024146075666),(293,1031430430090764457),(312,38085074311363111413989420),(313,106115691282594),(314,1148524020670759074),(327,9445881521099197178046),(329,30830486412040401280090116),(331,57180980633648),(334,4353900032387388465159),(336,77078355922228152618000549),(341,1081411),(345,138550613115004),(346,13221773444),(347,13355991172),(348,14161297540),(349,1859716),(353,1459212463857246212),(354,1459221259950268420),(365,1468220762757849094),(366,1468229558850871302),(368,15436726471),(381,15053020595190753755202),(383,13758644356),(384,138553499295956),(385,4686004476659773456422),(386,13892862084),(387,138553499295951),(388,9408979019154983493822),(389,14698168452),(390,68723839320112),(391,119860593524899),(403,1098995421161300116),(405,108313439215748),(407,366468034914249060069189238836),(414,4686036009552672604239),(424,563000534513369133),(454,120960574849172),(458,9445872501804441968788),(460,6308945990),(463,1153060608667254972),(466,52232909922324),(475,4612122918173945667605),(478,68725584339004),(479,262471398990104467993778077702),(481,10773389486384832880644),(487,563017029469773901),(499,53332622876737),(501,382843356084346900),(502,571992890830938144),(533,168797335985209355352089722337923185319956),(538,17614380567318909459523793550674567189),(547,743153319124181060),(548,5192923329947630627136762545610900),(551,1062977070777794724),(554,1823994134176776196),(561,35667370430758767548620841),(562,69827377856572),(564,1071984270166769830),(566,495452590638030889),(584,4353900032388126728239),(589,53332488618049),(590,21103604053776922390051001650641362992),(591,468412297619251205),(592,35738289045525),(599,9408979014204630933666),(602,13429788191944442740780),(605,130307430383788),(606,138554371571884),(613,13503584176538181550126),(617,131407076245678),(618,139654017376430),(621,121510061416513),(629,69826371108926),(631,4686004471159463534630),(652,124806717800596),(661,468429893160902701),(677,531476988671180879),(680,14905536733288342437946),(687,37783470230429187420225597),(698,418867754385711137),(703,4353900032386247614502),(705,68726725238869),(707,160630891486103301066701098933236682735623),(713,571992890495279125),(714,9445602264933595480209),(715,9445881522749001547998),(718,1153061708313116862),(719,68726725247041),(729,1751936540138848260),(730,53332018872340),(731,1769950938648330244),(732,1787965337157812228),(733,414377898519330836),(734,1751958533056086060),(735,1769972931565568044),(736,1842008532686258180),(737,56630687997959),(738,2435051291319650533380),(739,3318025),(740,3350793),(742,3350797),(744,3350805),(746,3350811),(749,3252517),(750,6612357716075550745581328196304937),(751,5132068673491827663548964063748128),(754,3252519),(756,16912310364),(757,14646976032994075500562),(759,1783483730447679532),(760,436899746557763649),(761,1819512527466643500),(762,1842030525603495980),(764,3350833),(765,14352044320389790793794),(766,14499618272979467206722),(767,14942340130748496445506),(768,11275370536),(773,3350847),(774,3837377684775725842509),(776,807172572689305748030863581190),(777,3252549),(778,3318085),(779,160630393045874908299324217344137413836804),(780,9003042556542897201189),(782,3252551),(784,3318087),(786,224307217989731),(787,16913375373),(788,14610298737421724516418),(789,906210193905181372408134221865),(790,35667148993257142550298631),(792,9334719086822737494068),(793,3318097),(794,3187039),(797,3318111),(798,15301902436),(800,631419243803661423434987208828),(801,12885983296),(802,16912515196),(803,17046732926),(804,1081398),(805,307042076661112988414421516332),(808,15436120166),(810,2150158270771006118244577152696359),(811,15033466976),(812,12080676916),(813,1153060604975915181),(814,4612176960270029594628),(815,76472749255711231345950772),(816,3984965149811403989012),(817,604183958513249628683049336892),(822,69218862368708617372147772),(828,906210193905181372408134221870),(833,5192923331761572794916313897599148),(836,3984965149812410720297),(837,3837377668281373466665),(839,140750441922748),(852,1139534415078375572),(859,69826371084375),(865,2150098844208105591415719610859524),(872,5132053815797784654234915712122974),(876,631424986976067842365201383504),(877,35737685065760),(884,68726724984891),(888,77380587633871627382128813),(895,17614238565689860465460725778475008006),(899,14228160596),(901,1081430),(903,77380587633871626778149068),(905,32989040254996),(906,32040223973969267557703684),(908,4686022498755333857335),(909,1098995416999551045),(910,16913301571),(911,117109263867944),(913,17282012711237326575327518455906025508),(919,722988418703555085364703068164),(926,77380661294717437182017616),(932,11732696745459514335290),(941,27915816387678502903046106119630110724),(945,122106193731489567393259552),(947,454899300049428500),(949,15435898934),(950,572025880072405054),(951,6308946005),(952,563009333223923780),(953,69825297276990),(954,8523332619641111781512),(955,9408852908468268966048),(956,1153061708313116883),(957,8254898231),(958,6308945971),(959,64875347238965),(960,9445881522748330311893),(961,50583374045204),(962,69827377725500),(963,117112082702469),(964,1134995625105686592),(965,4353927054535982620742),(966,9408979022452780179644),(967,120960574963893),(968,12950091770787864870978),(969,9408979022453115945148),(970,1148557007965921461),(971,9408852909568585900192),(972,140202833838273),(973,9408979012007419617453),(974,60480052396080),(975,1049444273005002792),(976,9003074083391570215081),(977,572025880072536158),(978,30240126828564),(979,69826371108951),(980,1099002018432434381),(981,9445881522748867313852),(983,572024229194113079),(984,1026943867390058592),(985,69827377872958),(986,869296994543542434),(987,120960574922900),(988,5132068673494926748087891515539488),(989,756686656652083240),(990,81919253856308),(991,139104663273524),(992,1143996227424780340),(993,69825297129531),(994,42540427918928269018173440490214441054),(995,262470492037476332793191841836),(996,20937734520417961948803102159411970114),(997,140754602696880),(998,163425616602537183589726994436),(999,47834460618772),(1000,1035926878865449012),(1001,633901773675207329297907171490),(1002,122602056712224),(1003,144296839210555928168030771995941166981159),(1004,572010483352526896),(1005,810736450055700532),(1006,954851638131720256),(1007,88517129191488),(1008,127554691555464),(1009,1153060607592603709),(1010,572022030372397118),(1011,90713736257556),(1012,140754602959056),(1013,69825901346878),(1014,4686004476659773489222),(1015,69825901404230),(1016,8560158544446727987336),(1017,68727664771125),(1018,69827377766453),(1019,88515048603696),(1020,35738154696721),(1021,1044961022799683748),(1022,45633759518740),(1023,743151116342337574),(1024,1010197460063806521014512951362),(1025,76171329691790631067287748),(1026,9298226493818341236872),(1027,1139514621721690274),(1028,68727664771137),(1029,32989040255012),(1030,262473514794756239832709087236),(1031,4612172464368527048740),(1032,572010484829143110),(1033,76473561146694288360972484),(1035,531458844581601318),(1036,604186074354943536038968729682),(1037,4686022498755266986065),(1038,3837377660034230853670),(1039,454892702644117542),(1040,572010484829167686),(1041,69827377856604),(1042,50583374045237),(1043,53332018872373),(1044,90719708946482),(1045,125352715067446),(1046,77380661402821424854696098),(1047,562985691106377760),(1048,68727664549933),(1049,38388007008286933571305521),(1050,53332622442513),(1051,563000535318700052),(1053,572010485164728400),(1054,9334867734200629067840),(1055,67623992074260),(1056,35667370430758767011749926),(1057,563009333223923732),(1058,4612172464368527114300),(1059,869298644079460514),(1060,68725651431484),(1061,563000536661000252),(1062,77682818922107459954049172),(1063,1098977826827509908),(1064,9335097462319832473764),(1065,468429891953074224),(1066,53332622876704),(1067,9408965512754617868478),(1068,9445881522749001547966),(1069,8560320698775009263749),(1070,68727664844892),(1071,68725651243059),(1072,563000534983155732),(1073,9003002017000365522965),(1074,1144006670839177256),(1075,53332153114644),(1076,53332153114677),(1077,68725181423666),(1078,81919790981202),(1079,68727664451629),(1080,11342708884),(1081,292766963879641105),(1082,554007631661555782),(1083,53332622934033),(1084,9003056068993060806820),(1085,120960573808661),(1086,130299510718512),(1087,486445941139071012),(1088,35738288914449),(1089,68725315903508),(1090,68725315903541),(1091,4353927054535982473286),(1092,495453140528324678),(1093,77378373754332164943773841),(1094,14647012052442963582982),(1095,77380661164111952100982929),(1096,125356406022196),(1097,7674633757517434462344),(1098,69827176489054),(1099,68725181661204),(1100,981897982155816976),(1101,77380070868302693309612176),(1102,631417429234200762587020525716),(1103,869298644079460476),(1104,1098981675319574549),(1105,9445881521099733999806),(1106,4353927054535982620710),(1107,1044934630695026821),(1108,99515734925349),(1109,4353900032387388325895),(1110,1098977826827403397),(1111,1153045214430601376),(1112,1153060607928934560),(1113,68727664844860),(1114,117111142907997),(1115,9445602264932722991264),(1116,121504558719036),(1117,1153027620096721041),(1118,69827377741886),(1119,103366240837765),(1120,117112082825397),(1121,1035944471051493460),(1122,77380587570812985120686244),(1123,69827377815646),(1124,636364051456599911014700556424),(1125,124807187701924),(1126,9408911461862038347942),(1127,1143993478645424169),(1128,1031423832416747653),(1129,896281203341713490),(1130,269902968825080357342314709038),(1131,117107921231941),(1132,56631627399206),(1133,1071978770998018193),(1134,1026899886588960809),(1135,9445746381770133438626),(1136,1139534415078768788),(1137,633902378396380561943999946914),(1138,1139516821281816738),(1139,68725181661237),(1140,9002970490149545255045),(1141,7674728314964848336978),(1142,138542827675702),(1143,139653278580841),(1144,15301681206),(1145,138553766936681),(1146,990909026882715780),(1147,9408979013657022865618),(1148,454896551270432809),(1149,9003002017000365129797),(1150,563005482785480745),(1151,103908211294240),(1152,1098981675319574661),(1153,633901773084789917900367741088),(1154,1747442840008957956),(1155,4612172464368527310884),(1156,53332018831392),(1157,130307430383781),(1158,130307430523045),(1159,2150190453584585897409895756611588),(1160,9445881522749001416894),(1161,869296994543485073),(1162,454899300049461268),(1163,572013784303329321),(1164,15053020599039849799746),(1165,463926292258414633),(1166,35738154770464),(1167,7181500464),(1168,869296994542600208),(1169,53332018855968),(1170,64875347238931),(1171,36876591420795475506798642),(1172,53332421550148),(1173,69825498669088),(1174,633901773675243358091503009859),(1175,106115690905654),(1176,130307430523052),(1177,633901773896676366566664143020),(1178,7674777876553801015436),(1179,35737148137504),(1180,3837386691973973729321),(1181,35667149065325183895003177),(1182,1153061708313116865),(1183,139102516822221),(1184,981897982156210240),(1185,69822679752751),(1186,531454995955261447),(1187,1144034165945630846),(1188,9408979023552426025150),(1189,68010268644528307246350356),(1190,130299510718544),(1191,9445881489759759892640),(1192,7181500496),(1193,16912310332),(1194,69827377799228),(1195,4612154448320481894436),(1196,4612172464368527351844),(1197,38085074315869460290191404),(1198,1098999269653364757),(1199,8389484636),(1200,4021827107814434635808),(1201,4501537032622733484087),(1202,68725651284027),(1203,8389361723),(1204,572024230804594735),(1205,6174711875),(1206,9408979022453853921468),(1207,41873237757873057574675144833206157378),(1208,633902074024950215651345022992),(1209,3984965149810598518789),(1210,3099395315889445421062),(1211,58830852235300),(1212,1139542110049312935),(1213,3691388975),(1214,4353679326866038972454),(1215,1153061709319823535),(1216,563007134804648013),(1217,563007134804615245),(1218,486445941273698340),(1219,1468220762757849127),(1220,1459212464192790532),(1223,486445941273698372),(1224,5192923322692562900758818080989252),(1225,69826908086366),(1226,8117134914162153488436),(1227,3431436709216217350150),(1228,8117432152838212681792),(1229,35738289135648),(1230,9445872513900345000045),(1231,38387748641262869798314016),(1232,14295728309),(1233,36876591371251481760382997),(1234,468396903785209861),(1235,1026940575633997924),(1236,60480052568102),(1237,5435913577717680563731221784428548),(1238,8389140497),(1239,58830852235332),(1240,572022031244574779),(1241,698225990771489792647470661644),(1242,76171329655755785862004884),(1243,68725181653069),(1244,77380661434358720498507996),(1245,32040223973969267557703701),(1246,9335065917328211706016),(1247,3837377684774584655877),(1248,14905446628855839596585),(1249,454893802491289620),(1250,119860593524822),(1251,1148540515157377110),(1252,9408947493957323702462),(1253,58830851940393),(1254,68725987065921),(1255,563007134804607024),(1256,1130537659036631188),(1257,68726725247067),(1258,64878367359026),(1259,3837386668332997222436),(1260,7674638264415596716172),(1261,604181540181999570305777287332),(1262,463906499438460975),(1263,531481384569946119),(1264,4353900032388126875727),(1265,7674638256168252850309),(1266,563017030878896181),(1267,140752589545632),(1268,12148015237),(1269,1824013929413140486),(1270,1139534415078654100),(1271,4612154448318535573557),(1272,125355600715816),(1273,9408979023553499766974),(1274,99516540919941),(1275,486445940870610961),(1276,53332488224785),(1277,73753035317174659844440212),(1278,6308946002),(1279,30225949706249592599789572),(1280,81919790997589),(1281,88517196365916),(1282,69826236964912),(1283,172883050658942744867023392294504266973228),(1284,572022030170832955),(1285,959370086871089300),(1286,32039965697034236815646726),(1287,97314161918056),(1288,990909025943101573),(1289,10810269458237556883522),(1290,7121298999747663904913),(1291,1099004217925476562),(1292,59380540940324),(1293,68725181661252),(1294,4161200181),(1295,563005483121025065),(1296,4501537032622733451317),(1297,68723168157716),(1298,35737685082132),(1299,35737819324436),(1300,123709958094993),(1301,1013431976714305681),(1302,53330676531260),(1303,9076870068535266394319),(1304,1148545463832297679),(1305,69825498636355),(1307,67),(1308,1013431976714305617),(1309,9445881514501254799550),(1310,468422195707027497),(1311,46733606707253),(1312,90720447922309),(1313,125908377288852),(1314,70126147096801536703266948),(1315,8449568142649491169340),(1316,12953223304),(1317,12953223301),(1318,1153061708313141438),(1319,1153061708312993982),(1320,1148557008569901229),(1321,105011279749170),(1322,81922005311538),(1323,9408979015306290380975),(1325,1013427027905642644),(1326,9003074084491283415253),(1327,4686035998007800373303),(1328,69218862368687170989236274),(1329,1157564206750924981),(1330,869298093988085922),(1331,35738289045521),(1332,4362584081),(1333,1139534415682830529),(1334,81917978796085),(1335,562985691240636436),(1336,1013431976714674336),(1337,69827377815614),(1338,9003042531802678108308),(1339,125908847075476),(1340,125908847075509),(1341,140752589652176),(1342,127557309071529),(1343,35738154827793),(1344,12147925076),(1345,9003056070092773687460),(1346,1013430876397756576),(1347,571992890830938160),(1348,9408852908469007302810),(1349,1153061706366836926),(1350,1153060607123661005),(1351,81922005327925),(1352,1153045214564843713),(1353,572022028224618549),(1354,495453138984640553),(1355,562985691106394148),(1356,1062977070777794597),(1357,53330676457520),(1358,1044962121103302792),(1359,563003285440184388),(1360,120960574726323),(1361,53330676531217),(1362,563009333223759925),(1363,69825297104943),(1364,35738289086505),(1365,130299107868720),(1366,105007723020336),(1368,9003074083391570214949),(1369,1139534415078768836),(1370,1148557009039925461),(1371,117110136520868),(1372,1031423832416878740),(1373,141570757892725433503970415326413419757572),(1374,553978492321488928),(1375,562985691710398496),(1376,572022030170808375),(1377,981901280825409620),(1378,125908847075538),(1379,1031427681311695017),(1380,5839167558),(1381,1076487869727113412),(1382,810742502202318997),(1383,4612172457768235868181),(1384,2576128490155799620174094440783916),(1385,12953395348),(1386,15089819494550180372486),(1387,563003285440069692),(1388,633901773896676362166604251298),(1389,170161456337575601869779096912309474443270),(1390,563017029805056045),(1391,262463237744553761983627837444),(1392,391858251249369095),(1393,572022030170824763),(1394,13355434071),(1395,959366238378991749),(1396,77078245480485827631571026),(1397,1098994319703179412),(1398,631425892895669318738854592576),(1399,76473782561597640269111313),(1400,6510329873),(1401,1153061705090981983),(1402,563003285574426644),(1403,262474119626695511910847709250),(1404,117110136447136),(1406,1031445275242807444),(1407,1076487869727014993),(1408,35737685082148),(1409,105560297766953),(1410,1153045214430617760),(1411,127556503273543),(1412,1153027620096835729),(1413,92919471177861),(1414,3691397158),(1415,98531808189608669443899398),(1416,990909028157898884),(1417,463926291520200745),(1418,56628540252201),(1419,8275537590726861474893653734735913),(1420,454892702778163205),(1421,9408979023553500029150),(1422,531481384569946153),(1423,8486511172589284270176),(1424,311992929976338370547801489474),(1425,468429893161033796),(1427,64874877337619),(1428,14315123789751604518916),(1429,123708011348104),(1431,117110136529029),(1432,117110136447109),(1433,57179973738535),(1434,9408884439712303276198),(1435,119),(1436,103907406004244),(1437,77078245480481981489201327),(1438,127555161366694),(1439,69825297277007),(1440,9445881521099733999809),(1441,2515291169097210980392989583048770),(1442,17614380564842425028692158333682303012),(1444,572022031244574775),(1445,8032096677768601368518669711515684),(1446,2576128491667288936085707345477676),(1447,53332622811168),(1448,1026913079789002789),(1449,2028404386586195586886435954900998),(1450,262460819745340580137078677510),(1451,1008926177124515936),(1452,262470492037476332790507159556),(1453,122105418783588137889505312),(1454,9003074083391570354340),(1455,4353927054535982243878),(1456,454892702778335252),(1457,247613700556306142509884555268),(1458,71939646596761015184359593),(1459,9445800424966601416864),(1460,8707908163811694452869),(1461,9371756706103030153236),(1462,4686022498755199959119),(1463,105565801316527),(1464,76473007717346079250292900),(1465,119687567288493311217205314),(1466,633902377437019264621860896916),(1467,68725181481013),(1468,14765695109),(1469,10738630665),(1470,1148555359436939457),(1471,531458844850053158),(1473,67707963335075671623598132),(1474,73753182900152593737392292),(1475,117111143178419),(1477,81922005590101),(1478,262474119257666047147430658054),(1479,68726725247027),(1480,37783285780997898615840806),(1481,3837386668332997222408),(1482,463904850171043881),(1483,3837377666631099293704),(1484,53332018855953),(1485,3837377684775725506565),(1486,7121258459652959666300),(1487,2535571103424878000936832075251758),(1488,8295797713177421811069647157772294),(1489,11342708757),(1490,1013427027099844741),(1491,123709353894021),(1492,51131653275669),(1493,761196301982818357),(1494,4382257062070446531857147118358209369043255300),(1495,4612154448320481591313),(1496,1157564200911634496),(1497,463926292795170823),(1498,1157565308946088000),(1499,572022031244599355),(1500,32947065962167475334619174),(1501,17613609726801645310645872814238875652),(1502,35738289143849),(1503,1157565308945825846),(1504,68726725271643),(1505,68726724976693),(1507,68723839320109),(1508,6510190624),(1509,76473302878739515617616004),(1510,262474118076930293647676858374),(1511,29140078370836),(1512,563017031013433421),(1513,14905541226988472623148),(1514,486445939729899561),(1515,307040565503865496674123653161),(1517,17576657325142886343519248708780741874764089810026232228945924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25bc1b780d71435 0x28dc21a82f107fa 0xe041d1820b0002 0x82e3b7836f01ae) (w 0x1d8221ac54912c5 0x35c1c0820b07a6 0x15aa06bc00106de 0xedc406420b8136)) (q (w 0x1dbc1f883f5146e 0xdbc54f8019078a 0x3840d78130876f 0xeda2d5c1ff053e) (w 0x14c41b783c5065e 0x1821dbc071147a 0x15c2e280b7038e 0x63c3978313063a))) (q (q (w 0x173c2eb838105f6 0x16cc1df85c1113e 0x22ac4d285ab175a 0x45c05f827b164e) (w 0x1d8436987010ed2 0xfdc1f883b70006 0x1dbc298836f07ea 0x1c40008a37147a)) (q (w 0x8a41de405781ae 0x18605f892f0b56 0x2c84030811913fd 0x1d40388a370ede) (w 0xdbc1e9838100f6 0x16dc16c839c80c3 0x10041798060863b 0x1ec18e86370ede)))) (q (q (q (w 0xdbc2988a3700ea 0x152c02b80d70dae 0x1af41b785310ede 0xf3c4dd4061947a) (w 0x1841fd83fd0a8a 0x1dbc1b783d30702 0xc760ef859c80c3 0x259c10784c504dd)) (q (w 0x45c231846109f2 0xefc19d8bda877f 0x2eb431b860300ae 0xe043b785c11002) (w 0x28f451b89a507a6 0x35c08b8b271156 0x1861b7853100c2 0xdbc03083d3065d))) (q (q (w 0x1860388a3d0a62 0x16cc2eb8b7b0e5d 0x45c59389a51156 0x15c03080030f12) (w 0x28f4298807101ae 0x220c02bc001146e 0x35e0d7829e80c3 0x10aa197c00b0cb1)) (q (w 0xdbc03080030b6a 0xe02b8a3d0ede 0x15ac18d858713fd 0x9043738381077a) (w 0xdbc03a807b07a6 0xc51b876f0a62 0x18dc2a5840080af 0x1ec1208bad077a))))) (q (q (q (q (w 0x1dbc298836f00ea 0xedc0018a37147a 0xf4c4af406180ae 0x1842c98056876f) (w 0x98c2f940578006 0x15e02b888280c3 0xc4c03a85870dfd 0xf1c20f83830702)) (q (w 0x28dc298836f0172 0x1dbc1f883f50ec2 0x4001805717ae 0x1f1c0da85dc8003) (w 0x16e45d9862d01ca 0xfd41f88b730c3a 0xe2988967146e 0x241c02bc8a90ad5))) (q (q (w 0x1f3427e43bf894a 0x2f0421f843b0c5a 0x28f400187c9074e 0x1ec03a876f146e) (w 0xdbc1c080011302 0x249a001c53112ce 0x1514400882303de 0xdbc1c089670006)) (q (w 0x28dc51e876f0a62 0x2c82001c0750002 0xc3c141ef946e 0x2c82001c3b707a6) (w 0x6445a5442b95a2 0x10ec25984350323 0x64221dca370b72 0x15a20c8ca370b72)))) (q (q (q (w 0x110c0c884f10492 0x14c4316843b037a 0x10fc5e08628837b 0x28dc2dc876f1302) (w 0x225c03a807b037a 0x41b783d30702 0xf4c2b5443b8006 0x2aec0c98b908967)) (q (w 0xd04259809b0142 0x17bc088843b066e 0x3943b78a370b72 0x10fc298843d086a) (w 0x225c03a807b037a 0xc1e9836f0702 0x2e3c57040a18002 0x1ec0de843f0142))) (q (q (w 0xf4c44b838100ea 0xedc000800306de 0xdbc03a83828007 0x38412981fe8143) (w 0x16e435e862d0dae 0x6f651b8b730dd6 0x14c40de86310dd5 0x1dbc16082bf0142)) (q (w 0x1c40018001147a 0xdbc1c0836f0706 0x1430b8b0e8143 0x5a40c985f2837b) (w 0xe740f5820d01ca 0x2b8408a862d1766 0x17fc30e81bd0b72 0x14c41fa83f116e6)))))) (q (q (q (q (q (w 0x10ee32f86d28683 0x45c00887490419 0x46298843308da 0x1d2c3b486410eb9) (w 0x148c0d6890288db 0x11b45d8856984a6 0x250221dc43b017e 0xf641f080c113ce)) (q (w 0x1c044cc86f71762 0x4ac1b780110876 0x1814008c43907de 0x16fc30180108877) (w 0x39419d81690326 0x2ecc1ce81eb041a 0x16e457081150c5a 0x1d4298843b0c3a))) (q (q (w 0xafc51b82c10682 0x41b783830702 0x1dbc51e80030142 0x3941358b4c8023) (w 0x45431681eb041a 0x18a42dc816995c2 0x1d400883fb07fa 0xe0c1c082c1057e)) (q (w 0x1dbc298836f0142 0x1bda008c001146e 0x42c37040a19706 0x29ac369443b8dd6) (w 0x10ec2c3c6c908db 0x28f41e384390dae 0x4095876f07de 0x10ee00883b50006)))) (q (q (q (w 0x25ba2c9c3c70021 0x28dc1b783d10216 0x43b783a30872 0x441da85930142) (w 0x11b40958a3d0006 0x164c050876f07de 0x28f40018011076a 0x18345cd86168217)) (q (w 0xdbc219891b1766 0x11b60008a370a62 0x1afc3808aed0e05 0xfbc51e80a10216) (w 0x11b42c983b50006 0x1dbc00883a30876 0x42e0b48a0c8143 0x5a605f80030565))) (q (q (w 0x18b40f180e10401 0x6f42dc420195c2 0x80450683850582 0xdbc1e886290c3a) (w 0x441d18a370a62 0x2841fe80010876 0x5a429182530ede 0xc1f78a3d0b0e)) (q (w 0x1dbc2c98011076a 0xec08a813482d3 0x6f433585c1038e 0xbec4a5861d06d6) (w 0xb0415f837f0c52 0xfbc51b853106de 0x421d80110746 0x1dbc05080c107fa))))) (q (q (q (q (w 0xee2c981690dee 0x4451b85310215 0xe143b780a107fa 0x421d836f0076) (w 0x13f2008c01107a2 0x7145c68433043a 0x14c437f839d00da 0x2af201dca370bfe)) (q (w 0x266a036c551045a 0x1b427e85eb043e 0x14316843d0172 0xafc5b985ff0076) (w 0x14c41b783830702 0xc0008a37147a 0x1dbc1f883f707ea 0xd0201dc3c70022))) (q (q (w 0xdbc1c082c1057e 0xec0008a370ede 0xc375403b878e 0x15e41b284ba80db) (w 0x168c2a9879b084a 0x2c32440a18a46 0xf8406089e70217 0x1bb42d180a107b2)) (q (w 0x10e43b783ef0dc2 0x1af403680010076 0x10fc5ea406d947a 0x54c2dc835d0c5a) (w 0x18a4160853100ea 0xff42fd862f0bfe 0x28dc1fd8381057e 0xdbc008838300da)))) (q (q (q (w 0x54e3b7803b0002 0x48e51b81231641 0x5920b4c3a307a2 0x28dc3b781c5093a) (w 0x4403681530002 0xafc01d81ee80db 0xcec000836f0702 0x2c32241538ede)) (q (w 0x19120b2c36506be 0xe840b282e7008a 0xe0415e82d502a6 0xec001874b06de) (w 0x54e298836f073a 0x54c1d183d112dd 0xc51b876f06de 0x115409341538076))) (q (q (w 0x49e08b8bb30262 0x10fc254862d0321 0x15042d084bf09ca 0x98c12f81270e8a) (w 0x14c40e284a104ba 0x1d342a98075146e 0x1b401d876f07de 0xe04160838302a6)) (q (w 0x596000836f0022 0x6461b2835f128d 0x1dba0dec00b0ca1 0xe0415f803b0246) (w 0x48e000836f0022 0x12fc2478aff1529 0x974451859d0a82 0x168c09581c50942))))))) (q (q (q (q (q (q (w 0x2eec09a41ef8aa6 0xb7c1738039172e 0x64421383e1128e 0x98c12f81270ebe) (w 0x7bc06081c50942 0xfbc51b81230742 0x54c03684390ede 0x41c082c1057a)) (q (w 0xdbc1c1807502ca 0xec0b441238022 0xee3b780110246 0x1dbc00082c100bd) (w 0x17e03680110076 0x17c1c08ba90709 0x44036803b04ca 0x2fc481401186de))) (q (q (w 0x2c0c34c85a50077 0x1b3c00084390eca 0x443b0812b147a 0x1c6437340018006) (w 0x12641c18071107a 0x29ac581405f892a 0xfdc3a3805f076a 0x4436787610002)) (q (w 0x1dbc51e83ef0006 0x3ca000c53106de 0x12944ab856b02ea 0xa8c0e6889e8007) (w 0x2dcc2ed80028023 0x1ae454f82c1057e 0x7cc51b800106de 0x16e4455875c80bf)))) (q (q (q (w 0x51403a810f024a 0x191407e8b9d039a 0x2dcc2ed8003009e 0x1c41c082c1057e) (w 0x7cc51b853106de 0x17e3c1800100be 0x1abc44e85a70639 0x9ec18e406d8cfe)) (q (w 0x9ec2d3801081e7 0x1b41df874b03c2 0x402f8a01017e 0x1f4350401187de) (w 0x48e0f28ae080bf 0x12944ab8acf0005 0x4438805e8007 0x1e0c03880bf0022))) (q (q (w 0x49e03e86be8023 0xafc5b985db0005 0xdbc54f8af50582 0xe3808001146e) (w 0x30400088710d49 0xc3c186f700e2 0x48c56a40038022 0x45d186ba8023)) (q (w 0xc38180bf0f06 0x334436806c8007 0x1b6000836f0d5e 0xaa40a9c25104e9) (w 0x9d41514165854e 0x5940e681d3108e 0xab4484880c82cb 0x6432e820a82d3))))) (q (q (q (q (w 0x27ea0f0c1690323 0x74c13a41ef8a4e 0x782100c2a30552 0xfbc03683f507e2) (w 0xdbc1c183810032 0x1aec35c838300be 0x1b6001800106de 0x37406c8ab90d29)) (q (w 0xe040c8875483c3 0x128c36c420b86de 0x114c148850f0a2a 0x149c0528519040a) (w 0x105c0b2820b01fe 0xaf400c81690166 0xdbc1fa83f10702 0x59603881e107de))) (q (q (w 0x198a079c5a701e5 0x14641148381057a 0x1d2c07f8527014a 0x3cc1b781650e86) (w 0x3ce1f7807103c2 0x1b4a0b2c07d0fb5 0x640b4807d0322 0xdbc1fa83f10702)) (q (w 0x646001806d01e6 0x3cc0c8816510e1 0x3ce03680710006 0x198a0b2c07d0da9) (w 0x149c05285190452 0xaf40b2819181fe 0x3cc3b487570702 0x1b4001836f00e2)))) (q (q (q (w 0x3ce004864880db 0x49a036c06d0f05 0xdbc1c082bd0322 0x1a9438086f900e2) (w 0xe001806d0002 0x1b617882f30801 0x1ed2001c0030f05 0x7fc10182a103e2)) (q (w 0x7862918253035a 0x1f2c100824d0f69 0x169434080bf0403 0x87600586008417) (w 0x80210fc7b5054d 0x82402f42018b4a 0x19fc05f838300e2 0x17e2d2800106de))) (q (q (w 0x82a128ca0103c1 0xc02f8251104a 0x94607e864680bf 0x1aec1298a0103fe) (w 0x3ec0a742918002 0xa440b242a194ca 0x155c34142918f06 0x196c3da87d30496)) (q (w 0x148c12989bd039a 0xc02f8290855b 0x2f44fc866a80bf 0x25e40a242918166) (w 0x143c13f8ae90346 0x3f40ff8205100e 0x1a1c29186430086 0x1c409387030aa6)))))) (q (q (q (q (q (w 0x1e0c00086a506de 0xace13f816a824f 0xe02f81270005 0xa2a008c36f0021) (w 0x17ca02fc26312f6 0x17c093c96502e2 0xbce35c86a305e3 0x49c14681930511)) (q (w 0xc7635e86eb0476 0x4402f81270da5 0x17fc3c1896b063a 0xfd4189841705f6) (w 0xdbc1c0896b07e2 0x15ac142877a824f 0x49c24d431d879e 0x17fc05c82f2824f))) (q (q (w 0x42f883f107ea 0xc1b7838112d6 0x1c41df816885e7 0x1e0c1b783810032) (w 0x17020b4c0b90dd6 0x1dd43ae85c300ea 0x19ec024839d05aa 0x107c178835506b6)) (q (w 0xe0400c82bd12d6 0x2e43c1836f0a62 0xfd417d85ff02d2 0xbcc001896b07e2) (w 0x1bac0c886e282d3 0xe0418d831c8323 0x12340f742f186de 0xbc40f7c75501fe)))) (q (q (q (w 0xafc189841f0322 0xaf43c1807102d2 0xbcc1b780030702 0x64627a81f682d3) (w 0x49e0018169024d 0x5a61b785310a95 0xef2178c5f50c49 0xc0b48b210482)) (q (w 0x21c2179ca37024e 0x1ae43a5831d8182 0x1c4093800105e6 0xc6c2cf41278f06) (w 0x27ea19dc36f0702 0xcec0f74341891a 0xe0415f82bd00e2 0xcec35c41ef86de))) (q (q (w 0xc000812703de 0x122454141278f06 0xc19d82f283df 0xcee22c812085e7) (w 0x8ae11582370be5 0xe0c179807d0da5 0x159a093c36f024e 0x12a42f742f38322)) (q (w 0x201c070818f0886 0x78c0f58203040a 0x10cc2e184fd0b72 0xef6291853106de) (w 0x14ac146816f0e45 0x2b8427c81eb0f8e 0x2e403a805f0dfe 0xfd43c180010d46))))) (q (q (q (q (w 0xc1c082bf07e2 0x1b9221dca3706de 0xe7416a82d90eea 0x1d420f86ff06aa) (w 0xe0415e804f0172 0x10f6298836f0f06 0x8a407087230519 0x13e40f58203040a)) (q (w 0x17c37f8ae103c6 0x49c29180b900ea 0xfc41fa878300e2 0x28dc1b780030702) (w 0xfc41fa843b087a 0xc4c406443b8006 0x28dc21ec0b9083e 0xe0400c83f107ea))) (q (q (w 0x10ec001878306de 0x3044f3821c8877 0x168c05083d907c2 0xfbc00086bb0d5e) (w 0x23aa236c43b024e 0x13c43880a10846 0x14c41b786e10dda 0xb459a40a1857a)) (q (w 0x80c427824f100e 0x1d14570848b03c6 0x1a4c16a85230526 0xdbc3498075077a) (w 0x8121dec071146e 0xef224ec0dd01b2 0x1d321dec071063a 0xef41ce44a1863a)))) (q (q (q (w 0xe9c250853106de 0x1c405081691642 0x10ec51b812707de 0x10e415f82c108da) (w 0x2861b783810f06 0x201c287827f1221 0x148c24e80a5040a 0x1d6c1ce42c181fe)) (q (w 0x32c1b5842c877b 0xc6c27481c90cca 0x168c1f783bd0626 0x11b613f859c877b) (w 0x1aec35780750779 0x64000853106de 0x14642b88452877b 0x148c07f80a50582))) (q (q (w 0x29418e8742814b 0x1d5c07f8340814b 0x148c1f783bd014a 0xe0c1c082bd00e2) (w 0xc1b7843b0142 0x9fc59d40a1824e 0x4fc35e40a58a82 0x1b3416a87748583)) (q (w 0x13c2e18355073a 0x1d435086ff083e 0xafc17d80110172 0xaf451b80010a62) (w 0xdbc05083830702 0x4600183f107ea 0xb04008813f0d95 0x10f2008c0030142)))))))) (q (q (q (q (q (q (q (w 0xfc400884390032 0xe0c1c08a3707ea 0xcba001c36f0006 0x279c21488b107b2) (w 0xfbc36485a30182 0x2841c1812700fa 0xe0c0b2800306de 0xf1c001c0a106de)) (q (w 0xf440b48b208023 0x28dc00880030746 0x4605f82008007 0x1992050c5d701e9) (w 0xcec27e41279456 0x5a659c82a282cb 0x2502001c0030edd 0x110a160c40d081e))) (q (q (w 0x22c410e433b81c2 0xef60e486da8683 0x18021e8c3f70edd 0x1abc066843b93d2) (w 0x10f600086a107a2 0x1a92250c1970241 0x10f60018001087a 0x592156c5a90559)) (q (w 0x844109858904d6 0x220c0388ad282cb 0x12343da814e8a57 0x195a2a5c0ff0496) (w 0x2b4c041800307ee 0x2fc15686448aa3 0x154456980830a56 0x227c29181ac8aa3)))) (q (q (q (w 0x14ac2a881610d3a 0xc7437b452b887a 0x190a2a8c00307ee 0x10f429585510106) (w 0x1f6c438843c8a57 0x1546295800307ee 0x1a3c15481d304e5 0x9343da88de8553)) (q (w 0x15c62d482a904aa 0x15c43698b8b0aa1 0x1a0436487db0d7e 0x10f400183f70a56) (w 0x30421d443d8ede 0x400183f70d5e 0x4844f585e68a57 0x83422d8199006e))) (q (q (w 0xff41b7839d1692 0x14c4000800304ca 0x116e295876e8243 0x1b82295c4c90b1d) (w 0x116c00183f7063a 0xc740418648863b 0x1af43b7843d0242 0xc74090876e863b)) (q (w 0x15c436b4121887a 0x10f60608570863b 0xa1a22dc17703ed 0x2214090455192d2) (w 0xef605a83bc8ae3 0xfbc0908a2b0cd2 0xfdc1da86e10182 0x1a1418e45878006))))) (q (q (q (q (w 0x161c412431d8182 0x1b842b886eb063a 0xc7600183f70242 0x1a8a264c4c909c9) (w 0xc763b78001063a 0x47e08f85e50c51 0x188427e845905b9 0x84c10885e70b12)) (q (w 0x14c41ce83fd02ca 0xdbc09181e50002 0x1dbc18e81210006 0x8a406b891e8007) (w 0x1bf406382ad12a6 0xfdc12e82650e8e 0x1a64298858d0b1e 0xc35a84950932))) (q (q (w 0xc36786e70002 0x486373800281af 0x29d20b2c3b70005 0x26bc1c2875100e2) (w 0x81419d89fe855b 0x18ba16ec0710032 0x104c1ae84010c6a 0x124c48f84e30392)) (q (w 0x125417c82f505ee 0xab416e878305ef 0x124c0b287610a46 0x435a871705ea) (w 0x7b40f180d70d9e 0xc24b849909fa 0x5961b785310242 0x124c2b28283123d)))) (q (q (q (w 0x2282141c0030932 0xbdc0528383100e 0xa0c3b085530a46 0xb6401b8759041a) (w 0x1d9434c8165073a 0x78c1f7812101ae 0xdbc24b849909fa 0x48600186cf0a62)) (q (w 0x1d841da886d03c1 0x48437e83b7132a 0x1b3c00086b506de 0x1dbc00180d70eca) (w 0x13f40f286e68003 0x125c1b784990a62 0x2752000c0030002 0x1354233400383ca))) (q (q (w 0x486313803081af 0x12943654165889e 0x3ee07d885083c3 0x4a2141c85102d5) (w 0x232c14142ad8916 0x53c0cf8807158e 0x3fc027848d0296 0x15e41928a7a8507)) (q (w 0x25a426442dd8e1e 0xbde0b784e485eb 0x7fc0f880f902d5 0x46c22f40f98406) (w 0x12ac5cf431d898a 0x13a419c84e48677 0x13342a08b1a876f 0x125e1d583e488b3)))))) (q (q (q (q (q (w 0xb8226ac2670aa1 0xbac17785518686 0x161e25f84688ae3 0x123408082cf089d) (w 0x40416781210b13 0x67e0cf81288243 0x256a2c9c10f0425 0x10622cfc213032e)) (q (w 0xb5c5ac45ab8c22 0x47456f45bf85b2 0x161e16a8586823b 0xe122e1c35b09cd) (w 0x6e0fd8b630036 0x73e0ea81cf02d5 0x1820eac1db01e9 0x9cc10f406184be))) (q (q (w 0x2fc1548255049a 0xaa625c87aa843f 0xe16206840f0215 0x3422ebc2730545) (w 0x294413a40d181ce 0x16641a789108bb3 0x27a4321434f8aa6 0x155c49987d28bbb)) (q (w 0xa9448981d103ae 0x17962fa8b168bc3 0x179e0fe87e30cc1 0x9fc40382a91059) (w 0x31c2eb42a99222 0x17b60c181088bd7 0x147c2258bcb08a1 0xb3c08384508be3)))) (q (q (q (w 0x17ae2f586ae8c07 0x15f2302c48513e1 0x279c10e855507b2 0x147c24286af1162) (w 0x41e880bf0c0a 0xaf43f384508c1b 0x8a403e86118f9e 0x181428f84370c1a)) (q (w 0x87a306c00108e2 0x11c430bc04f0fc2 0x532306c0010c1a 0x1d1230fc7e10f6a) (w 0x12143594627904e 0x189e06686268c63 0x18d634b821f0c61 0x1aea306c0010c1a))) (q (q (w 0x121433f4637890a 0x2c15a85f08c73 0x1764488834f0756 0x1e343d5832d0c72) (w 0x147c21b86370a82 0xc2231fc4710c0a 0x17644728309899e 0x18fc30286370c72)) (q (w 0x190623f87428c7f 0x18fa32dc04f0fc1 0x19760f984710c2e 0x121435986270401) (w 0x183432e875f0d2e 0x1a82306c00106de 0x40c2eb4627890a 0xf1c1fb8a03086e))))) (q (q (q (q (w 0x17aa2ebc60508e2 0x11c408185d7090a 0x189c0d68605086e 0x183400086050a3e) (w 0x40c12986268207 0x51a081c60d0002 0x3fc07d87b5005a 0x40a07dc4370496)) (q (w 0x40e00084710c2e 0x51e016804f0c3d 0x40e00081030c69 0x6b430284af0c6d) (w 0x18fc129863f0a46 0x11c408186170c62 0xf4435741038002 0x169431b85a9090a))) (q (q (w 0x7ba125c1030002 0x1d0a0f7c2cf0202 0x1ba257c47f10d2 0xe0c00d81f90132) (w 0x2b840f2836f00fa 0x6e21c836f03ca 0x16a400d88690dc1 0x199a00dc5a9095e)) (q (w 0xf1c15081d910ee 0x1b2402783f70d92 0x16a4238801b1122 0x2ec441386d48037) (w 0x6e2d2836f0036 0x266480847f0c79 0x2640f8802d0c3d 0x148c07d804f0fe2)))) (q (q (q (w 0x196c0818a370036 0x6e00084710496 0x1d3c2a588690d99 0x196c23f8745009e) (w 0xb459e409988e2 0x6c12a8299049a 0x4238824b0132 0x1ad200dc1030b52)) (q (w 0x11e4000402d890a 0xc2200dc01b0133 0x3ee472825504ea 0x1d3a081c4f11129) (w 0xb24409424b88f2 0x147c0f786428533 0x11fc23c86f90df6 0x6c00084850d4a))) (q (q (w 0xa8623b89848037 0x161a184c0bb0079 0x9f415944af821e 0x134e26988588567) (w 0x134a2c3c0d103ed 0x89412c44d3869e 0x5062618140844b 0xcaa2ebc0e303ed)) (q (w 0xc644cb40298052 0xcae2d38b408633 0x24922f5c53f164d 0x12144e5460d8a7e) (w 0x187e29c8a928c2f 0x2e4a301c5270c05 0x28dc2e2463588fa 0xa4e15782928b8b))))))) (q (q (q (q (q (q (w 0x1ba231c53d08c5 0x14f418e406f83da 0x4860238120863b 0x3e20a3c48b028d) (w 0x14e427740f9835a 0xa7629f829c89df 0xa31fc5a716e9 0x124c19d40038a66)) (q (w 0x197624988d48677 0xc0a2dfc2af0b7d 0x12540a043038a6a 0x198e2968b488283) (w 0x2d12341c2af0fad 0x14dc503468f92ee 0x34e29f80d28d33 0x2dda037c37700dd))) (q (q (w 0x11fc1df469b848e 0x244452b8ad8877f 0xaf416a82e48db3 0xaa620582a885cb) (w 0x2e5237fc0c113cd 0x279c1a0471784ba 0x15541ec82dc8683 0xd0606083408e33)) (q (w 0x1c8e20784cd11b5 0x132a23dc47b0261 0x93c0ae413d827a 0x6842ce415d8a46) (w 0x1cbe207832e8343 0x3e23a4c403065d 0x121435740f9900e 0x13bc25784ea8ea7)))) (q (q (q (w 0x1842257c3f71022 0x4238807d0472 0xc4c1f8871489d7 0x107c42a8019066e) (w 0xf1c05c83810706 0x181421c801b06de 0x1a8a016c001005a 0x168c1544381890a)) (q (w 0x18dc2a0802d0ea6 0x147c23c86310c72 0x101421442a98c0a 0x12141a044ef87b2) (w 0x20621a0c0c109de 0x184628f83b50ade 0x49a38ac35f1509 0x1c5410e840514d2))) (q (q (w 0x3041a08611090a 0x147c275801a824f 0x11e43188605086e 0xd0600086270002) (w 0xaa61a082a90001 0x1d4c1c08265024d 0x10dc14c82a9005a 0x181423c851f0c62)) (q (w 0x4238801b06de 0x49e3d88744805b 0x1a5a07cc52301f1 0x92a154c69508ea) (w 0x140c2be424b88fe 0xaf458343418a22 0x423887cf1592 0x1a521c0c02d009e))))) (q (q (q (q (w 0x1f4448450388fe 0x2b22308c3810002 0x5340d18b6505aa 0x3e40ac8163024a) (w 0xe0403885030c22 0x4238824b009e 0x11e43664163805a 0x184623c87448703)) (q (w 0xb428f81ef0cb1 0x147c21b84eb02c6 0x1daa0f7c01b02c6 0x40f78381147e) (w 0x196c141401b8036 0x58c016800108e2 0x3a42f3401b8036 0x7f407886c2805b))) (q (q (w 0xac4f640f1922a 0x121c16587fb0be2 0xf8c10e4163886e 0xb1c4a041ef87b6) (w 0xfbc1fb865e89d7 0x197e07d878c8bcf 0x1f4a015c02b0719 0x1e02361c2a503a2)) (q (w 0x1bc629085530de2 0x10642d583751231 0x128c26c86d08b57 0x1d6e24186608da3) (w 0x99c295476f8946 0xf641f08ac28eeb 0x13e416184448ef7 0x10dc24387fa8587)))) (q (q (q (w 0x1e2621b8b848f07 0xcba3cdc36505dd 0x2f4a206c40f081a 0x40442d47ad8382) (w 0x8f42f947b1886e 0x1eb414647c9845a 0x90c2f947ad8512 0xf8c1c247cd8462)) (q (w 0x24bc2a0865f1292 0x102c36c43858dda 0x1b662a985410b46 0xe1629086850709) (w 0x1f3e165836b05dd 0x12be1fb8773095d 0x14fc10980370731 0xe661a3846e806f))) (q (q (w 0xb4c168830f0569 0x3a407180d28fa7 0x21f2069ca3703ca 0x89c12c47d78336) (w 0x1f861bb839a844f 0x205a3f1c09b11f1 0x2a6a3f3c26b0222 0x97451647f1838a)) (q (w 0x128c1aa8bd49003 0x1dd2406c579085e 0x724332477589ea 0x1cc22a4813838a) (w 0x20660428656902b 0x1c40428a270c91 0x19245498646904b 0x20b4011808e905b)))))) (q (q (q (q (q (w 0x20944f680c10a62 0x7940578168904b 0x190c32485a914d6 0xf7c0388085011a) (w 0x2c0878398811b 0x190c19081e50426 0xb5453584270dae 0x3041cd839d07de)) (q (w 0xdb428689ed07be 0x23447083790a2e 0x1962046c531104a 0x2341ef80af96f2) (w 0x5a630f874c811b 0x1f8458b81970be9 0x3441bb85eb0c1a 0x1c4c0ba81e51386))) (q (q (w 0xc860f289450f4a 0xc841ccc2690421 0xe64068432183ca 0xe721ccc1e5128a) (w 0x1f34199812313d6 0xf8c1c88b5706da 0x14845bc82cd07b6 0x794108826b0e8e)) (q (w 0xddc58b87e0904b 0x23e407180d30bea 0x20940fb8b0b0d5e 0x195c1358269001e) (w 0x7943a384570422 0x5a437b8819017e 0x234364874d0dc2 0x21fc47c408d8a62)))) (q (q (q (w 0x23ea412c0e902d3 0xb4345882d80e2 0x21ec0fe48398a42 0x115241ec0e90d16) (w 0x1b72427c07300f2 0x23439986c50c3e 0x213c3e648518036 0x1f9c42dc94510ab)) (q (w 0x79410f86ab0642 0x1a343968a370dba 0x6c2d486c50a6e 0x6c346843c90d3) (w 0x1f8413485e4887b 0x38c1cc83770c1a 0x7943f388f903ee 0x1cb451b88690dba))) (q (q (w 0x1b14393843d0d56 0x2144379801b0a6e 0x10f600d808d0e66 0x2c622f2c1e511f1) (w 0x7a44ba485180f2 0xde41c5486983fa 0x21ee29083db10db 0x2c7243ec24312b5)) (q (w 0x196c33f487f83ca 0x7e41b6895c910b 0x1a2244ec77d0736 0x276c229482d905a) (w 0x8260438208913f 0xd6c33a48a1817e 0x1c3c194838c9147 0x22a62a985210f02))))) (q (q (q (q (w 0x7fc28a890b0af5 0x235615e86889157 0x7943f3885b0f49 0x144c1c5485b8a6e) (w 0x114c566839291bf 0x23ae043820291c3 0x2d5a47dc8fb1321 0x28ea481c3db07c6)) (q (w 0x21c5ce490b84f2 0x2496165887a922b 0x240c3c084b716ae 0x14c410a49278e9a) (w 0x293a499c117042b 0x94c475494b897e 0x143c29089330d92 0x1abc1a785410e8a))) (q (q (w 0x1a4c2ec89270dc2 0x22a2493c6f70e9a 0x2aca499c3df010e 0x1f4c187800b0572) (w 0x12dc1ef8a6b0806 0xde45624953956a 0x2a243c7822692b7 0x14841ef879306f2)) (q (w 0xc3c15a838a844f 0x1c642898085151a 0x33416e8395085e 0x2c1216ec3df0a42) (w 0x13444854719819a 0x25761ef87189217 0x2a2c3bc878f0449 0x1de62038425068e)))) (q (q (q (w 0x1c4c14e807312e9 0x110621984410036 0x258e1ef85211371 0xb724b4c50d0725) (w 0xae24b5c3df0e32 0x2dbc269496f861e 0x14843c986f1044a 0x101c22c497587be)) (q (w 0x8a443488f888b3 0x110c18d84a312da 0x10cc0748bb31626 0x18b422a49798036) (w 0x79c0f480191382 0x23e434581fd09f6 0x14c424180e912ee 0x216e51b885a9303))) (q (q (w 0x2e411c89810db5 0x26160c787c89303 0xa2a4c5c7c916b5 0x6c64c582630362) (w 0x1d8e49585ff0ec5 0x5a24c6c7c90519 0x15f43c082290946 0x5a62a980e90a42)) (q (w 0x23d24c8c05b0049 0x2cc2b448f596f2 0x26564bc87448ad3 0x26a24cbc08711e9) (w 0x267a4ccc2a1025a 0x2d3c3b1899b8a62 0x27044c64763883a 0x238616588e0931b))))))))) (q (q (q (q (q (q (q (q (w 0x25143f082690b0d 0x2824068458783ca 0x1f842c381f7128a 0x72068c99303ca) (w 0x1a8a0c4c0670312 0x1a8432f86b30882 0x1ac433f86a50d76 0x128c30282290a42)) (q (w 0x11060c584bb0622 0x1c4c4f9807112d1 0x5a437c86e304ea 0x12c03245878a42) (w 0x68c27288dd00cb 0x239432f84bf0356 0x1a5437c87570b0e 0x18141148521104a))) (q (q (w 0xca419883250946 0xe2a2c3c18b0976 0x9d44f988dd8a1a 0x1b5429086810d7e) (w 0x12fc4cc84e492d3 0x1b5432f86cd12d2 0x161c36586bf0d02 0x128c30285210882)) (q (w 0x11060c584bb0652 0x19942c3c91313b1 0x1a9412688e5016e 0x199a32fc0b30cfe) (w 0x93447280b70b0e 0x19a2c3c6bf0d02 0x25a648980590186 0x20d412688e50cca)))) (q (q (q (w 0x26661fb867f0d4a 0x267e41280d10dc5 0x28cc1fb82290a62 0x25a433349a58c0a) (w 0x1a0441a824d11ca 0x128c4cc89a50d7e 0x62c25d8331064a 0x267a4b4c44107ee)) (q (w 0x161c51983f70452 0x11044b480b30cbe 0x62c25d83250662 0xcc630285310946) (w 0x1d5c35d88390da9 0x161e49f821c8883 0xfdc20e84d91349 0x197e49f832e89b3))) (q (q (w 0x8a406888390dc5 0x28cc2c3865f1073 0x144c2aa844107ee 0x148419887810af2) (w 0xcc630282290a62 0x11b22c3c0870719 0xca42c3465f87de 0x161a12bc2570976)) (q (w 0x15e42aa8941058e 0x1484198825304ae 0x174064801c84af 0x19941aa82c79226) (w 0x19fc17e8835083a 0x1741b0801c8663 0x2dc33285879226 0x95447283310166))))) (q (q (q (q (w 0xfdc17e867f0d4a 0x239416386668663 0x1a041aa835b04aa 0xcc426c841d0d7e) (w 0x11041fb85310b1a 0x155c2a982290a26 0x148417e870f0a86 0x161c33342c78c0a)) (q (w 0x1a0412a88e5016e 0xb1c05988390d7e 0x11041fb8a330662 0x144c30282290a62) (w 0xbf438785530aae 0x1a1c4cb42c78a42 0x95e12b82c704a6 0xb1e13c84d1149d))) (q (q (w 0xcc6489805d0039 0x2cc05b83550cca 0xb1c432841b0832 0x7bc126825511ca) (w 0xf8c1da867f0d4a 0x25e407d81bc858f 0x269c187832f128e 0x9d4268859c8883)) (q (w 0x1a1226cc25511ca 0x136434a86810bca 0x63c34745878452 0x23e447284f903ce) (w 0x1a7c39086d501d2 0x8a422085870eae 0x23e40f286d69073 0xfc441c86f90d7e)))) (q (q (q (w 0x8a41f783f707ea 0x161e20785869073 0x1b544b4c77d11f1 0x8a422085870eae) (w 0x1be44b486be8883 0x209427a881a8b0f 0x206e4d3832f11f2 0x954126833111c9)) (q (w 0xd6c33386810663 0xcc4451497986aa 0x206c4bc89690d2a 0x2cc1aa85870882) (w 0x14c441c841b0832 0xb0423644418452 0xdb43c3481b89a2 0xfdc41cc64313fa))) (q (q (w 0x2504403881b0e06 0xb1c22082530d0e 0x95c1da83db07c6 0x253a12bc6050a42) (w 0x30c49a44418166 0x107c1aa835b0cca 0x12ec0c0818d0882 0x1e3419683b503de)) (q (w 0x1b0a451c5210f56 0x2bc433246c38192 0x97433f85210d86 0x14842be85430b22) (w 0x228c43286bb0a62 0x2dc45d8664929f 0x21944a783b50836 0x228e33f86a51146)))))) (q (q (q (q (q (w 0x20b6290882d0059 0x145441688eb0da9 0x15f43ab84a30a26 0x253e290878d073e) (w 0x19f24b4c27b16cd 0x1a7c1ad88bb9176 0x18b403985c092f3 0x25cc18984f705f6)) (q (w 0x1d6c34489770886 0xfc41fa853101d2 0x9ec05f82a48c5b 0x25ce25d81810d13) (w 0x25e64bc89978f56 0x24bc0f287e31385 0x1b5405b867d0bc2 0x2cc4cb87570d3e))) (q (q (w 0xed42908979083e 0x1814451894f07c6 0xed42b4841a8bc3 0x123c1c48aca8ad3) (w 0x25242878541040e 0x1eac25d81870b3a 0xd5413d83e30a42 0xe261f783b5083e)) (q (w 0x12ec1c480b312d1 0x15a41f185210f56 0x1814451894f0bc2 0xe2434f803a8713) (w 0x18b420f403b8bc2 0x20943ad809b0836 0xd5449a866a8713 0x106c20c80b3016e)))) (q (q (q (w 0x19ac02d80648ad3 0x19620f835506b6 0x12fc103850f0b2d 0x19420b84e3010e) (w 0xe2435f856907de 0xed41ed81811282 0xcb425d8187031a 0x154c3d5857d0946)) (q (w 0xec37c86ef0e06 0xee45186050a42 0x1a5441a86c30ce9 0x1b0c333406587ee) (w 0x1944168681106a 0x974289839f0946 0xfdc29886050b22 0x196290857d0a86))) (q (q (w 0x14c403280b30f89 0x1454475852107ee 0xec45185210afa 0x2cc151406584ae) (w 0x5b41ac86988ad3 0x1dcc2a1857b0976 0x264c51985910fca 0x9742b445e187ee)) (q (w 0x14c420d84190bc2 0x1941da83e307ee 0x19612b803b0a42 0x20b435f808711f5) (w 0xe7c2be84a30a26 0x15ea2b4c6f90a42 0xa425d83910a26 0x18c034802502fe))))) (q (q (q (q (w 0xd54335804b00b6 0x10644a080b3016e 0xed41ed83e30836 0xec1fb80650ad2) (w 0x181429082571146 0xdb446982e68053 0xca401dc93f0096 0x204c2a987810e1e)) (q (w 0xa3429885210d76 0x1a8a032c41d06aa 0x1c3c18885ff00c2 0x7042a983f507e2) (w 0x1a9c35a86bb00ca 0xa241468521038a 0xa405c80290452 0x1f1c12f86a280cb))) (q (q (w 0x1a9c35a81c106b2 0xfc40e2817f8326 0xa2420d841f07ea 0xed405c8229051a) (w 0x17fa032c02900ca 0xa343d684dd0d6e 0x28cc20e8b4f1336 0x2e41fb85311326)) (q (w 0x196014822900ca 0xa2c14481b70f91 0xd6435185ff00c2 0x2e420d841f07e2) (w 0x7bc25d833302da 0x1eac2be832d076a 0x1ad435385210aa6 0x150c3d786a282db)))) (q (q (q (w 0x2e420d83b50afa 0x14840b686bb10ca 0xeec2ff87c882db 0x154c27287210336) (w 0xd5c1cf857d0946 0x106c20e8b4f076a 0xa2c14686170a42 0x17fc4c64257838a)) (q (w 0x139439083590336 0x15f4251855317aa 0x71430b8521073e 0x128c3d586ec8ad3) (w 0x1f1c030819b09ca 0x714290892d0bfe 0x185c1fa83f106b2 0x18b60cd84e48bc3))) (q (q (w 0x178234cc64b0f8e 0xed420f8219047a 0x95c1fa83f10ad2 0x714146828b0432) (w 0x95e05c816d0c0a 0x264c519876302d9 0x95c1fb87c30a62 0xa601480650172)) (q (w 0x1a8c28688630e25 0x7f2032c52110b2 0xde40b7839300e2 0x1344272821d0396) (w 0xb2c2fc8065097e 0x10741dd835b1232 0x1ad435385210836 0x63c352867f0bb2))))))) (q (q (q (q (q (q (w 0x1963c084b70946 0x7dc03982f716a5 0x794389829d097e 0x1941f786a30b3a) (w 0x11e416387810946 0x176407d86a10d66 0x1a9435d88e504a6 0x8a421c86a70cfe)) (q (w 0x251403c85c080cb 0x14c43f081e50e26 0x95e46e885882db 0x1b5c34282750596) (w 0x12fc51b891902da 0x8a429084e5123e 0x1e0425186f1083a 0x9d6242841b0776))) (q (q (w 0x2464001836d15f9 0x28dc389816d00e2 0x3245bc806a82db 0x1f2a035c6d70cd2) (w 0x85c3e342f7835e 0xbdc2b4c6fd04b2 0xac41cb42f78de2 0x6fc17b42af855e)) (q (w 0xd5c5a78275036a 0xeec29882af083a 0x148412b42758836 0xac6061818884af) (w 0x3ec48982570356 0x199c12682cb0bb2 0xd5413a86bf0d02 0x1e0425b841d06b6)))) (q (q (q (w 0x5b4376425794f2 0x1c0c12986d50776 0x8a420d841d04ae 0x6fc49e856884af) (w 0x13a41e584bf032a 0x28dc242841f09c6 0x1440aa89b284eb 0x17042e585d31232)) (q (w 0x1cc07185b3000e 0x1c4c0fb894500f2 0xd6c1ac853103ca 0x55648982b0800f) (w 0x19a4126859d0356 0x1b5c49783850d0a 0xd54209835b000e 0xfc41fa822904ea))) (q (q (w 0x2d7a13ac3ef146e 0x176408b859d097e 0x1afc34085e70d7a 0xfbc242853104ea) (w 0x12fc08b8b5e84eb 0x5ac4bf865f0df6 0x94c12786870dae 0x1e0425184b704ea)) (q (w 0x93e24285310de2 0x9d6389807111e9 0x94c36a86ed0d3e 0x95c114824f0e06) (w 0x1a127c02900ca 0xfc420f8229146e 0x136408540078836 0xcba12bc6d70d0a))))) (q (q (q (q (w 0xac6129868109b2 0x1afc4a0881b100d 0x1c15882f78d0e 0x1e20d83ef04ae) (w 0x19f4126805b02a9 0x1c381869f128e 0xf8c20f835506b6 0x19412783b507b6)) (q (w 0xb1c13a40078052 0x1a9412986a10d46 0x17ca032c2290cfe 0x13c42a78b950922) (w 0xbe41ba83a90b56 0x25404e841902da 0x170422a80e30e26 0x28dc3f085b70c36))) (q (q (w 0x7944a281f701ce 0x167204ac531090a 0x12fc0ca84cb0e2e 0x105c32984e309d2) (w 0x25422a83ef07ea 0x25143898a3700e6 0x7940fb80e70a62 0x1e042518229090a)) (q (w 0x2743be81f8812b 0x1ae490806a82ab 0x2dc0aa841906aa 0x5b612682290de2) (w 0xfbc20b892f0e79 0x1b5c3c084a302da 0x1e0425b8485012a 0xcbc165886c812b)))) (q (q (q (w 0x244c02c801d1516 0x1a0433385d911ca 0x1bc4290824d04a6 0x1afa0b6c781096e) (w 0x25405b816d14f2 0x9cc15340958166 0x95405b867d1226 0x254381869f049a)) (q (w 0xaec5b840958166 0xf8c1ed800b0fa6 0x136406f8b5c82db 0x5b42bb8521081e) (w 0x7940fb80e102db 0x2c08441958452 0xf6c12b816d081e 0xa40ca825507c6))) (q (q (w 0x5f40ee416d83e6 0x2e542a086fa832b 0x2a2c1a3825d0b2e 0x16c12b81950312) (w 0x250405b866b0582 0x2cc0f9816d16de 0xac20b6c3e307b6 0x5b417b82530e5e)) (q (w 0x24a0b6c3e307b6 0x1641988277068a 0x93447280b70cfa 0x5b4381869f128e) (w 0xa404a83db07c6 0x1e03280070166 0x30c25f8a0f0549 0xd6c1f786650b3a)))))) (q (q (q (q (q (w 0x1392032c41f0836 0x19422081af1296 0xd3c2a086b308f2 0x1e3425183b503de) (w 0x1a9435d85d90f56 0x1a22032c5210cfe 0x167425f84e5035e 0x106c1f7809384f6)) (q (w 0x2f400e4095890a 0x206c02d81dd02db 0xd6c04a89410cd6 0xb9a04ac41f06aa) (w 0xadc173424f8096 0x2c3e988990096 0x10641aa840f061e 0x24c05b83b507de))) (q (q (w 0xf6c3d584b70946 0x24e29085530afa 0x16c00e827d1515 0x206c33581dd02d6) (w 0x24c3438941016e 0x19404a80b3090a 0x1eac25b84b90946 0x15f41ed83b50052)) (q (w 0x7600385210aa6 0x1b0c46789f70cf9 0xe7c25184b904e6 0x4642dc40938d3e) (w 0x3c27b837708c2 0xb7c15b839d0ebe 0x139425f835305aa 0x244c2ab857b0946)))) (q (q (q (w 0x1c8434f8971035e 0x114a007c67d00b6 0x15ec0338511030a 0x16c00784b903ae) (w 0x2dcc33e82cb0186 0xd541ac835b07de 0xf8c20f841b128e 0x148404983b507b6)) (q (w 0x1c843b286370a62 0x22ea007c70300ca 0x1c0c007869f016e 0x1e0148007003a) (w 0x278c25b81091189 0x74402c80c30312 0xd5433282cb001f 0x23941fb841d106a))) (q (q (w 0x94c16382550cfe 0x9dc153401d8d4a 0x2dc332806583a2 0x1a94472801d0166) (w 0xb4401d401d8cfe 0x9b2033c06b0cd2 0x1ae3f588950446 0xed451980d100cd)) (q (w 0x20d420e83550836 0x95412683f70a62 0x32415340678452 0xd5400786668127) (w 0x106c20e8835076a 0x19c34088e50596 0x94c12a801d07ee 0x19e1fb8154801f))))) (q (q (q (q (w 0x19c20c835502bd 0x2dc334892100b2 0x93411480b307ee 0x28cc068868511ca) (w 0x16611483f70a62 0x199a04ac5431339 0x1a0405b88e500ca 0x2cc129801d00b2)) (q (w 0x3e0148007001e 0xed400ecb790c85 0x250202cc3f70836 0xec1738069069a) (w 0xd54165804b10f6 0x2dc033866b0832 0x14c40f98b6f032a 0x164059822907ee))) (q (q (w 0xee0148007001e 0x290c02cc36d0735 0xec35f808700cb 0x1c00783f70a62) (w 0x237c2be400f8052 0x148420d83b50077 0x23aa033c3f70596 0x3c0334155970e)) (q (w 0x216a0afc029000e 0x28cc068832103ea 0x34629883f71326 0xd6c0c2c1c709d1) (w 0xee290803a83a3 0xb54521836d1021 0x12c02d82e7004a 0xd541ad866503af)))) (q (q (q (w 0xec1da81ef0832 0x88e05983f70596 0xd541ad81d70cd1 0xed41f184190216) (w 0xfdc165887b0076 0x42e11180d10166 0x75a111c5210f89 0x75e19786670596)) (q (w 0xf8c1ed80b30412 0xed420c835b06aa 0x23ac340420987ee 0x42c111820901ba) (w 0x2cc1fb85310a42 0x82608b83028217 0x3c003810b0051 0x6b4340410b82be))) (q (q (w 0x12fc2438a2e82bf 0x22542c689410df6 0x12dc28485430aaa 0xed41cf857d0682) (w 0x21c52141ad8836 0x144c36b80d10d7e 0x192111c5210afa 0x19ac025805b004a)) (q (w 0x10644a0835506b6 0x88c1da83db07c6 0x14c41fb81ad0166 0x3c08586a50a42) (w 0x34a003c029000e 0x11b2007c07300f2 0x1802032c80709a2 0x42e20d83b516f2)))))))) (q (q (q (q (q (q (w 0xed423c894d0f01 0x150425f841f0d66 0xfc42cd859d02fe 0x97408583ef07ea) (w 0x1aec2a9828d0512 0x42a0bfc229000e 0x5fc11483f7123a 0x2e41148007123a)) (q (w 0x68c0d0417f800e 0x107c1aa816d03ba 0x199405c840f00b6 0x12e425b83b503de) (w 0x154c3d5857d15de 0x5b614085210d76 0xed42728af30835 0x154c3d5857d0946))) (q (q (w 0x6b629084488343 0xfd41f883590d31 0x6b41da841b083e 0x1fc411e86d50f82) (w 0x185c21c801b0aba 0x71412e81a10432 0x181a0d0ca370a42 0x68448e41dd82ae)) (q (w 0x5b405c81c50516 0x5b60bf80070052 0x15f421b8a3103dd 0x18dc23c85530c62) (w 0x14840b68471090a 0x19a0b6c17f0052 0x1c0bf816d0172 0x265436440078052)))) (q (q (q (w 0x1abc349825301f6 0x143404383928053 0x128c27284bf10b2 0x1c3c3c086c90652) (w 0x1d0c2a9852102d2 0x252c58f4067838a 0x19c481834f0a82 0x1bdc0e2828704ba)) (q (w 0x1abc29087430052 0xa611480070ea6 0xa1c0fb826301a5 0x1c4c10b807300f2) (w 0x1d1c364825903ca 0x1b8453c82810452 0x1bc449386af038a 0x19e003874d0052))) (q (q (w 0x6540c48aad1515 0x714140822916de 0x16c20780650d5e 0xf8c48180b50ce6) (w 0x71447f80b300ce 0x1a4c3a68029124e 0x1b82014c0070d5e 0x2812032c8f903ca)) (q (w 0x2382033c895012a 0x128c2bc85110a26 0x24a04ac521140a 0x6bc0e3867304e6) (w 0x16140468745012a 0x94c36480650e86 0x8a401482550d26 0x1702049c0070d5e))))) (q (q (q (q (w 0x4c403980790232 0xbec32580e3179e 0x281435b84e7062e 0xd840c440e38982) (w 0x71c339805d0186 0x2343a280e3035e 0x24c1f189030666 0x94c47286c900ca)) (q (w 0x1a4c3a3870d0aba 0x8a400387530d5e 0x1b8202ec0290b0a 0x19635781c5150e) (w 0x157403383fd01c5 0x17403286f68127 0xa600382290052 0x1bda02ec08d0e89))) (q (q (w 0x20940c082390d12 0x19625187430976 0x12fc061c25d149d 0x71411c84e5050e) (w 0x1d4c3578065124e 0x240c3d5832d0946 0x14843a685530afa 0x1bda032c0070052)) (q (w 0x466364855d122a 0x2cc05a89350ce5 0x143c043820682d3 0x5a4145825d069e) (w 0x4640e28bd506aa 0x5640c08187031a 0x128c3a986af0976 0x15f448187ab065a)))) (q (q (q (w 0x1b2401485210aa6 0x30c1434119800e 0x176c00980f68187 0x45c31a85ef0262) (w 0x103c2cb40f7898a 0x8b407b87450a82 0x12fc37080c3047a 0x249c0e2874709ca)) (q (w 0x1abc03281190872 0x240c3d584a30ea6 0x14843a685530afa 0x1b22032c0070052) (w 0x144c28a882d11d6 0x14841cf857d0946 0x1d4c3a180290d5e 0x243c02e40c3800e))) (q (q (w 0x12a40f381e90032 0x209447c868b03fa 0x207c0f987470e1a 0x1adc347401981d2) (w 0x17426084330226 0x1c3440f80190462 0x3a40f983330b0a 0x71c584867281ef)) (q (w 0x1bdc07b8119835e 0x21c45588ea81ef 0xb7c237416d8a42 0x1b220bfc5110a12) (w 0xf8c48180f702da 0x1d4c35787430186 0x3de00380650052 0x71c12e85950ce5)))))) (q (q (q (w 0x130404a858f035e 0x12e42a1808d0e8a 0x14c4290839f0afa 0x161401480070d5e) (w 0x1c046409580ca 0x38a0b6c0650b0a 0xccc0b687450232 0x15740f980951206)) (q (w 0x1d4c35787470e1a 0x10e40328029000e 0x6b40448656812b 0x1b2434988a08233) (w 0x1bdc07b80950dee 0x8e400c4095800e 0x2540e280650b0a 0x6600387530d5e))) (q (q (w 0x6040c6835502d1 0x3de25184bb17aa 0x12fc098810f02fd 0x150c103858f01c2) (w 0x21c07b857b0a2a 0x99448b828b0e8a 0x1d0c35781c50a42 0x30c1f189030dc2)) (q (w 0x14c43a180190d92 0x25403280290ea6 0x281402e4019800e 0x71403285850946) (w 0x1c0f986af012a 0xbb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,58829375463477),(3,9445872493554278604887),(5,119860593524869),(6,9664757776),(7,2150150837085366486082543937691669),(8,1148557006153785506),(12,77380587534781438852661335),(13,16979255381),(14,120960574816320),(18,66800826099900788803485832),(20,77380587516760991418613847),(21,990909029164556421),(22,633901772789241148365995319316),(27,423386197420032007),(29,9445872497405590012092),(32,959381083127947397),(43,6678387956154433765413),(44,116006396346455),(46,633901773416970940407773585461),(47,35737819275296),(48,14905446628856175190060),(50,77380587516760990008983639),(51,633901773675207295757835812912),(53,96114288596280184576327726),(54,1576329145255452749),(55,391843405895991315),(64,5598172856964450364400384191070212),(70,76776124638478873618284631),(73,191585055323866786004458549301599633462944327247724585),(74,77380587516760990008664128),(76,6912925781),(80,14315123785353289572356),(82,1148555359436914863),(87,120960574718004),(104,4685909891718528278569),(105,17614035657403322253988199937570127876),(106,35667149065323536439697440),(107,628947897455209185316324098214),(113,1416266117775067924760185482181479417935953961),(120,2150185501824687082370019671310342),(121,1335350),(122,10773348923201055662084),(124,9334867748498441519252),(125,9408979015304142626978),(129,69825901387870),(132,810742502202318980),(133,7859069633470289739808),(134,9933226017),(140,5192923325413974336141166044946528),(142,17614360195764928077432756408097587204),(143,17614096554156082120619037040904036358),(144,1135033011521355909),(145,391858251249393671),(147,1035953273654026336),(148,15436464295),(151,35665710034617308832768041),(156,454899300049502253),(157,1008923427472842921),(158,311994441502579288907440308268),(159,53332018733109),(160,33551491928950896100589612),(161,17614319690372888063741565640026431525),(163,1040437629278322857),(169,9408708777335999340706),(170,1098995420221636789),(171,1806001728584532012),(174,1139536062601142440),(175,134153036390452),(177,76473081517835373134643368),(178,623991905946860888497117528197),(181,102266259734690),(182,633901773195610011524064936023),(184,563000535318634528),(194,486445939729702929),(200,67623992074276),(207,15436488871),(212,1153027619626958993),(213,16040902799),(216,14905446628855638204448),(217,68723436593188),(222,1035947774888738918),(231,837766848812695697),(232,486445940870553617),(234,262473513614020486333089488900),(235,20920206713404604520339823893440946011825647288336),(237,1319612968828518444),(238,1436706559140151340),(239,631421661655170046654875451540),(240,1026919679476473908),(247,9335047913926496157736),(255,103366241058964),(256,9408978994411810865312),(260,4685941425714630156329),(261,9408978994412549120052),(262,4161200166),(266,47832447229990),(270,981897982156013608),(271,1153060605781156002),(274,864796144500637868),(275,77078356066364233898000556),(277,14905446628856040955950),(293,15436906601),(295,114362498449553),(296,1144013822497169534),(312,38085074311363111413989420),(314,8117526748217301458997),(321,1139536611954204834),(327,9445881521099197178046),(328,864779645651484736),(329,3763487110841554223108),(331,57180980633648),(332,9335151507164830122189),(334,468430991934283783),(336,486445391383175204),(340,126459139350633),(341,1081411),(342,128104782962855),(343,64877494984771),(345,140200551743650),(346,13221773444),(347,13355991172),(348,14161297540),(349,1859716),(353,802216581254857045536068108292),(354,1459221259950268420),(365,1468220762757849094),(366,77380587534781988608786625),(368,15436726471),(370,127557308047429),(376,32040297805993102333558828),(377,563000534983155748),(378,4686022498755199959087),(381,15053020595190753755202),(383,13758644356),(384,138553499295956),(385,572014334193680422),(386,13892862084),(387,138553499295951),(388,79792683055667943508590596),(389,14698168452),(390,68723839320112),(391,119860593524899),(396,418872699906048006),(398,468430992672481327),(403,1098995421161300116),(405,1148555360443572417),(407,981897982156111924),(413,37782953658532082238308398),(414,4686036009552672604239),(424,563000534513369133),(448,126455917649972),(452,2190757759251507792882167374585897),(454,120960574849172),(458,9445872501804441968788),(460,2576158205552002931318699212447762),(463,1153060608667254972),(466,52232909922324),(475,59380607868976),(478,4362510353),(479,815232904803950684),(481,10773389486384832880644),(487,563017029469773901),(488,69825498636373),(499,53332622876737),(501,382843356084346900),(502,571992890830938144),(518,1148540514217656372),(533,17614218290707897049534109230584750124),(538,4612217497064990793783),(541,99517077913640),(542,9372085527155850346583),(547,743153319124181060),(551,1062977070777794724),(554,1823994134176776196),(556,1148557008704381135),(557,490925348289396781),(561,4058752127206894788649),(562,69827377856572),(564,1071984270166769830),(566,1153061708313116847),(573,463897152650002468),(587,1008928926910283980),(589,53332488618049),(590,134152566628500),(591,468412297619251205),(592,10847144917140509089798),(599,70126220505421030774784055),(601,68726725189692),(602,13429788191944442740780),(606,138554371571884),(612,572016533283668015),(613,13503584176538181550126),(617,77380661434359820144066734),(618,4686022498752313917487),(621,121510061416513),(629,8043739796120914100288),(631,1153060607929049248),(641,15302156393),(652,124806717800596),(661,572024230804701231),(677,8449478080004202184840),(680,15436751047),(687,37783470230429187420225597),(696,127558785466504),(698,418867754385711137),(703,4353900032386247614502),(705,68726725238869),(707,564558692994726160287849218089),(708,129757741392005),(713,91817140215858),(715,9445881522749001547998),(718,1153061708313116862),(719,2555875795948277509951653128060972),(725,555394991249386615044461292022698365960198),(730,53332018872340),(731,1769950938648330244),(732,1787965337157812228),(733,414377898519330836),(734,1751958533056086060),(735,262474421489161483201370275844),(736,1842008532686258180),(737,495453140125351953),(738,81073589989720068),(739,3318025),(740,3350793),(742,3350797),(744,3350805),(746,3350811),(747,270245118056177705),(748,9408979014204631015586),(750,105565264281664),(751,5132068673491827663548964063748128),(754,454896551404675113),(756,16912310364),(757,47832447107091),(758,851279296895164548),(759,1783483730447679532),(760,626467786025566774630070681732),(761,1819512527466643500),(762,1842030525603495980),(765,14352044320389790793794),(766,14499618272979467206722),(767,14942340130748496445506),(768,11275370536),(769,1044961022799421573),(770,15302197353),(773,3350847),(774,47832917008403),(776,126458870440032),(777,3252549),(778,3318085),(779,7181180969),(780,9003042556542897201189),(782,3252551),(783,69823350890549),(784,3318087),(786,224307217989731),(787,98967321649204),(788,14610298737421724516418),(789,906210193905181372408134221865),(790,486445938588909615),(792,126455112343654),(793,3318097),(794,463901001410486280),(796,11275624553),(797,3318111),(798,15301902436),(799,77077322904563873509294228),(800,125359358812256),(801,12885983296),(802,16912515196),(803,17046732926),(804,1081398),(805,307042076661112988414421516332),(808,15436120166),(810,2150158270771006118244577152696359),(811,15033466976),(812,12080676916),(813,15570641059),(814,32946955232168386186657838),(816,3984965149811403989012),(817,69826370846775),(822,69218862368708617372147772),(828,906210193905181372408134221870),(833,17614360255194815450199064448174727207),(836,1153061705292939440),(837,3837377668281373466665),(839,2109620692289712716714784967737380),(845,8389304373),(852,1139534415078375572),(859,69826371084375),(872,5132053810960900509431155925958737),(876,77078356151939224693342370),(877,35737685065760),(884,68726724984891),(888,9445881522747256512685),(895,17181712591),(899,14228160596),(901,1081430),(905,32989040254996),(906,123709823770784),(908,1153045214430617793),(909,1098995416999551045),(910,16913301571),(911,117109263867944),(913,1148544912465641617),(932,77077323039681759478710324),(937,123156577460320),(941,486444288650321940),(947,454899300049428500),(949,15435898934),(950,572025880072405054),(951,1067408640581115924),(952,563009333223923780),(953,69825297276990),(954,572022028224585775),(955,9408852908468268966048),(956,5192928275965058052566551132348588),(957,9335065932723455115348),(958,6308945971),(959,64875347238965),(960,9445881522748330311893),(961,127008962683044),(962,69827377725500),(963,117112082702469),(964,9003074084491282948260),(965,4353927054535982620742),(966,9408979022452780179644),(967,120960574963893),(968,12950091770787864870978),(969,9408979022453115945148),(970,1148557007965921461),(971,9408852909568585900192),(972,140202833838273),(973,1044958822367002760),(974,60480052396080),(975,1049444273005002792),(976,9003074083391570215081),(977,572025880072536158),(978,30240126828564),(979,69826371108951),(980,1099002018432434381),(983,572024229194113079),(984,8560329707623531487365),(985,69827377872958),(986,869296994543542434),(987,120960574922900),(988,5132068673494926748087891515539488),(989,756686656652083240),(990,81919253856308),(991,139104663273524),(992,1143996227424780340),(993,69825297129531),(995,262470492037476332793191841836),(996,1819512527936528430),(997,140754602696880),(998,1819512527668027438),(999,8560320698225253294216),(1000,1035926878865449012),(1002,122602056712224),(1003,1067410290519703599),(1004,572010483352526896),(1005,810736450055700532),(1006,954851638131720256),(1007,88517129191488),(1008,64877494984723),(1011,4686004449718382747689),(1012,140754602959056),(1013,69825901346878),(1014,4686004476659773489222),(1015,69825901404230),(1017,68727664771125),(1018,69827377766453),(1019,88515048603696),(1020,35738154696721),(1021,1044961022799683748),(1022,45633759518740),(1023,743151116342337574),(1024,105009870544956),(1025,76171329691790631067287748),(1026,9298226493818341236872),(1027,1139514621721690274),(1028,68727664771137),(1029,32989040255012),(1030,42540427933790804225251427467995389993),(1031,4612172464368527048740),(1033,92368640942129),(1034,14942159966418610733060),(1035,531458844581601318),(1036,123159597719648),(1038,3837377660034230853670),(1040,572010484829167686),(1041,69827377856604),(1043,53332018872373),(1044,90719708946482),(1045,125352715067446),(1047,562985691106377760),(1048,68727664549933),(1049,38388007008286933571305521),(1051,563000535318700052),(1052,7859177766040835383360),(1053,572010485164728400),(1054,66498778860209895488528425),(1055,67623992074260),(1056,35667370430758767011749926),(1057,563009333223923732),(1058,4612172464368527114300),(1059,869298644079460514),(1060,68725651431484),(1061,563000536661000252),(1062,77682818922107459954049172),(1063,1823994136525709318),(1064,55528894382085),(1065,468429891953074224),(1066,32038969464754120205443078),(1067,9408965512754617868478),(1070,68727664844892),(1071,68725651243059),(1072,563000534983155732),(1074,1144006670839177256),(1075,53332153114644),(1076,207996898736437491427413622790),(1077,68725181423666),(1079,68727664451629),(1080,11342708884),(1081,292766963879641105),(1082,554007631661555782),(1083,53332622934033),(1084,9003056068993060806820),(1085,139102919499972),(1086,38085074315869460290248750),(1087,531481384569970729),(1088,35738288914449),(1089,68725315903508),(1090,15570591784),(1091,4353927054535982473286),(1092,495453140528324678),(1093,77378373754332164943773841),(1094,14647012052442963582982),(1095,77380661164111952100982929),(1096,125356406022196),(1097,7674633757517434462344),(1098,69827176489054),(1099,68725181661204),(1101,77380070868302693309612176),(1102,604181237950188830594565636149),(1103,40546241087151246373718810008516706468),(1106,4353927054535982620710),(1107,1044934630695026821),(1108,77380661434349923868516500),(1110,1098977826827403397),(1111,1153045214430601376),(1112,1153060607928934560),(1113,68727664844860),(1114,117111142907997),(1115,9445602264932722991264),(1116,121504558719036),(1118,69827377741886),(1119,103366240837765),(1120,117112082825397),(1121,1035944471051493460),(1123,69827377815646),(1124,636364051456599911014700556424),(1125,124807187701924),(1126,9408911461862038347942),(1128,1031423832416747653),(1130,7268503610982702424105),(1131,117107921231941),(1132,56631627399206),(1133,1071978770998018193),(1137,633902378396380561943999946914),(1138,1139516821281816738),(1139,68725181661237),(1140,9002970490149545255045),(1141,1098995419684708530),(1142,138542827675702),(1143,139653278580841),(1144,15301681206),(1145,138553766936681),(1146,120960574570644),(1147,9408979013657022865618),(1148,454896551270432809),(1150,563005482785480745),(1151,103908211294240),(1152,1098981675319574661),(1153,9335061429123894853728),(1154,1747442840008957956),(1155,4612172464368527310884),(1156,53332018831392),(1157,9445881507353221144751),(1158,130307430523045),(1160,9445881522749001416894),(1163,572013784303329321),(1164,15053020599039849799746),(1165,463926292258414633),(1166,35738154770464),(1169,53332018855968),(1170,139103590637781),(1172,53332421550148),(1173,69825498669088),(1176,130307430523052),(1177,77380661434349924204060853),(1179,35737148137504),(1180,3837386691973973729321),(1181,35667149065325183895003177),(1182,1153061708313116865),(1183,139102516822221),(1184,981897982156210240),(1185,69822679752751),(1186,531454995955261447),(1187,1144034165945630846),(1188,9408979023552426025150),(1192,7181500496),(1193,77078356084381930942480577),(1194,69827377799228),(1195,4612154448320481894436),(1196,4612172464368527351844),(1197,125908847124693),(1198,9445872500154369171649),(1199,8389484636),(1200,4021827107814434635808),(1201,9445881522747793481941),(1202,68725651284027),(1203,8389361723),(1205,9445872501804441968833),(1206,9408979022453853921468),(1207,981900731069595780),(1209,77380661362292328756682940),(1210,5192928284428498097131878931234996),(1211,58830852235300),(1213,3691388975),(1214,4353679326866038972454),(1216,30528956005469142141804585),(1217,563007134804615245),(1218,1819550463839182909),(1219,1468220762757849127),(1220,1459212464192790532),(1221,122105418783585388506456096),(1223,486445941273698372),(1224,66800826311576018872311944),(1225,69826908086366),(1229,4685909891720273322016),(1232,14295728309),(1233,36876591371251481760382997),(1235,1026940575633997924),(1237,5435913577717680563731221784428548),(1238,8389140497),(1239,58830852235332),(1240,572022031244574779),(1242,76171329655755785862004884),(1243,68725181653069),(1247,3837377684774584655877),(1248,14905446628855839596585),(1249,454893802491289620),(1250,119860593524822),(1251,1148540515157377110),(1252,9408947493957323702462),(1254,68725987065921),(1255,563007134804607024),(1256,1130537659036631188),(1257,68726725247067),(1258,64878367359026),(1259,3837386668332997222436),(1262,463906499438460975),(1263,531481384569946119),(1264,4353900032388126875727),(1266,563017030878896181),(1267,140752589545632),(1268,12148015237),(1270,1139534415078654100),(1271,4612154448318535573557),(1274,99516540919941),(1275,486445940870610961),(1276,53332488224785),(1278,6308946002),(1282,69826236964912),(1285,959370086871089300),(1288,990909025943101573),(1289,10810269458237556883522),(1290,7121298999747663904913),(1291,1099004217925476562),(1292,59380540940324),(1294,4161200181),(1295,563005483121025065),(1296,4501537032622733451317),(1297,68723168157716),(1298,35737685082132),(1300,123709958094993),(1302,53330676531260),(1304,1148545463832297679),(1307,67),(1308,1013431976714305617),(1311,46733606707253),(1312,90720447922309),(1313,125908377288852),(1314,70126147096801536703266948),(1315,8449568142649491169340),(1316,12953223304),(1317,12953223301),(1318,1153061708313141438),(1321,105011279749170),(1322,81922005311538),(1325,1013427027905642644),(1326,9003074084491283415253),(1327,4686035998007800373303),(1328,69218862368687170989236274),(1329,1157564206750924981),(1331,35738289045521),(1333,1139534415682830529),(1334,81917978796085),(1335,562985691240636436),(1336,1013431976714674336),(1337,69827377815614),(1339,125908847075476),(1340,125908847075509),(1342,127557309071529),(1343,35738154827793),(1344,12147925076),(1347,571992890830938160),(1349,1153061706366836926),(1350,1153060607123661005),(1351,81922005327925),(1352,1153045214564843713),(1353,572022028224618549),(1354,495453138984640553),(1355,562985691106394148),(1356,1062977070777794597),(1358,1044962121103302792),(1360,120960574726323),(1361,53330676531217),(1362,563009333223759925),(1363,69825297104943),(1364,35738289086505),(1365,130299107868720),(1368,9003074083391570214949),(1369,1139534415078768836),(1370,1148557009039925461),(1371,117110136520868),(1375,562985691710398496),(1376,572022030170808375),(1377,981901280825409620),(1378,125908847075538),(1379,1031427681311695017),(1380,5839167558),(1382,810742502202318997),(1384,2576128490155799620174094440783916),(1386,15089819494550180372486),(1387,563003285440069692),(1389,170161456337575601869779096912309474443270),(1390,563017029805056045),(1392,391858251249369095),(1393,572022030170824763),(1394,13355434071),(1395,959366238378991749),(1397,1098994319703179412),(1399,76473782561597640269111313),(1400,6510329873),(1403,262474119626695511910847709250),(1404,117110136447136),(1408,35737685082148),(1410,1153045214430617760),(1413,92919471177861),(1414,3691397158),(1416,990909028157898884),(1417,463926291520200745),(1418,56628540252201),(1420,454892702778163205),(1422,531481384569946153),(1423,8486511172589284270176),(1424,311992929976338370547801489474),(1425,468429893161033796),(1428,14315123789751604518916),(1429,123708011348104),(1431,117110136529029),(1432,117110136447109),(1433,57179973738535),(1435,119),(1439,69825297277007),(1441,2515291169097210980392989583048770),(1446,2576128491667288936085707345477676),(1447,53332622811168),(1448,1026913079789002789),(1449,2028404386586195586886435954900998),(1450,262460819745340580137078677510),(1452,262470492037476332790507159556),(1454,9003074083391570354340),(1456,454892702778335252),(1460,8707908163811694452869),(1461,9371756706103030153236),(1462,4686022498755199959119),(1463,105565801316527),(1465,119687567288493311217205314),(1468,14765695109),(1470,1148555359436939457),(1471,531458844850053158),(1479,68726725247027),(1482,463904850171043881),(1484,53332018855953),(1488,8295797713177421811069647157772294),(1490,1013427027099844741),(1491,123709353894021),(1492,51131653275669),(1493,761196301982818357),(1495,4612154448320481591313),(1496,1157564200911634496),(1497,463926292795170823),(1498,1157565308946088000),(1499,572022031244599355),(1500,32947065962167475334619174),(1501,17613609726801645310645872814238875652),(1502,35738289143849),(1503,1157565308945825846),(1505,68726724976693),(1507,68723839320109),(1508,6510190624),(1510,262474118076930293647676858374),(1511,29140078370836),(1512,563017031013433421),(1514,486445939729899561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc0b680e30e89 0x7cc02e839f1206 0x1d4c3a3870d0aba 0x2540e280650052) (w 0x6421c80070d5e 0xb2c16f824e80bb 0xd5414580b50ce6 0x7145ea8a050e8a)) (q (w 0x30e37084a304ca 0x227c08386930609 0x30c2bd85110a2a 0x17436481191206) (w 0x19401487530a42 0x6400386af012a 0x6633f8274800f 0x11543e6826b154d))) (q (q (w 0x6447a80711632 0x14c40f280370fc2 0x1ad433f86b10d4e 0xa635188650d76) (w 0x12c02ec025011d 0xd6c059866500b6 0x7bc20c841b06aa 0x16944328029076a)) (q (w 0xa620880070d4a 0x1a84032c2531341 0x62014c6a50052 0x6635086a30472) (w 0xa3414481c100c1 0x21c33f88f4812b 0x16ba00cc0290032 0x98c3e440c38b0a)))) (q (q (q (w 0x6bc146828b0d46 0x2f4025805b00d2 0x2bbc1ac86650bfe 0xccc1f883550c0a) (w 0x15b40f7841b083e 0x1c2908019076a 0x2e435a86a70822 0x1e44c440198052)) (q (w 0xa6074868b03fa 0x3de34f8b110da9 0xa405189c30dd9 0x18a45bc861301ee) (w 0x3de1da8a370eca 0x2ba02cc059071d 0x2a84475411980ca 0x28c368875a82d3))) (q (q (w 0x184c08c80290452 0x6c07b89930c52 0x28dc30285310a42 0x1b8a07bc5a5076a) (w 0x3dc3ab811901a2 0x104400385a506ae 0xeec1da8b4f0032 0x160207bc41d0836)) (q (w 0xa411480a30ede 0x21c02c4029876a 0x184c01486bf0147 0x16bc1ab85530c52) (w 0xeec07b86f90dfa 0x2d3c20d841d076a 0x1c29885210036 0x28dc30280190822))))) (q (q (q (q (w 0x27c04e81fc8053 0x23e4434868a81ef 0x1df45b0416d81d2 0x4dc019816d0136) (w 0xe241ac84e1103a 0x28dc07480f70832 0x6401481190067 0x181420c83b50036)) (q (w 0x3dc051858681ef 0x148420c83b5013e 0x28e01480190a62 0x23a07bc0650da9) (w 0x5fe333816d8096 0xcbc0bf804b1321 0xf8c2b989a10cce 0x1afa08cc11907b6))) (q (q (w 0x28c1aa81191072 0x1044003801b0066 0x2dc05986050032 0x19436540298052) (w 0x16943ab86e301a2 0x104400380290df2 0x25142dc40298032 0x270c0f2807300f2)) (q (w 0x169437640338a62 0x25dc31480330dae 0xfc41fa8a3701d2 0x169407b403387ee) (w 0x128c33c406587ee 0x201c3dc8581036a 0x154c34386fb014a 0x16fa051c41f076a)))) (q (q (q (w 0x11845d085eb137e 0x14c42198bb3022e 0x2c16f8040814b 0x23d432183db07c6) (w 0x28c1aa835b0cd6 0x1b5c32980a50df6 0x1afc17d85ff010e 0x19434386fd0b5e)) (q (w 0x10442908bc90066 0xfc41fa83ef146e 0x129c1c4404187ee 0x10420a8a370066) (w 0x2852019c411000e 0x23ac0ae81e314a6 0x1b54376867d04a6 0xfdc29085a50d3e))) (q (q (w 0xbbc16f848e80cb 0x2504166836105ce 0x12c1ed83e30c86 0x1afc335808711ea) (w 0x2dc01980650d0e 0x181400c85310082 0xce20880070052 0xcc37c85a50ead)) (q (w 0x1044003802907ee 0x17043be80368053 0xce29887e1055e 0x1061ac83cb0831) (w 0x19626182d70f15 0x1f1a051c99b0839 0xa2c2a985810fae 0x16bc114823d045a)))))) (q (q (q (q (q (w 0x24740e2861706ae 0x106c20e83b50776 0x1c29080b9169e 0x120c01482810822) (w 0x1d92052ca370032 0x120c2ef40d19326 0x20207bc5530172 0xf402880050122)) (q (w 0x65c098813501d6 0x173411e822d0f92 0x17fc2ea85c90ba2 0xd6448c891d0516) (w 0x3dc20981c506b6 0x2e44c085af0c2e 0x104400385210036 0x6424180290502))) (q (q (w 0x2941f883f5146e 0x17fc03086e2800b 0x1c443a883bb0103 0x106c1f880808123) (w 0x2e438887510122 0x8a411e87b906ae 0x148405c891d0516 0x1c14085af0aa6)) (q (w 0xa400281c50822 0x126a002c6050032 0x141ac8bd5063e 0x1600c80290c0a) (w 0xc0c3f5819700d5 0x1694432810a8033 0xa620880070d4a 0xb2c53c8b790be1)))) (q (q (q (w 0x10dc225856f00d7 0x2de4522838a8103 0x2965bc86468123 0xed41cd836d142d) (w 0x3de29885210836 0x18ac26581510c95 0xfdc2d280a48217 0x1c43e687128233)) (q (w 0xb2c53c838d0d7e 0x131408c85af177e 0x104420f8b43076a 0xfc42ff855d0872) (w 0x46607b83f5146e 0x12c3238085011d 0x5462d2867d017e 0x17ac31a888d0261))) (q (q (w 0x118c14e811709ba 0x12c17382d50dae 0xd6c0a8866b0596 0x18a41fb811906aa) (w 0x28dc07b83f507e2 0x42e0858b428233 0xb2c025848705dd 0xd6c0a8866b0df6)) (q (w 0x193c08c810b06aa 0xfdc1fa83f10bfa 0x157421c8a3701ee 0x1bf42d287648217) (w 0x3dc1fb810b0233 0xa40028411000e 0xb2c040410b9792 0x20623885210c62))))) (q (q (q (q (w 0x1c014810b08fa 0x872014c0050822 0x251a085c36706c2 0xb9a0aec36706c2) (w 0x12c43d815d15ca 0x5762d2867d0596 0xd540eb87cd03f1 0x66c1da80710832)) (q (w 0x24fc1c888c10bfe 0x2cfc3b9858d142e 0x13ec279836d06ea 0x10451b85310a42) (w 0x5744fe82cb10f6 0x14059853101a2 0x2dc20880070b4a 0xfdc0a840418052))) (q (q (w 0x1c01480b70082 0x21432140418822 0x9c28b845282a3 0x18c01286431486) (w 0x15bc4a0836100b6 0x19ac025801d07c6 0x1c0598521016e 0x104165887b0822)) (q (w 0x202012c029000a 0xeec20d402988f2 0x192c316404187e2 0x12c1ad800c8103) (w 0xdb41cb82d505ce 0xed41aa8b79142e 0xb2c298841b083a 0x5fe14085ae82bb)))) (q (q (q (w 0x5040db811b0339 0x8f411687c900c2 0x1a8c14e809500aa 0x173c17784870d66) (w 0x17fc2fe804b0216 0x15651b86b50cca 0xa2c11e80810f91 0x185c0e2891d0bfe)) (q (w 0x154c5e48aef00aa 0x21ec0ae83f502fe 0x14842ae80410596 0x1421c8411000e) (w 0x9405c8a37004a 0x104400380050052 0x961aa84e2800b 0x2dc00681d90f95))) (q (q (w 0xa610f80090d3e 0x51202ac21f0009 0xd6c027800d03b2 0x3600480d901b6) (w 0x14014841d00aa 0x20604f857480ab 0x107420d83bb1231 0x21c40428646813f)) (q (w 0xcc04f80b30217 0x1d5c36a81e510a2 0x28dc02a85a50232 0x14208813b0502) (w 0x192c4a184c880ab 0x1e9438980ed0f9a 0x17fc019807910a2 0x14c44c9892b013e))))))) (q (q (q (q (q (q (w 0x28dc5a780a303ca 0x16ac26086b6813f 0x10644c986231232 0x53c15681448147) (w 0x3840ec804d1126 0x1e442887a50cea 0x10641aa80a30066 0x14c451b80b70102)) (q (w 0x27c05981e5006e 0xce02a80050aba 0x21c402ac0850cb1 0x104409d8033017e) (w 0x1e41614033800a 0x27e07781fd03ee 0x106c1da8b790c91 0x21c404286488147))) (q (q (w 0x1405180ed8166 0x26bc2f940338066 0x5bc12f845516a6 0xa2418c80170326) (w 0x79438981f7051a 0xcc00e40a38472 0x28a08cc41b076a 0x1409581e5006e)) (q (w 0x14c43f0841b146e 0x261404a40a38232 0x17c3e4411b81f2 0x1b3c0aec5ff012a) (w 0x28dc1ab8871010e 0x17fc24e811a82ff 0xd6c3338677010e 0x1040bf80bd06ae)))) (q (q (q (w 0x107451b80050a42 0x28e08c80a3169e 0x46629882391139 0x1b5c08c87bd00b1) (w 0x6c20d83b50146 0x16601985310a42 0x2cc05c815110e1 0x16401980050147)) (q (w 0x8e403c87128067 0xb2c24682ee80b3 0x46e1aa8119809e 0x2ba07bc0f70065) (w 0x1062057c3b50102 0x28c09d80af0236 0xcc002841101ee 0xa62d280288067))) (q (q (w 0x1401980ed01ed 0x4ec10586d48067 0x2be3e480948147 0x87a076c5a51279) (w 0x2d0a079c5a501e6 0x3de25f841f0796 0x4637d86970021 0x1f2c3c081af1555)) (q (w 0xae41c7411b8b4a 0x65c43e871300e2 0xfdc29882130422 0x1a1c5bc83b503ca) (w 0x107c1da89510236 0x80208dc0330a42 0x26aa006c0bf001a 0x21f4137809f0442))))) (q (q (q (q (w 0x21441098211032e 0x2dcc30585cd0c26 0x3437c86fd1232 0x46c209835b06b2) (w 0xfc451b85310036 0x1401983f703ca 0x1f340378454813f 0x214a037c713012e)) (q (w 0x3bc2fb82fb0396 0x1cc0fb85b70b82 0x10cc18e806f0136 0x7944288951053a) (w 0x25e1b08a9c80df 0x741ed83e31282 0x19ac03780110916 0xa437c804f016e))) (q (q (w 0x28dc095809f082e 0xcc1fb83f107ea 0x3407b4011800a 0x3651b855d01da) (w 0x250450b85170531 0xbac20f8343076a 0x464165835510f6 0x1484006879f009e)) (q (w 0xfc41fa83ef0256 0x3621c80050066 0x21ec1b383611281 0x2dc08c82cb0cd6) (w 0x14008800d0052 0xa42006c03307ee 0x1afc00e85dd076a 0x14208800d0146)))) (q (q (q (w 0x17d2006c03307ee 0xbec131825f02de 0x8e41e5828903ee 0x28dc4a881e50db6) (w 0x3401983f107ea 0x1c6c4d74011883e 0xd643e387510006 0x1c4131825f02de)) (q (w 0x8e4389828903ee 0xe0f28a370db6 0xa62ff822b0129 0x441aa81190005) (w 0xfc41fa80050a42 0x3405c800d0066 0x21c05e88708007 0x572008c6cf0cee))) (q (q (w 0x2bbc008806f9792 0xfd451b80050a42 0x342a9803307e2 0xe00680b90006) (w 0x1ba006c0bf0215 0x1d9400687030172 0xfdc51b80050006 0xe01983f107ea)) (q (w 0x29a006c0f30dad 0x5c47a8051076a 0x8840fc81f700e2 0xbec3e385cd03ce) (w 0x1a145778bc90382 0x8e414481930dce 0x154c51b85210db6 0xc00683f107ea)))))) (q (q (q (q (q (w 0x2b9a008c0050066 0xb3435e88c10a36 0x3405c80110c92 0xc3768003000a) (w 0x1ba001c03307ee 0x1fea006ca370082 0x11e40014011891a 0x4642a882ea8067)) (q (w 0x92c028c2cb009e 0x21431e406f88e2 0xbaa04ac0bf10e2 0x1ec402782cb056e) (w 0x1423880950137 0x196c037800308fe 0x1be0018471000a 0x11c423f809b0df1))) (q (q (w 0xcc03786fb0d0e 0xa2037c003000a 0x6f41fa83f10622 0xbac43d8343083a) (w 0x464165805f06aa 0x1b343ac824b009e 0xc23880050dca 0xbba014c06f146e)) (q (w 0x140c0278b79056a 0xd541da811908e2 0xc002841d0836 0x11fc3a8800c812b) (w 0x36037800311e2 0x26e3c180d90135 0x1404a83f5001a 0xcc014800308e2)))) (q (q (q (w 0xa60f28b00801b 0x5340d182b708d1 0x13c07c8125114e 0x92c2818033810e) (w 0xe0018471000a 0x3fc00880df0505 0xe00680050006 0xe00180b900dd)) (q (w 0x1bea002c00b0571 0x11fc37c400d88f2 0x1be06386a48023 0x77204ac95d12a5) (w 0x64089854d037e 0x66181889500ce 0x12dc3bc82271281 0x148455a87930de2))) (q (q (w 0x13bc0de406787be 0x33438c842f151a 0x21c1ca409f87be 0x1ac43f786ba8147) (w 0x3b65db8682814f 0x22c410e892505b9 0xf7c2d480cd0e32 0x24cc286897481e7)) (q (w 0x7e207bc5a311ee 0x1eec11c80f10eea 0x29c16c88f500e2 0x6c35880f70d76) (w 0x1ad433f86a70a62 0x1abc07986a507be 0xae456240a78006 0xf7c33f8b79014e))))) (q (q (q (q (w 0x2c7a053c0030d5e 0xc0038bb10982 0x115405a898a81e3 0x17ac09880130b8a) (w 0x1b8408b8635063a 0x10cc5d980f1038a 0x1d1c38684790e86 0x2782078c003014e)) (q (w 0x38c27383fd0206 0x195a071c4c10a62 0x1a2079c00316f2 0x3241b082e7069a) (w 0x6bc0e386730096 0x2ec40aa86c901c6 0x1c34290855d0dee 0x172081c0030e8e))) (q (q (w 0x19cc02d804b06c2 0x1b2436d80b3016a 0x145c3ff889e80bb 0x1b8446081170a36) (w 0x15cc08181c500ba 0xb2c07989030ade 0x11e429080f10872 0x1760018007014e)) (q (w 0x1be2078c5a912d5 0x28c35f40f392d6 0x1c4079802d12d6 0x3ce1ef8479072a) (w 0x2ec437c89170dad 0x3ce00180f30b52 0xf7c5bc80a30cb1 0xf7c1ca8071005a)))) (q (q (q (w 0x1b2c04987568207 0x40c3a880a301ee 0xf7c23c8521038a 0x1740798281146e) (w 0xd7c1704093814e 0xaf401c82ef05d6 0x28e0748b13026e 0x1adc25484a701d9)) (q (w 0x1f4450287ef114a 0x185c0e285310daa 0x40e34f88f481db 0x98445286b70d05) (w 0xa1c08184c10fde 0x12a425385810452 0x144c15e898f0946 0x1484043878f13da))) (q (q (w 0x3b40e285a307be 0x11e429886170146 0x29c0e2805d0b46 0x1d440e280e28147) (w 0x38c58886ca81c7 0x28c34a875716f2 0x28dc07980930b46 0xf7c05384790aba)) (q (w 0x19a049c48f00ba 0x1c644a34067812a 0x82400c40958e06 0xd5421283ef01a2) (w 0x254260853109c6 0x15e425184b700ce 0xb2c43d84790a42 0x661ef8ac50a26)))))))) (q (q (q (q (q (q (q (w 0xf7c00c85a90039 0x7143fb880c8033 0x11e4290803b0452 0xf7c56285130596) (w 0x29c02e80930032 0x16040c18acc8077 0x29450284a308a6 0x714165852103e6)) (q (w 0x2de453c865880cf 0x19c051c3df012b 0x2b1428b851314ee 0xec2d1801907be) (w 0x66053805d0126 0xee36680890ca1 0x16a41ca8071005a 0x18c43a783df0d66))) (q (q (w 0xb600180190e8a 0xea02ec6970d51 0x1bec02e80710ece 0x1d14359874f005a) (w 0xae2016c0030032 0x2b1434b803b96f2 0xc3a2802d07be 0x206452440198032)) (q (w 0xb602780030dee 0xf7c00e405d8032 0x47a00ec05d01e2 0x1762718b33094e) (w 0x1cc22a80610421 0x4e411c80590e26 0x11b202cc74703ca 0x22a448184d1081e)))) (q (q (q (w 0x164364808701f2 0x6400e8a370d26 0xc0938743053a 0x99433140678a62) (w 0x74033874d0982 0x19e00186e10006 0x1d0c14e8a3700b1 0x2ada02cc5310006)) (q (w 0xaf422280e1109a 0x164364808714c6 0x1b8400187430866 0x74001812700ce) (w 0x1844ef845480b3 0x187c536810280cf 0x30457c409387be 0x29e13286d5014b))) (q (q (w 0x2cc06588810cf9 0x198a068c6d515f2 0x29c06880a50fa2 0xa0400c80f70126) (w 0x1bb2049c059003a 0x16400e828101ee 0x5bc50240a78126 0xb6432e868f16aa)) (q (w 0x1fbc03288a50d6e 0x10cc29886e70982 0x346095826104ce 0xb641f78a3900b9) (w 0x19406088a50d6e 0x1b9c26087ef0fd6 0xf7c09580d10a62 0x6404980a70dc6))))) (q (q (q (q (w 0x92c02c8a37003a 0x1462468050803b 0x281200ec01d0032 0x1660e0823708b6) (w 0x1d1437d85a9013d 0x258a02ec01d0006 0x1d143af80938b46 0x1b9204fc01d0006)) (q (w 0x7404f805d0c3e 0x17405286cc80bb 0xc00e87450032 0x23200cc01900a2) (w 0x146001801903e6 0x144364825302d1 0x1b2202ec0030a42 0x1742b980511342))) (q (q (w 0x1c5da80070006 0xb601680030dee 0x1d0c014c0e90051 0x15cc47a40518006) (w 0xaf4223820680bb 0x1e3c1c684a30a36 0x27e04385210b02 0x236c12e8a670ce5)) (q (w 0x133416f840f0b42 0x1a4c02e809f1206 0x21c0e280190a82 0x1d342a980510d92) (w 0xb43578743000e 0x14600186e10006 0x14414080c3000d 0x25c4814051805a)))) (q (q (q (w 0x1a4c05a88f50ce6 0x6bc2c9814880bb 0x122c027805d0db6 0x38400c8a6d00a2) (w 0x8e429881e503ee 0x1b8400186c9005a 0x122c019402d8006 0x14400c80030d26)) (q (w 0xb60018641005a 0x6400180930119 0x12743544003805a 0xb400180870a42) (w 0x41c16984528007 0x1ac2b78006805b 0xb2c2258163000f 0x121c04d84370a42))) (q (q (w 0x1a019c0030032 0x1484165844b0146 0x64243809b086e 0xe01981f30006) (w 0x1e5b0885511f1 0x1bf200cc08911a1 0x21ca019c6cf13ca 0x17611480518176)) (q (w 0x2eea035c7fd0705 0x120427240898222 0x69445b408d894a 0x27e47f857c812f) (w 0x72404f86db0f7d 0x6c00186f30cde 0x19c204fc3d90aaa 0x15f411486f50ff2)))))) (q (q (q (q (q (w 0x2cc063809f0aaa 0x27e1ec8429018a 0x27c28280a90765 0x27e1ec84290aaa) (w 0x1bd2051c07d07d5 0x1b1a052c6f30006 0x1c1a053c6c50036 0x2b0a054c0030036)) (q (w 0x2c7205dc9c50036 0x71c3ce40c38a7a 0x79458640c58982 0xb2c246844e81a3) (w 0x12b42528b5281c7 0xe441d683e881db 0x175a078c529071a 0x146c19340f3848a))) (q (q (w 0x128c2b540f78a0e 0x1b7c00d86dc81f3 0x42e00086f48207 0x44e2fa864d0969) (w 0x159c08dc5470675 0x46a08fc3cd12ce 0xc393411b8a92 0x2ac40fe41278036)) (q (w 0x29dc50b80710a2e 0x159c2b283b50946 0x11aa09bc2cb0a4a 0x29a0a4c0db01be) (w 0x4c2053c6c70006 0x39607282a102e6 0xa1a0a6c2c90979 0x1e441ff41518476)))) (q (q (q (w 0x18040e2808c82c7 0x24243848b0c7a 0xd5453e867e82d3 0x139427182bd038a) (w 0x1e0c31e84a5108a 0x1a4400087070482 0x5a606c800902d2 0x5fe238865b0c71)) (q (w 0x24321869702d2 0x60e054870a82d3 0x2425f81690d3a 0x18f4120895482d3) (w 0x24054869d090e 0x656459863c8313 0x438382410f06 0x1a742a2869701b2))) (q (q (w 0x1a320cec0090152 0x120c34a87831592 0x6240ce865b0c02 0x1a5c004869101b2) (w 0x11c40ce418985aa 0x6740c48468833b 0x62634b869101b6 0x6761c683b50ad5)) (q (w 0x287c25286811502 0x18f430087070482 0x121c24582e30002 0x1504233846f08e2) (w 0x2a434e81890c8e 0x36c34b81690d22 0x5a6004864301be 0x7e427a81370329))))) (q (q (q (q (w 0x2403880870cb2 0x14a412d82068313 0x59c06c80dd02b6 0x15aa0cac0090152) (w 0x18f425289ef11ae 0x6240ca8659148e 0x11c400087070482 0x190c054869d01b2)) (q (w 0x23e432c41898012 0x18042b384f5032a 0x15c41c6804f076a 0x3643fd863d0482) (w 0x5a4321845701be 0x65600480a90d3a 0x263a0d0c0e91109 0xaa40ca82bd094a))) (q (q (w 0x37c06c87fb0c7a 0x2a434e816908ae 0x22120cac1890012 0x6b600081a588fa) (w 0x6240b481950d1a 0x18f40d081fc832b 0x90454087fb0cb2 0x65403881ad0e0e)) (q (w 0x5a406f80d90312 0x2432180a90d3a 0x626000868c82d3 0x65606c80dd156d) (w 0x67615e843f0339 0x1c2a0d0c0b907d9 0x11c40d241ad8012 0x240b4870a834b)))) (q (q (q (w 0x28e15e80a282d3 0x19fa0dec3730705 0x84c52a811710e2 0x14f422b801d0d3a) (w 0x5a405f81ad03ca 0x6960d28000803b 0x760d6801d0d1a 0xf5c1ee835f061d)) (q (w 0x22ba0d6c429085a 0x100c18781c187ba 0x6b62d381ad080e 0x76004801d0c91) (w 0x2adc34681a50e15 0x37406c801d0d02 0x148c0af401d8012 0x21e20afc68104a6))) (q (q (w 0x113425e80df01b2 0x69606f80d902b6 0x11720e5c2691361 0x60a0ebc45f130e) (w 0x62434841838012 0x19620c4c0d90f06 0x36411481ff048e 0x2403881830d3a)) (q (w 0x1a341e283be83bb 0x77447e8681156e 0x180424281890c7a 0x5a400e8697028e) (w 0x59c06c80dd02b6 0x1c40c1869d0012 0x7a61e6856a83bb 0x18020f7c3b913a5))))))) (q (q (q (q (q (q (w 0x1a5c0a38189090a 0x56c34a8169003a 0x210a0c4c00902ce 0x2adc34681fd878a) (w 0x51c300875b0d02 0x56c0b4801d0d2e 0x59c06c800901ba 0x1a740ee8189094a)) (q (w 0xa040b4401d8306 0x3740af868681bb 0x69428140dd83e6 0xf5c214414788e2) (w 0x140c293814682b7 0x40ca870682bf 0x1c2c00480dd02be 0x212444b40dd8012))) (q (q (w 0x2a1a0b3c3d302bf 0x60e2a282651066 0x1a5c27f80d70291 0x36c2388479028e) (w 0x2d7206bc16101be 0x159434a84a30a4a 0x151406f80d91166 0x4383869d0d3e)) (q (w 0x91c00480a901ae 0x2a434e80dd0cb2 0x31c0d640d78012 0x35c0b4801d0d26) (w 0x1a340bf8000803b 0x26004870b003a 0x75a00ec54510b9 0x200c4d340d78c3a)))) (q (q (q (w 0x269a06cc47108fe 0x36623f80d90a4e 0x1c4123883f026d 0x22d206dc7071486) (w 0x3a43ad890700e2 0x1c1c06d863d094a 0xae415a84850002 0xc2c17f8305138a)) (q (w 0x271405486450012 0x2418582ff060a 0x1234054880281b7 0x64206ec2bb0a4a) (w 0x37e437824501de 0x3bc2a383d50281 0x2f0c459856b09c6 0x4de12384a51432))) (q (q (w 0xbac1aa848b0ca2 0x191423f804f05ce 0x37431e838b0a42 0xae415b82b50556) (w 0xbfc182830b138a 0x37606d86010012 0xc2c4e280a907d1 0x37400482ff060a)) (q (w 0x123409b863c81bb 0xb9c175835508e2 0x3745598645009e 0xae415b82b50556) (w 0x37600480db0c02 0x1944245804f05d5 0x2415b82b501ba 0x21aa06dc0db0c02))))) (q (q (q (q (w 0x1914383864903ca 0xbfc18580db0176 0x1c1a05dc009060a 0x2a406c80011182) (w 0x271415c82b50576 0x2417f83050616 0x114a054c0bb0cb2 0xbd43e340bb897a)) (q (w 0xf541e082350492 0xed43f940d99166 0x376066879681b7 0xba204fc5a3013d) (w 0x61c19281090042 0xa2a084c8030896 0x2141c8413780c2 0x208c5b680d88283))) (q (q (w 0x1c2a06cc4a50a8a 0x21c50541478106 0x586021870a8293 0x251a0b4c85f11f1) (w 0x1da20bfc36306d2 0x62600d836f11ce 0x2dcc2dc81230dd9 0x13cc25587210eca)) (q (w 0x1cc03c856b0ace 0xf340f9824716d6 0x3a45238756832b 0xe5a0d2c0e10d76) (w 0x1d5c25885bf032a 0x14c43b2875f01c6 0x3842b3854709e6 0x1cc0d2856b0946)))) (q (q (q (w 0x7cc5b5807100f2 0x91c34d873305e6 0x14943c44195879a 0x6940ca84a50eae) (w 0x2dac07084a300e2 0x91c39982f30ad6 0x6560f983cd0d36 0x69600d83c50ed1)) (q (w 0x11ea015c02f0055 0x7140a8402f838a 0x77627a88b2835b 0xbca104c1e5152d) (w 0x82e070802b076a 0xa3210bc24705e5 0x22210fc17902e6 0x12b42b542218466))) (q (q (w 0x94436a42238492 0xc3b480e10412 0x89e37687330e82 0x1da4120891d0d75) (w 0x1ccc3a082270006 0x5ec0138052844f 0x5fc02d806900c6 0x9e1ee83d7128e)) (q (w 0x12c013802b0c8d 0x2d405c867d0e9a 0x9e11380b30e66 0x1f02015c59f0421) (w 0x1d040018769032a 0x290432340538e66 0x1c0c05f874d00a6 0x843234053804e)))))) (q (q (q (q (q (w 0x1c0c02987c11656 0x91c1054027804e 0x1d0400187690c8e 0x29fa013c733004e) (w 0x16e0e180538482 0x157a031c2cd0281 0xd9440240b589e2 0x506167858905de)) (q (w 0x19620bdc24107d9 0xc8c197401f803e 0x296a0bfc3ab068a 0xd8c197419585a2) (w 0x226c2cc420b86d2 0x35e06b85ee844f 0x22202ac0550d89 0x101c197422b83d6))) (q (q (w 0x1b1211ec3ab07ba 0xc02126c6c70002 0x22c438424f814e 0x189c448804f0282) (w 0x93c2118471014e 0x93e19183e88117 0xb2c29284371005 0x29c19184711122)) (q (w 0xfa2045c3810116 0x29c191832f06be 0x138c52181e084a3 0x9ec2d084bf00aa) (w 0x10641fb86d50a82 0x1b2420f80b90d7e 0x9441bc83d7075e 0xed41aa837b0d8e)))) (q (q (q (w 0x29c369808b02fe 0x94600086c683c3 0x78604581e10499 0xf5c197827b1515) (w 0x436283230842 0x95635f808b0d8e 0x168416684ff0721 0x2c40d5865900aa)) (q (w 0xec41d680b304f6 0x1b241f4841f075e 0xed41aa86bf04aa 0x1b140f0832302fe) (w 0x29c04586c70002 0x199a058c4db00ab 0x1b241eb820b135a 0x1b1405386d30162))) (q (q (w 0x15404586c70002 0x139c0dc8b4c80ab 0x259c33388950956 0x1b241eb820b0fa2) (w 0x1e1441181791076 0x1b1402a86d50a8a 0x78436686c70002 0x1b0405386d30116)) (q (w 0x1561da83550d9e 0xf3412089610ad5 0xd6c5cc408b8172 0x7e00f82e68163) (w 0x10a2022c0450571 0x23a20bfc42d00aa 0x21450841ab810a 0x7862d3817e8373))))) (q (q (q (q (w 0xcba12ac0a70da5 0x8fc136425787ba 0x1e8c0cd8ae30f8e 0x17fc30485450b22) (w 0x96e1e6825484b3 0x3b212bc3d704ad 0x1c4c039856b13be 0x3b612381e50a66)) (q (w 0x1ab2130c3e30b01 0x1cfa136c6ab0036 0x9ce39286c710d6 0x87213ac0850609) (w 0x29fa10ec3d707ba 0x9de12086651026 0x200a13ec0850151 0xb2c048844b065a))) (q (q (w 0x64c18b87c68123 0x259414682890ad6 0x41c054417182e2 0x1284109419383fe) (w 0x5cc2b242838422 0x1dea0b9c23f050e 0x12243d8429187be 0xaa62d3890a8543)) (q (w 0xa6204fc403013d 0x14fc3f042998a3e 0x26e246809a8557 0x2b02016c5270059) (w 0x14e40e542ad8a72 0x98629082608397 0x192157c53f1289 0x14a40aa40658a76)))) (q (q (q (w 0x44e249811282ab 0x277a072c47701c9 0x11c0a042b18a7a 0x36623f80d8808f) (w 0x1dfa0a0c52d0305 0x264c12c41838a7e 0x19e29d806684b3 0xe620b8c95f02e1)) (q (w 0x239c44842bb8a72 0x6c054804711e6 0x11e000847106de 0x239c160c4850d71) (w 0xdbc00d80470c4e 0x27a405440478002 0x2a62023c0470587 0xdfc55282f30946))) (q (q (w 0x11a163c23b057a 0x124c01940478182 0x1d5424186b88067 0xb4600580a88593) (w 0xb664ea8af709f9 0x91423281771015 0xb76124846482ef 0xb8e2a383a30acd)) (q (w 0x1bd2174c01b0e51 0x4c217ac6f3008e 0xb3c22842f792fa 0x86410842f9890e) (w 0xc39542198436 0x23a10dc7390036 0x1aaa180c04b010e 0x56a182c6b90006))))))))) (q (q (q (q (q (q (q (q (w 0x45c2bf415b880a 0x2b12185c52f08fa 0x23a187c37907ae 0xc860418319817a) (w 0x1cfa0a4cb2f0291 0x8a40a487310002 0x3040474149851a 0x19ec0e181488647)) (q (w 0x41c16486b90642 0x1b4c041810d0da6 0x14418c867a821b 0x1ae408681ff0452) (w 0x19ea028c08303e6 0x14401f88bf00ba 0x219c3a540518d72 0x202ec071008e))) (q (q (w 0x484322410d91e6 0x4160805d021a 0x1cc4598864480bb 0x146c456410d80ba) (w 0x23c0a4c6450356 0x202c42a87a48357 0x1e0c16581088387 0x1e3a084c525086e)) (q (w 0xc8a160c37907ae 0x14a404380c10292 0x21c0d541498e96 0x43402841ab8a52) (w 0x1c040a486450e7e 0x2742028c1ab017e 0x1414575410d8a02 0x1cc402e873e8293)))) (q (q (q (w 0x1cc2028c0510357 0xa6c2cd42c9878e 0xc6623a898e8537 0x13ec1b88ad10421) (w 0xc8e1e686d28643 0xc8c2b184f30735 0xcba191c6d30a62 0xd8402a836712b6)) (q (w 0xca6165804b05ce 0x1b2435f87db03c1 0x139c0cd828683c3 0x6dc317805306ba) (w 0x151c255811b0bf6 0x1b0436785670ad6 0x1b141da82570666 0x199a029c6c904a2))) (q (q (w 0x241208dc9ad1452 0x3ac2a380b50bf6 0x1204483885d0ad6 0x50c22140b5894a) (w 0xa1c27885470336 0x23419c86e91166 0x12945ea8983038a 0x1b0436782410902)) (q (w 0x14b406c40eb84aa 0x6de29b833c8287 0x362128c0d90da9 0x208a198c6c10d9e) (w 0x78421386d5076a 0x2d20f0c6c90fb6 0x1b3c1f781e10826 0x260c1aa84a50d82))))) (q (q (q (q (w 0x786240825501d6 0x12044c180010169 0xed43bb8250816b 0xc8c36487db016a) (w 0x13a419c835503c2 0x1b3c2988001011a 0x12942ae84810d82 0x1b1c12a80eb0d7e)) (q (w 0x4b410986bc816b 0x12942408907171e 0x9543638531016a 0x82a191c25b03c3) (w 0x3243bb80dd0806 0xed419186c904a2 0x199c363853103c2 0x3ac35f80b5038e))) (q (q (w 0x2d612a86c10d9e 0x24206cc0d90d95 0x29c313824d0a4a 0x3ae2a985b08123) (w 0x107a0f0c3f71399 0x5c61e6824102e2 0xf2420c83170ac5 0xcbc12b8a708417)) (q (w 0xc8e13185bc84a3 0x422197c6270499 0x10dc0484109890e 0xb5400f4091890e) (w 0x2b14521893900aa 0x1a8435e85170862 0x1864098401f8596 0xcf61ad81c709d2)))) (q (q (q (w 0x199c19482d50615 0x1b3408b801f067a 0x1b2c29282cb0122 0xcbc05a86a10d7a) (w 0x7e31386a10d92 0x2461ab83f50831 0x29c36983cd0d92 0x96c36440b58d92)) (q (w 0x27341f8817084b7 0x29c36986c10172 0x5c205ac0b50d92 0x1c4090430b8172) (w 0x9341b783831122 0x96c053801f0d8a 0x48404288708243 0x2d435f80bf0cb2))) (q (q (w 0x1d2200fc6c7003e 0x7c2d380dd0e32 0x103408d86be816b 0x15405386d3016a) (w 0x1e6435f40b5803e 0xda433389ad01bb 0x29c369801f016a 0x8f43bb405580aa)) (q (w 0x7c2d380cf02fe 0x33e205801e816b 0x189c448804d0f9d 0x46a026c01f08e2) (w 0x33c120804d00a6 0x1b1420880b50d7e 0x1b4c00f86c7008e 0x1b4a026c055014e)))))) (q (q (q (q (q (w 0x13433380a7135a 0x14e00f80dd009b 0x14c12b84071521 0x15402686bf0b4e) (w 0x7c36380470d8a 0x14cc198404d8daa 0x422029c04d0d7a 0x157432c80851616)) (q (w 0x95406380470d8a 0x1b3c06c86c7003e 0x95435e85330d82 0xb7202ac04d0d7e) (w 0x1b3c3638b4d095a 0x15145e880a78d82 0x1e8c3d9826b04d2 0x14cc02687d10702))) (q (q (w 0x15612a80550d7a 0x15405ac2410281 0x15602686bd04aa 0x33e02680b50d79) (w 0xb7c128830f01b1 0x1af429986c10d9e 0x31c00f8055009a 0x7c12680cf0d7e)) (q (w 0x33e02688bd07de 0xdb456280530d95 0x1b1c1268257072e 0x15416a801f05be) (w 0x1af4067858b0a66 0xa8432c4053809a 0x224436380470d8a 0x7c02980cf8c4e)))) (q (q (q (w 0x7e067801e80a7 0x14cc02680a70f45 0x2f44134826b0d7a 0x1af42a280530f66) (w 0x7e12a801f009a 0x15416a88890d8d 0x7c1c086cd0fa2 0x2b4034401f809a)) (q (w 0x13634881a9052a 0x28540f889010e15 0x148c129804b009a 0x2cc1f386f50d22) (w 0x2dc338841906aa 0x13639a83c70836 0x1634121833915a1 0xdc418987130ee6))) (q (q (w 0x1f4413838709e6 0x14e1e384190a5a 0x1cda02ac8c9108d 0x1540ff8107077e) (w 0xd5402581470e16 0x1c2a025c6910352 0x12c028405593ea 0x2cc05b8671009a)) (q (w 0xf9c20d84190dea 0x152025c735078e 0x44417b404d817e 0x22c427789c480ab) (w 0x29e5be873880d3 0x2712056c847003d 0x7a067c3d907c2 0x101c4e240d984a6))))) (q (q (q (q (w 0x15642cd40dd8806 0xc17441098a82 0xcfc29587c68237 0x8aa090c76d0b1e) (w 0xde4275414183da 0x5a20bfc38f071a 0x23541c64169876a 0x4720d4c3b50ac2)) (q (w 0x14cc3bf8213032e 0x36c38a411d83ca 0x21c1ee87b681b7 0x7b619b841e832f) (w 0x25b43ca890d03fd 0x13c2a5422b84a6 0x9361238464847b 0x946298852f0e71))) (q (q (w 0x1cca129c69b0e49 0x1caa12ac741008e 0x1cd212bc739008e 0x46c39b4127824e) (w 0xa5627a89e484b7 0x6a2150c01b0e69 0x3a4483866100e2 0xb7614a81f88353)) (q (w 0x203a0b4c1691079 0x26dc3e342e9894a 0x5c6171817085ef 0x4f2150c2a10e4d) (w 0x832187c26504c6 0x50651b82110282 0x28dc02a82af000d 0x882003c0e903ca)))) (q (q (q (w 0x1a106ca37048a 0x54c44540078a7e 0x1fc1064153911e 0xb7c391420d80ee) (w 0x21140ce82e88443 0x27d4054419d894a 0x15c4ab4245817a 0x1202bc3c5094a)) (q (w 0x25ba002c36506be 0x90435c43298016 0x90437a432f8d4a 0x1bcc00d86f48663) (w 0xf6c1f182d08673 0xd061b282d0867b 0x5ec3c2809d03f1 0x15aa0bdc24103ca))) (q (q (w 0x77442281f906fe 0x3bc50c41dd894a 0x45c01740ef8952 0xc8e12f8322805f) (w 0x15c21a6c36b04ed 0x6045b4434f859a 0xd664d0801e86a7 0x18a21b1c0030d59)) (q (w 0x2b842dc8b530962 0x13cc2a3807300f2 0xd442b387130ad6 0x23a03cc1e5048e) (w 0x1140aa850d0536 0xefc35882cb1486 0xd8c35c83cd0cfe 0xa6e048807882ab))))))) (q (q (q (q (q (q (w 0x1ad43538155003e 0x1c41b186b9079a 0x144c2ac89b486cb 0x1044038836506cf) (w 0x5521b4c36304f6 0x288c00f87bb06ce 0x9ec1bd841106d2 0x288a0aac3630d72)) (q (w 0x1404294801f06ca 0xd8c35c827b02aa 0x159c19a887482ab 0x1e6299824700f2) (w 0x199403c8245003d 0xfbc20d8419016e 0x1ae41e686ad02aa 0x1aec35a86a706c6))) (q (q (w 0x7c05f82c282ab 0x174161c69b048b 0x55435586ad0036 0x1994180801e82ab) (w 0x106443b80790166 0xf3435a86a70836 0x1ab4001826c80f3 0x5560aa86a28603)) (q (w 0x554357840b0d75 0x1abc35d85a7085a 0x11c356433582aa 0x1e621b1c1550d5e) (w 0x169c13d8a8b043a 0x1aac19a81550d5e 0xa0403786bb06c6 0x1e2037c1550d5e)))) (q (q (q (w 0x1bc2c286ad10ca 0x129412640798d46 0x29dc00f86b102ab 0x19fc10e8b791622) (w 0x1e4357871f00de 0x151406d801e866b 0x10ec03c86af00de 0x1e435780cd066a)) (q (w 0x1e418286ac80f3 0x4356407986f6 0x418240db8d56 0xd8e1718400866b) (w 0x1ac4292843714b9 0xcba1b2c4a3094a 0xc39643678aba 0x1bfc14843698ec2))) (q (q (w 0x27940b7819086d7 0x64611b821f051a 0x7a102c205003d 0x21c00f42038406) (w 0x81e103801e810f 0x7a0ffc1ff003d 0x148c00f40838106 0x8de294801e843f)) (q (w 0x7a1b6c527003d 0x7c400f40fd81fa 0x3fe07f801e83e3 0x7a083c107003d) (w 0x232c00f4375900e 0xdfe28c801e86ef 0x7a1c0cb11003d 0x1e3c00f438593d2))))) (q (q (q (q (w 0xe3e0f98a448713 0x7a1c8c787003d 0x4ec00f4393958e 0xe560f98b6e8277) (w 0x7a1ccc63f003d 0x77c00f439d877e 0xe7e301801e83bf 0x10f2112c1f30449)) (q (w 0xb400f43a983e6 0x3c6078801e805b 0xca1d5c1f30bd9 0x7cc139403383e6) (w 0x64e0c9801e83e7 0x7a00cc019003d 0x14400f42738582 0x436086801e80a3))) (q (q (w 0x7a0a4c149003d 0x12c00f4147828e 0x136026801e8097 0x7a11ec23d003d) (w 0x8ac00f4197832e 0x54e0a9801e8457 0x33a00fc057003d 0xbe202bc5a913ce)) (q (w 0x2c1403442c1886e 0x15e06385a900ae 0xbe6063814710e1 0x7ca1d6c3a50241) (w 0x15c17c83af83ca 0xcfc0b142f98dbe 0x58e2a2858f0eda 0x1c9402b83d30355)))) (q (q (q (w 0x8a40a38192867f 0x159c00e87370763 0x15c0d58545067e 0x79410682128767) (w 0xe1c00a82c48773 0x562a285670772 0x39c0fa82c5070d 0x1e94106813283eb)) (q (w 0x183c1d9801503ea 0x1cec13582690b7a 0x15142b381790dbe 0x7417c86ad090a) (w 0x2cdc19f88230956 0x5602b81ab0e4a 0x205c119820d0759 0x4ce3b681790a8a))) (q (q (w 0x13f403881e30405 0x4843128371074a 0x1514384873b0bea 0xdb43b681790452) (w 0x29cc09982190e6e 0x7425580150a56 0x151419f85671046 0x15c0d587090e76)) (q (w 0x1ab43928b370dbe 0x1ec44b401585f2 0x1cec108814109f6 0x2cdc36f80570356) (w 0x5e417c86ad0e4a 0x83c08b80a68243 0x4842b18b8f0a86 0x2cdc36f80570356)))))) (q (q (q (q (q (w 0x5412a82f90d5a 0x1c9402b81ab07a6 0xe640388166814f 0x15c0d587250d22) (w 0x1ce2090c01504aa 0xa9c08b81a3051e 0x159c27a8543041e 0x484056827907a6)) (q (w 0x31c02b81ab0d22 0x1ab43928b370dbe 0x5412a85a705f2 0xdf42b34121814e) (w 0x2243128549086a 0x3cc2f281150b82 0x2e54389807f00ee 0x29c09081e5102e))) (q (q (w 0x15c0d587090e76 0x1ab43928b370dbe 0x77c14740a785f2 0xe0c08b80710e72) (w 0x13d42a184f30426 0x6ac348833f0ace 0x1c9459b86df00ae 0x9542d382f90d5a)) (q (w 0x486053825d002a 0x2b542b386251345 0x22408a81170a92 0x1dc07985e50426) (w 0x4840f2871300fe 0x15c0d587090e76 0x1ab43928b370dbe 0x8a4151405785f2)))) (q (q (q (w 0x9542d380c700ae 0x56053825d002a 0x167202bc7850e81 0x29e2a085a101d6) (w 0xf342b384990535 0x1472075c247146e 0xd02090c55b03e2 0x76c1e1413386be)) (q (w 0x114a0a0c4a5095a 0xe3428b80850756 0x1adc32a40858716 0xc0c03287c30fd6) (w 0x1bcc032c47301de 0x1c9446381ab0b52 0xc44217842707de 0x1c1439682d10266))) (q (q (w 0x115c46180c10e2a 0x1bcc0e4879c81df 0x28a453583550cde 0x115c46180c1084e) (w 0xc6418984e282f3 0x1c943798065094e 0x1c1439689e70b52 0x11cc22b88c30182)) (q (w 0x5e2032c8c70e62 0x19414880ef080a 0x40a032c8c70e62 0x279c2d486f30c3e) (w 0xfbc06081790522 0x109a077c72900ca 0x129400e83b5004a 0x1941f780ef0e62))))) (q (q (q (q (w 0x230c060872908e6 0x13e449c401d88ae 0xe140544025841e 0x17600d805c80cb) (w 0x3be1ee83d71281 0x5e627f850f0409 0x9608b853d0049 0xe0c1c3831b0641)) (q (w 0x65415489c483b7 0xad20cac08704e6 0x65406c80f105a6 0x3c60438691015a) (w 0x3dc19380190571 0x21c348852501e2 0x146c52140f186b2 0x3de04385250406))) (q (q (w 0x3c402b83b50711 0x15e06c873f0452 0x15c28d80190e15 0x1bd200cc6f501ee) (w 0x28202bc70b1496 0xb1c56b40a18646 0x3c61e288370476 0x1ab40f180c30dbd)) (q (w 0x3de25289588187 0x1a441148bab0159 0x6640cd8816832b 0x20a407141998a66) (w 0x129439b83af10e2 0x1cfc0f289f70946 0xe4c4e7873681c7 0x1cd4338835b01c6)))) (q (q (q (w 0x169c0d781d90f6a 0x9ec0ca82a3053e 0x1d0434882010e7e 0xe74038815e81c7) (w 0x8f41e687250e6e 0x1cd411486910276 0x7520afc2291756 0xd442b58549094a)) (q (w 0x169c0af41958ace 0x38c0e682a7053e 0x9ec34882010e7e 0x26c1d740e38e82) (w 0x11fc39c8737047a 0x1a4410080e308f2 0x181c137409b8e82 0x66427340e382ae))) (q (q (w 0x15a0afc485036a 0x1ce20eac281151e 0x169415180fb10fe 0x14cc34881d50e7e) (w 0x26c356874104f6 0x4340bc822683ab 0x1ce424388cc83bf 0xba40988737022e)) (q (w 0x6bc0d181df01c2 0x9ec1538153012e 0x2b411486ad090a 0x25e06c873f0d22) (w 0x55c303826f0421 0x159c111896709ea 0x25c2d38735079a 0x2b406c818f0e7e)))))))) (q (q (q (q (q (q (w 0x14cc140873b0452 0x26c3a0869103aa 0x3dc39b40ad80e2 0x38439a873f0326) (w 0xa8c0ff83990b4a 0x9ec03880ad01ef 0x1d0434881d5090a 0x3da056c09b0d5a)) (q (w 0x1ab4348848504f6 0x16d400c872481ef 0x159c25284f30e6e 0x169c39a83cd0ad6) (w 0x8a406c80970e7e 0x2b40a3828101ee 0x6604d874103aa 0x290a04bc1070e15))) (q (q (w 0x26e04380970292 0x512056c5770979 0x2cdc0d780d98b26 0x8140f186df02c2) (w 0x3de07f836d028e 0x19c206cc1cf01b1 0x2cdc34880d914fe 0x78c36f81610762)) (q (w 0xdb40a3820503e2 0x1ce206cc0f701fe 0x81438580c30582 0x25c1b680d9028e) (w 0x25c02686f4812f 0x30e05b89f8809b 0x5439280b10e69 0x1bd402686710136)))) (q (q (q (w 0x2ac047404d812e 0x114c0c68030812f 0x25c2d04031820a 0xcd411d8784812f) (w 0x2ae35686a50d76 0x7dc3ae84f90fd9 0x12f422980e105e6 0x44a06cc5250006)) (q (w 0x2814133831700b2 0x1e1454a8bb709f2 0x130422e81c5177a 0x10e406c87390dea) (w 0x8e437a405984a2 0x8e410b870081b3 0xc25e845301c2 0xed4292805901b2))) (q (q (w 0x9c00180ba80b3 0xdec05580590e82 0xb5423883b50a4a 0xc404b8a7705fa) (w 0x9d415b85250a2e 0xbbc243834b0692 0x11408c82cb05ce 0x166004850d0a26)) (q (w 0x15c5d38003060d 0xadc53b80590502 0x2402282e704ea 0x2b410340578596) (w 0xc402b8107005a 0xbf413a82b714ee 0xb9c28b851b0a4a 0xb61658009008a))))) (q (q (q (q (w 0xcbc20d83f502e1 0xb82018c6ad0d5e 0xbbc1738487005a 0xb600480450596) (w 0x93a005c3430015 0xde4004802d000a 0x91c1e6886080af 0x2402b803a80b3)) (q (w 0xc941a183288077 0x149424687a105d6 0x1141bc85170596 0x2a02bc02d0012) (w 0x145c175838f0532 0xc9404282608017 0x144c2928329067a 0x1304013408586f2))) (q (q (w 0x1b6c37a84e70b4a 0x1ab433880b7038e 0xdec001821b024e 0x25e28b852508a6) (w 0x86c35680c50ce1 0x25c2cb80270006 0x1434292837b08a6 0x61433840278a2e)) (q (w 0x9c25180030d5a 0x2141a38361068a 0xec0058471090e 0x141aa80450596) (w 0x15c1bc8009005a 0x26c001824e8017 0xb4002800b012a 0x2a2002c00906f2)))) (q (q (q (w 0x16002852500c6 0x2722005c3df024d 0x113a013c40f0a16 0x82c12c402d81f2) (w 0xb5c44383968077 0x1e9a022c3f50986 0x1ae202bc3f70982 0x1a9405c86a70062)) (q (w 0x1ae41e680318d5e 0x17418240638822 0x23c33f8274810b 0xfc30040958196) (w 0x26b4352403f812a 0x1994356808500f2 0x28a413b403f807e 0x1e4352821d0816))) (q (q (w 0x2563568085007e 0xd941f788c70d65 0x1aec2d68465084a 0xd9c10e8003012a) (w 0x1ab40428079007e 0x21403c86a5069a 0xa04031403f8d5a 0x21403c86a4810b)) (q (w 0xfe01f86af0006 0x273203cc1990b1d 0x151c20f830b066e 0x1ab2042c3cd0ace) (w 0x2464271403f807e 0x25e1e98808812b 0xf1441184d70b19 0x1ab406d80470d5e)))))) (q (q (q (q (q (w 0x14b418086b90a8a 0x26e01f86ab00de 0x9b402380630d5d 0x26c01f86ab0d5a) (w 0xf14037803080c7 0x18c02386af07ee 0x1aac356805d04da 0x13d41a84031807e)) (q (w 0xdec00d8014807f 0x10bc277813280c7 0x16a41b580cd0b52 0xe542be406380c6) (w 0x15f2037c55309a6 0x1e204dc57b1262 0x2d3203cc26b0a72 0x231c5e88bb704ce))) (q (q (w 0x151441884c114e6 0x2b611d81dc8157 0x1d0205dc3cd0591 0x1b7a062c7330036) (w 0x36637086dd008e 0x36e337801b0ce1 0x3de2a985a30af1 0x3ec10d887f0dbd)) (q (w 0x1a4407d82510d22 0x1694002897281f3 0x14843c6896d065a 0x22422f410581f2) (w 0x42425f86df0436 0xcb424b83e50b3a 0x147c2ec896d0f1a 0xdcc0738b510462)))) (q (q (q (w 0x16ec03584ed09ee 0x1cec1e385b5179e 0x169409586910e12 0x41439280f90e6a) (w 0x1c9403e848500c6 0x271c2d0406b820a 0x6436f40f990ae 0x1cfc0e38bae820b)) (q (w 0x21c09d822b0062 0x13439b847f046e 0x41c4918724820f 0x1f7c064867106b6) (w 0x1bd43a080b3019a 0x1bd42c281048167 0xc2059c7410166 0x88c2f94107829e))) (q (q (w 0x42603a845512ce 0x207fc0ff0061 0x24408f4113890a 0x1c9a08cc3cd0ad6) (w 0x143a1411f800a 0x51e00286e28277 0xc20a7c24703d1 0x1540e1414b8296)) (q (w 0x19c4023866e82a7 0x1b7c001810282af 0x58602e83688207 0x1f9a0b8c88300b9) (w 0x126401941858a72 0x6361e7805c8067 0xc3a09ec4950279 0x14ec022418f892a))))) (q (q (q (w 0x64e11d82dc808b 0x1a20a0c4930281 0x151426a406993ce 0x34e07380d28333) (w 0xc20d4c1a902d1 0x73401841cf83a6 0x74e0ec8030839b 0xc20eac4890061)) (q (w 0x122c01841d9891a 0x126024803083bb 0xc2027c04f0061 0x3f401840438086) (w 0x496092803081fb 0xc2080c1010061 0x4ac2474031828a 0x2ae29a80aa8257))) (q (q (w 0x5161b680ff08a1 0x77e37c80050de5 0x80a0f4c295152d 0x133c05341f18452) (w 0xb3c0b240a784fe 0x10c5d241658202 0x3d600b80f483eb 0x5a20d4c4a50351)) (w 0x6a20b4c4830476 0x80e3a182018906 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,1876181),(3,32040371597466399528099881),(4,163),(5,139103053717600),(6,126456722956352),(7,2150150837085366486082543937691669),(8,125357211328576),(10,123709286785110),(12,869282697469149239),(13,16979255381),(14,68917073707699979160289333),(15,44734867480189599946022964),(18,3837386676580274069545),(19,1148548762098589886),(20,454899300183744553),(21,311996557122592468376605835308),(22,70126147029229946415054908),(23,463906499438387236),(24,792724804889280552),(25,105561505751093),(27,423386197420032007),(29,172884214058017033564603082934562710855734),(31,563017579560869933),(32,53332421566496),(33,9195003944),(34,468430992605634639),(35,15100207189),(36,9731907624),(37,1008857999349555252),(38,15368634420),(39,1122344),(40,16912449588),(41,314468810091798112895806922805),(42,35667148849124362691092516),(43,69825901371479),(44,68725986730004),(45,68723839148049),(46,8322211925),(47,35737819275296),(48,14905446628856175190060),(49,16980385985),(50,1310772),(51,144296839149656702550584573363150118862852),(52,1153060607928565846),(53,9408978994406239936553),(54,1576329145255452749),(55,42540468506038256928235708114972164149),(60,572024226576769071),(64,51130982113313),(65,10000310324),(66,4612122903879489126432),(67,14295408692),(68,2150098843603716459575852614696964),(69,8389402689),(70,563010433339228201),(72,53332488675407),(73,1148557008503054549),(74,1010192321501883865282869149762),(75,68727664713793),(76,6912925781),(77,77380587633871626777886892),(79,140204712927451),(80,2150183025642303247206571399487492),(81,108307600121909),(82,139101106503744),(83,9408879932265995960495),(84,132),(85,314474552821527721604446437441),(86,4612154448319676424245),(87,14905446628855638245408),(88,6510256145),(89,69275004436532),(90,69827377504311),(93,138552692973661),(97,6510313489),(98,139654957006974),(103,1139534415615606870),(104,3691421734),(105,2150150837085366486082543937691666),(106,35667149065323536439697440),(107,160631556221817937996669470358062225539116),(108,14227865654),(109,139102449172496),(110,1148541615004549206),(111,68726255165485),(113,38085074315869460088864812),(114,463926289976598566),(117,4612122915423690072104),(118,37782732306603799170424872),(119,8302030245798761463872),(120,70126146709437536547643445),(121,562979093835259945),(122,10773348923201055662101),(123,9408979022453854183644),(124,77078245480485828571938902),(125,9408979015304142626978),(126,90718635196456),(127,125905154768936),(128,125905155432488),(129,2072630),(130,106113610530902),(131,1044931881580167208),(132,2535563671553217398503552250331140),(133,105560096284736),(134,137999716352052),(137,5839167529),(140,4612122915424428326958),(141,139103522553943),(142,2150190453584585946956089062998020),(143,125909114552404),(144,77078097897519442973646900),(145,391858251249393671),(146,127005338427432),(147,16980377696),(148,15436464295),(149,128108541542441),(151,35665710034617308832768041),(153,15101280465),(155,122105418783585388640698400),(156,454899300049502253),(157,123159597318240),(158,38085258954455229361668140),(159,53332018733109),(160,37782953514402599168942084),(161,572025879267156034),(162,8560320698773867495464),(163,14295007286),(164,116009483796532),(165,1044926384022028328),(166,1135037413594800300),(167,68726725287989),(168,562985691710398512),(169,19608263130756973679159397487015657478),(170,69827377799221),(171,123709286383632),(173,1153045214363558048),(174,262470492037476332793661677600),(175,360318210316558377),(176,8322375767),(177,21104030026471885288900696440482316350),(178,76170886956377526894633000),(179,68725181480980),(180,7858875980883390013481),(181,102266259734690),(182,10738630801),(184,5839167508),(185,563017027993190445),(187,572025875844210733),(188,135800693096500),(189,572025876515315765),(191,73752592523264795073478720),(193,47832917008437),(194,571987392802971689),(196,1143983580423823413),(198,67076048461901),(199,274853519207739438184538759212),(200,562985691106353184),(201,563009331411722260),(202,20771337597356400662571190830609244164),(203,123709353992244),(204,4686036009551196028975),(206,7858979576871576707132),(207,15436488871),(208,572010483352567863),(210,9371513496330056687701),(212,7858875982535073374249),(213,16913170556),(214,562985691710398505),(216,14905446628855638204448),(217,68723436593188),(219,572025877991931983),(220,120960574365829),(222,50583239294995),(224,1153045213960839328),(225,32038969437732522441342982),(229,69826370822199),(230,106114751782952),(231,106114751766568),(232,486445940870553617),(233,106114751537192),(234,128108608659496),(235,807172572984498698003656917070),(236,15638241320),(237,172883050719819684843310357504066542993428),(238,15638257704),(239,105559827841088),(240,572025878663061569),(244,563009331411722276),(246,436901396831920160),(247,68726725288027),(248,1098976175545884724),(249,1135023660101705778),(250,1013427027099820072),(254,563009333559468052),(255,103365100077108),(256,959335446885081129),(257,68917036818714331386912809),(259,9002857882567748780084),(260,562985691240636452),(266,47832447229990),(267,68725651185700),(269,16980426854),(271,16980549684),(272,140203236384913),(273,8389361709),(274,864796144500572213),(283,16443416628),(290,1581108),(293,15436906601),(294,69827377856565),(296,1884279),(297,116556621856821),(298,139653077958782),(299,126458938425446),(301,16980410468),(304,9335178530960543686844),(312,38085074311363111413989420),(313,123709756710964),(318,1745045),(321,88860401632674041712410630),(329,3763487110841554223108),(331,57180980633648),(334,468430991934283783),(336,139103255036000),(341,51682885427219),(342,69825297080375),(343,391843407506776071),(344,56628540227591),(345,140200551743650),(349,314468808947924322346483359762),(352,1099005318040682629),(353,12953034837),(354,1459221259950268420),(360,14631420108),(364,20273120512623192439384296576933969970),(365,1468220762757849094),(369,68725852823612),(370,127557308047429),(376,32040297805993102333558828),(378,123709286776896),(379,20771337592412197324946041076980236332),(381,15053020595190753755202),(383,13758644356),(388,79792683055667943508590596),(390,68723839320112),(396,59380540940356),(398,468430992672481327),(401,14352044306644888641580),(405,1148555360443572417),(408,105561505579069),(412,139102449565760),(413,37782953658532082238308398),(414,139103053717710),(423,1044961571682451589),(425,8560320682279919001733),(433,105785658358789363949223996),(438,16443547700),(442,1139514621251829812),(443,124807187562548),(447,124805576818740),(448,990909026882584628),(450,10738507828),(456,117112082309172),(462,666601471106318388),(463,1044961022799028276),(466,52232909922324),(468,9372085527150213128245),(475,59380607868976),(478,4362510353),(488,69825498636373),(499,53332622876737),(533,17614218290707897049534109230584750124),(551,1062977070777794724),(556,1148557008704381135),(562,69827377856572),(591,468412297619251205),(599,70126220505421030774784055),(601,68726725189692),(606,138554371571884),(705,68726725238869),(718,1153061708313116862),(730,53332018872340),(731,1769950938648330244),(737,495453140125351953),(738,81073589989720068),(739,3318025),(740,3350793),(754,454896551404675113),(756,16912310364),(757,47832447107091),(761,1819512527466643500),(762,1842030525603495980),(774,47832917008403),(776,126458870440032),(778,3318085),(779,7181180969),(783,69823350890549),(784,3318087),(793,3318097),(794,463901001410486280),(797,3318111),(800,125359358812256),(801,12885983296),(802,16912515196),(804,1081398),(811,15033466976),(822,69218862368708617372147772),(836,1153061705292939440),(845,8389304373),(852,1139534415078375572),(876,77078356151939224693342370),(884,68726724984891),(895,17181712591),(899,14228160596),(901,1081430),(905,32989040254996),(910,16913301571),(949,15435898934),(952,563009333223923780),(959,64875347238965),(961,127008962683044),(962,69827377725500),(969,9408979022453115945148),(973,1044958822367002760),(978,30240126828564),(980,1099002018432434381),(983,572024229194113079),(997,140754602696880),(1002,122602056712224),(1004,572010483352526896),(1006,954851638131720256),(1007,88517129191488),(1012,140754602959056),(1018,69827377766453),(1024,105009870544956),(1029,32989040255012),(1034,14942159966418610733060),(1036,123159597719648),(1040,572010484829167686),(1045,125352715067446),(1047,562985691106377760),(1048,68727664549933),(1055,67623992074260),(1056,35667370430758767011749926),(1060,68725651431484),(1061,563000536661000252),(1063,1823994136525709318),(1064,55528894382085),(1066,32038969464754120205443078),(1075,53332153114644),(1087,531481384569970729),(1113,68727664844860),(1116,121504558719036),(1118,69827377741886),(1132,56631627399206),(1133,1071978770998018193),(1137,633902378396380561943999946914),(1138,1139516821281816738),(1142,138542827675702),(1143,139653278580841),(1144,15301681206),(1146,120960574570644),(1156,53332018831392),(1160,9445881522749001416894),(1165,463926292258414633),(1166,35738154770464),(1172,53332421550148),(1179,35737148137504),(1181,35667149065325183895003177),(1188,9408979023552426025150),(1192,7181500496),(1194,69827377799228),(1199,8389484636),(1202,68725651284027),(1206,9408979022453853921468),(1213,3691388975),(1217,563007134804615245),(1225,69826908086366),(1238,8389140497),(1248,14905446628855839596585),(1254,68725987065921),(1259,3837386668332997222436),(1262,463906499438460975),(1289,10810269458237556883522),(1292,59380540940324),(1294,4161200181),(1296,4501537032622733451317),(1297,68723168157716),(1298,35737685082132),(1300,123709958094993),(1302,53330676531260),(1304,1148545463832297679),(1307,67),(1308,1013431976714305617),(1311,46733606707253),(1316,12953223304),(1318,1153061708313141438),(1327,4686035998007800373303),(1328,69218862368687170989236274),(1335,562985691240636436),(1351,81922005327925),(1353,572022028224618549),(1355,562985691106394148),(1361,53330676531217),(1364,35738289086505),(1375,562985691710398496),(1389,170161456337575601869779096912309474443270),(1390,563017029805056045),(1399,76473782561597640269111313),(1400,6510329873),(1418,56628540252201),(1424,311992929976338370547801489474),(1425,468429893161033796),(1428,14315123789751604518916),(1435,119),(1439,69825297277007),(1452,262470492037476332790507159556),(1462,4686022498755199959119),(1468,14765695109),(1471,531458844850053158),(1479,68726725247027),(1492,51131653275669),(1500,32947065962167475334619174),(1502,35738289143849),(1505,68726724976693),(1507,68723839320109),(1508,6510190624),(1510,262474118076930293647676858374),(1514,486445939729899561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22cc038883f010d 0x1c40ce4205833a 0x1904370820b8e26 0x914093874b048e) (w 0x7fa106c0050e86 0x52a041c08301fa 0x2c820cfc107033e 0x1c340554213862a)) (q (w 0x2ae093874b0e8e 0x1c9c0278819011d 0x2ac37b80bf0002 0x140d487428433) (w 0x49c3a580010e4e 0x2ac37b82450432 0x4040a540ab88f2 0x8cc3068ada8433))) (q (q (w 0x7942a282ad04d2 0x17d41208198843b 0xfec16c82fb03d6 0x1bdc13287af02e6) (w 0x10e43a3870d048a 0x6dc2a2818d0156 0x14c4370811f06de 0xbc20b9c1270e96)) (q (w 0x1e40918a21043a 0xdbc0db817302ee 0x1d1c3868439023e 0x14c437080ab0a8a) (w 0x1d0a03cc1270e96 0x49c3a5807902aa 0x91405a86f680f3 0x49c3a586e100f2)))) (q (q (q (w 0x9044bd828680f3 0x49c3a586e104c6 0x21c0b887268157 0x98c0c1408780e2) (w 0x47e000811e816b 0x2ac37b4171890a 0x49c161874a8157 0x83439341738156)) (q (w 0x2ae0558173031b 0x129406f8bc301c5 0x1d0c0ea821881c7 0xa043a3865701c6) (w 0x84412281270e96 0x1e40f280ab0a62 0x342071c04f048a 0x38e12280e3021e))) (q (q (w 0x2ac3a3870d0385 0x4ea087c1e5055e 0x44c393810f01d2 0x80a071c24501c6) (w 0x43e0898727000a 0x38e30880e30dc1 0x38e07180010319 0x6ec4e0806116fd)) (q (w 0x49c087874a8277 0x8241388150821f 0x5460f484ad0366 0x7a40a884df023d) (w 0x1d2c05580790e8e 0x47e07186f7024e 0x1240d781d9020d 0x38c37b81c90ce6))))) (q (q (q (q (w 0x1d0c087811f01c2 0x5c04e819482a3 0x2ac3a381e514de 0x1d0c087811f0476) (w 0x49c3a58151105e 0x27637080e30dee 0x75402781290061 0x5640be818b089a)) (q (w 0x3fc0ff837f06da 0x69c02780308157 0xacc0b585990346 0x4341bf81210156) (w 0x1a4c07f814902f2 0x49c2d880790e9a 0x2741b680e3010e 0xc63a181710e86))) (q (q (w 0x11fc00082050e4d 0x904093874b0062 0x49c3a580e30dee 0x1e608b88408063) (w 0x5aa043c0630de5 0xa942ad84cf039e 0xb4204ec59b0b3a 0x4ca055c15b0812)) (q (w 0x38e216842907ae 0x61c083410d8816 0x42c379410f8302 0x47e01887348217) (w 0x48636e80010dbd 0x422094c0330ec1 0x1ec27a89dd0562 0x1c1405d80ec80f7)))) (q (q (q (w 0x7242e140bb8e62 0x42609f811e81db 0x27c09980a305dd 0x4fe34d81aa8147) (w 0x1cdc0ec804f0146 0x4cc3f440a3808e 0x6ac0a8c5a3013e 0x95c23c80a3015a)) (q (w 0xce409f40a38212 0x213c51240a38146 0x277414e80b9015e 0x1c1439686dd03ca) (w 0x205403040ad8e56 0x8e45168a2510a2 0x1c94056872682b3 0xcea056c0a30de6))) (q (q (w 0x72427384e90986 0xd5409981570742 0xed412f84271452 0x3042058195143a) (w 0x82453789dd002e 0x1cc411d86dd03ca 0x1cac382872d02a2 0x11e405680a30de6)) (q (w 0x2c8a051c0a30e56 0x7c414640ad857e 0x1c427e84dd03c6 0xdc41d283a703ae) (w 0x2bc0ae841f0c42 0x1cec06a804b078e 0x2b4090831d0e12 0x87c02687370866)))))) (q (q (q (q (q (w 0x2e400087350216 0x2b6000810b0e6a 0x1294057c07103f9 0x1cdc05681ab003e) (w 0x28c0008735009a 0x7e12880010e72 0x25c120807b02cd 0xbdc274407b87a6)) (q (w 0x12ca04bc583076e 0x35625280ad8662 0x13439b81510356 0x7e051801f0002) (w 0xb20abc4790435 0xf4c120884b057a 0x92c07f81570356 0x3400f84710146))) (q (q (w 0x2e4020401f803e 0xb40ae86dc805b 0x1c9c05c80451792 0x1c94382872d0de6) (w 0x7e00f872b08f2 0x7c020c0c100c9 0x2c4338401f8146 0x48400cc0190192)) (q (w 0x11e404c8045823e 0x2a2032c01f0b0a 0x1ce4433807102ca 0x76403287450436) (w 0x40224065809e 0x7c2c280650496 0x1960238014808b 0x482022c01f008a)))) (q (q (q (w 0x26439a40a38ed6 0x12408340b18e8a 0x2a3c047404983a6 0x21c398804f019a) (w 0x32600f80450502 0x1f2c15181cd11c9 0x2ec2d2827b017e 0x114393872b0012)) (q (w 0x32402286dd003e 0x7c12280450dba 0x1c0407586d6803f 0x42437b83390dea) (w 0x104451f80d8808b 0x11602282f5008a 0x1cd436f85850031 0x19434d804500ba))) (q (q (w 0xaf43b84019808a 0xdb422684510946 0x572022c43701fe 0x28dc1e383e703da) (w 0x75402240bb9212 0x6400f83d3008b 0xb4404182fe8193 0xe84053822106ea)) (q (w 0x30c1f780bb0ce2 0x1cec02583c70172 0x1740d586f50206 0x29e00c801f0012) (w 0x56e02288f10241 0x1cdc05c802d0175 0x1294057839c82cb 0x1142f48165078a))))) (q (q (q (q (w 0x42057c3c50aba 0x56c057810b008a 0x6400f80a7078a 0x29e00c8245023e) (w 0x87c22c80cf0db1 0x11c00c801f0012 0x3240d54019814e 0x35439b40af8032)) (q (w 0x11c00c81ab015e 0x660538065014e 0x5741ab83f50839 0xb605c802d1792) (w 0x1c94382872d0dba 0x2be37980a78e4e 0x1f544a440c98032 0x19bc13d835b016e))) (q (q (w 0x15042d287cb03a6 0x32400c8727003e 0x1b740758724816f 0x6439380b70e62) (w 0x2f32064c151016f 0x8545e184f30246 0x8ec25280df1166 0x2040c880a0819f)) (q (w 0x29bc00b81951752 0x1c94396823b016a 0x33c0f28731152e 0x1cc43968457016a) (w 0x238c04e40a18e4a 0x102c13d832b0f96 0x1bcc3ee85a70a82 0x104400f80090142)))) (q (q (q (w 0x6406486dd016e 0x28612286f2813b 0x29a05bc72d0059 0x27400c80a10032) (w 0x6404e80408033 0x1ae03586f48033 0x4fc00c81090036 0x1de03b81bc8037)) (q (w 0x168c488825d1551 0x1bd451f80a2813b 0x28600d804700ca 0x1bd42a0840b0139) (w 0x4fc00c811300ca 0x139200dc01b0142 0x25a044c0891772 0x131400980978282))) (q (q (w 0x71403c802f0c6a 0x25a03cc485178e 0x247402f823f045e 0x1e202fc1c5090a) (w 0x1e62978bbd045e 0x25e00c81130dbd 0xa1413181410ad5 0xf1402f807912ca)) (q (w 0xbc0e286350026 0xb1401a88d880bf 0x24a42e38615007a 0x2e45e480bb0362) (w 0x71431a8013022e 0x154c577873b005e 0x87c0898735090a 0x1c2400d805f0356))))))) (q (q (q (q (q (q (w 0x25c08987350e76 0x161439c80b30032 0xf600c81130036 0x10dc243839f0e15) (w 0x224162405f8226 0x8b40c7849f00ea 0xa2c49483a50c2a 0x2ec49b81b1123a)) (q (w 0x12c14b80b91792 0x44c39a873b0e12 0x25c00d81c5090a 0x2cc01e84570032) (w 0x64089801b0b0a 0x6ac2d18068807b 0x64089803d0182 0x129402f87368097))) (q (q (w 0x12c03d80ad0e72 0x1bd439d87090036 0x44c01e809700ca 0x7940a9401b8032) (w 0x6c36e403d8a66 0x21fc160872a8097 0x384394851f0e0e 0x1cb4398803d000e)) (q (w 0x79415784850e0a 0x1c9429880190096 0x91c08c405f8036 0x1a607385c480cb) (w 0x1cc255854716b1 0x85c0488567002e 0x91c1e68059029e 0x1c9c382872d00be)))) (q (q (q (w 0x6402581e5055e 0x2ba02cc01b0e4a 0x16600d8059048a 0x17e00d873102a2) (w 0x1b417182970855 0x184069863b0556 0x6b410480b504be 0x1fa2036c4850476)) (q (w 0x293425f84e706aa 0x1b437985a704f6 0x161402581e501e6 0x104424287050e5a) (w 0x6c392805900be 0x4b4068404b8032 0x1b7434482291016 0x71437985a7035e))) (q (q (w 0x16400d80190096 0x15ac109839a8097 0x13cc2a38bd5076e 0x71411f8831095a) (w 0x91402d86f280db 0x6c00c805f0096 0x1d614b836280b7 0xe6c42483b51451)) (q (w 0x18431d824100ea 0x14c420884850e5a 0x1c9402f840b038a 0x19bc02c85850032) (w 0x12c12286f300b6 0x1cb4036801b0dba 0x1bcc2988411090a 0x16402f804b048a))))) (q (q (q (q (w 0x6400d87050e4a 0x1bcc0e2830d0b0a 0x6400d805f048a 0x260c1ae40198096) (w 0x12e12286d68037 0x2ca202cc2450df1 0x794079405b8646 0x18609d813680bf)) (q (w 0x4ba036c239025d 0x90404240758476 0x1ee415814e80f3 0x10c0ec8101020d) (w 0x1e605c8078810b 0x1c02044c0710325 0x24637986f7078a 0x25e29e831d01ad))) (q (q (w 0x12f204ec42105dd 0x764042844f06a6 0x2860048374810b 0x3ea051c0090d51) (w 0x2447a40a78012 0x260048380815b 0x26a057c2390341 0x774053896d021e)) (q (w 0x9f4047409b8aa6 0x2ce2d3810c814f 0xb3c080879b0109 0x21540fd408583b2) (w 0x143aa40b583ee 0x131c1fc858c8177 0x33e10d875c8193 0x1cc2031c0630de9)))) (q (q (q (w 0x18c39f40d5810e 0x35e08186ea80c7 0x1e92052c0a50e01 0x1c4a06fc71302ea) (w 0x7e2073c80b01ea 0x1cd2079c1e70462 0x354393406380c6 0x28c4266802681eb)) (q (w 0x3843c18754804f 0x1cea07dc80b0bca 0x64062410182c2 0x11c00180d48207) (w 0x1ba06ac12700c6 0x3743d4850d044a 0x168c0c58133084a 0x1d0407b8793013e))) (q (q (w 0x49c00185210016 0x704055400b8206 0x64399406f81c6 0xfe01f8adc813f) (w 0x2ae2d380c700dd 0x6da00ac0150de9 0x672063c3fd167e 0x22611d84a50112)) (q (w 0x5206ec47f0e6d 0x1b7c0028725147e 0x37606e811f01c7 0x5540318a930dbd) (w 0x1cfa07bc7370a5a 0x6439b80890126 0x42608f80f70e82 0x42437a87df0209)))))) (q (q (q (q (q (w 0x1be206ec0dd01ee 0x8ec4aa40f782aa 0x47c07180dc820b 0x38e12388b881bb) (w 0x5ec084c3a90355 0x8ec4158464821b 0x46606e80030dd6 0x37408c82650305)) (q (w 0x1b5c0fa86488233 0x3dc38041278062 0x12ac1e08a1281ef 0x9343c280e7018e) (w 0x5dc0aa8751048e 0x3dc0fa8645146e 0x46406e80310006 0x31e06e8119024e))) (q (q (w 0x3742c281050211 0x39c0aa80f481cf 0xc402380c70e52 0xb3404e40c781ba) (w 0x23c4044409d96f2 0x2a2073c0d70dc6 0x13c0ee806f013a 0x31c04f809d8182)) (q (w 0x31e06e8031008e 0x43439940f7800a 0x11c07b80d90032 0x2a2082c0dd0062) (w 0x21c042c04f010a 0x11c06380f7020a 0x82a043c0dd0062 0xc412b86e50496)))) (q (q (q (w 0x1d3c06e80cf0476 0xb4c05440c7810e 0x31c37281e514c2 0x21c12b80cf0476) (w 0x2a2063c0dd0062 0x95c06386fb03ea 0x21e06e8031010e 0x21c51b807901ad)) (q (w 0x3ac04340c788ae 0x115c057808681bb 0x2de438540af818e 0x20043a08027067a) (w 0x77422b80870472 0x3de23f820a804f 0x1cdc013873f0476 0xb2013c0c7000a))) (q (q (w 0x21c1408129146e 0x9c00180c708ae 0x169404d4027815e 0x91c07b409b8a42) (w 0x1d0404d873f015f 0x1bd4002804f0e6e 0x90c015409b804e 0x31e0b0853303ca)) (q (w 0x31c0fc80711491 0xc02780dd0e02 0x9c22b81e50136 0x1c4002807a80e3) (w 0xc3758457010e 0x1c603886df00e2 0x21c00180eb0e01 0x38413581c280f7))))) (q (q (q (q (w 0xdc51b8049095e 0xfdc296899303ca 0x29a01bc457010e 0x31e05f809b809e) (w 0x1ee22b802700f6 0x115c04387f500e1 0x1c6001807b0dd6 0x9e03880270de9)) (q (w 0x9a038c0bf014d 0x3c44774027818e 0x1ccc38187410002 0x1fc149407b8032) (w 0x208443380770246 0x1bcc04886f506de 0x1ec2a2817b0192 0x1ee20885330aba))) (q (q (w 0x6ac19c861f0189 0x115c04381dd00f6 0x1d0203dc0270032 0x9c00c87330312) (w 0x157406e81f28123 0x29e013845703ca 0x1fc2db85e30505 0x694433812300ee)) (q (w 0x28dc399874106de 0x21c29981e50032 0x36a03bc02708ae 0x1dc1fb803715e2) (w 0x1ec22b808703ba 0xde05380270356 0x30c070804901b5 0x79403e83c703f6)))) (q (q (q (w 0x1ec22b808703ba 0xdc39280a70356 0xf4436e4037804e 0xdc0138457010e) (w 0x9e01b86df0122 0xde01380dd0eb9 0x1261bd80af03bd 0x20401f89650239)) (q (w 0x8ec3898073146e 0x2afc0b78066807f 0x5c039803f051a 0x28dc389880b0252) (w 0xdc024823b03ca 0x19c50e40178006 0x8e4389885100e6 0x40438080bb0272))) (q (q (w 0x79451b8037002e 0x5e02780710006 0x1cdc23a80890de9 0x9c00b8739000a) (w 0x4e451b8158806f 0xdc39f800b03ca 0x1cdc158873b0dea 0x5c39c81e5000a)) (q (w 0x2e0278071004e 0x2c07340178dae 0x2e0638017000a 0x16b403740178fea) (w 0x47c00185850182 0x13c038800b0fea 0x35c30f8700806f 0x13c01b80710006)))))))) (q (q (q (q (q (q (q (w 0x10540b140378016 0x1e1445e831f0746 0x1cec51b828908ca 0x2c36f82650476) (w 0xfe01b802704a2 0x5c39a81f50e15 0x5e01b803f0dea 0x9c00582511525)) (q (w 0x2c03886f48017 0x5c06b8037009e 0x1ccc04c875e8017 0x5e013800b003e) (w 0x5ec17a40378fea 0x2c01b811f01b2 0x187c19c403f802e 0x2c01f81ab01ae))) (q (q (w 0x21400e403f802e 0xdc043811f008e 0x7600b800b0aba 0x33c02e805701e9) (w 0x5c01f8281003a 0x94a00bc00b004e 0x1c9200ec0170016 0x35c0058017147e)) (q (w 0x13dc04b4037803a 0x14c2da80df07f2 0x28dc26081cb00fa 0x1cec392801f0e82) (w 0x7403180270e72 0x55c0058017006e 0x2c00e81ab004e 0x252005c01d01ae)))) (q (q (q (w 0x1dfc2fa81db0b16 0x37c07983f907e6 0x28dc03e8053078e 0x2a00bc00b030a) (w 0x2c54067401d890a 0xa439b401f8016 0x3ea013c0050016 0x7c01380030472)) (q (w 0x994036401f8016 0xdec00f80a4804f 0x34c05a401f81ae 0x1ac3a040298556) (w 0xfdc1568028806f 0x7940808a37055e 0x342014c00b030a 0x96c07480b5022a))) (q (q (w 0x7940058a37000a 0x2c0c280290e7e 0x1c05d403f8202 0x404005873f0093) (w 0xc01b405381ae 0x35c005803f00a6 0x12201bc01f0502 0xa0403180d50202)) (q (w 0x35c00f80370016 0x28dc03c86f4803f 0x22c00381de806f 0x2c019837b006e) (w 0x1e436b4007803e 0x1e00f8a37000e 0x1cdc53082d30e15 0x2c37a823b02d2))))) (q (q (q (q (w 0x3c405403783ca 0x8ec537826304be 0x6e2007c00b00ea 0x304047864301c6) (w 0x8c33686f8807f 0x190c0d4802b0042 0x2a3c01f80c1011e 0x79402f8037001e)) (q (w 0x7c0058b370066 0x5b2007c007023e 0xef433480cb04fa 0x1c08f800f0dae) (w 0x140d48736800f 0x17ac034400f8016 0x44402a813506b6 0x79415781b502be))) (q (q (w 0x28dc03240218016 0xaea010c00f0042 0x28dc511803d00e6 0x8e00581e5055e) (w 0x25441da83ef1471 0x334011895f1326 0x3e0078021023e 0x33405980050ead)) (q (w 0x47c00581a9001e 0x7c59b80070042 0x2c00f8201028e 0x48459b8016800f) (w 0x1d04392873b023e 0xa2007c0070032 0x3c08987330fea 0x48400c800b023e)))) (q (q (q (w 0x2a4c00a400f800e 0x48400c800f04aa 0x3d200acb37000e 0x104459b800b004e) (w 0x95200bc01904aa 0x5c39680190046 0x48400780150226 0x1e00e800b000e)) (q (w 0x132005c1c50fb1 0xddc226400f800e 0x2a4021819e802b 0x52c09280a0802f) (w 0x2a400b80430106 0x11f44eb4017800e 0x1c12286f4803b 0x6ac0ec8016803f))) (q (q (w 0x78400380ff000a 0x264022875e802f 0x40c39981a500a2 0x1c0028019002e) (w 0x8608986dc802f 0x8400581130e65 0x1400c800f002e 0x5f408780148017)) (q (w 0x1c07f810706da 0x13c0a2844d029a 0x34089843701fe 0x1bcc19c810b08e2) (w 0x1c002836d048a 0x81a005c00b001e 0x1c0ff400d800e 0x560038236801f)))))) (q (q (q (q (q (w 0xe4200bc0070709 0x1c1ce4021800e 0x9e00381488047 0x65a014c00700a1) (w 0x1c1394033800e 0x260038008806f 0x3f201ec0070489 0x1c020403f800e)) (q (w 0x10e00380448083 0x12a022c00700b1 0x1c02d4049800e 0x5e00b80a8800f) (w 0x1c9c05883d30085 0x2c00282a10356 0x1439387350226 0x78c00640058016))) (q (q (w 0x6fc0da85f28017 0x160208004801b 0x1d32021c0190e81 0xa2023c019008e) (w 0x2f400b404b80f2 0x1b7c1328aa30ce2 0x5e01e86f50e6a 0x1be408d8a5f0051)) (q (w 0xc014404d800a 0xc380404f802e 0x13c05b86f280a3 0x35c00b805d146e) (w 0x297c37e8142809f 0x13c00b804d146e 0x25540f7803a809b 0x1be201dc47f16da)))) (q (q (q (w 0x14e00283f7139a 0xfdc29b871d0075 0x1425285450aba 0x13c00b804d00a6) (w 0x5e00b8031007a 0x26a018c27d0145 0xf437e403b8182 0x5e0208016809b)) (q (w 0x1c2c01f80270041 0xec08f402184fa 0x5c3a0402780f2 0x10403c811e8077) (w 0x5c04f80030ed2 0x17403c8046807f 0xec01f801706f6 0x8400c403b946e))) (q (q (w 0x9c01440218076 0x8451b80190006 0xf438140218076 0x8a013c0170042) (w 0x1437c827d079a 0x27c01086f500a2 0x3a011c03d002e 0x67450c822901c2)) (q (w 0x9f404e86fb094a 0x1401086f90022 0x8437b86f500a2 0x3e00b8023013e) (w 0x3c0558023023d 0x3e00b8027013e 0x62008c2350dd1 0x3e013800f06f6))))) (q (q (q (q (w 0x5fa010c017013d 0x12a011c01501de 0xb43a040278006 0x1d3437680170eca) (w 0x182016c017146e 0x188c31085c90612 0x246c009803505b6 0x7407286351276)) (q (w 0x3c39b873b022e 0x98407c401d800a 0x74407684a3097e 0x2b201ac00f0aa6) (w 0xd43388221067a 0xa34145822904ba 0x12140e280290172 0xd6007854104fa))) (q (q (w 0x1ce401a83310409 0xa0436f8737003a 0x3c59b8485038a 0x28dc08f8027000a) (w 0x1214007401d805a 0x5c00e809e804f 0xb442d686fe803b 0x1d0401b80330006)) (q (w 0xb600b801d0502 0x941da8223000d 0xbb416a800911b2 0xbc01c8013069e) (w 0x71401381170c6a 0x4cc30b84570256 0x1e002800f006e 0x1c37188ed0339)))) (q (q (q (w 0x14018802704fa 0x1e00e80310052 0x19d2004c0050125 0xb7c26689ad11b6) (w 0x812009c0050e9e 0xb4420380130482 0xa401380370066 0xb4003801d0012)) (q (w 0x2e3c01540078042 0x1c1e682230ad6 0x12400b84a50a62 0xc014804d008a) (w 0x1c08f809f003e 0xb92004c005002e 0x115c18c893b0256 0x4e002800f004e))) (q (q (w 0x4f4319801b09c5 0x9c0da81c7001a 0x360078017094a 0x4c410780e10015) (w 0x23409e81110336 0x9241998013001a 0x81401181330452 0x5401e827d006e)) (q (w 0x240088411009a 0x11425280270a62 0x27c00f80030052 0x1400b800f000e) (w 0xc00380488007 0x10a003c37b0007 0xc3ab84830002 0x140078017000e))))))) (w 0x70032 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h60 h64 h75 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1336 u92 92),(R Z2406 u15 15),Z3561⟩,⟨(R Z483 u12 12),Z1606,(R u56 Z2660 56),Z3984⟩,⟨Z925,(R u101 Z1891 101),(R u121 Z2931 121),Z4077⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3209,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1461 21),Z2475,Z3649⟩,⟨(R u14 Z688 14),(R Z1654 u92 92),(R u101 (R u85 Z2746 85) 101),Z4017⟩,⟨Z959,(R u101 Z1932 101),(R u121 Z2978 121),Z4101⟩,⟨(R u85 Z1157 85),Z2276,Z3263,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u14 Z1516 14),(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R u79 (R u76 Z810 76) 79),Z1732,(R u56 Z2811 56),Z4036⟩,⟨Z1028,(R u37 Z1973 37),(R u121 Z3036 121),(R Z4132 u107 107)⟩,⟨(R u56 Z1197 56),(R u14 Z2339 14),Z3327,(R u56 Z1197 56)⟩⟩,⟨⟨(R Z377 u136 136),Z1557,(R Z2618 u179 179),Z3871⟩,⟨Z883,(R (R Z1817 u67 67) u107 107),(R u56 Z2875 56),(R Z4056 u91 91)⟩,⟨(R u85 Z1065 85),(R u100 Z2044 100),Z3178,Z4158⟩,⟨(R Z1232 u120 120),Z2369,Z3496,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1340 u92 92),(R u79 Z2417 79),Z3611⟩,⟨Z505,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2677,Z3991⟩,⟨Z930,(R u101 Z1896 101),(R u121 Z2935 121),(R Z4083 u107 107)⟩,⟨(R u85 Z1110 85),Z2161,Z3227,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1500,(R Z2484 u108 108),Z3665⟩,⟨(R u79 (R u75 Z751 75) 79),(R Z1658 u92 92),(R u56 Z2766 56),Z4021⟩,⟨(R (R Z988 u67 67) u91 91),(R u101 Z1937 101),(R u121 Z2982 121),Z4116⟩,⟨(R u85 Z1170 85),(R Z2299 u173 173),Z3306,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u14 Z1520 14),Z2586,Z3774⟩,⟨(R u76 Z820 76),(R u100 Z1750 100),(R u56 Z2815 56),Z4041⟩,⟨Z1038,(R u101 Z1995 101),(R u57 Z3112 57),Z4136⟩,⟨(R u56 Z1202 56),Z2343,Z3359,(R u56 Z1202 56)⟩⟩,⟨⟨Z404,Z1566,Z2643,(R Z3902 u91 91)⟩,⟨Z898,(R u100 Z1867 100),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4060 u91 91)⟩,⟨(R u85 Z1073 85),Z2052,(R (R Z3183 u58 58) u190 190),Z4167⟩,⟨(R u57 Z1245 57),(R Z2379 u78 78),Z3506,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2435,Z3633⟩,⟨(R (R Z644 u5 5) u15 15),Z1636,Z2700,(R Z3998 u107 107)⟩,⟨Z941,Z1905,(R u121 Z2939 121),Z4087⟩,⟨(R u21 Z1130 21),(R Z2167 u108 108),(R (R Z3234 u64 64) u191 191),(R u21 Z1130 21)⟩⟩,⟨⟨Z87,(R u14 Z1506 14),Z2488,Z3690⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1677 1) 37),Z2770,Z4026⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R u60 (R u57 Z3002 57) 60),Z4122⟩,⟨Z1187,(R u101 Z2311 101),(R (R Z3316 u120 120) u124 124),Z1187⟩⟩,⟨⟨(R Z270 u5 5),Z1537,Z2591,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2852,Z4045⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z3129,Z4142⟩,⟨Z1216,(R u14 Z2347 14),Z3420,Z1216⟩⟩,⟨⟨Z459,(R Z1579 u15 15),Z2647,(R Z3908 u107 107)⟩,⟨Z903,(R u37 Z1873 37),(R u57 Z2923 57),Z4066⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),Z3199,(R u21 Z1078 21)⟩,⟨(R u121 Z1268 121),Z2383,Z3522,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u14 Z681 14),Z1647,(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨Z946,(R u37 Z1910 37),(R u121 Z2943 121),Z4092⟩,⟨(R u21 Z1142 21),(R (R (R Z2192 u11 11) u44 44) u171 171),Z3259,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R u14 Z1512 14),Z2541,Z3754⟩,⟨(R u14 Z793 14),(R u101 (R u65 Z1703 65) 101),Z2797,Z4032⟩,⟨Z1016,(R u37 Z1961 37),(R u57 Z3012 57),(R Z4126 u107 107)⟩,⟨(R u56 Z1192 56),Z2332,Z3321,(R u56 Z1192 56)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1547 u78 78),Z2610,Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,(R u56 Z2862 56),(R Z4051 u91 91)⟩,⟨(R u85 Z1060 85),(R u56 Z2025 56),(R u121 Z3143 121),Z4148⟩,⟨Z1225,Z2358,Z3489,Z1225⟩⟩,⟨⟨(R u14 Z476 14),Z1588,(R u60 (R u56 Z2652 56) 60),Z3913⟩,⟨Z920,(R u37 Z1885 37),(R u57 Z2927 57),Z4071⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),Z3205,(R u21 Z1085 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3551,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1337 u92 92),Z2411,Z3608⟩,⟨(R u76 Z499 76),Z1608,(R u60 Z2662 60),(R Z3985 u91 91)⟩,⟨Z927,(R u101 Z1892 101),(R u121 Z2932 121),Z4078⟩,⟨(R u85 Z1107 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3210,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1462 21),Z2476,Z3651⟩,⟨(R u14 Z690 14),(R Z1655 u92 92),Z2753,(R Z4018 u91 91)⟩,⟨Z962,(R u101 Z1933 101),(R u121 Z2979 121),Z4102⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),Z3293,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u14 Z1517 14),(R (R Z2563 u58 58) u178 178),Z3767⟩,⟨(R u79 Z811 79),(R Z1734 u36 36),(R u56 Z2812 56),Z4037⟩,⟨Z1031,(R u101 Z1985 101),Z3105,Z4133⟩,⟨Z1199,Z2340,Z3328,Z1199⟩⟩,⟨⟨Z401,Z1558,(R Z2619 u179 179),Z3899⟩,⟨Z894,(R u100 Z1847 100),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4057 u91 91)⟩,⟨(R u85 Z1066 85),Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4159⟩,⟨Z1235,Z2372,Z3500,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1352,(R u79 Z2418 79),Z3612⟩,⟨(R (R Z510 u73 73) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u100 Z2683 100),Z3992⟩,⟨Z932,(R u101 Z1898 101),(R u121 Z2936 121),(R Z4084 u107 107)⟩,⟨(R u85 Z1111 85),(R Z2164 u108 108),Z3231,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1501,Z2485,Z3668⟩,⟨(R u79 (R u75 Z756 75) 79),Z1659,(R u56 Z2767 56),Z4023⟩,⟨Z989,(R u101 Z1938 101),Z2999,Z4117⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),(R (R Z3311 u120 120) u124 124),(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1527,Z2588,Z3816⟩,⟨(R u76 Z821 76),(R u100 Z1752 100),Z2832,Z4042⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),(R u57 Z3117 57),Z4139⟩,⟨Z1203,(R u14 Z2344 14),Z3372,Z1203⟩⟩,⟨⟨Z405,Z1571,Z2644,Z3903⟩,⟨Z899,(R (R u100 Z1868 100) u108 108),(R u57 Z2919 57),(R Z4063 u91 91)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2055 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u57 Z1248 57),(R Z2380 u78 78),Z3517,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1365 u11 11) u28 28) u155 155),Z2437,Z3635⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z1640,(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨Z943,(R u37 Z1906 37),(R u121 Z2940 121),Z4088⟩,⟨(R u21 Z1131 21),Z2168,(R (R Z3235 u64 64) u191 191),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1507,(R u57 Z2490 57),Z3694⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2771,Z4027⟩,⟨(R (R Z1013 u28 28) u148 148),Z1958,(R u60 (R u57 Z3003 57) 60),Z4123⟩,⟨Z1188,Z2325,Z3317,Z1188⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1539,Z2592,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R Z2855 u120 120),Z4048⟩,⟨(R u21 Z1046 21),Z2009,(R u121 Z3132 121),Z4143⟩,⟨Z1219,(R u14 Z2348 14),Z3446,Z1219⟩⟩,⟨⟨(R u14 Z465 14),(R u79 Z1582 79),(R u56 Z2648 56),Z3909⟩,⟨Z904,(R u37 Z1875 37),(R u57 Z2924 57),Z4068⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3200,(R u21 Z1080 21)⟩,⟨Z1288,Z2385,Z3524,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u14 Z683 14),Z1648,(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z954,(R u37 Z1911 37),(R u121 Z2944 121),Z4094⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u11 11) u44 44) u171 171),Z3260,(R u21 Z1144 21)⟩⟩,⟨⟨Z147,Z1513,Z2547,Z3755⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R Z2802 u120 120),Z4033⟩,⟨Z1018,(R u37 Z1969 37),(R u57 Z3013 57),(R Z4127 u107 107)⟩,⟨Z1193,(R u14 Z2333 14),Z3322,Z1193⟩⟩,⟨⟨(R u79 Z335 79),(R Z1550 u78 78),Z2613,Z3867⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1787 u36 36),(R u56 Z2863 56),(R Z4052 u91 91)⟩,⟨(R u85 Z1061 85),(R u56 Z2031 56),(R u121 Z3144 121),Z4149⟩,⟨Z1229,Z2361,Z3491,Z1229⟩⟩,⟨⟨(R u14 Z477 14),(R u79 Z1589 79),(R u56 Z2654 56),Z3916⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4072⟩,⟨(R u85 Z1103 85),Z2117,Z3206,(R u85 Z1103 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3557,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1338 u92 92),(R u79 Z2412 79),Z3609⟩,⟨(R u76 Z500 76),Z1609,(R u60 (R u56 Z2665 56) 60),(R Z3986 u91 91)⟩,⟨Z928,(R u101 Z1894 101),(R u121 Z2933 121),Z4081⟩,⟨(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1475 85),(R Z2482 u108 108),Z3661⟩,⟨(R (R u14 Z693 14) u142 142),Z1656,(R u56 Z2764 56),Z4019⟩,⟨Z969,(R u101 Z1934 101),(R u121 Z2980 121),(R Z4114 u107 107)⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3294,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1518,(R (R Z2565 u58 58) u178 178),Z3769⟩,⟨(R u79 Z812 79),(R Z1735 u36 36),(R u56 Z2813 56),Z4039⟩,⟨(R Z1036 u92 92),(R u101 Z1986 101),(R u57 Z3106 57),Z4134⟩,⟨(R u56 Z1200 56),Z2341,Z3351,(R u56 Z1200 56)⟩⟩,⟨⟨Z402,Z1560,Z2641,Z3900⟩,⟨Z896,(R (R u100 Z1865 100) u108 108),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4058 u91 91)⟩,⟨(R u85 Z1068 85),(R u100 Z2048 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4160⟩,⟨(R u57 Z1239 57),(R Z2377 u78 78),Z3501,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R Z1362 u11 11) u28 28) u155 155),(R u79 Z2424 79),Z3613⟩,⟨(R u76 (R u75 Z592 75) 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u100 Z2689 100),Z3996⟩,⟨Z934,(R u101 Z1901 101),(R u121 Z2937 121),Z4085⟩,⟨(R u85 Z1112 85),(R Z2165 u108 108),(R (R Z3232 u64 64) u191 191),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1503 14),(R Z2486 u108 108),Z3670⟩,⟨(R u79 (R u75 Z767 75) 79),(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56),(R Z4024 u107 107)⟩,⟨Z990,(R u101 Z1939 101),(R u60 (R u57 Z3000 57) 60),Z4118⟩,⟨Z1180,(R u101 Z2307 101),(R (R Z3312 u120 120) u124 124),Z1180⟩⟩,⟨⟨(R u100 Z186 100),Z1530,Z2589,Z3817⟩,⟨(R u76 Z822 76),(R u100 Z1753 100),Z2849,Z4043⟩,⟨(R Z1040 u92 92),(R u101 Z1997 101),(R u57 Z3118 57),Z4140⟩,⟨Z1213,(R u14 Z2345 14),Z3380,Z1213⟩⟩,⟨⟨(R u1 Z414 1),(R Z1574 u15 15),Z2645,Z3905⟩,⟨Z900,(R (R u100 Z1869 100) u108 108),(R u57 Z2921 57),(R Z4064 u91 91)⟩,⟨Z1076,Z2064,Z3187,Z1076⟩,⟨(R u57 Z1251 57),(R Z2381 u78 78),Z3519,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1366 u11 11) u28 28) u155 155),Z2439,Z3639⟩,⟨(R u14 Z672 14),Z1641,(R u37 (R u21 Z2716 21) 37),Z4002⟩,⟨Z944,(R u37 Z1907 37),(R u121 Z2941 121),Z4090⟩,⟨(R u21 Z1133 21),(R Z2169 u108 108),(R (R Z3236 u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1510 14),Z2511,Z3750⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1692 65) 101),Z2778,Z4028⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1959 37),(R u57 Z3010 57),(R Z4124 u107 107)⟩,⟨(R u56 Z1189 56),Z2329,Z3318,(R u56 Z1189 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1541,Z2593,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R Z2856 u120 120),Z4049⟩,⟨(R u21 Z1057 21),Z2011,(R u121 Z3137 121),Z4146⟩,⟨Z1220,(R u14 Z2349 14),Z3449,Z1220⟩⟩,⟨⟨(R u14 Z466 14),Z1583,(R u60 Z2649 60),Z3910⟩,⟨Z906,(R u37 Z1876 37),(R u57 Z2925 57),(R Z4069 u107 107)⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),Z3203,(R u21 Z1081 21)⟩,⟨Z1305,Z2387,Z3525,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u14 Z684 14),Z1652,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨Z956,(R u37 Z1912 37),(R u121 Z2945 121),Z4099⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u11 11) u44 44) u171 171),Z3261,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u14 Z1514 14),Z2551,Z3756⟩,⟨(R u79 (R u76 Z808 76) 79),Z1712,(R Z2803 u120 120),(R Z4034 u91 91)⟩,⟨Z1022,(R u37 Z1970 37),(R u57 Z3014 57),(R Z4128 u107 107)⟩,⟨Z1194,Z2335,Z3323,Z1194⟩⟩,⟨⟨Z336,Z1553,(R Z2615 u179 179),Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1788 u36 36),(R u56 Z2869 56),(R Z4054 u91 91)⟩,⟨(R u85 Z1062 85),(R Z2033 u36 36),Z3158,Z4152⟩,⟨(R Z1230 u120 120),Z2366,Z3493,(R Z1230 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),(R u79 Z1595 79),(R u60 Z2656 60),Z3917⟩,⟨Z923,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4073⟩,⟨(R u85 Z1104 85),Z2124,Z3207,(R u85 Z1104 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3559,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1339,Z2416,Z3610⟩,⟨(R u76 Z501 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2676 100),Z3988⟩,⟨Z929,(R u101 Z1895 101),(R u121 Z2934 121),Z4082⟩,⟨(R u85 Z1109 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3225,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1481 85),(R Z2483 u108 108),Z3663⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1657 u92 92),(R u56 Z2765 56),Z4020⟩,⟨(R (R Z983 u67 67) u91 91),(R u101 Z1936 101),(R u121 Z2981 121),Z4115⟩,⟨(R u85 Z1168 85),(R u37 Z2290 37),Z3300,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u14 Z1519 14),(R (R Z2567 u58 58) u178 178),Z3773⟩,⟨(R u79 Z813 79),(R u100 Z1749 100),(R u56 Z2814 56),(R Z4040 u107 107)⟩,⟨(R Z1037 u92 92),(R u101 Z1987 101),(R u57 Z3111 57),Z4135⟩,⟨(R u56 Z1201 56),(R u14 Z2342 14),Z3357,(R u56 Z1201 56)⟩⟩,⟨⟨Z403,Z1562,Z2642,Z3901⟩,⟨Z897,(R (R u100 Z1866 100) u108 108),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4059 u91 91)⟩,⟨(R u85 Z1069 85),(R u100 Z2050 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4161⟩,⟨(R u57 Z1242 57),(R Z2378 u78 78),Z3505,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1363 u28 28) u155 155),(R u79 Z2428 79),Z3632⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1634,(R (R Z2695 u120 120) u124 124),(R Z3997 u107 107)⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4086⟩,⟨Z1129,(R Z2166 u108 108),(R (R Z3233 u64 64) u191 191),Z1129⟩⟩,⟨⟨(R u65 Z71 65),Z1504,(R Z2487 u108 108),Z3689⟩,⟨(R u79 (R u75 Z769 75) 79),(R u37 (R u1 Z1672 1) 37),(R u56 Z2769 56),Z4025⟩,⟨Z992,(R u101 Z1940 101),(R u60 (R u57 Z3001 57) 60),Z4119⟩,⟨Z1182,(R u101 Z2310 101),(R (R Z3315 u120 120) u124 124),Z1182⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1533,Z2590,Z3820⟩,⟨Z823,(R u100 Z1754 100),Z2850,Z4044⟩,⟨(R Z1041 u92 92),(R u101 Z1998 101),(R u57 Z3124 57),Z4141⟩,⟨Z1214,Z2346,Z3384,Z1214⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R Z1577 u15 15),Z2646,Z3907⟩,⟨Z901,(R (R u100 Z1870 100) u108 108),(R u57 Z2922 57),Z4065⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),Z3198,(R u21 Z1077 21)⟩,⟨Z1256,Z2382,Z3521,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1447,Z2444,Z3641⟩,⟨(R u14 Z674 14),Z1646,(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z945,(R u37 Z1908 37),(R u121 Z2942 121),Z4091⟩,⟨(R u21 Z1140 21),(R (R Z2191 u44 44) u171 171),Z3258,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1511,(R u121 Z2516 121),Z3752⟩,⟨(R u14 Z792 14),(R u101 (R u65 Z1698 65) 101),Z2796,Z4029⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1960 37),(R u57 Z3011 57),(R Z4125 u107 107)⟩,⟨(R u56 Z1191 56),Z2330,Z3319,(R u56 Z1191 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1544,Z2594,Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,(R u56 Z2860 56),(R Z4050 u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),(R u121 Z3138 121),Z4147⟩,⟨Z1222,Z2356,Z3488,Z1222⟩⟩,⟨⟨Z469,(R u79 Z1587 79),Z2651,Z3912⟩,⟨Z908,(R u37 Z1880 37),(R u57 Z2926 57),Z4070⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),Z3204,(R u21 Z1083 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3546,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1458 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u14 Z687 14),(R Z1653 u92 92),(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨Z957,(R u37 Z1913 37),(R u121 Z2977 121),Z4100⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u11 11) u44 44) u171 171),Z3262,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1515,Z2560,Z3757⟩,⟨(R u79 (R u76 Z809 76) 79),Z1729,Z2806,Z4035⟩,⟨Z1027,(R u37 Z1972 37),(R u57 Z3015 57),(R Z4131 u107 107)⟩,⟨(R u56 Z1195 56),(R u14 Z2336 14),Z3325,(R u56 Z1195 56)⟩⟩,⟨⟨Z353,Z1554,(R Z2616 u179 179),Z3870⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1797 100),(R u56 Z2872 56),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u85 Z1064 85),(R u100 Z2042 100),Z3167,Z4153⟩,⟨(R Z1231 u120 120),Z2367,Z3495,(R Z1231 u120 120)⟩⟩,⟨⟨Z479,(R u79 Z1599 79),(R u60 (R u56 Z2658 56) 60),Z3982⟩,⟨Z924,(R u101 Z1890 101),(R u121 Z2930 121),Z4074⟩,⟨(R u85 Z1105 85),Z2135,Z3208,(R u85 Z1105 85)⟩,⟨(R Z1335 u92 92),(R Z2404 u15 15),Z3560,(R Z1335 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
