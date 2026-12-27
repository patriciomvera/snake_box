import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080144436) (lf 155653) (lf 155653)) (lf 1433773) (lf 15906480325) (lf 2023669)) (node (node (lf 11342520453) (lf 138553498501216) (lf 11342520453) (lf 11342520453)) (lf 3557187603) (lf 51682885648454) (lf 1139548161054703804)) (node (lf 2214780949) (lf 106115557187741) (lf 140202699612375) (lf 3309875)) (node (lf 1368227) (lf 125907840311429) (lf 136904835916005) (lf 138548129792016))) (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 14027448519) (lf 16980582645)) (node (node (lf 9961593105863934074886) (lf 16913358972) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16443154597) (lf 136903762043093) (lf 9408965512754617893054)) (node (lf 51129237020685) (lf 4362592315) (lf 1013431976446263456) (lf 3342663)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 876643) (lf 136349911810076))) (node (node (node (lf 11074183301) (lf 15435874371) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 14027448465) (lf 17114783959)) (node (lf 10134659219) (lf 136352328220840) (lf 14698569883) (lf 3244303)) (node (lf 423372451980984334) (lf 35738356260913) (lf 486445941139210276) (lf 3244381)) (node (lf 127005338443943) (lf 1044949476048404616) (lf 15906480301) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 16644735096) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 14698586323) (lf 16980598971)) (node (lf 117110136283283) (lf 35738222026781) (lf 69825498701911) (lf 3326247)) (node (lf 4362346513) (lf 581699) (lf 468430992672604198) (lf 3187075)) (node (lf 468400752277372936) (lf 1794255) (lf 140203773452463) (lf 17046986878)))) (node (node (node (node (lf 548871) (lf 123157382692916) (lf 548871) (lf 548871)) (lf 1433763) (lf 1695823) (lf 2007219)) (node (node (lf 9887797121271134789636) (lf 15772450916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148170899) (lf 122610110881991) (lf 139104597409980)) (node (lf 17593662603272) (lf 139100906021021) (lf 1144037465621479630) (lf 3244351)) (node (lf 29140078370853) (lf 56630687948871) (lf 15638257833) (lf 92369446043676))) (node (node (node (lf 4630585349) (lf 15772155968) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 14966972615) (lf 16980549861)) (node (node (lf 26939175854089) (lf 139654620758136) (lf 26939175854089) (lf 26939175854089)) (lf 1564823) (lf 15101272277) (lf 3227907)) (node (lf 720662262378037388) (lf 8523358271) (lf 123709555343520) (lf 3260747)) (node (lf 125906229436549) (lf 13356277897) (lf 1925347) (lf 11275624488))) (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 15101206733) (lf 2023639)) (node (lf 10403111059) (lf 8254890043) (lf 68725718605853) (lf 3195157)) (node (lf 4362346525) (lf 35738289143840) (lf 9003074085041039229124) (lf 3318163)) (node (lf 15503581351) (lf 647245) (lf 1957999) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 14698569875) (lf 9372081034554964132026)) (node (lf 117110136283269) (lf 35738221977629) (lf 8523620447) (lf 3260715)) (node (lf 106113677893777) (lf 1630403) (lf 131407143297191) (lf 10939924496)) (node (lf 11879653541) (lf 1053962173398220994) (lf 130857723297968) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 5436465167) (lf 2023603)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 9076798002144061571270) (lf 69827176415294)) (node (lf 2147647496) (lf 139101174472861) (lf 53332690051153) (lf 3195205)) (node (lf 55528088969221) (lf 14430101703) (lf 1908965) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 1736771) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 8781650092566125265038) (lf 16443547829)) (node (lf 7674638256168252850312) (lf 1581237) (lf 1794139) (lf 3293443)) (node (lf 2214813719) (lf 12953575611) (lf 8634112179769926238370) (lf 3211601)) (node (lf 8412526037914533249156) (lf 15638143175) (lf 68726792429613) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 17046683715) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 15101206673) (lf 2056315)) (node (lf 1946329107) (lf 12819341499) (lf 68725718491165) (lf 3293467)) (node (lf 794657) (lf 12953575601) (lf 9003074083391570215076) (lf 3342701)) (node (lf 1384489) (lf 876623) (lf 13503584176538449985582) (lf 1925155))) (node (node (node (lf 2751537159) (lf 136353804124246) (lf 2751537159) (lf 2751537159)) (lf 11879686313) (lf 1098997070630109380) (lf 68727731888189)) (node (lf 5838659603) (lf 68723839311901) (lf 69825364418639) (lf 3211569)) (node (lf 105563922071696) (lf 1459208065340948484) (lf 9076870068535266164902) (lf 13087408144)) (node (lf 368675) (lf 7315529805) (lf 129757943038128) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 7449862223) (lf 1859795)) (node (node (lf 918828891648401540) (lf 139653412798566) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988905898004) (lf 9076798002144061472918) (lf 1148555360443678910)) (node (lf 120409073885339) (lf 139100905906333) (lf 53332622835744) (lf 3162439)) (node (lf 88255274378863047984037892) (lf 14430036103) (lf 2040041) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 1513254010252525584) (lf 16712130791)) (node (lf 1812111379) (lf 2040001) (lf 8255168603) (lf 3227913)) (node (lf 6375858199) (lf 140200686117039) (lf 486445941139456068) (lf 3162451)) (node (lf 56627600613383) (lf 14564237449) (lf 15906676941) (lf 1597603))) (node (node (node (lf 4765048839) (lf 15302557796) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 6107619411) (lf 8523833435)) (node (lf 3556941829) (lf 16845856923) (lf 53332690034775) (lf 3162407)) (node (lf 2214830097) (lf 12953460897) (lf 61029808136231) (lf 3285391)) (node (lf 26940786647049) (lf 1679555) (lf 17114718415) (lf 16644333688))) (node (node (node (lf 9740061023700435124228) (lf 126458870415456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879653521) (lf 1098995421161226388) (lf 68727664771132)) (node (lf 5838659591) (lf 68723570745373) (lf 140202833862875) (lf 3162419)) (node (lf 319523) (lf 15369674949) (lf 57731273498665) (lf 125353990062096)) (node (lf 876591) (lf 3984911095072614285324) (lf 811091) (lf 136350717116456))))) (node (node (node (node (node (lf 286725) (lf 13087703092) (lf 286725) (lf 286725)) (lf 1417379) (lf 13758931085) (lf 2056437)) (node (node (lf 11342585993) (lf 139653010145376) (lf 11342585993) (lf 11342585993)) (lf 3959840787) (lf 51682885648406) (lf 139105000128700)) (node (lf 1543675913) (lf 139101174472891) (lf 140202699579599) (lf 3178813)) (node (lf 1466531) (lf 125908377182341) (lf 15638257893) (lf 139647641436176))) (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 14966989007) (lf 16712114405)) (node (node (lf 113809185431687) (lf 17046683755) (lf 113809185431687) (lf 113809185431687)) (lf 103915996881045) (lf 15101272279) (lf 3162371)) (node (lf 51131384569877) (lf 69823350956091) (lf 123709958062240) (lf 3162443)) (node (lf 125905424130181) (lf 14027382981) (lf 1007723) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 15101206733) (lf 2089207)) (node (lf 10403094675) (lf 1531963) (lf 1126021967331868826) (lf 3260687)) (node (lf 423372451980951566) (lf 35738221944865) (lf 130307497681061) (lf 3277149)) (node (lf 15503532199) (lf 1044953874094915720) (lf 139104127590605) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 16913170556) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 14295916691) (lf 17114816731)) (node (lf 99516339626117) (lf 68723839311931) (lf 6510338135) (lf 3162411)) (node (lf 6509830161) (lf 680003) (lf 495453140528185382) (lf 3219847)) (node (lf 468400752277356552) (lf 1925327) (lf 9372022478413690945710) (lf 98967321215016)))) (node (node (node (node (lf 548883) (lf 125356405981236) (lf 548883) (lf 548883)) (lf 1532079) (lf 5436465223) (lf 2056439)) (node (node (lf 86321394720901) (lf 136354743648356) (lf 86321394720901) (lf 86321394720901)) (lf 1532083) (lf 122609976631495) (lf 2089087)) (node (lf 2147663892) (lf 139101174472885) (lf 1144037465621446862) (lf 3277119)) (node (lf 55528357437477) (lf 56630687883271) (lf 16712016103) (lf 98966515908636))) (node (node (node (lf 1409392645) (lf 136352327729216) (lf 1409392645) (lf 1409392645)) (lf 15906349229) (lf 16040714439) (lf 16980549845)) (node (node (lf 2951623176328392572936) (lf 139654889193596) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1368215) (lf 136904298930389) (lf 3252619)) (node (lf 846764701413228692) (lf 8523341883) (lf 1859683) (lf 3293515)) (node (lf 6641602578041397330052) (lf 14564335815) (lf 2056427) (lf 12080021539))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (lf 16040452263) (lf 123709085556881) (lf 2039929)) (node (lf 14161240211) (lf 4228341811) (lf 68725987057741) (lf 3277077)) (node (lf 6509830173) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3178861)) (node (lf 127005338427527) (lf 630851) (lf 69826438291535) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 12953460911) (lf 8043744303020015894674) (lf 2072701)) (node (lf 810733704834072708) (lf 68723839311925) (lf 69825364451415) (lf 3309867)) (node (lf 123705863938193) (lf 1728707) (lf 9076870068535266394310) (lf 92368640737296)) (node (lf 11342749833) (lf 1679437) (lf 1071986469257216176) (lf 14228455464)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 6375989319) (lf 2056419)) (node (node (lf 112710479093893) (lf 15772467302) (lf 112710479093893) (lf 112710479093893)) (lf 32988906012708) (lf 8191327264458147414166) (lf 69826371108926)) (node (lf 1269787) (lf 103915996946589) (lf 53332690051105) (lf 3227973)) (node (lf 55528894341157) (lf 15503843527) (lf 15638241449) (lf 14228357148))) (node (node (node (lf 9463472261) (lf 1736899) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 1712209) (lf 16443416757)) (node (lf 7674638256168252833928) (lf 1482921) (lf 6376104027) (lf 3326211)) (node (lf 4228128791) (lf 140200686117051) (lf 1876069) (lf 3244369)) (node (lf 8412526040113556504708) (lf 15637995657) (lf 13429720636300764741676) (lf 548899))) (node (node (node (lf 1543626759) (lf 17047249022) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 1712273) (lf 8523849851)) (node (lf 3556941843) (lf 12685107379) (lf 12839366271999406604316) (lf 3178789)) (node (lf 4362346513) (lf 12953575585) (lf 9003074085041038983332) (lf 3162479)) (node (lf 26940786663461) (lf 876635) (lf 17114718439) (lf 1335403))) (node (node (node (lf 1140924421) (lf 138552827412566) (lf 1140924421) (lf 1140924421)) (lf 12953460909) (lf 972894631594852500) (lf 68726792364093)) (node (lf 188423) (lf 33538661785629) (lf 6376054863) (lf 3244337)) (node (lf 123158188531856) (lf 14295867589) (lf 9076870067985174806694) (lf 14228258832)) (node (lf 483373) (lf 6241755205) (lf 1007715) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 6375989263) (lf 1859763)) (node (node (lf 918828892453707908) (lf 16643981419) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058213) (lf 9076798001593970114710) (lf 1148555360443547838)) (node (lf 119859250954395) (lf 7084401006900703232156) (lf 53332488618016) (lf 3211591)) (node (lf 88255274414894044026257412) (lf 15503777927) (lf 1908905) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 15101206735) (lf 16712130775)) (node (lf 3422724115) (lf 2039977) (lf 14967070931) (lf 3260685)) (node (lf 279240770828025870) (lf 17114325179) (lf 486445941139456036) (lf 3195219)) (node (lf 10846892702916925472774) (lf 15638143185) (lf 15906676909) (lf 1736739))) (node (node (node (lf 9597689991) (lf 15436775526) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 5839151123) (lf 8523833403)) (node (lf 10182836931262867980292) (lf 9224227824150620029082) (lf 69825498701915) (lf 3211559)) (node (lf 4362346525) (lf 869299194305052832) (lf 495453140528414790) (lf 3309935)) (node (lf 216195324652584968) (lf 1794253) (lf 17114718383) (lf 16912449571))) (node (node (node (lf 9731907719) (lf 15033262176) (lf 9731907719) (lf 9731907719)) (lf 12953460881) (lf 1098997070629994644) (lf 68726725247036)) (node (lf 14429642899) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3195187)) (node (lf 417827) (lf 14295801989) (lf 66527500754985) (lf 126453501706256)) (node (lf 483363) (lf 14027432133) (lf 811059) (lf 138549740404776))))) (node (node (node (node (node (lf 155655) (lf 14228553780) (lf 155655) (lf 155655)) (lf 1532077) (lf 15906480269) (lf 2007267)) (node (node (lf 756683911430455428) (lf 126459138850916) (lf 756683911430455428) (lf 756683911430455428)) (lf 11289668610479358230546) (lf 47834259308566) (lf 139105000063164)) (node (lf 2214764553) (lf 103916399665309) (lf 1008928926708973774) (lf 3277117)) (node (lf 1859747) (lf 8412670172895966150788) (lf 16712016103) (lf 10469269532))) (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 16040730831) (lf 16712114389)) (node (node (lf 113259362508934) (lf 17047576702) (lf 113259362508934) (lf 113259362508934)) (lf 9002857884217955877012) (lf 136904298930391) (lf 3187075)) (node (lf 103914654638235) (lf 4362592303) (lf 123709957996704) (lf 3195211)) (node (lf 125906229502117) (lf 14564253893) (lf 1941739) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 1712333) (lf 16577781975)) (node (lf 12013707411) (lf 4228358203) (lf 68725987057755) (lf 3293455)) (node (lf 1318945) (lf 292768064666468384) (lf 128108474179749) (lf 3293533)) (node (lf 127004935774343) (lf 1044953874766020744) (lf 139104127590573) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 17047388286) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 14698602707) (lf 17114816699)) (node (lf 117108525670533) (lf 68723570860085) (lf 69825498701903) (lf 3195179)) (node (lf 6510092321) (lf 811075) (lf 128108608413863) (lf 85771570872336)) (node (lf 11342766245) (lf 1794243) (lf 16040960209) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 6376005711) (lf 2023651)) (node (node (lf 112709673787525) (lf 138553766936676) (lf 112709673787525) (lf 112709673787525)) (lf 1466515) (lf 135804653068487) (lf 69827176546398)) (node (lf 1476558856) (lf 106115557073053) (lf 1144036915530088654) (lf 3350935)) (node (lf 29139809902597) (lf 12027664488512300269574) (lf 15638257833) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 16040845519) (lf 16980549813)) (node (lf 6493974569610265067656) (lf 12819161239) (lf 16711885013) (lf 3260675)) (node (lf 846763051944411276) (lf 8523341871) (lf 6913040483) (lf 3342667)) (node (lf 8412526040113757855906) (lf 15638077639) (lf 1941613) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 14027432081) (lf 16712114393)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 53332555702301) (lf 3293461)) (node (lf 270353) (lf 35738289045536) (lf 8707908163813707907236) (lf 3195245)) (node (lf 15503515783) (lf 876621) (lf 69826438291503) (lf 15436374118))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 119311307530389) (lf 68727732019293)) (node (lf 1237015) (lf 35738221912093) (lf 6376087639) (lf 3326251)) (node (lf 123708011454621) (lf 1859779) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 15637749925) (lf 5436448837) (lf 130857723101360) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 7449731143) (lf 2056403)) (node (node (lf 112711552835717) (lf 136354877866086) (lf 112711552835717) (lf 112711552835717)) (lf 32988906012692) (lf 9076798002144061571222) (lf 140203773386943)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 53332622934096) (lf 3293509)) (node (lf 55528894275589) (lf 13893165191) (lf 16712016101) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 53331750412305) (lf 9298276040562678857908)) (node (lf 1204243) (lf 2039989) (lf 6241869907) (lf 3350935)) (node (lf 6375612439) (lf 12953575599) (lf 59930162520101) (lf 3293521)) (node (lf 1368103) (lf 14564335813) (lf 13429788191944845393964) (lf 1597475))) (node (node (node (lf 2617434119) (lf 14363033686) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 15101206673) (lf 8389615707)) (node (lf 1946329093) (lf 12685107355) (lf 12839492372788972978204) (lf 3195173)) (node (lf 6509830161) (lf 12953559217) (lf 1892455) (lf 3211631)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 16040911055) (lf 1925283))) (node (node (node (lf 2751537157) (lf 139652339056726) (lf 2751537157) (lf 2751537157)) (lf 11879686289) (lf 1098997070630109332) (lf 68727664902236)) (node (lf 712727) (lf 68723570810925) (lf 8523604055) (lf 3260721)) (node (lf 1335331) (lf 15369609413) (lf 1908841) (lf 117657408552976)) (node (lf 385059) (lf 7315497029) (lf 1007699) (lf 11275165736)))) (node (node (node (node (lf 1335443) (lf 14228652096) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 7449731087) (lf 1728691)) (node (node (lf 1140973575) (lf 16644923512) (lf 1140973575) (lf 1140973575)) (lf 12685058197) (lf 123709622509781) (lf 1148555359906676926)) (node (lf 119859250946194) (lf 9298010295745849426076) (lf 123710025113761) (lf 3227975)) (node (lf 95119098552453) (lf 127008023109831) (lf 893035) (lf 10469859356))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 1712335) (lf 2040055)) (node (lf 5570207763) (lf 12953493673) (lf 16846151899) (lf 3326221)) (node (lf 423355958903881742) (lf 17114325167) (lf 468429893160960036) (lf 3277139)) (node (lf 10847144907794593103878) (lf 1044953874766020804) (lf 16980484301) (lf 1736867))) (node (node (node (lf 10134560903) (lf 1736811) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 12470404365078690807826) (lf 17114833147)) (node (lf 99516339626131) (lf 1548349) (lf 6510338139) (lf 3227943)) (node (lf 6509830173) (lf 1597507) (lf 495453140528414758) (lf 3342703)) (node (lf 468400752277372964) (lf 1925325) (lf 16040714415) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 15772418144) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 1761367) (lf 139105067180221)) (node (lf 14429642887) (lf 95509714830349899919622172) (lf 140202833862871) (lf 3227955)) (node (lf 811043) (lf 15369543813) (lf 66527500738601) (lf 15771762704)) (node (lf 876603) (lf 15906513101) (lf 679987) (lf 139649252048936))))) (node (node (node (node (node (lf 286727) (lf 117659824472116) (lf 286727) (lf 286727)) (lf 1925293) (lf 1062963875027648652) (lf 2007251)) (node (node (lf 42333143965709) (lf 15301697636) (lf 42333143965709) (lf 42333143965709)) (lf 1482931) (lf 51682885550102) (lf 1139548161054703804)) (node (lf 17593662603272) (lf 139100906021045) (lf 1144037465621479638) (lf 3309885)) (node (lf 1351717) (lf 1630279) (lf 1908967) (lf 10940022812))) (node (node (node (lf 2483101701) (lf 12885778496) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 14027448463) (lf 16712114357)) (node (node (lf 113261375774854) (lf 138555109113976) (lf 113261375774854) (lf 113261375774854)) (lf 1564839) (lf 16711885015) (lf 3195139)) (node (lf 103914654638229) (lf 69823350956079) (lf 1013431976446263456) (lf 3244363)) (node (lf 125905692565637) (lf 15637995717) (lf 1958123) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 14027432081) (lf 2023655)) (node (lf 14161191059) (lf 4094124059) (lf 53332555816989) (lf 3178773)) (node (lf 270365) (lf 35738289143856) (lf 130307497435301) (lf 3342685)) (node (lf 11745419399) (lf 1044953874766004360) (lf 9298226494919463764140) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 14430134419) (lf 16846119099)) (node (lf 117110136348821) (lf 35738221977645) (lf 6510338127) (lf 3244331)) (node (lf 53330676293649) (lf 1614019) (lf 127008828350631) (lf 9663963152)) (node (lf 11342766217) (lf 1925339) (lf 130857723298000) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 7449747535) (lf 2023635)) (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 122609976533143) (lf 69827176546366)) (node (lf 2147663880) (lf 139101174472877) (lf 1843297) (lf 3178821)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 16712016101) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 16040714383) (lf 16443547861)) (node (lf 7674638247921714299016) (lf 1107989973884518550) (lf 16711950553) (lf 3285391)) (node (lf 846764701413179532) (lf 11732696719620923932718) (lf 15504023779) (lf 3178833)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 68726792429645) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 1843409) (lf 1121531563521933528)) (node (lf 1220629) (lf 4501284810151336230938) (lf 68725987057693) (lf 3277083)) (node (lf 532513) (lf 35738154827808) (lf 9003056068993060733092) (lf 3309933)) (node (lf 8486285992611741450374) (lf 745551) (lf 13503516619794991923246) (lf 876579))) (node (node (node (lf 1140924423) (lf 15772336214) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 134704470204565) (lf 68727732019261)) (node (lf 188435) (lf 68723839311917) (lf 8523604059) (lf 3178801)) (node (lf 123708011454609) (lf 1613893) (lf 9076843046387410583718) (lf 105562780467216)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 130857454665904) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 5302181903) (lf 2056371)) (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 29140413874196) (lf 9076770979996205891734) (lf 1148555360443678942)) (node (lf 120407060603027) (lf 139100905971869) (lf 53332622934048) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 15503909063) (lf 15638241449) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 3288719375) (lf 53331750395921) (lf 17114800375)) (node (lf 1543675923) (lf 1581225) (lf 8255152219) (lf 3178761)) (node (lf 6375858209) (lf 17114341567) (lf 59930162274341) (lf 3342673)) (node (lf 56628003282983) (lf 15638143173) (lf 16980484325) (lf 1335363))) (node (node (node (lf 4764917767) (lf 15034122336) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 1728595) (lf 8389615675)) (node (lf 3557007381) (lf 12550824091) (lf 1826911) (lf 3227941)) (node (lf 6510092321) (lf 106115557105825) (lf 56631493189671) (lf 3244399)) (node (lf 26940786663433) (lf 1695949) (lf 16040911023) (lf 16643981347))) (node (node (node (lf 2751602697) (lf 125359358771296) (lf 2751602697) (lf 2751602697)) (lf 12953460905) (lf 9002984002601856041108) (lf 68727664902204)) (node (lf 5838659591) (lf 68723570810909) (lf 123710025195735) (lf 3309873)) (node (lf 303139) (lf 13758931077) (lf 66527500755045) (lf 123154966773776)) (node (lf 483375) (lf 7315628109) (lf 1007667) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 4058707078566841466894) (lf 9224480056518695862450)) (node (node (lf 5301739535) (lf 16912449643) (lf 5301739535) (lf 5301739535)) (lf 12148056213) (lf 14564384981) (lf 1148553160883421374)) (node (lf 1286173) (lf 1564735) (lf 123709958062288) (lf 3293511)) (node (lf 125905692598437) (lf 127008023044231) (lf 909419) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 15101206735) (lf 17114783975)) (node (lf 5570224147) (lf 16711688361) (lf 14967070875) (lf 3162383)) (node (lf 423372451980984342) (lf 1581121) (lf 486444291670442020) (lf 3178845)) (node (lf 11745435815) (lf 972891882010476680) (lf 16980484269) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 1925332) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 14430150867) (lf 16980599003)) (node (lf 117108525670547) (lf 35738222026805) (lf 53332690001999) (lf 3309863)) (node (lf 53330676293661) (lf 565315) (lf 4058752127208773959718) (lf 3252619)) (node (lf 468396903785332744) (lf 1695939) (lf 140203773452495) (lf 17046683683))) (node (node (node (lf 9731907717) (lf 136354475212896) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 52232641372183) (lf 139105000128748)) (node (lf 117657878806662) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3277107)) (node (lf 1351843) (lf 125908377247941) (lf 15638257893) (lf 136349106503696)) (node (lf 10994736881380318609442) (lf 14027432077) (lf 67076786634802) (lf 105565196386356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x83a456c6530d21 0x1a42199c3330672 0x100c04c48af8bea 0x1a2430186849163) (w 0x1a2627184868d0b 0x22ce32085030921 0x4b245ac4cb0a2d 0x18142a944038806)) (q (w 0x186c2b6454d8a9a 0x28c05745538c22 0x1a5a04dc3e90136 0x472051c60f0c2a) (w 0xb56094812f05aa 0x11ca45bc5fd0905 0x11d2239c47b0c0e 0x197433f447b8c2a))) (q (q (w 0x190424a48b98c56 0x22f632986789177 0x124e249860f0931 0x11da24cc4fb0722) (w 0x230607488bf86f6 0x1a22461c0d70529 0x16dc42c468981ea 0x18b445348c590c6)) (q (w 0x182c33f48c78c4e 0x232e296855a9193 0x204c466c4ad1009 0x2346256881c919f) (w 0x197434148d39056 0x235e2db88b891ab 0x2074416882f1046 0x1fec46b87f091b3)))) (q (q (q (w 0x1c9246bc7eb0ffa 0x18b446a48db8ec6 0x193a46fc30b11bb 0xe5c24b48e18c4a) (w 0x23962fa868c91c7 0xdcc23848e78902 0x23ae32e868091d3 0x1b0a476c3990925)) (q (w 0x13f447646af8d5e 0x23b62bb88768d87 0x2052477c37308e5 0x1a12478c6270c42) (w 0x18ac43048f38b6e 0x18ac46248f58c42 0x201247bc6830d0a 0x1caa47cc62d0c56))) (q (q (w 0x7fc1ea86eb0e92 0x105c20e88e691f7 0x10761cc8020882f 0x1a0a473c62b0d05) (w 0x1a0a47ec62d0616 0x1ad437648ff85ba 0x181c24b46ed83fe 0x240e2fd853c9203)) (q (w 0x241618b862d0d05 0xcec19e85bf041d 0x2426330820e920f 0x11d2485c31f0699) (w 0x212c010490d8c56 0x16f4342484b8fb2 0xdcc06f8472921f 0x244e27085189223))))) (q (q (q (q (w 0x15c248ac4bf0a11 0x24660e189178c8e 0x107248dc33b041d 0x16b4342441d86d2) (w 0x247e32c8690923b 0x7fa490c65f0985 0x10ac2f146eb8dd6 0x11a408b84c29247)) (q (w 0x249e4578482924b 0x153a494c18f0531 0x199c30f492b86f2 0xdcc22283c6925b) (w 0x24c617b8292925f 0x1202499c5f70cf1 0x138c240493589c2 0x24e60ab8516926f))) (q (q (w 0xbac33c493b89c2 0xf5446d8754927b 0x77249fc5cf11b7 0xca41a64941830e) (w 0x22ba4a2c1571287 0x94c4a249478652 0x252e32e86969293 0x1b9c4a6c75f0d51)) (q (w 0xc54107494f801a 0xca44564307860e 0x344a6872692a3 0x16b433b494d87aa) (w 0x25563af872692a7 0x83a4abc5f30a75 0x14f24acc3090632 0x13a428c495b831e)))) (q (q (q (w 0x1ace35a86b292bb 0x187a35ac2890199 0x63c0ee495f8516 0x254626b895092c3) (w 0xd3a4b1c65f0c3d 0x194c49e496584a6 0x259e1d585ee927b 0x17a421085c107d1)) (q (w 0x179a210c3690bde 0x193c10783ab0b82 0x180c331866507d2 0x1a7c34c84290b56) (w 0x25a60c08369054e 0x25ae2f782230bcd 0x159431c81c912d1 0x12b432749698ad2))) (q (q (w 0x193a4b7c62512db 0x171a4b8c6250942 0x83a4b9c5e712d6 0xbac1a749758cca) (w 0x25e6256885492ef 0x259a468c8d10c9d 0x192c46782eb12ca 0x23440b285690aca)) (q (w 0x18e432782b9056a 0x10cc4ae48d18aca 0xae440e495d8bde 0x2574129897692cb) (w 0x219415c881d02ca 0x23443138625100a 0x23464b485690aca 0x324aec0ed021d)))))) (q (q (q (q (q (w 0x1522354c6ab0d52 0x9041ad46ab8c46 0xff42e34247848e 0x205a4b3c5e90bde) (w 0x13a428b497b856a 0x25fe03b810e92fb 0x1d724c0c4651259 0xfd433a49838dda)) (q (w 0x7060e0820e930b 0x7fa4a7c94f03fd 0xc7c35046e78dce 0x26262f98538930f) (w 0x83a393c72707a9 0x257a182c313060a 0x25ac120820f0cc2 0x152a4c5c1810bde))) (q (q (w 0x5743c6498d8b6e 0x17dc348498f82ca 0x1a94351800c9323 0x1a9607a810a8d47) (w 0x1a924c9c15d0a2d 0xcdc34c499582a2 0x26660768486932f 0xb6a4bac5ab12e9)) (q (w 0x33c085499b8516 0x267e32e8698933b 0x260a4d0c1450d49 0x1a4411f85cf0646) (w 0x115c49a49838d1a 0xeac42f88651316 0x193c2b38387095a 0x18842b282a7133e)))) (q (q (q (w 0x25e21d5c6390ad2 0x18e432783ab072e 0x153a1d5c6210aca 0x36408845678706) (w 0xeac468886292f3 0x234617589528757 0xa524c3c651130d 0x9f414a498b9266)) (q (w 0x26962fe89349347 0xd224d3c38308e5 0x13843fe49a98272 0xa3430f49ab8fda) (w 0x25bc1d549ad88c6 0x12521d5c5650c72 0xb5c30f496f88be 0x138c49c42d785b2))) (q (q (w 0x24e6130834e85b3 0x21924d7c5f50901 0x61c14c49b18c4a 0x26d6257864e9367) (w 0x18e44b488831362 0x11ca2b2c3ab0aca 0x117c23b496986de 0xbc40ad834e9363)) (q (w 0x26e61948690936f 0x17ec29d49bb89ea 0x17a24dfc297137b 0x29a4e0c5ef07fa) (w 0x6407f49c38492 0x17e42ad49c5803a 0x11441df49c7890a 0x128c22783be9393))))) (q (q (q (q (w 0x1604297856e9397 0x3c07f49cd8c72 0x13ec24849cf8022 0x474186812c93a3) (w 0x124204ac205012a 0x125a4e9c46509ee 0x192407d89d588ce 0x276607d884a93af)) (q (w 0x1a6a084c0ed0211 0x276e324833709fa 0x83a4eec6251009 0x1c424efc301061a) (w 0x278639887118ec6 0x278e2e585cd11f5 0x15b24f2c44f078d 0x110c29449e78a5e))) (q (q (w 0x10fc27d852693d3 0x27b627b852293d7 0x14f24f7c49d12dd 0x16dc34049f186de) (w 0x27d6030856e93e7 0x1a5a4fbc6130d31 0x113c2f749f98ba6 0x1acc00649fb8b22)) (q (w 0x27f631f856c8d67 0x15ba4ffc4fd0925 0x2806297857f0c8a 0x280e3018601132d) (w 0x157248dc33d1235 0x13f445d4a058a5a 0x28262db8550940f 0x1582505c4550165)))) (q (q (q (w 0x194c4dd4a0d8a5a 0x28464ba8698941f 0x284e2dc83750a91 0xc0e1878303041d) (w 0xc76100820b0639 0x1a3a50ac52f0ad5 0x176c4ba4a178ca6 0x1a6a50cc69f0d36)) (q (w 0x25543894a1b863e 0x184c2a8495587aa 0x182c34f4a1d8cfe 0x13d4456469d8d3a) (w 0xf411381ae8d3f 0xfe01f88b0943f 0x287a032c0651385 0x16ac33448b182fe))) (q (q (w 0x178e2d385e28cd3 0x14c21d0c3690741 0xdac235453186da 0xe161b3838488d7) (w 0x73a24cc4a30931 0x16942e341cf8302 0x6be0bf81ae8b8f 0x6c20d5c17f0355)) (q (w 0x5fc0d941b182fe 0x6b60bf81ac8367 0x25c2491c5a71245 0x16742da49718c76) (w 0x16ce2ce85b28b6b 0x6f20ddc1790375 0x5ec14241bd82f2 0x11761b1845c850b))))))) (q (q (q (q (q (q (w 0xe3a1c6c3610719 0x5dc0cb438f86c2 0x17462cf85d0832f 0x173a1b8c35f06e1) (w 0x5dc0cc45cf8b3e 0x66e0bb819a8333 0x24aa361c4a30d85 0x18bc2b3492b8c5e)) (q (w 0x270e3148a1c8acf 0x108247bc66b11ed 0x13c420b4421840e 0x264e2678992882f) (w 0x278a04ac3db0129 0x189c4ee49e38b3e 0x26e00d809a8c4f 0x32358c6b10019))) (q (q (w 0x1ab400646a78d4e 0x1ab637181fe801b 0x7fa371c6e503fd 0x1bf414241ff8dd2) (w 0x1ba637f82848dcb 0xa1237dc6fb0509 0x1be414246fd8e02 0x1be639183d4850b)) (q (w 0xf5237fc72507a9 0x1cac1ea47018e52 0xf5639683d48e47 0x1172392c73d08b9) (w 0x1ce422e47298e76 0x1afe3b086be88bb 0x1c6236cc7610db1 0x1d843a947198ec2)))) (q (q (q (w 0x1ab63b086ac8e57 0x1be2142c7610509 0x1d8422e46f98ec2 0x1b263b186c888bb) (w 0x1d3236ac7630da9 0x1d8c353472d8ec6 0x1b8e3b186e28d4f 0x1bfa37dc7630df5)) (q (w 0x1d8c39446ff8ec6 0x1ae63af86b88e53 0x1b7236bc75f0dad 0x1d7c38946dd8ebe) (w 0x1c763af871c8e27 0x1aea372c75f0dc9 0x1d6437a46bb8eb2 0x363ac800c8deb))) (q (q (w 0x1c020ffc75903fd 0x1d2436247018eb2 0x1b363a486cc8d8b 0x1c52368c7490da1) (w 0x1d2438f47158e92 0x1cd63a487348e3f 0x1ac239cc7490e89 0x1d2439146b18e92)) (q (w 0x1b8638686e08e47 0x8235ec70d0d79 0xdac01043df87be 0xd9e1b3802086d7) (w 0x82386c7b50041 0xd74010473b908e 0xda61b4802086bb 0x821b6c36d0041))))) (q (q (q (q (w 0xf9401043d987b2 0x1cf63f4802087cb 0x823a2c83f0041 0x206c01047499066) (w 0x1d4e42780208e9b 0x823acc8530041 0x210c010475f906e 0x1d8e41d80208ec3)) (q (w 0x823dac8030041 0x1e4401047718ee2 0x7e00f83e88043 0xfa23c8c7b907d1) (w 0x6c1f44015802a 0xfa63ea87908037 0x1c32298c1850a61 0x1f4c39d470d82ea))) (q (q (w 0xd763db835c8e77 0x1cf21b6c18506d9 0x1f243a2473d8f52 0x1d263de87488e8b) (w 0x1d4a3a6c7b10e99 0x1f843ac47538fba 0x1d7e3e0875e8eb3 0x1d8a3b0c7cd0ec1)) (q (w 0x1eb43da47638f8a 0x1da63b487708f23 0x252010c7870041 0x3c04d40958022) (w 0x1dc60c789be8137 0xa4a3dac18f0a81 0xdaa3dcc18f1206 0x11d4239846306f6)))) (q (q (q (w 0xbac3d147d58c56 0x9fc4a747e985d2 0xa540c688038502 0xde41e3481b8532) (w 0x212a419c44f0b22 0x227400a801b003e 0x20ee323856e906f 0x20fe2dc84490bcd)) (q (w 0x210e27c84ff0035 0xd22423c22b0d05 0xba41a7484f8652 0x240e174884e90a7) (w 0x167410b83f511f5 0x17a24dfc53b0a7a 0x1c8a4eec5890ba6 0x1e2a279c4f309da))) (q (q (w 0x147a50ec2eb05e2 0x288627f8a1f887e 0x15b2511c36f0a71 0x11e2512c5d30386) (w 0x1c3c1b84a2786de 0x28ae37c81911453 0x28b629d85f30ce9 0x1a1434182231211)) (q (w 0x6dc0dc894e8447 0x253e32e869a9213 0x1d2248fc4db123d 0x185424b40dd81ba) (w 0x28c606a8110945f 0x1a5a519c4dd0a2d 0x77251ac5c909ae 0x145a51bc17902ee)))))) (q (q (q (q (q (w 0x19044a74a3989b6 0x14e42d688ea9477 0xd7c1b2883d10a2 0x28fe077810a947b) (w 0xa92520c501106d 0x290e14380cf030e 0x1c12522c6610d05 0x1b2a382c2ff03fe)) (q (w 0x131c51c4a47801a 0xe6407083669473 0x14ec0c883709493 0x127c23a4a4b8a72) (w 0x1d32527c0e7149b 0x39c23a4a5181d2 0x22ce1c888b294a7 0x1d3252ac0d10d61))) (q (q (w 0x295e00a801b003e 0x229400a801b0eb1 0x22c03f80b294b3 0x2976195869094b7) (w 0x297e03880f3021d 0x5dc0be853b0f8d 0x298e1cb879a94c3 0x227a532c0fd0eb1)) (q (w 0x299e2ce85a30cee 0x19d217dc70305f5 0x293c3c64a698b46 0xdc2527c45f0c66) (w 0x78c2a08a6b80ea 0x29be32b867894db 0x2932460c6331181 0x18cc0738a7188be)))) (q (q (q (w 0x276607e89d894e7 0x29d611a82390d1d 0x29de11a82390d25 0x28ea4a6c0f31299) (w 0x29e647585bf0666 0xa9253dc0cf0221 0x1540ef4a7d850e 0x1bc253fc071021e)) (q (w 0x2a0613285b50e5a 0x16d2541c21707e2 0x77a542c6f90e96 0x16745424a8780ea) (w 0x1a32544c217150b 0x1ab43774a8b8b9e 0xbc2a04a8d84ca 0x10e437c872e951f))) (q (q (w 0x1bfc1b28a4a9523 0x2a4e21c87310e22 0x2a5632283970921 0x1c5a54bc2170b69) (w 0xd7c01783710d66 0x2a6e2d08a4a9533 0x1c443968a971526 0x125254ec4390e62)) (q (w 0x2a7254fc45f093e 0x207254ec40d09ba 0xa9454f82dd1352 0x192414380cf01da) (w 0x61c0ec8111021e 0x2a741f683f10a82 0x4424d4c62d09ae 0x190454f4a9d805e))))) (q (q (q (q (w 0x207441780ed1543 0x26a403b8261021e 0x135c28d82b109d2 0x14ea4d4c1510a2e) (w 0x174c2984aa38b42 0x19044a582870c3e 0x20a4417845f0cba 0x1b9a552c62d103a)) (q (w 0x1a3a553c2cb0dca 0x17ec2b04aa98b9e 0x3f407d87529557 0x127c54f88c1155b) (w 0x135c455864108be 0x145c4d4886309d2 0x167453449a982a2 0x5e40bb81de94d3))) (q (q (w 0x2ac610a867a955f 0x1cd421c4ab38b62 0x2ade1718a6e956b 0x1cd433a85af0871) (w 0x99454686f70cae 0x146c2068ab314d2 0x16b42e985ec8e6b 0x21442af85391082)) (q (w 0x157e1b0835f06ca 0x103453484dd1521 0x157e28d84330abe 0x16bc1f689890ce9) (w 0x8e4119855e9573 0x146c55c82530e6a 0x1c5437b455f82a2 0x7d429e826506e2)))) (q (q (q (w 0x157c001817702fa 0x54428d8ab91566 0x29a455a86ea8abf 0x2adc28d8ab9081a) (w 0x27864f084388e6b 0x5dc0be853d06e2 0x157c12a87350006 0x146c55c840d1566)) (q (w 0x14d42ff455f82a2 0x291e52380da9567 0x98440e8aa1105d 0x1dc08780ed0562) (w 0x135c0a884e90abe 0x54428b455f9352 0x15822afc55f1353 0x8cc5024aa180ae))) (q (q (w 0x14b429d4ab58472 0x18b41858a789577 0x1f443ed87df0f5e 0x10642ad4a7982ea) (w 0x1d454e4abd8826 0x43c05b86b2953b 0x2afe0ec81910222 0x2a82552caa51059)) (q (w 0xfb41b84aa180aa 0x7d45418a609583 0x2b162e985ee9587 0x502563c52d0a71) (w 0x6445474ac9822a 0x1a8c55f8a86951f 0xa92543c74b0ea2 0x1ec4414862d060e)))))))) (q (q (q (q (q (q (q (w 0x2afe14382b1105a 0x2064316830b1479 0xac44134a3d909a 0x2b3637882649597) (w 0xcbc0a184110141 0x1b04379826503e6 0x7cc19746c18e12 0x1abc377870b04ca)) (q (w 0x4f420880a10d7e 0x1b0435480b9027e 0x297c087810b00ea 0x176c19e899e865f) (w 0x2afc158882d105e 0x20bc48388ea8d5f 0xa6c150882d1052 0x5fc14382af0562))) (q (q (w 0x7cc1fb8a848543 0x150235fc9bf0a76 0x1352360c3f307ee 0x1aa43a1870981a2) (w 0x1172385c7270e02 0x2a02483c4b5017a 0x14b42e74a81842e 0x1a34553840f0bfe)) (q (w 0x2dc39589070d22 0x43c08886ef0cb6 0x7645658265151a 0x2afe53b828f0426) (w 0x173c3aa87111581 0x17cc54e868d081e 0x2afc55d853b0a82 0x146453b8a831586)))) (q (q (q (w 0x18b4538881c9507 0x44406782b1105a 0x13a40a88a8300ee 0x4840444a838abe) (w 0xa9430b86828243 0x2b0e1fb8a88957f 0x1bfc19187551551 0x2aec2f985a111f6)) (q (w 0x1d42554c6c10a76 0x167454b8acb8dda 0x168c2cf868c959f 0x2b4e26380da95a3) (w 0x103c52585f30d19 0x1b2c38b8ad311f6 0xc8c56781ff0dda 0x2dc53e82dd0692))) (q (q (w 0x6440878111019e 0xa3c0c3817703b2 0x14641f7825b04aa 0x247a56acad102ca) (w 0x2b5e5678ac30646 0x14ec55d85f31305 0x14ea4c1cad115ae 0x1a3419185f3159e)) (q (w 0xfbc4c1840f0d26 0x1d3c38a83709307 0x5f4530853d152e 0xfbc56a89830006) (w 0x157c31684e90a32 0x2a0c12d825502ca 0x173c2968a4a95af 0x1c4c191865b0d1e))))) (q (q (q (q (w 0x1bfc39388fb0eaa 0x218c3198a709497 0x2aa40ec8111019e 0x59425984e51586) (w 0x2b663ed825b04aa 0x2b6e191865b0d21 0x2b5456ec63310c5 0x1f6c56c85191306)) (q (w 0x9540b2855f15ae 0x2b6a56bca8304b6 0xf2c29c8acf09d2 0x2b5c3d9835f06ca) (w 0x2a0e541825504b6 0x106c35e81210155 0x2a5c5448a810ea2 0x228a090c4b307ee))) (q (q (w 0x1af644f882711be 0x133456bc0f3148d 0x139c4a64ad9816e 0x43c08880b715b2) (w 0x1af414781d90322 0x253256fc4b30a26 0x2dc2598ac3151e 0x2a0401580aa95c3)) (q (w 0x2a642a082170242 0x44405b8ae10836 0x1aca090c6c1021e 0x12cc1ea870b147e) (w 0x2b8e03a84e70837 0x29fc28886bd0242 0x48656f86c10a26 0x4841198ae303bd)))) (q (q (q (w 0x1af456f8a7f0d82 0x135c53c8a3d0a26 0x28f6527881c8243 0x18b432e829d0d05) (w 0x1abc158882d105e 0x8dc0a146af8c92 0x18b455f4143846a 0x29e60c386ae949f)) (q (w 0x131c51ec2b11479 0x2b7e2668a3c957f 0x1d40388abf0e16 0x1352571c10f0216) (w 0xdc406887130e82 0x2a042a047419532 0xf241e787410286 0x2b8c03a807100ee))) (q (q (w 0x50e35e810f0216 0x1acc55f8adf07a9 0x3bc35e81df00ea 0x114c05746bd94be) (w 0x1b403b82b10ede 0x1af4204806503be 0x1abc15081b504a6 0x1abc45880ed0c92)) (q (w 0x48453c81d10286 0x1962af8a8302a2 0x1f6c3ef88df0f5d 0x206446f88508243) (w 0x2a0c0908065109a 0x14e452f8a9880cb 0x2dc5708ac30b42 0x486259810f0222)))))) (q (q (q (q (q (w 0x174c2c383970ad5 0xa862968aa08287 0x7642af84e70241 0x1bfa090c06502ca) (w 0x1cb45698a971536 0x10e439886c90e22 0x1af622f84788d5f 0x644130828f0d5d)) (q (w 0x7640878111016e 0xb1c0a046af82ca 0x1aa437383210692 0xf4420882c794be) (w 0x157c09085190d5e 0x2dc0c8825b04aa 0x5940ec810f0222 0x43c0888ad900ca))) (q (q (w 0x157c14781d90322 0x1afa090c06502ca 0x1b04259841b0b42 0xdc454b85408837) (w 0x10e439887110e5a 0x29fc20d85190d5f 0x1afe08780750d82 0x1d3c54387390e11)) (q (w 0xf3c3a08541152e 0x42c03a81d70d7e 0x1afe3608a7f021e 0x106c28c86c10d5d) (w 0x1abe22983c08837 0x1044364c0ef058d 0x106c1e884e70a32 0x95435f8a7f04b6)))) (q (q (q (w 0x6f220dc16504c2 0x2a5c296874b0db2 0x2a740ef85410a7a 0x29fc360841b00ea) (w 0x9540b2855f0242 0x16b433f406580ca 0x2984090c62d0cba 0x14e220dc7db0fbe)) (q (w 0xd9442688510242 0x2a0c20d806506be 0x241c05f810c80cb 0x19dc29a85ff08ba) (w 0x1bbc54682cb058a 0x144c13288ad15a2 0x194c53a84c502c6 0x10d454540bf8426))) (q (q (w 0x22413280ab0a22 0x1b2c39586bb0dea 0x36c02982a10d8e 0x43c08880b7148e) (w 0x84c0ec8191017e 0x194c53a84cf0996 0x139419588ac80a7 0x6f436d86ff0dc6)) (q (w 0x14f42ce82170a5a 0x2dc5238a9d151e 0x29d40ef810f0222 0x1502044ca7f0ca6) (w 0x1c3c13283710b62 0x103c34640bf8dde 0x2a8a090c4e50a32 0x85433b441b8b3a))))) (q (q (q (q (w 0x1dc04445118b62 0x48437c86ef04ca 0xa3c029841b02a2 0x29d426784c50996) (w 0x17fa029c6530a22 0x1be40fe85a1050a 0x2dc06d86c708ba 0x7640c8810f0222)) (q (w 0xa1619183488113 0x106c55488fb0ce6 0x14c0b281210112 0x133c26284cb051e) (w 0x14e329851114ea 0x2264188a730f1d 0x18cc22f80e7144d 0x1eec3c2853d08bb))) (q (q (w 0x2aca289c17702fa 0x262433b45358cda 0x1aee2678a3c8cdb 0x2b5a182c1c90609) (w 0x5940878111016e 0xa3c0ec81910d76 0x1afe26780890a26 0x1462365c0b7148d)) (q (w 0x139c16386d98822 0xb1e0b286b307aa 0xb1a37ac04506cd 0x22426284cb01de) (w 0x29fc20d84cf0a26 0xc8437142c782ca 0x19cc0de83490db6 0x77c29e85410a5a)))) (q (q (q (w 0xb1c20d8075153a 0x59453f84cf0a26 0xb8c1908348858f 0x1464208813c8e13) (w 0x1cae38488fb09ce 0x42c03a8a470172 0x132c14782c7021e 0x133c2898089098a)) (q (w 0x96c0b28a7f0836 0x157c03286bf04aa 0x8d411b8ac8858f 0xf5405f84e703ee) (w 0x3435986a30d9e 0x3620d851301de 0x6f413286dd0de5 0x1504119852d042e))) (q (q (w 0x1d454e81df0a7a 0x27c055400d801a 0x6f436d86ff086a 0xac54e853d0a5a) (w 0x77c08880b7148e 0xa3c006807704ae 0x1462006c41b0a26 0x2fc37c84e7065e)) (q (w 0x43c03b80750836 0x8d411b813a8057 0x1d452380b90056 0x29fc006810f0216) (w 0x36289828f02a2 0xae2d889570a21 0x14c35f82c70019 0x131426780890a26))))))) (q (q (q (q (q (q (w 0x362af80650996 0x133c42c8a730f31 0x7241574053801a 0xe64070874480cb) (w 0x127c24b88c108ea 0x192404fc0ed08be 0x42c0678a4c8157 0x18b405580bf88be)) (q (w 0x7de15888228157 0x54444680ab10b1 0x2302029c00d00a6 0x3f407d8745093e) (w 0x21643248a9f08be 0x8de01681de8157 0x59428b84d70155 0x7c00d87448157))) (q (q (w 0x85c55842c7802a 0x14c05581f6865f 0x644364400d801a 0x4e428c841114da) (w 0x28dc47d86ad0e1e 0xc941a7834d058a 0xc943954053869a 0x1d40388a470172)) (q (w 0xa3c029810f0216 0xd3c177834d146e 0x1e7422e853880a7 0x19cc02985a110ba) (w 0xd3c26584c5099e 0x6f4370871680a7 0x1d40f140ab94da 0x22402941f78322)))) (q (q (q (w 0x34451f4053899e 0x1bac38186b105fe 0x2aec05542ff8d5a 0x62c10e81dd0d82) (w 0xb1451b8a5f05fe 0x2ae0fb834f069a 0xdbc17fc49f08e1 0x217429c862d08be)) (q (w 0x10462ce85a1113e 0x117622f849f11c5 0x16d2288c3250699 0x22429c82ed1596) (w 0x2ac1af83650796 0xa3c02984110a22 0xd3c1a682c5146e 0x18b456e4053801a))) (q (q (w 0x11c452484968113 0x127c32488c108ea 0xf2e3d8881d08be 0x1d3440e837b0d79) (w 0x22407e80fb0562 0x144e528881c8823 0x10422afc0e90ea5 0xf2c07e80fb0a26)) (q (w 0x14c15886bb0112 0x19042e9857080a7 0x44452181e28797 0x117c07384788823) (w 0x1aee18f86908a27 0x1bd2029c15100a5 0x4e408546bf82fe 0x1bce4148a568d93))))) (q (q (q (q (w 0x1cd237ac2f1069d 0x1be42d888190a22 0x10e439784dd1526 0x10340068a3700ee) (w 0x146c55c8a690a2e 0xd3440c470380a6 0x2dc26e8139129a 0x7dc51b810f0222)) (q (w 0x2ae45348517081a 0x34381872b8a36 0xfb44f0470380a6 0x1b740de472d9582) (w 0x8ec373852d0e5f 0x28dc0ee841b0a7a 0x61c2a0821d069a 0x1dc067872d14fa))) (q (q (w 0xb7409c84110216 0x7dc1a7834d0642 0x2a9452f8089081a 0x135c28d800d09d2) (w 0x14e38180530a2e 0x4e62ce85a10a71 0x252a029c2b100a5 0x16fc47544118bb2)) (q (w 0x1c0e31683150a73 0x2fa029c15100a5 0x27e42c8633013e 0xda205fc1650c82) (w 0x2fc411472d803e 0xca444740bf80a6 0x208c0b2834d017e 0x16ca006c053001a)))) (q (q (q (w 0x173a029c7230e9e 0xac400640bf8eba 0x1cc621983c4801b 0x15ec4428645013d) (w 0x1a62006c00d0afa 0x544006409f8666 0x14ac5118478801b 0xb8c35647418c32)) (q (w 0xdc42f9870f0cee 0x1d40ec85410a76 0x29f2458c25b04aa 0x22c40ef8187060a) (w 0x16b43a0856d036a 0x21bc2c385d30bd6 0x18cc43687bf0f82 0x114c129879501ce))) (q (q (w 0xc1640f82610eea 0x1b2c54c81910a79 0x43c0888aa1016e 0x10544aa48b18a5a) (w 0x14f45068a0506e2 0x22c403a81d903ae 0xa3c182886b0a5a 0x15f443688350f7e)) (q (w 0x161c2e9856c860b 0x77443581b51163 0x29f43a081871576 0xc141a782dd0ce6) (w 0x132c262879501ce 0x18cc2be881f099e 0xd2418f899e860b 0x237418382dd0bb6)))))) (q (q (q (q (q (w 0x1f04437830510e6 0x176c1834305903e 0x1cd23a0c8dd1296 0x145c130825504b6) (w 0x250453e48df8afa 0x1e5439a80e70476 0x1bd416e82ef00ee 0x237c1a7834d0e56)) (q (w 0x145c26b874110e6 0x1f044378643060a 0x18cc2be881f0f7e 0xa161718284860b) (w 0x1bd612a825b0dd5 0xd34177832711f5 0x1c8c14286f5069e 0x194c26584c50242))) (q (q (w 0x146456a89828e57 0x1cd612d82550afa 0x9542be8a891495 0xc5c53e48df84b6) (w 0x1b043ca818701ce 0x237a483c633099a 0x1cac39a84b309ca 0xd3419380aa8e6b)) (q (w 0x1cac43989070e6a 0x21b441a87bf051e 0x2ae319857d103e 0x15b2395c3270699) (w 0x25f239ac5d70392 0x21a418288750156 0x360068855001a 0x7c00a801b0ebd)))) (q (q (q (w 0x190c34c40ab90de 0x544158800c860b 0x126c30c856a801b 0x237e2c383970ba6) (w 0xab4483c6130d41 0x174c1e588df0ad6 0x1252156c3970c8a 0x125a46fc64913b2)) (q (w 0x2506324839901fa 0x212c4a6c0e108e9 0x117c46086331282 0x11141b983be92ab) (w 0x125c280805d106e 0x117c32088b30922 0x117c24d497d8732 0x262617083489307))) (q (q (w 0x25524f0cadb11f5 0xca43494955893e 0x21c44aa88609447 0xccc50c400d801a) (w 0x9ac1998a1092ab 0xe742b94a1184e6 0xab62c382ac947b 0x270251fc5af0ce9)) (q (w 0x174c50885870ba6 0x127c22f8a949487 0x292e2e4868c9493 0x161c528c3970789) (w 0x297e330868094af 0x22aa006c2b50019 0x6c35f4a6d89d2 0x139426d872694f3))))) (q (q (q (q (w 0x17541c9857094fb 0x229400f8a5894ff 0x117c250847494b3 0x10de21b851a9503) (w 0x83a541c4cf0a2d 0x2292543c27304d6 0x2a262d385ab0d2e 0x2a2e24d86190add)) (q (w 0x2a3e07380e90041 0x1cb2549c27b0ef9 0xda2396c3910732 0x117c4604a9581c2) (w 0x2a3e0708a8e952f 0xef2298c5a90a61 0xef254dc3c50072 0x38423b4a9d870a))) (q (q (w 0xddc22383be9547 0x3f4249444780fe 0x194c3464aa58732 0x2ac62ec89729553) (w 0x22e2559c5db0d31 0x18dc3274abf8b7a 0x2b0e12c85109583 0xd32564c2ef069d)) (q (w 0x2e408a4acb956a 0x2af655e851895a7 0x2b56207840b0ab5 0x17445024abd957a) (w 0xe5c0e183ca95af 0x97c1a743cb8b36 0x2b76280849095b3 0x28920a1c6410285)))) (q (q (q (w 0x15942b64a258b12 0x159631b868b0ad6 0x6ba56fc2eb0ced 0x18c0534ae186f2) (w 0x2b9621483a095c7 0x1a42573c643133d 0x135c2404ae989ae 0x2bb62db867e95d7)) (q (w 0x174c5084aef8c52 0x17c4fa4af18c7e 0x2bce2dc85f093eb 0x1a1257ac4e91325) (w 0x15a40e74af78b7e 0x2b822b4c06b0496 0x118423c4ae186f6 0x16ec0d2854a95f3))) (q (q (w 0x15ac1d5856c95f7 0x2bfe271851895fb 0x14bc3554b0182ae 0x117c24b4b038b02) (w 0x2b865708472960b 0x17b24e6c1cd1399 0xc4446a4b078866 0x105e20b841e9613)) (q (w 0x11c220fc45f08e1 0x2b82585c4a906f2 0x9040e74ae18952 0x2c3e22785f0961b) (w 0x2c4626284d90a2d 0xcbe177832f069d 0x149a50fc4fb143d 0x187a589c4a3089e))))))))) (q (q (q (q (q (q (q (q (w 0x10c23a4b158a5e 0x2c663128b1788e2 0x1a7258dc0d70215 0x128c28f4b1d8bb6) (w 0x11ca590c44f163f 0x2c960728b2386f6 0x15aa593c4550a49 0x15f429e4b298726)) (q (w 0x27e631f89f89657 0x2cb61b183610909 0x2cbe2ec84ff0d39 0x2caa4f9c62913e5) (w 0x2cae1b2835f031e 0x6aa598c6530bfd 0xc443424b338452 0x238e32288e2966b))) (q (q (w 0x11e259bc3110d05 0xde423b4b398a8e 0xe5c2278a9a88ef 0x2cf631586869677) (w 0x128c2de8a9b1539 0x153254ecb0f089e 0x16f433f4b3f86f2 0xd941af895a9683)) (q (w 0x125421484969687 0x18ec2508494968b 0x2d262cc8ac0968f 0x156a5a5c2610699) (w 0x16143274b4d8b92 0x53c0874b4f8c72 0x1244034849496a3 0x2d560ab834c96a7)))) (q (q (q (w 0x18ec22f84a116a5 0x188431d864e96af 0x18ec252864e96b3 0x245648a849a96b7) (w 0x15222b2c5d30ac9 0x18bc23b4b5d86f2 0x2d7e377826288ef 0x127c5b0c62b11d1)) (q (w 0x10f41e34b6388be 0x2d9e0ad834896cb 0x11ca5b4c14f0691 0x13f428f4b6b86f2) (w 0x2dbe231847496db 0x2c225b8c5b714bd 0x109434e4b098c56 0x2d4c1b44b738846))) (q (q (w 0xd941b18b3096eb 0x2cc630a867e86cb 0xfec1fe8b7788e2 0xe5c2b843fd8c56) (w 0xbac1494b798c8a 0x2df604880b296f7 0xd225bfc43d0bdd 0x138c28b4b8182be)) (q (w 0x2e160ab83489707 0xaba20fc379083d 0x119424a4b87863e 0x153c59985489713) (w 0x24da599c6070c32 0x153249bc36306c2 0x19241574b8b8b76 0x18a432e8aec971b))))) (q (q (q (q (w 0x2e3e11e85d095db 0x14225c8c62b08e1 0x19244b74b9387b6 0x2e560a4890292df) (w 0x10421a2c2610689 0x89c0d5441189fe 0x11a408b80cc972f 0x2e662dd854a822f)) (q (w 0xd8441a80f50909 0x2e6e418849f06c6 0xefa5cec2eb0691 0x10041c24b9f80fe) (w 0x2ac25d0c3bd1536 0x1d22558c3d7087e 0x217c00d8015003e 0x24604881289747))) (q (q (w 0xf52094c63f0ad5 0x11725d2c3f70966 0x191c4af445d8c8a 0x174c31f857092bf) (w 0x238625588e08ae3 0x6ea5d3c0450355 0x2ea62ad8561047a 0x2eae21d84430035)) (q (w 0x83a573c91b15cd 0x1a0c33f822b05a2 0x2ebe0a38b1a975b 0x107a401c8030529) (w 0x119456e441f8c5e 0x55428c4add8c82 0x2ece07a84829763 0xbd4149821b0cf5)))) (q (q (q (w 0x2ede205838e976b 0x1eac0bb817b16f5 0x13d419489269773 0x15ec15987a6924f) (w 0x1be422c838c9777 0x1f2c2ae85610b96 0xdc438785870e32 0x1f1c530853d0b5e)) (q (w 0x5ec0bc85910bfe 0x5f40bb80070006 0x194c2ba87cf0f66 0x2efe1788b66977b) (w 0x17b254bc49f152d 0x1f2c2d6855d0b92 0x16442c3845314c2 0x28dc12982610ece))) (q (q (w 0xacc15887a70f5e 0x2f062ba817d02f2 0xd225e1c5ad14c1 0x3d44934bc585e2) (w 0x2f1e26b8482924f 0x213a4f3c1c913cd 0x16b429d4bc9829e 0x279c2f587c71797)) (q (w 0x9843b385d708a6 0x5f40bb8a3704a6 0x175c4f34bcd8c8e 0x191c5e6857d0f8e) (w 0xe5c5004bcd8f96 0x2f3e2be87c71403 0x17441c6871d0ead 0x1a2c2b0855d082a)))))) (q (q (q (q (q (w 0x7d40be800702f2 0x1e9c15a87d70af6 0x17ba003c7cb0566 0x9842e4876708a6) (w 0x5e451b855d04a6 0x2f045dd8bd182fa 0xac43d782b30f4e 0x1ebc5e682b50fae)) (q (w 0x2f0415a87d70562 0x7a5ddc2b30f4e 0x1afc1ba846712c6 0x258e2db854b0a92) (w 0x124425184e90f85 0x17fc346845709ae 0x17544b187db0ca6 0x7342b587df0b92))) (q (q (w 0x5ec5e783970286 0x14bc323817d0fa2 0x15ec3e5857d0f8e 0x1eec58587c292c7) (w 0x17fc346845709c2 0x17242e987df0ca6 0x7a5e6c17d02f6 0x16e4386820f0cce)) (q (w 0x24ac2a481a9034a 0x1f440ba87bb06f2 0x15b40e686311776 0x1f1c297856b0726) (w 0x1f2c3238bc10afa 0x1e9c15a87d70af6 0x28c3ef4bcf8566 0x17fc240865309ae)))) (q (q (q (w 0xe1c5e7861f08ae 0x5f40bd8bcd0ad6 0x15ec3e5852f0c8e 0x1f1c31889630f7e) (w 0x2f0415987a70afa 0x28e14382b50fae 0x152c0d28a5f041d 0x28c3ed83070b6e)) (q (w 0x18c45dd87d102ea 0x15f43e3852f1782 0xacc3d3857b0f96 0x120a051c2b50fae) (w 0x249c3ef48e591ca 0x1f2c22985eb0ba6 0x2f0415887af17a2 0x1dc3b38a3704a6))) (q (q (w 0x28c0bb817903be 0x1f6a4b1c2b30f4e 0x16b43298a610b6e 0x1f6c5e685ee94bf) (w 0x114c53086310b6e 0xac43d78bd10f96 0x94c5e089630b5a 0x77c03b8767146e)) (q (w 0x1e9c051817702f2 0x14bc0a149638566 0x297c3ef80071777 0x16b453089630f7e) (w 0x29cc3dd40078146 0x1f6c33b82f10f0a 0xac43d78a610b6e 0x1efc05185ad000e))))) (q (q (q (q (w 0x114c2f8400792c6 0x1d9c0038bc104a6 0x5e451b81df00ee 0x28c15987a702ee) (w 0xe5c50687ca800f 0x28e1e28179070e 0x77a4b1c0770221 0x543864a5f80ee)) (q (w 0x6c00f870c94c3 0x127c23b4bc1802a 0x267a5e7c45f179b 0x2f4e2e98bd18c7e) (w 0x2982392c7010e49 0x13843464a618036 0x5640884bd58ca6 0x14ec2d7837082b3))) (q (q (w 0x5f40bb80030a7a 0x2ee60038bb88007 0x2f5e317837908f1 0x1c440018bd98f8e) (w 0x5f42ff84570f76 0x5dc0bd8297019e 0x1c32001c0070f56 0x15f45ec470d8036)) (q (w 0x7c40018acc8e23 0x77c03b8a3703ea 0x1f5c14b80cf0e22 0x1eac2ff84570572) (w 0x1eec0bd817d000e 0xadc3d3817702f2 0x14fa001cbb90f5e 0x1f2c4ee85ad12d2)))) (q (q (q (w 0x5dc23b87c70aee 0x5445c141f582fa 0x1f0c149867113bb 0x5ec13b81f50952) (w 0x1f7c00387ab02ee 0x7d65dc87af0ca6 0x1c32566c5d916fd 0x1f1c49585b90346)) (q (w 0x17c42e987cb0aee 0x118430c87d10bde 0x1c362ba8acd08c6 0x2b34386844514c1) (w 0x11842ba87d104ee 0x33c14b470d88c6 0x2ee43d7870d03ea 0x1c3d5817702f6))) (q (q (w 0x1eba0fac6530fbe 0x7d43eb82bf1772 0x18942568ac083eb 0x15242dd809e8e1b) (w 0x174c31783790a5e 0x15f43e587c70c7e 0x1ebc38687d70af6 0x5d40fa87a71772)) (q (w 0x194c3ef86510fa2 0xae43d7409f8aea 0x1c360b4835a83eb 0x77c12980770ece) (w 0xcdc15b87a7146e 0xbdc3c2817702f2 0x5dc0bd829305ba 0x194c3ef80070f56))))))) (q (q (q (q (q (q (w 0xc5dc87af013e 0x12b45a440038f76 0x247616e891c813f 0x1eac0bb817b052d) (w 0x185423c4a37800e 0x25a6067896894c3 0x14a2566c5db0605 0x138428b44238846)) (q (w 0x116432c85fe96ff 0x13525ecc17d02f6 0x12a42944bdb87de 0xadc3d34bdd889e) (w 0x2f865ee87ba97bf 0x2f840b68baf0f09 0x2f8600387ab01ea 0x2f843e184e11351))) (q (q (w 0x14625f1c9270f5e 0x1ce45ed8be582a2 0x7ec0f882fd0e0e 0x1eac06b84e10006) (w 0x17d449a41f1800e 0x1be40fdc1210816 0x14645ed83ef0e7e 0x2f6414981f102ca)) (q (w 0x5ec2708a3701ae 0xc3e787b302ee 0x7c65f180070f56 0x1eba17ec64713cd) (w 0x7c43e18be1124e 0x197447f829283e3 0x5dc0bd81f10fbe 0xc3ed87bb0c56)))) (q (q (q (w 0x1592001c0070f56 0x2ee43ed41f18b0a 0xaa434d45658c42 0xa5c06784748e0f) (w 0x1c3d5817702f6 0x1eec250845f0aca 0x7d60fa80030f7e 0x178a2b2c7d11781)) (q (w 0x17a42f88425884a 0x1f0e16e82928f67 0x17c42ee83fb0ac9 0x1140d582670bd2) (w 0xc644ac854b0a92 0x2bbc47986130cbe 0x1c3e881750b6e 0x5ec3e143fb8c52))) (q (q (w 0x159600387ab02ee 0x18ac23c836f0a7d 0x28dc06787bb08be 0xc3df817d02ee) (w 0x1f1c2b286850b5a 0x11242f843fb87f6 0x35c51b453f8b7a 0x1c3d583fb0f0a)) (q (w 0x18ac24e847487f7 0x23cc5e1456588be 0x5ec14982dd0d0a 0x1eac1fd857502ee) (w 0xc4448743fb800e 0xfee1fd87da8f9f 0x28c3e347db9772 0x127c00187bf08ee))))) (q (q (q (q (w 0x1dc3b38bbd08a6 0x1efc3888aaf00da 0x5f42ff84570006 0x5ec32981f50fae) (w 0x1f6c3d78bdf0f76 0x28e51b80cf07f6 0x199454387c306b5 0x5dc3e8817502f6)) (q (w 0x1ebc19b80070f56 0x5d605187df0fb6 0x1f2c2ae857b17bd 0x5d434c85c90ba6) (w 0x1ebc0be8179066e 0x28c3ef86410fb6 0x7d43eb80030f7e 0x15dc5e687c682eb))) (q (q (w 0x33c3dd855d08be 0x17242e987cb146e 0x19040be81790d32 0xc3df80a30fbe) (w 0x297a001c1f50fae 0x1eec15b87a70e22 0x5dc0bc8a37019e 0x5a43b381f50fae)) (q (w 0xc30a89310f0a 0x28c3ef8175066e 0x1c3d5817702f6 0xe3ed87af07f6) (w 0x2d1a003c6251501 0x127c20f40a388be 0x5de254883282eb 0x28320bcc6330a25)))) (q (q (q (w 0x15dc502417b8aee 0x7d62bb82a082fb 0x28921fdc63915f9 0x18bc585441f8c7e) (w 0x1c463148b708a27 0x2e92048c16b0121 0x12a43ea47678b3a 0x1e9e2bb8aba8f0b)) (q (w 0x287a3d5c1531585 0xf8c55847af8946 0x1d0632187408f77 0x28fa3dfc63f1485) (w 0x127c4be47c387de 0x1f2e0b08b4a8f8f 0x142a015c2130055 0x1efa1f0c50707c2))) (q (q (w 0xfbc55c450787ba 0x15ec2be88848a17 0x1f4606089d48f7f 0x29523eac52d12b5) (w 0x2ce23ebc00301aa 0x1a0c3428a4f0c2a 0x29e23edc0e7062e 0x17bc2ee87df803e)) (q (w 0x6bc0f681e9076a 0x11e410780450802 0x197c0bf822908ea 0x1a142d586150cc2) (w 0x39c18b8905149e 0x15dc3ea41ed8c56 0x6e403881de9067 0x24c62008684920b)))))) (q (q (q (q (q (w 0x12124adc4510a51 0x14924bec45b01e2 0x222416349d5889e 0x1974321861e858f) (w 0x16fc18a868493cf 0x113c254851e862b 0x28de02781ba944b 0x44408780b71531)) (q (w 0x3c42414a3f8006 0x293e0b685289487 0x1ff252ac44f0952 0x3a454a4a798afa) (w 0x2a561d284749503 0x126a540ca8108f2 0x21d2557c64108ca 0x1e02558c4e909c6))) (q (q (w 0x1d9255cc765099e 0x148a0a5c14b02aa 0x112429244238846 0x2bf624e8b909587) (w 0x274a56cc16115b1 0x2e7a4e9c645072e 0x13ac3464b0b86f6 0x13d44724b398cb2)) (q (w 0x13b42414b4781ea 0x1c841c744ed81ea 0x13ac27888fa96e3 0x186423c4b9f8006) (w 0x3d45a84ba58c0a 0x14641f785169773 0x278e00189e2977b 0x242240dc0031035)))) (q (q (q (w 0xc4df49098006 0x1a8e00186a2937f 0x1aca353c0030d4d 0xc35446b38006) (w 0x1ac600186b08d53 0x1bb2375c0030dd5 0xc37346ed8006 0x1ab600186ac8dcf)) (q (w 0x7fa371c0030dc5 0xc4f041ff8006 0x23ee00188fa93c3 0x1bd2553c003154d) (w 0xc54646f58006 0x1c160018704951b 0x1c2a54cc0031531 0xc523470b8006))) (q (q (w 0x1b2e00186ca948f 0x200a567c003159d 0x37c39e40038006 0x2f060c989e29007) (w 0x2f6c3a1c7010e85 0x2f362c8892a9787 0x1baa5ecc3291709 0x2e409f4bdb8d62)) (q (w 0x97c47d413f816e 0x3e4241425f9522 0x21a40c787ec81f3 0x17ac21780ae97bf) (w 0x17aa057c5bf044e 0x1ada5f0c229043e 0x6ea35bc0790d46 0x1d8a5f1c6e70dba))))) (q (q (q (q (w 0x21f400f80150036 0x16f422285e697cf 0x2fae35983d497d3 0x1252541c15f1505) (w 0x2fb6233864901f6 0x267a5f7c18f052d 0x35c3c94acd959a 0x8b4115812e97e3)) (q (w 0x7060c081c097e7 0x1cfc2694bf5922e 0x53c352473f8df2 0x804105831a97ef) (w 0x2fee07986a897f3 0x2ff626f84d90e4d 0x1a825ffc2390b9d 0xd41df4c019236))) (q (q (w 0x11e2601c37b08e6 0x2eca602c63301d2 0x9dc3fb4c0789ea 0x160c5ae4c098afa) (w 0x2d762d485a50c5e 0x2e9a605cab11159 0x18bc2a5854904ee 0x15d42d485a5040e)) (q (w 0x1c3a103cc091112 0x15fc2b64c098d5a 0x303e0a68110981b 0x43a549c0771525) (w 0x16442a44c11829a 0xde42d485a51827 0x18bc42f4c1590be 0xc12444c889182a)))) (q (q (q (w 0x2a6260ac5a70b56 0xac44084c1781a6 0x63c54981e29833 0x22243fb857904a6) (w 0x14a2444c2771832 0x18fc34c4a9382de 0x81c4b082c69833 0x217c1588b5d1022)) (q (w 0x15b40da81c30fee 0xf8c1ee82530c8e 0x16a415c889d07ce 0x81e44488930b4e) (w 0x2dc2163c387122d 0x194c33a43dd8d66 0x2fe37680be87c7 0xf9e15783871331))) (q (q (w 0x224a2b9c6470ae6 0x81e10388890b0e 0x16a62a58ba70a91 0x2d52444c45b0bfd) (w 0x30c1b44893863e 0x53c4a140c38086 0x266622f8afc913b 0x2bf6315845f162d)) (q (w 0x2e1a4f8c9f108f1 0x53c1a64b5d81da 0x86410e853a96e3 0x9fc14089089837) (w 0x307e2e686e6983b 0x81c41482531125 0x1b5c3734893982a 0xc7c1824c15832e)))))))) (q (q (q (q (q (q (q (w 0x2f72182c5a70b56 0xc14129834d028a 0x21f442f82071052 0x94c5b843059126) (w 0x20a419482071052 0x81e18288a5040e 0xd3a182c6ed0eb9 0x194c33b489382ca)) (q (w 0x308e1758bd89843 0xa4a612c4c513c5 0x190c4cb4c27831e 0x21ba4cbc5a70b56) (w 0x3b426b84e10926 0x1dc0b1810f0a32 0xeec22987f70efa 0x10cc2f4859b075a))) (q (q (w 0x81c2d285a70bda 0x265c452887d0777 0x1040d547f79052 0x17b422787f69053) (w 0x1fde10385a50b4e 0x1a324cbc27f0525 0x2a32614c4e50b96 0xbc3654c2b94ea)) (q (w 0x30b61758bc88d97 0x78a617c6ad0e95 0x2e72618c18b04b6 0x29cc3508811063e) (w 0x20462d385ab0c82 0x1e7c4088b0110dd 0x146426784d710be 0x20ca3cfc1650a36)))) (q (q (q (w 0xe2c0bd4811947e 0x11543be485f8372 0x1df60b2816110fa 0x21f43cf83bb1149) (w 0x169c2f68433089e 0x1e7e3fb82070b4a 0x17b2437c2dd1791 0x81c2d285a7089e)) (q (w 0x18041dd8a88914b 0x21f428c84d70cfe 0x17b4219877d114a 0x81c2d285a70b56) (w 0x81e3cf88a10fee 0x14821ddc62b14e1 0x3dc359445188a2 0xb9433b45a581e2))) (q (q (w 0xb7434245a78cae 0x195e0b28b9c8b57 0x1df619383230dd5 0x12523cfc0e5134d) (w 0x11542f647f78c0e 0x22862f9855c90fb 0x10da452c40f11f5 0x8fc2ae44378996)) (q (w 0x59c5a549a78476 0x2a26314854a94e3 0x2d2e03880f70219 0xe3c028805903c1) (w 0x1acc1c58484973b 0x1ba42ff4c338b4a 0x5ec20a85d08dd3 0x12de25b85fe8ba3))))) (q (q (q (q (w 0x120461ac4151551 0x104c5ce4c3789e2 0x16c433b4b9d890a 0x121402c81de9873) (w 0x1f9261dc0f700e2 0x5b44ea4c3d8562 0xc5c32e87a493ab 0x209a61fc8f315de)) (q (w 0x31062ce85a315be 0x310e0c782e90531 0x146a37ec6b10df9 0x64c14c4c4582ca) (w 0x2fdc3f24c4785ce 0x30e61778c389893 0x161c625c44f0779 0x313e2c383bc989b))) (q (q (w 0x31462db85910be1 0x15ba629c72f0dcd 0x9411b4c55839a 0x9401681e2846f) (w 0x168c2d085fe98af 0x316e2c3857098b3 0x297212bc2570dcd 0x14bc094465b8cb6)) (q (w 0x282252ec57f0ba6 0x190c1574a098c52 0x2b9c19b87b098bb 0x317e1038643133e) (w 0x81c19b87b11235 0x97412b4c6198ba 0x16dc2c8854c84af 0x265e172899698c7)))) (q (q (q (w 0x319619083250dcd 0x319e12d82ed069d 0x1bd2634c2b1102d 0x26cc4e14c6b84fe) (w 0x26ce2db88f305ba 0x2e5a636cab11105 0xcdc4a74b97807a 0xbcc14c4c6f8c86)) (q (w 0x174c60c42f38312 0x31ce4f1856298e3 0x30322b1c1b70ac5 0x303631f852f0ba6) (w 0x31d632183370d35 0x228a63bc2b11011 0x86c0f14c798e82 0x81c3e98c7898f7))) (q (q (w 0x31f6309854898f3 0x6aa63fc57f0a91 0x14bc63f4c818b8a 0xcce103833298ff) (w 0x26a107c207041d 0x81c4b3409b840e 0x2566103895892cf 0x25ca4efc20713bd)) (q (w 0x81c48d4973840e 0xc0e10383029237 0x52183c207060d 0x81c1114015840e) (w 0x6e103801a8447 0x210a00fc207003d 0x81c3a04843840e 0x28461038a108e83)))))) (q (q (q (q (q (w 0x2a1a4aac20712a9 0x81c5784a87840e 0x1cb6103872c95e3 0x2b9a5d6c2071759) (w 0x81c5d54ae7840e 0x1f7e10387de9757 0x2fd2600c2071801 0x81c0e04bf5840e)) (q (w 0x81e1038acc8383 0x1e42566ca69113d 0x8ec50b4c83802a 0x1ab417d4c85847a) (w 0x321e2fb867685f7 0x1d4a644c91b0d35 0x6c3b04c8b803e 0x320a646c015003e))) (q (q (w 0x2e2a647c01f0036 0x23ea0cfc593033e 0x7c39e4b8b976a 0x2a845d44bb5802a) (w 0x22e04580469923 0x322a649c5f70525 0x1baa645c0150036 0x1e2264ac2df05ce)) (q (w 0x324c33c4c9785e2 0x326e2ed83069933 0x2e3e4658b8f02f5 0x42a64ec52d0a79) (w 0xb8c1a44c9f828e 0x328e0678bf69943 0x23ea652c06f021d 0x9c41074ca78642)))) (q (q (q (w 0x32a62cd81ef04ce 0x327a655c0f5175d 0x14b45d44c9f81ea 0x32be15b87fe995b) (w 0x1a5a658cbb70a31 0x32ce1d084290856 0x253c4cf842d0a09 0x32de2ed85ec996b)) (q (w 0x8239bc7370871 0x32e600a801f0036 0x242a1a5cab50695 0x166c2f7490b84a6) (w 0x9c42f44cbb889e 0x2ed265ec5890ba6 0xcc41074bb58036 0x2f2e0c38bca997f))) (q (q (w 0x213a65fc335197d 0x8fc2e74cc1828a 0x331610d82929987 0x2ffe3478bff068d) (w 0xd1a663c43f0a49 0x18a463e4cc994ea 0x31f657785930b6e 0x2eb2665ca8706b5)) (q (w 0x138c43f4ccd867a 0x110c1bb83be999f 0x8fc10e82fa99a3 0x334e2eb856c85f7) (w 0x15b22e2c5c5041d 0x2c9a66ac68f0b92 0x13c42404b2782d6 0x18fc4a54cd78712))))) (q (q (q (q (w 0xdd42a64cd98bbe 0x13fc41b4cdb8b72 0x1b45dc4cdd89f2 0x33261938cc899bf) (w 0x20da670ca0f1151 0x18342a74ce38886 0x30bc2d94ce58c02 0x339e3548c64985f)) (q (w 0x2c3a674c4450be1 0x16ec2f84ceb9742 0xe2c1c48bea99db 0x33c630281f099df) (w 0xa5414b82e70331 0x33d612c834c99e7 0x1a1467bc5bf041d 0x33ee4ac88d499f3))) (q (q (w 0xa62669ccd3041d 0x33344a74cfd804e 0x34064ac868299ff 0x340e34285ad0f69) (w 0x197434c842d129d 0x341615a87fe929f 0x258a683c16312fd 0x162c4da4d0982c6)) (q (w 0x342e16e8298936b 0x1dc2686c2f31035 0x245a48ec299123a 0x16fc48d4d0f8baa) (w 0x17542f74d1197a6 0x1524640854e9a27 0x6a42a74c818c52 0x10f42f84d1586fa)))) (q (q (q (w 0x197c54383750fbe 0x21da68bc54b0a92 0x263268cc7ef0afa 0x1ea42be87c90c52) (w 0x26362ba817f030a 0x27cc38886131a2d 0x223a388c5b70c52 0x17845e84a7994f2)) (q (w 0x345e2f0856c97a3 0x346e405857d0fc5 0xc0c187833317a1 0x347602081b097a3) (w 0x3142388c5910e21 0xadc3f14c51889e 0x34861188d0c9a3f 0xcdc691c643040d))) (q (q (w 0x343e1c98d0e9a4b 0x345a65ec5bf1979 0x70631f820f0382 0x2962689c43d1a25) (w 0x2b9a68bc5d30baa 0x1cd467c4d278ba6 0x34a634186130cc2 0x34ae2df82210bd1)) (q (w 0x26ea696c6f51289 0x4642614d2f8ca2 0x2ca2698c6070c06 0x15e455d4b298baa) (w 0x34ce2ed8ae69577 0xa5a69ac9590632 0x87c2f84d378502 0x16a42a583b51a73))))))) (q (q (q (q (q (q (w 0xb021dac58f0d56 0x197c34346ab867e 0x34f631e864e9a77 0x184c3308735041d) (w 0x350616e87b89a7f 0x350e57385e112b1 0x2b9a6a2c2a7122d 0xc646a14d478bc2)) (q (w 0x26d631c89b49a87 0x4426a4c4350a31 0x17126a5c07702c2 0x170c33f45c58cc2) (w 0x353e038810e9a9b 0x256434185c50d09 0x23fe32888fe8b8b 0x31922f0c5e105f9))) (q (q (w 0xa4a397c3250e5e 0x12fc08e4d518312 0x32c260846a823b 0x32e145895f05b6) (w 0x2aba235c4a313a5 0x127457e44c18a02 0x2abe2c88cda93a7 0x2a6257ec5871a1d)) (q (w 0x15e43ea4cdb87e6 0x1f6e31887da8fab 0x3452687c6210d05 0x191c39a4d158c62) (w 0x2ca62c38b288e6b 0x2b3a6a6c6291a99 0x11642764acf842e 0x30063218c0089db)))) (q (q (q (w 0xf72545c6451515 0x18a42e243dd86c2 0x2a063198a808b8b 0x2a72677c36119dd) (w 0x15e44b04a9d98a2 0x2be13a80ae9aa7 0x7b21dac6230769 0x110405741ed8fb6)) (q (w 0x1f6e31089b4815f 0x1a0c342866119ed 0xaba6aac95919ef 0x1a1a6abc60b0c2e) (w 0x326c5734d598c26 0x18b43ec88d51937 0x56c0854d5b8e06 0x357e02f83c09abb))) (q (q (w 0x3586087806d0781 0x320a6b1c6211581 0x13fc27c8843003e 0x1fc42bb87f29087) (w 0x15ec43c47bf8f7e 0x1c0c6934c838fde 0x1ff42bd88989a4f 0x15b430286809acb)) (q (w 0x246c15385bf1a56 0x191c32e8bd30ba6 0x2f4c65e891a9a57 0x32f40c2841e997b) (w 0x223c2bb8898883f 0x202c2bb880c997b 0x35a62718bb29acf 0x1a4a476c8ed10f1))))) (q (q (q (q (w 0x186c2e482af063e 0xe1c076856f122e 0x138432389350906 0xc1c522820e9ad7) (w 0x15dc3e6462d8c5a 0x174c4fe4a458f92 0x27f60c081850fc2 0x6c00f801506d9)) (q (w 0x35be30286829adb 0xa2c0e04d718c26 0x13845d94d738c36 0x35de1748bd89aeb) (w 0x2a42660c2dd1981 0x1dc3bf4d798816 0x24760c7891c9af7 0x42a6bec0f10215))) (q (q (w 0x6540014d7f81ee 0x12026c0cc470532 0x1c7c3918bb7096a 0x2edc25a80f8976f) (w 0x1f6c42b4bb78e46 0x13c0de4d8390c2 0x2d3c2db83b4837b 0x10423943b58a5e)) (q (w 0x24ac2548c811b0b 0x3206297858306f2 0x24326c3c3730de5 0x1ffa6c4c0df08c6) (w 0x2f4446a4d8b8572 0x36362eb85ee97a3 0x159e1c18d850acd 0x34a418183571b19)))) (q (q (q (w 0x191c2278bdd0b0e 0xd6c134822286af 0xfa2134c3350447 0x161c6948b290b7a) (w 0x197c3428d710c8e 0x211c45c4d298d06 0xc0a423c62b0cba 0xb7c37a4d219a42)) (q (w 0x363e13e82ae9b1b 0x1dc26c8c41507b9 0x2fdc40e4d938afa 0x365e254895a9b2b) (w 0x5145fb88210ede 0x1dc35289951b2a 0xf726ccc0f5021a 0xa0445b84850826))) (q (q (w 0x36646244d9b8bfa 0x160c462854a9893 0x63c42c86290a5e 0x1d46cd8297030e) (w 0x1fac5a580f5021a 0x36662aa866b100a 0x367629785831255 0x26b458b80eb08e9)) (q (w 0x26b6315865f08c2 0x61c0c78d9d10ed 0x43403a8d9b052e 0x202407a8b4b0aaa) (w 0x367e4ca8d990fde 0x63c6cb8c810ef1 0x1dc03a8d9b052e 0x2d2c2aa80f5021a)))))) (q (q (q (q (q (w 0x1dc6cb876c9903 0x320664080f5021a 0xc44457831f0445 0x13d43b587890906) (w 0x3d4085814d028e 0x32043d48bd10ffa 0x36646cf89a10c56 0x90c107476b9892)) (q (w 0x26865fb882a8487 0x185432f8b61106d 0x35745ae834897a3 0x268e17489a302b6) (w 0x172448b855307cd 0x17d4457868d063e 0xf9e32384e11ad6 0x154e67d88471a8d))) (q (q (w 0x13d42e482c7090d 0x1e342a9882f168e 0x1ffc3d880f51956 0x1dac0e18bf7103a) (w 0xb1c3158d94858f 0xb8417686ea858f 0xa640c9800285db 0x1dac2c482c68aa7)) (q (w 0x14f2163c76b056e 0x2cc45b0476b8052 0xa2c1574b318b7a 0x70c2c483e696bb) (w 0x312613f829496c3 0x212a640c0df0f21 0x84c1a74cfb81be 0x34026aec2e70532)))) (q (q (q (w 0x194466a4d018c56 0x2daa66ac60b0c26 0x292c2b94b6b8952 0x1aec30986170ca2) (w 0x249c3c645738ca2 0x1854254890c8c2f 0x2434230850c8d77 0x292e2548a2515fa)) (q (w 0x121c2e4838717e9 0xc6418480f5168e 0x162431586bb0d06 0xb1c06b80cf0c2e) (w 0x185e49388208633 0xd9a18cc4f50632 0xdfc1f4801b003e 0xdbc3dc437f8706))) (q (q (w 0x1aee0e48d548707 0x207218cc3190581 0xf9a18cc319124e 0x2d8418c4bf58386) (w 0x1aee0c086ba8633 0x120218cc3190581 0xd5a5b0c36106c6 0x35ae31587970f0e)) (q (w 0x1aec34184f50ae5 0xc643158d6b0622 0x15aa6b5c2c701ae 0x7241814d95874a) (w 0x18ac2c38d2907ce 0x161c6ca47878f0e 0x11e4486868d0b92 0x1a0c30586150ca2))))) (q (q (q (q (w 0x13843c383111ae2 0x35c067862b1ad6 0x2e8a3c3c319058e 0x4bc25f84051652) (w 0x2cd44ea8d710256 0x27563c9831102da 0x1a3449a8c3b1b21 0x15f429d85f30bf2)) (q (w 0x19ac2d688c5031e 0xadc3f58b3509c2 0x1e4c32389d510ae 0x35c06785550f0e) (w 0xc6416380d301b2 0xfc65f82228f0f 0xfe188812f17e6 0x11e44988b29106d))) (q (q (w 0x35c434186150cbe 0x21843d086470622 0x35c067878711ea 0x120a111c319058e) (w 0x1c46c8431988ae 0x1e1e087848711ca 0x2a42462c0f71a9d 0x120c472841508b2)) (q (w 0x239627084871a0e 0x88c4eac9270ffd 0x1a0c01f8a6097e7 0xfe188816d166a) (w 0x23e43d683571009 0x57407a878686af 0xadc3f180d101aa 0x15ca3c3c55509c6)))) (q (q (q (w 0x1e2c18886830d76 0xd5c40484e30f0e 0xb1c11188f917e6 0x18842568b4e8447) (w 0xd8c49a43578446 0xfa41b4457386c2 0xdec1b9846308c2 0xf1c23a83930736)) (q (w 0x1e1e2c584ad078a 0x15bc4fa818106d5 0xe41d4861908c6 0x12b43c3847508e6) (w 0x35d201cc6390b16 0x25946c184e1128e 0x88e111864b06ae 0x118c1d18c5506d5))) (q (q (w 0x11d401c837b0c32 0xe62c5863908e6 0xd3c1a483230de9 0x211c6a38d0086af) (w 0x13e465c43a98cba 0x22e44fc84110b7a 0x1e943cb865d0c7e 0x1f141d488828b17)) (q (w 0x35540e58a4a8753 0x72e31587e10f0a 0x13e400d83e90f09 0x22e44fc84110b7a) (w 0xea40e5865d0c7e 0x35c067847d0b16 0x243a0e5c223058e 0x13e45d183a99a6a)))))))))) (q (q (q (q (q (w 0x197431f89f90822 0x1ef4432879310ae 0xb1c06b82230396 0x162e1b984788397) (w 0x2ef4028840b0e15 0x13b44ee810f0a32 0x2ac407a81510d12 0x1e1e23e88a310a2)) (q (w 0x2f4c20f83370581 0x364111866b0f0e 0xe20e5c1cb058e 0x33c0e58621095a) (w 0xe616382230fc2 0xe42c289fd1a55 0x1a0a01cc1cb0446 0x19743de86211a86))) (q (q (w 0x219416380d70f26 0xe601c81cb0446 0x1eb4402884715cd 0x88c01c88170ba6) (w 0x72e22c84828073 0x26f4613422389d6 0x19fc43b85ad031e 0x33c51342c795de)) (q (w 0x22e6315891d0f72 0xa624a3c18f0a75 0x25a60c787b912d2 0x26f614c82811531) (w 0x2776315846108e1 0x348a103c337040d 0x271463049f58666 0x80e10181830302)))) (q (q (q (w 0x80c3158d2511a9 0x63c3d3420388fa 0x19745d68cb4938b 0x1e82513c6430f62) (w 0x3d458d4a4b9956 0x32e62fc848097e7 0x11063c184410bd9 0x27c2101c33f0405)) (q (w 0x208a4f8c4570bf2 0x115c0678c2717ae 0x544241810b116e 0xb7427187e501ea) (w 0xc6c16989e69a47 0x118457688470a62 0x34d45fc8a2705a7 0x1ec4147862b08fa))) (q (q (w 0x1a0c2878d23083e 0x27d218dc65d0c56 0x2354185830f0f5a 0x356c40949f58c56) (w 0x2fe6230861e944f 0x348e0c1818507d2 0x18ac5e982d31969 0x267c2ed86831a02)) (q (w 0x11e2169c65d0c56 0x5400d836b01d6 0x170c1bf83e9003e 0x16644b64d018c56) (w 0x34a63158b369a4b 0x21dc4e2c9c510f1 0x18541634d2b8fde 0x1ed2163c62b1172))))) (q (q (q (q (w 0x16b423c87b586de 0xb7434186850c2a 0x18ac48e80cf058e 0x2cd46558796858f) (w 0x26ca45cc8090b6e 0x26ce3158479019e 0x10fc663842d0bd9 0x154441484789a87)) (q (w 0x190c48d82d29053 0x11f442387c51a8f 0x355627c89f89a9f 0x237438187c51935) (w 0x24340a2899c91bb 0x18b264dc4a917ba 0x10446918d339a66 0x197418a862b0c86))) (q (q (w 0x135c5124d5b957e 0x33de1818cf69ad7 0x1a926bac4490a3d 0x11645f546a5819e) (w 0x364606080ea9b07 0x23526cac4a91ae9 0x178c2f64d99840e 0x367e2d68aba9b37)) (q (w 0x18ac1bf8d0116ed 0x34061f4836a96ef 0x1e7c30a8d4d0036 0xdfc5bb8b911b12) (w 0x2e4626b848696ef 0x18b266cc4ff19b1 0xfd41b84315862a 0x31a6634882e8c5b)))) (q (q (q (w 0x1ff26a6c2550699 0x1aca6d0c7e50406 0x368e1ea8a9100e6 0x35c0888d7d1afe) (w 0x138428c8bbd1472 0x196c2768bc09aff 0x16b432887a70d1a 0x35fc3c48b351a52)) (q (w 0x1efc3f9852d157a 0x1fd43f38bbd0072 0x1f946d087e309c2 0x340a5e0cc3d02a2) (w 0x350261ecbbd1532 0x30ec05b8c3d1532 0x247406789f10906 0x63c2be862b177a))) (w 0x30f6271815113e3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,136903627808916),(6,1026920227353051177),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,563007134804353069),(28,139103724535895),(31,626471412655393117482287079572),(41,269902968788186869195566759980),(50,9076838520244573429910),(68,16443154556),(69,59243416400319521383055493),(72,8301958157414907936913),(74,7564034360067291775109),(77,4422080338314117699579800034803847),(79,140204444647637),(81,1121518367436087446),(85,981902380337037398),(87,76473118312215738227761288),(95,33551602663459632861003820),(97,7342691439533838475398),(101,5071206585475893846513996392792251),(110,7822234725107067043972),(124,51682885648391),(132,83015275544584),(139,8080475631340185878675),(142,122608030015634),(144,572024229395554336),(148,9408911461862038323398),(156,58830852235332),(159,423372451980943379),(161,140203236540631),(165,85771571437601),(172,15944260919304),(186,15369691349),(187,125909182619784),(188,968391031027835037),(189,544992186539229222),(190,544996034964398118),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(207,125907236135081),(213,810742502202318980),(214,1026919682631073957),(215,1026915284316102788),(216,1026919682362613892),(217,1026919682631049348),(221,1324083581899038726),(222,1324114368627269641),(224,631419546256495266526410383522),(229,51683154124822),(231,1035923583082487942),(246,139102516584605),(248,140204444541154),(250,544992186538844167),(251,468429889805295621),(253,4685909891720273322016),(255,1806001728584532012),(257,1148557007496159319),(259,9408979023550479835298),(263,102266259734690),(273,69825095983126),(283,468396903785209861),(289,860289795288826018),(291,869298093920936096),(299,14610298719827592028177),(303,17614096561584327188230061121174118446),(308,626471411474688896878586888337),(322,572025876515348512),(336,468430992873545735),(342,140203236507863),(355,626465367583082243626036011049),(361,42374274424408124391897459019350442146),(362,8043501078399339872396),(363,9076897086833086128283),(364,53332488675393),(374,14905446628856040898589),(377,238715522013962260),(381,2251617368972795316747496375877660),(382,1071984270167023791),(383,1098996520874295492),(385,1139516821281816738),(386,1652879341253935148),(387,1139514621721690274),(394,139100369043618),(396,116004785676310),(397,631425892452812285354730586165),(398,1135011022027219100),(407,563000535318634528),(409,1148524020670759074),(418,2398355985747239239697),(421,257522661737749244834262409248),(427,122106193731489567527477280),(430,80273342496835),(434,69827377520690),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(447,1031444175731146949),(449,7268485594932174037033),(450,1026937276964839556),(454,1468220762757849094),(455,1468229558850871302),(464,1035945575865442438),(468,1148557006959034525),(469,1121523314164293729),(474,76473745668179320697684136),(477,139102651064468),(485,140203236450473),(490,15053020595190753755202),(492,923326993851793540),(494,3763487110841554223108),(495,932334193106534532),(496,139653010940118),(497,69827377856604),(498,986377388634980484),(499,8560329672983143260247),(500,119860593524899),(509,9187550532977523703905),(510,1139529467276435661),(513,7564052382712138514580),(520,1148557009711014095),(523,38387453479846891496267846),(525,58830852235300),(526,968383332164452484),(527,140204712976553),(528,8781695134059420057773),(529,123709555335328),(530,1144045712428376238),(539,563003284902903825),(544,76775571258671361665515536),(547,972890232742617221),(552,1013431976445870225),(558,127008023158934),(565,127008694296791),(569,118761551593620),(571,1031443076219551892),(573,1130537661385842836),(585,999917878962077846),(588,123709488226454),(603,441403896880578610),(608,1148538315932745878),(630,745559),(633,14942340133497879494722),(643,1148544912331382946),(645,563007134804615245),(648,35737349513248),(649,125909182619858),(664,15436906723),(666,37782953708079925550268453),(668,1148557009576493229),(671,1139538264174731440),(678,1062977070777794724),(681,2150185501824502583400235148558340),(687,76170185763930494244798588),(689,4058752127206894723113),(690,1139534415213011092),(691,8560320698775210991749),(692,131404995559591),(696,1148545463832068262),(697,69825498636355),(709,1098995421161300116),(722,1842020080779714564),(723,68726724976693),(724,604186074354943536044875022504),(725,16980475965),(729,1639370194458083372),(730,1639378441399271468),(738,1139536611484385437),(739,1135037413527748780),(743,1648378493358686254),(744,906210194384828244073138995238),(752,1148545463832322223),(753,1144045712428351662),(779,1008911878170869847),(787,16712114228),(790,178128199131140),(811,563003284097843253),(813,8523595835),(820,1144052860663316666),(822,4612172464368527114300),(834,16980476092),(836,6510272582),(846,140203706269886),(847,69827377684542),(849,1751936540138848260),(850,9999933472),(851,1769950938648330244),(852,1787965337157812228),(853,136351522816065),(854,1751958533056086060),(855,1044943978355630216),(856,1823994134176776196),(857,1842008532686258180),(858,7748447747163028619411),(859,19948751844240868136501252),(860,3252489),(861,1139544861646839965),(862,1098996520874180756),(863,108312969494662),(864,468429892825489444),(865,1148541614467235975),(866,3318031),(868,52231030439956),(869,20856405592772658254225414),(870,3318037),(872,3318043),(874,3219749),(875,3252517),(876,436900846203305999),(878,3252519),(880,3350823),(881,1769972931565568044),(882,1787960941393371154),(883,1783483730447679532),(884,120897083408414749952999442),(885,1819512527466643500),(886,1842030525603495980),(889,981897982156210240),(890,14905446628855839596585),(892,14352044320389790793794),(893,1769946542883889170),(894,19949416080169151068422148),(895,14499618272979467206722),(896,14794766178158820032578),(897,140204712566957),(898,307041168527758110209454997532),(899,1148555360443547799),(900,68723839295520),(901,20605184100368234123130393486312914948),(902,7121298999746992775313),(904,1139536612759666850),(905,3252549),(906,3318085),(908,3187015),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,262470492332655769768214151186),(915,14610298737421724516418),(916,1769964137351897106),(917,571992890025566240),(918,8043748802220791185540),(919,32040297648347323226710022),(920,1044953874094424145),(922,127558852821167),(923,1837513183423201296),(924,3318109),(925,80273342496875),(926,756685010740740136),(927,262472305979671133941301526556),(928,1148557008100040866),(929,12876304794493026664514),(930,1026900988382969956),(932,116558031536260),(934,864771401797632064),(937,1134987379439861884),(940,1143994578694602878),(943,963850593599782998),(944,1035908187637710950),(945,1008886589873487968),(947,15053034108739421585474),(948,657604719426961424),(949,3837377684772436910085),(952,3984965149811403989012),(958,14905541226988472623148),(962,9335065928322052685958),(963,76771438683535213347381252),(968,810728206269186100),(975,1031443076219117701),(979,544994935452770340),(981,4362461201),(983,15101255887),(985,9372008966515296960686),(986,7268503610982702424105),(988,3837377668281373466665),(989,9408974512256620175567),(991,1035953269896061033),(993,563017030409265229),(995,9408956488511254487160),(997,35738288988177),(999,139101979811997),(1000,9076770979995400183955),(1002,463926291520200745),(1003,1823994134915096582),(1005,139104932913377),(1007,981897982156251301),(1012,1134992872366907445),(1019,9076901588234093125782),(1025,64381498707634834069553192),(1032,2454426608218125998716159524929542),(1037,2150098844208105591415721020260358),(1044,40546241087151246078557398428261122216),(1049,4464575992129231691817),(1051,1117012568181407864),(1053,1044962122311188646),(1055,1071984270032773325),(1057,9408852910117267865652),(1059,140204712829101),(1061,1116972980930379896),(1063,69823350931488),(1065,292763116058705949),(1071,4464575992130506661895),(1079,12684615745),(1086,1071986468787191953),(1092,549493036447842323),(1097,53330676514864),(1102,8523358256),(1104,554003234286264358),(1106,2251609936497483573855380341899308),(1110,69827377741886),(1111,69825297276990),(1112,1148553160413692070),(1113,1148536666665402575),(1114,563003286044123168),(1115,51682885394454),(1116,76473007708323485758259287),(1117,9408839395470833500310),(1118,69827377725500),(1119,9002984002601855647877),(1120,972894631594729605),(1121,32988906012701),(1122,47831507533831),(1123,134702322122872),(1124,139104798802156),(1125,495453140528439366),(1126,136903761756212),(1127,119309092192308),(1128,1067421839351357493),(1129,119309897498688),(1130,140204713083068),(1131,756674014953111592),(1132,864760406010003520),(1133,13540387581146570522690),(1134,1148557008234258528),(1135,74961592143371466978656376),(1136,1121531562716569813),(1137,1040450275608510614),(1138,2576128492271751868416518164652054),(1139,139104999874748),(1140,1098997070630109389),(1141,1148557009576886460),(1142,8486529217774857560160),(1143,118761551667348),(1144,136905640345652),(1145,16980418748),(1146,16980549752),(1147,139104999669860),(1148,16980549684),(1149,262470492037476332793191841836),(1150,139104999710901),(1151,139104596484157),(1152,9076901584935490994326),(1153,571992890360987677),(1154,468430988847120391),(1155,9408947493957323702462),(1156,2150190453584585897409895756611588),(1157,105015239254048),(1158,1139529467276443796),(1159,16980222140),(1160,972894631258988691),(1161,572010484829126688),(1162,5152341173534631639017965820797078),(1163,1071984270166769830),(1164,1071984270166769833),(1165,140200551743650),(1166,9334520931187173957652),(1167,69825498669118),(1168,1139532766213980314),(1169,1144045712428294318),(1170,1126021967331434643),(1171,8523538497),(1172,454896551270359060),(1173,1044961022799683748),(1174,74357940935341590908985522),(1175,1044953875101622408),(1176,139101979844796),(1177,68725651243059),(1178,572010484829143110),(1179,6510272579),(1180,292766963879641105),(1181,572010485164728385),(1182,572025878327337013),(1183,274854729019115366590001463342),(1184,118761685926023),(1185,69823350833184),(1186,69825498456112),(1187,3984965149814423986217),(1188,97315302678593),(1189,1148557009711120606),(1190,9002984002601855918227),(1191,1148557009710866622),(1192,122604070346817),(1193,130300517498940),(1194,9408947485158948569250),(1195,554002134774620196),(1196,1139514621251829917),(1197,123709554950289),(1198,10133700616),(1199,9224471042172615540923),(1200,3837377660034230853670),(1201,22542136016913),(1202,16711843904),(1203,9298230997419579277484),(1204,65289853040595266313822249),(1205,130857454665901),(1206,1121531563521933525),(1207,999917878962200726),(1208,136904768676053),(1209,9298230997419579539660),(1210,1148555905367113890),(1211,562985691106377760),(1212,29139205685253),(1213,139654687866932),(1214,5839044627),(1215,22542136033297),(1216,74357940935341591244529842),(1217,9076798001594171441302),(1218,563017029805252677),(1219,9408947493956987347007),(1220,292768064599228445),(1221,563000534983155732),(1222,1139503075641204841),(1223,105563586043937),(1224,69825297104947),(1225,68725987065885),(1226,6510272532),(1227,68723436593188),(1228,1139534415213011140),(1229,1126004373065261210),(1230,9999482902),(1231,1148557009711120574),(1232,1116998268757925908),(1233,9076545717540927807508),(1234,572010484829044787),(1235,468430992672546863),(1236,6510329948),(1237,9371909852130196578344),(1238,626472017155223447189864218780),(1239,67626274054214),(1240,9002984003701568995476),(1241,9335083942723783786549),(1242,136905574113505),(1243,68723839205405),(1244,69827176415297),(1245,69827176357953),(1246,22972136493605244360753158),(1247,17282012711237326575327518455906025508),(1248,130857454641328),(1249,1139540463466348708),(1250,569520122381771855816628281385),(1251,4058752127208035762198),(1252,8302007719553615929480),(1253,1013428126947508360),(1254,1121523316177813639),(1255,14362534021),(1256,74357239914028594649227462),(1257,1139534415213011077),(1258,864790093025173556),(1259,118761685827731),(1260,1117010915222388856),(1261,1148555359034204353),(1262,1139531116745236676),(1263,869298643609600157),(1264,21103644601263457654040081686669410348),(1265,314470321470415540720478142508),(1266,1044958823105200264),(1267,9408979022453182972082),(1268,123709555318944),(1269,1013428677844263072),(1270,1013430327178879136),(1271,9076811516241478590614),(1272,42041155819555560749482231455077965856),(1273,139105000005820),(1274,1148557007496159284),(1275,1148553160883462334),(1276,140204511650014),(1277,130857253478576),(1278,127558852305022),(1279,9408852906269715513494),(1280,127008962699430),(1281,140204176163009),(1282,495453140528439334),(1283,9408852906269715611798),(1284,1139536614974324900),(1285,8301827554674377588872),(1286,468430992873930790),(1287,69827377684545),(1288,9408947493955041632418),(1289,1099005867797004493),(1290,9076870068535266418886),(1291,69827377872958),(1292,9408947485158747242658),(1293,1148555360443547711),(1294,810733703222796349),(1295,123709555400911),(1296,140202833805519),(1297,69826371108929),(1298,15101313237),(1299,1148557009844371508),(1300,213310356627460),(1301,2150185509078721687470102641188901),(1302,4612172464368527310884),(1303,9261373529272213880982),(1304,17594132267013),(1305,53332488708128),(1306,1148555360442638431),(1307,1324083581899038729),(1308,572010485097168925),(1309,1148557008100319422),(1310,74357719596934553157623974),(1311,342311506978865158),(1312,77078171589914098054824056),(1313,51682885648403),(1314,1035953269560516713),(1315,19949194611137382822494212),(1316,127008492937429),(1317,1116978477548625973),(1318,1098996520874295444),(1319,1013428677374386333),(1320,8560329700476840444040),(1321,9002984002601855918237),(1322,123709353894045),(1323,1040450275608494216),(1324,1144034165945630846),(1325,7674638256169058181253),(1326,140203236565190),(1327,468396903785332753),(1328,1130537661184376980),(1329,968383331761438748),(1330,9371914346387263750270),(1331,16912310332),(1332,8389484636),(1333,1459208065340743689),(1334,1144052852139499615),(1335,68725651243067),(1336,436884902143926289),(1337,118211795656861),(1338,69827176046639),(1339,69825296998447),(1340,9371972902526926135401),(1341,9999482888),(1342,119688342092277903713206338),(1343,1108013067185807526),(1344,7859258840735571787910),(1345,563003286044024861),(1346,37480722203628425615786028),(1347,106115355779234),(1348,9335115478367811158180),(1349,70126220933327874010955926),(1350,32038895664264827462058000),(1351,959366236432547868),(1352,32039854998555396720312336),(1353,1013428677374386321),(1354,9002970490152968298644),(1355,118211795656837),(1356,342311506240749574),(1357,1044953874766020741),(1358,76473118393303624419164336),(1359,1108007568553975958),(1360,468430992672219143),(1361,73752444949314404689027219),(1362,122060287959175),(1363,32038858743756181790359570),(1364,69827377872990),(1365,468430990793400358),(1366,1135025313731870844),(1367,15369609380),(1368,139652338819167),(1369,1148555360443285679),(1370,468430992873758767),(1371,68725651284027),(1372,9297861653862831333392),(1373,486445391383175204),(1374,3837386691975785865248),(1375,140204712829133),(1376,1148554810553598168),(1377,123709957972128),(1378,1148545463832150192),(1379,486445941273698372),(1380,562985690770808864),(1381,31435871794158843363450912),(1382,16912310364),(1383,4575283464424686755886),(1384,8523702366),(1385,10404369013426366930965),(1386,468430992672694351),(1387,906210193757602915668940144678),(1388,35738154803217),(1389,69825297129531),(1390,1148538315999994054),(1391,563017030878896181),(1392,8301994194459203772564),(1393,113261375840399),(1394,1035950524204638342),(1395,1148557009173708962),(1396,122604070322238),(1397,122601385640006),(1398,17114833125),(1399,16980590821),(1400,1148544911525945506),(1401,1044961021591658672),(1402,69827377766429),(1403,16980082861),(1404,1098998719897436308),(1405,9003056068993060610221),(1406,15503843494),(1407,53332153073696),(1408,53332153073729),(1409,1121526065091354820),(1410,9076770979996407218326),(1411,130857722839121),(1412,1148557007496159389),(1413,7969952820925654245509),(1414,1035925232349929606),(1415,129757943177392),(1416,563003285842878496),(1417,123709958054048),(1418,75566940623003906559590578),(1419,1098997070630109317),(1420,1121515068766961797),(1421,29139205857302),(1422,140202632265903),(1423,123709958054096),(1424,15101313239),(1425,118761551200389),(1426,118761551274117),(1427,123709957578897),(1428,135255434215631),(1429,544991084745760809),(1430,5839020054),(1431,140202833731774),(1432,1139544860640583885),(1433,70126147096801536703266948),(1434,139104060186781),(1435,1139548161054351517),(1436,69826371084375),(1437,8560329705424709935237),(1438,1139548160517644476),(1439,1062977070777933988),(1440,139105000128717),(1441,468429891080462377),(1442,9076770979996205965462),(1443,8523726935),(1444,140204444647640),(1445,47831507435527),(1446,1076417492459208774),(1447,136905574113496),(1448,4362256392),(1449,9076798002144061571207),(1450,53330676531248),(1451,1121518367436087431),(1452,1139547610493419735),(1453,1121530463204942039),(1454,1107989974488498326),(1455,14314894102872073764880),(1456,6308945987),(1457,139102651064525),(1458,1044953874698895496),(1459,35738289143837),(1460,4362584124),(1461,125909182619796),(1462,1148541614534877392),(1463,1098997070629601427),(1464,4362584112),(1465,140201759989950),(1466,4990022473165680938140083596443780),(1467,76473007681314534593249460),(1468,1071984270166909094),(1469,562985691106394148),(1470,62871706577752443885592712),(1471,572010485164728352),(1472,436884902144081949),(1473,53332488675360),(1474,53330676531260),(1475,1107983376009314367),(1476,9076798003793396162710),(1477,170158797597617918186886011465999340421166),(1478,968378385436033174),(1479,906210194384796718875747663942),(1480,122601385541654),(1481,1144037465621381325),(1482,69823350874141),(1483,98967322140813),(1484,9003056068993060544676),(1485,1777731),(1486,6612323053149729590709282486427670),(1487,2576128491667288936085707345477676),(1488,71637415128356456358346950),(1489,119860996194508),(1490,124808865546388),(1491,887308094182588581),(1492,88859885128367218314510342),(1493,123709689569415),(1494,9335178535357113548962),(1495,3557007382),(1496,53332622835729),(1497,6308946002),(1498,981897982156013608),(1499,67294317474597534345284946113369571394),(1500,5839003656),(1501,140203236565207),(1502,53332622811168),(1503,68723839320093),(1504,42041460283500833146002352519252541480),(1505,2515281262251981717995589676318748),(1506,562985691710226461),(1507,122601385639958),(1508,8523358268),(1509,1067443828376248418),(1510,125909249728676),(1511,125908511531156),(1512,76473819473161766634635384),(1513,140204712976574),(1514,572025879535558743),(1515,125908377288852),(1516,69825498456124),(1517,262463237744553761983627837444),(1518,15101239456),(1519,8412679160296561352741),(1520,1071984268623061157),(1521,32038674249289998237229062),(1522,6510329936),(1523,1008926177124515936),(1524,139104194724045),(1525,262470492037476332790507159556),(1526,122060287959187),(1527,454892702778335252),(1528,116558701961237),(1529,47832312840221),(1530,8560329674632410701911),(1531,5839003668),(1532,75566940623001157109457074),(1533,1787965337493454852),(1534,119687567288493311217205314),(1535,906210496653136089734894305340),(1536,9408965508355497230498),(1537,972894631460651141),(1538,959382182505652357),(1539,8523538514),(1540,1463728156904374316),(1541,9371909829592087273534),(1542,140203236565158),(1543,1342316552),(1544,1476534280),(1545,1099008066820260036),(1546,262460819671553603842240454660),(1547,342311508388257798),(1548,1148555359906750654),(1549,468429893160902701),(1550,2150190453584401461496005454520324),(1551,119688342114800850189107244),(1552,69827377856572),(1553,572025878662881333),(1554,21104030009139818081447655068085469228),(1555,454896551270432809),(1556,572024229798355023),(1557,314473646126982841905908645904),(1558,69827377504309),(1559,32947139744644019507281964),(1560,3837377666631099293704),(1561,123616465476733269268643844),(1562,572025878461669447),(1563,572025877991931983),(1564,563017030409134125),(1565,3837314625581896466439),(1566,626462039642863880834738724905),(1567,1139536611953852444),(1568,105561505751093),(1569,3726535066004918345748),(1570,53332488618049),(1571,454899300049461268),(1572,32989308690452),(1573,1044958823105216708),(1574,1040455223477846212),(1575,1040450275138650308),(1576,139103590686896),(1577,32040297616812779986280454),(1578,9076843046387410583687),(1579,468400752277233669),(1580,7181320242),(1581,140203236311206),(1582,1148522370530853014),(1583,1148557009173708864),(1584,9408641212894684561472),(1585,139103590449316),(1586,1783483730917580844),(1587,292758717542432797),(1588,139646432968756),(1589,122105418783584289330438185),(1590,1144037465016746079),(1591,140204712902849),(1592,140204511649982),(1593,21103604058727170984022080847278866470),(1594,140204511576257),(1595,123158255108148),(1596,1139532763663155307),(1597,4021858608821228085256),(1598,139103590449321),(1599,1099008066954502340),(1600,64381941429492603098791988),(1601,8486511172590022500448),(1602,69827377356839),(1603,68726724984883),(1604,9408965512753543741602),(1605,1135026966690889852),(1606,1035947774888738918),(1607,981897982156111924),(1608,88859885128367218314510359),(1609,67623992074276),(1610,14905446628856040955950),(1611,6198808639032118452264),(1612,563000534983155748),(1613,1139534415078768662),(1614,468430992873914404),(1615,5838708756),(1616,562985691710447648),(1617,9999933505),(1618,17593662578695),(1619,2150158270771006118245676999884844),(1620,6862949995027451101320),(1621,5838905373),(1622,88859885128368867581952006),(1623,98967388422196),(1624,98531217871284160153518086),(1625,77078245480481431196590214),(1626,77078356160942575187574974),(1627,1148547661311639727),(1628,54432134520902),(1629,130856984641705),(1630,9371981942711529709673),(1631,106115691282594),(1632,103914654392385),(1633,1648378493358686271),(1634,490925348289396781),(1635,123709957988512),(1636,572024227247915055),(1637,7121298999747663904928),(1638,9408979025752925659298),(1639,1117015860944035927),(1640,8302007723402040770693),(1641,609136625549358421578226122914),(1642,9261310487120478986302),(1643,572013783364026447),(1644,1148557008704381135),(1645,418872699906048006),(1646,9408956494009484279928),(1647,9194627137),(1648,9372062950879570616385),(1649,9150598490336890830968),(1650,1112516666678870180),(1651,262463238002884740209226858500),(1652,129757943013552),(1653,574473095302142208667154956464),(1654,1044961021591421101),(1655,262474421489161483201370275844),(1656,140204444655847),(1657,722987208486467894123423760388),(1658,292768063793922065),(1659,1139544859096760482),(1660,1139514072301420706),(1661,74961259836229473207877752),(1662,270245116042616837),(1663,77078356178969070069858466),(1664,65894242622850078675615876),(1666,136902083084340),(1667,53329065590801),(1668,53329065574417),(1669,103907405889556),(1670,2150098844208105591414070947512326),(1671,139105000169660),(1672,1148557009107083426),(1673,127558852665520),(1674,1044961022799421573),(1675,1076487319165960318),(1676,8412724196295184293984),(1677,8412526037911579992116),(1678,1026919682362613909),(1679,106114952101928),(1680,2821306997007684205135728973020338136725749766),(1681,75566940622994009411387555),(1682,136905708437717),(1683,1148557008704020642),(1684,1139548158973976733),(1685,569521335107890976603534786613),(1686,122106193731507160049205289),(1687,137997232824385),(1688,1103503969194827933),(1689,1148557005348503714),(1690,1148557005885292701),(1691,29139474219027),(1692,1062977069368320165),(1693,1139544861982810300),(1694,136905574121688),(1695,76473819464163364680597666),(1697,1062973221010538656),(1698,1071984270166769855),(1699,5172640914298796424780715333615778),(1700,436900846203306001),(1701,35736879530001),(1702,292768063793995808),(1703,631425892858735282801559208023),(1704,270245118056177705),(1705,3800484171886811750438),(1706,1148555359436939483),(1707,138001461330070),(1708,1139544861982875836),(1709,1148557008301629621),(1710,292763115857379348),(1711,8560226107788530868359),(1712,8560226107788529762326),(1713,1148557009912398040),(1714,9371981909726180876393),(1715,8486529193585601749044),(1716,6510272594),(1717,15101239391),(1718,124809201172684),(1719,139104999989436),(1720,16980402364),(1721,77077581330112742876848290),(1722,123709958062285),(1723,572010483352510493),(1724,32039854998554296873140240),(1725,1116971880478482441),(1726,47830903455763),(1727,2576128492271751854900220851912733),(1728,2150185501824687082370019671310342),(1729,2150150844642001512495151921020932),(1730,972894630655074437),(1731,8043739796120914100288),(1732,1139529467276009619),(1733,136901277777972),(1734,122105418783588687511167017),(1735,1107989973079081011),(1736,810733704968315012),(1737,4464598510126361813012),(1738,123709958037709),(1739,123709353623697),(1740,9408979023553902420130),(1741,76775497444674020832575662),(1742,127008962683044),(1743,1067409743313969188),(1745,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f463489f50ffd 0x176c18a4c3d9782 0x1c0c4fa87b118be 0x27d661e828f18d2) (w 0x2b44472c0f511c9 0x14645de857309c2 0x2f065e0815109c2 0x23965de88e50a31)) (q (w 0x223a4facbc113e9 0x23925e0c8230406 0x544270883d110e 0x23964fa8bc10fe2) (w 0x21dc68c82c70fdd 0x23944108c7711ca 0x11f466682d2858f 0x19743d4833f0c56))) (q (q (w 0x27c2472c7fd0c86 0xa3c47284e302ae 0x2fe465a48e5858e 0x27d63d68d4693e3) (w 0x18ac321828713e1 0xc7c5e985310cba 0x27d423e81570692 0x11f4423868305ba)) (q (w 0x211e32e833f0c56 0x1e945fb80d50f0d 0x19ac423881703da 0x26ea06ac2c711ca) (w 0x1e1e3158bd911fe 0x352423c0751861 0xb4a06ac2c70f0e 0x1f2419f847d0c86)))) (q (q (q (w 0x3541748349063e 0x1a0a3c3c2c7051e 0x18ac3c387991a6a 0x1e1e32e80d50f92) (w 0x202c38187c91a65 0xb1c06a81570f0e 0x1c0c493888e8e07 0x353a06ac2c701aa)) (q (w 0x35419f870391ba 0xdec6024787858e 0x220c49382c691bb 0x344a06ac0d50f0e) (w 0xc9c6a642c78b0e 0x23961b98be68f0f 0xc3c18583791051 0x2bbc47986130c2a))) (q (q (w 0x27c62db862b11ff 0x18ac33588ff11b1 0xc6a46cc5b70a66 0xde44d942038406) (w 0x179a18dcaef0c2a 0x263c28c84330b22 0xc6c4f887ff03da 0x2bbc328868d0b92)) (q (w 0x236646c84e10b6e 0x184c187830b0b51 0xc2e2db8aef11e6 0x11e22d4c8d901a9) (w 0x236631589c30546 0xd3c12982610881 0x57c46c837f0bba 0x205c3f08315187e))))) (q (q (q (q (w 0x16dc299866b11ae 0x2bbc32f861515da 0x2bba220c8f305ba 0x16a418d84411a5e) (w 0xac445c431b81aa 0x352220c31b01aa 0x9b410745a995da 0x11044dd88209173)) (q (w 0x194418d85a91106 0x143c06ac0d515de 0x11063a184d48637 0x63c61389bd0f71) (w 0x169603a85a48b53 0x25e23a1c0751461 0x7ec28c48d780ea 0x236656888a283f7))) (q (q (w 0x23fe28c840b0d11 0x17aa0fdc4e103f5 0x330c346498f8b92 0x26f663582929367) (w 0x145a176c25505d9 0x35824f8c4d9098e 0x1a4a23fc38708fe 0x2f4c44849f5865a)) (q (w 0x34c3594a319146 0xde41e04bc181b2 0xacc18d4bf98b2e 0xc6c1018cae9863) (w 0x1a241c48bc28407 0x145c5de8cab09da 0x19ac5b088d90a32 0xc6a101c203187b)))) (q (q (q (w 0x80e10187ff056e 0xe418d82b71049 0x348c16942038406 0xb745c2831f129e) (w 0x18ac23e8abf11aa 0x190c32e833f0a1e 0x6543b542d38406 0x249c40b419592f2)) (q (w 0xc6e10182d3187a 0x247c59c83270b9d 0x2edc6bf875b1786 0x2034169889903f6) (w 0x145c5de831b1122 0x19ac1018b610a32 0x80e61884e30072 0x80a169c5971255))) (q (q (w 0x541b5420382a2 0x173e06b89a28637 0x186c30681e5055d 0x1a1c0678d0a8ed7) (w 0x253e309862b174a 0x1b4c35188450d59 0x9fc14080f70332 0x42c6ae8299046a)) (q (w 0x35c1a78349052a 0x33f408849a385d2 0xba406b89a316c3 0x135c18c8c9a9347) (w 0x35418cc0f5144a 0x12a43158b3081ab 0x2ede06b8d0c9663 0x365a01ec03d0355)))))) (q (q (q (q (q (w 0x1841de4bc382de 0xadc4104061878e 0xc6406a82031863 0x30f61748b6681ab) (w 0x80c19f87031105 0x1c0e0698d7c8407 0x30fe21e84450029 0x35418c89270405)) (q (w 0x3dc1c5848681ab 0xc6622d8a428407 0x268a228c16b08a1 0xcc44cd49a382b6) (w 0x83410583149337 0x31a614780389487 0x228c44883cb10d9 0x128c24843cb8fea))) (q (q (w 0x10841074c6b89fa 0x198c33287350ad6 0x174c5788c190c26 0x5d442e4421866e) (w 0x1e74539885c9833 0x299c56f82f1101e 0x168c2ce8a31113e 0x3032518c82710da)) (q (w 0xab44484c77854e 0x32156c8a309fa 0xab443d8a3118ee 0x224415882b30fea) (w 0x221a156c86d1146 0x16745188c77128e 0x28c645188910b42 0x106e443818f0835)))) (q (q (q (w 0x1f4c51884210afe 0x21b445188910c92 0x107e20f889e9463 0x2a2e5458695122d) (w 0x31de32484fd0e0d 0x326e67885851581 0x2b0265ac8a3094e 0x32d44364cc3894a)) (q (w 0x22445dd8886996b 0x1082666c86d1146 0x228c32487d30b12 0x107a678c89110da) (w 0x1fd4678882715be 0x228c2d1859d1462 0x15f41e5441f9122 0x33344488cb51136))) (q (q (w 0x107c156880e8797 0x189469242ad8796 0x15d42c7841a8797 0x1fd4407885d12e2) (w 0x1fd220dc2bb056a 0x2b7c0c78827056e 0x4e41b78179101e 0x168c2ce85770f4e)) (q (w 0x4e460c88868273 0x2b34267885d0f3a 0x21b420d889b113e 0x1bec2ff4139855a) (w 0x2dc353872901b2 0x7f42d18d071a12 0x2de42285a107a6 0x135c6378c790581))))) (q (q (q (q (w 0x74405b84390a32 0x1c7437087330376 0x1641c6871b0e42 0x7e41e8855b0aba) (w 0x4e42d0859f079a 0xab443688a30836 0x15dc5768886816f 0x106c44d8139016e)) (q (w 0x544156886d1146 0x156c1c38c6a816f 0x226c3fa86150af6 0x167c15c82b713b6) (w 0x2eb209cc6490b42 0x19743e98a070c0e 0x21ea0fec4fd1476 0xcf40fe43d38946))) (q (q (w 0x156a0fec4fd1476 0x226c3fa833d8af6 0x16842cf82b50566 0x106c56f880e8837) (w 0xe1c0fe889f0837 0x168c2ce83d313fe 0x7f643d8139104e 0x168c2ce83870835)) (q (w 0x124209cc139104e 0x1a6a1e9c45f093a 0x4e415484910c2a 0x4e6251864909fa) (w 0xaa409c8a3b113d 0x2dc43d84fd03fa 0x2de15688a310da 0x217209cc1671271)))) (q (q (q (w 0x28520fec0cf0aca 0x33c59142a98baa 0x4dc56842ad8216 0x167c50b42ad855a) (w 0x2d4c076873b055a 0x192442e845f13de 0x1b22156cbed113e 0x128c1564137826e)) (q (w 0x2362156c86d016e 0x168c0fe868f026e 0x21b405b868b0b3e 0x135c5684137855a) (w 0x236209bc0b7026e 0x4dc43d868b09d2 0x178c5f040b7816e 0x7f610083d7088a))) (q (q (w 0xab656a840d1971 0x147a20dca1b10c9 0x3cc359441f889e 0x16864bc83d501de) (w 0x21544938c8910c9 0x1a142df87bd0946 0x14940b68125103a 0x49632f841f089e)) (q (w 0x2074427841b0691 0x181c34182dd0622 0x53432f81250986 0x279c43241258ee6) (w 0xb74188881d109e 0x183430786110d06 0x1dcc0a681250c02 0x107c2548b270cbe))))))) (q (q (q (q (q (q (w 0x106e5778868824b 0x187a2d1ccab0f25 0x1dba308c183030a 0xaba364c14f029a) (w 0x19410746e180d6 0x13dc5904065997e 0x3542d188048df7 0x1c7627c8c748b47)) (q (w 0x1f04394c0d50e91 0x224600e80130032 0x18a434182dd1a41 0x444038891d10d2) (w 0x201c06b88350f82 0x15f420d48d991fa 0x106c0a388d88837 0x197c09b82b910e2))) (q (q (w 0x1e5437d82b70fda 0x292c40941378df6 0x197c09b88fd0572 0x197c47e81370b46) (w 0x1fac0678770826f 0xe415b812b0f7e 0x49442a8859097e 0x16b4402862911ea)) (q (w 0x2cd40b68d290d06 0x23f437d81370622 0x2cd43c941258cbe 0x24743d380d70b5a) (w 0xe4402885b031e 0x4ae06a857d11fa 0x204a09bc28f0b45 0x106e4028d8b01aa)))) (q (q (q (w 0x4ac46cc2b910c1 0xadc5ee87eb10b2 0x350c1bf412b95de 0xc3c33e882906aa) (w 0x184c30182b7024a 0x19f647986150562 0x23642db8b350b45 0x19f609582b10cfa)) (q (w 0x1e9c2d68b35026d 0x216442d88d9031e 0x106c01c82b70fd6 0x4de19f867d0562) (w 0xae4254842317a1 0x4ae095813701aa 0x106a09bc2b90fb1 0xcfc0b687a117e6))) (q (q (w 0xae406a812b028a 0x168c46c441b8562 0x106c095816d0562 0x106e1c884908257) (w 0x12744e980eb1219 0x108c1f445a388be 0x168c188816d1262 0x1f043de849d1332)) (q (w 0x275c1b345a3803a 0x274c5b189410e5a 0x49422f849d1332 0x35c01f87948cfb) (w 0x247401fc62b019e 0x1fb443488710afa 0x19f615c867d100e 0x2e8c414c4fb198d))))) (q (q (q (q (w 0x2cd40b6812f080a 0x33c06b87930622 0x218442c857d123a 0x19f442a87eb100a) (w 0x4ac15885a30572 0xc3c01e467d824a 0x170c20386851386 0x2e8a01ec44306ea)) (q (w 0x494251803d143e 0x19f409582b110aa 0xf4c5f68b74807b 0x12744e98b7709f6) (w 0x1712187c64908be 0x1e543ba831104d2 0x18a40888147029a 0xf4e0a2811084d3))) (q (q (w 0xc3c403803f04d2 0x2f0c3ba403f824a 0xc3c3f6803f00ee 0x168c33e803d024a) (w 0xadc09581250562 0xfe15c8870807b 0x49627d84a30835 0xdaa095c6290615)) (q (w 0x4945528bed1536 0x1924251843b0722 0x1dc608426989f6 0xd9c3968c4c861f) (w 0x6c00f8015191a 0x15f4434441b8946 0x252a2d1c7ed10e2 0x180446445c38c82)))) (q (q (q (w 0x19f627b841e8c53 0x19fa464c60b145d 0x18a646486291202 0x124c24b84bb0a11) (w 0x177c1ce81288927 0x3f407d83668253 0x43c012810a8977 0x177e12d8ac8804b)) (q (w 0x19fe1978ab70dcd 0x232622982750165 0x11c246cc16f0161 0xbd46a848fd86fe) (w 0x2c045de8d789203 0x24c627184ed0d12 0x15824bcc4c507a9 0x7d4087804f00a2))) (q (q (w 0x96612c8a9083eb 0x119c14680fb0199 0xda41b584909387 0x1d240bc802093a7) (w 0x16042a74179899e 0x27fe611886493cf 0x271e4e38a35090d 0x24e250ac0c101fd)) (q (w 0x23442a6493982c2 0xa6414a81870bee 0x35442b4a1b85d6 0x6040c2856e945f) (w 0x1f0432283971463 0x140c2808c8e946b 0x201c06a88049497 0x2aec10b81dc9593)))))) (q (q (q (q (q (w 0x188c5604acd8316 0x117c315861095ab 0x2c8e1fb873e8c23 0x28d2308c65d0c21) (w 0x19043084b758b0e 0x140428183e88c23 0x27ce32e89f296ef 0x28260c2817f1411)) (q (w 0x2f0e0c2817f1799 0x2f363d68a8f0549 0x2f325e8c71706e1 0x60c16e82eb05e2) (w 0x2da25e6c17f0032 0x13ac07c4c11863e 0x34c26986b108b2 0x3e639c80d901ae))) (q (q (w 0x11c2269c04f0219 0x2a3c23c44eb8c66 0x11c260cc633099e 0x13dc5a94c6b895a) (w 0x43c365811098df 0x31e63198af88d97 0x19da644c4551525 0xbe617c825d18f6)) (q (w 0xd2a353c0d30d4d 0x30521a5c52d134e 0xb344df81d90426 0x2c1a5834f0692) (w 0x2b5a166c52d0002 0x1d74369819703aa 0x1c1437686ad0ca6 0x2b2a000c2c90002)))) (q (q (q (w 0x14ea0cbc52d134e 0x65c38280010cde 0x12e416682c91836 0x34c05d85ff18b2) (w 0x6296810f0216 0x1664312863d12d9 0xb364998c268593 0xd2e29685791579)) (q (w 0xaa225cc2bb1151 0x8a43d942a9873a 0x22a2337c201043e 0x15140d8470592f6) (w 0xde40d84545808a 0x11ca4b6c471162e 0x15162a285951a3a 0x2cca2cac0451b09))) (q (q (w 0x18944b6854506f2 0x22a414785950362 0x2cc21380ac8a8b 0x12b42a2442782d2) (w 0x219438284b91152 0x15160ba88648973 0x2992382c64913dd 0xe744e8496d81f6)) (q (w 0x16544b6439d8c8a 0x57458d497b893a 0x274624f8594937f 0x27444f7c00d0361) (w 0x1ff423e897b1106 0x1ff423e89ee92f7 0x274643289d10a8a 0x6c24f7c49d0b29))))) (q (q (q (q (w 0x127422f89ef09d6 0x2996324849493df 0x13ec27b88e90fbd 0x18cc24e845f14ca) (w 0x220c4f780450362 0x21942a2897b13a2 0x226465e8c9c8fbf 0x223c22f818711c6)) (q (w 0x142424a497b86de 0x25ea4e8c3d707b6 0x127c02287e10976 0x25ee43284b90a8a) (w 0x4444f7c0cf08e5 0x113c441816314cb 0x248c5f04acb877a 0x18cc55149238402))) (q (q (w 0xebc49181b31547 0x1e0c3ac8acb072e 0x1b401b808300fa 0x6ca1d7c59b08be) (w 0x16543ac8aa30cde 0xebc1e183970732 0x1f7c4bd845f0b36 0x219424f88650a8a)) (q (w 0x87410b834e8367 0x35c17b8298875f 0x2b42138ae28a8b 0x2b6100821f044e) (w 0x2b4213c2b70355 0x1b44e7814d0f06 0x3b4085810d028a 0x22ac40b85450f4a)))) (q (q (q (w 0x2b60c3887501aa 0x1aa428c840b0e4d 0x1bc55884370d12 0x5a408788830f06) (w 0x2144451814502da 0x89c097887509da 0x15143d280ed084e 0x61c43a80d51156)) (q (w 0x2b406c80d3019e 0x19da056c9cf102e 0x1acc2cacc990ece 0x104c15b87fd1876) (w 0x17f414088b7090a 0x61c42882930bee 0x3b443a80d51156 0xac405682dd102e))) (q (q (w 0x6cc01188650972 0xa0461988988cdf 0x121420985950e6a 0x17f445b8ba513be) (w 0x151414987a50bee 0x114020866f0aea 0x61c42887e10046 0x3b443a80d51156)) (q (w 0xac405682dd102e 0x19be43284b90366 0x121461984130b29 0x17f414088b701b2) (w 0x165614982990bee 0x2b4112866f084d 0x12e443281b30562 0x77c0818594815b)))))))) (q (q (q (q (q (q (q (w 0x1942ba81b51132 0x16b43078549055e 0x18bc5d2867708f2 0x2e9c13e85f7019e) (w 0xa4c14c8cbf035a 0x1f8416e82250602 0x205c2a287a510a2 0x1ff40c380d51156)) (q (w 0xc0607a830e80cb 0x4ba213c1690f06 0x19be5cb81ab0082 0x15143d28427025d) (w 0x1d9e0c380d51156 0x1ff43efc077181d 0x1b450588829247 0x3d445b810d1562))) (q (q (w 0x33c14b89230f06 0x109c337821f0ece 0xadc3fe8b9700ca 0x61c40b85450f4a) (w 0xac443a80d51156 0x6cc25c8865015a 0x2b6636831880cb 0x205a10fc4631545)) (q (w 0x329413144278566 0x1b8c35886f101ee 0xd3c1a482350dd6 0xa6406c814f0cdf) (w 0x109c175828104fe 0x61c42888a30ffa 0x20bc43a80d51156 0x15f417585a8884f)))) (q (q (q (w 0x8ec1658c088ecf 0x7741a381f706e2 0x1ab414186a2868f 0x442141c3710e1e) (w 0xa0c03a802f029e 0x21d461d88511146 0x19441781870366 0x228c1a382550bfa)) (q (w 0x20bc2be85fb0a7a 0xbe0c384b900ca 0x1bd4365871514d5 0x1c645ce43478686) (w 0x1c3c0db80f10632 0x7dc1b882830dfa 0xb8c178834703ba 0x14f461d8767005e))) (q (q (w 0x16c42d784270afa 0x22ac0c388511146 0x6cc43a886501aa 0x17ec25c8065105e) (w 0x2ec5fb402f8bfa 0xb2c11d86eb0d62 0x78c0ee807516e2 0x61c42888a31876)) (q (w 0xde463f43478bfa 0x109e0e8862f1aca 0x1ab417182cb16d1 0x22ac45185b30e96) (w 0x6cc43a886501aa 0xbc25c8065105e 0xc6423f84848597 0xde4229859101e2))))) (q (q (q (q (w 0x1b9c17583430dca 0xb2c1fb8ab70cf2 0xd1c13082550f06 0x21d406a88ab1146) (w 0x17dc032882f0366 0xbc44784270bfa 0xb2e43284b90b5a 0x59403681771105)) (q (w 0xb2c12d83af03c6 0x20bc4328187084e 0x223c2d684b900ca 0x13cc45b42cb805e) (w 0x8d437586b101ee 0x53c1d7834f0692 0xa6464c80d907ee 0x205c175828104fe))) (q (q (w 0x223c16587fd0342 0x61c42888a3005e 0x21d443280d51156 0x12e4032882f0366) (w 0x3c405d810a805f 0x9541a186e70dca 0x16e463c8a588177 0x109c1bc82cb9652)) (q (w 0x359453c86470a5e 0xacc3fe80bb068e 0xbc440b87a501ce 0x19dc56f82ef05c6) (w 0x22ac45185f7005e 0x6cc43a886501aa 0xbe25c8065105e 0x191c29785470595)))) (q (q (q (w 0x2ee3fe8d65084e 0x17fc39785570d11 0x2b845eb888308ae 0x78c0ee807116e2) (w 0xbbc45181a50176 0x1e9407382b30ffa 0x61c5bd881705e2 0x1ab205dc0d51156)) (q (w 0xdc45b8870f0476 0x7dc36081dd0a82 0x19d405d888f14f2 0x1ff417182ef1146) (w 0xbc5bd88170566 0x20bc06a88ab030e 0x12e40d9887500ca 0x29e429d40bb90ca))) (q (q (w 0x2dac44142cb911e 0x17cc33882cb05b2 0x1e9407382b30176 0xbc5bd881705e2) (w 0x20bc06a88ab030e 0x12e40d9887500ca 0x53c1a740bb90ca 0x2ee032882f0176)) (q (w 0x2324358816b0159 0x1dc11d87830dd6 0x78c0ee806d00e2 0x89c4478a7903ee) (w 0x21d442888a3034a 0xb62056c1870ffa 0x2b841a788830ce6 0x35445582b3029e)))))) (q (q (q (q (q (w 0xd3c17180ac8597 0x2dc40a782cb075e 0x22ac4db87a50566 0x1e94073887501aa) (w 0x2dec40b80bb136e 0x3544558187005e 0x21d4032882f10ca 0x10e2056c4b90366)) (q (w 0x2ee28d8517081a 0x135c0b584a90a41 0x24c418c84531106 0x2fdc0388075148e) (w 0x9843c18bb9029e 0x2dec42888a30ffa 0x3544558187005e 0x21d4032882f10ca))) (q (q (w 0x47c05684b90366 0xbc5bd88170566 0x219406a88ab030e 0x6cc43a8065105e) (w 0x1f5c37a42cb8972 0x2fdc15987fd00e2 0x21444518bb90e12 0xb2c3d288ab02b6)) (q (w 0xbc5bd8817015a 0x22ac0c38065105e 0x21940d9887501aa 0x13dc5c4402f8972) (w 0x188c29789e680cb 0x6ce1cb8c4c815b 0x17fc0c8845b1b05 0x118c4a642cb8a7a)))) (q (q (q (w 0x16645ac43438c66 0x84c14c4347894e 0x3141b44427842a 0x31dc50344398082) (w 0x166466186030c0e 0x1704674447f894a 0x18043e880ea8973 0x117c4748c0308e6)) (q (w 0x52279c373093e 0x29a2a3c72d0722 0x18f469240a7849e 0x3aa2abc80511e2) (w 0x27a46474671801e 0x14a2351c67d13d6 0xe1c46546cb82d6 0x5bc180876c8dfb))) (q (q (w 0x1f8c4028bdd0603 0x32ec2e48aa88e1f 0x205438784f504ee 0xae4409847d1592) (w 0x1cb624e86a28e33 0x178a09ac1351159 0xfea2f3c5e704d6 0x204a31bc63713ee)) (q (w 0x129c5a4472f8572 0x179e2f385f08ecf 0x277c18685d712cd 0x23c62228af29193) (w 0x248e324833116b9 0x11ac498c373191d 0xe7622f839d0366 0x12741ce81751acd))))) (q (q (q (q (w 0x23f631788fc873b 0x31424a84bd0c3d 0x191415440c58182 0x25362dc8c7e8553) (w 0x58c088496786fe 0x1db40b1810e92f7 0x3b452b806d0106 0x1db24e7c45f11c6)) (q (w 0x273c21984531762 0x359c68d8a4909ae 0x20224e7c49f02ea 0x22ea1cec9cf073a) (w 0x213c3ff49cf9496 0x10bc05349e785ba 0xb4e0d182d2814f 0x146a217cc450ffd))) (q (q (w 0x117c24849eb82a2 0x31fa4fbc63b0942 0x26644044a0b8b76 0xfcc1f68515100a) (w 0x20542ab88131592 0xe7440243ed86de 0x19ac2ab88131592 0x288e2748a2294d7)) (q (w 0x204c56486fb1011 0x2b2253cc66b0aae 0x19ac2ab881302ea 0x13a45f24aa3900a) (w 0x127c5b189ce9597 0x155c4098ac908be 0xf5c5c949cf8cd6 0xddc049840695af)))) (q (q (q (w 0x2b24590880895c3 0x2b8e33585571026 0x11c42a380c31241 0x201447c845f16c6) (w 0x204c56483990f5a 0x127c1dd866b0aae 0x26b440240c3900a 0x45409e49218a62)) (q (w 0x6ec6488005013a 0xd3c3ff409d8ac2 0x97429d85ad166a 0x248408f809d0316) (w 0x1c9c60d86cf0dba 0x2ef42e689e30e02 0x12c44658abd0cb6 0x200428781550a12))) (q (q (w 0xe441c38a6b101e 0x202c1cb880d0a5a 0x123426b876d1546 0x155c4098ac90912) (w 0x1a1204ec68b0cd6 0x16f401e811593ce 0x14a42a3813d828a 0x2744048a79089e)) (q (w 0x204c56484890f5a 0x201204ec66b0aae 0x123c04e8817139e 0x19ac2ab88131592) (w 0x155c4098ac90186 0x2774402409d8cd6 0x16f41d883a70a8e 0x1eb413d85ed0bde))))))) (q (q (q (q (q (q (w 0x232c2e4809d08a6 0x29ac1c38aa31016 0x204c5648397101a 0x2512061c66b0aae) (w 0x15842d6853b03a6 0x17242e188170a5a 0x2a8c4058ae31196 0xe5c4068a6b070e)) (q (w 0x30c3ff87e31592 0x55633585571026 0x55c44e81d7021d 0x2b243248b8901da) (w 0x6ee33585571026 0x6ec2a3808d080d 0xec41d38bed0f22 0x1f8c4a481550bd6))) (q (q (w 0x27422983990f5a 0x170c40b852d0ac2 0x202c57188cb0b92 0x203453583871546) (w 0x155c4098ac9072e 0x30e06187ff0cd6 0x20c2f58bcb03dd 0x6d4061859b04f2)) (q (w 0x29ac46585610b92 0xe5c406852d070e 0x19ac2ab88131592 0x2742298aa31016) (w 0x7bc0c3853c8187 0x55604182790b36 0x5540ddc1b51419 0x20c1e3836f0a5a)))) (q (q (q (w 0x2a8c4058a6b0b36 0x114c1cb880d070e 0x2b240618489013a 0x55633585571026) (w 0x17244a48ae7102d 0x9ec13a87ff067a 0x203429683870f5a 0x155c4098ac9072e)) (q (w 0x274551880b0cd6 0x278a0e9c1550fc6 0xfb40c584b10cb6 0x16f4563853b0a8e) (w 0x232c2e485ed0b5a 0xe1c53587ad1002 0x2b241cb880d0a5a 0x202c33585571026))) (q (q (w 0x135c04e84531546 0x74c0aa87e30186 0x17b42e4833c8317 0x62c40b8a4b0b7a) (w 0x2034296838703a6 0x114c551880b072e 0x204c56480c3013a 0x5543f1866b0aae)) (q (w 0x205c2de811482ab 0x281c2a38c89028a 0x5544048a790a52 0x30c245848f0912) (w 0x2b243d6809d08a6 0x27633585571026 0x2024251813d0d45 0x19ac2ab88131592))))) (q (q (q (q (w 0x30c50f8c8e8187 0x2b2440484a314f2 0x30e33585571026 0x30c40b84fd15c5) (w 0x155c4098ac91012 0x23e45d640c38cd6 0x170c51d824d0f5a 0x204c40b865d1592)) (q (w 0x201208ac66b0aae 0x205c08a8a4b16c6 0x19ac2ab88131592 0x4f66018804822b) (w 0x1e440a885190866 0x19244eb849301fa 0x1a2c287809d1592 0x155c40981150186))) (q (q (w 0x9ec38641558cd6 0x74e24f88048317 0x155c4098ac902aa 0x30c08a84e90cd6) (w 0x204c0e98ac88187 0x1e4208ac66b0aae 0x4544eb8941027a 0x30c564843d013a)) (q (w 0x27633585571026 0x30e2ec85030b85 0x2b2404e845f1009 0x27633585571026) (w 0x1a4208ac57f0551 0xbec554413d9366 0x22b445e82c50cea 0x19044aa41558ca6)))) (q (q (q (w 0x74c103853883a7 0xe545fc425d8c82 0x37c23c42a980fa 0xb16317837908c6) (w 0x250217dc27b10f9 0xf2a19ec49f08be 0x39464043b18c76 0x28c060836887db)) (q (w 0x26a2051c9f716ae 0x13ec498448989ae 0x1502246c47309ee 0x23ec2d886770432) (w 0x145c45a8121098a 0x2aa411f81510656 0x194c2468809115a 0x18bc1b788151016))) (q (q (w 0x135c23a84730c56 0xe7422f880f1002 0x12ea10cc3b11026 0x11cc300849506f6) (w 0x86422f87ad08ea 0x5560ae81548433 0x17b2246c4e91351 0x3241f2449386b2)) (q (w 0x117c2a3837b0986 0x142650e884e8987 0x55628b816502a9 0x1a2c22f864913a1) (w 0x15060da817a8a73 0x22b418f81bb1719 0x20341c3849509ae 0x13cc40a86010c12)))))) (q (q (q (q (q (w 0x27447488e30886 0x14e447e880b073a 0x204c1ed845f07ae 0xfb20ddc11f0762) (w 0x13ce3c583b1867a 0x213a0ddc2190376 0x514085453985e2 0x6ec07680cf13d2)) (q (w 0x133c0aa45578432 0x20240a8810a82ab 0x33c0dd80ed0aae 0xec410c41bb8432) (w 0x155e00b86708763 0x33c08580ed12dd 0xec43c5815d0432 0x55404e88148b87))) (q (q (w 0xec43c585c309ae 0x13ec6474155901e 0x3b438243b189ee 0x86406781470216) (w 0x6ec0aa88090762 0x127c0aac21909e6 0x1cb40a888088377 0x18ac6cc4219828a)) (q (w 0x19043d684cf102a 0xec63c581bb102e 0x1274279c4fd083d 0x19c60dd88170b87) (w 0x11cc30183730985 0xcf424883ed08ea 0x117c3d6849f153e 0x130e0dd88170c82)))) (q (q (q (w 0x127c1b983ed08e5 0x130c525833d867a 0x205c33888090762 0x189463543b18376) (w 0x1e2c267881487db 0x2024525833d013a 0xcf60dd881709fa 0x1a338c65d19fd)) (q (w 0x117c2508b190146 0x14860b585208147 0x130a351c62b0ce1 0x1a8c40a46cf867a) (w 0x205c3208809099e 0x1e2c3d6833d0376 0x127420f46cf8d9e 0x261a19ec33d0d9e))) (q (q (w 0x232c33c83490b92 0x5d4261880b143a 0xcf40dd88170c82 0x2924406809d102a) (w 0x12ec22e44c3873a 0x7d45ed46cf86f6 0x1a9a380c52d156a 0x102c15646a781b2)) (q (w 0xb441108242855b 0x90e1d984968443 0xb4630286011161 0x201c1d9c0d70f29) (w 0x1c3601483708e0b 0x1cb607780f319cd 0x1ab243ec0ef17f5 0x365a458c3250642))))) (q (q (q (q (w 0x35441848fd82d6 0xe6c62a4921909a 0x14bc57d49318c8e 0x24b24a4c5830c62) (w 0x322c107892d88d2 0x191c3ee8b290e6a 0x1ad615586b492df 0x18c414385b912dd)) (q (w 0x14bc4988d150ea6 0xaba2c1c9490b06 0x191c0e482fd049a 0x10ac509801e85fb) (w 0x18c4297883b1293 0x2ca400f496f88d2 0x261e2a7854b0802 0x14bc32380cb0536))) (q (q (w 0x119c23186150c62 0x25bc2b640cb88d2 0x14bc32380cb054e 0x20ec4a4856c8197) (w 0xa1c065861f0cce 0xa6e31886470a5e 0xa6c35a829f130d 0x32c30f82d70cce)) (q (w 0x18c4143852f0c8e 0x207417887928197 0x72457d820e8537 0x32c00e86310a5e) (w 0x83c14f8b98854f 0x18c414380c105fa 0xb5e29780cb003a 0x6942a5822b0549)))) (q (q (q (w 0xb5c669822b8c62 0x191c00e80cb054e 0x24c2065c2870a5e 0x345406587490a5e) (w 0x2f543b142a78a5e 0x73468a836885af 0x191c2b6856b0302 0xd9a17ec0cb0a5e)) (q (w 0x8ac2a780431262 0x18c4143852f034a 0x12a416b40438196 0x16dc2f28583077a) (w 0xbc1b4875f0a92 0x24c468a83791b3a 0x2f0c17e85c90ba6 0x32c318852f054e))) (q (q (w 0x191c1cf8c548457 0xe042ea8014854f 0x5e41f142d786ce 0x16dc3a9841b0ec6) (w 0x16b41ec83df1a2e 0xb5c2a785490352 0x724021820f1302 0x15542b7856b1462)) (q (w 0x32c31882870c8e 0xe5c297822b054e 0x101a021c57f0456 0xde450540cb972e) (w 0xfc447d41798c5e 0xd3c1a4867b046a 0x562115c32f156e 0x2314354415981ae))))))))) (q (q (q (q (q (q (q (q (w 0xfdc46d42a78e86 0x194c45e867717fe 0x106432986790966 0x70216bca17115a) (w 0x1eb20e0c6130cca 0x195c5e682fd8c66 0x170c3e28381970a 0x1ec21cfc6110fba)) (q (w 0xbac17e44699822 0x1f7423482fd979a 0xc7c1cf87c10e52 0x1ec400c8013003a) (w 0x113c27e8b1e873f 0x16dc2c88a8888d3 0x1ef20c2c18502fe 0x18bc58a439f873e))) (q (q (w 0x19965a887fe8b07 0x19442f98b4d0d41 0x22b411f8aa88d6b 0x252627c841e91b7) (w 0x23a221cc17f0871 0x198c38e48e98952 0x25be2328c6e8e3b 0x6ca478c59111e1)) (q (w 0x188469241b38946 0x108632184209303 0x34fa05fc59f017d 0x18841da49878c16) (w 0x106e1f4841a876b 0x2bfa4d4c5791599 0x34c69b49ad82a2 0x7e60fc82589367)))) (q (q (q (w 0x97a12cc35f0505 0x29a433f41f983f2 0x7d62bb81f484bf 0x1c02115ca690455) (w 0x15dc44642838aee 0x113c562467f912e 0x16e40658aae8e03 0x273e1398cec8197)) (q (w 0x199c4ef81191335 0x25361ba894c8233 0x45a4e8c6631aa9 0x246c50c4117851a) (w 0xe7c48d49dd8c86 0x2bc456249e7866e 0x32ec2e48b4693ef 0x9042b64a0b84ee))) (q (q (w 0x90631f861312ea 0x45423583750835 0x21e208ac5550366 0x19e220dc8770faa) (w 0x101a235c6550966 0x230a04bc0970b82 0x37c5b744b385ee 0x28362c78b5a9187)) (q (w 0x256a509c0d510b5 0x216c24e8a1982d6 0x2254255895a9463 0x216c518886b01aa) (w 0x54c427495b82d6 0x226441282dd1463 0x197c4a48d290d06 0x256c3bd8423191a))))) (q (q (q (q (w 0x284c44a84ab11ea 0x107a4a4c86b10b6 0x12ac1fe89490a3a 0x21ac42d8a13112a) (w 0x19444dd889887fb 0x23d40938d0f11aa 0xff4294816d104a 0x216c50988950956)) (q (w 0x183c4c0412790d6 0x23d4255812708ea 0x21ac509885b112a 0xc445188824824f) (w 0x13f444c890f05ba 0x35d4093895b0ef6 0xff450f8c8c87fb 0x49a1fec1270cfa))) (q (q (w 0x30d2093c3fd0946 0x103455443fd8826 0x3f45c6440f881e 0x1e4c06a87a29293) (w 0x1fec06a87ea92b7 0x292e2cc8b5a9463 0x29a631e83cb10c5 0x1e02535c4610a25)) (q (w 0x357c0e74a7982c6 0x11842c14a898ad2 0x83c645828b0cce 0x1f7432387351652) (w 0x18bc4a681790a5e 0x199e61f83be8b07 0x442551c577158d 0x2d222d2c10b0b4a)))) (q (q (q (w 0x204c4678acd8c4a 0x65c18248cf900a 0x33c5e7880b171e 0x203407683870216) (w 0x103452488bb0922 0xcbc55b851709ae 0x233c320839d085e 0x117c0dd849f102e)) (q (w 0x59419f880f067a 0x10142e34305900a 0x554402432f845a 0x5545b6881682ab) (w 0x30820aac44f0946 0x14a19ec5b11836 0xfc4391875b171e 0x203c33c8675043a))) (q (q (w 0x8761ce81bb1002 0x137410e83370d69 0x2924248880d070e 0x145c28d840d093e) (w 0xe7422f83b10912 0x8640dd88170c82 0x122412e42198e5e 0x6ec40b83b10f5a)) (q (w 0x86610c881511f2 0x8764f488430a45 0x28a212ec31f0691 0x1c5c386439d8df2) (w 0x231454c8a3f0b4a 0x101607a84868763 0x193a217c2751171 0x1664466863d0c4e)))))) (q (q (q (q (q (w 0x13763118a0c8913 0x186459980371255 0x188c2c78ac08a47 0x189e1d78c208b1f) (w 0x1d6c27086530279 0x200440781210e46 0x132c26286530aaa 0x138428b8039102a)) (q (w 0x2d9a35ac81702a2 0x1be63ff878b143a 0x2022397c2b713a9 0x1ad439789d50e1e) (w 0x6ec40246b5902e 0x1ad640b86b5100e 0x8940968a1d0cdd 0x200440781ef044e))) (q (q (w 0x1b4108858d03a2 0x205401287090cca 0x201c3ff814f013a 0x319403786a88e1f) (w 0x94c137834d0eda 0x53c33280250e1e 0x3b407d80c10192 0x1ffc0e18801101e)) (q (w 0x9be05a8211056e 0x4ec054804b0d6d 0x894067812d0226 0x1be4012810b044e) (w 0xd34036825303de 0x200440380f5021e 0x27440a858d03a2 0x12e3ff814f063e)))) (q (q (q (w 0x317402583971515 0x1ad405a828d04de 0x12e2c682b70386 0x70c35a839b18b5) (w 0x6740408ca88153 0x81402580a90f22 0x201a025c1c30f5a 0x135c2478387090e)) (q (w 0x3b40e08c011232 0x70c2c68d7318ba 0x1ad43d6804b1236 0x291a025c6b50ba6) (w 0x122435540a9804a 0x2bac350404b8096 0x1082089c61508ae 0x12c3ff812d8b0e))) (q (q (w 0x257a025c6b50f5a 0x1b9a0cec20f12ea 0x283c40341c184aa 0x20140dd8ac9102a) (w 0x2a20ddc4891026 0x2fdc1c583191506 0x59434484e301ea 0x2a418288068153)) (q (w 0x203404e88151002 0x2a6115851a813b 0x272112c4cf05e2 0x35ac04ec8090096) (w 0x130c4094227900a 0x127424883870912 0x190c40284fd029e 0x8ae04e81bb102e))))) (q (q (q (q (w 0x9be04e8a251009 0x121c182c02519dd 0x3d427683eb093b 0x13e427f8c8f029e) (w 0x8ac403831904de 0x205c025880d101e 0x6ee113809d0376 0x115c07a8d6b0905)) (q (w 0x20140dd845f100e 0x19cc167409d813a 0x145409981311212 0xab455e848702f6) (w 0x116422d82cb19de 0x6446b485fd0bea 0x2a8c64e85af0b62 0xde4405852d10be))) (q (q (w 0x138c400880f06de 0x15ec4028ac9102a 0x11f4409804b101a 0xe2434441318912) (w 0x9920c8c04b101a 0x78c2d881b71a12 0xc437b853b03be 0x1c8c54c839d0052)) (q (w 0x274400880f0596 0x11642fc85fd0af6 0x12c406885f08b6 0x2b2440a85f50322) (w 0x646244881308fa 0x644265850b0a29 0x11f4564881509c6 0x204c025880d0af6)))) (q (q (q (w 0xfc433a404b8912 0x26520c8c4cb0a2a 0x202c3178479019e 0x4c440284570096) (w 0xc12025c4e31766 0x54434480f50632 0x12c68f413189c6 0x2fe2025c09d0ffe)) (q (w 0x32ba0dbc4530106 0x86440241bb813a 0x2743ff804b100e 0x2014254821c8097) (w 0x202404e87ff0602 0x6ee0dd87e30096 0x1ffc0dd8719102d 0x2760258809013a))) (q (q (w 0x202404e8155100d 0xc40f1404b8096 0x57c11240298052 0x247c4d386ac813b) (w 0x1e9c2da8a850e96 0x85445241558a5a 0x247c32d8bbd0a32 0xd344278a2314ee)) (q (w 0x17b20ddc32902ae 0x8562de86850442 0x866227858713ed 0x27e4055851d0429) (w 0x2f4c4e885d319b2 0x261210ac65d0f82 0x13fc055421d87e6 0x3842af422589f2))))))) (q (q (q (q (q (q (w 0x14ec1fa83b0844f 0x8dc523422b8a7a 0x9be06a885884cb 0xf0a156c5031481) (w 0x11846c342cb8d9e 0x12a167c47508e6 0x1dc5464301856a 0xec610e8a98860b)) (q (w 0x1f5223ac0e5117d 0x109c546448986de 0x17c412684248987 0x23221a8c3510bd2) (w 0xa440ed442586aa 0x142e0c7854483b7 0x198c28089250839 0x14761728a6e8a2b))) (q (q (w 0x157e33987b508e5 0x163632085011711 0xb6a2fac3950779 0xb6e107833712ea) (w 0x12cc17b84cf1265 0x14409883dc8ccb 0x1a2428c8bbd0816 0x9408784e31622)) (q (w 0x2ff46a443dd82a2 0xac4025467587aa 0x1aae14088888d43 0x1ad6035805f077d) (w 0x2a6a37bc4fd13b9 0x178a37cc587072e 0xd4c294470f8f5e 0x308238cc44f0946)))) (q (q (q (w 0x1b4087472f85ee 0x248c076848f19a2 0x51400a85c1041e 0x2c843d7852909ee) (w 0xadc00781cf0026 0x1d6e22784a30df2 0x1be43ad870f0bd9 0x1e4a387c44f0946)) (q (w 0x1d6e076804b1636 0x1efc3fe8771111d 0x1e2e3b8888c8edb 0x1cbc3c487710f31) (w 0x226437e888e8f23 0x17240198aa91396 0x2c8426b85ed080e 0x1be447887bf06ee))) (q (q (w 0x1dc2019c44f0946 0x1e943fe888f01ae 0x1e6414887a68dfb 0x1cbc61087910f36) (w 0x1efc01985ad0dfa 0x113c25186f911e2 0x1e0403b81588067 0x5401987fb0f46)) (q (w 0x12c15b8b2109ee 0x293c18e835b02de 0xf4387844f0946 0x14a2019c7190562) (w 0x128c3d7803306b2 0x2fc40254033889e 0x36543ad8a06863b 0x2c4c00a8615028a))))) (q (q (q (q (w 0xcc27e871d13b6 0x128c1588a4f0f5e 0x9cc25c4033889e 0x12e406581ac8973) (w 0x6b61bb828f089e 0x1fac42c82f71251 0x1c3e147831d0f26 0x1c3c2c881ad155d)) (q (w 0x4bc2c38424835b 0x1dc43d380cf10b6 0x5b43f58859031e 0x1efc10c850c825f) (w 0x2b8406585ad025e 0x6b40b680931586 0xf5c009844f056e 0xcc431837707b6))) (q (q (w 0x1dca049c28f007a 0x32e07a87eb061e 0x1a820d6c16f10aa 0x141c1d040938126) (w 0x12a46ca8c030a1a 0x113c1eb83db0126 0x24e019800f0026 0xcdc38e8b2f0029)) (q (w 0xd42c389e48433 0x113c60184730742 0xdde1bd84a9001e 0x2892212c3931899) (w 0xddc212800f15ca 0x12a460184a906f6 0x27ec1974377889e 0x2cc05880a705f6)))) (q (q (q (w 0x113c0b7827b00fe 0x282c06540a7801e 0x219401e80a710aa 0xcc049821906ee) (w 0xc7464f88548067 0x2c3a049c7930562 0xc342e340a78b22 0x17241ad82fb13f6)) (q (w 0x9ec34f8b47063e 0x5b415b88550196 0xf443188650126 0x1c745978ba28127) (w 0x25fa049c093066e 0x5143c4876501ea 0xac45f9804a8433 0x29540b781450432))) (q (q (w 0x8660498bdd056e 0x16bc3e1808707f1 0x21ac4f184d1043a 0x2aa42e489730b0e) (w 0x1dc456832b05f2 0x135c3ba87ed0b46 0x322443482b70ca6 0x1c745358875144a)) (q (w 0x20d4254844f0962 0xf44398a550f2a 0x13442648a2a810f 0xbe61f18abb158e) (w 0x21cc29b85450d41 0xbee52a8795007a 0xdde3f687d50d41 0x10ac042817712e5)))))) (q (q (q (q (q (w 0x21aa0bbc44f072a 0x17c4348afd06ee 0xf141b78379010a 0x113c01e8177077a) (w 0x10b451241778952 0x5bc0bb82771976 0xbec17c417797ba 0x1fb4434886b06ee)) (q (w 0x15d42cd85910b0e 0x20d405b887502ee 0xf44398a550f2a 0xcdc59741778812) (w 0x86404380ab02ee 0x21e01982b90126 0x3ec25d83690779 0xd9c1de409381fa))) (q (q (w 0x1942a3801b003e 0x192425182690126 0x86622787bd02ef 0xe44076806507d1) (w 0x2143b489cb061e 0x7400c87a91526 0xbe61c284a30c92 0xda44e58c890109)) (q (w 0x1942a342fb8946 0x192425180fb13ae 0x25bc24c801a86ef 0xfe632484a301fa) (w 0xddc1b3859b05f5 0x5de1fc844f02ee 0x117c09286fb07d1 0x16442cd82f885f7)))) (q (q (q (w 0x19240bb82fb0432 0x21e019844f010e 0xdcc23984eb01d5 0x743de845f14aa) (w 0x1e443b641778946 0x2e342b485ed0b5a 0x1efc4eb835906a6 0x182406780c10096)) (q (w 0x11cc275851307b2 0xdcc4a088e909fa 0x117c52a8d9513d2 0x15540bb84a3089e) (w 0x100424985288433 0x2e340e386b50bc6 0x3f436183d7089e 0xbe625189410c3a))) (q (q (w 0xcd454385c11b35 0xbe4198c331197e 0xf5c22780fd0d86 0xcc61eb833085f3) (w 0x15543df878b0ff5 0x18d423980cf0432 0x14c41d385ad0c3e 0x23c44e085ed0cd2)) (q (w 0x73c58685690416 0x2e344eb83db007a 0x281c19882b10096 0x3ec22784670946) (w 0x155417c83d9051a 0x86615b864902ee 0x92446c8a5f0ef5 0x2e340da81cf161a))))) (q (q (q (q (w 0x119c50382430662 0x1fcc0c783d9051a 0x16442c3888505f2 0x1924251844f0aea) (w 0x5dc15b82b10096 0x14a40b68a628487 0xf642d689d70e5e 0xbe444b88990bce)) (q (w 0x128c1eb844f007a 0x90c25c86f70096 0x2e32124c1770562 0x275c30e836700be) (w 0xe5c47181b314ae 0x90c25c8cbf0492 0x6ce0bb84a3089e 0x6cc07e80fb07b1))) (q (q (w 0x23ba0bbc1770432 0x6b456141b38952 0x6cc1588d90835b 0xc3c3ba421994aa) (w 0x2362065c0cb0fda 0xadc065424384f6 0x113c031805d0486 0x1c3c025424381da)) (q (w 0x9ec04882b111e2 0xadc01e88630196 0x90c1ec80c90182 0x8643de821901da) (w 0x16b4197812e8123 0xd6c4ef85db0bda 0xac4025870f02da 0xf4431844f066e)))) (q (q (q (w 0x6b2064c8f10f7a 0x4be1ed83d70a1a 0x32647887bf0191 0x1fb443481b51aa5) (w 0xa2c07a8aaf18ba 0x9cc54380cb0356 0x216c064825304f6 0x4bc158804b066e)) (q (w 0x141c04887bd056e 0x3263de82b7025e 0x23a40e7824b1405 0x118c15b850718ba) (w 0x3ac2ab801d051a 0x6cc28683370562 0x2440648a551b2a 0x21c1eb83db02ee))) (q (q (w 0x12a019c2b90066 0x86c14c4087857a 0x32617a8c210123 0x32fa065c4cf0f25) (w 0x1c2c5f7412f95ee 0x26442468bbd0696 0x5444828195123e 0x13a45ba87610a5a)) (q (w 0x1f84394898d031e 0x1f1415b87a90f92 0x643db87d3030a 0xc7c335801d0026) (w 0x5dc181812e82ef 0x4be3508033066a 0x23dc3d3818f0fd5 0x1a14301862b0b5a)))))))) (q (q (q (q (q (q (w 0x5de15b86a119ee 0x5dc67b862b10b5 0x6b65de844082ef 0x219a10cca1310d5) (w 0xfd460b4243945e 0x1f544828abb1a12 0x1fb44348bdf0eea 0x58c4d9822a8493)) (q (w 0x24843b9852d031e 0x92406a826f1462 0x1efc33582190486 0x15bc15589148457) (w 0x18ac5948855072e 0x161c67b8d710c0e 0x266c14780390c8e 0x180c67b42b199f2))) (q (q (w 0x1a8401981770562 0x18c22980a482ef 0x186c12885ef055e 0x1cd42eb81c9058e) (w 0x364a031c5870c8e 0xa3c3f688690e0a 0x21e42968946814b 0x1bf424687ef10ee)) (q (w 0x1a142d680330f7e 0x5dc135871100c6 0xac6350812f056e 0x131c0188abd0739) (w 0x1e9c2968ac7099a 0x1f9c3f987f10f12 0x1e6a018c7bf0fea 0x63c48e87a701ae)))) (q (q (q (w 0x151c3e88744857b 0x127c1dd8b171282 0x182c30186150cbe 0x294163c8f710b2) (w 0xac401882bd04de 0x18c3df81450d42 0x5dc135820b1996 0x16b4388812f056e)) (q (w 0xcc69586850b7a 0x9ac03186a1056e 0x16b4388812f02ee 0x1c4c1b840318d0a) (w 0x13a41f9865b0dce 0x63c0c987fd091a 0x14b43d38ac7032a 0xeea0c9c7bf016e))) (q (q (w 0x247442d82b1819e 0x11f43df81930fe6 0x64c4e287ee8327 0xc40c5822b058e) (w 0x18c34285ad0b7a 0x8c41358ccb028a 0xadc38881770416 0xc609786a10066)) (q (w 0x2c6c088804d1a19 0x1fc43cc815d01ae 0x18e41e888710ee 0x1e6c1fa89051531) (w 0x17ec14080d70a76 0x63c61387b90532 0x7d40ca855282ef 0x1e24296815d01ae))))) (q (q (q (q (w 0x5dc3fa87e70fe6 0x64c0bb87ee8327 0xc4416e87bf00c6 0x292031c3030462) (w 0x17a448b85ad072e 0x161c2eb81c90072 0x9ac188828f00c6 0x9bc43440638606)) (q (w 0xc40198062814b 0xc7414c40318d42 0x16440954063851e 0x336a018c2b70062) (w 0x1f54246810b01a6 0x1f340768151120a 0x63c3e08b75171a 0x1f243f08729131a))) (q (q (w 0x6143e282b70f52 0x60c00980190302 0xcc0978031003a 0xfd438640318d42) (w 0x296a095c7a7193a 0x4be13d845302d2 0x5de3cd877b0ec2 0x1e9c64e83f51531)) (q (w 0x4bc3bc4185831e 0x5dc0c287990e8a 0x5de0698d0700e2 0x1fac0c9c49f1649) (w 0x43c0bb87890e7a 0x5443df89bf0216 0x1e5c097877682ef 0x1fbc3b18baf061e)))) (q (q (q (w 0x3b407e80fb02ee 0x63c4828184825f 0x127c2af417781a6 0x33c0bb885b091a) (w 0x1d120c2cc2717de 0x216424f84751282 0x61633281850f32 0x22340bbc17717dd)) (q (w 0x5dc44c41c9912e 0x5de0e48185111e 0x61632d833d13c5 0x14b426584c51552) (w 0x1fcc3f8848d09d2 0x5dc3fe87fb0fce 0x2f41d841778f7e 0x17fc4828bef0836))) (q (q (w 0x21e4329818f0a5a 0x220444187ef10ee 0x182430e828d02ee 0xc1205ec7bf04fa) (w 0x25840ef899714ea 0x21e4329818f1352 0x220444187ef10ee 0x194c61541778f7e)) (q (w 0x5520e4c9970056 0x1e9c1fb865b0696 0x123453681511352 0x2d0c05b81c9112e) (w 0x63c0ef807712c2 0x2ad454641558f7e 0x22ac44c89970056 0x25840ef807702aa)))))) (q (q (q (q (w 0xae3df80b7031e 0x278c03b818903bd 0x1314554865b1522 0x13a45658c290996) (w 0x223c4428653091a 0x5dc015883d111a 0x612015c7bf016e 0x14b40be84cb098a)) (q (w 0x1fcc3f8848d09d2 0xac3fe87fb0fce 0x6d43df80b702ee 0xcfc09780bd055e) (w 0x192435080310066 0x132c612402b88fa 0x1e1c64a8356817b 0x218a0aac6b1025f))) (q (q (w 0xba0bbc5810b06 0x7c40c2c54b1846 0x160429780430096 0x24b400f41c98c46) (w 0x82c1be83668417 0x7242dd85b9041e 0x175439a86230c72 0x7262c0852f07f6)) (q (w 0x2734034825d055d 0xbac31c81c9039a 0x726021804b02ca 0x16b4017865315bd) (w 0x7c40e48b03015a 0x2b6021804b0a5e 0xa2c10785bb0309 0x14bc39a81f1015a)))) (q (q (q (w 0x10c02586230b02 0x2b45e187bc815b 0x17840ce40ad82ee 0x2b415d83b482ef) (w 0x2f5440f40ad8086 0x6761558496830b 0x129c500839708ca 0x20b437981850c72)) (q (w 0x20bc15d83b5129a 0x188c0f882b90baa 0x14bc1fd85c90086 0x2b7a056c0ad0b02) (w 0x10c1da41858bee 0x219c50788828393 0xae425584a11042 0x724534852f03e2))) (q (w 0xbac0c282928393 0x21545078864839b 0x72425788568417 0xaec0568623169e) (w 0x1dc4067855e815b 0x14a20e4c18f145a 0xbbc376422b8896 0x4bb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,141574580498314734954767695205386514776083),(1,2150098844208105591415719610859524),(3,136903627808916),(6,1026920227353051177),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,2147663877),(20,468412297619251205),(21,628943061604284698473365045369),(23,17047003262),(24,139654956851321),(25,15101075577),(28,139103724535895),(30,16980385985),(31,117660697165910),(33,15504023733),(37,1474612),(41,269902968788186869195566759980),(48,1044953874766004359),(49,954848886936477732),(50,9076811514592278274198),(67,12953395252),(68,16443154556),(69,59243416400319521383055493),(72,490925348289355796),(73,70125667499476614626074756),(74,7564034360067291775109),(75,936861435589664925),(77,4422080338314117699579800034803847),(78,37782510936674313209126941),(79,140204444647637),(81,1121518367436087458),(82,1139536064412590180),(83,129757741850800),(84,2535541388632694783153534759567392),(85,981902380337037398),(86,16711999717),(87,76473118312215738227761288),(91,876630),(93,12396648917279309037584),(94,2576175538225075449395465035399212),(95,4095636594410358423596),(97,140204712845519),(98,4990076945549871644891738849583251),(100,572025875709927444),(101,954848891298914397),(106,139102516093015),(110,7822234725107067043972),(124,8214690355266556165292224770646037),(132,83015275544584),(137,77078097870489597529219142),(138,127008962781399),(139,986374640124461203),(140,8080543201828881580189),(142,122608030015634),(144,572024229395554336),(146,1108009217821393103),(147,1139537164662710374),(148,9408884439714182652111),(149,97927455969281793736343561),(150,140203236270242),(151,122106193731489567057715232),(152,3911173667720398561356),(154,572025876313808919),(155,12953346168),(156,436884902009708561),(158,13503588686185123004494),(159,423372451980943379),(161,140203236540631),(165,85771571437601),(170,21103644531931258745191346492688875524),(172,29139004432392),(186,15369691349),(187,5172618633796568188539819372413090),(188,127008962683053),(189,544992186539229222),(190,544996034964398118),(194,563009331411722291),(197,869299194304897169),(200,563017030140936269),(201,118211795460229),(202,3837377684773577949189),(203,3837386693622905561120),(204,10773348923201055662084),(205,10773348927599370608644),(206,9076770979996205891751),(207,125907236135081),(213,810742502202318980),(214,20605184110272963916698429520840228892),(215,1026915284316102788),(216,1026919682362613892),(217,123709353992340),(219,1031441425945141393),(221,4685950429615350104129),(222,1324114368627269641),(224,119687567144357779625836585),(228,4381527874628413211676686955225129),(229,51683154124822),(230,563009331411722276),(231,1035923583082487942),(233,9408839394919600980130),(237,18438074320190232779202568),(246,139102516584605),(248,140204444541154),(250,4464575992131244785671),(251,468429889805295621),(252,2150158271677774314969489882955825),(253,572010484829118496),(254,9371990951015598104741),(255,1806001728584532012),(257,56631157776391),(259,9408979023550479835298),(261,1144031967324381249),(263,102266259734690),(266,77078356093389130263961686),(268,1139537163924217958),(270,68727664648261),(271,972894630655205523),(272,105016045478050),(273,69825095983126),(274,9408852910117939150934),(275,9298118379386046562428),(277,1013428677172789393),(283,468396903785209861),(288,631425288912419899384035377314),(289,1139533865389334624),(291,869298093920936096),(292,4624919278749592553956276412530741),(299,14610298719827592028177),(300,262466260464953687277568049156),(302,123617277219031559224901678),(303,14610384306913283522592),(306,2109534022582507853443204684857350),(308,1044958823038181538),(321,164714279950016639465063052577125869699076),(322,572025876515348512),(333,954868684588818493),(336,468430992873545735),(339,119989097627480888594112530),(340,8449568166842706763911),(342,9408956492909435781240),(344,139102651064341),(354,125908376854675),(356,2040021),(357,574474001664461023261721116808),(358,4612140932571314167849),(359,73752444949312205397065792),(360,140204176105638),(361,1031448573777354885),(362,8043501078399339872396),(363,314474552821518694062750154812),(364,53332488675393),(365,631407757643117854173751951514),(374,122105418783588687242666013),(377,238715522013962260),(381,9076811512393053601955),(382,959356339216719933),(383,1098996520874295492),(384,2039860),(385,1139516821281816738),(387,1139514621721690274),(389,9335151507164829851816),(391,2751643665),(394,139100369043618),(396,6308945939),(397,65894242622850079749456006),(407,138554371768461),(409,1148524020670759074),(414,4686036001857030864941),(417,118761551470739),(418,2398355985747239239697),(419,16980582615),(421,3800484196078147936288),(424,9372008966515297099967),(430,80273342496835),(434,69827377520690),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(443,1013428127349883027),(447,1031444175731146949),(448,7859047130865517207614),(449,7268485594932174037033),(450,1026937276964839556),(454,1468220762757849094),(455,1468229558850871302),(462,32039854985043497856811012),(463,1148523470914871417),(464,1035945575865442438),(468,1148557006959034525),(469,1121523314164293729),(471,59927746158624),(473,963856087936049173),(477,139102651064468),(485,16712122581),(489,10804690952),(490,15053020595190753755202),(492,923326993851793540),(494,4612163453320041775122),(495,932334193106534532),(496,139653010940118),(497,69827377856604),(498,986377388634980484),(499,8560329672983143260247),(500,119860593524899),(502,136903493566660),(508,123709488201863),(509,9187550532977523703905),(510,69827377619015),(513,7564052382712138514580),(514,6308945990),(519,69827377635407),(520,1148557009711014095),(523,38387453479846891496267846),(526,968383332164452484),(527,15101313240),(528,1148545463832027298),(529,123709555335328),(531,29140346839060),(535,102266460979345),(539,563003284902903825),(540,896314743211597958),(547,972890232742617221),(552,1013431976445845649),(558,127008023158934),(564,17114603735),(565,68725852823612),(569,118761551593620),(570,9002984002601855721605),(571,1031443076219551892),(573,1130537661385842836),(575,140204444491991),(580,887265758219247657),(582,8523620444),(588,123709488226454),(590,2150190462048247420007042351546386),(601,68723033915421),(603,441403896880578610),(604,127557107720365),(605,968382232652865668),(608,1148538315932745878),(609,262462633281675482617090310160),(617,21441953300487),(622,136904567431383),(629,972894631594852533),(630,745559),(633,140202833805527),(643,1148544912331382946),(644,6641530497904685883424),(645,563005482315620381),(648,35737349513248),(649,125909182619858),(650,77077101642720226835669124),(654,68725651234869),(656,8302034751047790207121),(657,574473397090852727759310225545),(664,15436906723),(666,37782953708079925550268453),(668,572025876515127325),(671,1139538264174731440),(672,752167665137393734),(674,68723033800733),(675,981902929958592674),(678,1062977070777794724),(683,98966516703367),(689,4058752127206894723113),(690,1139534415213011092),(691,8560320698775210991749),(696,1148545463832068262),(697,69825498636355),(709,1098995421161300116),(710,1148538315999994006),(711,140204444524760),(714,309516142871230884815804071958),(720,2150158270771006118239077849554952),(722,15089828501748629897236),(723,68726724976693),(724,31435797894589808457883654),(725,16980475965),(729,1639370194458083372),(730,1639378441399271468),(737,140202833797333),(738,1139536611484385437),(743,1107976772160757789),(744,906210194384828244073138995238),(751,562985690569449504),(753,1144045712428351662),(755,76775497453693314849685697),(762,8560262142083846406279),(776,1148557007630540963),(779,1008911878170869847),(787,4686035980413802225696),(788,9335115469570778382486),(790,178128199131140),(795,77078208550965587410927713),(811,563003284097843253),(813,8523595835),(818,68725986730013),(819,8043753302521682133125),(822,4612172464368527114300),(823,144294180267732053650733324581469654499332),(824,9408979023553902657698),(826,67798659881706363680014104443079622673),(830,123709756735703),(831,9298194966416557285481),(834,16980476092),(836,6510272582),(846,140203706269886),(847,69827377684542),(848,1581108),(849,9408979023552426188962),(850,9999933472),(851,1769950940997263366),(852,1787965337157812228),(853,549493036447866899),(854,1751958533056086060),(855,1044943978355630216),(856,1823994134176776196),(857,1842008532686258180),(859,19948751844240868136501252),(860,3252489),(861,1139544861646839965),(862,1098996520874180756),(863,108312969494662),(864,468429892825489444),(866,3318031),(868,12886081569),(869,1013428677374091409),(870,3318037),(871,1040449725718372514),(872,3318043),(874,3219749),(875,3252517),(876,436900846203305999),(878,3252519),(880,9076694405056497369223),(881,1769972931565568044),(882,1787960941393371154),(883,1783483730447679532),(884,120897083408414749952999442),(885,1819512527466643500),(886,1842030525603495980),(889,981897982156210240),(890,14905446628855839596585),(891,1148541614467416226),(892,1040450275608494213),(893,15101288663),(895,14499618272979467206722),(896,1148545463832289456),(897,47832312840211),(899,1148555360443547799),(900,68723839295520),(902,178125984538633),(905,3252549),(906,3318085),(911,3318087),(913,14942340130748496445506),(914,262470492332655769768214151186),(915,14610298737421724516418),(917,571992890025566240),(918,32038969482774016138862596),(919,572025879400980509),(920,1044953874094424145),(923,1837513183423201296),(924,3318109),(925,80273342496875),(926,756685010740740136),(927,262472305979671133941301526556),(928,1148557008100040866),(929,22542136090629),(930,1026900988382969956),(932,116558031536260),(934,864771401797632064),(937,1134987379439861884),(940,1143994578694602878),(943,963850593599782998),(944,1035908187637710950),(945,1008886589873487968),(947,140204444647639),(948,657604719426961424),(949,1022421580360491158),(958,14905541226988472623148),(962,9335065928322052685958),(963,571992889958408224),(975,1031443076219117701),(979,544994935452770340),(981,4362461201),(985,9372008966515296960686),(989,9408974512256620175567),(995,9408956488511254487160),(997,35738288988177),(999,139101979811997),(1000,9076770979995400183955),(1002,463926291520200745),(1003,1823994134915096582),(1005,139104932913377),(1007,2751627281),(1012,1134992872366907445),(1019,9076901588234093125782),(1025,64381498707634834069553192),(1032,2454426608218125998716159524929542),(1037,2150098844208105591415721020260358),(1044,123709488226464),(1049,4464575992129231691817),(1051,1117012568181407864),(1053,1044962122311188646),(1055,1071984270032773325),(1059,3837377666631099293701),(1061,1116972980930379896),(1063,69823350931488),(1065,292763116058705949),(1079,12684615745),(1086,218257487486980),(1096,139102583545977),(1097,53330676514864),(1102,8523358256),(1104,554003234286264358),(1110,69827377741886),(1111,69825297276990),(1112,1751958533525987372),(1113,1148536666665402575),(1114,563003286044123168),(1115,51682885394454),(1118,69827377725500),(1120,972894631594729605),(1121,1098997070629675155),(1122,47831507533831),(1123,134702322122872),(1125,495453140528439366),(1128,1067421839351357493),(1129,119309897498688),(1130,140204713083068),(1131,29139809861637),(1133,69827377741871),(1134,117112082702469),(1135,74961592143371466978656376),(1136,1121531562716569813),(1137,1040450275608510614),(1138,8265123246852460290144),(1139,139104999874748),(1140,1099002018432434381),(1141,1148557009576886460),(1142,8486529217774857560160),(1143,118761551667348),(1144,15369609392),(1145,16980418748),(1146,16980549752),(1148,16980549684),(1149,262470492037476332793191841836),(1150,123709353599121),(1151,436900846740561952),(1152,562979093835259945),(1153,571992890360987677),(1154,468430988847120391),(1155,9408947493957323702462),(1156,2150190453584585897409895756611588),(1157,105015239254048),(1158,1139529467276443796),(1159,16980222140),(1160,972894631258988691),(1161,572010484829126688),(1163,1071984270166769830),(1165,140200551743650),(1167,69825498669118),(1168,68177841807427),(1171,8523538497),(1172,454896551270359060),(1173,1044961022799683748),(1175,1044953875101622408),(1176,127558852821127),(1178,572010484829143110),(1179,6510272579),(1180,35738154770449),(1181,572010485164728385),(1182,572025878327337013),(1183,274854729019115366590001463342),(1184,118761685926023),(1185,69823350833184),(1186,69825498456112),(1188,968378385436033159),(1189,1148557009711120606),(1191,76473265976262312763760676),(1192,122604070346817),(1193,130300517498940),(1194,9408947485158948569250),(1195,554002134774620196),(1196,1139514621251829917),(1197,702629719711604764),(1198,10133700616),(1200,3837377660034230853670),(1201,22542136016913),(1202,16711843904),(1203,73752998423698609201070285),(1204,65289853040595266313822249),(1205,130857454665901),(1206,1144032512986611838),(1208,136904768676053),(1211,562985691106377760),(1212,1010196854899879905402200621122),(1213,53327656263688),(1214,5839044627),(1216,139104933036245),(1217,9076798001594171441302),(1219,9335183032362355490978),(1220,292768064599228445),(1221,563000534983155732),(1223,1062977069368344687),(1224,69825297104947),(1225,68725987065885),(1227,68723436593188),(1228,1139534415213011140),(1230,9999482902),(1231,1148557009711120574),(1232,1116998268757925908),(1233,3689740663647176556573),(1234,572010484829044787),(1236,463926289976598566),(1237,9371909852130196578344),(1238,6510272592),(1239,67626274054214),(1240,9002984003701568995476),(1241,3557064723),(1242,136905574113505),(1243,68723839205405),(1244,69827176415297),(1245,69827176357953),(1246,1000287590675154024491852832804),(1247,53329870954518),(1248,130857454641328),(1249,118207835963539),(1251,631424986975536369779006291990),(1252,8302007719553615929480),(1255,1044961021591560365),(1256,140203236532443),(1257,609133602681357510002217107588),(1259,118761685827731),(1260,1117010915222388856),(1262,140202632118434),(1263,869298643609600157),(1264,21103644601263457654040081686669410348),(1265,314470321470415540720478142508),(1266,1044958823105200264),(1267,140200551743609),(1268,123709555318944),(1269,6510313552),(1270,1013430327178879136),(1271,118761551593493),(1272,436899197472735261),(1273,140204712960188),(1274,69826371108911),(1276,140204511650014),(1278,127558852305022),(1279,9371900821291441594421),(1282,495453140528439334),(1283,9408852906269715611798),(1284,139103590449315),(1287,69827377684545),(1288,9408947493955041632418),(1290,117657878831238),(1291,69827377872958),(1292,123709554925713),(1293,70126147029208501911461908),(1295,123709555400911),(1296,140202833805519),(1297,69826371133505),(1298,15101313237),(1299,1148557009844371508),(1303,1139533859148005463),(1304,756672915240050728),(1305,53332488708128),(1306,127558852304982),(1307,1324083581899038729),(1308,572010485097168925),(1309,1148557008100319422),(1310,74357719596934553157623974),(1311,342311506978865158),(1313,16980074677),(1314,1035953269560516713),(1315,19949194611137382822494212),(1316,127008492937429),(1317,136905574064343),(1318,1098996520874295444),(1320,8560329700476840444040),(1321,9002984002601855918237),(1322,123709353894045),(1324,1144034165945630846),(1326,140203236565190),(1328,1130537661184376980),(1329,968383331761438748),(1330,972894630653984776),(1331,16912310332),(1332,16913473660),(1333,125909182669013),(1334,1144052852139499615),(1336,436884902143926289),(1337,118211795656861),(1338,69827176046639),(1340,1134986279256858657),(1341,9999482888),(1342,119688342092277903713206338),(1343,1108013067185807526),(1344,7859258840735571787910),(1345,563003286044024861),(1347,106115355779234),(1348,591805464962388550286618984615),(1350,32038895664264827462058000),(1351,959366236432547868),(1352,32039854998555396720312336),(1354,9002970490152968298644),(1355,118211795656837),(1356,342311506240749574),(1358,76473118393303624419164336),(1359,1108007568553975958),(1360,468430992672219143),(1361,544994935452770372),(1362,122060287959175),(1363,32038858743756181790359570),(1364,69827377872990),(1365,468430990793400358),(1366,1135025313731870844),(1367,15369609380),(1368,139652338819167),(1369,1148555360443285679),(1370,468430992873758767),(1372,9297861653862831333392),(1373,486445391383175204),(1374,3837386691975785865248),(1375,140204712829133),(1378,1148545463832150192),(1379,486445941273698372),(1381,8523620432),(1382,140204444418261),(1383,4575283464424686755886),(1384,8523702366),(1385,10404369013426366930965),(1386,1148554809748267224),(1387,139653010940109),(1388,35738154803217),(1389,69825297129531),(1390,1148538315999994054),(1391,563017030878896181),(1392,1062963875027329157),(1394,1035950524204638342),(1395,1148557009173708962),(1396,122604070322238),(1398,17114833125),(1399,16980590821),(1400,1148544911525945506),(1402,69827377766429),(1403,16980082861),(1404,1098998719897436308),(1408,53332153073729),(1410,9076770979996407218326),(1411,130857722839121),(1412,1148557007496159389),(1413,7969952820925654245509),(1415,129757943177392),(1416,563003285842878496),(1419,1098997070630109317),(1420,1121515068766961797),(1421,29139205857302),(1422,140202632265903),(1424,15101313239),(1425,269902968640626434001976442908),(1426,118761551274117),(1427,123709957578897),(1428,135255434215631),(1429,544991084745760809),(1430,5839020054),(1431,140202833731774),(1432,139103322153165),(1433,70126147096801536703266948),(1434,139104060186781),(1435,1139548161054351517),(1436,69826371084375),(1437,8560329705424709935237),(1438,1139548160517644476),(1439,1062977070777933988),(1440,139105000128717),(1442,9076770979996205965462),(1443,8523726935),(1445,47831507435527),(1447,136905574113496),(1449,9076798002144061571207),(1450,53330676531248),(1453,1121530463204942039),(1455,14314894102872073764880),(1456,270245116848013317),(1457,139102651064525),(1458,1044953874698895496),(1461,125909182619796),(1464,4362584112),(1465,140201759989950),(1466,15503482966),(1467,1148540514956050595),(1468,1071984270166909094),(1470,62871706577752443885592712),(1471,572010485164728352),(1472,436884902144081949),(1473,53332488675360),(1474,53330676531260),(1475,1107983376009314367),(1477,170158797597617918186886011465999340421166),(1478,968378385436033174),(1480,122601385541654),(1482,69823350874141),(1485,1777731),(1487,2576128491667288936085707345477676),(1488,71637415128356456358346950),(1489,119860996194508),(1490,124808865546388),(1492,88859885128367218314510342),(1493,123709689569415),(1498,981897982156013608),(1499,262463237818372264576912957446),(1500,5839003656),(1501,140203236565207),(1502,53332622811168),(1503,68723839320093),(1504,1842008535035191302),(1505,15369674915),(1506,562985691710226461),(1507,122601385639958),(1508,8523358268),(1511,125908511531156),(1512,224305472905220),(1513,140204712976574),(1514,572025879535558743),(1515,125908377288852),(1516,69825498456124),(1520,1071984268623061157),(1521,32038674249289998237229062),(1522,6510329936),(1523,1008926177124515936),(1524,139104194724045),(1525,262470492037476332790507159556),(1526,122060287959187),(1527,454892702778335252),(1528,116558701961237),(1530,8560329674632410701911),(1531,5839003668),(1536,9408965508355497230498),(1538,959382182505652357),(1539,8523538514),(1541,9371909829592087273534),(1542,140203236565158),(1543,1342316552),(1545,1099008066820260036),(1548,527425932573040667241065750621),(1549,468429893160902701),(1550,2150190453584401461496005454520324),(1551,119688342114800850189107244),(1552,69827377856572),(1553,572025878662881333),(1555,454896551270432809),(1556,572024229798355023),(1558,69827377504309),(1559,32947139744644019507281964),(1560,123156644495424),(1563,572025877991931983),(1564,563017030409134125),(1565,3837314625581896466439),(1566,35738289086493),(1567,14631444613),(1568,105561505751093),(1569,3726535066004918345748),(1571,454899300049461268),(1572,32989308690452),(1573,1044958823105216708),(1575,1040450275138650308),(1576,139103590686896),(1577,32040297616812779986280454),(1579,468400752277233669),(1581,140203236311206),(1582,1148522370530853014),(1583,1148557009173708864),(1584,9408641212894684561472),(1585,139103590449316),(1586,1783483730917580844),(1587,292758717542432797),(1588,139103723774005),(1592,140204511649982),(1593,21103604058727170984022080847278866470),(1594,140204511576257),(1596,986405429537317012),(1598,139103590449321),(1601,8486511172590022500448),(1602,69827377356839),(1603,68726724984883),(1605,1135026966690889852),(1609,67623992074276),(1610,14905446628856040955950),(1611,6198808639032118452264),(1613,140204444541144),(1614,468430992873914404),(1615,5838708756),(1616,562985691710447648),(1617,9999933505),(1618,17593662578695),(1619,2150158270771006118245676999884844),(1621,5838905373),(1622,88859885128368867581952006),(1624,98531217871284160153518086),(1625,77078245480481431196590214),(1627,1148547661311639727),(1631,106115691282594),(1632,103914654392385),(1634,490925348289396781),(1636,572024227247915055),(1639,1117015860944035927),(1642,9261310487120478986302),(1643,572013783364026447),(1646,9408956494009484279928),(1647,9194627137),(1648,9372062950879570616385),(1649,9150598490336890830968),(1650,1112516666678870180),(1652,129757943013552),(1653,574473095302142208667154956464),(1655,262474421489161483201370275844),(1657,722987208486467894123423760388),(1658,292768063793922065),(1659,1139544859096760482),(1661,74961259836229473207877752),(1664,65894242622850078675615876),(1666,136902083084340),(1667,53329065590801),(1668,53329065574417),(1672,1148557009107083426),(1674,1044961022799421573),(1683,1148557008704020642),(1686,122106193731507160049205289),(1688,1103503969194827933),(1690,1148557005885292701),(1692,1062977069368320165),(1693,1139544861982810300),(1694,136905574121688),(1697,1062973221010538656),(1698,1071984270166769855),(1701,35736879530001),(1707,138001461330070),(1708,1139544861982875836),(1709,1148557008301629621),(1710,292763115857379348),(1713,1148557009912398040),(1718,124809201172684),(1719,139104999989436),(1720,16980402364),(1722,123709958062285),(1723,572010483352510493),(1725,1116971880478482441),(1726,47830903455763),(1728,2150185501824687082370019671310342),(1732,1139529467276009619),(1734,122105418783588687511167017),(1735,1107989973079081011),(1736,810733704968315012),(1737,4464598510126361813012),(1742,127008962683044),(1743,1067409743313969188),(1745,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c20c2c1850529 0x351431b426b8c32 0x36006804a84df 0x9f631c83cb10ad) (w 0x113c25786f901fd 0x2192008c00f0022 0x18e4470860503e2 0x207207fc9b50b0a)) (q (w 0xf1c042816b0a12 0xf6c2948385028a 0x1a2c227841f0a1a 0x1a415d82b9056a) (w 0x15b453485d5072e 0x1814310864d1076 0x4431c88e1015a 0x46155858501fe))) (q (q (w 0x26d2042ca0f0fc9 0x2072008c27d0022 0x18e42c288e10416 0x12bc64d87db14d2) (w 0x238a056c2b904fa 0x2b45ad84a50c0e 0x462c2827d0022 0x218c4328bd510a9)) (q (w 0x17240f886210c4a 0x1614008860507f6 0x18e41d5819c815b 0xe5c2b740ff8022) (w 0x181c31c864d01fe 0x2b605685850c0a 0x129c431803910a9 0x2d3c15a86390796)))) (q (q (q (w 0xf2c42a4039815a 0x2b45a784a70c72 0x9bc1c3848681ff 0x3d427185850ba6) (w 0x219207fc01101fe 0x3fe31c80ff0796 0xe407f8c2311a5 0x12c0568b4f0572)) (q (w 0x46008864b056a 0x37201cc415017d 0x238a056c79301c6 0x38415240938126) (w 0x13640e540dd8512 0x117c250847081c7 0x255c56f40ff8c4a 0x10ec5d5831a833b))) (q (q (w 0x5468041cb8886 0x1f9464b87fa83e3 0x207c17887948417 0x5ae0b5822a84df) (w 0x21520f8c01b03e1 0x19da115c4ad094e 0x193a13ec2f5198a 0x118c0e542898c42)) (q (w 0xde45358513078e 0xaae2808bb48397 0xad631d87f70c9d 0xaf60b4827b16f9) (w 0x12a163c49f1221 0x239c3f542f99832 0x190c32e87a9040e 0xc6407a83dc840f))))) (q (q (q (q (w 0x81c3fd87f5060b 0x16342a3431b89c6 0x1cf407d89d7058e 0x117c24f8941164a) (w 0x1a8218ec7eb0f52 0x1e2410387fb0cca 0xc6c3f64207863a 0x1baa103c7fd040e)) (q (w 0x180c530431b8fae 0x81c01987ee863b 0x1fe2103c2b90ff2 0x1fea198c2b90066) (w 0x1fe434588ad0062 0x24a19ac2070572 0x10cc01585870df2 0x1ea419a8acb063e))) (q (q (w 0x13a415c87f90d16 0x117c10383310fde 0xae3f58175093e 0xac3f683051461) (w 0x13a415c87f90fea 0xae10383310fde 0x2b2a198c58716f1 0x13a40dd43358866)) (q (w 0xd4e313877c8377 0xaaa1abc0e51005 0x1ea406186a3157e 0x138c18242ab8c82) (w 0xe8c4c788ca86b3 0x1c021c2c387074e 0x10241c643a38b0e 0x39e073804a8757)))) (q (q (q (w 0x12721d8cbf70fd9 0x133c4c543b58632 0xf762568acc87b7 0x1faa1f9c4c50a2d) (w 0x1f9461187fd07ba 0xfee3fd83010572 0xec2200c62f12cd 0x81c28f87e509fa)) (q (w 0x35442e43b18d16 0x35c6ae4415913e 0x84c649441b82b6 0xb9c1d7834f15be) (w 0xebe14f81ee8427 0x107e06380c1140d 0x12a189c3130095 0xa3c07542a5854a))) (q (q (w 0x386070804a81d7 0x12a14ec29d0095 0xa7c02540e981d2 0x1096319804a853f) (w 0x12a216c6310095 0xa1c02542b38566 0x6860d0804a850f 0x12a0d2c1a50095)) (q (w 0xa3c16041a98352 0x6ae14781aa8583 0x12a0d8c28f0361 0xc5c02542a38546) (w 0x10ee463804a862f 0x12a183c3070095 0x1d0402540898112 0x112e460804a8883)))))) (q (q (q (q (q (w 0x12a232ca8f0095 0xa3c599449394e6 0x12ae54b804a893b 0x12a258ca810095) (w 0x301402541ed83da 0x142668a804a89a3 0x12a286cd5b0095 0x290c02545139a4e)) (q (w 0xc5618a804a8a6f 0x12a2a5c28f1b21 0x13ac02543438686 0x87e10f804a89d7) (w 0x12a2a9cc790095 0xa3c2ab40438086 0xa3e14785228aaf 0x12a06ec0dd0095))) (q (q (w 0x89c025452391ba 0x2b6056804a844f 0x12a2afca530095 0x4442d404b875e) (w 0xd5465b43af90c2 0xb74152435593be 0x16062518a508ad3 0x128c4f68ce30a51)) (q (w 0x19044c145839052 0x976171825c8b0b 0x22ca2c6cb2519f5 0x352a2d1c45f093e) (w 0x1f5c6be41238246 0x1df437388c50d52 0x319c3c387430646 0x35f22e3c15f1702)))) (q (q (q (w 0x212415345d581a2 0x37c1ec45d58baa 0x101c3c6803b0bc3 0x30844c585ad0992) (w 0x1782264c0cf0f62 0x170c41745e1964a 0xec20385ad0e5e 0x20b41b984eb0886)) (q (w 0x1ec42f0878d16c6 0x128c22f89410366 0x13240da8c728bff 0xc7c19585b1055e) (w 0x20942bb88ad0e5e 0x135c1c38397105e 0x2fb43e880c1083e 0x1e3417b85ff07b2))) (q (q (w 0x20ac3d8882d0bc2 0x19240ba88231032 0x2d8c22183eb1282 0xdcc27583ed0366) (w 0x117c47486090946 0x1fe42bc8968883f 0xcc4458895056e 0x13ac1f6817505ee)) (q (w 0x1f441cb845f06e6 0x13260d986490946 0x13242ffc033114d 0x117c1b983ed16c6) (w 0x132401987a08993 0x117c1b983ed058e 0x212c59287a08993 0x128c22f89410066))))) (q (q (q (q (w 0xae42ff460b8572 0x15d44b445ff807a 0x222c15b89e50ff2 0x182c25582f702ea) (w 0xdec23980350bfe 0x117c4a080331096 0xdda2ffc2b90946 0x13262ff801d0992)) (q (w 0xaba2ffcbc91151 0x5241a4831f0a82 0x2f243d2888f1132 0xb1c1f687e90bfe) (w 0xe5c5b18373083e 0xddc14684fd070e 0xd0c5f689d701f6 0x5d422f84a3003a))) (q (q (w 0x22aa07dc4c90c92 0x1e8c0a489030b86 0x2d8c4a087dd0bc2 0x128c1b984eb0366) (w 0xb1e264841f08be 0xec20385ad0309 0x13ac17580cf0eb2 0x13aa01dc45f06e6)) (q (w 0xb1c01d8373185a 0x6cc264841f0b86 0x117c4a080fb0886 0x19f400a403b8946) (w 0x117c32481250946 0xbf44e941258076 0xca4456884f09ae 0xbec1b342c7829e)))) (q (q (q (w 0x1d6416387531332 0x1924092874d0b86 0x1324251845f1282 0xdda01dc03b01f6) (w 0x140434b40fb803a 0x1c9a092c6410cc6 0x404163c6a9177a 0x10c00642fb81b2)) (q (w 0x24c135874c8687 0x161c25186f913ae 0x1bcc22487b1072e 0x199a049c4fb09ee) (w 0x16e4609426b86de 0x4b440f437586ea 0x1a3c43a85b505d6 0x314c3a8823d0476))) (q (q (w 0x13c60e86b310d6 0x21b40f189610052 0xa042fb88350f82 0xfd414c8c1b04fe) (w 0x63c5f785fb0a7a 0xa63f68d930afa 0x16ca114c2290355 0x19e456f823d87ee)) (q (w 0x48447d437785d6 0x165c0d0854c87db 0xbac3428872883f 0x8842f4444385ba) (w 0x54c3ba44c9933e 0x169c0c7823c82a7 0x2f9211ec1f3132e 0x2aa2a0c4d70866))))))) (q (q (q (q (q (q (w 0x18bc1bc88f115f2 0x165e68480cf10aa 0x16ce43986650f29 0x16ca2dac9f30316) (w 0xc0e3e0830313be 0xc0c2cb85b50ee9 0x1fb42bd82488b2f 0x4440eb80288b6b)) (q (w 0x28142da818b0766 0xd6c0a2859710d2 0x21ac350857b0606 0xcdc2e485d90ba6) (w 0x168468340298fda 0x1dd421a84c500ee 0x62c0c885190a2e 0x19941ad8795028a))) (q (q (w 0x20d443686a10606 0x21cc32887ed066e 0x1a744cf869909ae 0xa632183370052) (w 0xc0c16d84bf0a09 0xa2c35089dd0bb2 0xa454382731422 0xa643386430f82)) (q (w 0x33c1248bd710a9 0x1fb42bd87751a12 0xb744a983548493 0xcdc3e0818b0a82) (w 0xb6e26b89930f2a 0x219c16d82490d41 0x1a643288615163a 0xcdc01980290bb6)))) (q (q (q (w 0x4b443542498c86 0x176c62f88730492 0xcc3e080290402 0xfc40f82b7103e) (w 0x8b40234029903e 0xf6a01fc1a70aa2 0x1dda023c8a705ee 0x3aa116c79702b2)) (q (w 0x11cc30c84630ace 0x16441bc862f08e2 0x1f45b2801a8493 0x118424e836b06ea) (w 0x11c43cf88c30c32 0x16441bc862f1786 0x10f415442498492 0x118c0f8849d06d6))) (q (q (w 0xaa62c883791786 0xb6e00d843d0be9 0x87c5e1836b09d5 0x182181c3790492) (w 0x112a16dc2db088a 0xc0a1aac5090c32 0x9241aa837905b6 0x92427542db8b22)) (q (w 0x92616d846106f2 0xb6e0a6814b0eed 0x21fc3bf8d090ff1 0xd560738bd68607) (w 0x1e0a1d9c9ad0051 0x26ac684877509c2 0xece50d85190766 0x1e041edc9630ff5))))) (q (q (q (q (w 0x11845eb80cf0766 0x114c0a8859106f2 0xece124849f0866 0x35b449582290a91) (w 0xde431783b3187e 0x8a621e84450b22 0x7c645836b05f1 0x10f42228c3f0036)) (q (w 0x112e4b187888767 0x2ae422584cf07b5 0xecc2a980cf01ce 0x2f0c4f581510452) (w 0x8a6229843306f2 0x1dc0b18a7b17ad 0x15243f687750c32 0x18bc11485b701aa))) (q (q (w 0x92424f859106f2 0x209c1ac422988a6 0xf6e01482b70767 0x286c225c0cf17ad) (w 0xde42c883db0a0b 0x8a40d08249093e 0x141219ac335005e 0x112c14c43db86f2)) (q (w 0x150648d86988a0b 0xadc36445519786 0x17942a88ab10a32 0x3394495854d0c26) (w 0x114c2198591066a 0x127c1bc8229033e 0x58c3ba419f8492 0x253a19aca7901aa)))) (q (q (q (w 0x318c20f8549030e 0x16441bc862f0b6e 0x107c2718872883f 0xcd411484330a32) (w 0x92424f8453033e 0x118c23081f0833f 0x112c50d8c308453 0x22042c88379066b)) (q (w 0x10f4114819f0486 0x924254849f088a 0x1f7c3f7441f8566 0xd543cb45518eee) (w 0x1dc2258c0e86ab 0x67c22987770fde 0x12a4222843d0452 0xcd20cfc41f0492))) (q (q (w 0x127c12188810b22 0xcd612484a906f2 0x20840258253136d 0x1f41e0808700d6) (w 0x2f5c26880e10ec6 0x924254859106f2 0x21e2b4867a8097 0x90c440819f0095)) (q (w 0xcd412484a9093e 0x924254833506aa 0xcd617585048097 0xdd416982a90341) (w 0x12c30c84611256 0x220a025c5910c5e 0x10ac600848109ea 0xfc1e083870852)))))) (q (q (q (q (q (w 0x1274147837503e2 0x1864231846108da 0x18bc5e1861508ae 0x219c0cf859106f2) (w 0x924254804b093e 0x3944e781aa807f 0x16442a2879717ae 0x12c19a8821033e)) (q (w 0x127c1218881007e 0xa3e12484a9030e 0x22dc44184d712a9 0x20842fe80f5180e) (w 0x219c5e18335052e 0xde42a685bb19ca 0x90c440828f0b22 0x12a401f844b093e))) (q (q (w 0x19c65943358492 0x1b413d80b10782 0x42c0868821028a 0x154443380f517ee) (w 0x1aa460f855c86ab 0x194c2d386ab1212 0x6240c683551106 0x67c2258b4b066a)) (q (w 0x339401f887b1072 0x24ac29586131906 0x16441bc854d0b5a 0xa3c6ce887910ce) (w 0x90c440804b0fde 0xfe12484a9093e 0xf0402f805d055d 0x127c66f88668097)))) (q (q (q (w 0x1b8202ec2490952 0x44c258405f80d2 0xe1c02f83a10bb2 0x246c410805d0782) (w 0x2f0c02186a1050e 0x219c0cf859106f2 0xfc12484a9093e 0x16ec0d2854c80bb)) (q (w 0x1a4321805c80d3 0x1761bc8591007e 0x127c43386a10c2d 0x12a402e8883007e) (w 0x2ca4114403f8492 0x44e306890680bb 0x19ea0c4c4610551 0x21b40dd418d85ba))) (q (q (w 0x2b942ec8112851f 0x16ec69c854c8553 0xcd60cf859106f2 0xf02025c05f0095) (w 0x6fc03e825100ce 0x83c0d585db04ce 0x12c30d828b1256 0x190c0cf859106f2)) (q (w 0x19e5e183351236 0x7941e08439055d 0x16441bc81ab03d6 0xcd448d8643033e) (w 0x127c0338a151786 0xaa41d041bf8492 0x79c55981ce83cb 0x186c15781e50782))))) (q (q (q (q (w 0x28540df892b0c26 0x127c2c8837900ce 0x246c321819f0492 0xf02033cbc3066a) (w 0x10401a892b03ca 0x16441bc8067001e 0x246c0cf8249093e 0x5da033cbc3066a)) (q (w 0x2f0c19a80670a5e 0x92423685910c5e 0x5de4bd876880cf 0xe1c0dfc9a5052d) (w 0x52c08841e58b66 0x7941e081b700da 0x127c067819f01be 0xbc2db81870492))) (q (q (w 0x16ec0d5803f00ce 0x24ac02083790a92 0x5da0f2c62f0b22 0xda41e081b700da) (w 0x33c0cf8bc303ca 0x15242dd81ab007e 0x24ac020862f06f2 0xadc40f41778b22)) (q (w 0xe1c0df887307b6 0x6ac0bb807d0782 0x10401785b70b76 0x18bc4958549030e) (w 0xfc0cf859106f2 0x127c033846d019e 0xc7c60541778492 0x21cc06f875f0096)))) (q (q (q (w 0x18340cf85910b66 0xbc4a780410c36 0x92424f8067007e 0x5dc2a18379030e) (w 0x2f843b581aa836f 0x22dc2e4831f01da 0x6dc270868d0d22 0x67c2c882970bee)) (q (w 0x1040c38177019e 0x6de01f8067005e 0xf8c06480bd17a9 0x19942d387a50f36) (w 0x28e410182c6837f 0x225c3d184e102ba 0x10240df889f1156 0x16cc1c383a112fa))) (q (q (w 0x8c01a80e50782 0x1462011c0cf001e 0x4440fd8bbd1b46 0x138418c815d1472) (w 0xc7c4578c0682bb 0x1e8c06f836d0096 0x225c270820302ba 0x33c439889f1156)) (q (w 0x20ba0aec61b0c1a 0x79618f8cbf1816 0xdb406f81bf0b65 0x57450d81e50096) (w 0x16b42dd8b9b0046 0x14bc0db8c630a9a 0x19c0bb860d0c36 0x16441bc8bc3019e)))))))) (q (q (q (q (q (q (q (w 0xfc0cf8249093e 0x2f42b186ec8047 0x131426582f507aa 0x169c1f18c210af6) (w 0x21b4439886b0fda 0x30040178b9b126a 0xf041c38ae50856 0x1024594800f006e)) (q (w 0x68c2d685b70b76 0x185422b82290312 0x24ac2a483750c1e 0x2f0c0118ba517ae) (w 0x127c2c883790c5e 0x8e01f819f0492 0x1e8c033c1230b8d 0x227c3fd882d0f02))) (q (q (w 0x52c50b851710e6 0x5cc21882d50b92 0xf8403d805b0132 0x246c1e0802f1562) (w 0x12c1ca8b9b063e 0x118c11485b706d6 0x15241ba85090c1e 0x2f5c2a982b31256)) (q (w 0x12a43178bc3174a 0x1644034803f033e 0x8c14386a106f2 0x12a017c249093e) (w 0x249c45586431236 0x2f0c4398227105a 0x1a40cf8249093e 0xa1c35083790b22)))) (q (q (q (w 0x356202dc02f0046 0x16dc63185490546 0x8c2c883790c5e 0xa7c0174099805e) (w 0x2a0c3d240bd8046 0x246c55881e5115a 0x24ac1b6804b063e 0x26402d80bd19ca)) (q (w 0xbc07380e101d2 0xfc0118069050e 0x16441bc8bc3033e 0x22a2011c249093e) (w 0x12c18f891b1816 0x1a4254887f1786 0x127c011837919ca 0x24ac30d8249095a))) (q (q (w 0x63406e402f8b22 0xfe30c82f91096 0x18bc01f80e9010d 0xbe42a685ad0c36) (w 0x12b4011887f005e 0x18641bc82490952 0x244a017c5911256 0x1dfc2a088a902c6)) (q (w 0xbc21984530bca 0x3394495854d0c26 0x21c4254887f1786 0x92424f84ad0046) (w 0xbe1bc859100d2 0xc0a01fc6a11055 0x10f41148bd7019e 0x8c2548453088a))))) (q (q (q (q (w 0xbc0d08249095a 0x127c16c887080b7 0x12a4256802310fe 0x246c67040878492) (w 0x183c231884b0096 0x133c3d080e717ae 0xa1c254887f010e 0x12b424f887100b6)) (q (w 0x8c034802f0352 0x2f0c1bc85910492 0x9242568023007e 0x2f5c1518686805f) (w 0x152430986190c5e 0xbc45385b718c6 0x8c2c883790c5e 0x442017c249095a))) (q (q (w 0xdd4114403f9af6 0xde43178bd7174a 0x62416982c080b7 0x1a945eb8ba506ea) (w 0x127c43883790c5e 0x12a4256887f02ca 0x92401188d3005e 0x21e63e830a80d3)) (q (w 0x26b204cc2b700d1 0xd4205ec04b0866 0x22a205ec0bd066e 0x37618f83370d3e) (w 0x183416280bd1095 0x5e42dd85490c36 0xde42c880990356 0x21c401780690c5e)))) (q (q (q (w 0x8c254887f093e 0xaba05ec249095a 0x2f42ab854b039e 0x1524306861b01ba) (w 0x2f5c10081790b76 0x127c438849d0356 0x16440348087114e 0x264017862f06f2)) (q (w 0x21e0118249095a 0x2b944aa89351151 0x10f459483c1070e 0x2e9402d860f08ae) (w 0x1040d3803717ae 0x2f0c0348087001e 0x12a443f859106f2 0x127c256802310e2))) (q (q (w 0x114c01f400f8492 0x21fa01fc04b006f 0x12a4256802302a2 0x176c54440418492) (w 0x22a4199869918c2 0x3043d084cf16fe 0x22a2025c33f01be 0xd45bf83c11966)) (q (w 0x1e842ab80eb099e 0x32fc01f403590e2 0x12c01a80e51096 0xdc3fc80cf10e2) (w 0x12a443f8bc30082 0x229c6ce8ce5093e 0x16ec30d861318c6 0x24ac5d280cf0a9a)))))) (q (q (q (q (q (w 0xbc1bc8591001e 0x8c12484ad0ff2 0xde1758184806b 0x229c017803511a6) (w 0x924256802318c6 0x2e94067854d0b5a 0xde42c8800f1256 0x2f02007c069056e)) (q (w 0x4c2011c5a5118a 0x307414b402f89da 0x12a4228403583aa 0x1061a98348807f) (w 0x249c025c02b0fc9 0x1a651087fc80b7 0xc7c4938b2f0ff9 0x28c401587e5177e))) (q (q (w 0x21e3c4803b0fda 0x21e043816d0845 0x28c4043808500d1 0x1f92034c03b0fda) (w 0x28c4329802b1376 0xec2042c03b0fda 0x13e45da81b3019e 0x2143fe844f144a)) (q (w 0xc12034c4a900d2 0x1fbc51887f509be 0x144359408580d2 0x3d42438025021e) (w 0x145c5de84c507aa 0x28c43f387f50632 0x16c10387e502ca 0x16e04280690fde)))) (q (q (q (w 0x16a042c1a50549 0x16e03487ef09c6 0x1fba043c43504c5 0x1f9204cc0690cca) (w 0xa0c3f840bd8e12 0x1cf40128477016a 0x2d4c3f980ed06ae 0x1fd45248193153e)) (q (w 0x1fb424f845f0fce 0x21c0fc40dd80b6 0x135c1f98519177a 0x2f435686ef01ba) (w 0x195c1a782350426 0xbac04c878902ca 0x1ff410386410fca 0x1a43f787e70fea))) (q (q (w 0xfb2043c05b0fda 0x132c2628217050a 0x2b7c0b28cc9069e 0x26632982eb117a) (w 0x12a05ec4db07e5 0x1a43f780870132 0x196a025c7f50fce 0x12c350408789d2)) (q (w 0x16c24987ec81bb 0x1034541404b8096 0x19e432a851b013a 0x1e241058123899e) (w 0x3743f281650096 0x19ac03487ef0fce 0x1f9c3fa81ba8097 0x16c15587ec81bb))))) (q (q (q (q (w 0x1fba025c04b0ff6 0xac3f2806901ba 0x2602015c04b0ffa 0xac3fc804b8c7a) (w 0x18f42cc88e080b7 0x1fe402d83fb0fde 0x1645f1402b8056 0x16e16f8c4880b3)) (q (w 0x1faa034c86f11e5 0x8cc450402b8056 0x101c2a340dd94ea 0x27a452c4131875a) (w 0x52e251867d1052 0x21c20aec4f7106d 0x1acc5e841738066 0x55646b815482ef))) (q (q (w 0x103c2e584f1082d 0x616251845082f3 0x218a0c4c2b30055 0x1d4088418d8196) (w 0x6864828154833f 0x18842cc822b1a79 0x69615d802a8347 0x21d457786511371)) (q (w 0x135c01e881f15da 0xf4427881e834f 0x6de16e8aed10ea 0x69e22481a70a49) (w 0x2ac6a1842f02a5 0x2bbc32f8661034e 0x16dc01e881f0f82 0xf440f8cc1036e)))) (q (q (q (w 0x1a3a055caed10ea 0x23ca0a9c5ed0b92 0x94c44e40ab8156 0x97453a872a834f) (w 0x2f439183d50082 0x1063298167086e 0xaa0b3c02910e9 0x138c42b41b784ee)) (q (w 0x2b145b98be6837f 0x198c3e28af11382 0x174c31f83370d32 0x242c4e041e58b0e) (w 0x63c0ce41e78d32 0x7ae2eb8330833b 0xa100c419017d 0x1341a4841b046a))) (q (q (w 0xba4088810b069e 0x12a4592404d81ae 0x16bc10e8aa2840f 0x3b40da8b8c8417) (w 0x8ae5b18748844f 0x2cba119c03b0e91 0xaec3ec4249873e 0xae4019884a84a3)) (q (w 0x8cc507875e84bb 0x9761b3825d0f62 0x289451084f907d1 0xa8e254837306ce) (w 0x18ac3ec85991a79 0x1d6412e87dd01aa 0x8cc3af84a90546 0x3212ec74906ce))))))) (q (q (q (q (q (q (w 0x16ac1a742a38faa 0x94c13b87b102ca 0x9de1b3825d0ec6 0x82413b859b0f65) (w 0xd9c3b08aa30b5a 0xd9c3ee874506de 0xdbc3b082a30056 0x1d7c3a486110e8a)) (q (w 0xd9c3ee825d0ec6 0x2912104c36716ea 0xd9a13bc575146a 0x11ac1f942a996ea) (w 0x98c37886ff0557 0x5940cb82fd069e 0x19045bb84908567 0x94c02083850fc2))) (q (q (w 0xbf455e834f0566 0x127c15b87b102ca 0xac2d685af06e6 0x32741518ac70436) (w 0x9dc15487610a5a 0xdbc1ae873b0412 0x1d1412e876306ce 0x1063a4875f08be)) (q (w 0xdbc15d82a30055 0x1d843a2825d0ec6 0xd9c02087d90022 0x48405e89e08083) (w 0x1d4a05ec65309c2 0x10439d80d506b2 0x82612e87630e92 0x443b087d50601)))) (q (q (q (w 0xd9c1b782090fb2 0xadc01542098e8a 0x3172151c2090437 0xaa60c0818301da) (w 0x43c036859b03dd 0x16bc05e87e10552 0xc7c1298217046a 0xbf41c088930cda)) (q (w 0x1d4c15187b102ca 0xdbc1ae873b01aa 0x1d141b381810d7e 0x10412e87630e92) (w 0x69205ec2090056 0x2f43ec82098412 0xf743ec40bd86ce 0x15d43f089fd148a))) (q (q (w 0xa8e5fa802a842f 0x8244258a450afa 0x10405e8575042e 0x1d8c1b387450e92) (w 0xcdc0c5404184ba 0x8263248b86817b 0x1041b38bc30e91 0x341a382c08083)) (q (w 0xac23e89990ec6 0x1f6210bc0411412 0x1d2410b88910096 0x8245aa42178ea6) (w 0x3b403681ef04a6 0x7be0b2810b0222 0x33c3de862b0d79 0xe4411583e88413))))) (q (q (q (q (w 0x128c227867d077a 0x166c10481ef0ec6 0x1040c0817f0306 0x6063a987b1042e) (w 0x85c0c0889104a1 0x3ac35e41818ea6 0x282406a8891001a 0x18ac01e87630082)) (q (w 0x60e09b811f0056 0x60409b868b0061 0xafc0c141378ea6 0x2c2444880210fb2) (w 0x4dc3f087bd0c22 0x20da09bc7530302 0xf941ef80d50096 0x12e3a9813707b2))) (q (q (w 0x18ac02582ff0ebd 0x4dc1b587530082 0x6062cd802a8097 0x7c2025c04b0e91) (w 0x7409b4183803e 0x2b623280ac826f 0xeba0f7c4fd0449 0x83408c41f18432)) (q (w 0x8261eb84008233 0x157a106c4a913d1 0x113415e4217884a 0x8ae19c8ab2844b) (w 0x30ba128c6430a81 0xec54e425d8b3a 0x31606380c48567 0x14a063c59f127d)))) (q (q (q (w 0xd7c1ce40538b3a 0x72e5e181ca856f 0x332206ec23901b9 0xe9c09842bb8ca6) (w 0x5e61c481788263 0x25a20fac52d03e9 0x9c401541c98392 0xaf62c9802a84e3)) (q (w 0xaa15fc5890055 0x99c015427984f2 0x20e041802a84cf 0xaa03ec07d0055) (w 0x70c01541c5838a 0x206040802a8387 0x73a015c1e90055 0x7440d741cf83a2))) (q (q (w 0x6ae0e881aa835f 0xb020d8c1d10361 0x5942ea41d183a2 0xb062628a3283d3) (w 0x15ba162c4a31895 0x3c3a442c78386 0xb5653d89b085a7 0xb54300895d092d)) (q (w 0xdac1b480410e92 0x60404186ae85ab 0xf0c03682d485ff 0x1da40b18749093e) (w 0x6041628be705fe 0xf941ec83690082 0x18bc2a7416387be 0x2b423c42c5857a)))))) (q (q (q (q (q (w 0x145c26f84d9013a 0xbe4212835d02ca 0x1d8c020804b06d6 0x58c1ac875e813b) (w 0x5fc39d800f0362 0x1d120bfc04b0ec6 0xb1a0d8c57d001e 0xcfc0e842c78c8e)) (q (w 0x11f413b816285ab 0x27f41b4856a84ef 0xbe63ac836d0ba6 0xbfe2cc89710e91) (w 0x1c4c03b87330175 0x20cc4828371147e 0x145c26b8a490ec2 0x7240c785af0ce6))) (q (q (w 0x3c24f874512d2 0x12c3a481b111ae 0x86c05dc2ff1096 0xbe2181c74d02a2) (w 0x132c5f54305857e 0x6546c080a901a6 0x1d8429681f5157a 0x2e1411a82ab060a)) (q (w 0xb143a28277069e 0x2643ac864102fe 0xc0c0b282eb0176 0x10439d835d0a1e) (w 0x212c3a4804b06da 0xec3b1409985fe 0x1d7a04cc7490132 0x295401080991956)))) (q (q (q (w 0x1d3465184728043 0x2643af80410042 0x17f461d40218952 0xd6205dc2930b52) (w 0x2643af804b0e76 0x97a010c0210ec6 0x1ac435486f5047a 0x235c3a8881b01a6)) (q (w 0x2661758023118a 0x97c13184cb0ce9 0x1a9c35486b30de2 0xaac6c080d901a6) (w 0x195c11a816505d6 0x86010874882ff 0x65601083011095 0x2a212fc0210311))) (q (q (w 0x9de28d840d08d6 0x11f4169800d0311 0x8ce01082330ec6 0x65401081b10311) (w 0x12a462541b18e92 0x1d8a162c7bb0742 0x10439d82c506b2 0x1d7c02587490cd6)) (q (w 0x1d6432182f90466 0x1a845dc874c858b 0xbe6119875f0042 0x76426582b71939) (w 0x43c012834f0152 0xe7c15482fd01c6 0xd743b1809d0696 0x6c43a480210e76))))) (q (q (q (q (w 0x654119875f0096 0xe8204ec74d04be 0x8cc0ca83690492 0xefc03682f881c7) (w 0x274254844f01c6 0x1a843b0874d029e 0x1043ac82c50b0e 0x2763a287490042)) (q (w 0x2e7c22c83190dd1 0x14b40bc820b0e46 0x38e0ff86eb0ca6 0x12a44f2806d14c9) (w 0x1062c387490082 0x1d8c27081fb0279 0x1d7407187610082 0x1e1c1428c390dda))) (q (q (w 0xd74350874d029e 0x8cc3af80210e76 0x12c329825f032a 0x1061698745013a) (w 0xa5a025c4a91391 0x27606c810d004e 0xa92071c44f0b01 0x2d8402641b1884a)) (q (w 0x56c026c0d705d2 0x7fe426889f02b7 0x8ce24d83a50929 0x83a124c65f166d) (w 0x57212fc27104ce 0x25042c6415d89f6 0xa5e22f849f121a 0x7c2154c4a5143d)))) (q (q (q (w 0x7c623e8c6901aa 0x265c14a802d0331 0x1b5437182e504fe 0x39406f8040805b) (w 0x15f40fb817681cb 0x14402b810c82ef 0x1d8c060847280af 0x3061e1807d0102)) (q (w 0x7de255821f0ec5 0x12fc30f846f1385 0x14c41468547097a 0x1b3c1198763160a) (w 0x1f141bd83730976 0x87e22f89410c92 0x8ce592851515b9 0x15f4162c2eb12d1))) (q (q (w 0x33c5e7885685a7 0xbf62c7887685f3 0x245a181cabf17cd 0xb2a0e2c39b038a) (w 0x13aa165c2bf072e 0x2b745f3830586e6 0x12c2185c5a308be 0x117c3e2830b0732)) (q (w 0x2c1447280c08617 0x6042d1864115ba 0xcce58b854a8183 0x2504007821f03ed) (w 0x15f44b041f788be 0xce61728c48866b 0xd4624284130905 0x21e2149caab0525))))))))) (q (q (q (q (q (q (q (q (w 0x15f42bd88770086 0xd561fb825c86a7 0xa1abc5f30ced 0x23b2001c00501a6) (w 0x14041814005801e 0x3b46c743038ce2 0x63c007887686bb 0x29321afc2990436)) (q (w 0x1e5c4ef822b0c06 0x117c1af80cf01ae 0xb7432087c510ae 0x62c3bb43678d42) (w 0xda658d830f0f2e 0x215c43b837f0d79 0x4440ef80cf031e 0xdae0c5877700ee))) (q (q (w 0xdac3cb82f7176d 0x140c0a2836901e6 0x2c7412386030cc6 0x6d40e782310456) (w 0x794320887b1072 0x2c6c1ae84b283cb 0x10404a8be68463 0xa2c10785010a06)) (q (w 0xabc1158c75051a 0x1f1419b86411aae 0x254076830e812b 0x1ddc03b8111019e) (w 0x79411887970316 0xcdc32086a10436 0x9ec0a68776812b 0x95a0a2c14506b6)))) (q (q (q (w 0x71c0f0820f0586 0x8ac107414d836a 0x5344a48d570516 0x53607e83370c82) (w 0x4745f384030d79 0x182463a85010a06 0x5c19b89491aae 0x18bc1b5401781fa)) (q (w 0x13040c7850310ee 0x6d403581df0b0a 0x215c0a68205002e 0x5640888797019e) (w 0x21f407e887b00ee 0xcdc0a288d706d2 0x1f1441c86a10436 0x35c1af8856802f))) (q (q (w 0x5c3bb406b85ee 0x25403587970316 0xd9c19b86a1028a 0x19745a040179102) (w 0x18ac181406b91f2 0x215c32080c30f8a 0x4da04ac8810486 0x71207ec0130032)) (q (w 0x223208ec1810ba6 0x2fba09bc863001e 0x322a0a2cacf04fe 0x3f42e98507024a) (w 0x2fbc55a825881fb 0x2a640bb88d71836 0x24144d981510b52 0x63c41987a707ea))))) (q (q (q (q (w 0x11f444f884d001a 0x225c446852d0afa 0x218c00785a301fa 0x536007867e81fb) (w 0x170411783ff0bd9 0x7160c08ce882b3 0x27720e3c03d1039 0x9c42f841e195ee)) (q (w 0x20fa0f2c2bd0b76 0x25ac12042058afe 0x8be2e98ac50457 0x102118c4f90a49) (w 0x5600f801b002a 0x6dc56289c1087e 0x6e2e989d1057e 0x7e22485c10bd9))) (q (q (w 0x7400980190041 0x149c27f80148483 0x12a4106844f0462 0x13fc27c8014841b) (w 0x91e25185288463 0x5212bc2770a2d 0x12d425b425980d6 0x32c14d825684ef)) (q (w 0x7fc3d140cb9062 0x95e18f8c3c83ff 0x190c32e80f5138d 0x5428081e08517) (w 0x78606183a91a6a 0x42c01380f300f1 0xa4a03cc1110532 0x43c0cc8a3700a2)))) (q (q (q (w 0x364358887d0506 0x1b5c36e807901a6 0xc8463286eb0d72 0x9c43e4051846a) (w 0xce414c810b0dce 0x329435440278222 0x14663280510e5a 0x8d401380d301b2)) (q (w 0xbac32b89770426 0x1e4c12081e110c6 0x21740b28831009a 0x97401b4027903a) (w 0x6640e640378672 0x1c24632825d0dae 0x10dc01b80d90426 0x8d401686f104c6))) (q (q (w 0x59410988930692 0x784431802d85d6 0x9040b2804d0f26 0x15dc42b883110ba) (w 0x216c40e8857004e 0xdf4045402788d2 0x1e4c0af80ca806f 0xfbc017404d903a)) (q (w 0x217442d8b0105b2 0x319203cc85710aa 0x3254045c34915b2 0x1adc35486b10f56) (w 0x2fdc5dc802501a6 0xa2c1c5814f01ea 0x142065c83110ba 0x25dc012834901a6)))))) (q (q (q (q (q (w 0x53c07a8bf70426 0x218c418885d05d6 0x207442d88550196 0x10d45af4051804e) (w 0xd240fc88b1046a 0xfcc10989770e12 0x6fc0ab8b01177a 0xbac42b883110ba)) (q (w 0x207442a8aed10c6 0xac55740cb90b2 0x2cbc27c8ba311e2 0x113c0f289e713ba) (w 0x1442bb88590196 0x9e120802710b6 0x14b40fa838d1751 0x9e01381888057))) (q (q (w 0xc62028c4cb0151 0x94523845b0002 0x60fa80f517ee 0xba026c04d10c5) (w 0x6fc017c151177a 0x9a054c85710ba 0x132447540278436 0x32e2e9863f1a22)) (q (w 0x9c2e981c30661 0x4a422480148333 0x13f44fc8613045e 0x9c400f412993a2) (w 0x184c34b825103de 0x174c31f81c30ada 0x49400a41cd857e 0x962061c0c300d6)))) (q (q (q (w 0x3dc5c841258822 0x84c18f817f0226 0x218c4bb82eb0692 0x31a442c838702ca) (w 0x207460685710ada 0x18fc3de84210386 0x174c42b883110ba 0x66442a8027057e)) (q (w 0x53c0f38ba281ef 0x15b40f887bb0c26 0x18fc2aa81c3181a 0x4a442a89d10ba6) (w 0x3dc00d881d057e 0x6e0c487bd004e 0x9e1a68d8d0691 0x214a07bc48f088d))) (q (q (w 0x319401341298292 0x1d435486b11aba 0x42c08880ef01e6 0xc4c04240ef82a2) (w 0x1fc01b4085885a 0x1c435440378352 0x2540af834e8293 0x8ec0de417f85d2)) (q (w 0x6660c7896103c6 0x31c41d185870455 0x20b20dec44f0ba6 0x1b640a041e58066) (w 0x176c183414189ce 0x212061c9f30186 0x16ec0534085819e 0x28ec12b8792814f))))) (q (q (q (q (w 0x79e3de81e10882 0x1cb46328149021d 0x7420fcc0d30293 0x8ae00d833f0c96) (w 0x1cb2117cc570e59 0x8ee088810b00ea 0x77402081b51291 0x36c0cd81a9016a)) (q (w 0xd3c16e8c57054a 0x33c2998287085a 0x9741ab8abc816b 0xf24028419b91f6) (w 0x8ec05a83410336 0x14cc45886c70da6 0xb04190847d001a 0x2174028c32502ca))) (q (q (w 0xcfc026811f1062 0x79c43181650bbe 0x1d443e40b58036 0x28203ac1110216) (w 0x4fc05c813b09ce 0x92050c0db10fa 0x24140508237044e 0x1d406782a5030e)) (q (w 0xa1c23e800d085a 0xb7437386c50d9a 0x2e1465082550dea 0x8ac05a834d14e2) (w 0x13408f883110ba 0x218c0b285df067e 0x1d2050c01b03ce 0x3414386e7010a)))) (q (q (q (w 0x2dc432b8ca104aa 0x177c050831f1236 0x79c431804d02ca 0xcfc418885d0f7a) (w 0x6c23e885b10ae 0x2ad41a58ca6809b 0x5fc61e8c67098e 0x1ac576879310b2)) (q (w 0x21743de886303c2 0x215c0ab801b1062 0x21646b81f880d7 0x177c18f80510476) (w 0x2b4c03a405182ae 0x23ec37386d10282 0x1441a682550dea 0x2a0c16087090bbe))) (q (q (w 0x5428b8bbd00d6 0x135c281850102ae 0x6c418885d009a 0x262026c85b10ae) (w 0x13403c405184aa 0x2c042178b06809b 0x246c53885bf0ee6 0x1ef418f833b0d2a)) (q (w 0x30f40f0879280d7 0x252c18f806b10aa 0x18fc3de851317a6 0x44c0a1406b8ba6) (w 0xbac2e98349063e 0x215c026806b10c6 0xd0c42b81570036 0x6c42b804d10aa))))))) (q (q (q (q (q (q (w 0x1e60c780ba80eb 0x218c04cc85d06b1 0x1d400d885700d6 0x16b40ce4075809a) (w 0x2eec2c388590bd6 0x541a7844d04a6 0x174c281850102ae 0xbac09c8773009a)) (q (w 0xdda050c01b10ae 0x1e43a5840b135e 0x146438488b111f6 0x95417582ab177a) (w 0x21741098349069e 0x6c17584d71062 0x218c050885502ae 0x6c42b804d00d6))) (q (q (w 0xd0c00d407580ea 0x218c03a88570132 0x13442b801b00d6 0x4a412a8ace809b) (w 0x34d4613879304fe 0x16b41fa868505ba 0x2164419818f1576 0x6c3de886315da)) (q (w 0x954001814880eb 0x53c4bb834911ae 0xbac00d883110ba 0x1343de86f70422) (w 0x25da001c85b00ea 0x2ee40a7859503b2 0x6c41882eb01ea 0x216c001885500ea)))) (q (q (q (w 0x49427c84408007 0x8bc18740758c86 0x26613087cb1a96 0x262050c4690099) (w 0x26600d883110ba 0x1f5c22d83510001 0x65c37386eb0d52 0x231401280a710b2)) (q (w 0x1dcc13a80f517ee 0x20c442e87090132 0x6c42d85df009a 0x53c4ee80a110aa) (w 0x134001807510c6 0x13b41da40018f7a 0x21545d183eb01ea 0x135c27f84fd09f2))) (q (q (w 0x217442d814f0002 0x8843424001809a 0x34445738015003e 0x174c321841117a6) (w 0x23442f6400393a2 0x27744fc82750ca2 0x1e442c401f8ba6 0x5442a83eb040a)) (q (w 0x115400f84ff09fa 0x6c17589390ee6 0xc43189d10ba6 0x7e3de804d0002) (w 0xd243b98b270535 0xcfc34e831f0f96 0xc43185d30036 0x53c3de804d0002))))) (q (q (q (q (w 0x5245e28a4680eb 0x2fdc4628319004a 0x13f442a85df01ea 0x7c0a7807509ae) (w 0x1ef4000800310c6 0x6c026883110ba 0x224c10980508003 0x218c175800382ca)) (q (w 0x20c442e804300d6 0x15f442c8bbb10aa 0x6c000857b10b6 0x27441028014803f) (w 0x7c42b404d8ba6 0x216452e8393009a 0x42bd857d10b6 0xbcc01a40018036))) (q (q (w 0x5f40a887430222 0x21642e4879317e2 0x1ef4576899f03c2 0x6c42b883110ba) (w 0x440e83370c86 0x21640798810803f 0xfac4788d0700ee 0x198c0c580150ee6)) (q (w 0x1a6c139830d0bb2 0x6c3de89dd0d3a 0x440e83370c86 0x2b840d5403582a2) (w 0x164455785b90972 0x20cc1a582b6809b 0x54219804d10b2 0x140c2808bbd0a32)))) (q (q (q (w 0xb0446b803509ae 0x218c332879302a2 0x207442b885d003e 0x216c350801b0002) (w 0x215200dc001103a 0x6e42d801b0152 0x440e87bd0259 0xcc40e401b8036)) (q (w 0x6000801b003f 0x48a00dc6410d45 0x64020403585e2 0x1e8a009c01d0026) (w 0x57c01a4019937e 0xd639f8b8a803b 0x8cc20e89110a8d 0x136009849f164a))) (q (q (w 0x127c5a984b10921 0x146009845f0c82 0x169a035c21b1059 0x220203ac1f300a6) (w 0x267423940198032 0xf1c22982db0002 0x84026837b0102 0x2d4c2488bed01da)) (q (w 0x19040c0849f153e 0xec0c4800108be 0x96c04240998002 0x5944498b8501de) (w 0xb4c3c6408585d6 0x2c5a050c6650f32 0x640508c750c06 0x2fb40768021009a)))))) (q (q (q (q (q (w 0x3c54f8b530922 0x26422f8641093e 0x6600980010036 0x21dc00b82d31041) (w 0x29240078005002f 0x6c00c8881093e 0x6600980990002 0xec00c80510001)) (q (w 0x3cc17d40198002 0x544088810f01a6 0x14610488768043 0x5455f80fd1059) (w 0x400c85030a02 0x29e1cb8c4e8133 0xf1a054c1c30ae1 0x33c088806d0302))) (q (q (w 0x135c28c843308e6 0x140400a8373093e 0x2d600080190a06 0x13405081ff1059) (w 0x33c08580ed092e 0x117c320817508e6 0x2d41b98b63093e 0x642818501002a)) (q (w 0xd2c54840a18002 0x1e3c3ce8a630f32 0x13404c8665098a 0x42c68480ed092e) (w 0x14640ba8473019e 0x135c22f86410a2e 0x2d4050833f07d6 0x140400a8373093e)))) (q (q (q (w 0x26600080190a06 0x54404c849f0609 0x140400a800108be 0x8b204cc0190a06) (w 0x24bc026806d0106 0x26424f81810182 0x140c280801509fa 0x5a026c0010032)) (q (w 0x2d8c440849f02ea 0x140c28080150002 0x5e00c84fd0132 0x5c2be80510009) (w 0x140400a84fd0002 0x13404c80190a06 0x13f404c849f0616 0x6ea00bc0010032))) (q (q (w 0x86c40e401990ba 0x11f405b81ba809b 0x66418801880a3 0x20e4f189f511f5) (w 0x2664808c2704b9 0x28627285cb0d25 0x19043518abf0559 0x8e405f40b58026)) (q (w 0x1a4c17382df0173 0x13a41948bd9128a 0x69414b88608177 0x2d46bb88a88183) (w 0x69406088610f42 0x5429880c48183 0x2d145b18175018b 0x36e22f854b01d6))))) (q (q (q (q (w 0x8cc2c688ef106d 0x117c24f87c71166 0x218445480ef8026 0x30445384cf0f42) (w 0x69406088a71846 0x37c4a080408183 0x1d9c22f8c230f4a 0x117c0038b190c4a)) (q (w 0x1c1c15a40df894e 0x176c0e740f38c76 0x246c128848f171a 0x11141c18097077a) (w 0x25040798501002a 0x180c30386091166 0xbac2bc85990ece 0x25e00984a70022))) (q (q (w 0x219404b858f10b1 0x19ac0c684a71846 0x37c1d784cf01be 0x25e06084cf05aa) (w 0x37e26a87391a59 0xf2434980b91289 0x2e451140f38652 0x2ec45440b9928a)) (q (w 0x3cc06f83cf016a 0x226c5ec82e705be 0x229c26b80b51152 0x229a05dc0c1012e) (w 0x2ec32280970d46 0x2e205dc013112a 0xb7c07980df079e 0x22a42748bd905ce)))) (q (q (q (w 0x30444d80970176 0x28448f81ac8173 0x22a4050c1650652 0x212444d84d7016a) (w 0x2d605c8097114e 0x4c04b801b114d 0x22a427480a08037 0x212444d80b50036)) (q (w 0x117200dc0b9012e 0x117c1dd849f0666 0x11c2050c11f0c56 0x3c24f888b0912) (w 0x18ac00d80a1112a 0x25c45380c108be 0xd1c44b401b90c2 0x28600d8011012e))) (q (q (w 0x2d6431848901fd 0x2d205cc347026d 0x25c06080b9068e 0x21e200dc0a10036) (w 0xbf44414097824e 0x137427e888e8143 0x24a42508c2d0142 0xbac0518007019e)) (q (w 0x1dc0f140a18026 0x540b5877304c2 0x21640c785790df6 0x215c26e84a50552) (w 0x29a40d280a1075e 0x312050c01b068e 0x3ac5a2817506e6 0x1c58c86250a96)))))))) (q (q (q (q (q (q (w 0x4422f80ff0942 0x310c42c40078c76 0x1e4c5f881a509ba 0x28400d800710ae) (w 0x28e61688a68143 0x5ac16e83450efd 0x53c41b8329121e 0x2d6251867d143e)) (q (w 0x16f4184825f0389 0x19f450f8837121e 0x2d405cc4a30026 0x28c050801b10fe) (w 0x11a445440a38142 0x28400d887f0146 0xba427e85fe8147 0x128c43f40b58f42))) (q (q (w 0x5205dc0a10036 0x2ec6ba867d143e 0x6c43f80a3016a 0x250417f401b8142) (w 0x2c6431280071186 0x129c00d896508be 0x20ac18888f28143 0x225435d8a3c8147)) (q (w 0x1f3c41b85dd1576 0x18ac124864919ee 0x2cd42d683111ae2 0x222c0c780131116) (w 0x28e00d882b0146 0x11c458b86cf01b5 0x28c05ac49f0776 0x284315845f0c92)))) (q (q (q (w 0x117c05a40a38026 0x2d600986490c56 0x86a05dc21b1055 0x6c050882b0146) (w 0x2182051c0a110c2 0x229c26787a10326 0x3044ec8a9e8183 0x28c43f864910c2)) (q (w 0x45c2a340c18142 0x125c4a0858d083a 0x2b5c0c989d9093e 0x133c3d086490182) (w 0x229c345886108be 0x4c050887f0146 0x133c07787a08183 0x229c43080c11152))) (q (q (w 0x286050887f0146 0x222a051c03b10c1 0x28c05040c18a16 0x1e003881c8147) (w 0x78a062c2b90145 0x36e0c789c104a6 0xabc587848f1741 0x178c125824d048a)) (q (w 0x1664525860901b6 0x6942bc80770076 0x208c003816b0ede 0x112428f80c5104a) (w 0x137415486fb002a 0x4431d84a508fe 0x1e00d80a10146 0x2d1424a84bf106d))))) (q (q (q (q (w 0xb9417a86e68037 0x2b5c59288de8143 0x1c24640a388be 0x35c05a8046818b) (w 0x652023c87f0f42 0x6c592858d1386 0x127c4a080a30c92 0x2c944ec401b88be)) (q (w 0x11c24f80ef0036 0x16ec0e9401b90c2 0x164447885f1055a 0x19400a40478026) (w 0x83a032c4a30932 0x4c4ac40a38026 0x37e00989de81b7 0x1e12075c0131235))) (q (q (w 0x4c2a340ef8026 0x3f60098cbe81e7 0x171207fc013130d 0x4c69a41138026) (w 0x48e0098314822f 0x1082092c01304d1 0x4c25d41278026 0x4b600986ce8253)) (q (w 0x1bda09bc013085d 0x4c09841398026 0x4ee009841c8263 0xb2a065c0130195) (w 0x4c0b1413f8026 0x50e00981cc8283 0x30a0a4c0130379 0x35c08340138026)))) (q (q (q (w 0x1943bf80ed00ee 0x179c12385b902de 0x19240a3844f0d16 0x20ac05d8115024a) (w 0x11a061c5910036 0x30c454813904e6 0x304415801b089e 0x2ec01e88a70f42)) (q (w 0x160a023c01b1056 0x20ac02380c182da 0x3cc15940478036 0x30e251867d0a7e) (w 0x14a4061827902e1 0x11c19f844f0302 0x22f2083c01b0946 0x1e8408388a705d2))) (q (q (w 0x22a2083c007008e 0x6c251810709e6 0x41c05c801a820f 0x2e449e88a68173) (w 0x11c00384691152 0x11c19f81d10036 0x20ba023c2b90037 0x2072023c047018a)) (q (w 0x11c41080b98076 0x145a023c01b0572 0x3164ff816514da 0x1e8c23a88c30081) (w 0x250431288ab1aee 0x223a083c45f094e 0x41c1758c23059a 0x3140d28347001e)))))) (q (q (q (q (w 0x22f444140c5868e 0xd1c53482eb0076 0x41c49e8864820f 0x1c02380c514d2) (w 0x2592023c01b068e 0x31600d859912e2 0x218c17582cd10b1 0xd1c00380c5034a)) (q (w 0x129c2cc8ad512e2 0x11ea003c01b008e 0xcfc4d0401b8c06 0x28a023c00710e2) (w 0x367c59a40c58232 0x17b412780de820f 0xcbc07e827b0316 0x5a405980b1011e))) (q (q (w 0x1b43bf845304f6 0x1e84083810f061e 0x3c445818f1956 0x3d4415889510c2) (w 0x2ec003887102a2 0x17ac2eb80c48163 0x2cc41b808f065e 0x9ec0b482250812)) (q (w 0x1b43bf83d508a6 0x22d4087830f0046 0x2c4443087a1001e 0x229c09388a915ea) (w 0x2ec0588c690b0e 0x226c424815109c6 0x1c43880f51056 0x1c6558870811f)))) (q (q (w 0x1e8452a88608163 0x20ac047887f0162 0x2c608b88d4811f 0x23c3d080d7008d) (w 0x22f45918676808f 0x289443040b38ca6 0x135c0038871199e 0x1b9c3be8cf48177)) (w 0x31603986a90d62 0x1c4388bf7011d 0xd2456c877c81bf 0x1fb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,2535563673064448460008581535014953),(2,8486511197329034125408),(3,14429388853),(6,1026874047126208553),(7,1876181),(8,2040039),(9,1148557008570081332),(10,14631420108),(11,17114521721),(12,116556756164673),(13,138003206545556),(14,563003284164976669),(15,123709286195264),(16,262472608248019525745343111176),(17,15089828501749435277344),(18,2147663877),(19,122105418783589237266915360),(20,140202094542912),(21,54172004156271720790790975113199419424),(22,37782843023114081548017704),(23,477438191860432983),(24,139654956851321),(25,15101075577),(26,1393940870584299983679428142381370126870364188),(27,8449315932274064138292),(28,4095636590562067726380),(29,15101255893),(30,16980385985),(31,1013431976244519057),(32,9798992004),(33,15504023604),(35,136349911810101),(37,8301994208754733817992),(38,14227603496),(40,968343745383120961),(41,32946918338680239438708780),(43,4764893191),(44,32039153918680209994088487),(45,35738087759892),(46,9076838540038131835084),(47,1107994922492248199),(48,1044953874766004359),(49,954848886936477732),(50,1108009217821343894),(51,21103644608692004916113431087076843537),(52,139103589883969),(53,138546787123240),(58,309515236287600690278674423861),(60,31435797944138200921841705),(62,9195020328),(64,9195003944),(65,21103644623547587729727411729937678380),(66,37782843009586240235675689),(67,8523620411),(68,16442687540),(69,14610298723676620849169),(71,136347495432245),(72,490925348289355796),(73,8523409194579947683904),(74,1148541058604277856),(75,1139537160098857056),(76,2535571094356827459098052686889001),(77,4422080338314117699579800034803847),(78,29140413759493),(79,140204444647637),(80,14610384314609596538926),(81,12483674284),(82,1139536064412590180),(83,1040450275608494276),(84,1148545463832068136),(85,1139536614907363414),(86,81922609283100),(87,76473118312215738227761288),(88,140204713083037),(89,2576175536713659888926702904508444),(90,1139528917520187445),(91,876630),(92,123709488103488),(93,136347495686197),(94,1148524020469309585),(95,4095636594410358423596),(96,9150598488686549246072),(97,1139538264174813360),(98,172881056005580873151875465450836732223494),(99,33551455035463848864268334),(100,572025875709927444),(101,1148557009576853735),(106,139102516093015),(109,139100905914525),(110,572014334193311791),(111,136347495342100),(112,117107988783156),(113,1044962122244219016),(114,117108525670534),(115,117108525670452),(116,117107988668468),(117,17114325164),(119,1139534415078260870),(121,119861197504711),(123,67405584405342048977297541),(124,8214690355266556165292224770646037),(125,123709488201875),(126,122106193731489567527403537),(127,1139548710005170348),(132,83015275544584),(137,139103590269085),(138,127008962781399),(142,140203235794984),(144,572024229395554336),(145,16979968052),(147,140203303690433),(148,118210721669252),(149,97927455969281793736343561),(150,127008023158981),(151,122106193731489567057715232),(152,8707912661365283152012),(154,572025876313808919),(155,12483698833),(157,118210855846020),(158,13503588686185123004494),(159,8523368657785120161832),(160,968354193227153448),(161,1148544913672683560),(162,2515288692309552434555699054583828),(164,140203236532414),(165,1144038014839947390),(166,9298194958170220077161),(169,8707800048278948495422),(170,2576128482901764983543865538658310),(172,8781573520375263109284),(173,477417848747499549),(174,9150598493086072537208),(179,117656200593472),(185,1117016417008885846),(187,2454421648901924288737239703371782),(188,572025879065714767),(189,544992186539229222),(190,544996034964398118),(192,1908776),(193,119860929085644),(194,1013431976378736785),(196,426024),(200,563017030140936269),(203,3837386693622905561120),(204,727940178934704271236513792041),(206,37782916828106973918961705),(207,22542136016901),(208,172881056776406523952251127530316598870034),(209,16980582486),(210,2039848),(211,11879309377),(214,20605184110272963916698429520840228892),(215,1026915284114505769),(216,7859159749997756579892),(217,123709353992340),(219,12953460776),(221,572015433302425665),(223,123159530168407),(224,119687567144357779625836585),(225,15503515688),(227,139103322144832),(228,534854476883351222128501760041),(229,8560320698225455177864),(232,136352327180329),(237,18438074320190232779202568),(242,1135030809477980224),(244,982999349021063519966001963037),(245,127008022847654),(246,139102516387892),(247,1148541615004549206),(248,1139477233024032821),(250,544992186538917895),(251,8265114240753186111540),(253,572010484829118496),(254,9371990951015598104741),(256,4095636603756207259692),(257,56631157776391),(259,123709353599109),(261,4612235524109293625421),(262,140202833780896),(265,562985691106353184),(266,77078356093389130263961686),(267,972894631594532916),(268,1139537163924217958),(269,1581096),(270,68727664648261),(271,68917036832274616145191008),(273,69825095983126),(276,117112150016204),(280,140202833862860),(286,13429792686745225437225),(289,1139533865389334624),(306,2109534022582507853443204684857350),(307,11879702568),(309,8043753302517655576645),(311,7896071240446439505981),(315,53882311630898),(318,563017027187785773),(322,572025876515348512),(323,1466420),(324,1139547611433074904),(327,7895778474032449994817),(333,954868684588818493),(334,12684795956),(335,11074183220),(336,468430992873545735),(337,8560329651540653170728),(339,119989097627480888594112530),(344,139102651064341),(347,3911115110478942609412),(349,572025876515356719),(350,15638241320),(351,15638257704),(352,68725987041312),(354,534854476883333206078308917289),(355,1044962122311188520),(356,2040021),(358,4612140932571314167849),(359,73752444949312205397065792),(360,140204176105638),(361,534854476883409767271974215721),(362,136343804354601),(363,314474552821518694062750154812),(374,122105418783588687242666013),(380,1031447474399346709),(384,2039860),(391,2751643665),(395,139100905775156),(396,6308945939),(397,262463237744553761984366157830),(398,138003005079700),(410,4464566958540355608614),(412,68723436593172),(414,4686036001857030864941),(424,47834259382294),(425,8264686338307594289193),(426,4021840619162602684460),(428,68726591070295),(434,69827377520690),(454,1468220762757849094),(455,1468229558850871302),(464,1035945575865442438),(469,1468287283748200454),(473,864759854442143808),(485,16712122581),(489,10804690952),(490,15053020595190753755202),(494,17114800341),(497,69827377856604),(499,8560329672983143260247),(505,563003286044237856),(508,123709488201863),(510,69827377619015),(514,6308945990),(519,69827377635407),(522,68177841971287),(530,16443416628),(531,29140346839060),(541,134698496884788),(545,8707827020394528219189),(558,127008023158934),(569,118761551593620),(570,9002984002601855721605),(580,887265758219247657),(582,8523620444),(609,262462633281675482617090310160),(617,21441953300487),(630,745559),(646,1148557008301629492),(648,35737349513248),(654,68725651234869),(656,8302034751047790207121),(657,117112082309172),(666,37782953708079925550268453),(667,16980074548),(668,572025876515127325),(674,68723033800733),(681,986405429537046580),(690,1139534415213011092),(697,69825498636355),(709,1098995421161300116),(711,140204444524760),(723,68726724976693),(724,31435797894589808457883654),(739,2576128492271751800856476037488669),(743,1107976772160757789),(744,906210194384828244073138995238),(751,562985690569449504),(779,1008911878170869847),(788,9335115469570778382486),(790,178128199131140),(811,563003284097843253),(813,8523595835),(818,68725986730013),(823,144294180267732053650733324581469654499332),(830,123709756735703),(836,6510272582),(847,69827377684542),(848,1581108),(851,1769950940997263366),(852,1787965337157812228),(854,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(859,19948751844240868136501252),(864,468429892825489444),(869,1013428677374091409),(881,1769972931565568044),(882,1787960941393371154),(883,1783483730447679532),(885,1819512527466643500),(886,1842030525603495980),(890,14905446628855839596585),(897,47832312840211),(900,68723839295520),(902,178125984538633),(905,3252549),(906,3318085),(911,3318087),(914,262470492332655769768214151186),(915,14610298737421724516418),(920,1044953874094424145),(923,1837513183423201296),(929,22542136090629),(963,571992889958408224),(989,9408974512256620175567),(997,35738288988177),(1002,463926291520200745),(1003,1823994134915096582),(1037,2150098844208105591415721020260358),(1049,4464575992129231691817),(1059,3837377666631099293701),(1086,218257487486980),(1097,53330676514864),(1102,8523358256),(1110,69827377741886),(1114,563003286044123168),(1115,51682885394454),(1118,69827377725500),(1122,47831507533831),(1130,140204713083068),(1131,29139809861637),(1133,69827377741871),(1143,118761551667348),(1146,16980549752),(1148,16980549684),(1149,262470492037476332793191841836),(1150,123709353599121),(1151,436900846740561952),(1152,562979093835259945),(1154,468430988847120391),(1158,1139529467276443796),(1159,16980222140),(1167,69825498669118),(1168,68177841807427),(1171,8523538497),(1179,6510272579),(1180,35738154770449),(1181,572010485164728385),(1184,118761685926023),(1185,69823350833184),(1192,122604070346817),(1197,702629719711604764),(1204,65289853040595266313822249),(1206,1144032512986611838),(1212,1010196854899879905402200621122),(1214,5839044627),(1216,139104933036245),(1220,292768064599228445),(1224,69825297104947),(1227,68723436593188),(1233,3689740663647176556573),(1236,463926289976598566),(1241,3557064723),(1243,68723839205405),(1246,1000287590675154024491852832804),(1259,118761685827731),(1260,1117010915222388856),(1271,118761551593493),(1272,436899197472735261),(1287,69827377684545),(1291,69827377872958),(1292,123709554925713),(1296,140202833805519),(1298,15101313237),(1299,1148557009844371508),(1303,1139533859148005463),(1315,19949194611137382822494212),(1317,136905574064343),(1331,16912310332),(1332,16913473660),(1338,69827176046639),(1342,119688342092277903713206338),(1343,1108013067185807526),(1350,32038895664264827462058000),(1352,32039854998555396720312336),(1354,9002970490152968298644),(1356,342311506240749574),(1360,468430992672219143),(1361,544994935452770372),(1362,122060287959175),(1363,32038858743756181790359570),(1364,69827377872990),(1366,1135025313731870844),(1373,486445391383175204),(1374,3837386691975785865248),(1375,140204712829133),(1381,8523620432),(1384,8523702366),(1389,69825297129531),(1391,563017030878896181),(1396,122604070322238),(1413,7969952820925654245509),(1416,563003285842878496),(1424,15101313239),(1426,118761551274117),(1428,135255434215631),(1429,544991084745760809),(1430,5839020054),(1432,139103322153165),(1436,69826371084375),(1437,8560329705424709935237),(1438,1139548160517644476),(1439,1062977070777933988),(1443,8523726935),(1445,47831507435527),(1461,125909182619796),(1473,53332488675360),(1474,53330676531260),(1482,69823350874141),(1485,1777731),(1488,71637415128356456358346950),(1490,124808865546388),(1492,88859885128367218314510342),(1500,5839003656),(1502,53332622811168),(1503,68723839320093),(1504,1842008535035191302),(1506,562985691710226461),(1507,122601385639958),(1508,8523358268),(1513,140204712976574),(1514,572025879535558743),(1516,69825498456124),(1521,32038674249289998237229062),(1524,139104194724045),(1526,122060287959187),(1527,454892702778335252),(1531,5839003668),(1539,8523538514),(1549,468429893160902701),(1552,69827377856572),(1553,572025878662881333),(1556,572024229798355023),(1558,69827377504309),(1563,572025877991931983),(1564,563017030409134125),(1568,105561505751093),(1571,454899300049461268),(1576,139103590686896),(1577,32040297616812779986280454),(1581,140203236311206),(1582,1148522370530853014),(1586,1783483730917580844),(1587,292758717542432797),(1588,139103723774005),(1602,69827377356839),(1603,68726724984883),(1610,14905446628856040955950),(1614,468430992873914404),(1615,5838708756),(1621,5838905373),(1622,88859885128368867581952006),(1624,98531217871284160153518086),(1642,9261310487120478986302),(1643,572013783364026447),(1646,9408956494009484279928),(1653,574473095302142208667154956464),(1655,262474421489161483201370275844),(1657,722987208486467894123423760388),(1666,136902083084340),(1667,53329065590801),(1668,53329065574417),(1688,1103503969194827933),(1693,1139544861982810300),(1701,35736879530001),(1713,1148557009912398040),(1719,139104999989436),(1722,123709958062285),(1732,1139529467276009619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x682062c06f0189 0x594069818f0af2 0x31410186b6820f 0x2f6408782e705be) (w 0x31a444a810701ea 0x36405d889b1092 0x2184007888b01a6 0x1c43888a901be)) (q (w 0x229a062c08f02ca 0x22a40628107941e 0x3160038871011e 0x1ac43bf82dd01f9) (w 0x3bc02488fd0d06 0x6c44d884911ea 0x53c08388610952 0x21c445480c510fe))) (q (q (w 0x33c023808f000e 0x31606f80d301b2 0x31402388f50161 0x186454a8ba4808f) (w 0x70c62d82d10ada 0x3f60c086430ba6 0x2a444a88b519dd 0x121c1f9889b070e)) (q (w 0x31406980d90302 0x3d406f81650176 0x21c40478047114e 0x23fc1ea40a9800e) (w 0x2a428b84cb0046 0x226c424816507e6 0x229c05d800710e2 0x2892023c08f008e)))) (q (q (q (w 0x2a60d9808f99ba 0x2184062804710fe 0x145a023c0df019e 0x1f402040bb835a) (w 0x163c432407d8102 0x11a062c4af10b2 0xb2442a40df834a 0x223a003c007008e)) (q (w 0xaec40d4107801e 0x4661648046822f 0x49602382b9103a 0x1c0c418885d02a9) (w 0x4940b28119118a 0x218a09cc00701be 0x215c2578289141e 0x11c31e80070b32))) (q (q (w 0x4e609281390232 0x4600883cb10b5 0x26042bc82c51155 0x37c4328107095a) (w 0x11c31e81390022 0x33bc3444107824a 0x2c43c941578996 0x41c00386211956)) (q (w 0x145a083c119008e 0x235c0df870302ae 0x217408388631622 0x37c28781650232) (w 0x11c31e8011024a 0x1b2c3b94011800e 0xbac0318bb900ee 0x3146b1818f10c6))))) (q (q (q (q (w 0x166442b84af089e 0x1c008811910ca 0x49409c804701be 0xef403083a0800f) (w 0x11e10c88968023 0x1863d180d50f29 0x1c00b80d50051 0x18e01e881e8053)) (q (w 0x1572062c1c710c5 0x21ca02cc55b00b2 0x1594432406380c6 0x35445540df819e) (w 0x321c14a410790ca 0x49609981348233 0x8f41fb80f90e9d 0x49408641338b4e))) (q (q (w 0x362402041258222 0x226400b886a826b 0x22ac00b88728273 0x11f4151804682af) (w 0x8fc063415f800e 0x2aa445684c5081e 0x13a42468acb0322 0x1c9429a40c78ca6)) (q (w 0xbd42d88c2082c7 0x1d5c53e813c82d3 0x86c611881882d7 0x2f5443d416f818e) (w 0x15cc41c41758b3e 0x20bc00b881e82ff 0x220a0c6c21b0317 0x20820c8c867002e)))) (q (q (q (w 0x58c03a41938436 0x265c2d3851d098a 0xcb450b407584fe 0x25444141638b9a) (w 0x5c4514095800e 0x5c428419590da 0x5c06f419b906a 0x28bc44040df800e)) (q (w 0xbd404881188343 0x55c06f80948123 0x321419a40df800e 0x466329800714ea) (w 0x25e44b80970f35 0x215a031c06310cd 0xf444141a5818a 0x6a60ab8063002e))) (q (q (w 0x12441e2846700f9 0x1914251844f0126 0x21a2049c397057e 0x14420d5c88f002e) (w 0xc441241ad829e 0x1c34581bd912e 0x716018881e837f 0x3b40a882b10215)) (q (w 0x1c34581c508ba 0x136035804d037e 0x24c08a81b719d5 0x64c251803b089e) (w 0x18c0de82bf072e 0x634003868b009a 0x33546b7404d800e 0xca416e81c3058e)))))) (q (q (q (q (q (w 0x24e1cb82bf1792 0x24c440803b10c5 0x2fa42eb80da8127 0x135c6984115921e) (w 0x17242eb80a30d26 0x110c2f786830b7e 0x2f24194825305ba 0x45400a865f113a)) (q (w 0x70c323844f14fe 0x24c439879510ce 0x56c0dd8097057e 0x36c3414093809a) (w 0x7ac30986050f4a 0xe5c0e182c70b9e 0x4e415f80170c8a 0xb7446a40a3800e))) (q (q (w 0x2f4c315831f170a 0x4e405188750002 0x1b41e940a3800e 0x5c06f80e30296) (w 0x83206dc007012a 0x36c43a8001042a 0x55c15f80a3012a 0x1c02680930272)) (q (w 0x4fc418404d816e 0x20d41cb89d700fa 0x6f2049c8411736 0x25a04ac007002e) (w 0x25604a815b0376 0x13204bc0311039 0x7940d0404d8126 0x11f402382bf02be)))) (q (q (q (w 0x1aa049c927000e 0x28e003804d03e2 0x36e08e80e501f9 0x22ac051815b00c2) (w 0x7c402388630126 0x13423e84151242 0x5c04b404d800e 0x25b2051c0070127)) (q (w 0x117424f813f0102 0x210404a408190ca 0x76a04ac47d016e 0x4b4238405580aa) (w 0x37e22f849f0c56 0x20c402840a38146 0x14604a80a301be 0x215c3b984a31431))) (q (q (w 0x56c6a580e38f26 0x37c418847d016e 0x43c02a815481cb 0x1dc0b082611272) (w 0x14407280d301c6 0x28c06f883102b6 0x11f405b804d012a 0x5c018882e80a3)) (q (w 0x192c02882d5000e 0x208a028c007009a 0x10cc58540558062 0x22046838acb0f02) (w 0xec24f80ed155a 0x11f40ab839708ba 0xcc4404095800e 0x225c04a88628147))))) (q (q (q (q (w 0x712028c04d00a2 0x11c63480958d16 0xa3a06fc00700a2 0x28643ba40e3906a) (w 0x56c3ca84a91a96 0x172072c83510da 0x33c48681b30c32 0x215432384a901ca)) (q (w 0x13406f80e310ce 0x1c028804718d2 0x18ac2c380ca80bb 0x1c63488750002) (w 0x1c028804700ba 0x264411a84c280bb 0x6d45f7833504fe 0x161c00783e7111a))) (q (q (w 0x1c431889f1a12 0x1352065c87309c2 0x88c28b8bbd0e8e 0x1c408181051782) (w 0x6d40c7857d03be 0x161c00783e7111a 0x13427080cb01ae 0x21cc431884d008e)) (q (w 0x1c602e800700a2 0x20b403880330341 0x1c028805d10e6 0x14402e8873124e) (w 0x11c2c3812680e3 0x1c4455800700a2 0x26f2023c05d105a 0x1b7c01381990682)))) (q (q (q (w 0x63c2be89b30d62 0x231446b800f111a 0x227c426804d02ca 0x14402e887310c6) (w 0xfa013c047000e 0x33c3c081b30462 0x68407a8bf7061e 0x11c0ad8061004e)) (q (w 0x21cc43180711156 0x14402e884d113e 0x2b2a013c007009a 0x2c9403e813b0e62) (w 0x127c0c080b51b12 0x11e018818a807f 0x24c0038017007e 0x254003403f800e))) (q (q (w 0xfe01f8167007e 0x354026c001012d 0x2a3201fc007007e 0x34245f780dd04fe) (w 0x16a454c81771836 0x24144d98abb07ea 0x2cac0c787d50a5a 0x2dc2bd800f00aa)) (q (w 0x354013803f0052 0x1c06a8047000e 0x13400340298052 0x105405b40298052) (w 0x14b455e802a807f 0x2d459281348057 0x117c0dd8b9b1282 0x11e0038029007e))))))) (q (q (q (q (q (q (w 0x11c026c8310375 0x11e0038029007e 0x11d44a08d890281 0x2194315845f093e) (w 0x11c0cd815b0f4a 0x1c23e8017007e 0x20d40dd40478052 0xa4026800701aa)) (q (w 0x136003803f008e 0x21d2028c41510d9 0x35431580610162 0x156003805102b6) (w 0x15202ec00110c9 0x13402e80d5106a 0x7440148007008e 0x1c3258029067e))) (q (q (w 0xec01888208053 0xc60d2868b000e 0x90c03180d50189 0xc60038031008f) (w 0x11f401881a90315 0x2272018c007008e 0x11e088807304c6 0x1645d485cb0719)) (q (w 0x1bc40a78046809b 0x11e05b805b0dc6 0x15c55084d30ac1 0x33cc2fd82810d62) (w 0x1bac35686d3008e 0x2272023c05b016e 0x132023c047084e 0x1b8c36d86eb0e3e)))) (q (q (q (w 0xc423e8046809b 0x15617c8876808f 0x1542b2806910b1 0x11e0188047019e) (w 0x15c086804f02f5 0x16c623804d0542 0x1c018847d016e 0x18b429d404f8a5a)) (q (w 0x32541488715193a 0x3645e480558a5a 0x11f405b8047009e 0x11e01380290062) (w 0x132027c0dd1139 0x13c023404d988e 0x11e01380290062 0x15e25482bd0395))) (q (q (w 0x136296805b0099 0x1c6c11483ab1959 0x1a9c48688ef0db6 0x15c434804d019e) (w 0x81c03e80410092 0x21543ca84a91b12 0x1c1218051172a 0x13c01889270062)) (q (w 0x9c01480470062 0xc401f815a808f 0x215a024c0070052 0x99c0894005800a) (w 0x1e4c42c80c3009b 0x155400280490076 0x11c2bb85750052 0x3142002c027000e))))) (q (q (q (q (w 0x3544d18793009a 0x1412180a50156 0xc400380470aee 0x20c2002c0270052) (w 0x248441c88350076 0x7440024047800e 0x11c018833f0c96 0x2192002c0070052)) (q (w 0xc600b88830076 0x113c28f8abf03dd 0x90c06a84a910ea 0x14003803100ba) (w 0xa603580058052 0xc644f884d0375 0x5dc54c80dd0289 0x24144d98abb07ea))) (q (q (w 0x3c446818f0faa 0x213401880290af6 0x144318007004e 0xbe44f802e8053) (w 0x249c41680a3000d 0x218c440803b10e6 0xba014c0050052 0xa40ab802f89c6)) (q (w 0xc60038027000a 0x8340b68cab12b5 0x22040038001105a 0x1aa404586b6808f) (w 0x22340fa819700aa 0x9403680d300ae 0x3d45dc814f17ee 0x21340188881008e)))) (q (q (q (w 0x22ac000814d113e 0x1401481570aaa 0x2232024c007004e 0x33c5b584730912) (w 0x220402384a917ee 0x22ac00080490062 0x9c002802902ae 0x160b78001800e)) (q (w 0x9e3d280170f29 0xa642a80db10e9 0x9c01480170101 0x1c00086650272) (w 0x86c6204005800a 0x14000801786b2 0x9e15e8b3e800b 0x2a44064806f1781))) (q (q (w 0x132c041802107aa 0x13a456580870582 0x5ea014c151091a 0xd84004883d17c6) (w 0x6dc2f540098106 0x5a461088230b5a 0x604007800905ea 0x132c55484330b92)) (q (w 0x13a456580870582 0x2dc0a8848d02c6 0x1432980071852 0x20c401440098002) (w 0x2dc3298c290012 0x1c0c68001000a 0x14b455e80748013 0x16b401381ab0aee)))))) (q (q (q (q (q (w 0x169c06984cb030e 0x66c19c851d132e 0xaa013c00700ba 0x1c7c36d802d0aee) (w 0x308c01386eb0dc6 0x31044498213046a 0xcfc17581650cae 0x1c00280010012)) (q (w 0x262658978800b 0x12013c8b70139 0x207a002c001002e 0x207a00bc86702e6) (w 0x64c014c0330172 0x4f2015c005000e 0xff43ae86b10716 0x9f4016c6ed0dd6))) (q (q (w 0xcb45688405004e 0x17f41b1845b0656 0x194c603869f09ea 0x36c3c6403181ea) (w 0x7c0198825105e 0x52023c0070326 0x289400884f906e6 0x3c019882f0f76)) (q (w 0x11f400f844f0952 0x60402385550326 0xac6558031000e 0xae00280010cd6) (w 0x3d41098b2d0cdd 0x3104175814f0e12 0xac06980d9067e 0xc60158bf70002)))) (q (q (q (w 0xae0158c2d0001 0x50c008837303dd 0x113c00787bb144a 0x21d4254803b0302) (w 0x64402e866b0076 0x1c00280310056 0x30b401440058002 0x14f2008c001000e)) (q (w 0x2fbc09285fb0e1a 0x27bc003857d031e 0x72405085af0e26 0x87c2be811912d2) (w 0x1c24f800f10ee 0x31a015c0b710ce 0xc60038b2b1066 0x8654880770041))) (q (q (w 0x13a40078031107a 0x54446b84c5056e 0x2b2c207848d0996 0x215c015c0b70056) (w 0x131420780208063 0x12342748acb0996 0x20c405b80310043 0x400880050056)) (q (w 0xae17581168023 0x1c595800f1079 0x1014480802c8063 0x116c195832d15a2) (w 0x1a7c27a8027116e 0x194c01880f5180e 0x2d2c048802a804f 0x88c61b80b28057))))) (q (q (q (q (w 0x4bc04c81010bfa 0xfdc01580f90266 0x22f456f82bb02b6 0x143c329801f05d6) (w 0x9c003885d1062 0x7e00880050002 0x2fc10e87d510ed 0x24041fe8035001e)) (q (w 0x121c195832d10ae 0x842768b47116e 0x3d434f84f51956 0x7c0bf81750ca6) (w 0x4600280010022 0x3c0d5857d12d1 0xbac02e80070952 0xcc0c5401f800e))) (q (q (w 0x140008007003e 0x21f4683401f8022 0x146c27387271522 0x72433985af0a2e) (w 0x2140b3849f12d2 0x6ac2be88d70582 0x1c0cd8195001e 0x644003805d02a2)) (q (w 0x140008007003e 0x23f43c6401f8022 0x3d418780330ede 0x12a40c782d30a8a) (w 0x1de2010c00700ba 0xc3c007879911fa 0x1c02e80f51956 0xfdc03c40218042)))) (q (q (q (w 0x2013c19d059a 0x4400f80050042 0x1c2be80268043 0x20f4001402785d6) (w 0x9c00782eb10ee 0x8400f80050002 0xb3436080788007 0x9e003857d031e)) (q (w 0x21dc01382dd0179 0x1ddc3cb8821001e 0x400183591106 0xc3c65580210022) (w 0x6002801f01ea 0x54428c80230e6d 0xf34422887b09c6 0x3d4187800107a2))) (q (q (w 0x6010801f000a 0x44000805d000d 0x418b8b3c8003 0x1600081888007) (w 0x1c9a003c0010d41 0x212444d81e913e2 0x4180401182ca 0x861f88052803f)) (q (w 0x2f1a011c00104c9 0xec0fb402788ae 0x3082015c001093e 0xc6a016c8bd06aa) (w 0x954018cbf70e12 0x410b4035936e 0x146c26d8020808f 0xda010c1210a2e)))))))) (q (q (q (q (q (q (q (w 0x1fc02040378002 0x4073404980f6 0x13e00080e0809b 0x3a2028c0010539) (w 0x414f40538002 0x15e00088f880ab 0xa1a02cc0010849 0x418b405b8002)) (q (w 0x18e000843a80c3 0x222035c0010dc9 0x4553406d8002 0x1c60008a4680df) (w 0x7b2006c0010019 0x468240738002 0x1de0008a2680eb 0x14da03cc0010a19))) (q (q (w 0x4091407d8002 0x206000855280ff 0x148a021c0010085 0x405640858002) (w 0x22600081b0810f 0xd4a009c0010025 0xbbc10040018002 0xb5c4568a1705c6)) (q (w 0x24653488a68117 0x219202ec05d10c1 0x3c431801300d2 0x2401083e28027) (w 0x215c61485df0dda 0x1e1c32988310a66 0x10c007885b050a 0x1dca004c005029e)))) (q (q (q (w 0x1f2c0438041006e 0x128c5528bed0652 0x177c016829b05e2 0xcfc299800912a2) (w 0xa143c3847d016e 0x140a7801300ba 0x54a004c01f001e 0x1ac1b240138ca2)) (q (w 0x7041a6400b8016 0x2449388548043 0x7c007805d001e 0x3c003881c8013) (w 0x1c41540098012 0x240068004801f 0x13c0298040805b 0x215c0158866806f))) (q (q (w 0x26a4037402b805a 0x2ce413b84810ab2 0x14b42708459123e 0x2ec1538726805b) (w 0x1aa2021c165177a 0xb40b580bf108e 0x2ef402186591672 0xc6456d81fb1276)) (q (w 0x21342be8787118a 0x1384453888d113e 0x171a016c00902ca 0x2bc3bf404385ba) (w 0x145c00a83b900ce 0x1a1c32f831d0036 0x59434585bf03fa 0x212444d84e10086))))) (q (q (q (q (w 0x133428b404f81aa 0x21422b8cd70022 0x594270804f035e 0x4600480d50aaa) (w 0x1a0c18e83b70035 0x13e0b28c668037 0x226c021801b0021 0x1b9a008c0d51092)) (q (w 0x22200dc3270646 0x1cc3d080430022 0x35444d884900da 0xb84010401180b6) (w 0x6c02781650b8e 0x1343d081e9009e 0x35444d88490022 0x16f459481828023))) (q (q (w 0x2140018ba50102 0x191c0d780ff008a 0x16c03080890b0e 0x162c00a40218012) (w 0xc30986151652 0x18401085bf1a76 0x1e1c37340038c8e 0x6c02781651312)) (q (w 0x5644d81e9009e 0x1b400880031129 0x35400a87a1009a 0xe015802d0056) (w 0x4641580d51059 0xe002802b0006 0xe00180191039 0xac19484e11159)))) (q (q (q (w 0x7c001802b0766 0xe0158617000e 0x116c4be8351071d 0xa00ac8c501e2) (w 0x69c0614003800e 0xec42c40198302 0x6e00488690006 0x2cec5d081290c51)) (q (w 0x113c1cb80a70b0e 0x208a010c0090946 0x249c00d402b800e 0x1a0200dc0090056) (w 0x23ea009c0570026 0x1064277808b0416 0x250c50b88ad14ea 0x194c61c82850652))) (q (q (w 0x64431402b8036 0x9aa00cc0030076 0x3cc55180410092 0x243c2d683f901f6) (w 0x94c3b982dd0026 0xca444e87cb1792 0xec010885b089e 0x6400184a30cfa)) (q (w 0x6c001803b10c6 0x29d400586e68033 0x53c44e87090056 0x2e00d86531872) (w 0xa00cc019016e 0x3ba00cc0190052 0x1cc42a4021806e 0x1ec25e809a8053)))))) (q (q (q (q (q (w 0x842df8a250d06 0xb743ba80131662 0x2f243e5825310aa 0x113c02b8329113a) (w 0x1443980290006 0x21b400540138032 0x2e00c881f0026 0x64005833f002d)) (q (w 0x2e32580030a1e 0x184487815d1641 0x5e03a882a8027 0x334098808d0275) (w 0x46c24580510186 0x1fc03e862904da 0x1944878d750b7a 0x192402d84a30cfa))) (q (q (w 0x2c8407b815c8033 0x4c0b8801913b2 0x292c251844f0a52 0xc19f809100c6) (w 0x4c01e80168027 0x4e001800b0122 0x24400981a310e1 0x1f2c3bf40138016)) (q (w 0x2ba41948003030a 0x20aa00bc6530652 0x1400180170182 0x3a00bc00b0026) (w 0x5c3d081470a72 0x4e00f80130016 0x4c005801f10e1 0x31400380108017)))) (q (q (q (w 0x13b432d80828027 0x301a00bc00b09ea 0x167c5a3401986c6 0x5e419e80168043) (w 0x64329852d0416 0x5e005801b0042 0x101432d88db0071 0x6600584f5168e)) (q (w 0x301c00c85f90679 0x5e00d800b002e 0x67a00cc9270015 0x1c8400a86a90046) (w 0x231437686e718a6 0x2c0098002802b 0x15f400b40038032 0xe00280030036))) (q (q (w 0xc00389271055 0x5f2001c01f0016 0x8a2005c0030ba2 0x13402381b31442) (w 0x9c29040138952 0xd644554017808e 0xc00688a301aa 0x22a200cc009000a)) (q (w 0xc00c801b803e 0xc3c00b87828033 0x21d422784a901ea 0x5e00280030076) (w 0x2f144db82350061 0x177c46280170f4a 0x41c019882f029e 0xec43a88511146))))) (q (q (q (q (w 0x220c00d80050006 0x4200bc0030032 0x32c434440118766 0x1446284e3005e) (w 0x6606886b30e42 0x1c200dc09f10fd 0x138c5fb80250632 0x59446280f50043)) (q (w 0x47c0068023800a 0x3449b80050012 0x2a012c009000a 0x2e002857d032e) (w 0x2400280f50019 0x2c0ea812a804f 0x42a014c0050afa 0x1e8c3a180270032))) (q (q (w 0x3406a8165118a 0x660048005004a 0x14006801d0045 0x3449b80190012) (w 0x192c0088009000a 0x24002800d000e 0x1d5438b80288023 0x660cb86e30dda)) (q (w 0x6400a82550359 0x142ef8bb90e12 0x20e443d811f002b 0x53c43b80010342) (w 0x440c880071042 0x60048003000a 0x231400080350f2d 0x684410814f0bbe)))) (q (q (q (w 0x4443d88390322 0x60028003000e 0x1e1ee8077114d 0x21240b288c50041) (w 0x3407a801707ba 0x4608f8009000a 0x443d084cf1705 0x1c006816507ba)) (q (w 0x40048005002e 0x361ee800e800f 0x400680070035 0x422000c01700b2) (w 0x6e40eb8c5d0fae 0x21ac3aa800b036a 0x96c37a81490dc6 0xd3c18f83250642))) (q (q (w 0x66c0a7805b177e 0x240028869016e 0xcfc13787950006 0xd32003c00302ae) (w 0xa9c632834905da 0x319c5fb80d10fae 0x2314490803f0f46 0x52005c005029e)) (q (w 0x1e643ce80050afa 0xc2004c0090f1e 0x26dc5338255165a 0x231407a800905e2) (w 0x1c00580050bbe 0x4c03c814f0076 0x2a2002c0170002 0xdcc0474007803e))))))) (q (q (w 0x1a5409b81588013 0x3ac028805519ba 0x12c02f8a250676 0x1c01b807b0012) (w 0x8340098171000a 0x5c00f864300b6 0xb3a002c33f0002 0x33c51084a900b2)) (q (w 0x4c019878d193e 0x12a4002800d02ce 0xc00080170076 0x400f805c8003) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h42 h44 h58 h59 h64 h91 h92 h100 h110 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨⟨(R u100 Z183 100),Z4139,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u128 128)⟩,⟨(R u12 Z566 12),Z1529,Z2420,Z3560⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2675,Z3916⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2973 121)⟩,⟨⟨(R Z323 u5 5),Z4159,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1329 92),Z2252,Z3263⟩,⟨Z689,(R u15 Z1556 15),(R Z2483 u110 110),Z3651⟩,⟨Z924,Z1817,(R u37 (R u21 Z2719 21) 37),Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4089,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨(R u65 Z434 65),(R u92 (R Z1446 u76 76) 92),(R u101 Z2320 101),Z3385⟩,⟨(R (R u15 Z748 15) u143 143),Z1608,(R (R Z2567 u58 58) u178 178),Z3745⟩,⟨Z969,(R u100 Z1867 100),(R u120 Z2795 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4121 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z495,Z1503,Z2388,Z3506⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3866⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1895 101),Z2850,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4041,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1065 85),Z1958,(R u121 Z2934 121)⟩,⟨⟨(R Z272 u5 5),Z4143,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1271 121),Z2201,(R (R Z3210 u110 110) u128 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1536,(R Z2432 u79 79),Z3609⟩,⟨Z894,Z1782,(R u120 Z2680 120),Z3943⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z2977 121)⟩,⟨⟨Z359,Z4166,Z359,Z359⟩,(R u92 (R u91 Z1373 91) 92),(R u100 Z2260 100),Z3321⟩,⟨(R Z719 u110 110),(R u15 Z1563 15),(R (R Z2487 u110 110) u128 128),Z3666⟩,⟨Z929,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101),Z3982⟩⟩,⟨⟨⟨Z88,Z4097,Z88,Z88⟩,(R u85 Z1167 85),(R u120 Z2051 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2339,Z3413⟩,⟨(R u15 Z780 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2588,Z3756⟩,⟨(R u91 Z980 91),(R u37 Z1873 37),Z2806,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R u121 Z2109 121),Z3155⟩,⟨Z505,Z1512,(R u15 Z2392 15),Z3522⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2639,Z3899⟩,⟨(R u92 Z1026 92),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u37 Z1962 37),(R u121 Z2938 121)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,Z1305,Z2217,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1542,Z2437,Z3633⟩,⟨Z899,(R u100 Z1796 100),(R u120 (R u100 Z2685 100) 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4081 u42 42),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2009,(R u121 Z2981 121)⟩,⟨Z404,(R u92 (R u91 Z1421 91) 92),Z2276,Z3325⟩,⟨(R u15 Z725 15),(R u91 Z1580 91),Z2537,Z3690⟩,⟨Z933,(R u100 Z1852 100),Z2771,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4101,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u100 Z2055 100),Z3105⟩,⟨(R u12 Z460 12),(R u85 Z1475 85),Z2349,Z3447⟩,⟨(R u15 (R u12 Z784 12) 15),(R u92 Z1637 92),Z2592,Z3817⟩,⟨Z989,(R u37 Z1880 37),(R Z2830 u56 56),Z4006⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4130,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1221 120),(R Z2164 u110 110),Z3168⟩,⟨(R u12 Z516 12),Z1516,Z2399,Z3546⟩,⟨(R (R Z824 u76 76) u79 79),(R (R Z1734 u36 36) u42 42),Z2645,Z3905⟩,⟨(R u21 Z1045 21),(R u37 Z1908 37),(R (R u120 Z2911 120) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨(R Z296 u69 69),Z4153,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2221,(R Z3259 u128 128)⟩,⟨Z654,Z1546,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨Z906,(R u100 Z1800 100),(R u120 (R u100 Z2690 100) 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3027 121)⟩,⟨(R u1 Z411 1),(R u92 (R u91 Z1427 91) 92),(R u37 Z2290 37),Z3353⟩,⟨(R u15 Z743 15),Z1588,(R (R Z2562 u58 58) u178 178),Z3697⟩,⟨Z946,(R u100 Z1859 100),(R u120 Z2791 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨(R u12 Z473 12),(R u85 Z1493 85),Z2383,Z3498⟩,⟨(R u12 Z788 12),(R u92 Z1649 92),Z2613,Z3823⟩,⟨Z1001,(R u101 Z1890 101),(R u120 Z2840 120),Z4012⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4134,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u120 Z1227 120),(R Z2168 u110 110),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z530 15),Z1520,Z2411,Z3553⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1752 100),Z2651,Z3910⟩,⟨(R u21 Z1052 21),(R Z1931 u166 166),(R u57 Z2926 57),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4037,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨⟨(R u100 Z186 100),Z4140,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1254 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3207 u110 110) u128 128)⟩,⟨(R u12 Z567 12),Z1530,Z2425,Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,(R u100 Z2676 100),Z3917⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2974 121)⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,Z1331,(R u100 Z2254 100),Z3317⟩,⟨Z690,Z1557,(R (R Z2484 u110 110) u128 128),Z3661⟩,⟨Z925,(R u100 Z1845 100),(R u37 (R u21 Z2720 21) 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u100 Z2048 100),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z437 65),Z1447,(R Z2325 u110 110),Z3386⟩,⟨(R (R u15 Z749 15) u143 143),Z1620,Z2574,Z3746⟩,⟨(R u91 Z971 91),(R u100 Z1868 100),Z2796,Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4122 u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨Z502,Z1504,(R u15 Z2389 15),Z3517⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u59 59) u179 179),Z3868⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1896 101),Z2858,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z284,Z4145,Z284,Z284⟩,(R u121 (R u91 Z1274 91) 121),Z2207,Z3211⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1539,(R Z2433 u79 79),Z3610⟩,⟨Z896,Z1785,(R u100 Z2681 100),Z3944⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2978 121)⟩,⟨⟨(R Z375 u136 136),Z4167,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 (R u91 Z1375 91) 92),Z2261,Z3322⟩,⟨(R Z720 u110 110),(R u15 Z1569 15),Z2488,Z3668⟩,⟨Z930,(R u100 Z1849 100),(R u101 (R u85 Z2746 85) 101),Z3983⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4098,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1168 85),Z2052,Z3052⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),Z2343,Z3417⟩,⟨(R u15 Z781 15),(R (R Z1630 u64 64) u160 160),Z2589,Z3810⟩,⟨Z981,(R u37 Z1874 37),Z2823,Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1217 120),Z2112,Z3158⟩,⟨(R Z506 u76 76),Z1513,Z2394,Z3524⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),Z2641,Z3900⟩,⟨(R u92 Z1029 92),Z1905,(R u120 Z2908 120),(R Z4023 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z291,Z4149,Z291,Z291⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2218,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z618,Z1543,Z2439,Z3635⟩,⟨Z901,(R u100 Z1797 100),(R u120 Z2686 120),(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4082 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),Z2011,(R u121 Z2982 121)⟩,⟨Z405,(R u92 (R u91 Z1422 91) 92),(R u37 Z2278 37),Z3327⟩,⟨(R u15 Z730 15),Z1583,Z2541,Z3691⟩,⟨Z934,(R u100 Z1854 100),(R Z2776 u56 56),Z3989⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u120 (R u100 Z2056 100) 120),(R u57 Z3106 57)⟩,⟨(R u12 Z462 12),(R u85 Z1478 85),(R Z2351 u42 42),Z3488⟩,⟨(R u15 Z785 15),(R u92 Z1638 92),Z2593,Z3818⟩,⟨Z990,(R u37 Z1885 37),(R u120 Z2837 120),Z4007⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4131,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1223 120),(R Z2165 u110 110),Z3178⟩,⟨(R u15 (R u12 Z517 12) 15),Z1517,(R u15 Z2400 15),Z3547⟩,⟨(R (R Z828 u76 76) u79 79),(R u100 Z1749 100),Z2646,(R Z3907 u42 42)⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R u57 Z2923 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u37 Z1973 37),(R u121 Z2943 121)⟩,⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1325 92),Z2222,(R Z3260 u128 128)⟩,⟨(R (R Z668 u69 69) u79 79),Z1547,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨Z908,(R u100 Z1801 100),(R u120 (R u100 Z2692 100) 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u100 Z2042 100),(R u121 Z3028 121)⟩,⟨(R u1 Z414 1),(R u92 (R u91 Z1429 91) 92),(R u101 Z2313 101),Z3376⟩,⟨(R (R u15 Z745 15) u143 143),(R u91 Z1592 91),(R (R Z2563 u58 58) u178 178),Z3699⟩,⟨(R Z957 u27 27),(R u100 Z1861 100),(R u120 Z2792 120),(R Z3995 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4117 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R Z484 u42 42),Z1496,Z2385,Z3500⟩,⟨(R u12 Z789 12),(R Z1656 u128 128),(R (R Z2615 u59 59) u179 179),Z3824⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2841 120),Z4013⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4135,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1228 120),(R Z2169 u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),Z1521,Z2413,Z3555⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1753 100),Z2656,Z3911⟩,⟨(R u21 Z1053 21),(R u101 Z1932 101),(R u57 Z2927 57),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4039 u42 42),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨(R Z188 u76 76),Z4141,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1256 u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u12 Z576 12),Z1532,(R Z2430 u79 79),Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),Z1763,(R u120 Z2678 120),Z3941⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u121 Z2975 121)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4161,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1339,Z2255,Z3318⟩,⟨Z700,(R u15 Z1561 15),(R (R Z2485 u110 110) u128 128),Z3663⟩,⟨Z927,(R u100 Z1846 100),(R u101 (R u85 Z2736 85) 101),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),Z2332,Z3388⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),Z2583,Z3747⟩,⟨Z972,(R u100 Z1869 100),Z2797,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4123 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z503,Z1507,Z2390,Z3519⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1678 1) 37),Z2630,Z3896⟩,⟨(R u92 Z1017 92),(R u101 Z1898 101),(R u120 Z2888 120),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z286,Z4146,Z286,Z286⟩,(R u121 (R u91 Z1277 91) 121),Z2213,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1540,(R Z2434 u79 79),Z3613⟩,⟨Z897,(R Z1787 u36 36),(R u100 Z2683 100),Z3946⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4077,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u121 Z2979 121)⟩,⟨Z400,(R u91 Z1384 91),(R u100 Z2263 100),Z3323⟩,⟨(R Z722 u110 110),(R u15 Z1573 15),(R u57 Z2490 57),Z3670⟩,⟨Z931,(R u100 Z1850 100),Z2753,Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u92 Z3094 92)⟩,⟨Z455,(R u21 Z1462 21),Z2344,Z3418⟩,⟨(R u15 (R u12 Z782 12) 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3811⟩,⟨(R u91 Z982 91),(R u37 Z1876 37),Z2824,Z4004⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u120 Z1218 120),Z2147,Z3166⟩,⟨Z512,Z1514,(R u15 Z2395 15),Z3525⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),Z2642,Z3901⟩,⟨(R u92 Z1030 92),(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z292,Z4151,Z292,Z292⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2219,Z3257⟩,⟨(R Z643 u5 5),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z903,(R u100 Z1798 100),(R u100 Z2687 100),Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),Z2020,Z2998⟩,⟨Z406,(R u92 (R u91 Z1424 91) 92),(R u37 Z2281 37),Z3328⟩,⟨(R u15 Z731 15),(R u91 Z1584 91),Z2548,Z3694⟩,⟨Z936,(R u100 Z1855 100),(R Z2777 u56 56),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4114 u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u120 Z2057 120),(R u57 Z3111 57)⟩,⟨(R u12 Z470 12),(R u85 Z1481 85),(R Z2354 u42 42),Z3489⟩,⟨(R u15 Z786 15),(R u92 Z1643 92),Z2594,Z3820⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120),Z4008⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4132,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1224 120),(R Z2166 u110 110),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1518,(R u15 Z2401 15),Z3548⟩,⟨Z830,(R u100 Z1750 100),Z2647,Z3908⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u57 Z2924 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z305 15),Z4157,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u92 Z1326 92),Z2250,(R Z3261 u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),Z1551,Z2470,Z3645⟩,⟨Z921,Z1808,(R u37 (R u21 Z2710 21) 37),Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u120 (R u100 Z2043 100) 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u1 Z415 1),(R u92 Z1431 92),(R u101 Z2316 101),Z3380⟩,⟨(R (R u15 Z746 15) u143 143),(R u91 Z1597 91),(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨(R Z962 u27 27),(R u100 Z1865 100),(R u120 Z2793 120),(R Z3996 u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4118 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R Z2086 u42 42),(R u121 Z3132 121)⟩,⟨Z491,Z1500,(R u15 Z2386 15),Z3501⟩,⟨(R u12 Z790 12),Z1659,(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2842 120),Z4014⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4136,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1235,Z2170,Z3193⟩,⟨(R u91 Z558 91),Z1524,Z2414,Z3557⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1754 100),Z2662,Z3913⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),(R u57 Z2928 57),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4040,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1064 85),(R Z1957 u110 110),(R u121 Z2933 121)⟩,⟨⟨Z262,Z4142,Z262,Z262⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u110 110)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1533,(R Z2431 u79 79),Z3603⟩,⟨Z883,Z1765,(R u120 (R u100 Z2679 100) 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u121 Z2976 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4165,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R u91 Z1372 91) 92),(R u100 Z2257 100),Z3319⟩,⟨Z709,Z1562,(R Z2486 u128 128),Z3665⟩,⟨Z928,(R u100 Z1847 100),(R u101 (R u85 Z2742 85) 101),Z3981⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,(R u85 Z1166 85),(R u100 Z2050 100),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u65 Z441 65),(R u21 Z1455 21),Z2333,Z3412⟩,⟨(R u15 (R u12 Z778 12) 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3749⟩,⟨(R u91 Z979 91),(R u100 Z1870 100),Z2804,Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨Z504,Z1511,(R u15 Z2391 15),Z3521⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2636,Z3898⟩,⟨(R u92 Z1023 92),(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨Z287,Z4147,Z287,Z287⟩,Z1288,Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1541,Z2435,Z3632⟩,⟨Z898,(R Z1788 u36 36),(R u120 Z2684 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z2000 101),(R u121 Z2980 121)⟩,⟨Z402,(R u91 Z1393 91),(R u100 Z2266 100),Z3324⟩,⟨(R Z723 u110 110),(R Z1575 u27 27),(R u121 Z2516 121),Z3689⟩,⟨Z932,(R u100 Z1851 100),Z2770,Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u120 (R u100 Z2054 100) 120),(R Z3099 u128 128)⟩,⟨Z459,(R Z1470 u157 157),Z2345,Z3446⟩,⟨(R u15 (R u12 Z783 12) 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2591,Z3816⟩,⟨Z985,(R u37 Z1879 37),(R Z2829 u56 56),Z4005⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4128,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1220,Z2163,Z3167⟩,⟨(R u15 (R u12 Z513 12) 15),Z1515,(R u15 Z2398 15),Z3545⟩,⟨Z823,Z1712,Z2644,Z3903⟩,⟨Z1038,(R u37 Z1907 37),(R (R u120 Z2910 120) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2220,(R Z3258 u128 128)⟩,⟨Z651,Z1545,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨Z904,(R u100 Z1799 100),(R u100 Z2689 100),Z3952⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1132 21),Z2026,(R u121 Z3026 121)⟩,⟨(R u1 Z408 1),(R u92 (R u91 Z1425 91) 92),(R u37 Z2284 37),Z3351⟩,⟨(R u15 Z734 15),(R u91 Z1586 91),Z2560,Z3696⟩,⟨Z943,(R u100 Z1858 100),(R u120 Z2790 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4115 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,Z2064,(R u57 Z3112 57)⟩,⟨(R u12 Z471 12),(R u85 Z1490 85),Z2382,Z3491⟩,⟨(R u15 Z787 15),Z1646,Z2610,Z3821⟩,⟨Z995,(R u101 Z1889 101),(R u120 Z2839 120),Z4011⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4133,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1226 120),Z2167,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),Z1519,Z2409,Z3550⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1751 100),Z2649,Z3909⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),(R u57 Z2925 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R u121 Z2945 121)⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u92 Z1328 92),(R u100 Z2251 100),(R Z3262 u128 128)⟩,⟨Z671,Z1553,(R (R Z2482 u110 110) u128 128),Z3649⟩,⟨Z922,Z1811,(R u37 (R u21 Z2716 21) 37),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u120 Z2045 120),(R u121 Z3036 121)⟩,⟨(R u1 Z421 1),(R u92 Z1438 92),(R u101 Z2317 101),Z3382⟩,⟨(R (R u15 Z747 15) u143 143),Z1606,(R (R Z2566 u58 58) u178 178),Z3742⟩,⟨(R u91 Z967 91),(R u100 Z1866 100),(R u120 Z2794 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4119 u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨Z492,Z1501,Z2387,Z3505⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),(R Z2617 u179 179),Z3854⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1894 101),Z2849,Z4015⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4138,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1242 57),Z2188,(R (R Z3205 u110 110) u128 128)⟩,⟨(R (R Z560 u76 76) u79 79),Z1525,Z2416,Z3559⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,(R u120 Z2674 120),Z3915⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
