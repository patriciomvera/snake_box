import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2676426 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1433647) (lf 1531274456545771540) (lf 3424537)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 139103053717709) (lf 3539273)) (node (lf 6715326495144419672198) (lf 864796144299262110) (lf 128108608430249) (lf 3252619)) (node (lf 125905692598437) (lf 1477220814650114056) (lf 8389615675) (lf 138549069316126))) (node (node (lf 11074117765) (lf 1450033) (lf 188022327394326) (lf 3424553)) (node (lf 46730922074117) (lf 4228358203) (lf 193520556703776) (lf 3359063)) (node (lf 972861642219094152) (lf 1153027620231151776) (lf 15906676909) (lf 3539327)) (node (lf 56628540137479) (lf 7315497029) (lf 141304224522429) (lf 125356405981236))) (node (node (lf 13355901063) (lf 11879686289) (lf 14564384969) (lf 3473717)) (node (lf 17044108140563) (lf 11658630518499585720364) (lf 1603340847750594628) (lf 3490145)) (node (lf 35736342749201) (lf 112713432342661) (lf 17248936145) (lf 98966247473176)) (node (lf 26940786663433) (lf 14966989007) (lf 141304224555201) (lf 138551351017536))) (node (node (lf 92919001325701) (lf 837769598330101906) (lf 14698569883) (lf 3473729)) (node (lf 84023517546408279781031942) (lf 35738356211743) (lf 1612345298024710182) (lf 3178861)) (node (lf 123708011454617) (lf 12027736550504854511622) (lf 679987) (lf 1736788)) (node (lf 1532079) (lf 1728595) (lf 3449251) (lf 126458870415456)))) (node (node (node (lf 9798992004) (lf 4228243495) (lf 121510599237829) (lf 3277083)) (node (lf 5570224147) (lf 1396149973036711958) (lf 123710025162959) (lf 3260747)) (node (lf 10330320810210796666888) (lf 35738356260897) (lf 1908937) (lf 3375485)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 16980599003) (lf 109962437656616))) (node (node (lf 1105927) (lf 35737416605737) (lf 119311441649815) (lf 3162411)) (node (lf 10182981044251920580612) (lf 16845873339) (lf 9445746397716005191840) (lf 3490135)) (node (lf 1270064576834265106) (lf 1613893) (lf 130307497500845) (lf 92368640737296)) (node (lf 100617059377319) (lf 15906513101) (lf 1153060609606779068) (lf 116560447045686))) (node (node (lf 40133852209159) (lf 1466419) (lf 14564368585) (lf 3408183)) (node (lf 30238650343447) (lf 139100906021045) (lf 1603340847750348836) (lf 3342691)) (node (lf 53328528744465) (lf 125907840311429) (lf 17248919729) (lf 116558433779736)) (node (lf 1333091880732508168) (lf 1712209) (lf 17248821441) (lf 125357748158536))) (node (node (lf 110512261243017) (lf 33538661720085) (lf 68725718605909) (lf 3178821)) (node (lf 87421443301511) (lf 4362592287) (lf 1071984270166999238) (lf 3162479)) (node (lf 1351717) (lf 127007083520135) (lf 1859795) (lf 1884262)) (node (lf 4094042157) (lf 6107619411) (lf 3383707) (lf 138553901154406)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 990910679573217428) (lf 3522847)) (node (lf 12013723795) (lf 105015642841255) (lf 122609976598687) (lf 3244369)) (node (lf 1261025489527685128) (lf 1441187619047604256) (lf 1941613) (lf 3506557)) (node (lf 1026915284316102788) (lf 181425459019852) (lf 2072701) (lf 125355600674856))) (node (node (lf 2617368583) (lf 11215908654132681342992) (lf 999917878962077846) (lf 3326251)) (node (lf 117110136283283) (lf 1548349) (lf 6913040483) (lf 3178845)) (node (lf 10551816850933027094542) (lf 46734143692805) (lf 7449927727) (lf 116557896908816)) (node (lf 127004935774343) (lf 15906480269) (lf 25636585534) (lf 126456051843126))) (node (node (lf 40133852209157) (lf 3959873587) (lf 14564270233) (lf 3522871)) (node (lf 47832447000599) (lf 139100905971885) (lf 1044961022799544484) (lf 3457381)) (node (lf 10625756967207516225552) (lf 1630279) (lf 1153052362329948336) (lf 126454038577176)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 3227907) (lf 123159530176596))) (node (node (lf 87420906365063) (lf 1387141674136010772) (lf 68725718556749) (lf 3211591)) (node (lf 118207768879239) (lf 96111964126363120197550110) (lf 15638257893) (lf 3309935)) (node (lf 29139809902597) (lf 1035941177416278150) (lf 17181769944) (lf 100066161770526)) (node (lf 11879686309) (lf 14698586323) (lf 3178773) (lf 11879686309)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 1761367) (lf 3227943)) (node (lf 29138736029715) (lf 100617260679318) (lf 53332555735073) (lf 3424597)) (node (lf 119307817394327) (lf 106115557105825) (lf 1639370194458083372) (lf 3408255)) (node (lf 30239321546759) (lf 14631420108) (lf 1711436586065690684) (lf 109963242962996))) (node (node (lf 10134560903) (lf 11879702673) (lf 119311441764505) (lf 3309875)) (node (lf 117110136283269) (lf 35738221977645) (lf 1876069) (lf 3375457)) (node (lf 8191210140627843072142) (lf 11953868503918762827780) (lf 16040714415) (lf 138548129792016)) (node (lf 1035923583082487942) (lf 5436465167) (lf 17249050849) (lf 117660629778496))) (node (node (lf 40134926016521) (lf 12550840499) (lf 14967087323) (lf 3350935)) (node (lf 47832447049751) (lf 35738356244535) (lf 61029808365639) (lf 3408231)) (node (lf 106113677910161) (lf 47833655336967) (lf 1007699) (lf 1474612)) (node (lf 483373) (lf 15101206733) (lf 3318163) (lf 123159664394326))) (node (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 123709890978005) (lf 3408201)) (node (lf 100615985488007) (lf 106115691372703) (lf 1908967) (lf 3391859)) (node (lf 55528894275589) (lf 44535120453641) (lf 17181769944) (lf 117658348077086)) (node (lf 11611185293) (lf 981902380739747986) (lf 3277079) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 3288719399) (lf 1531270608053633044) (lf 3473689)) (node (lf 1543675923) (lf 30239992635415) (lf 1135030266232520908) (lf 3162443)) (node (lf 7895918115861830975622) (lf 860289795624386718) (lf 1908965) (lf 3449251)) (node (lf 99517145063557) (lf 1477224663142154248) (lf 1007707) (lf 98967321215016))) (node (node (lf 11074183301) (lf 35737416622121) (lf 119311441748167) (lf 3457321)) (node (lf 46732801155093) (lf 4094124083) (lf 1585320401323032608) (lf 3408215)) (node (lf 972865490711134344) (lf 9445602264933595480224) (lf 16980484301) (lf 83572547584016)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 139104127525053) (lf 126455917625396))) (node (node (lf 13356032135) (lf 12953460905) (lf 119311441666201) (lf 3506485)) (node (lf 30238247673875) (lf 11658900734477227950124) (lf 1603340847750594596) (lf 3514795)) (node (lf 53328528793617) (lf 125908377215173) (lf 17248936113) (lf 100065759117336)) (node (lf 26940786647049) (lf 14966972615) (lf 2105569) (lf 116561655005256))) (node (node (lf 110511187370117) (lf 1482805) (lf 1810525) (lf 3506497)) (node (lf 87421443301523) (lf 4362592311) (lf 128108608413863) (lf 3244397)) (node (lf 123708011454609) (lf 118211393167559) (lf 1666398938913718322) (lf 1753174)) (node (lf 12483674284) (lf 5839167571) (lf 3482023) (lf 138553498501216)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 121510599237781) (lf 3326235)) (node (lf 10134659219) (lf 1396146124410372118) (lf 123710025162911) (lf 3293515)) (node (lf 10330320810210796666888) (lf 35738356162593) (lf 1908905) (lf 3391869)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 16980598971) (lf 116559507521576))) (node (node (lf 2617319431) (lf 35737416605713) (lf 999917878962176198) (lf 3195179)) (node (lf 10182981059645083369476) (lf 16845889723) (lf 9445746397715736690848) (lf 3539287)) (node (lf 1302559) (lf 46734412161093) (lf 1135037413527748780) (lf 98965710602256)) (node (lf 127005338443943) (lf 14832738501) (lf 1153060608667254972) (lf 117659958689846))) (node (node (lf 40134925950983) (lf 3691421747) (lf 14564368537) (lf 3424567)) (node (lf 47830836387863) (lf 106115557138605) (lf 128108474179749) (lf 3375461)) (node (lf 53330676293657) (lf 125908377182341) (lf 17248690353) (lf 117657945423896)) (node (lf 1333091880732491784) (lf 53331750412361) (lf 3162371) (lf 126457259802696))) (node (node (lf 95117487743109) (lf 1387141674136125476) (lf 53332555767885) (lf 3227973)) (node (lf 100615985504407) (lf 4228341815) (lf 1071984270166999206) (lf 3211631)) (node (lf 29140078370853) (lf 127008023109831) (lf 1859763) (lf 2064508)) (node (lf 7315267629) (lf 5839151123) (lf 3211535) (lf 7315267629)))) (node (node (node (lf 2483200005) (lf 12819243183) (lf 972894631594852500) (lf 3244321)) (node (lf 14161207443) (lf 105015642742935) (lf 1008928926708973774) (lf 3293521)) (node (lf 1261025489527668744) (lf 1441187618913386528) (lf 68726792429645) (lf 3539325)) (node (lf 1368103) (lf 1695949) (lf 68727732019293) (lf 126455112319016))) (node (node (lf 2617434119) (lf 11879702697) (lf 123709622509781) (lf 3178801)) (node (lf 99516071190661) (lf 35738222026805) (lf 194620404039779) (lf 3277149)) (node (lf 122608365609119) (lf 55530236715013) (lf 1648378493358686254) (lf 123154966773776)) (node (lf 127005875364007) (lf 1695823) (lf 25636487230) (lf 138550679928886))) (node (node (lf 40134925950981) (lf 3691405331) (lf 8265118743802991411352) (lf 3178813)) (node (lf 47830836371475) (lf 864795044787683500) (lf 1062975421309026468) (lf 3506533)) (node (lf 88521357598865) (lf 47834058006599) (lf 1153052362061512880) (lf 138548666662936)) (node (lf 1044928033423917192) (lf 12396576851988690042896) (lf 3252619) (lf 125358553464916))) (node (node (lf 96217938927759) (lf 103366241173668) (lf 12839366271999406669900) (lf 3227975)) (node (lf 118209782161559) (lf 106115691405495) (lf 15638257893) (lf 3342703)) (node (lf 55528894308389) (lf 1035945575865442438) (lf 2097384) (lf 105563719991326)) (node (lf 12685025453) (lf 14295916691) (lf 3227925) (lf 12685025453)))) (node (node (node (lf 10000343173) (lf 12819226767) (lf 188022327492678) (lf 3309863)) (node (lf 46730922074131) (lf 104465886920854) (lf 193520556802128) (lf 3473749)) (node (lf 119307817394325) (lf 141300197728417) (lf 1639378441399271468) (lf 3441023)) (node (lf 56628540153895) (lf 6241787981) (lf 1711436586065559612) (lf 116560312827956))) (node (node (lf 11208302727) (lf 11879686313) (lf 123709622509769) (lf 3375413)) (node (lf 810731505810817156) (lf 68723839311925) (lf 59930162520101) (lf 3408225)) (node (lf 1318945) (lf 11953940561512800755716) (lf 131407076245678) (lf 1245208)) (node (lf 1384489) (lf 7449731143) (lf 17249050817) (lf 123158187999296))) (node (node (lf 40134926082057) (lf 12148170899) (lf 16846135515) (lf 3375425)) (node (lf 47832446984199) (lf 35738356244511) (lf 61029808136231) (lf 3424615)) (node (lf 123705863954577) (lf 56630687948871) (lf 1007667) (lf 1490998)) (node (lf 163831125229612) (lf 15101206729) (lf 3326211) (lf 125358687682646))) (node (node (lf 7674638247921714299016) (lf 103366241058964) (lf 139103053766869) (lf 3424585)) (node (lf 118208171532423) (lf 106115691307167) (lf 15638257833) (lf 3424627)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 2056315) (lf 123155906297886)) (node (lf 15906218149) (lf 1744981) (lf 3293463) (lf 15906218149))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 1531274456545656852) (lf 3490073)) (node (lf 1812111379) (lf 34638307581975) (lf 123710025195735) (lf 3195211)) (node (lf 1253401) (lf 1581121) (lf 15638241481) (lf 3187075)) (node (lf 125906229469349) (lf 1477224663142137864) (lf 1007675) (lf 100066832859176))) (node (node (lf 13221666949) (lf 26941189333009) (lf 119311441748119) (lf 3506473)) (node (lf 46732801122309) (lf 4228341811) (lf 123709890961569) (lf 3424599)) (node (lf 972865490711117960) (lf 1153027620231053472) (lf 16980484269) (lf 1179664)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 1153060609606910172) (lf 105565330604086))) (node (node (lf 1122313) (lf 11879653521) (lf 14564384921) (lf 3522869)) (node (lf 47830433718291) (lf 106115557187765) (lf 1603336999258325028) (lf 3539297)) (node (lf 53330676293663) (lf 125907571875973) (lf 15906709713) (lf 105563317338136)) (node (lf 1333091880732508196) (lf 16040714439) (lf 2105537) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 33538661834773) (lf 53332555817045) (lf 3522881)) (node (lf 100615582834835) (lf 35738356146207) (lf 127008828350631) (lf 3309933)) (node (lf 1008894837821472912) (lf 127007486189767) (lf 2056419) (lf 1835104)) (node (lf 1417261) (lf 6107603027) (lf 3514795) (lf 126459138850916)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 119311307415701) (lf 3359007)) (node (lf 12013707411) (lf 1396149973036613654) (lf 123710025097375) (lf 3342667)) (node (lf 1261025489527685140) (lf 1441187619047702576) (lf 15638012073) (lf 3416479)) (node (lf 810742502202318980) (lf 8560262142083443753096) (lf 16846119099) (lf 117659019165736))) (node (node (lf 4764803079) (lf 35737416572945) (lf 999917878962176150) (lf 3244331)) (node (lf 99516071190675) (lf 12550824091) (lf 9445746396616225063072) (lf 3359067)) (node (lf 10551816850933027127318) (lf 55530505183301) (lf 1957999) (lf 105562780467216)) (node (lf 100616656707719) (lf 15906480325) (lf 25636585582) (lf 123157516910646))) (node (node (lf 22541129293829) (lf 3959857203) (lf 15101272265) (lf 3473719)) (node (lf 30238247673863) (lf 139101174472885) (lf 1062977070778040516) (lf 3391845)) (node (lf 53330676293649) (lf 954875284611965060) (lf 1153052362330144944) (lf 123155503644696)) (node (lf 97318121824421) (lf 44535523123217) (lf 3187075) (lf 138551887888456))) (node (node (lf 112161729912964) (lf 1387141674136125460) (lf 68725987057749) (lf 3293509)) (node (lf 118208171548823) (lf 4228309039) (lf 1044962122311188646) (lf 3244399)) (node (lf 24741763391493) (lf 127008023044231) (lf 1728691) (lf 92369580261406)) (node (lf 7315234853) (lf 6107586579) (lf 3293455) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 12819226791) (lf 990909030104334484) (lf 3309861)) (node (lf 14161240211) (lf 104465887019174) (lf 1008928926708908190) (lf 3375445)) (node (lf 88520954929301) (lf 106115691421857) (lf 68726792429613) (lf 3359103)) (node (lf 30239724216359) (lf 1794253) (lf 68726792364093) (lf 100067638165556))) (node (node (lf 4764917767) (lf 106114751783057) (lf 119311441764553) (lf 3211569)) (node (lf 117108257235077) (lf 68723839311931) (lf 15504023779) (lf 3342685)) (node (lf 7010483411371519295630) (lf 55531042086981) (lf 16040911055) (lf 125353990062096)) (node (lf 127005875298439) (lf 5436465223) (lf 210014909087806) (lf 109964048269376))) (node (node (lf 22541666230281) (lf 11289668611578937106450) (lf 6241869851) (lf 3326269)) (node (lf 47832446984211) (lf 1135012671898730668) (lf 1062977070777794724) (lf 3539301)) (node (lf 106113677910169) (lf 56630151028807) (lf 1153051262549885104) (lf 1294366)) (node (lf 1044931881915957384) (lf 15101206735) (lf 3260675) (lf 126458065109076))) (node (node (lf 113810124972175) (lf 103366241173652) (lf 12839492374438441861196) (lf 3293511)) (node (lf 100615985488019) (lf 106115691405471) (lf 128108608659657) (lf 3482023)) (node (lf 55528088969221) (lf 1646665) (lf 2097368) (lf 109961766567966)) (node (lf 15906250925) (lf 14698602707) (lf 3277077) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 188022327492630) (lf 3375401)) (node (lf 46732801122323) (lf 855784546461073558) (lf 193520556802080) (lf 3490133)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 16980484325) (lf 3473791)) (node (lf 56627600613383) (lf 7315529805) (lf 14020088513050138345532) (lf 117659824472116))) (node (node (lf 13355786375) (lf 106114751766673) (lf 15101272279) (lf 3391797)) (node (lf 954846693886673028) (lf 68723839311917) (lf 55531981545509) (lf 3440993)) (node (lf 35736342749209) (lf 11953940565911115702276) (lf 17248936173) (lf 86871619387416)) (node (lf 26940786663461) (lf 7449731087) (lf 17249050849) (lf 125357211287616))) (node (node (lf 84122371432583) (lf 12550856883) (lf 16846151899) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 4362592315) (lf 1612349146651181126) (lf 3457383)) (node (lf 123708011454623) (lf 47834057990151) (lf 811091) (lf 1572928)) (node (lf 1433773) (lf 14027399313) (lf 3350935) (lf 126458199326806))) (node (node (lf 7674638256168252850316) (lf 1499191) (lf 123709890928845) (lf 3457353)) (node (lf 118209782210711) (lf 105015911309471) (lf 15638257865) (lf 3506547)) (node (lf 99517413531813) (lf 1477224663142154308) (lf 1024123) (lf 125354929586206)) (node (lf 15906349229) (lf 51132995510293) (lf 3375385) (lf 15906349229))))) (node (node (node (node (lf 1204359) (lf 7449485359) (lf 119311307530389) (lf 3522841)) (node (lf 3422724115) (lf 1396149973036711974) (lf 123710025195679) (lf 3244363)) (node (lf 18143619768341) (lf 35738356260913) (lf 15638241449) (lf 3219847)) (node (lf 125905424130181) (lf 119310502125705) (lf 8255135803) (lf 105564391079976))) (node (node (lf 13221798021) (lf 35737416622097) (lf 122610110881991) (lf 3522857)) (node (lf 10182836929063844724740) (lf 12819341499) (lf 9445746397716005191888) (lf 3473751)) (node (lf 1270046982769172498) (lf 1153027620096835744) (lf 139104127590573) (lf 86871082516496)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 1153060609606910140) (lf 109963377180726))) (node (node (lf 22541666164743) (lf 12953460881) (lf 15101272277) (lf 3359031)) (node (lf 17044108140551) (lf 139101174472891) (lf 13134568224772871192612) (lf 3228003)) (node (lf 35736342700049) (lf 125908377247941) (lf 15906709681) (lf 109961363914776)) (node (lf 1333088032240467976) (lf 16040845519) (lf 17248821441) (lf 123158724870216))) (node (node (lf 92919001391241) (lf 29140480991253) (lf 68725987057755) (lf 3547567)) (node (lf 118207768879251) (lf 4362592303) (lf 131407143297191) (lf 3342701)) (node (lf 1008911880453079192) (lf 127008023060679) (lf 2056371) (lf 1867876)) (node (lf 3288703013) (lf 5704933395) (lf 3547567) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 7449468943) (lf 990910679573217476) (lf 3490079)) (node (lf 14161191059) (lf 11437260579116744491030) (lf 122610245099679) (lf 3211601)) (node (lf 1261021641035644936) (lf 1441187619047702560) (lf 15638012073) (lf 3441021)) (node (lf 1026919682631073957) (lf 745551) (lf 138555311210682) (lf 123156577386536))) (node (node (lf 1543626759) (lf 11215841098488869093392) (lf 972895731106496662) (lf 3309867)) (node (lf 117108257235091) (lf 16845856923) (lf 1859683) (lf 3391835)) (node (lf 10551816850933027127310) (lf 55531042054213) (lf 7449927759) (lf 109960827043856)) (node (lf 127005875314855) (lf 15906611405) (lf 210014909087806) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 3557187603) (lf 15101272217) (lf 3506487)) (node (lf 47830433718279) (lf 139101174472877) (lf 1062977070778040484) (lf 3424613)) (node (lf 10625612834976808763408) (lf 1026932878649892996) (lf 1071986469257216176) (lf 125354526933016)) (node (lf 792726454291169416) (lf 53331750395977) (lf 3195139) (lf 117661971955796))) (node (node (lf 9961593105863934074886) (lf 1387137825643986964) (lf 68725987057741) (lf 3342661)) (node (lf 100615582834823) (lf 4228309023) (lf 1071984270166769830) (lf 3285391)) (node (lf 55528357437477) (lf 963883583378350214) (lf 137454121795762) (lf 98966650126366)) (node (lf 7315365933) (lf 14430150867) (lf 3326223) (lf 7315365933)))) (node (node (node (lf 4630814725) (lf 11745419407) (lf 990910679573102740) (lf 3211559)) (node (lf 1220629) (lf 104465887019158) (lf 1843297) (lf 3391829)) (node (lf 119307280507029) (lf 141300197744801) (lf 68726792233005) (lf 3383707)) (node (lf 56628003282983) (lf 1794255) (lf 1711436586065690716) (lf 105565196386356))) (node (node (lf 4765048839) (lf 12953460911) (lf 14564384981) (lf 3227955)) (node (lf 117110136316053) (lf 68723570860085) (lf 15436906723) (lf 3318163)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 16040911023) (lf 126453501706256)) (node (lf 819750800968704134) (lf 7449747535) (lf 2105597) (lf 116561118134336))) (node (node (lf 40133852274697) (lf 12282405043) (lf 12765696388745191374874) (lf 3211583)) (node (lf 47830836371463) (lf 1564735) (lf 1892455) (lf 3359079)) (node (lf 123705863954585) (lf 56630687899719) (lf 1007715) (lf 1376296)) (node (lf 1044931881915941000) (lf 14027448465) (lf 3293443) (lf 138552693194836))) (node (node (lf 44531361898505) (lf 99517749035156) (lf 12839492372788973043788) (lf 3375433)) (node (lf 118209782145171) (lf 106115691372719) (lf 128108608659625) (lf 3359091)) (node (lf 55528894341157) (lf 40136939708425) (lf 1900760) (lf 116558836432926)) (node (lf 12684992677) (lf 14430134419) (lf 3211543) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 3408169)) (node (lf 29138736029701) (lf 1531963) (lf 1585320401323032608) (lf 3539285)) (node (lf 972865490711134356) (lf 1153027620231151792) (lf 15906676941) (lf 3506559)) (node (lf 56628540203047) (lf 6241755205) (lf 1711436585126035516) (lf 123157382692916))) (node (node (lf 11208417415) (lf 12953460909) (lf 123709622509721) (lf 3424565)) (node (lf 1237015) (lf 68723570810925) (lf 59930162274341) (lf 3473761)) (node (lf 53328528793625) (lf 117111747322053) (lf 16040960209) (lf 92369177608216)) (node (lf 22542605918217) (lf 14027448519) (lf 17249050817) (lf 126456722931776))) (node (node (lf 84122371432581) (lf 12282388627) (lf 14967070875) (lf 3440961)) (node (lf 84023517438318590189256710) (lf 35738356211759) (lf 1612349146651181094) (lf 3539303)) (node (lf 106113677861009) (lf 56630687883271) (lf 811059) (lf 1638472)) (node (lf 1532077) (lf 15101206673) (lf 3416479) (lf 125359358771296))) (node (node (lf 7674638256168252850312) (lf 34638307680295) (lf 139103322218709) (lf 3490121)) (node (lf 118209782145159) (lf 105015642808479) (lf 15638257833) (lf 3539315)) (node (lf 95119098552453) (lf 12101424440460528091144) (lf 8389615707) (lf 126454441230366)) (node (lf 15906218125) (lf 1531274456545771588) (lf 3408153) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a3f5c3570835 0x1c0c35e47ed86b6 0x12743f8c6010fdf 0x1fd612b82968fe7) (w 0xbbc3fbc57d0b61 0x1fee1f1841c8ff3 0x1b323fec5590b61 0x1a8421047ff8e1a)) (q (w 0x444400c5fd0bd2 0x92c051826c9007 0x201e38b86a0900b 0xe0421088098cee) (w 0x157c145480b86ae 0x179436e864f09c2 0x108435386a90bc6 0x191a2f1c3570336))) (q (q (w 0x203e2fe880d8e2e 0x1aec408c70d0e15 0x205624e85971027 0x13aa40bc51308de) (w 0x34408648198ad6 0x207640385fc9037 0x193c2d8855b0511 0x1aa42f085e50e36)) (q (w 0x158420e481f8d4a 0x208e12582889043 0x22412c3e30801 0x1c52413c0ad0166) (w 0x20ae38488298e2e 0x20b62be859b0b62 0x20be07180e90011 0x20c62f487150b65)))) (q (q (q (w 0x78a419c7190b65 0x137217ac2f505f6 0x11243db42fb8962 0x11443e148358f6a) (w 0x11243a448378896 0x1f1a41bc8370e8e 0x1d3241cc451089e 0x20e641c8747089a)) (q (w 0x20ee35087170d29 0x1a1241ec70d0cb9 0x5543bd483f8e0e 0x1c5c35c484182c2) (w 0x1284422c7151087 0x212641d8402908f 0x1bde2f486f70ac5 0x212e2f487150b61))) (q (q (w 0x1c0c31f484d8cb6 0x2146383862a909f 0x127e2ef86bb093d 0x214e36e86f50d4d) (w 0x131242ac80d0c75 0x1c542d648578aba 0x1c6c2da48598bd2 0x1a5a42dc6db0bc2)) (q (w 0x217e35d885d8e1a 0x106c421c8430d41 0x218e41886b890c3 0x198c432c6c30d81) (w 0x21a641e863c90cf 0x1a5a435c367085d 0x15f42d6449f893e 0x21be006826e90db))))) (q (q (q (q (w 0x9ba438c7030d31 0x21ce34e85e50c86 0x194a43ac5590b59 0x179438f48778e0a) (w 0x21ee42385b090f3 0x103a43ec70d0d75 0xb8c2d8487f867e 0x196a441c57d1103)) (q (w 0x196c18848858e2e 0x221e2d787150bd2 0x15e2444c80d0cb5 0x5f40f1488b8a12) (w 0x1d6405b8760911b 0x2246228875e911f 0xc42449c4510f31 0x191c143489585c6))) (q (q (w 0x22661ed84ac912f 0x16aa44dc24b04dd 0x17642fd489d8a3a 0x18bc35b868a8bb3) (w 0x222fdc1db0722 0x143c2bb489f8162 0x228e16685a89143 0x18c60ed85dd0c61)) (q (w 0x106a452c3ef0821 0x157c26248a78ffa 0x22ae2c581e29153 0x78a456c25704e9) (w 0x1c3431e48af83e2 0x1a7436186429163 0x21ce43984029167 0x11143e248b58496)))) (q (q (q (w 0x1bd434d48b788a2 0x131420188b98da2 0x22f60d784ee9177 0x1c5245fc1a90535) (w 0x127c2024885910a 0x2306361869c893f 0x230e3e881610f6d 0x1b5a462c48b0861)) (q (w 0x232636588c78e2e 0x16c2465c5830b61 0x158420148cd8ab6 0x18be31781da919f) (w 0x16ca468c3ab0731 0x8ec0eb48d38a5a 0x235e3fe841c91ab 0x236607880e70011))) (q (q (w 0x20be46c882f0ef1 0x3bc46cc0e50011 0x2376444830e91b7 0x9b4427c84f0e1d) (w 0x2386381870e91bf 0x9c4427c84f0b35 0x227e05c889e91c7 0x1974472c2e3061d)) (q (w 0x92c136863d0bbe 0x2be057800891cf 0xc4a474c57d0b35 0xa1a475c2210276) (w 0x17a432388ed85c6 0x23c632d830e91df 0xc7610a82110639 0x237617188dd050d)))))) (q (q (q (q (q (w 0xc3c41ec83d0e15 0x1884381865e91e7 0x117e22f849291eb 0x23be44a88ef0cb5) (w 0x9aa2c6c58d0add 0x1a8420d484f909e 0x11242bb48f78bd2 0x23ee045800891f3)) (q (w 0x103c208842d004a 0x23f61f7845b08ba 0x14cc1c8883f0dd5 0x1c6c35488a6907f) (w 0x192c32785e10bca 0x1a92453c2e3050e 0x240638d88ff8e06 0x158444089038836))) (q (q (w 0x19ea453c8a70ab6 0x241e35e89058e06 0x242e25089098706 0x192e38d87030c95) (w 0x1c8a486c5b1050e 0x1c042e8490f80b2 0x244e16881e29223 0x244a48ac7030c41)) (q (w 0x244434349138592 0x14ca488c3910002 0x15f43fb85ad05ce 0xa5c155858e922f) (w 0x166a48cc25f0ade 0x166a48dc5df0e16 0x223413b48139026 0x2476125826a911b)))) (q (q (q (w 0x130a48fc7010d0d 0x95c13b49218aae 0x23de47b86949247 0x19e634b870d0cf1) (w 0x78a44bc5e9112d 0xac413a492584b2 0x24a61258286924f 0x16c2495c1730989)) (q (w 0xba443d492d908a 0x176e2ee85da90f7 0xa1a2eec54903ad 0x1302497c3ff0ac2) (w 0x1a5c36683ff0aba 0x7dc0f146cd8bbe 0x1fd413b827505fa 0x10a42bb493184ae))) (q (q (w 0x24d635d849c9267 0x1aa249bc8070e11 0x24ee32789398d86 0x78a49ec1730389) (w 0xc243fb493f84ba 0x1c2438d849d0b36 0x1a942f485e10d72 0x15f41f1841b0d42)) (q (w 0xb8c494430988da 0x21f643e863c9283 0x219e24e8867061d 0x1ed2430c8610939) (w 0x106a4a1c7bd065e 0x21a4187494587c6 0x12724a3c26d10d3 0x10dc2b849499026))))) (q (q (q (q (w 0xc4c41e85989297 0x24ec145494d8576 0x3441258421129f 0x254e065880292a3) (w 0x181a33fc6c30cfd 0x255608986078bce 0x15ca4abc05b0705 0xcbc1ff495989c6)) (q (w 0x25761e484a292b7 0x10144afc8710e1d 0x134428883290b2e 0x15642004961899e) (w 0x1794387869d0b36 0x18fe31f86430bc2 0x174c316c62d03b5 0x234ec0010ba2))) (q (q (w 0x20122e8c5d30ba2 0x1a6420045d38562 0x1c3c2b089638bc2 0x259631f859b04da) (w 0x23de1f188f70801 0x71a4b3c5610801 0x16c3af49698326 0x1fce3f9811292d7)) (q (w 0x15342a983a90a55 0x191c34c892e8753 0x1c2438785e90bc2 0x25b61d2834c925f) (w 0x25be38585df1269 0x133c2a7802712d9 0x16361fa858c92db 0x148428f81e30732)))) (q (q (q (w 0x25ce013818c92e3 0x1e824bac05b0701 0x25924bbc799065e 0x25724bcc0a30576) (w 0x14442f0854f0d7a 0x25bc1c085970cf6 0x2576236835100b6 0x24324b7c6310de5)) (q (w 0x25ee2be878505c6 0x25f61e485110a9d 0x1c3c4bfc4a30b2e 0x1a642ef85e10d76) (w 0x25fa4c0c46d0d2e 0x260e23686b90e12 0x26163d7832f0f4d 0x22024c3c3a10b2d))) (q (q (w 0x15f44c185e90e2a 0x25c49349898296 0x1c2c4bb84010b36 0x7342ef84d50d2e) (w 0x152418881b70cba 0x15844c482210422 0x52c0c982870492 0x15f423689790652)) (q (w 0x884188492784fa 0x12724c4c65b1306 0x198c4c5c5e50d82 0x263e2368311131b) (w 0x179438586c112fd 0x11b432e86630bbe 0x44c4b587568bcb 0x1b0612b8275012e))))))) (q (q (q (q (q (q (w 0x25fe4bb8985035e 0x1af42f08601099a 0xca42a783c90946 0x614360875a9323) (w 0xdec0e387828d83 0x1b043ca8799035e 0x128c4bf84d102d2 0x177c2ff861f0d76)) (q (w 0x264428885970e16 0x8842f2830f0562 0x17a43238927131e 0xca40a581931312) (w 0x17962be846d12f2 0x6cc360c93f052d 0xdec0e38784924f 0x249c3ca87a7030a))) (q (q (w 0x177c30f86bb0946 0x10a40b485970e16 0x14842bb84d10a22 0x13942718193099a) (w 0xdee194846d06ce 0x25dc4c289330fe9 0x179416b82e306f6 0x139c271804312f2)) (q (w 0x11b41b3857d09ca 0xa444b8437b8296 0xa4629081b3124e 0x6da2f2c96d0999) (w 0x133c2f28211039a 0xb8c49785970a22 0x138c02181930eb6 0xd9c2be84e509ce)))) (q (q (q (w 0x24622f2c46d07f6 0x9c004834d072a 0x179414884cd099e 0x10c2bb84290846) (w 0xdac1b384e509c6 0xa461bd859107f6 0xac4456837d0f31 0x1784385867b0b36)) (q (w 0x128c35d86bd0bbe 0x153c20283c90146 0x78a2f2c46d1302 0x95c2b787f50556) (w 0x25c202418f831e 0x11b44c085e51233 0x63e0f8818e8bcb 0x1caa499c25704e5))) (q (q (w 0x166c15d879907a2 0x101434c85e10e1e 0x188234cc46d093e 0xf440e484a30fde) (w 0x1e643c1872b00b6 0x7cc49986990146 0x8840a5846d0482 0x974155856e8c43)) (q (w 0x18840d981e3124e 0x10a421185e5031e 0x139c271819306a2 0x6bc0a5836709ca) (w 0x179c313418f8366 0x88434081c90847 0x1e0c02d895d0702 0x17960a583510f32))))) (q (q (q (q (w 0x1792310c5e70ca1 0xdec27384e30326 0x15f4236897906ce 0x88432e83108bcb) (w 0xffc34b89810bbe 0x17a432382870ac2 0x6bc3ca82e31312 0x139c27181930bca)) (q (w 0x11b44bc837b0296 0x96c00445e58afa 0xffc0e689808c4f 0xa1c124856104e6) (w 0x17a42cd86470562 0x1d6c1718989125e 0x52c236857d0326 0x1e9c02d837e839b))) (q (q (w 0x1af42f0867b11da 0x158432384a312f6 0x153c1ff85e90792 0x6dc10889811306) (w 0x17942bb818f039a 0x138c021819306a2 0x11b41b3857d09ce 0x63e148837b0296)) (q (w 0xc020e6c4c10f5d 0x1fd4498856f0556 0x10a40e681b304ae 0x73627284e30aee) (w 0x23b40e684c10f41 0x158404b86470d9e 0x17a42f083e10aba 0x260c38783ff080a)))) (q (q (q (w 0x14442a485971302 0xdec1488979031e 0x138c0c983050296 0x15f44ac873b09ce) (w 0x17143cb418f88da 0xa46051889a839b 0x165a1bdc5e70c89 0xeb41a6437f8a22)) (q (w 0x179e48384a28bcb 0x18fe2ad863f04d9 0x19164bc82bb0146 0x19462cb895f0801) (w 0xe4233dc5c50eb9 0xb140f146878d0e 0x25640c7867a8d33 0x9d40c18626831f))) (q (q (w 0xaa4446462784f6 0x15642cd472b8ace 0x177c34b870b07fe 0x128c483837c8d2f) (w 0x18f438685fe8f2f 0x2236013834c8fdf 0x9d244dc7ff0c3d 0x7dc13a493f8046)) (q (w 0x25b62db895892bb 0x15ca4b8c0a304dd 0x52c3ae49798b6e 0x19f637a867c92f7) (w 0x100a4bfc0a30eb1 0x156c44046798cf2 0x191c38a88ed1303 0x52c25086b90bd2)))))) (q (q (q (q (q (w 0x260e32f83108c8f 0xa324c4c527099d 0x2334476498f8192 0xa3440781109323) (w 0x26562db85709327 0x100c4cbc85d0bfd 0x266e23583fe9333 0x172e2e685cb0001)) (q (w 0x1daa2e6c2ef131d 0x63e0c7899d92da 0x18ea18ec31d036d 0x1bd4311499f900e) (w 0x107a4d0c6030c47 0x34440d89a3903a 0x21e42d6481b87c6 0x253c20f46a98d52))) (q (q (w 0x11b405188f6934b 0x26a605f8420934f 0x1fd24b8c37b12e1 0x1ba24d5c0bf05ae) (w 0xedc29982c110ee 0x16b40f782a1041a 0x126c2cd85970fee 0x178435c87090e36)) (q (w 0x106c35086a50bd2 0x135c1a8857d0612 0xd444d383e308da 0x1cec0c7876b0ec6) (w 0x177c38588e8831f 0x1ba6472865d0bc3 0x1d7243bc0cd0221 0x4fc4a948e58b76)))) (q (q (q (w 0x1806381860092a7 0x16dc0c749a78cbe 0x25ba0c7c4e30ae6 0x16c4106853305ba) (w 0x1fbc13749ad8b5a 0x63c3b049af8226 0x26ce125828a9363 0x106c21089ab0ff9)) (q (w 0x23e24d5c6a10e2a 0x7c00449b589c6 0x75c2b6825b082a 0x189c0be81f304ee) (w 0xfcc00449b7913e 0x227c13b856f0306 0xe5c24189b7124a 0x10dc224836f0726))) (q (q (w 0x6ac31385770e56 0x10c44f84e509c6 0x25b424b87570357 0xd2e1a584d0924b) (w 0xb524dbc561083d 0x7744b689590b8a 0x10dc2bb49b983c2 0x224dec4e31377)) (q (w 0x96c20a89bf804e 0x227c13a827b0ada 0x25b424189b90086 0xdbc1cb8393092e) (w 0x26d602189b5137a 0xc4c4dcc9a70221 0x27063e287b900b6 0x20d24e1c05b0221))))) (q (q (q (q (w 0x17f432d89c30626 0x8844e089ab0bd2 0x240c5852b0a9e 0x15bc3fa83f3017e) (w 0xb1415482a712f6 0xdbc1c983bf03c6 0x7dc21b84490562 0x95c491857704ea)) (q (w 0x6ac49289b5036e 0x10c24b8351113e 0x1cec27284e709c6 0x63c3b0896d031e) (w 0x6ae04f8112831f 0x12842cc822112f9 0x196c35c87090626 0x17a60b981c6858b))) (q (q (w 0x166a492c9bd1361 0x1c2c136896d8ab6 0x12822efc5df0c7a 0x17a231ec4211086) (w 0x52c49a470b80b6 0xaec2f0c5e10e76 0x97c2b74843933a 0x1c5448b497d87e6)) (q (w 0xb1438387170dd6 0x135c1c8857d0d0a 0x210c23784670766 0x139c271899d0576) (w 0x2182162c73b0296 0x1d6238ac46707d2 0x256433d818f058a 0x25c4aa86c4831f)))) (q (q (q (w 0x24941b742c5893a 0x12720c7c043031e 0x23e40c748438d72 0x15da0c7c9b109c6) (w 0x16dc3b549178896 0x25562228576924b 0x1f5a4d5c18f09c6 0x11442bb49b18b6e)) (q (w 0x25ce4b984cc936b 0x15ca4dec7170c39 0x21a413549c191ca 0x1c1c31581da90d3) (w 0x27164b785328c57 0x1d8a4e3c46d0ec1 0x63c2718577088a 0xedc10689c49393))) (q (q (w 0x16b43fb81ef056e 0x1c6c2cb859b0936 0x1c5c38187090d72 0x15f44a286a10d4a) (w 0xd4426b89c908da 0x245c3b046a5933a 0x1a944e4c18f09c6 0x272e1f7842c8d4b)) (q (w 0xab615782ad0add 0x107a157c22d0625 0xc224e6c28f1276 0x245c3cd899d06a2) (w 0x26ac3ce84e3031e 0x73635281cd0d4a 0x133412b831d1285 0x1444194862704ea)))))))) (q (q (q (q (q (q (q (w 0x166c2cb83ff0562 0x4ec38b87090d2a 0x15f420d88610d42 0x10c413835107c6) (w 0xc76236857708a2 0x1ee2313c2cb0d31 0x734272831d0b8a 0x26744d5818f09c6)) (q (w 0xc760fb82d4839b 0x138c48b81cd0ec1 0x78416a418f831e 0xc243b141cd83ba) (w 0xd444d5818f1392 0x133a0c7c959133a 0x113c2bb44e3875a 0x1a66194841689cb))) (q (q (w 0x1b2a352c3ef0825 0xba42d8479b8e2e 0x250e07582968f3b 0x2566137855f0985) (w 0x267617780d91399 0x26ae1b5836508a5 0xc9419082350c4d 0x273604580bc9393)) (q (w 0x9ca4e7c43d0ae9 0x7d42d3856703e2 0x17f404b810a83eb 0x76c428861693a3) (w 0x274e223857490a3 0x21e630288790fed 0x275627c85c30ae5 0x275e0ee81df0601)))) (q (q (q (w 0x276627984b509d9 0x276e00280030205 0x1b3a4eec5c7139d 0x277e2cc88e191c2) (w 0x24fe12b893f1265 0x27861fa84850855 0x278e07b83f7085d 0x100242bc8570805)) (q (w 0x1cba4f2c7fb1076 0x15da4f3c05b00aa 0x64413949e98a0a 0xa624f5c1df04b2) (w 0x17ea4f6c0410086 0x13824f7c52f0a62 0x20241c049f18aba 0x27ce27e85769013))) (q (q (w 0x107a4fac03b0245 0xf8c1ab88251076 0x1b3e38186ce93ef 0x169a4fcc6c30da5) (w 0x216c26e49fb8a22 0xc9c11f82f493fb 0x1bd436e49ff8642 0x28061ea84aa8dbb)) (q (w 0x1b5a255c48b0955 0x3bc0dc46d7937a 0x26f614a82970422 0x1672501c2d70fed) (w 0xa62470c4c911c2 0x1b42502c193017e 0x6c08f46d18dea 0x13e42bc46f58246))))) (q (q (q (q (w 0xc72504c5c3140f 0xc7613b8275054e 0x189c17a82110649 0x8f417a4a0b8596) (w 0x87a506c321064e 0x282c17a823500e6 0x87e50682cb0c4e 0x16a4505c56704e9)) (q (w 0xffc2018463012e 0x159c4fd84c8941f 0x284613d827502d2 0xbcc17b823f03c5) (w 0x285619083271427 0x78a50bc1b30529 0x24043fd4a1985e6 0x10ce21989ca9437))) (q (q (w 0x287600d801d04f5 0x1a8250fc51d0b4d 0xcbc20f84c50f36 0x9ea350c4b106ae) (w 0x84c457479b812e 0x36450d87f8915f 0x288601e84ec8ff3 0x9d413d8259115d)) (q (w 0x2dc2094a23864e 0x289e2b58272944b 0x2892514c56b04ed 0x176c0004a2b87de) (w 0x28b602c83848bb7 0xa62517c2370c4d 0xbdc3134a31836a 0xc02519c327064a)))) (q (q (q (w 0xba44164a35854e 0x28e60c58276946f 0xa6251dc2190529 0x85612b87f5042a) (w 0x137a51ec58b03c6 0x85451a44df8962 0x257413b4a358fea 0x28fe33c838092bb)) (q (w 0xa6a332c6670cc9 0x12c427042118422 0x240420e4a4186ae 0x28d2521c57d0f3a) (w 0x95c13a82151262 0x291e2e38574948b 0x2f24fcc9f90c09 0xa52524c0070006))) (q (q (w 0x1c0c36d4a4b807e 0xb3c16381e28db7 0xbdc1088324949b 0x27961f189e48423) (w 0x1842527c01f0825 0x113444546118cce 0x29462be879c8ccf 0xcec1c8891f0cd5)) (q (w 0x28cc5178a14923f 0x16942b284d2945f 0xb34511832089a7 0x22ae45585a89447) (w 0x28ce3e6832f0fcd 0x8601081f90321 0x199a0fcc4391455 0xb440fa4a2b8b86)))))) (q (q (q (q (q (w 0x28360ac8a0c83eb 0x24c210fc159043d 0x175c0004931842a 0x173e2e780008baf) (w 0x76a000c5d50001 0x18dc12a41db8c52 0x95631c82548bab 0xe42314c6830721)) (q (w 0x1a241c846378d0a 0x1a0e34583908c73 0x115a1c8c68d0721 0x1abc22b46858d5a) (w 0x1a2636384b288af 0x158a259c6c90965 0x1bec2b1468b8df2 0x1ab637f85628d1b))) (q (q (w 0x18322b1c6fd0ac5 0x1c5c342460d8e2e 0x115e38684568d0b 0x1a32345c70d0d15) (w 0x1b0c302468d8e06 0x183e361860e8c0b 0x18a20edc70503b5 0x1c1c2e746298e0a)) (q (w 0x18de38386368b9f 0x18622f9c7010be5 0x1c0433546198e02 0x19ce38086728cd7) (w 0x1a222eac7010ba9 0x1bbc00046898e02 0x18e637786388003 0x19b22f6c6b70bd9)))) (q (q (q (w 0x1adc33a466d8d6e 0x1a4e35b86928ceb 0x1a0a2ebc6b70bad 0x19642f746838d6e) (w 0x182e32c860a8bdf 0xa6a32ac6590ca9 0x51443d4659924e 0x1ade0b989588d5f)) (q (w 0x1b0e0b988a904d5 0x1a72363c2bb0ed5 0x5c4364c24f049a 0x642377c27104da) (w 0x1be613b895d003a 0x1b0e45887ff0d85 0xa2237dc1af09d9 0x17ea37ec7210c42))) (q (q (w 0x130c26281eb0742 0xfac1ac85d08dff 0x9da380c41d0842 0x1d62381c2570306) (w 0x1b4426147058576 0x8f450c47078c82 0x1c361938321046a 0x8d438bc2f70649)) (q (w 0x127243dc70d149a 0x8c13948a988c6 0x25664f58259124f 0xc840fa821303c6) (w 0xce20faca23064e 0xf9448849eb8cd2 0x265c2024a1987ce 0x179c1c249978226))))) (q (q (q (q (w 0x9ec0b484c48bcf 0x10141ff80970aba 0x9b2529c85d0ffe 0x233e458885d119e) (w 0x15d231fc63f12c9 0x67434e4965886e 0xb340fa4a55832e 0x8c0fd819083eb)) (q (w 0x16a42b3827304ea 0x256413a42738b56 0x8d40f14a5784b2 0x30c2e84235847a) (w 0x29661778776847b 0x296e0e48285021d 0x72252ec19b09bd 0x1a7252fc111050a))) (q (q (w 0x71c143817504a2 0x76c32982c294c3 0x66404d869c8587 0x72452d816f02ea) (w 0x181c52f4a5b8396 0x56439a4a5f8846 0x42fc4a638efa 0x176a070c0e114cb)) (q (w 0x444050809b019a 0x26c0864a678226 0x11c2ed4a698186 0x29a45338a6b809e) (w 0x2116422849c94d3 0xa22536c4651196 0x18c42ed82510186 0x5d40b78199032a)))) (q (q (q (w 0xa22537c1cb0392 0x29ce0618a7184a6 0x29ae5398a6b14dd 0x95c07e82f9052d) (w 0x29d6232849c94df 0x72414184bd0d15 0x43253bc1110396 0x1002060c09b0182)) (q (w 0x1ae442e88290ffa 0x17d253cc49d0d76 0x2ac06685f58002 0x4440e58a730026) (w 0x181c3108a5f0226 0x1ac423b4a5f8846 0x2e40044a7b8c52 0x29ae535839094fb))) (q (q (w 0xe1243fc48110fd 0xa2a53fc05b065e 0x29bc3ad4a818332 0x29be09f875512f6) (w 0x31e02380c70221 0xa2c11ec0cd0479 0x2a1641485fc9507 0xb02543c13b064d)) (q (w 0x10c2329c1db0ca6 0x16042cd4a898922 0x81410385ae9517 0xf4c31b868e951b) (w 0x18a4370851a8d1f 0x2a460b481c6951f 0x8c4319c1db0c65 0x2a560f5851a9527))))))) (q (q (q (q (q (q (w 0xa9615285d50c59 0x1b322eac175038d 0x2a2a54bc513066a 0x17d40554a99856a) (w 0x17d601a84e08157 0x81e103820309bd 0x2a6e02780a10225 0x19bc089805b0671)) (q (w 0x1daa055c5db0156 0xb344564a9d859a 0x17d601985f4953f 0x1302550c39d1529) (w 0xb344994aa38962 0x33406185ce954b 0x2aa629282f4954f 0x1b9e54a86310dcd))) (q (q (w 0x2aae16e85850b61 0x94431a8aa70515 0x17d2118ca930462 0xac418746358962) (w 0x2ab628885a4954f 0x2abe25083b70b59 0x2ac628a81e90b31 0xe0a559c2dd061d)) (q (w 0xee42504ab58796 0xad416d830e8773 0x14544908ab085b7 0x21de02388769563) (w 0x100255bc013038d 0x72a044c09b0112 0x43255cc175009e 0x19d41b04abb8c0a)))) (q (q (q (w 0x29f653e87b6957b 0x2afe08989a10395 0xf4a560c557155d 0xa844b746918d22) (w 0x1bb4299496f8a66 0x1a0c37285189587 0x31c060869c8dcb 0x199430382db1536)) (q (w 0x1272562c2290446 0x2b162368ac50d8a 0x30417282bd0d39 0xc4c16d8a9b018e) (w 0x1b1433286070622 0x2aca16dc46d093a 0x8a431742e5856a 0x6cc2754ab38446))) (q (q (w 0xbac1604ac78a6e 0x241e48383848583 0x23d40e44ac98942 0xac44744acb8622) (w 0x18b42ea85d0959b 0x44416c80c3050a 0x181c211830f10ee 0x17562cd87130cca)) (q (w 0x2b3e0ca82df1595 0x128a568c665061d 0x213418749099212 0x2aae55585fa95a7) (w 0x29ec390860714d1 0x8a41118aab0722 0x203448a8a6a95ab 0x2b5e17e81e294d7))))) (q (q (q (q (w 0x1ba4d3c9a70225 0x175c55945eb8bd6 0x20a44c0828895b3 0xccc1c04981901a) (w 0x131444d81c695b7 0x14ca44dc4b10336 0x1bc2da85ed0de2 0xc40cd81950ab6)) (q (w 0x20a409885cd0512 0x4442fe860d101a 0x18ba018c2ef0192 0xeec27045ed85d6) (w 0x1bc60cd84b114ba 0x173256ec2ed0c5d 0x78a2e6c111101e 0x162c27684e90432))) (q (q (w 0x16ac2d485250aca 0x173606485cc95bf 0x17b2570c60710ed 0x8940ba8a610bae) (w 0x188421181c9038e 0xb6e56282da844b 0x242c782a9127d 0x15bc07f80f711fa)) (q (w 0xfbc21b85b7085a 0x295a2f6c25712ca 0x15bc22e858f0552 0x26ec2db84f9096e) (w 0xd3a47ec96507de 0x2b1620884130756 0x120a571c0050162 0x23cc4744483872e)))) (q (q (q (w 0x211642287f691e7 0x29a4407c80f14e5 0x29a634383910ba2 0xb941888a7315b1) (w 0x1fdc39086650c42 0x12dc2f642e585c6 0x95c4dd88fd09f2 0xac454889328bdb)) (q (w 0x1804311865f061e 0x25c0c981130c06 0x1fd4498829905ae 0x27e408948fd81fa) (w 0x24fc32f8aa693f3 0x3dc08880090c02 0xc02548c0bf01fe 0x8545228a3512b2))) (q (q (w 0xba454883018fea 0x25660dd85ed0eee 0x88c11484651555 0x188c35e81c9093a) (w 0x17f430186011052 0xa5405f81930222 0xf3c1e582570fea 0x642548c32f1592)) (q (w 0x26e2553c933127e 0xac451a830f017e 0x2a4416b89d7154e 0x1f9a4acc9590376) (w 0x212a16dc5b705b6 0x4442b785fd0af6 0xc04212c0bf084a 0x15d427c84b705d2)))))) (q (q (q (q (q (w 0x17b43e982db0ae6 0x95c0dd89590efa 0x17b64d081c685b7 0x244c425c5250b4d) (w 0x23f416d495983c6 0x10408042db84ae 0x10dc571842d0856 0x2a6c2e8410187de)) (q (w 0xe02060c0c70182 0x2e433e84130652 0xd4408880090c06 0x10b421580bf01f6) (w 0x31e1f7843715c6 0x5bc15e851511c1 0x1d7c16d875a91fb 0x15f44a442db92d6))) (q (q (w 0xb6e16d875c9373 0x234620888d10825 0x6540de8aaf0dfd 0xc442ad855f04a2) (w 0xb8c144828d1196 0x20a440685ff0ffe 0x180435e865f0bfa 0x10dc21680bf0222)) (q (w 0x31c3e449d787de 0x41413e810113ae 0x28d631086de93af 0x16c41728ae10e41) (w 0xb8c2be83331523 0x21dc55e838095b3 0x181c52f89051566 0x1c8438d83cb04a2)))) (q (q (q (w 0x2b642d88647121a 0xb9252fc2e30afa 0x165424e4abd8666 0x1ffc432830f0992) (w 0x1c6438f81750cca 0x2af42d882e50e42 0x15f41718a5f0332 0x226c0ba8a908993)) (q (w 0xb8c2be84c915b2 0x16561118ace8993 0x181c2118ab314ed 0x1c8438c856104a2) (w 0x1a1c2c188cb121a 0x8f42eb86470796 0x3340618333065a 0x298252fc2e31326))) (q (q (w 0x108c3ff84c502de 0x1c8438c855f0c42 0x17ea530c5b1121a 0x160c46e88ef03d2) (w 0xf3c530855b0b0a 0x33452f86470796 0x165417189930186 0x1744407811091df)) (q (w 0x29cc055480f847a 0x2ae39086210c0e 0x1a1c1dd83cb1215 0x203c05588cb0b66) (w 0x2ae1718333065a 0x14dc0f1829f0585 0x8842aa85530a4a 0xa7e187831103d2))))) (q (q (q (q (w 0x232c2a9ca7b0939 0x196c331882910ca 0xf241e583cf053e 0x1f5427c80ab1592) (w 0x1654477819b0332 0xb8c26487d70b6e 0x98c4eb87c30fa6 0x1edc063810093af)) (q (w 0x25ac08289d70f6a 0x2372063c2db04fa 0xb92080c5850586 0xb8c2368a790142) (w 0x1af41dc81308587 0x4442fe86010c1a 0x8b44c142e58192 0xb9408880310c02))) (q (q (w 0x15fc47e42e58192 0x175c2ed862f0722 0xf2c1e7809b0142 0xcbc23685e7132e) (w 0xad42c085d48773 0x17562ca846d0772 0x19f42608aa114fd 0xa1c324864d0ffe)) (q (w 0x203c371862d04a2 0xcbc258889b02ea 0x187235ec993019a 0x7241288897912e) (w 0x203c0b786bd0c5a 0x334197889b02ea 0xcbc53042519326 0x1af64c980cd0186)))) (q (q (q (w 0x8a435e855b0201 0x98c16185951596 0x4061718993019a 0x18ac559816f0395) (w 0xf2c1b086710cea 0x188c33e8a7f0702 0xb6414281110c06 0x6640ca819b065e)) (q (w 0xee40ec85d4850b 0x2b241e58ad48587 0xb0e161832f08d6 0xf2c1e780a114d1) (w 0xee653685e7132e 0x196c32f83cb14d5 0x11ac16183111592 0xb0e1978a6d0772))) (q (q (w 0x4041428199032a 0x17b408841018ebe 0x4060808766850b 0xe4434a81270d09) (w 0x42ed83ff0c12 0x8c40e441279432 0x1b3440686230a2a 0x21dc2ff85fd0c06)) (q (w 0xf3c04d80a1024e 0x179c4cb83d10796 0xbac2e6846d0afa 0x4043ae412785da) (w 0x31e16d896b018e 0x103c20984630589 0xe02080c3ef086e 0x180c217867d06a2))))))))) (q (q (q (q (q (q (q (q (w 0x264207dc11301f6 0x1042118c80d1052 0x1f0a162c3ef086e 0x25c23182c511de) (w 0x17f435c8113093a 0x17f21dcc2e30462 0x234404b81130462 0x10bc3be83c3091e)) (q (w 0xb8c4c980bf0192 0xee43e983ef086e 0x232c3fb85528193 0x19dc33e88290d7e) (w 0x154e39085b28773 0x1bb408886070a66 0xd842178673017e 0xee44ba436186a2))) (q (q (w 0x2b241e583cf06c2 0x10dc080875f0652 0x20a4469436187de 0xa7c213865b09de) (w 0x2b242db83c90ae2 0x132405584f90fae 0x98c1b087c30faa 0xb8c0c981950332)) (q (w 0x1f9a055c0c90336 0x25c2db811310f2 0x10dc27c88d10ae2 0x1f94247849107de) (w 0xb94055877d0fa6 0x2ae064819b05c6 0x234404b80fb14f9 0xc43b9848f0922)))) (q (q (q (w 0xca456483d10796 0x10dc57187b50202 0x25ac05587b707de 0x29a2018c0c705b6) (w 0x1274235875f0796 0x3342fe86b91536 0x29b432389930462 0xb0c3af40ab85c6)) (q (w 0x1d9c0cc819505c6 0xb6c018875d0156 0x2684088403192d6 0x1fd40c980bf0392) (w 0x189a055c257052a 0x283410f89c9043a 0x11b424e40c782b2 0x3ee2368a788193))) (q (q (w 0x4062e289650ec1 0x2a740e4c46d1371 0x2ac110831f0562 0x1ffc42b40ab80b6) (w 0x25c08985ff10ba 0x87e49988ad02d2 0xbcc10f82cb03c5 0x16c19780ab05ee)) (q (w 0x8fc11b81e28157 0x1714055875a843f 0x188c4b482988157 0x44c16b8603084a) (w 0x87c0b48097063e 0x6ec52b8933115a 0x7243f3423184ae 0x12dc11882b1059a))))) (q (q (q (q (w 0x15d408080ab0f5e 0x16c2e2857309f2 0x5a43cd89968157 0x1dfc3c0889b08da) (w 0x8040cd82508203 0x404181877f0b22 0xb5c02d832f04fa 0x30c06682248203)) (q (w 0x66c53f89930d02 0x1c943b481e507a2 0xb5c02d80c705ea 0x17340cd8768819b) (w 0x87c18f80cd0202 0x295c3b0876700b6 0x49c49740cd8376 0x11b42be819b0b36))) (q (q (w 0xc141978a9d0ed2 0x1d843b382b100b6 0x25943af80ab019a 0xc42e2857309f2) (w 0x2ae49f80088063 0x33608987f10941 0x1ae2080c46d0f65 0x241c24d412790b2)) (q (w 0x14540f488e08393 0xbb452d8a9302de 0x187c38c85b105d6 0x2432100c57d0bfe) (w 0xe440cc86550582 0x2842b083e51432 0xf2c20283ff0a2a 0x25ea112c6970d9a)))) (q (q (q (w 0x892118c0310b8a 0x8040e4885d152e 0x5240a5846d0afa 0x1cba0e4c05b065e) (w 0x1cc2100c775018e 0x1d9a112c777018e 0x27fc54e8a6f0392 0x4fc09d82630eaa)) (q (w 0x25944bd8201044a 0xc409f81490462 0x726349862e8063 0x80632d880d0511) (w 0x2602112c83d0625 0x8640db423185c6 0x10020dbc4ed09d2 0x9d210cc49d10be))) (q (q (w 0x14242bb423f924e 0xc414fc44104a3 0xb0615889fa8063 0x1b7a161c3f70011) (w 0x49c24e42db8c0e 0x11b42be8814824f 0xc0e2e2857485cb 0x1d8a1b0c2ff142d)) (q (w 0xfc00440318062 0x114a1dcc08b052a 0xf2c25044258a12 0xcb428984c0884f) (w 0xb7c0cf82868993 0x8f40d0828a833f 0x1656317862d0bae 0x17561db83b509b9)))))) (q (q (q (q (q (w 0x6a414a45e78942 0x182615d85988bdb 0x15d2323c09307f1 0x1b8428c4655888a) (w 0x17e406e467183b6 0x222a000c0010bf3 0xf4425046738892 0x6403646758292)) (q (w 0x15d200cc07d00fe 0x1f6227806d8b72 0xc82342c51d0b49 0x1c5a108c211149a) (w 0x28541638a4d043e 0x1676289859c8d27 0x242a35ec03b1441 0x201c20e46bf86ae))) (q (q (w 0x482376c6b90d9b 0x107238bc2990076 0x1bb424e479b8ab2 0x15f448d87188ddb) (w 0x1a4e2df8692901f 0x15d240ac05f0249 0x16dc2ba483d8b76 0x21661e1837090af)) (q (w 0xfdc2178877885a 0x54c074812287ef 0x118c376487980ba 0x47c01c81249137) (w 0x234e4f887ea91a3 0x23762908189099d 0x13aa470c4f90ae5 0x256a0c7c4e9031e)))) (q (q (q (w 0x15ca477c7eb1076 0x12d426648fd8a06 0x87451d490789e6 0x3d407c80089237) (w 0x24be1f7842e924f 0x1fd24b2c1b513b1 0x23f24b4c2571496 0x1564366496b8b6e)) (q (w 0x1abe25086af0d72 0x6e24c0c8c71481 0xee414b4983807e 0x24b6496849c8773) (w 0x264627984b5031d 0xc7a4c9c4f30ae5 0x33c2ed45478a8e 0xe443808997818a))) (q (q (w 0x214c26e49a18d0e 0x214c27049c98842 0x64450e807a93af 0xd9c1c4407b8436) (w 0xfbc20743898882 0x27ee220857693e3 0x11044f949ff8a0a 0x12c419788ba942b)) (q (w 0x288633b8382943b 0x21ea51dc3db0aa9 0xcbc202416382c6 0x292e25884c290f7) (w 0x296e23383e90dd9 0x15ba52fc0d1083d 0x92c1364a61896a 0x29ae171828894d3))))) (q (q (q (q (w 0x1042537cabb0c85 0x1382539c40f004a 0x26fa53bc64d0dba 0x29e613d827504b6) (w 0x207a53ec14b0219 0x10ec2534a7f85c6 0xdec36a443b87b6 0x10b41e1842e9523)) (q (w 0x2a8621b842c952f 0x2aee37b863b04d9 0x2af620883ab0825 0xc3a564c71311d1) (w 0x8b41884acb8402 0x113c2e38578959f 0x2b56125868a8b8f 0x10b256cc37b04dd))) (q (q (w 0x10dc570c42b0082 0x170c2b84ae587de 0x133a574c43d15cf 0x15c0884aeb8a3a) (w 0x229e0cd88a695db 0x21fa450c4511141 0x127243fc3ef086a 0x4f41874aef827e)) (q (w 0x29ae1258a6a95e3 0x197a579c4ff0aed 0x22c41354af5920a 0x18842a94af782d2) (w 0x2be642385b28aa7 0x10aa57dc16909a9 0x10e44524afd86e2 0xd0c4f848a5816e)))) (q (q (q (w 0x27c61fa842c8687 0x227238bc0ef0e2d 0x112c2ba4aff8b7a 0x13042318aac9603) (w 0x2ab6133868a8983 0xa62581c4590929 0x2dc13b4b05835e 0x7c0128120960f)) (q (w 0x12561ca84949613 0x27a2585c4f912f1 0x6144914b0d88a2 0x2c4620684d0961f) (w 0xa2a589c2bb061d 0xdb41614b159042 0x2552161c431085a 0x15f44864b178a06))) (q (q (w 0x6fc1c04b1985c6 0x17ea58dca4106ae 0x15c258ec2eb05da 0x82c0d14b1f888e) (w 0x49a0d1c4dd09c2 0x1c9a093c46d0afa 0x176a105c14d028a 0x1a5a590c09d014a)) (q (w 0x2084144469788da 0x2c8e403880d01a2 0x8e011801b039d 0x288a0e7c6c904d9) (w 0xafc2cd46c98b76 0x2c9e49c87fa964b 0xf8c3504b298c9e 0x290442984208d43))))))) (q (q (q (q (q (q (w 0xd442104b2b86ae 0x8e0f98022965b 0x254a142c05b0509 0x17b24a9c05b06ae) (w 0xcbc2624b2f85ee 0x60c00d81d29663 0x21d643a841c9667 0x107259ac56d04ed)) (q (w 0x11b4412494f929e 0x2ce61e2836e966f 0x13e448b4b3b89d6 0x2cfe2268570967b) (w 0x12b234cc0970d31 0xba41874b418782 0x11de1cd84769687 0x2abc1da85590835))) (q (q (w 0x28ec47584ac968b 0x28ee236863e91d7 0xd0a550c3ef1541 0x13f44da4343886a) (w 0xfde00383f6886b 0x2ac20b1c5c102c5 0xe4c2414ab183ce 0x2b8e1f98ae28907)) (q (w 0xe425a3c17d1549 0x24aa232c46508d6 0x243c3a3492b8962 0x2ab4201490f93ce) (w 0x20c2fa869c9693 0x9bc13582050542 0xdec494828b038a 0x66c12586210846)))) (q (q (q (w 0x7140f4826a9697 0x92c211837b1696 0x225c0e24b4b8336 0x29740cd8207041a) (w 0x17d404185d6840f 0x9bc262828b002a 0x187445887ff101a 0x5cc258824b0c3e)) (q (w 0x21bc5a548978336 0x1ab2437c24b06f6 0x175c19c857f07ce 0x441bb83a1152a) (w 0x1b5426284c30dfe 0x71c0e2802d10de 0x76c33686e1112e 0x66c27086f10c5e))) (q (q (w 0x5cc12582070962 0x161c1f686ac83b7 0xce450c86ac840f 0x1a1c547866b0b02) (w 0xf944f543ed8742 0x161c10386ad0b96 0xe840f581db07da 0x1b5426284c306ee)) (q (w 0xb40e286f110de 0x12c40cd84e1038e 0x18b44f78688805b 0x16b40f7820d0542) (w 0x115c38f85970fee 0x1a8c49c88110d16 0x94c06a80850ff6 0xa84316408587c6))))) (q (q (q (q (w 0x1fdc2d681ef041a 0x24e4408871f0b2e 0xd6406d841f0d46 0x81e2f885f30b96) (w 0x1fdc0f782a115b9 0x24e4408871f0b2e 0x7bc31642538d46 0xbb437b87090b2e)) (q (w 0x29a1bbc2810542 0x16c438c868b04ca 0x106c1ab84b306ee 0x17442eb85db04a6) (w 0x81e10380db01a2 0x7bc15082ed0ce1 0x204438f85970fee 0x81c3fd86a31272))) (q (q (w 0xcc419783e3010a 0x12cc37b40858656 0xd5c06a82810bb6 0x106c20e87f706b2) (w 0x1002103c8071052 0x1c2434a859b010a 0xf8c1978331040e 0xbb40f789c4810b)) (q (w 0x166c1a983570542 0x106c3fb85ad0b2e 0x230440388290e22 0xf8c04283ff0d2a) (w 0x81e0bc826e810b 0x94e0ce8047038d 0x2792140c8b304e1 0x142c4bc437781a2)))) (q (q (q (w 0x115e58d84c487db 0x1a6c463867d0da2 0x12c41f1895b0d2a 0x161e1d685aa8967) (w 0x17ce40688071629 0xd5c087881d14bd 0x107a335c0d100b6 0x1ab61ab83eb018a)) (q (w 0x1312378c50b0ae5 0x1fea37bc26f1522 0x21be08686ff903a 0x27da44bc0b311b5) (w 0xa8c14348b381a2 0x132c1a749eb8542 0xd5c26e44cb804e 0x43a50cc4b113ef))) (q (q (w 0xb442d54a5d81a2 0x31420e42d18a4a 0x2b761ad8910952b 0xffa58ac357083d) (w 0x204442e8471130e 0x172c2f880a69697 0x20560598814814f 0x50e3aa81430e49)) (q (w 0x12a258cc24b1631 0x36c0534b419682 0x1ada5a6c0d101aa 0x8041864b4f8ffe) (w 0x37a100c2e30496 0x37e14482870066 0x2d4617780d90519 0x2d4e250839b0939)))))) (q (q (q (q (q (w 0x2bc25aac3cb0bf5 0x141c2bb4af185d2 0x10dc225874a96af 0x1f3c222874896b3) (w 0x23340a2894696b7 0x186c0d24b5d85d2 0x18e43594b5f8bae 0xbc0974b6188ee)) (q (w 0x2745908129025a 0x18a430586b108ee 0x12845a983b70722 0x219432d860d093a) (w 0x16cc0a2830f0cc6 0x16c42c288cb0fee 0x17ea017cb5d05d2 0x2d6a094c68f0456))) (q (q (w 0x14ec2a7412f96b2 0xbc56887208457 0x146a017c14505d2 0x12c449584c30742) (w 0x175c30a43b782e6 0x143c4fd417b82f6 0x146e21e806c88ef 0x14ee1e5835306f9)) (q (w 0x9ba1d5c3ab0b0d 0x740e8454f82e6 0x159c2d2458583aa 0x182e05187608b0f) (w 0x11ca306c0f31395 0x5ea30ac6290d62 0x5ee135826d0026 0xb4e0ee81e105a5)))) (q (q (q (w 0x6c60d8836d09d9 0x2442358c0b31471 0x34414449cb8656 0xf41b74ad18496) (w 0x2d6e0b981ca96b3 0x24a2042c57d0109 0x66c4c74b5d8336 0x2d8e051810e931f)) (q (w 0x2bf25b2c607021d 0x2cfa57ecae507de 0x5cc1384b3f8a0a 0xbac0f781da96cf) (w 0x22c41258b5d04d6 0x130c30e88c7101a 0x12c40b9861f0ffe 0xa544c1829696d3))) (q (q (w 0x12ce19784b29307 0x10820e2cb690389 0xd444d44b6b81a2 0x25cc26749a9853a) (w 0xfe01f89f492e7 0x561ff80151699 0xc424faca7f0841 0xe2a5b6c2e9027a)) (q (w 0x95c14a4b6f8a96 0xacc15c863096e3 0x20a43fe87ea96e7 0x5cc0e24b75900e) (w 0x93c52a41c58336 0x11b43224b77849a 0x2dee197892a96f3 0xc42469c35711a5))))) (q (q (q (q (w 0x16c0e54b7d8296 0x201c46388d296ff 0x10e021837091a7 0x24f649e86d709bd) (w 0x29fc41086fd0b65 0x2c625c0c0d105c6 0x175c30d4b838336 0x136c4864b858346)) (q (w 0x2e0453f89f51042 0x27ba486c0d105c6 0x5a41384b8188ce 0xd3e1a7840e970f) (w 0x1b6c3f5855d13ed 0x27de436871b11fe 0x72a4c6c98d0625 0x208437e4b8982d2))) (q (q (w 0x220c5c5c81f0dfb 0x256a5c6c2e301a2 0x2e462cb8b8f92be 0x72a5c9c17304d5) (w 0x100a47ac31311ea 0x2642ca4b95865e 0x30e061810c8b2b 0x16b25cbc24d04d5)) (q (w 0xcbc4674b998a5e 0x2ac434e4b9b8146 0xd5c1f4841a973b 0x5bc11481ca973f) (w 0xe141cf84a282df 0x4c2624385879e 0x38604480e09743 0x66631681990ba1)))) (q (q (q (w 0x17425c4c05b1711 0xadc2cc4ba387d6 0x52c58945818b02 0x18e435984749627) (w 0x1ace42881a488eb 0x214617382dd0c5d 0x2d2a5d2c2f90649 0x29d45474ba787c6)) (q (w 0x2ea60cd88d2951f 0x9aa5d5c0db0ba1 0xdec1868929037a 0x37a0dec6650c42) (w 0x7c1a640df94ca 0x2b3e0a68ace94cb 0x253a5d6c0a50ba1 0x33c0874baf8496))) (q (q (w 0xeec4364bb1808e 0x14542cc4bb38836 0x72c10181a6976b 0x170413941a7838e) (w 0x62c0044bb7859a 0x2eee17185ae9773 0x2ef63d78a9f0fcd 0x9c212ac5d704a9)) (q (w 0x2ed25dfc2b902ee 0xd4c4884bb5857a 0x6d42764bc18662 0xbcc17b81e29787) (w 0x2ada5e2c29705e7 0x185c0d34ab7801a 0x5ac15c8270834f 0x160e2c18390978f)))))))) (q (q (q (q (q (q (q (w 0x2b5a5e4c1eb0395 0x196632c8ad785fe 0x2f2e23884690d0d 0x165a5cbc2b7172d) (w 0x2e1c2694bcd8ab6 0x147457f85bd0562 0xcac1ac8bc089a7 0x2bfe0ab87548b7b)) (q (w 0x2538c0d514e1 0x57439e4b878106 0x18ba420c8410e9a 0x20ec58a42df85be) (w 0x2f060d486269077 0x167a5e7c5f50345 0x156c135459f8576 0x5ec0f3830c97a3))) (q (q (w 0xae4317417b84d6 0x3d40044bd38566 0x1d34051879e97ab 0x2f465e8859a97af) (w 0x13125ecc1470e49 0x25fc39d4bdb8962 0x2bfe57f876497bb 0x2f7e3aa81530e49)) (q (w 0x2f86119823b03c5 0x2e1a5f1c1851265 0x7dc2d54be5814a 0xae40bb826a83ef) (w 0x2fa612b8b0497cf 0x1404582856b0df5 0x2fae10481a48a03 0x2d4c4cb83b50721)))) (q (q (q (w 0x41c05084a114ea 0xb3450588a297db 0x282e5f081d49147 0x176a4e5c3311395) (w 0xe625f0c09b0142 0x98c5ee448d891a 0xe1c12e8a0a97bb 0x14340d78501160a)) (q (w 0x7b60f6826a8a03 0x2f2a286ca8d0619 0xffc04e80a50ba2 0x202420d4a0b8806) (w 0x16fc18f480986ae 0x55c08f4bef8486 0x214c5204bf181d6 0x2cec2764853962a))) (q (q (w 0x11342bb4b3b89fe 0x27543bf4bf38a1e 0x1df405f87750d42 0x2c3c5228bf302d2) (w 0x2f525fac76f1246 0x290c18e8bf512d2 0x248c0c183e30b22 0xc1452280bf04ae)) (q (w 0x1f9c51984c497ef 0x1d522abc55707da 0x25a40048a3381ea 0x155c3ce85b105ae) (w 0x5a45878bf317ee 0x24e438f89230306 0x2fc3fd86a30ffe 0x155e1828097148a))))) (q (q (q (q (w 0x2fde474846d0ec9 0x155c5fb83ed0ed5 0x2fc3fd86a31022 0x95c13a8a450562) (w 0x106a2abc305012e 0x24e443287fb17da 0x155c3ac4bed87c6 0x15bc04980088aaf)) (q (w 0x2f145224bf7896e 0x236a5fcc25712ba 0xa525fdc9230306 0x1fdc16b875d1782) (w 0x2a743ae4bc184ae 0x1fec49c871f1782 0x95c13a8bf9017e 0x7bc3294a9d812e))) (q (q (w 0x2f06150820d0ca7 0x1fdc436859b0b2e 0x1d625fec57d08da 0x2cbc3134a9d953a) (w 0x155e2ab8a9c965f 0x3ea54ec0cb1485 0x1cf43bd8bff8296 0xc141f18a4317ea)) (q (w 0x30061f6875297eb 0x1ba601c3ed0f01 0x11d42f786af00ee 0x83c1de839f0722) (w 0x4c420185b308aa 0x217438f810b025a 0x1a8c49c86070c22 0x4f44f287fb0d56)))) (q (q (q (w 0x286c3ce406f87c6 0x12dc2b7857b1806 0xdba03bc257161e 0x13bc2dc89ab070e) (w 0x13fc2b9857703aa 0xfec081809300ee 0x300a03bc0bf0832 0x246c03b802900de)) (q (w 0x2fd448988af1802 0xa4c56b831d054e 0x9d405f830505ae 0x2fec491825712ba) (w 0x1cac5fb406f8aae 0x25a414a81a9035e 0x248c13a818300de 0x2b5a037c257161e))) (q (q (w 0x75a011c2930046 0x143c378837316de 0x214c323875f072e 0x106425b87670ade) (w 0x15ca03bc769017e 0x40e28384d50bba 0x1d7c16a850f11a9 0x1d9c03b88530552)) (q (w 0xf8c1fd87690206 0x244c05f830504ae 0xa540c981a9035e 0x60c00d80250046) (w 0x2f4001893f13b6 0xfec037808b112e 0x1bc2011c2570832 0x2ffc3b2806f8b86)))))) (q (q (q (q (q (w 0x15ba03bc76b0e76 0x5f425b808f147a 0x24fc4998be3017a 0x2fe441380771226) (w 0x85414c82d7035a 0xfec0118be90fea 0x2f2011c2570aae 0x1de045800301de)) (q (w 0x40e13a89130639 0x257431382f30bd9 0x2cba096c25704ea 0x1dc055820f84ae) (w 0xfec3ae812d0116 0x2f140be89328157 0x8c055875d041e 0x2d640ea402384ae))) (q (q (w 0xf140f1823b0a02 0x206437d8577043a 0x9742b5829b09fe 0x8c3ac40ab8532) (w 0x4b627f85728047 0x2ff20becb8f11d1 0x24e4408871f1106 0x297a107c7fb0d46)) (q (w 0xf7c256421d93ae 0xb5629c85508527 0x3441c3ca7f0ff5 0xf8c41d895a877b) (w 0x11565c7859a878b 0x113c23ac50b15cd 0x14e6011875a8a03 0x2122abc82b1105)))) (q (q (q (w 0x1d7c3b2808588da 0x14063b585390a02 0x14e626885e5099d 0x283a280c8a10a01) (w 0x29a2eeca111172 0x1b4c33f8381001a 0x1a8426280d501b6 0xf8c2588357143a)) (q (w 0x217c4ad45ed865e 0x14061f685008bdf 0x18463e68b8d0f69 0x1aaa323c50b0aed) (w 0x114c32346af96ca 0x14041fd841900de 0x1406280873a8c8f 0x134426780250bc9))) (q (q (w 0x1cae5f986468bcb 0x3443b2820f0ed5 0x140439580230eb6 0x1cae1de875a841f) (w 0x83c395850f1381 0x8e32380230a02 0x1192107c46d0ed5 0x217433e895b0a76)) (q (w 0x3c35186a70bb6 0xf8c2f687eb1012 0x130626083fe8a03 0x15d229dc67d0705) (w 0x113c52345ed889e 0x1a8c42e8b488c8f 0xcbc1f18b150d42 0x99c262472b8962))))) (q (q (q (q (w 0x21743ff868b0806 0x1e762c2800884cf 0x174459081791169 0x11a42388bcb0722) (w 0x20ae48089449013 0x202441dc3531106 0x1fea404c0d501b6 0x12fc30448978d46)) (q (w 0x1a8c1bd881104e2 0x2022450c2bb0d56 0x1432404c32f07c6 0x5e40e7850d85ce) (w 0x1a7c1bd8271177e 0x100c467865d0e32 0x33c024810e916b 0xcbc5cd88b50bfe))) (q (q (w 0x233c44b48b587c6 0x201442a8ad0912f 0x14b427748b985c6 0x2ae0d780aa91ab) (w 0x2b42480c9970721 0xdec0bd49ab9652 0x11a44e5417b8cca 0x1a7c3898a0b11d2)) (q (w 0x36c06a883b02f6 0xaec1f182e3070e 0x2fc1c349c18496 0x18ec40387fa941f) (w 0x2cea50dc8051423 0xe1c3ad4a3d835e 0x286e0688a1a961f 0x1a5c13584bf0b3d)))) (q (q (q (w 0x11b415d88b11022 0x290c3bd44bf8496 0x23a449b87fa9643 0xf8c5908b2f88da) (w 0x192457b81d69643 0x18410082890442 0x1eb4004824b05c6 0x18415d8b2e80c3)) (q (w 0x2c8407580e901c6 0x2fc01182bb0a16 0x2bfc09140618b86 0x38e3e3883900d2) (w 0x2ac2be87e10e56 0x4ac08284190fbe 0xaec59782bb1642 0x1c3c5f289628403))) (q (q (w 0xc2401788e9006a 0x1cae23682bb07c6 0x8c13e82010eca 0x12ec2cc4201820a) (w 0x22c4408868b04d6 0x1f1c404845492c7 0x8840c981d500d2 0x192418688ed0512)) (q (w 0x15f417189630cba 0xf8c3d687df0496 0x155c39548098576 0x8c15d8b2f11d2) (w 0x804404846d020a 0x1842e180230a16 0x51c537827080c3 0xf740eb873302d2))))))) (q (q (q (q (q (q (w 0x107c1a8838b0a96 0x225c03283291142 0x15f449388b50f8e 0xaec1f18b210a16) (w 0x19605f80230b86 0x7944f7885b09bd 0xa5c0c982d715ae 0x2aec124824d0532)) (q (w 0x2a743f0877b0962 0xaec20c80ab0afa 0x11a423883e300ca 0x19601185c30c8a) (w 0x1d3403288b90f59 0x170c1318bd70fbe 0x19603080230576 0x80615d872b165d))) (q (q (w 0x8c1c5cb7904fa 0x12fc38c888287bb 0x8c5bc83dd0e86 0x1840328b790e9e) (w 0x27b400440618046 0xf761f188ee80cb 0x1d92030c0610ed5 0xe2e011838b0b86)) (q (w 0xe2c2e18a0f0f59 0x1fe44e080e2897f 0x8c25c81050376 0x9b40688a1081c7) (w 0x12fc0718bd70e9a 0x170c13187ad0496 0xe2c01182bb00c2 0xcc0bd872081c7)))) (q (q (q (w 0x2c641c382e31106 0xaec31f809d0496 0x2de40dd820108da 0x18407180230972) (w 0x1862e2875d0ed6 0x106c1a985bd1415 0x1c6c234885d11fe 0x28dc06980d70e32)) (q (w 0x23a2069ca4314a2 0x217c24d40d78aae 0xf6425640e38802 0x8064d3830e82f7) (w 0x2262030c0610de1 0xb8c4d5438b889a 0x141c2b944bf81a2 0x2b722abc7670a97))) (q (q (w 0xd4446a45bd86be 0x1cae00783808de3 0x20260d0835f1349 0x86216fc2d905bd) (w 0x16dc030485b88c6 0x1861f6806090bf 0xca44c2846309a5 0x22c442e84030802)) (q (w 0x15cc287875e89a7 0x99c2bd84c0912f 0x12c4197885d0ffe 0x1fac351855704cf) (w 0x217c096876907c6 0x130642f88970046 0x174a2abc5c70ec9 0x118c35585a906f6))))) (q (q (q (q (w 0x28c1f189e5083a 0x174e228888a8b8f 0x2022445c8c70059 0xcbc439480981b6) (w 0x1b3431d489782e6 0x228627e85729133 0x22d627e84510ae1 0x1da22f7c5ef0935)) (q (w 0x20f245cc57309f2 0xf4451648919122 0x13e428187e491ab 0x1fac13386a291db) (w 0x1d9a448c3e31122 0x22442b988ef8a06 0x1ef2448c8b90e76 0x1fac35182670a06))) (q (q (w 0x13e43df48b987c6 0x15d422887b51172 0x224644887450ae6 0x1b5436584231115) (w 0x92c25881730986 0x22e628485729117 0x66c14749278e8e 0x1aac27c86210f96)) (q (w 0x1dd417780d90ff6 0x9d40aa87a70492 0x1e241668a23153e 0x20f42b984511126) (w 0x258e1668758851f 0x130404b828f124d 0x4ec42d49279122 0x20e428281f504e6)))) (q (q (q (w 0x1d1c1f1883d0ae6 0x7d242dc741059a 0xa3c449811b12d6 0x1304493885b107a) (w 0x1294229428f9122 0x1d0451188a3107a 0x177619785dc90b7 0x224e27c88ed0f46)) (q (w 0x1ffc33e86dd08ad 0x106c25886a30d4e 0xf8c3c187a112ee 0x1e4222bc35706ea) (w 0x2ef43be899d0336 0x7d412481550bba 0x224c1ab845704ea 0x25ac2b9859107c6))) (q (q (w 0x115c27c87a28bbb 0x216c4b185dc8f43 0x17761ba841907f6 0xb340fa84a504e5) (w 0x114c449c96b10b7 0x1d041ba8419107a 0x25ac0fa87a0924f 0x249c41e811b0ae6)) (q (w 0x13041fd828f0bba 0xa3e472875d1122 0x1e422eecb39036d 0xa4420181bf097a) (w 0x181c1bd885d021e 0x1aac35189390ac6 0x171c3fd894f0af6 0x28c1f180d10496)))))) (q (q (q (q (q (w 0x171e229883c897b 0x15ca191c2350645 0x10641fd8575084a 0x16ec1478425820a) (w 0x22c14c47a1892e 0x77405e81b91123 0x2a7c553893f1492 0x22ea472c2cd04ae)) (q (w 0x225e44b89278abe 0xa4430381bf021d 0x1fec508894f0d56 0x28c1f180d10496) (w 0x261635787fa92ef 0x225a4cec16313cd 0x238244bc173065e 0x25dc3d649a78b76))) (q (q (w 0x199e2dd86669357 0x134c35149c19356 0xd5c05183e30836 0x1abc58a44d38f4e) (w 0x1ec44bb84d28d5f 0x269c4d589c112ee 0x15c428284bc89a7 0xc8a25ec5bb089a)) (q (w 0x2b44394858b05ae 0x2ca402b85a90276 0x1abc231881b0562 0x1e2445983571436) (w 0x1e3c3c280d1097a 0x16ec1f184d30f26 0x8d2191c9a70146 0x5643868325058e)))) (q (q (q (w 0x16ec45c44bd85f2 0x1c36065898489a7 0x1dd440dc15d0d25 0x5741084897912e) (w 0x206c3be48b385f2 0x2674386889712d6 0x10641fd84d308a6 0x15d4051810507c6)) (q (w 0x1db2269c5bb0646 0x1abc38680bf1166 0x1134394878900ae 0x134c3c9878f02c6) (w 0x28c4d383230aea 0x10920b1c5bb07c6 0x25fa191c6670b76 0x25fa212c0971446))) (q (q (w 0x16ec21284a5176e 0x10962dd8993107a 0x1e64068805b1309 0x13cc42d44d38f2a) (w 0x109426985730aea 0x12942ba44258b76 0x25c4bf86c91146 0x19ac3cc44a58b76)) (q (w 0x15d2269c7a30f2a 0x129426986679126 0xfec19185c7084a 0x16ec08283e30832) (w 0x199c3c7432382c6 0x58c2dd83230f06 0x228428288e48647 0x15cc2ba879f08a6))))) (q (q (q (q (w 0x2a7c3ac44258b76 0x842269c097094b 0x1abc17c815d017e 0x5763d187990ede) (w 0x24fc0c489cd1789 0x95c54f8aa511ca 0x2754386815d059a 0x4141f183fb133a)) (q (w 0x134c2dd8575089a 0xee40c482f282bb 0x2a7c552885b127e 0x15d43c182cd04ae) (w 0xc8c212815d0b76 0x10641fd87a102c6 0x57614781050982 0x1a6c1bd86d10d6d))) (q (q (w 0x5743ae41638d3e 0x846296818e82bb 0xc7a147c7ef021d 0x1342191c5a71552) (w 0xbca1dcc3450316 0x1fbc1384425968e 0x25e4284875e89a7 0x171e42a8b5c8a0b)) (q (w 0x133a333c8851199 0x1bc20f8c97303e2 0xb744f7466b8326 0x1d9a357c5b10b5a) (w 0x1da43f586a304ce 0x16dc2b984f907c6 0x99c22b87a284cf 0x16dc282857309f2)))) (q (q (q (w 0x115e1ab88a684cf 0x133426783ab1119 0x14742db8a1f0aca 0x115c3ad43ab8a06) (w 0x16dc47e82668d93 0x1444383826a84cf 0x3ac09146f18562 0x1c36586873a8247)) (q (w 0x442394c93b0839 0x16c066476f808e 0x9342fd47958296 0x149c0fb89888f3f) (w 0x149e0b5826a83ef 0xfe2333c667128d 0x183204ac09508c2 0x95c35844618872))) (q (q (w 0x1ac60f586e68c1b 0x2f92373c43715f9 0x5cc01647a18146 0x16e62dc89d2805b) (w 0x297240dc9ed12c9 0x14244bc485580b6 0x1b6226806c90b7 0x28fc34a81bf1301)) (q (w 0x1d7a446cb95143a 0xef40ae406d80da 0x225e594828c9127 0x2232450c5b70ba5) (w 0x1da41ab8767065e 0x2236585896b07c6 0x1d5a451c4570ed1 0x13062608505111a)))))))))) (q (q (q (w 0x141646386230059 0xa72446c5bd09c1 0x5c413748a78ace 0x199e333830e9167) (w 0x269245cc14b0e75 0x876068821d0abe 0x10641fd845310ad 0x228645088cd90b6)) (q (w 0x1d7c3b486a10ecd 0x248c0b48b0b12d6 0x5741828a45017e 0x22842608267012e) (w 0x228e451875e91cb 0x24fe585815d0eb6 0x1e4406d832f0a01 0x24fc3c487930f0a))) (q (q (w 0x2c2c13181050106 0x2c3c0ae450192d6 0x99c47287650a02 0x57626088cd1142) (w 0x1d9a164c2c914ad 0x64c3b4806d10a6 0x276c56b8361052a 0x25740c880bf03c6)) (w 0x95c4918bf90592 0x130404b83e30832 0x1b63ad826702ba 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16321605477540953080250372),(10,6896247072506069346548771553730581),(12,62871669684270893737582734),(16,125355601207437),(17,92914571714612),(22,7261835529744121302002566739337220),(23,436884902009806879),(24,8412530502476195242009),(31,972869339471618183),(33,1035941177416278183),(48,11342110805),(50,896316943107244164),(54,76472970562611212976824374),(55,1843369),(59,954863736451145863),(61,2542568099300901199494519804879232591740412044),(62,16980385945),(66,4612122915425703501879),(68,12544200348019135275027),(74,117661972979867),(83,1918569481602930360324),(85,1040449173949063318),(87,959350843269759108),(96,119996218156261733401092121),(97,10330424396850718212115),(99,1153027619626934417),(100,1585335794821406752),(102,3579028655863706583048),(105,2535516627715993720798708140253215),(107,563000535318757431),(111,51509329277412593564895366843241381892),(112,56494056015493838975226503056536420356),(113,3579082728200118861844),(125,4612122914324648034324),(128,9297978721614351212598),(129,7084410011351044702356),(145,7969817686545936883848),(147,563010433071095840),(148,1825617434191872281639170223775790),(150,17181761705),(151,119302783664152),(161,86871083065377),(174,1139533862302048341),(177,12581165902558564524052),(183,10920927390935567114248),(189,9445746396616225038496),(190,37782658519637951504785468),(199,1071984270166999137),(204,143617668984422448746939432964),(207,11437445232199360462895),(209,886453927976544622506294968326),(211,970634455073768626038872539142),(213,10330415389651463372805),(216,8560329705974398263431),(219,70126220951332925597876358),(222,1072075721353374567144484126761),(226,3800484172986658979881),(228,185271601971244),(230,138551351550127),(231,762589200042650530362150666244),(237,886396201694690895436865437737),(246,11363685274753373192237),(248,71335183677961894102442152),(250,77380587534764394274947232),(251,77380587552798587014054061),(252,968391031027835033),(256,19647332235236435579535368),(259,11363649242107861958661),(261,711647912471830561),(263,138544975421525),(264,1044962122310475873),(266,100617462079638),(268,3579082728200118468628),(270,31133049957879182753316889),(271,12953534641),(274,1715907196182986784),(277,71335183682455599869984942),(280,227053513662486),(282,106115355779217),(286,1787959290313760772),(287,103366241173637),(296,1769673),(297,10920936384940078211079),(298,17531416866987303042596868),(313,77380587534779238151790760),(320,1535760461839237140),(322,22064409012137605818687510),(327,1391626030229389320),(328,11363577185613537116185),(329,9445746396616224669841),(335,1761481),(338,19042574141505591390339090),(342,124258908332187),(343,11806208974137992675345),(352,1153060609605869629),(353,8523395679932774531204),(354,120960709206164),(356,1139536062601142440),(360,1153060607593193645),(361,105565801316527),(362,9445795929614452129967),(365,2941209),(367,1819489987813892140),(370,563009333559468064),(377,106115691372716),(378,106115691282591),(381,1612349146651205702),(384,68915856092016416312770710),(385,1769665),(388,4612122915425703477313),(398,9298023809293577765012),(401,77380587633843586546925727),(417,1031445275377049801),(421,8560320698775009263749),(423,564567156804165031984178462852),(443,3394592769463074103316),(445,3547445),(447,1711498158918287452),(450,106397573627091220791820296),(451,391859901187940374),(452,8560329699926614810820),(453,1153045214430568608),(456,224306412503116),(468,77380550686333686760472748),(469,1139536614034833596),(475,901327947572958998693593579561),(476,8560320698774204096645),(478,391859901187940377),(482,31133566511758590756855830),(494,3800484193329906098249),(502,2072745),(507,8486475169636828758163),(529,3547433),(530,9334921801040758481065),(531,1585320400450560032),(537,1013431976379195542),(538,15503794329),(541,9445746397716005183689),(554,309521885785499995704404811836),(555,3800421132488285806633),(559,1008928926440472731),(560,999917329071923353),(562,1837521980522930254),(570,15101264041),(571,14430052521),(577,138553499295951),(582,1013432526336262303),(586,1008928925903593630),(591,29319845709414273399390228),(594,1139516820878950452),(597,77379554463065167451390111),(601,31133566511758590756855849),(606,9445872482560169468049),(607,3210116310531607797785),(612,13134644785966536564809),(613,1049450876786745509),(617,1265544484197007380),(623,1612349146651205670),(625,8560320698774472663204),(626,15571099801),(642,8621046651157975999391358970568708),(646,14094753691269427855407),(653,16980386007),(659,11363464594523139973161),(668,70126147164364328548991108),(669,1914073826997092360),(675,9445800446957035438268),(677,17181745321),(679,11363649242107862130708),(681,20871757886),(683,127556302086240),(689,1927607717301207090),(704,1711436585125765173),(705,224308627095628),(706,1044931881915957381),(707,1153060608667254963),(710,1017933926738911410),(714,421967249968925371922678417641454482661380),(718,114852565098902885036040252),(719,14020088505352482988085),(732,16980386005),(734,31133160660864922755940356),(739,11400551742402673942569),(741,213856219611140),(742,2029313002488157380616),(743,216055242866692),(744,218254266122244),(745,17181515929),(746,1612345298024800335),(747,222652312633348),(748,3318039),(749,224851335888900),(750,4848070369274782622717381442863238),(751,15385147558008749203476),(752,5608373201693613498428),(753,3800421132487614603286),(754,70126147164364328548991125),(755,108211847827261846859669536),(756,10920927384338228887560),(757,14462598659849064669190),(758,17181712537),(759,30528956027997586780192841),(761,1860034478551121942),(762,1612345298024325127),(764,120894574344944062606491654),(765,3320765255823988736044),(768,3449113),(770,3514649),(771,3547417),(772,14020088513050138124341),(773,116551789518869),(774,1031424932129742981),(775,3514655),(776,76169706198090083870367769),(778,3542193746401240399948),(780,3252519),(784,3547447),(785,3481897),(787,106115557138606),(788,213861052039244),(789,216057927548972),(790,217707194990636),(791,222105241501740),(792,224854020571180),(793,167679415926828),(794,1612345298225651719),(795,216060075294796),(796,220458121805900),(798,3579060207452397240342),(799,4612100396326377136148),(802,4612100396326712680473),(803,15101075609),(805,3137847),(808,37783433354950489835978772),(809,4021678471983831351342),(810,17181630617),(812,1040432130780553366),(818,3547457),(819,2398355985748044546068),(821,1044962114592628775),(822,3318085),(824,4021840609816753848364),(825,17181614281),(826,1585320400047513617),(828,1481731012152557588),(829,2105408),(830,3481929),(831,3514697),(833,222657145061452),(834,1153060609606852828),(835,217709342736460),(836,218259904036963),(837,1878068121400131634),(838,1896082519909613618),(839,3320778767723590647824),(840,14610186140833836236816),(841,139101174423712),(843,15385147560759206117436),(844,990910679572062229),(846,2140029502323630850052),(848,31133566489239492302766102),(850,972895731307806868),(852,23019339886),(854,12618036865012607426579),(855,115456917242671316058251308),(856,4575283464424686755886),(857,30829748429675369062522886),(859,107605761626495690282967060),(862,1044962122310688903),(863,31133418915284153847250952),(864,855784546192687254),(865,15385039458423552778281),(867,138542827675701),(868,6715078761425551237161),(870,227054990278678),(871,3449189),(872,3481957),(875,2941225),(877,3449191),(878,3481959),(882,4021840617514677665836),(883,8486502191235465855176),(884,4612100385331260874784),(886,3579082729299630096406),(887,762589200042650530363560067078),(888,71635828136344082803212324),(890,972865490711134341),(891,30528992813381748808515604),(892,8412530547011919970441),(893,8560329705973257527465),(894,14131746239366994255894),(895,154487222870038),(896,14648255073431599628292),(897,824258248953725061),(898,98964435640381),(899,1391671665264181284),(901,89464237222577360865640473),(902,15369576472),(906,4612122917624860950560),(907,7969817696441138839687),(916,170979897262102),(917,12101392913613734584325),(951,10330361346455935041543),(970,29319402933505060692500500),(971,29319845686892427106353184),(973,188024743452694),(974,8560081976655522971782),(975,27203708975707367282163756),(976,25691666153878105062809606),(1013,1540287703248683081),(1014,1540287703248683087),(1015,2531609),(1016,2892057),(1017,3579082699059235029000),(1018,104465887043734),(1019,25636610110),(1020,562997787881824287),(1021,188022327517206),(1022,25636266046),(1023,3416421),(1024,154487222747158),(1025,3210048738393241862152),(1026,11363577188362450542617),(1027,3383639),(1028,3800421137435417001991),(1029,3800421132488486862856),(1030,3383607),(1031,210564866080828),(1032,3416445),(1033,1589839396126556220),(1034,7969808679346279424133),(1035,4612235513113774497824),(1036,1071984270166614182),(1037,1040457420286345351),(1038,2810137),(1039,188570405363734),(1040,188022327238678),(1041,1396149973036736534),(1042,1531274456680013844),(1043,99516071190662),(1044,3383679),(1045,210562315886662),(1046,68725651259452),(1047,689133764974657566),(1048,27716862014),(1049,27918188606),(1050,977386677893398592),(1051,119302649348120),(1052,119303454654488),(1053,37782141979275391106818103),(1054,16980312257),(1055,4095636601008770613294),(1056,869283245211238424),(1057,226505905635360),(1058,563003285909782560),(1059,210562986934304),(1060,1544781406935744532),(1061,1153060609606516909),(1062,21542944830),(1063,37783433282875301464260644),(1064,222105711403052),(1066,84628017435285879810891796),(1067,2072792),(1068,1035950523265114246),(1069,2072777),(1070,3416405),(1071,141298586280021),(1072,3579082729299630407712),(1073,23690330174),(1074,3514721),(1075,3579082717203660242976),(1076,19647332235247982129479712),(1077,8523368657784919367830),(1078,25636610158),(1079,3210116292387652419604),(1080,3449173),(1081,25692699239112873404039188),(1082,1720563081526566934),(1083,569517707998579934010404946054),(1084,972864940955279495),(1085,12544240884268099248148),(1086,2892085),(1087,1139528917520589001),(1088,210014908719159),(1089,210015110045751),(1090,3137857),(1091,4501500985682430394400),(1092,2629943),(1093,32644797613767974375989252),(1094,7261357683377394186456379252948996),(1095,84122639433780),(1096,824256599484965011),(1097,1139458540185247769),(1098,1441187618577842208),(1099,3210116308882340233238),(1100,169880385634326),(1101,8153897777577735749654),(1102,1153060608197492924),(1103,117110136283270),(1105,8486403041664986177577),(1106,990910129817165977),(1107,1130507972356915350),(1108,193528878342176),(1109,9445872497403912110252),(1110,103366375415956),(1111,105015844151461),(1112,3416373),(1113,11363433067675876753413),(1114,140752992149657),(1115,119307279974472),(1116,83569393803297),(1117,30528992889958886600376340),(1118,8781695141206178586793),(1119,855784546259771542),(1120,3514709),(1121,7822144650911939199040),(1122,8302007728899599098006),(1123,3383655),(1124,2941285),(1125,25636331582),(1127,15384967400829514850324),(1128,972865490711117959),(1129,1860043276791914534),(1130,12101501001654058950673),(1131,1720563079982858262),(1132,824242854582861956),(1133,100615582834820),(1134,1044961022799421613),(1135,1715904446934171668),(1136,2097383),(1137,37783433282875301464145940),(1139,2398346975800010735636),(1140,208915598639164),(1141,435603969741889489191269949444902269493308),(1142,15637200996),(1143,1908836),(1144,1855518784765788192),(1145,4612100385331395133472),(1146,19647258394221893753503752),(1147,414379000178720788),(1148,15571001545),(1149,83023128215684),(1150,2097381),(1151,3449175),(1152,27204041026120535947534340),(1153,210562315862086),(1154,3449161),(1155,129757876101316),(1156,29319845686892427106058248),(1157,3579028678406714949640),(1158,4501469472579868090393),(1159,900803498021822473),(1160,3320765255821304053764),(1161,139100905971886),(1162,3449129),(1163,15571001497),(1164,1531305793096949828),(1165,131403921899695),(1166,1387141674270367780),(1167,30226466255621554296102916),(1168,1603349094557589540),(1169,100617461989524),(1170,2105468),(1171,30528513261094473547677716),(1172,1396149973036736550),(1173,13134545706772720951337),(1174,549492487027671072),(1175,972895731307823254),(1176,824258248282652820),(1177,103366375415972),(1178,228704928890912),(1179,3121495),(1180,3514711),(1181,2810167),(1182,33249260523574189116170278),(1184,1396151622304178214),(1185,855784546461016217),(1186,188022327517254),(1187,19647332235247982129446932),(1188,4612235510914415558688),(1189,140753059373269),(1190,37783433354935644281241632),(1191,3210102794234831880214),(1192,3210048751039504760857),(1193,31133418915280303409061913),(1194,15571017881),(1195,12101424440460527869977),(1196,9445872513896452366510),(1197,12544240884268099321929),(1198,99517749108884),(1199,3121493),(1200,4706086072895540145821421006397460),(1201,139101174472756),(1202,1040457421293019271),(1203,1531274456545517588),(1204,104465887043719),(1205,2072805),(1206,1711436584052031539),(1207,33551454981412405991817260),(1208,15975263202941212065817),(1210,12101392913613734617113),(1211,3210116305033915342873),(1213,105559626096665),(1214,1126024165952250003),(1215,98961750958101),(1217,8486358058452854882472),(1219,14020088513049064480837),(1221,235851754471456),(1222,3579082717203525926944),(1223,93695551328666361425813529),(1224,130857387728993),(1225,17181761765),(1226,16980443352),(1227,1842020078028251140),(1228,1265558230038773780),(1229,12544222866021097775172),(1231,2810165),(1232,846778190912226228570169745412),(1233,1265559329550417942),(1234,26297162157928486757777430),(1236,103370500236976677299994711),(1238,14093861967548964675628),(1239,16020111946448387969286152),(1240,141301472264276),(1241,1396146124611698710),(1242,15570903193),(1243,1540278906014556182),(1244,563003285909766176),(1245,15571017941),(1246,69520245214845787398537369),(1247,108312969494662),(1249,10330505466592283009046),(1250,4095636594410358423596),(1251,116556621946973),(1252,4058747620859629322262),(1253,27203967239142594794635270),(1255,17181712599),(1256,15200788170675012681736),(1257,17181712597),(1258,1892577),(1259,1544791303614152742),(1260,127008962560166),(1261,963857191877664901),(1262,15101255873),(1263,1607853794636169276),(1264,1013430327178879174),(1265,972895730301067411),(1266,414379000178327572),(1268,15369699529),(1269,1396149423549374502),(1270,109413689344135),(1271,4095641104608263618604),(1272,999919528296767638),(1273,15503917257),(1274,391851654850732054),(1275,563010433473765449),(1276,1607802660835196936),(1277,15571017929),(1278,4501501006575567421502),(1279,15369691337),(1280,9445746397715736682656),(1281,25637150845),(1282,100617259638807),(1283,17181761752),(1284,15503991000),(1286,1153027620096696465),(1289,106115691372721),(1290,15503909065),(1291,1040435979809603759),(1292,13208364209366677250121),(1296,1855527031841275912),(1298,7969952822025031950489),(1299,124807187701924),(1300,124806717800596),(1301,1843401),(1303,1153027619761332384),(1304,1040432131183132807),(1305,100615448584222),(1306,2941239),(1308,1031423832416747653),(1309,4612122914324513988628),(1310,69823804974946435258982534),(1312,13208332683068834390054),(1313,4612077876679308206102),(1314,864791745917010068),(1315,15101264065),(1316,116558434312327),(1317,1603340847884836900),(1318,139101174472878),(1319,7969952822021810364549),(1320,210015110045727),(1321,126037453485803870320500804),(1322,31131979875570177766735876),(1324,954849988058800183),(1325,4612122917624860639254),(1327,12617964804669589348377),(1328,1126026915805282482),(1329,8412584580857035210768),(1330,954875284611965065),(1331,123622995615113317506555912),(1332,1387141674270367764),(1333,1396151622304178198),(1334,436899197338763296),(1335,1391629878721429524),(1336,1396163717401862163),(1337,990910679573217413),(1338,1585320401255964704),(1339,1400676115538296870),(1340,887312492832915590),(1341,4575211414528975290444),(1342,10330613566177009647636),(1343,188570606690326),(1344,11437229051169969717255),(1345,119997324825803115358003204),(1346,3137817),(1347,1153027620096835617),(1348,7969961827575153287318),(1349,1711436584052031547),(1350,210014908588079),(1351,7139715222561938399235406479851552),(1352,2924853),(1353,2361444477154332344336),(1354,1540278906819649555),(1355,972895731106570390),(1356,1711436584052072507),(1357,10330559509787811454981),(1360,122060220833942),(1361,1603340847884836932),(1365,115455736538452910642937900),(1366,126035018141776923609833493),(1367,14094897806459651350560),(1368,14021128846212858257453),(1369,1819489987478298665),(1370,12101501004952929615880),(1371,1333088032240345093),(1372,10920927381589449711621),(1373,36875853429412795251048468),(1374,972894631594926228),(1375,14508622630536774728974344),(1376,14094897793815267631136),(1377,1783486482179801134),(1378,68916741670855888258367620),(1379,1044962122311065775),(1380,237502900961340),(1381,19647332235249081641074710),(1382,208919893876828),(1383,11806353092076256960529),(1384,11437373172956055117849),(1385,549474892828344352),(1386,15385134050509878386741),(1387,105015642783903),(1388,1950087779065298964),(1389,12101519016052702380037),(1391,77380587552799686122848444),(1392,999917878962176135),(1393,8412688192242479177875),(1394,122060220833927),(1395,15571099864),(1396,15571099863),(1397,1139538264443338916),(1398,10330505461644010897425),(1399,1585320401322631193),(1400,1441187618913247257),(1401,15503917225),(1402,2695489),(1404,495449290693918752),(1405,1062977070777794597),(1407,88520954478622),(1408,17181614233),(1409,1008928926910234782),(1410,1040432131183288470),(1411,959366238378950809),(1412,972885831676248197),(1413,2072807),(1414,15369576601),(1416,70126147164367078200475797),(1417,96718677692073663508422681),(1418,12618036865013211799574),(1419,15369691289),(1420,562985691240636454),(1421,7261914757906635710466344683380773),(1422,3320765255824324354092),(1423,140753059455189),(1425,1860034479021023257),(1426,14020088513049064284205),(1427,235851083325462),(1429,3800484190580187119638),(1430,188029843726358),(1432,13134536697925339783204),(1433,8560104494653659848837),(1434,116010624778388),(1435,12544348973408069525524),(1438,15503892633),(1439,140752858128585),(1440,9445746396616225054880),(1441,1441187618913255455),(1442,945892588104166460805685567520),(1445,15385147574503101579341),(1446,3209981195393813356548),(1447,126041880375618785197236244),(1448,1396163716931960863),(1449,193520556679200),(1450,240187571441019956135555612716),(1451,15369699497),(1453,10920927384338698674184),(1454,11437445230550093045801),(1455,30829305680793252013326340),(1456,37480131907821365780660300),(1457,10330559516384411435016),(1459,11363649245956354154516),(1460,10957829906074121445417),(1461,1540278906014588953),(1462,1441187618107940889),(1464,104465887043750),(1465,1842007985816510510),(1466,1860043276791914558),(1467,31131795439656287464644612),(1468,4612122914324849532953),(1469,107598198429891477224464425),(1470,11806353092076257017881),(1471,10920801280799883427865),(1472,309518561313305554164793163820),(1473,4612149924926826389545),(1474,7261357683376656168054850616082436),(1475,16321605477540953281576964),(1476,10921215625709966663705),(1477,1724926490199908374),(1478,562997786539647001),(1480,309521886043794948981476966473),(1481,11363649245956354228265),(1482,12544240880419607224340),(1483,1387177408666705956),(1484,210014909030479),(1486,63145550647117941295935112918241165316),(1487,1540287703517159497),(1488,13134536697924198506501),(1489,1787976886391980036),(1490,9445602261084499345567),(1491,15385147574503235821645),(1492,15237474523479364001833),(1493,14647106637931078631428),(1494,14647097629632178044934),(1495,3210102794235033206806),(1496,10330568516986596392967),(1497,14094852772111974023247),(1498,14020088513049668362285),(1500,1031423831544316038),(1501,1720442135247331383),(1503,11363649248705133256724),(1504,4095668111911504289844),(1505,8560329705973257527431),(1507,11363487112520941248532),(1508,10920963408737201324040),(1509,1783494178157273166),(1510,1711436585126035507),(1511,886453927976544622506294968343),(1512,114859316620739711664037924),(1513,1819489987679658030),(1514,824246153117745284),(1516,79169199546393),(1517,1603338098971279396),(1518,83568588398613),(1519,88520953937936),(1520,1842018978516606982),(1521,1031427681043259561),(1523,11363649248705133297709),(1524,1040432131384615062),(1525,10847144917140509089798),(1526,15827743312241110491157),(1527,1139516821349040297),(1528,8302007711304795758740),(1532,100617461874836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676426,get4 s2676426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99e03e88930e75 0xd8606c872916a1 0x57403e826700d9 0x154c0cf406d92d6) (w 0x281a03ec2e30a62 0x184036415d8b6e 0x67e1af800080db 0x16ca133c56b052d)) (q (w 0x15ac296829d05ae 0xd4405f84ed09de 0x201c414841b083a 0x140648988aa8983) (w 0x1ac22a9c4490ae1 0x2c7c3b245b38566 0x16c0b989ae8e53 0xe1412686b090a7))) (q (q (w 0x19f4362826f0d6e 0x181c11188b10ffe 0x44c55f85ff0c06 0xe160b9805b0296) (w 0x9ba35bc06d0ec1 0x224e12780c514de 0x432450caaf1359 0x5e40e748019002)) (q (w 0x2d3a0e7cbbf04e2 0x1fc408648ab9162 0x23965a284a0919b 0x1d409c83c100fd) (w 0x28f402086fa80eb 0x1aa420d43c189fe 0x84e10981e28d53 0x180a49fc36f09dd)))) (q (q (q (w 0x16ec096453b8a76 0x12d40c3834a825b 0x13bc40c89a8830f 0x1ff42d682d70a5a) (w 0x20a440384c10ab2 0x13be126826c8983 0x2dac2f9866b10e9 0x9c40f383128cd7)) (q (w 0x20a433541e78572 0x1d82335c0d1100e 0x13f447c48198b72 0x154e27e855292e7) (w 0x17f44bcc4f90cd5 0xefe1df83989303 0xe62116c22d0395 0x6bc2604347868e))) (q (q (w 0xeec56144c189f6 0xeee21088750e02 0x200a27dc0410535 0x69a4c2c04906b2) (w 0x33c3b741a78b9e 0x261606789848edf 0x21d420e820d0ff9 0x192c46b43bb8776)) (q (w 0x1ff61718a6b14fe 0xeee40388290775 0x2aca4c4c5fd0221 0x2676189830f05ba) (w 0x2a62e585f10151 0x17c617681951251 0x9c24d3c0db1501 0x2e4a34cc6c30d32))))) (q (q (q (q (w 0xac45c946c38496 0x168c18c82d49353 0x208413642d5949a 0x17fc2fe88b1100e) (w 0x157420d4319821a 0x4d422f81388b47 0x17aa039c07300ea 0x173c09885310a5e)) (q (w 0x15430787210b6a 0x15641f5804f008e 0xd842e6864f0c42 0x32c177819b131e) (w 0x4c6225883c80eb 0x169a09acb231311 0x2adc2a741398a8e 0x292c36a842306f6))) (q (q (w 0x66c12581731116 0x1d5409f807486c3 0x16c09a40758e76 0x34409f875f05de) (w 0x1da42a9873b0eaa 0x106a03ac75700ea 0x201c5c981358ac2 0x4fe36a86cb06f6)) (q (w 0xa5c0c980bf1655 0xf5c16a445f852a 0x161c23d84810732 0x4fc525851108be) (w 0x1a4c0b982b1062a 0x14b44fe42d586ae 0x15ec1cc83d70aa2 0x16ac2d3847b0902)))) (q (q (q (w 0xc7c16b82f30a4a 0x1d1c123835705aa 0x12c4349885b02ca 0xb5624b874f0e86) (w 0x1d544a986730ebd 0x1d603a875705aa 0x1d416acb0b0ed1 0xb203ac13112d6)) (q (w 0x5cc36e81c7009e 0xa2c3b3864d16d2 0xb54068824b0336 0x44a1ebc7570e76) (w 0xdec4d4447b8a76 0x9242b386810272 0xf441ab845f0706 0x15cc391890f106e))) (q (q (w 0xbe425e88570ce6 0x1206036874f0e86 0xac4340837b1725 0x159c1e881390706) (w 0x117c2b987250492 0xbe425e835700b6 0x1d5c339875b0ebe 0xf5c3ab84810ece)) (q (w 0xe0e1018a928273 0x4c403a813905a9 0xb045c9407592d6 0x16a2098c24b06c2) (w 0x229c12485870de2 0x1b5c2f44139853a 0x134c08942c19482 0x2f9c16c859485ab)))))) (q (q (q (q (q (w 0x181c1bd8ad114fa 0x200c35580510c42 0x3440a5824b0842 0x162434242d986ae) (w 0x241c29a8409068e 0x5760ae851d1322 0x2694145855d14ed 0x59210ec21d0ac2)) (q (w 0x2564292854500f6 0x159c01085a70646 0x102c18f827504f6 0xb241398573043e) (w 0xb342ba8b0103ea 0x5963ae896b00f7 0x29020faca9104e1 0xccc26242c98336))) (q (q (w 0x2814520432382ea 0xd5c40388c70842 0x876068821c87af 0xd5c10e44098336) (w 0xfa4488421d8336 0x12f604580ba8903 0x1402269c3570fc1 0x171c098450185a2)) (q (w 0x6629180188263 0x8b2188c2230621 0x1bf446b422d80b2 0x148e17780d9103e) (w 0xc4229dc1450ea9 0x8e40f1431185ce 0x17602e811c8473 0x6aa2a2c04f132d)))) (q (q (q (w 0x201c4724547809e 0xed448145539052 0x14ca2c3c4a1155e 0xe322c4c5ad041a) (w 0x2f3c210438d89ea 0x16563f583570aba 0x1a1a2d3c3cf0721 0x15641f486191732)) (q (w 0x231c40387eb0b2a 0x3545d545959052 0x27c04c85da8b5b 0x171e0d585d68b6b) (w 0x1096166842517dd 0x47a2e6c35712e9 0x14456d40af815e 0x33c1af84208bd7))) (q (q (w 0x18661f58a948c1f 0x1ab61ab86ad1709 0x2dc20f0c1e10a01 0xb8c09846d5835e) (w 0x1f2c3e487890f32 0x1d603a875c8263 0x1e0a36bc5b71601 0x1e8c3a08799043a)) (q (w 0x1d942db80748de3 0x1f416c40758eb2 0x92c3c987910e7e 0xb6606887fc80fb) (w 0x1f603e84570ea2 0x1f843c7821d0e99 0x15ec486407d80fa 0x1f43e587470262))))) (q (q (q (q (w 0x1bc42db86d700ea 0x231c356407d8dae 0x12402886b9100e 0x4c61ab890b0942) (w 0xb9c117c633045d 0xc3c189817705ba 0x16a428882b10986 0x23fc5cf45a58b4a)) (q (w 0xb5c2d8871b14f6 0x16942b3857b08be 0x1ae4365849d08c6 0xf3c1e885950cb6) (w 0x12c40a581310796 0x1e4c3c8873f0f0a 0x5ba098c06d0b22 0x106c1db86ab0846))) (q (q (w 0x1a1c5e983e9027e 0x175c1e583cf0dc6 0x6740cb890b0ba2 0xe141608099013e) (w 0x16c0a583570f5e 0x2df42d98a4a827f 0x2dd432d86cb061e 0xf3c160819702e6)) (q (w 0x16c0a583571216 0x118c2408860876f 0x2fc1db82d70272 0x242c40183cb079e) (w 0x5cc258814b06ae 0x16441c2809f0132 0x16c160819d0326 0x164439d813f0ece)))) (q (q (q (w 0x1d43b281310ed2 0x1d7c2db807d0dae 0x23c203ac5b90eb2 0x1f622f83d705ae) (w 0x27d2098cb010e75 0x22a4139413981a2 0xf5c03e82b10d72 0x52c09c878504ae)) (q (w 0x5941ab878f0f22 0x44416d8a4080fb 0x85414a80bf0326 0x95c168850115ae) (w 0xd5c204875a8273 0x4e42058bf8827f 0x2fc09f85750602 0x1d41ab814b1006))) (q (q (w 0x1f403d876500b6 0x1ee03a81650262 0x8545fc840b0a01 0x52c2ba8803017e) (w 0x102403d87df0f5e 0x4c40b2807d00b6 0x1da42db835700ea 0x243453f879a80eb)) (q (w 0x1f63d3807b81a2 0x1d62dc80750ebd 0x1d2098c3590001 0x53439240759616) (w 0x3ac02f80ae8273 0x9aa057c8790246 0x185c0bc862b0566 0x36c5f381a516be))))))) (q (q (q (q (q (q (w 0xdec4948a710512 0x22ea0b2c24b0c42 0x5cc19786f70ac2 0x10e021829a82f3) (w 0x5720d2c8850b5d 0x6540cc415d8b6e 0x17445e580a8832b 0x1b1c01787548153)) (q (w 0xb6e1d085188333 0xdc2180c5a30ba9 0xe16216842f0922 0x26404f81951505) (w 0xee400443b78496 0x1026036876287af 0x51e0a3813d0e4d 0x120629282cf0b55))) (q (q (w 0x15e39880570f85 0x16c2f482030395 0xcbc551451982e6 0x165620488188a4b) (w 0x273a2d1c7070a9d 0x10122d2c5950b82 0x181c05081130022 0x16a635d885d0d8a)) (q (w 0x52c11482bd11e9 0x149e15f85268b57 0x16be0c58a290695 0x1a3a2d9c4670721) (w 0x1b43d44227844e 0x170c2ba45c18f56 0x46c5fc4633889e 0x13cc268468f8232)))) (q (q (q (w 0x1b8e108886c8d5b 0xba378c44f1411 0x25c49846fd8576 0x1c1e0888113017e) (w 0x16162c2823b15ad 0x8ae1c983a50455 0x1c9e0bc855d1729 0x10ba30ac3a30c29)) (q (w 0xfbc079846110b2 0xd541be473f8872 0x29406f437d8baa 0x2eb206fc24b013a) (w 0x17142e945d5813a 0x1c9e05187268e83 0x19023c1c2d71625 0x1416125863b0a0a))) (q (q (w 0x12a23c2c99f14bd 0x11e425443a7874e 0x10fc07688c488f3 0x1e4e234859a887f) (w 0x1e6604d80a10bad 0xc9a3cdc05b16c5 0x2b823d1c321115e 0x2dc13a47ab890a)) (q (w 0x173e04c85ce8ffb 0x1e161f187851009 0x132e55e84cb0825 0x25b45c9481984f6) (w 0xaba40fc8b11022 0x20445e842af829a 0x5cc44948599162 0x14f4483485b8132))))) (q (q (q (q (w 0x229e1a988029117 0x23f2454c19b1365 0x147c26648c58b8a 0x235e24789f08a3f) (w 0x18f2434c2bb10d1 0xf0c1a348e58796 0xfbc161842f08b2 0x13a41e3842a8587)) (q (w 0x12401981108787 0x10ae25886f6878f 0x6520bdc47d02f5 0x140c2bc4195856e) (w 0x10aa23ec5c308b3 0x170c253442b82e6 0x12d435643d587aa 0x1ab62478346894f))) (q (q (w 0x110447ac5091329 0x18c1c68372921b 0x1fc44e140638006 0x1c1406b43738942) (w 0x1c163908882871b 0x19ca487c28d0c42 0xc05d49118b6e 0x5d40508abe9253)) (q (w 0x10ce07e84328143 0x8624acc2471749 0x126a10cc46d07c6 0xab2409c46d1026) (w 0x171422c4095812a 0x11662e28a06855b 0x3444b6cb8b0fed 0x10b422e856e92eb)))) (q (q (q (w 0x15ba046c08b011a 0x104c22d82c30122 0x12d41f7808d0822 0xb0e46684a28123) (w 0x104602880490ba1 0x104e22280ed13e1 0x1252216c7ed0bf5 0xcac4cd445b8726)) (q (w 0x12562c485b088bb 0x6c22c4c3cb0935 0xa620d8c4b509ee 0x1a1a2d8c25f01ee) (w 0x1fb629787eb1746 0x2a8205ac0b5149d 0x24a2466cae511f6 0x52457648fb800e))) (q (q (w 0x29cc46682c49253 0x2b3a466c3ef086e 0x20a4436498985c6 0x173a4cdc63b131f) (w 0xed418045cf813e 0xa9c0f982128603 0x13fc599892283e7 0x1fb20c1c183035e)) (q (w 0x108419983e90c6a 0x1b6c26484c50fd6 0x1c6438d87ff11fe 0x84e4fb83570962) (w 0xfa43f683330e55 0x286421084c90066 0xd5c1098a410fd6 0x241447f87190ffe)))))) (q (q (q (q (q (w 0x84e258871b0db6 0x23fc26d8945106d 0xa8c14182548993 0x166c13480130106) (w 0x11b41af84010d1a 0x20dc26e83e30ff6 0x1c64408885d0afa 0x1c6c26486db11fe)) (q (w 0xa0c13282548027 0x166c19b80830546 0xd7c26284010d1a 0x4c1f187fb08da) (w 0x15f4264883709ba 0x1c6440887ff10ba 0x12c438d86db11fe 0x99419b80a68027))) (q (q (w 0x1a341ff859b0106 0x1fec236835f0802 0x217441b84e107c6 0x1b6c47f87191022) (w 0x15f400984b10e36 0x3f458240138426 0x84e0088338814f 0x24ca12ac3691785)) (q (w 0x12d40c484cf03fa 0x12d40c4853909ea 0xa0e15388ac84cb 0x23c14180930fe9) (w 0x22b404587f48127 0x24c2b782a90556 0x992049c257096a 0x133c0fe82790162)))) (q (q (q (w 0x12d40d981e30312 0x16049800504ae 0x99600282571121 0x62426781fd04f1) (w 0x7f448d81e283fb 0x24c00284eb04ca 0x28e2002c257096a 0x24e0c583b90bca)) (q (w 0x942f282550011 0x12d40c481fd09a2 0x13b20fec00504ae 0x95c25a81b513da) (w 0x12d404980050012 0x147c1cc409384ae 0xaac2b783f1068e 0x139c1b78041053a))) (q (q (w 0x2b1c46e81e304ae 0x10629a8093096a 0x22132c1b51771 0x6d413282838696) (w 0x1402084ed04cb 0xa0a020c093096a 0x13aa141c0090316 0x24c00284b504ca)) (q (w 0x10412a83d68127 0x10600284b50126 0x24e25a80050505 0xe6212ac36d1785) (w 0x99600483490a6a 0x16341328bb909a1 0x13a40d981fd03c6 0x24c002825709da))))) (q (q (q (q (w 0x6ce25a804104aa 0xe642c68ac703c5 0x240c584d10692 0x24c002825703fa) (w 0x6cc1b584b504aa 0x4f43aa40058082 0x2407f8a308083 0x1627980048127)) (q (w 0x3fe3a4806d0e95 0x1dea09ec4090ec1 0x13320c5c7330282 0xa8432941b3868e) (w 0x9962cb81fd8b36 0xa0e1c983950925 0x2d5202ec0e900b9 0x2d4c24e84a108ce))) (q (q (w 0xa245f5828a8543 0xc340f585988547 0x8344364349857a 0x113c091434b8fee) (w 0xa04201436982ae 0x61e27b81868503 0x10ca1b6c5bb0ca9 0x123c209436f8916)) (q (w 0xf5e17b88be8773 0x1eaa1f8c0b90b5d 0xdac1e143f587ea 0xb6125802c86d7) (w 0x2392115c3ad0455 0x26444943ad86a6 0xe6e1cd8b608787 0x4a2050c04f0141)))) (q (q (q (w 0x144457d4129844e 0xca41fe859f10b2 0x1252113c2bb1022 0x15ca1fec5830de6) (w 0x10ce28584138b8a 0x123e3ed806d0fa5 0x124e528888515e1 0x30a149c5c30525)) (q (w 0x14402485db17c2 0xbcc14a40c394ce 0x1b43fc87e2892b 0x1326082884102c2) (w 0x1414008800d0ded 0x66c5b4891d038e 0x360b984b10496 0x1b32268c50315d1))) (q (q (w 0x34420e44dd81a2 0x122c1d384aa89c3 0xba44268b42874f 0x11e624384788917) (w 0x139e1f188491629 0x12aa274c3e31729 0x221d3c3a7077e 0x163c53043bf8dea)) (q (w 0x13c36e802c8957 0x2da414581c70c9a 0x27c01644eb82e6 0x188c32488b10a9e) (w 0x1e6a016c64d0dba 0x13b61f18b15103a 0x13d61f186790b99 0x5e434f855f12e1)))))))) (q (q (q (q (q (q (q (w 0x13de05181730e4e 0x2622282c92710e5 0x1b142a9451f8cca 0x250a29ac5fd0c0e) (w 0x7459a453985f2 0x17205ac0b7016a 0xf9c4e5405d82a6 0x1016202840107ca)) (q (w 0x222c1c2570531 0x16c3f9401d803a 0x4342a281128b1b 0x7fc1d8852a8a8b) (w 0xec631c85f883ff 0x2ad21c4c4fd0711 0x26dc144452b86a6 0x8e22c7c80d100e))) (q (q (w 0x51449642398482 0x147c390424185d2 0x16be2be82408a3f 0xc445da8bb31555) (w 0x199440888071052 0x15f436286bb0d72 0x8a41128bb48bcb 0x22141a54225857a)) (q (w 0x21942a945f98622 0x16aa31ac65b0cc6 0xf8c1ff416d82da 0x147c44143ff88da) (w 0xf2c1a9890a8a3f 0xf2c1aa879686a7 0x126c1ce859686ab 0x11bc31b449b88de)))) (q (q (q (w 0x18e6233883e8c6f 0x1d62139c89d04e5 0xe7c4c346278c4e 0x12d427888dc873f) (w 0x289c588827a89e3 0x29fc4108aca8c93 0x20a43fb464d8296 0x95c58346538c76)) (q (w 0x17143478a2e8cf3 0x1a3e3a0875e8d1b 0xc6c13a81150fe9 0x4562ba8257062e) (w 0xc5e2be89c71259 0x2a4a26dc4db16d5 0x7bc0e385f100aa 0x2da40e2802d13d6))) (q (q (w 0x1daa0f7c361001a 0x28c51d46b78d6e 0x28c23683768d9b 0x1026204876a86ef) (w 0x7ba275c19b09d5 0x7be0cd824b02e6 0xb6125802d16b9 0x1bce3af85090825)) (q (w 0xadc10680350d39 0x274052892d057e 0x15f44dc81270dda 0x11b41f1821910c2) (w 0x13ae12584ea841b 0x1d8234eca790d49 0x28bc3ac46a592fe 0xec01c829a8deb))))) (q (q (q (q (w 0x10ee242843a8def 0x16fc21282cd04e5 0xb362378b8084e7 0xbc6315865705e1) (w 0x1a52212c90310d9 0x9aa242cb37131e 0x1c6c1bd88ff026a 0x155209ac86d0e42)) (q (w 0x9c1a683a50b8a 0x26720f8c4cd03e2 0x25921d2c31117a6 0x26fc16b81b509f6) (w 0x1d64124825f10d2 0x2c4a0dac169000a 0x28cc14b82d7034a 0x1bf40da881b0012))) (q (q (w 0x133426780270afa 0x12d40c7852d0a7a 0x143ac814b09e6 0x112c39d41a59326) (w 0x203c43641b58ec2 0x12d4279818f0a5a 0x11b400287590576 0x15dc3b581a5036a)) (q (w 0xf0405541a589e6 0x127442c86ba836b 0xf062be894c84bf 0x1d743ad896b0349) (w 0xaec3ae41a5918a 0x156e2ad860889f7 0x195e3b0806d0fb1 0x694393c9d50ec9)))) (q (q (q (w 0x1cae431849c834b 0x15ac37d84290369 0x15dc0d782950536 0xaf431841b589fe) (w 0x156e2ad826c8853 0x1ed237dc447148d 0x1cce3de87b709ee 0x1a660b988b10d31)) (q (w 0x1a6634c8463103d 0x1d9a17bc2f7142d 0x1f9a3cbc75f09ee 0xc43ac479b89ee) (w 0x5e42ae85048f57 0x22b4045806482f3 0x95c2a181f3117a 0x1cea032cbe90daa))) (q (q (w 0x1ccc3a2408b8f2e 0x1f8e04587608e67 0x23aa399c7330f0d 0x23a430484630a22) (w 0x22c41bd865d0e26 0xf6e15d857d07b6 0x161a2f7c3e30bdd 0x21f415045878bca)) (q (w 0x199c17382dd039e 0x18d458945e58576 0x176c2eb839110a2 0x205c2f2809f0132) (w 0x26e423389850afa 0x18e22f2c2bb0296 0xd2c2a9849d102e 0x1c24414857d10da)))))) (q (q (q (q (q (w 0x2ed42a9c71110ca 0x1ee22f2c14b0bca 0x12165bc80a3090a 0x52c2d583110541) (w 0x5cc0bc42a180b6 0x4f43b54179865e 0xa865cb82a0827b 0x181c45886630d8a)) (q (w 0x69a2d5c5ff0c0a 0x69e02d85e9078e 0x22c443286610541 0x69c30f86250c46) (w 0xb5404c809f0b56 0x1aec38c88a0834f 0x27c1ae85d68543 0x2e5c138862f0bf6))) (q (q (w 0x205c23382a11162 0x216c4a482250bf2 0x5cc2be82bb0296 0x15842c3435d8eb2) (w 0x22c45cb8b93138a 0x4d411288170542 0x119c2fc817306ba 0x15f415d814b1292)) (q (w 0x2214436435d8eb2 0x17e4341883f074a 0x20c2e383a48b0f 0x229c31a85350f2a) (w 0x11bc23385870796 0xaec0a58949130a 0x20e02d857d0eb2 0x1e722c3c67b11c1)))) (q (q (q (w 0x13e40c782550a86 0x1d6c2d888e10e4e 0x241a083888b57 0x166a1a0c3990a82) (w 0x1fdc436834b12de 0x1a5446088290e22 0xf2c5c8895b0a2a 0x11b42be85ef07c6)) (q (w 0x171e27c89548713 0x2de43d545e98ec6 0x1c9c0d2873b0bdf 0x24a312c5870eae) (w 0x6bc2d882570306 0x15ac2d540938eb6 0x2de439e80a7814e 0x6bc04987590dfa))) (q (q (w 0x18942c3875b0e4e 0x1f0a049c5e90ec6 0x24c27c87c51376 0x52c0b981a68b57) (w 0x1f4a0d3c2bb00b6 0xc43ac81a71376 0x24c27c81a509ae 0x1cec3ab87270b0e)) (q (w 0x69c3d545b18b56 0x16c43ed874b0f1a 0x161c39381a509ae 0x2c418e41a78b56) (w 0x1940ea80390012 0x60c36a8be90ec2 0x16dc27c875904ae 0x1d6c0d788e10b8a))))) (q (q (q (q (w 0x6d42c280088073 0x2ac3bc80f501f2 0x1963ad81af09f2 0x1944dd80a70eed) (w 0x13e40d780390dfa 0x24c2c3875b0e4e 0x69c59e87608073 0x238201cc0930072)) (q (w 0xe601c8065924a 0x24e2be85e50f21 0x13040da865b0f05 0xe42c3875b0e4e) (w 0x20c04980a780ca 0x1942c381a509ae 0x20e393803904c6 0x13e4049c9170e75))) (q (q (w 0x2e1c1dd40b18106 0x18fc1ac8709014a 0x1d8423683090b36 0xe426b80830162) (w 0xaec39386fd0afa 0x26b2041c58700ca 0x79440f83b50e32 0x11b418488130f12)) (q (w 0x3ac3b080ab0cb2 0x1d6c26b8747167a 0xaec2be80390832 0x20c3ba81a50f92) (w 0x1c9c03285870dfa 0x29c1ae87888157 0x98c04187c90156 0x161c39381a509ae)))) (q (q (q (w 0x1d9a041c0650072 0x135c59e87610712 0x1943938039034a 0x28c444f40a78ebe) (w 0x42a055c257148a 0x10442ae83331742 0x23fc30c841d0e02 0x26b4390871b0c0e)) (q (w 0x2fc1d68a5b0d0e 0x2ed415087ff0156 0x1cec3b388170aa6 0x114c45c857d09ae) (w 0x1d642bb875f014e 0xe420c80650106 0x1c9c24b84f9034a 0x161c47085c50eb6))) (q (q (w 0x52c07d87608073 0x291416b80970e76 0x161c2e287270fea 0x23842db876b086a) (w 0x20e01c875b12e6 0x2fc04b89e50ec5 0xac42f040a788da 0x29c236825704ea)) (q (w 0x10d43b580830ec2 0x1d6c3938a1512e6 0xe42c388e10b6e 0x2c4c44287f68107) (w 0x107401a87a0814f 0x1bf41f183090802 0x22dc2bb403588da 0x201c43880350e96))))))) (q (q (q (q (q (q (w 0x2de42cd87090e1e 0x15f415d876108da 0x15a437140358ed6 0x1c2407e882910d6) (w 0x11b45bc859b0e7a 0x13e42be86fd0576 0xe4220875b0e4e 0x16dc3b585870b8e)) (q (w 0x2ae041875911c2 0x12440c782550681 0x21ac46b84310ad2 0x1f5c37e877701fa) (w 0x11041b389e30156 0x1d6c39384f9006a 0xdd42c388e10b6e 0x25cc04187590072))) (q (q (w 0x137431d40358072 0x20e27c84128073 0x2ae0368b370ed5 0x2c61f78437081d) (w 0x3d6186820302c9 0x3ee27f80930ec1 0x1d8a085cb2d13b1 0x1dac01a86f3010a)) (q (w 0x1cea096c0fb025a 0x4b609684ff0aae 0x5963ec806101f5 0x13fc27280610e95) (w 0xd2030c16501f6 0x11443af80fb010a 0x5963b1806115e6 0x4f206fc03301bd)))) (q (q (q (w 0x59607d83fb02ca 0x21741c38015166d 0x220c06b87190576 0xd400ac46d07c6) (w 0x1d4c3a5812d0e8a 0x3ec1fd816501fe 0x255439d406180c2 0x18603084ff01af)) (q (w 0x92c14480df050d 0x1b403a877681bf 0x3fe12581bc81f7 0x1d92096c2bb0e0a) (w 0x1d620b2c73b0de2 0xafc0ca41838d3a 0x1b4042876a832b 0x69e0768a88834b))) (q (q (w 0x1daa0d7c44508b1 0x20f43b541b586da 0x112c3b041bd8eba 0x1d740d78409037a) (w 0x6be0d78762837b 0x59401a80850ec1 0x1d740de81af0896 0x1d7422c875d0de6)) (q (w 0x12bc10840858e76 0x6f6171812c835f 0x264a0eac4f31369 0x1af4038807f0a86) (w 0x13cc4c881d50bba 0x18401a827d096a 0x1cec3b3815302ca 0x245c1a6888a80e3))))) (q (q (q (q (w 0x5944c884f31326 0x4dc08d827480ff 0x25453082ab0552 0xa0c29b81e304b2) (w 0x6342bb891707f2 0x13cc25a849700c2 0x2561ca81651322 0x9840d983f90955)) (q (w 0x2540ef85290312 0x13cc25a803504fa 0xe541c980e9000e 0x3a427184a681d3) (w 0xd413e85dd00fe 0x12d439d859100c2 0x3a60b2899109e6 0x46e279873b136a))) (q (q (w 0xd94228834500c5 0x46c00181b70bba 0x9f425a84f31322 0x1cec0b28061006a) (w 0x46e13a875880c7 0x18c3c8851f0e69 0x594030803500e2 0x9c0744063810a)) (q (w 0x14fc45a8907099e 0x13cc25a873b0a82 0x18c3b381651322 0x25c055888e80c7) (w 0xfe453082a904ea 0x1c001807f072a 0x245c0f185dd04b2 0x9f413184f1086a)))) (q (q (q (w 0x14dc279873b00c2 0x220c38c885d1322 0xd40b28085096a 0x1bf4096876c80e3) (w 0xd417180710eb2 0x1c6042816500c2 0x18c03885230ef9 0x5144224063806a)) (q (w 0x11b401a808505c2 0x1c60b28063025e 0x241c26780950699 0x245c4c984f10a7a) (w 0x10d42ee8003000e 0x13cc0b2899100c2 0x20bc01a827d096a 0x177400180710ef2))) (q (q (w 0x1cec13e8577086a 0x13cc25a803500c2 0x59403187db1322 0x1c60de8034800f) (w 0x18c3c680070eb2 0x16ba003c08500c2 0xb8c01a406388da 0x63a04ac08500ff)) (q (w 0x18401a827d0bba 0x248430440ab82ca 0x59459e831681d3 0x3d2097c0950e76) (w 0x2c6409687210cca 0xd426b82bb1106 0x2543b18007010a 0x1be42b580aa81eb)))))) (q (q (q (q (q (w 0x223c398811d00ba 0x1d6421a80610eee 0x2cf44b680bf002a 0xd427c809501ea) (w 0x1c25c87630e76 0x4bc0a681450276 0x1a5a003c08502ca 0x1762368a530562)) (q (w 0x1e00384f901ad 0x186222844b091d 0x1cea003c00700c9 0x11b41324085936a) (w 0x25b43db870905da 0x3442be8b8d0cd6 0x2ae3358842812b 0x19ac2fe89c30c21))) (q (q (w 0x2e343ae40d781a2 0x4b611885fc81eb 0x2be2097c51b0ed5 0x29b406183910796) (w 0xb8c41885fc826f 0x4de0a582e3026e 0x1d920b2c4f90aed 0x270a0c7c165087a)) (q (w 0x1c9c041897b1302 0x1d5c01a800701a2 0xf3c09b41b78ec6 0x1c7c43284a30ec2) (w 0x25ec2be89c71776 0x1c04180350ed6 0x25ac39389910a5a 0x10640188165086e)))) (q (q (q (w 0x1c9c3ac8007036e 0xc63ab80830eba 0x4de43d885d1269 0x1dac0dbc2e31089) (w 0x756107897b0eba 0x12841bc89f50eb9 0x19ac2fe86b90222 0x1d8421b876301a2)) (q (w 0x59401a83ed03aa 0x1c9c003808312f6 0x1f12018c03109fe 0x112421b87cd171a) (w 0xc40b28007006a 0x11dc5c687ce8107 0xfb404187c30fae 0x20e0188007006a))) (q (q (w 0x1f3c0038b8d0069 0x59401887c30882 0xd441588ade83ab 0x2ac4fa864d08c6) (w 0x7543eb89b100fe 0x1f0c22087cf01a2 0x1c393814b006a 0xc4379883509f2)) (q (w 0x57403a40ab82ca 0x10dc3c487c501ae 0x52c01a80ab0892 0x20c27c80070e4e) (w 0x59401886f3106a 0x594220876280eb 0x1c1de80348107 0x20c3af40ab80ea))))) (q (q (q (q (w 0x1daa055c0310156 0x1d41fd8b0b012a 0x11043dc84f90e4e 0x1bcc05581650f6a) (w 0xc601a80070062 0x1d622484370f89 0x1d43e184410f9d 0x6ac3f7820680eb)) (q (w 0x1a1a04ac09f00a2 0xa3c2a740ab865a 0x82401586b281af 0xdec411810f0a9e) (w 0xadc35586210c0e 0x1e1420f89a5057e 0x1f4406880a307c6 0xae12587d90fbe))) (q (q (w 0x1f642f786f30f71 0x1134003803512ee 0x2c2c4f9876b0882 0x57601884b906ea) (w 0x131426185130425 0x13c36885cb0cd2 0x153c06b8641008e 0x16720b2c1730496)) (q (w 0x1bcc41a41d588de 0x131c28a82df03bf 0x65433481d50672 0x269c14585d70b96) (w 0x2034368871315a2 0x92c31d864106f6 0x112422687d102e6 0xfac0b2809f0ab2)))) (q (q (q (w 0x57403a80d10aba 0xdd44f98b0b0ed6 0x5960038031006a 0x59413582bb03bd) (w 0x5cc585876b0496 0xdd44f9815d0062 0x2ebc0184165806a 0x27cc0ae807501a2)) (q (w 0x59401a800706ea 0x65444c86c2841f 0x27c02780d6832b 0x26401c854e81af) (w 0x59410780d7032a 0x92c0ae807501a2 0x27cc3b58007006a 0xe601883751616))) (q (q (w 0x1d601a84e1000d 0x29a40bb82b70d65 0x82430b85cf04de 0x18841bd8ad10546) (w 0x92c26b80750d56 0xe40188b0b0ed6 0xe601a800701a2 0x15f443681af0d15)) (q (w 0x297c35189390e3e 0x1c12584d70056 0x1104224844d09fa 0xc458589f30ed6) (w 0xe2015c0350972 0x3444a7802b006e 0xd4018824b0106 0x2e340ef402b800e))))))))) (q (q (q (q (q (q (q (q (w 0xd4015808307c6 0x2c2c4f9876b000e 0x64c085402b86ea 0x1c6c31088ff0516) (w 0x2644296886d0e42 0xc412587d10fa6 0x27cc3b58449089a 0x1c068802b1616)) (q (w 0x217c2a54037806a 0xdc1bb878f0fbe 0x1dac2268007006a 0xac0188b0b13e6) (w 0xae4f984410ec6 0x1c01a89770061 0x11243b080830056 0x1bcc3da402b93e6))) (q (q (w 0x5a44cd826e806f 0x2644296857d12c2 0xd412584b509e6 0xc4003846d0146) (w 0x2c7411e88228073 0x158c28983e50d0e 0x18842be85890b2e 0x2304388885d0d76)) (q (w 0xa440bb824b040e 0x28c43d869f06f6 0x20a437184af08da 0x2de43da887b0d2a) (w 0x1c23680a30056 0x1ccc27f8031006a 0xfec5bc80390f7a 0xac0188007020a)))) (q (q (q (w 0xebc058403980ca 0x2441a383990366 0xfbc0c3836b0012 0x6c427984b5086e) (w 0x1e2a03ac0390ec2 0x13cc03a89bb00e2 0x1d7401c80650062 0x1b4438980e880e3)) (q (w 0xaec135864106f6 0x8f41e3828c80eb 0x109c1c886870bb6 0x15f40ea859b08ce) (w 0x26401587c3012a 0x92c0a582bb128e 0x204432d880d006a 0x219432f86010cba))) (q (q (w 0xc40038b130cc6 0x1ba2041c7d300fe 0x251c04b82c508c6 0xaec038808300fe) (w 0x92c01c875d0296 0xc40328007006a 0x1c621b84588073 0x18b203fc4f70ec1)) (q (w 0xac45434083857e 0x1d9c4e3863f026e 0x1bcc13186a50ec2 0x19403885c50486) (w 0x1d5a048c0070062 0x41404887610116 0x1c01580710062 0x98c0f884ce8117))))) (q (q (q (q (w 0x13cc25a802b0062 0x25603887608123 0x165c0b48ad90e25 0x2442be851112c2) (w 0x13cc25a80350496 0x11b401880070146 0x1940dd80950123 0x1e2a04ac08b00e2)) (q (w 0x2542e2854b0122 0xe4045807100ca 0xaec32988048073 0xe40c7407185c6) (w 0x13fc3ab40398ec6 0xedc49d87008117 0x215404f80d10c5a 0xe401886f30123))) (q (q (w 0x1ed204ac007006a 0x18ec29380950122 0xac018824b0bfa 0x1940038039006a) (w 0xbb41758b8d12f2 0x1c032803912ea 0x24ec1514091806a 0x34402880490e02)) (q (w 0x14b41d9893e812b 0x254443683fd0326 0x24e401483590e3e 0x18c431687010ba2) (w 0xbac068841909ae 0x1c2424d897505da 0x26433586b90afa 0x7b42cc40d7813e)))) (q (q (q (w 0x25408740e9857e 0x17f406884d701ae 0x3a431586170c5a 0x15f433587090c76) (w 0x25d417582ed0496 0x35e5c687b5012b 0x22c06b80950de5 0x1c01a80310122)) (q (w 0x22e03280390056 0x1554040899303fd 0x1e2c02b824507be 0x2c7c0158b0b000e) (w 0x1aca022c0450b86 0x201417582ed057e 0x193c3218ad10516 0x12409d8045164e))) (q (q (w 0x135c42a810f021a 0xc401a80d10496 0x1a9403280070072 0x2c7c003803104c6) (w 0x1fec3b040458b86 0x2c7c02285fd100e 0x1c01a80d10b86 0x13e404587650072)) (q (w 0x2c7c25f87c2808b 0x1f1c3da84f90b86 0xd404580450de6 0xe40158031000e) (w 0x1d62015c769000f 0xd8c0d34031847e 0xe624483d4806b 0x158412682050859)))))) (q (q (q (q (q (w 0x79c2338b130626 0x177c403866304da 0x17fc2fe86051162 0x18fa022c14b0576) (w 0x1fd43ac40578576 0x11423785de80cb 0x96c3ac40458bfe 0x79c3cf826c8117)) (q (w 0x2461878313040a 0x2562bf84671291 0x1ba206bc85d08b9 0x16fc24040e98576) (w 0x4de13b87588217 0x1d620aec2cb0eb1 0x9e43ac40b7816e 0x61e13d875882cb))) (q (q (w 0x1d6205dc2630175 0x2cc3ac40ad815a 0x2e605c87588167 0x1d620c7c2570eb1) (w 0x6143ac419584b2 0x6260c48758830b 0x1d620c6c2630319 0x24c43ac41a79266)) (q (w 0x6c64918758835f 0x1d620d9ca250eb1 0x25743ac41d583f2 0x7b618e875883bf) (w 0x1d620f8c9130eb1 0x8543ac41f9948a 0x81e37c875883ff 0x1d62104c8ad0eb1)))) (q (q (q (w 0x227c3ac420f95c6 0x31e06387588423 0x1d62109c9690eb1 0x22943ac4215904e) (w 0x8f616887588463 0x1d6211fc8150eb1 0x98c16942558c1a 0x9665fc875884af)) (q (w 0x1d62081c1030eb1 0x1ff43ac425b97c6 0x7860f0875884c3 0x1d62132c5010eb1) (w 0xfc43ac426b8e0e 0x9de13184bc84eb 0x1d6213cc2630719 0x98c47d427b9032))) (q (q (w 0x16002875884c7 0x1d62141c5830eb1 0x2d43ac42878e06 0xa2633c8758816b) (w 0x1d6208ac1150eb1 0x9cc3ac428b8c92 0xa36346875884e7 0x1f5202ec05d0eb1)) (q (w 0x5ac138428f800e 0xa8604f88b28523 0xa8e147806d0fb9 0x156a154c2b50851) (w 0x2caa155c8b11022 0x1b43b542cb81b2 0xb4e0b58bc885a3 0x45216fc6d117b5))))) (q (q (q (q (w 0x89c34b428d851a 0x89e23680570576 0x1352170c5c30ce5 0x27a20c4c5210312) (w 0x1dbc2da42eb8892 0x201c43a430d8a8a 0x2ddc13743179052 0x28c06f41bf837e)) (q (w 0x27841fa837081bf 0xc760038397087a 0x59200ac01505a1 0x2f743a441659232) (w 0xb7c34d432d8c16 0xe9216fc87b065e 0x1d5a19cc5470bae 0x15fc3c9425b84b6))) (q (q (w 0x40608087a88683 0x34a1a2c9c70ed5 0x1a22069c3e30576 0x1a1c25d80a91012) (w 0x247430488e90682 0x22c44088ba715aa 0x92c1f182bb0afa 0x2202125c09d014a)) (q (w 0x20ec2be824b0e32 0x18241a482da8497 0x1c4c3708b950806 0xdec31488c10cba) (w 0x11a423886431162 0x20ec125805714d2 0x92e1f182bb0afa 0x13e04f804f05a9)))) (q (q (q (w 0x181c21182530671 0x137c19d42db8cca 0x19b4235887313de 0xf9c16e82290382) (w 0xe9453a824f0112 0x13c19c830f0626 0x231c16a805b008e 0x197443288c10c76)) (q (w 0x190c302810d1162 0xc92044c14b04e2 0x24ba0acc23502b2 0x75c3ab41c1807a) (w 0x6160c2875683af 0x4da11ac56d0235 0x4de056808b8116 0xc9c1908195115d))) (q (q (w 0x1d8c2e286548643 0xf411a842e864f 0xb4201ec0f10242 0x112c13d40f187fe) (w 0x8d6130856d122e 0x492130cb570ead 0xc8200ec8d1003a 0x9ee0c3811b0b8a)) (q (w 0x3ec2e0819b0595 0x1c20c80610546 0xd1449640618eae 0x13243d640fb8afa) (w 0x1843b580fb1186 0x15d410f831f05ae 0x17143798235032a 0x46c21988c5051a))))))) (q (q (q (q (q (q (w 0xc1413d813b02aa 0x2f044dc4061864e 0x11b442282e5024e 0x1863a08060843f) (w 0x17243d181950235 0x1860c3806102c2 0x1d820a1c1430ec9 0x11b441641619602)) (q (w 0x1eb43fc877a830f 0x91c19282d7030e 0x1844b1876b0562 0xc9c0b0815f0c8e) (w 0x8dc192415f818e 0x5740aa862705ea 0x29643d4415580c2 0x2c043b2821f01f6))) (q (q (w 0xc140af81550286 0x191c03089630ed6 0x46408a40fb8b8a 0x1e40a189b8822b) (w 0x26f40108217022a 0x6c40328207092a 0xbcc4e382b10a72 0x63c31382f702ba)) (q (w 0x1844b1876b01f6 0x84c46c40218eca 0xbcc010825500ca 0x8607d806102ba) (w 0x841eb828711b5 0x8607d80610c4e 0x112c18d80e50039 0xbcc1448b0100ca)))) (q (q (q (w 0x3ec030815d0042 0x86447801d8c8e 0x18616889c711ed 0x7405b80970eca) (w 0x1a3c1ab86470042 0x1d9200ec02b064e 0x23143b340218bda 0x1c3b4875f07ba)) (q (w 0x17143a0802108da 0x39c1fb4021864e 0x1d8a03cc445000e 0x1d8401082d1036a) (w 0x8422583028043 0x39e0e987568043 0xc4c16e82290c61 0x3ee1888b73061e))) (q (q (w 0x63c01881cd1305 0x106020873a822b 0x1c9208cc8b90ec9 0x1d540a0800900be) (w 0x47c468812501ca 0xfc14c411f8276 0x47c05b821500ee 0xfe09d818f089e)) (q (w 0x3ac0c7803b0531 0x1de01f8369007e 0x1dc10a844f17e1 0x5143b2403f807e) (w 0x1a843be4077807e 0x1dfc3b081690eea 0x112c0d8845104aa 0x45c03b8009000e))))) (q (q (q (q (w 0x39407780eb017e 0x62a03bc0f30ec6 0x1dc11f41178416 0x3bc0728009022e) (w 0x1de01f813b01d6 0x47402f81390ec9 0x1dc01f813b0166 0xfe01f876480bf)) (q (w 0x1d8c3af835700c1 0x21e43b4844508a2 0x14ec09c80091462 0x25c05b80ad111e) (w 0x96402f8077031e 0x274a01fc077007e 0x964524805f8b86 0xfc02080f90232))) (q (q (w 0x1de01f873a80c3 0x1ac00d83df0101 0x73456b810303e6 0xc140c78031022a) (w 0xa640ff81b88063 0x1c018406b831e 0x1bc003806b17aa 0x11d403540318b2a)) (q (w 0x2f6401880fd087a 0x464030800700ee 0xc601f813b0082 0x1d5a01fc6190ba1) (w 0x8443b0404187da 0xd6221803480c3 0x1b9a035c30905a1 0x864168406f800e)))) (q (q (q (w 0x20606482d080ef 0x232056c18f0929 0xb8c326408d811e 0x2ce15d82aa811f) (w 0x1432064c20d05a1 0x164c55640e58afa 0x8c25883c50a4a 0x1b7433e8b1b0eae)) (q (w 0x1ffc5ed84e70d4e 0xb441f18b150d46 0x142c3ab4023865e 0x3e611d875681df) (w 0x1d5a081c17f0ead 0x141c3ab41158486 0x4762878756822f 0x1d5a08fc2450ead))) (q (q (w 0x19c3ab41398466 0x1a6034875680cf 0x1d5a0a0c1a90ead 0x6b43ab41438302) (w 0x57e0e8875682ab 0x6420bfc1bb0371 0x6ec0c641818376 0x11615d8044830f)) (q (w 0x62e3de8b0d0f69 0x2cc20c6c1550011 0x6462588a411192 0x1aa0cac0ef09c9) (w 0xcc5ce41a986ae 0x1c2c28c8b5b172e 0xe0a019c05b02e6 0x6b60e581c71562)))))) (q (q (q (q (q (w 0x15341d481fb02bd 0x8ba0dac52d0326 0x25f40c641b9951a 0x168a0c6c2670536) (w 0x58c20085610aba 0x14bc17d416382e6 0x1d4401087be8377 0x4e40f141cb800e)) (q (w 0x11b42cf413981f2 0xdec3888bd0839b 0x4220e8c69f1182 0x10f401c41098bea) (w 0x24bc54b80428073 0xb8c016404387de 0x93c137402d83de 0x3cc02141d38132))) (q (q (w 0xfcc38b80088087 0x21dc49741ef8ada 0x82e0778578840f 0x2dc14481ef0995) (w 0xfbc10341ef8aee 0xfbc0e08384840f 0x9540f741c1800e 0x85608b8916841b)) (q (w 0xb4210bc14103c5 0x2a210cc2e30496 0x2a6463867f06fa 0x13ba10fc1850361) (w 0xe8c338422f856e 0x8d608e88f88467 0x8de14a81f302bd 0x2aec1278b771119)))) (q (q (q (w 0x100428a84690b26 0x231c36888c11496 0xcdc31d86410c86 0x5cc45d8271066a) (w 0x8ee16883e30962 0x33c1af89a31761 0x14540bb84c28487 0x91615f851513be)) (q (w 0x57431381410159 0x5762d287b6815b 0x61a0d0c1a10809 0x61426a4027804e) (w 0x1e6c3a94187822e 0x8743d942478fae 0xa844d0424b8fd2 0x99e3f5856107d2))) (q (q (w 0xe42137c4790919 0xc43a1427b96e6 0x19c405942878296 0x15ac0b2422f845e) (w 0x59626a84cf0652 0xa363d2801d0e85 0x19c2155c0f300c9 0x73434b8a990742)) (q (w 0xb2e15d881108da 0x213a172c2b71515 0xaec07f42f78576 0x16c295826681ff) (w 0x168401e818284cf 0xf621c8231016e 0x60e0ec86e50b01 0xfbc21c80b71579))))) (q (q (q (q (w 0xbee07e873c83b3 0x1192184cb7b0ecd 0x2e4c33840fb81f6 0x97410b43118a4e) (w 0x85e14b829b03ca 0x27ea17dc0f305f5 0x5c48f411d823a 0x22c433180908637)) (q (w 0x37a048c5ff0c0a 0xb8c017830f1112 0xf2c2978af8863f 0x9c45df831a8643) (w 0x179a18dc8b1119e 0x1b1436f87211582 0xc7e18f88e6864b 0x2361cc84b70119))) (q (q (w 0x81c54b887f0686 0xfbc13b82630176 0xcee08b8572864f 0x21421a0c0ef1375) (w 0xd1210bc2d7042e 0x1b021a3c0410682 0x7d4495434995ae 0x124435641f582e6)) (q (w 0x7d43b386fd0eaa 0xb1419480970ed2 0x1c15d88cd0162 0xd1c231846d0ec2) (w 0x19943038338869b 0xdec19285fa8673 0x2afc49e81bf032e 0x2864f781730142)))) (q (q (q (w 0x1ac418388ab1065 0xacc4f780a10446 0x5cc0a580890572 0x198c19280fa8113) (w 0x2860a586050c0e 0x159457580270999 0x29cc19340278d0a 0x1c1f78437058a)) (q (w 0x162c0fb81e281f7 0x140c34282570aca 0x243407d87d30756 0x9dc10341978b6e) (w 0xb1453982eb04c6 0x1f5c3f383ef086e 0x26520cbc007032e 0x26ea0dfc44511de))) (q (q (w 0x1f5c3f381f78a06 0x65e1828197037e 0x118c07dc0fb0ec1 0x111442b41bf8ed6) (w 0xca404b81f484af 0x1f5c36380b1058a 0x118c0cb81bf04ae 0x65e015834d068e)) (q (w 0x16dc281851d004d 0x52c0508112804f 0x158428240a180b6 0x1cea0dfc1730856) (w 0x1d7c32a8bdd0142 0xfec1a285b7121a 0x2861a3802b032e 0x65e2e1843b0639)))))))) (q (q (q (q (q (q (q (w 0x2320fac4f70fbd 0x81c54b8343067e 0x29cc13182770176 0xfbc0588437058a) (w 0x1d92046c761000e 0xf6c5b340b1825e 0x170c3cb87670a12 0x1cec15d843d09a2)) (q (w 0x2c63b28bdd0162 0x2c421e80ef15cd 0x284231808d0eca 0x4ec2458afe8163) (w 0x1b1c1ec857d095a 0x65c28d83990ed6 0x111423180390b86 0xe605080b10eca))) (q (q (w 0x1f02046c4630119 0x82a050c7bb08da 0x7d43a640b18b8a 0x1bcc058824708da) (w 0x2341fd80a1055a 0x1f8a046c03910ae 0x42c2208437004e 0xe43ae804108c6)) (q (w 0x2843db4027811a 0x1ffc40880328143 0x27c04c842306f6 0x3341b986c50d76) (w 0x1d92019c3d10cea 0x23421b8027068a 0xd240a0829a804f 0x2c615f8290811b)))) (q (q (q (w 0x2ee495805b13f1 0x3361e588471731 0xce02a81490065 0x20443118b970359) (w 0x17fc30188b10ffe 0x1d744ee802680ab 0xe43ae40278072 0x1d72013c0270042)) (q (w 0xadc04140398042 0x16a442e80e08107 0xf3c13d40e18d76 0x225425185890406) (w 0x1b144a088cb061e 0x181c40688290cc6 0xb8c0a585fd0c0a 0xb8c0a588668217))) (q (q (w 0x21744b3854e825f 0x5cc02a41979162 0x6b615d89b880ab 0x193a0fac8d70731) (w 0x80e1778b5d1316 0x1aec1e78a8f1545 0x217424f83550da2 0x21ec19781770d36)) (q (w 0x37c0d0417785be 0x37e17189410642 0x1aec29880d70bf5 0xae415983210ab2) (w 0x904536849d0e56 0x35e0a2802f05d2 0x37c089804901c1 0x1aec310860710ba))))) (q (q (q (q (w 0x52c16184a30d8a 0xdbc3be404981ae 0x3861d3843e81bf 0xb8c15d80ff1591) (w 0x3860ab80e081ff 0x55e0a98879077d 0x6863f3883d0f79 0xe8435d8a750111)) (q (w 0x2260b181bf032e 0x75c26a822b14c9 0x77407c85210286 0x50e02087e881f3) (w 0x1d740b1c0ef0825 0x1f9427b87d4832f 0x77600381cb037f 0x1c2a103c4370605))) (q (q (w 0x7a43018b770c46 0x2afc08988530666 0x16c0b980bb05aa 0x1fe03f87668177) (w 0x2f7416f41e98de6 0x1d9c0b981e90e92 0x140c10381dd83ba 0x7a63798197004e)) (q (w 0x7a44a588c503b9 0x17143798197004e 0xac41d541dd8eba 0x1f54074831f0fd2) (w 0x30c2d340e9800e 0x42c0248a6d0642 0x52c3eb80a305c6 0x4bc15883ab0576)))) (q (q (q (w 0x50a024c14b01d2 0x30e00387d516f2 0x1e0456b80fd0119 0x1ecc3eb80d701f2) (w 0x1040d68503000e 0x7dc20c80490186 0x1043e640498296 0x7dc02487c316f2)) (q (w 0x104322876a8093 0x13440fb80490fa2 0x6b43b540498e76 0x3a60a5858c811b) (w 0x7dc024810b8c16 0x1f5c05180e88093 0x1d7a074c14b035a 0x13443b240498092))) (q (q (w 0x1f5a024c73b0092 0x5dc3f3412f835a 0x30c0978b790146 0x2de43e640c38296) (w 0x104061812f8f86 0x1f42061c0490682 0x1dac32280ef15d2 0x1cec06183410082)) (q (w 0x50e21b88568187 0x50c0a580270119 0x42c061408d83ba 0x42e0ee808d004e) (w 0x1f243e180a30111 0x1c2c8810b0f96 0x52c01380c30092 0x4ba044c1dd011a)))))) (q (q (q (q (q (w 0x774061808901d2 0x3ea044c08d004e 0x2361fd876508fe 0x1f843d8836f0efd) (w 0x3ee02f87ac81d3 0x295206fc0df0fbd 0x5bc5cb81d30646 0x37c0b984b10e16)) (q (w 0x1b3c57880e901f6 0x1c3c332842306f6 0xaec47480ff0e26 0x9c02d808d0ed6) (w 0x17c3e3408d800e 0x9c0618049011a 0x1fa044c08903ba 0x2243af80c30092))) (q (q (w 0x12639d81dd004e 0x1fe3ea8b790fd1 0xdd4044c6f30eb9 0x30e486876a811b) (w 0x42206fc50911f1 0x9b437781c30abe 0xc4c114832d11c6 0x1994303837b118e)) (q (w 0x23cc389870905ce 0x30c15d88e90afa 0x1c03f814b023a 0x1f42061c0df121a) (w 0x37c51580e98c8a 0x9c0ee80c30ed6 0x12639d8049121a 0x10e09181330085)))) (q (q (q (w 0xc22d8b03069d 0xfbc39f8461152e 0xe0798445000e 0x1f343eb80d70f01) (w 0x3bc2bb40c38fd2 0x1d6a079c44501af 0x215c021876b04f2 0x11140038aa10382)) (q (w 0x1fa2021c0ed0072 0x158417b40fb837a 0xaec2be817308aa 0x4263e587e90fca) (w 0xabc18481570e5d 0x1c4c38786650d9e 0x4243b582bb11d2 0x3b403c8445000e))) (q (q (w 0x10c58b88570ec2 0x10e01c80f3088a 0x80a085c0fb0f61 0x4765c18781028a) (w 0x4743b886fd0f65 0x2c5c001411d8216 0x125c00386d7023a 0xe02180f30072)) (q (w 0x1c3c3ba86cf0611 0xaec47486fd0212 0x1c0618b170ec2 0xc02180f30072) (w 0x170c070400384ae 0xc3b283b9088a 0xc0ca87648087 0x38602f87648187))))) (q (q (q (q (w 0x3ce01086330f75 0x29443ba8b7b0ef9 0x1b3c3b0802b162e 0x23a4384870f1052) (w 0x3cc12b876b0576 0x30c001804301c2 0xc22282508007 0x10e51587ba8007)) (q (w 0xe01380030091 0x108c087826916fd 0xc62013c05b0c0e 0x26141d683910b6a) (w 0x30e022810c8093 0x38649487f10ce9 0x19f4362849b04cd 0x181c4588811100e))) (q (q (w 0x3ce2ff85fd0c06 0x20fa084c37705a1 0x14d441483170696 0x2e5c52a411d8bfa) (w 0x14402281aa8247 0xe4402489970b6a 0x26e4066898508de 0x11615d814b0afa)) (q (w 0x112028c14b0185 0x16d42c640458e2a 0x30e1e7839b0722 0x30c5cf83390d55) (w 0x2614401890b018a 0x16c1a9835705a2 0x18542cc40c38296 0x8ca097c57d11d2)))) (q (q (q (w 0x2cc33181e7039e 0x17fc30288b10bbe 0x14ca099c2bb0226 0x11cc43685cd071e) (w 0x20a4482833d10b2 0x197c112816b0a2e 0x21441e0865b0cba 0x19bc35a8ab3074a)) (q (w 0x173c2da85d70dd6 0x4cc051809f0132 0x261456982e705ba 0x8ba099c57d0576) (w 0x9c41d1834b02e6 0x177c05988290162 0xaec2ff85fd1162 0xc6c42840b1821e))) (q (q (w 0x28c08982010bfe 0x24615d8090821f 0x265c00780110501 0xaec0878091021a) (w 0xe4434183e30146 0xc42007c64508e2 0x18ec35c85990936 0x19c03940118e12)) (q (w 0xd5c5d48a2080cf 0x17c2039c3d100b2 0x22a2048c34b0c96 0x1afa086c1db146a) (w 0x53402cc05907a2 0x8a40b982ca821f 0x263412f86bb040a 0xaec236808110ce))))))) (q (q (q (q (w 0x5cc0e8408185a2 0x16c23d414392b6 0x13e0b8804e828b 0x55e3a780210f79) (w 0x5be3a480210f6d 0x24220bbc2eb0ebd 0x169a0d5c46f079e 0x16c35f8715061a)) (q (w 0x1d1c01087b4835b 0x6f600187628043 0x106a03fc07f0fc1 0x1dfa0cfc41d033e) (w 0x86452187b101d6 0x3ae05f875107c6 0x15ca0e0c5ed0e79 0x136c2f941c381de))) (q (q (w 0x6f20e7c807062e 0x7463ad819705b2 0x70a022c3570089 0x2c0c641d3924a) (w 0x85c14b85d70ace 0x12405f80c50017 0x2544c2846f05ae 0x1c3f089b9014e)) (q (w 0x20a435740498576 0x9b40f1863b03ca 0xa6c124825d0282 0x76e40080bf052e) (w 0xc4c30481eb0371 0x24e433288110e3e 0x108407086ab0d46 0xb741ab857d0576)))) (q (q (q (w 0x7c0eb41b9814e 0x105409c81e30206 0x15b412e8141031a 0x2fc14b829b0ace) (w 0xb5c0ed80970372 0x1c54053846308de 0x15f415d80ef1372 0x7440e9804906ae)) (q (w 0x6f40cb81c30b86 0x7e0e185c30eca 0xdd400f84530aed 0x170c07781050006) (w 0x8d403f401f8386 0x4a2024c0070f96 0x199438f83131732 0x18f421086ab1272))) (q (q (w 0x14404f80990b7a 0x26e423780950afa 0x14605382dd0576 0x2fc06280cf0015) (w 0x74400f804900a2 0xb5c0e185b70b86 0x6f40cb81d3014e 0x65c0e98b790ec2)) (q (w 0x14bc1ad84248017 0x3a41f18469001e 0x2c3e382350fa2 0x16dc0cb801f0092) (w 0x74c0de81c30b86 0x170c0cb81050232 0xb8386 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16321605477540953080250372),(1,1761333),(2,127008962437172),(3,231),(5,3557097497),(6,3800484175735572308009),(7,20771013066430898551799489681451909145),(8,68457777386210312163978025607669071913),(9,948327658930465328926311505944),(10,436896998315532343),(12,626469296407852848643887472782),(14,12953264180),(16,109955995140120),(17,3800484190580992712726),(19,1072078139168088779208926634006),(21,102),(22,3800484172986658922521),(23,436884902009806879),(24,100609676443681),(25,309515538777287480323703250961),(26,968387732828315801),(27,13422362688),(28,1253440),(30,9482765982804229693492),(31,14648255073428378271748),(32,2072616),(33,110513804279872),(34,2535556245424212779252129061928985),(39,2213848002167532888069),(40,20771276762515151050739953127903141910),(42,695760084736777234060308250632),(43,4612100396326712680468),(44,31133418915280303409070097),(46,126035128835760413234200628),(47,1843413),(48,81922609545268),(49,563003285440045087),(50,104465886789684),(51,304928561464141742246837941904545961615400),(52,110511187370024),(53,436896998315573313),(54,16979255381),(55,999917329072111816),(56,4612068860133533720601),(57,31133418915280304348667921),(58,37782916814576383022219300),(59,436896998315261972),(60,118210923012243),(61,463918594737496089),(62,60453006059492884219437081),(63,623991301299555663949041410073),(64,29319661241965288960106528),(65,1783494176009527342),(66,15570903064),(68,589888),(69,90169886793780),(70,1646656),(71,29319661151890547767713814),(72,562980193548230697),(73,15571001368),(74,563003285842657312),(80,9298167936027263213632),(83,4612122903329531928601),(84,39191117924976630326836409297155436119866828963844),(85,14610276219423587639365),(86,869298644212678696),(87,65289853396412079113707665),(88,309504656821453339592176599048),(89,15385147566805177770004),(90,7969952790684990742580),(91,117108257234996),(92,117107988668468),(93,255046176163196954099862151188),(96,119996218156261733401092121),(97,2515273835820561108828181810716697),(99,1153027618150424628),(100,436896998315434016),(102,4501469478078365900832),(105,37782141979272092034965535),(107,1769512),(111,1745097),(112,436889297707253777),(113,3579082728200118861844),(114,14094753692918695297071),(115,1044926384022028328),(117,38218367832182323388080025717065555992),(119,1908776),(120,1531277205459083332),(121,46691668955234129499097283778358616089),(122,864759853770792985),(124,70126184071363274850279464),(125,76170812597398444211347497),(127,4612100385330925314089),(128,9298113876332685008950),(132,3579060210200169848857),(133,76170812957706756037189673),(134,255046175609803645685705547798),(135,31133418915280305019756561),(138,12953460776),(139,15638241320),(140,123155503390753),(141,103366039601204),(142,5699666614467128208093046320136214),(143,11879456808),(145,51177813393951385548995943207044005892),(147,563010433071095840),(150,154485746229270),(151,114852564981803246873591868),(152,1764750396223856674044359120928772),(153,20771134760884893204662261972518248456),(154,37782990538505032326094884),(155,90170222338100),(158,14363033724),(159,6715078761425551040537),(160,100617059360808),(161,2535551292152824616773243321622569),(162,24181209932201861140652052),(163,711647910324084761),(170,100616522227752),(171,125351036977176),(172,9445602264933461123217),(174,1139534415010627648),(175,1044931881714614312),(176,17181122644),(177,1581096),(178,6896603643066257636832965005320244),(182,309514328670750137589407219717),(183,116553870213144),(187,15369674824),(188,3726625148993387438100),(189,9445746394417000456352),(190,37782658519637951504785468),(191,1035923583015108649),(192,1026915284114505769),(193,940872212478506147679471886389),(194,125905154768936),(195,1062975419294580776),(196,1044961020786090036),(197,864775247806136384),(199,12282388532),(200,31133566489239492302782500),(202,15100747816),(204,1134993974026051637),(207,6936839126394126159183736238915588),(208,1026939470618591296),(209,886453927976544622506294968326),(210,436896998315597879),(211,103366375276596),(212,3800466176182483230785),(213,37782510878124769542406152),(214,3122274486093525763934221903820694256101883929),(215,824246153050751028),(216,100616321007668),(217,7969952822025031721012),(218,633901471001066590067103170599),(219,4612122918173140246560),(221,1612345298226110534),(222,704565),(223,569521334664871854867128590361),(224,1153045210268418072),(225,2097192),(226,3800484172986658979881),(228,185271601971244),(229,6845628440),(230,114852565035850290759737397),(231,15237474523478155796502),(233,1015848),(234,968391031027605556),(235,1044931881580167208),(236,968391031631585332),(239,97868145918004),(240,1153060607593242676),(246,9298023809293376192564),(247,65289853472985916759900212),(248,139100905914420),(249,12819341489),(250,7969961827025800126614),(251,15369691349),(252,864791743836618804),(254,7707625171273715408989293098991662),(255,100617059221556),(260,103366375145524),(262,69218973125754046853095476),(263,8412688192242478899252),(264,117107988676660),(265,104465886666804),(266,125908376821800),(270,3800421132487614603289),(271,1031424929914322984),(274,37783433323410446352719904),(275,1032512118910716586802417246261),(278,10920801290145732263953),(280,990910129816936500),(282,14295834664),(283,70124671231164953828556840),(284,12483698833),(285,255046176679849913798575333396),(286,1153060607593127988),(287,7969714099905276977204),(289,31133049957863237821300743),(290,4612235513113841410093),(293,623991299749632836744430034969),(297,10920936384940078211079),(298,1031424930250530868),(300,100615381483572),(301,1031427681042202664),(304,15369699368),(306,1153060607593136180),(309,84631559597455950127243272),(311,633893310419688775145080750239),(313,1139531664957300788),(314,1044961021926613044),(321,100616455241780),(322,22064409012137605818687510),(323,5608247083309310836769),(324,959367336950964276),(325,70126147123832480853164084),(326,819690320177823768),(327,14227914836),(329,1013430876934242449),(335,1761481),(336,11363433067675876794373),(337,1139537163924963430),(338,19042574141505591390339090),(340,1842040971433844782),(341,968378385771470900),(352,255046176679795866753950859272),(356,108202661339699891323461673),(358,37783027504065619404734508),(360,8322211925),(361,10920963413135516311560),(365,8782538393676266190182704407060498),(368,15101239497),(370,1711436584052023349),(373,15369674953),(376,19345137664825822487609374),(377,106115691372716),(378,106115691282591),(379,37783433282878050243330084),(381,968374535332282392),(384,13209409044479287631951),(385,1769665),(402,1945611670383091744),(413,17181745192),(418,138552692973661),(420,824254400864444566),(421,25636610095),(432,3984960646211910934569),(441,29319402933491865948987414),(445,3547445),(447,1711498158918287452),(453,1153045214430568608),(456,224306412503116),(463,1711436586065436741),(472,1825610005946361813637236334411782),(478,391859901187940377),(481,3209972179399069605907),(494,3800484193329906098249),(516,14362312789),(521,1900737),(529,3547433),(555,3800421132488285806633),(559,57430728741723228793921609),(572,77379554476576516424859807),(574,15369773272),(577,138553499295951),(578,529896369865665727575628357657),(585,562985691576000537),(589,14021110831815758454861),(594,1139516820878950452),(601,31133566511758590756855849),(616,15369773271),(617,8486511133005321936967),(628,12544240881519320178708),(629,31133566345106709893292054),(630,255041945365640239257001074710),(634,255041945365640247503338283028),(637,105561505374261),(657,5838921759),(689,1927607717301207090),(711,15237402456538739040278),(714,16980386006),(726,1787976884513071108),(727,563003285909807135),(729,15053106167432971141196),(732,16980386005),(734,31133160660864922755940356),(742,99135717629532080812924953),(744,218254266122244),(745,17181515929),(746,1787975784867209222),(747,222652312633348),(748,3318039),(749,224851335888900),(753,3800421132487614603286),(757,12101519016052702519301),(758,17181712537),(762,1612345298024325127),(764,562985690703667232),(768,3449113),(771,3547417),(772,14020088513050138124341),(775,1540287703248216071),(780,188022327025683),(790,217707194990636),(791,222105241501740),(793,1843353),(795,14499703845221684691022),(799,4612100396326377136148),(808,37783433354950489835978772),(810,17181630617),(811,1139533865390080096),(818,3547457),(824,4021840609816753848364),(825,17181614281),(829,2105408),(830,3481929),(833,222657145061452),(835,217709342736460),(837,1878068121400131634),(840,14610186140833836236816),(841,139101174423712),(844,1032507282617142320124358205481),(852,549499633517871174),(859,14228095063),(863,31133418915284153847250952),(868,6715078761425551237161),(870,4612122914324513988633),(875,16980287641),(877,3449191),(878,3481959),(882,4021840617514677665836),(886,3579082729299630096406),(887,762589200042650530363560067078),(889,1581128),(890,1153027619761160244),(891,104465886683271),(893,15101239489),(894,563003284097769503),(895,154487222870038),(902,15369576472),(906,4612122917624860950560),(907,7969817696441138839687),(916,140753059356768),(951,10330568516987066195975),(972,1824004580007124998),(981,8412152194057900466201),(1013,1540287703248683081),(1019,25636610110),(1021,188022327517206),(1025,3210048738393241862152),(1027,3383639),(1029,3800421132488486862856),(1032,3416445),(1033,4612235510913945960508),(1035,4612235513113774497824),(1039,126035128835757662777286697),(1040,188022327238678),(1042,1531274456680013844),(1044,3383679),(1045,210562315886662),(1051,119302649348120),(1052,119303454654488),(1058,563003285909782560),(1061,1153060609606516909),(1064,222105711403052),(1070,3416405),(1074,3514721),(1078,25636610158),(1079,3210116292387652419604),(1084,972864940955279495),(1089,210015110045751),(1091,4501500985682430394400),(1099,3210116308882340233238),(1101,8153897777577735749654),(1105,8486403041664986177577),(1116,83569393803297),(1122,1876161),(1123,3383655),(1126,122060556394709),(1129,1860043276791914534),(1130,12101501001654058950673),(1135,1715904446934171668),(1140,208915598639164),(1142,15637200996),(1144,1855518784765788192),(1146,16980312265),(1150,2097381),(1151,3449175),(1152,27204041026120535947534340),(1159,4611978786491718746134),(1160,16980287689),(1162,3449129),(1163,15571001497),(1165,131403921899695),(1179,3121495),(1180,3514711),(1186,188022327517254),(1188,4612235510914415558688),(1191,3210102794234831880214),(1193,31133418915280303409061913),(1194,15571017881),(1195,12101424440460527869977),(1196,9445602261083425595537),(1199,3121493),(1205,2072805),(1206,562997786338320406),(1210,562997786338320409),(1213,105559626096665),(1220,11806353092075787198481),(1227,1842020078028251140),(1228,1265558230038773780),(1229,20737663086),(1242,15570903193),(1244,563003285909766176),(1245,15571017941),(1247,108312969494662),(1249,10330505466592283009046),(1252,4058747620859629322262),(1255,17181712599),(1256,15200788170675012681736),(1259,1544791303614152742),(1261,963857191877664901),(1275,563010433473765449),(1279,15369691337),(1280,9445746397715736682656),(1281,25637150845),(1286,1153027620096696465),(1289,106115691372721),(1301,1843401),(1316,116558434312327),(1320,210015110045727),(1325,4612122917624860639254),(1329,8412584580857035210768),(1346,3137817),(1353,2361444477154332344336),(1357,10330559509787811454981),(1365,115455736538452910642937900),(1372,10920927381589449711621),(1378,68916741670855888258367620),(1382,208919893876828),(1385,549474892828344352),(1387,105015642783903),(1399,1585320401322631193),(1402,2695489),(1407,88520954478622),(1408,17181614233),(1409,1008928926910234782),(1412,972885831676248197),(1414,15369576601),(1419,15369691289),(1423,140753059455189),(1426,14020088513049064284205),(1429,3800484190580187119638),(1439,140752858128585),(1440,9445746396616225054880),(1445,15385147574503101579341),(1446,3209981195393813356548),(1460,10957829906074121445417),(1462,1441187618107940889),(1466,1860043276791914558),(1469,107598198429891477224464425),(1473,4612149924926826389545),(1476,10921215625709966663705),(1478,562997786539647001),(1481,11363649245956354228265),(1484,210014909030479),(1487,1540287703517159497),(1492,15237474523479364001833),(1507,11363487112520941248532),(1509,1783494178157273166),(1510,1711436585126035507),(1519,88520953937936),(1526,15827743312241110491157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0de813f0ed1 0xdfc2a8401f8016 0x19f44ab83c90932 0x12635186a71022) (w 0x255c074c4990b35 0x19041bd867d0e26 0x18ec150410384da 0x20c17885d116ea)) (q (w 0x40e08182b7057e 0x13ac3db82eb0f79 0x1efc3d280d10212 0x1c00f86f30f6a) (w 0xe62084c00b037a 0x5ec23c826f1402 0xf345e54129888e 0x217433e882512ae))) (q (q (w 0x5443f586a30d4e 0x1bcc02187b48273 0x30a021c109003e 0x19cc1514045808a) (w 0xc08587cb0b6e 0xb9c55540c3800e 0x9143908325012a 0xaec2be80a7102e)) (q (w 0x12c43b583c305b6 0x19cc3d785b702e6 0x2043d387a905d6 0x30c0de814b00f6) (w 0x1ee0058043003e 0x16dc2dc86730f8d 0x195c51587c28213 0x426168876b0212)))) (q (q (q (w 0x1f1c01682eb0fbd 0x1ec061805f0f5a 0xb60058043003e 0x1c63d680710fa1) (w 0x28ac3d383bd0f85 0x1ec084802d00e2 0x6f40018043003e 0xbcc18a884a803f)) (q (w 0x64c14c829b0ace 0x16405f8a630582 0x2314349813b1006 0x254c1ab805b003e) (w 0x1d742db81bd0016 0x3340d6402d8056 0x1e042be803300aa 0x200c05f829b05f2))) (q (q (w 0xb040c9835712a6 0x25643aa403380b6 0xcc09d81490e4a 0x7c2e288c50ece) (w 0xce0de800b12a6 0x8844ab802701d1 0x1a9c02488110cfa 0x9e21086ab0d46)) (q (w 0xa7420d819313ad 0x10e124855f0ac2 0x31429889530205 0x14bc0d68107019e) (w 0xd5c2be80f313ee 0xbf411c804880ab 0x1542b080430836 0x14b413e8027017e))))) (q (q (q (q (w 0x3cc4fb852f035a 0x48a013c3570afa 0x12c4160824506f6 0x10e04c86ab02e6) (w 0x524396867b004d 0x27dc079852f035a 0xcc3b987c10afa 0x2c00f8953005a)) (q (w 0x7e01581bd06ae 0x1d7400f86fb0ec9 0xb60a58044804f 0x1d9c2db85030e51) (w 0x2c0158027005a 0x6ec0554033837a 0x1b7c2e885cd173e 0x67404f86810d56))) (q (q (w 0xb0405d83c305b6 0x2c02d803302e6 0x9c01581bd06ae 0x4a414981468067) (w 0x4ec3b2844708fe 0x9c01685b70066 0xce0de800b0056 0x116016805b0265)) (q (w 0x1fdc16982dd0ce1 0x1c7c304839f01ca 0x24e433284231022 0x202c21086ab0d46) (w 0x1262be82bb06ae 0x1fac097856111bd 0x1bba02ac2bb173e 0x2cc38f82d301ca)))) (q (q (q (w 0x24e4332842306f6 0x1c615d86ab0d46 0x1584297899b04d9 0x41c03887eb00aa) (w 0xaec016805b019e 0x12404f804280ab 0x11402a80b10842 0xfec019876b0afa)) (q (w 0xac013835700b6 0x224013c1bd0016 0x10e488875e8067 0xe440b5852f0269) (w 0x265c2eb862f0b7a 0x33c17382dd08de 0x26e404a804f018a 0x52c15d8051014e))) (q (q (w 0x10e0138042808b 0xac00580450ed6 0x11601981bd004e 0x2c7a028c15b0251) (w 0xbac28187c70b86 0x1f2417087de80ab 0x183c2eb405580aa 0x2b4c16d88510d56)) (q (w 0x15f415d804f0786 0x1dd42e18128809f 0x2ae42eb407b8f8e 0x18643fb830b10a2) (w 0x187c351871904a6 0x4ec03d84490d32 0x6f415d8493009e 0x2c019824502e6)))))) (q (q (q (q (q (w 0xac01380550962 0x114021876b0afa 0x6fc46287be804f 0x1fa019c00b000e) (w 0xc00f802d0546 0x9c00581bd000e 0xafc0e4401f892e 0x1b341ce83d3056e)) (q (w 0x38c0a485310a5e 0x11b4242857d0ca2 0xb441f180a30192 0x1c00187bf0f6e) (w 0x7c37981bd004e 0x52c0408760803f 0x9c0de800b003e 0x1b40ae8656803f))) (q (q (w 0x2e7c1808390805b 0x44c2fe8807118e 0x10e1ab805b028a 0x184c06583570271) (w 0xcc42ed80430ba2 0x13b406283e30486 0x1d8405184f50656 0xb43b5800b0066)) (q (w 0x9c00181bd003e 0x1ef427d823a8067 0x1eec05185c3167e 0x1bcc3da87bf0f6e) (w 0x1dac00580070066 0xc0de801f005a 0x9c3b0402d804e 0xb4403887ea804f)))) (q (q (q (w 0x28c015824307c6 0x6f402d802707c6 0x1aa2005c02d0016 0xe2a019c52f06b6) (w 0x1d7c09d87650b86 0x118c005801f001e 0x28c15d863f08d2 0x15f4016802b0066)) (q (w 0x6f401383e305a2 0x2c07780928017 0x2c39d400f8ec2 0x2aaa013c039003f) (w 0x144c31d84671052 0xaec03a8b9305ee 0x1a8a016c1730afa 0x93420d82cd103e))) (q (q (w 0x12c4122802d0ac2 0x15f415d80030ec6 0x2f1a01cc52f0a62 0x1b942e88011010e) (w 0x126c23386870306 0x204435c859b0b32 0x1aac351880706f6 0x124210804b00a6)) (q (w 0x14bc298857d0576 0x1d8c1ab89f70072 0x18dc17b40438006 0x406e81710bee) (w 0x4424d81828003 0x67446987090d72 0x2e7c20d83eb0002 0x14c42be82bb08ae))))) (q (q (q (q (w 0xd5c4fb80390a5e 0x10c001800b0ec6 0x1c7c16e87f68003 0x440389390022) (w 0x27dc298857d0576 0x1d8a000c0030ec6 0x2ba008c0030d92 0x2c042db873902a6)) (q (w 0x1d8c087844b0022 0x119c1d840118006 0x1ae4474849b0bea 0x1a9c40388110dba) (w 0x93c297841b0d46 0x44fb855f0ac2 0x4415d857d0086 0x3c015835708ae))) (q (q (w 0xc0058763004e 0x582000c01f0256 0x7c0cc800f8b6e 0x601387610002) (w 0x245c008c2350e8d 0x1d84005800101de 0x1d1c47a87528087 0x20dc00780458016)) (q (w 0x245a007c00b0002 0x3c3e680498a12 0x2c0008837008a 0x1d445c18744801f) (w 0x16b2022c00b000e 0x20c549810d009a 0xd840f581c7056e 0x2da4048800d02e6)))) (q (q (q (w 0x72c0c5819b038a 0x114001800b0ec6 0x1c07d400d8de6 0x362c8800d1706) (w 0x1bcc01080490e89 0x1c02487ca808b 0x140c28487c88093 0x374410404b922e)) (q (w 0xb41af85d9049e 0x1fdc5cc803910a2 0x15f412280e510da 0x2c3b182bb0dfa) (w 0x1a8c38c84b10006 0x12402586990cba 0x3402282bb003e 0x2c0008837001e))) (q (q (w 0x1cea000c7610086 0x2c006c765032a 0x1d942ca876a801f 0x2c043a2402d8006) (w 0x1c8c028873c8073 0x187c38c822d14a2 0x140c3a781730d32 0xe415d84470ae2)) (q (w 0x58400585c30df6 0x1d9400785c3005a 0x19cc3a3400f8002 0x1d942e1800f02c2) (w 0x63b0800b0002 0x400181a50ec5 0x165c1a58670801f 0x2d2c38f82e5164a))))))) (q (q (q (q (q (q (w 0x15f435189391022 0xb4423683e3128a 0xf7400080030ec6 0xb4423681cb06ae) (w 0x4001800b0ec6 0x2b5c08f8066805b 0x5343bf87370692 0x32437e80eb0276)) (q (w 0x416883fb01f2 0x125c1ba80030ec6 0x3c3d8802d01de 0xe600580070ea2) (w 0x1c01c817d0fc9 0xb415d846d07c6 0xc3b1800105a2 0xc3b1802d0352))) (q (q (w 0x4c43fd40398002 0x89c351806b0dfa 0x3c00388ed0fca 0x2741f182bb0286) (w 0xb442368057014a 0xb4001800b0ec6 0xb40d480010072 0x3e00187630002)) (q (w 0x1d12006c00b001a 0x1d942e185ed118a 0x2a2016c00b001e 0x64436586d3033a) (w 0x2dec258809d014a 0x12cc0bc832f02e6 0xb440e5802d02ae 0x2c00687630002)))) (q (q (q (w 0x34c57f400d8006 0xb6001876305a2 0xe6424380d30381 0x12a42568b4107b2) (w 0x4168800d005a 0x113c2e184630ec6 0x2c0078765003e 0x201c3f5400f8006)) (q (w 0xaec1f188e90e12 0x1d8c00082d1001a 0x36007802b0006 0x144c078895f0399) (w 0x1f92007c2d1066a 0x3400387cb161a 0x1a8c0cf402d803e 0x1f241138015005e))) (q (q (w 0x3bc15d800d07c6 0x15c052809d005a 0x2c3b182d108da 0x32201cc0010006) (w 0x114403481250276 0x15c04b801f0072 0xc3b182d108da 0x24dc0cf40398002)) (q (w 0xaec1f1802f11d2 0x11b402b80a5013a 0xc005876305a2 0xe407f802d0002) (w 0xc3b182d108da 0x2e3b280270002 0x15c0a685d50d21 0xcc064835f1026))))) (q (q (q (q (w 0x341f1857d00d6 0x3c16882bb08da 0x40058765004e 0x601580030ec6) (w 0x170c2e9800d0ebd 0x562000c01f0002 0x283416382cf05ea 0x2e23785b28007)) (q (w 0x110c076803503e9 0x401e8654801b 0x112c586820c801f 0x22c004401f8002) (w 0x57c0eb803b0422 0x61408b811504ea 0x8dc0aa8210804f 0x6140c7825b043e))) (q (q (w 0xd2420681888057 0xbe03e87ca805b 0x1daa019c12d1385 0x7439d403592d6) (w 0x163c478401d8002 0xee10e87688073 0x57c07381f30ded 0x4013403d82aa)) (q (w 0x10e0fb8762804f 0x462022c2150e75 0x134c01c4049842a 0x344171808f005e) (w 0xac411a8043000e 0xa2c2238049008a 0x408b8261030a 0x1c45140398eb6)))) (q (q (q (w 0xbac01c8043008b 0x5b442840398eb6 0xe444cb82a915a6 0x6ac40185310d06) (w 0x52c4fb80cd0e2a 0x1262be835700b6 0x12e10a80270e89 0x14c0e380170701)) (q (w 0x127200bc6770c3a 0x176c309800b029e 0x14bc35c80170b5a 0xd5c4fb80731752) (w 0x36406a80db0336 0xbac010804b0bc6 0xe40e58043006a 0xe4013875c8017))) (q (q (w 0x1dfc0638736802f 0x1efc2e2852301c2 0xbac00b8037043a 0x2c0688039000e) (w 0x11f2005c0010086 0x2c00bc765088e 0x7c39d400b8eb6 0x4015401f8016)) (q (w 0x1d8c0248176804f 0x140c4dd8027003e 0x472015c0350016 0x296c4e18373079e) (w 0x7e4016877e8073 0xe405f80cb03fe 0x7c3b1802b0f96 0xbac00380350062)))))) (q (q (q (q (q (w 0x9c2bb89bb118a 0x1d74000800b0a06 0x1d84005c017118a 0x20441bf8164802f) (w 0x6da00fc00110ba 0x15240eb40278296 0x69400a80208057 0x1d8c3868017005b)) (q (w 0x1e9a01cc50312aa 0xe414687b10352 0x1c4aa8763002e 0x1cec00085030e1a) (w 0x9e23680268073 0x2f32021c75d002e 0x253c176870903fa 0x3442be8975039e))) (q (q (w 0xa942b1404b8002 0x2fb415e84d905ce 0x1ac42281270136 0x52c2be80771372) (w 0xd2026c00107c6 0xe428184130086 0x31c3c040398eb6 0x11f2021c0010e72)) (q (w 0x408d404f889e 0x14e00080b880a3 0x69a02ac001031d 0x403240578002) (w 0x19e00081ae80cb 0x6ca034c0010361 0x40ea406b8002 0x1c600086f480db)))) (q (q (q (w 0x7b2039c00103bd 0x40f840758002 0x1f600081fe80f7 0x82203fc0010949) (w 0x410740818002 0x21e00087aa8107 0x8c2044c0010425 0x411e408b8002)) (q (w 0x2460008b4c811f 0x952049c001047d 0x412c40958002 0x26e00081e08133) (w 0x9aa04ec00104c9 0x40fc409f8002 0x29600082108147 0xa0a002c0010009))) (q (q (w 0x405a40a78002 0x2ae00082888153 0x9ca030c00100c1 0x402e40af8002) (w 0x2c600080b680bb 0xc2059c0010309 0x40f740318002 0x2de0008136816b)) (q (w 0x87a05cc00104b5 0x40c340bb8002 0x2b600080ac8187 0xa32063c001050d) (w 0x40ec40c98002 0x600082aa81a7 0x13c01cc0390ec9 0x2b3400f404f8e76))))) (q (q (q (q (w 0xe200fc57d1022 0x2c09e40d589a2 0x36e068889681b3 0xe406ec5c30675) (w 0x66c068890e8073 0x38e171828f0f9e 0xb8c3b1819b01b5 0x2c07180070ed2)) (q (w 0xe402780d501b2 0xe4462875c8073 0x2dc00440398eb6 0x1cec01c80b3012a) (w 0x2e40598117007a 0xf4030404f8072 0x2e405d80b3022e 0xac061403d8072))) (q (q (w 0x3dc05e80250036 0x3e40f182a700ca 0x8dc0a0857313fe 0x1402a800b022e) (w 0x41405d80b90166 0x1d8a00dc039009e 0xc405d809700ee 0x1d9400d803d0072)) (q (w 0x2b43ae401b81ba 0x6e00d80390172 0x18b43fb8a850181 0x2c5c031874c804b) (w 0xae4b5876b002e 0x5fc58b800b1491 0xbec05180a700fa 0xc1400d80050056)))) (q (q (q (w 0xc4012402b8072 0x88c01a802b002e 0x9600d80390452 0xba401282b515a5) (w 0xe401a80310afa 0x14bc2be8886804b 0xf62368bcb0fc2 0x2bbc00f8b890f8d)) (q (w 0xf400d89ff002e 0x245430088650182 0x2db432e865f0cc6 0x14281802505d2) (w 0xac00b80390062 0x5fa00fc0350036 0x19c053807d1492 0x6c002800b01fa))) (q (q (w 0x41400f87550072 0x142002c4d10056 0x1d8a005c0970562 0x2c4a44005800a) (w 0xe402a807708da 0x170c3b282d10afa 0x5c01c803111fa 0x16462875d000a)) (q (w 0x3b4584800d1589 0x2c403680d30872 0x1d9a005c00507de 0x2bd446a400d800a) (w 0x21c39d40179312 0x25c05f80988037 0x1f4c01387e6803f 0x6da012c0050f7a)))))))) (q (q (q (q (q (q (w 0x25543b5875d1172 0x9e07789bb068a 0x1d7c35d832f00b9 0xae006849d0ec2) (w 0x1d742208345018e 0x25542bb80270ed6 0x1d943b180ef1376 0x120c03740278082)) (q (w 0x58c0134035919a 0x1d7c28489ba804f 0x22c2418b028073 0x9c01a801b0016) (w 0x3c00d400b800a 0xdd4013800b000a 0xa7c3af400b8072 0x21e40498008801f))) (q (q (w 0x5c3aa872517be 0x1d843b3832f0b5e 0xb5c4224009800a 0x1dac3ad80310002) (w 0xd1403c84450012 0xdd432a85b70ed6 0x1400d40018eba 0x2c013800f0002)) (q (w 0x140138087003a 0x1d42000c7630eca 0x35c225874f0026 0x1400380011106) (w 0x2448b87448013 0x407a81d301de 0x543b0400983a6 0x1edc4da802c8017)))) (q (q (q (w 0x3bc000800b0e8a 0x25b413f804a801f 0xf8c3fd86a30d16 0x1efc3db80a10962) (w 0x40688b8d004a 0x24007857d0b22 0x280a004c1d3000e 0x1542bb845f0026)) (q (w 0x1d3c3a887430022 0x3bc48b8005000e 0xa436d81a2801f 0x1fdc052861b0e36) (w 0x1c5416b80750d06 0xd5c22f80cd0962 0x3440b875f0ed2 0x52c11a875b00aa))) (q (q (w 0x3c2be8591000e 0x10845cf89008023 0x1ae447f849b0bd6 0x2dd438d87090cee) (w 0x27dc16b852f0fee 0x8d43da835708be 0x1ef43d287bf00aa 0x1c000800f0022)) (q (w 0x240e980050afa 0x1ec41ee87a6801f 0xaa008c0050f5e 0x1c04280110062) (w 0x82009c76108da 0x72c2bb83dd08a2 0x11b400987bd0e8a 0x13200ac0050ec2))))) (q (q (q (q (w 0x16443d487b10202 0x1dc00f86ec802f 0x1d8400dc3e308da 0x1c00bc14b002e) (w 0x7e00080ef002a 0x1e943db897b0035 0x40778015003e 0x260e98009001e)) (q (w 0x4841f080bf1135 0x1d1a007c41700d6 0x642a840158dae 0x8e448d821b02ce) (w 0x23c04d809d15ae 0x127425084630792 0x117c16b8b750d72 0x1d0c063872300aa))) (q (q (w 0x1d442db8457021e 0x244400a86d70e9e 0x1c00480010ed6 0xcc0174015800a) (w 0x52c000827d01a2 0xb5c5ba85fc8033 0x16c3aa845f013e 0x1ecc3e6895300aa)) (q (w 0x52c00387e70fd2 0xa143af401f800a 0x276c17f82950326 0x5a405f818100f6) (w 0x1a404c807300a2 0x1540a581050832 0xac402b4021800a 0xb5c2bd818115a6)))) (q (q (q (w 0x102c044856f011e 0x15d402980a5080e 0x16dc3ad80550042 0x140a58007096e) (w 0x5406f8019003e 0x1d7400380090002 0x660228000802b 0x2d44df80a9001d)) (q (w 0x15401880ab0e2e 0x112c05880830eb6 0x37c00c873b000a 0x1da2007c0090002) (w 0x3c06f875f0092 0x5400380090002 0x142400940098eba 0x400486b70016))) (q (q (w 0x45c680168017 0xc400d400f800e 0x1d84236802d0022 0x435b800f0016) (w 0x263ae8009000e 0x16ec3bf80030e6d 0x92c10e852301c2 0x9f4379800702c6)) (q (w 0x2722001c01d01a2 0xc000400b836a 0x2c59540038012 0x1da400283570962) (w 0x171408a80ef001a 0x1c01d8591000e 0xc00e80d10de6 0x1fa001c0010012)))))) (q (q (q (q (w 0x1ebc005c0af0816 0x1418287e70342 0x20406589d0800b 0xb5c18a804316ea) (w 0x16c3f4845f00b2 0x1c4005813b00aa 0x1714003875b0606 0x743798163000a)) (q (w 0x2420c84090ec2 0x1542002c0030002 0xbcc1e4805703f6 0x1afc2968a13062a) (w 0x4ec02a89f708be 0x1d6c3b485c500e2 0x740b1800d00b6 0xc00280070de6))) (q (q (w 0x63b280010012 0x20a405f8a0300c9 0x42e189ce8007 0x1dbc01f40058ec6) (w 0x181c47f862d1536 0x2b4c390871b056a 0xb442be85f90fee 0x2e37f81108013)) (q (w 0x175c19b89991535 0xf8c06780c50f32 0x21bc0238798801f 0x894428800f0016) (w 0x3400282d10afa 0xb4441587f68017 0x42e181c2801f 0x4e51580008023)))) (q (q (q (w 0x200ac71d1105 0x1b7400a401780be 0x34002828f0592 0x3c1ab8768802b) (w 0x141718015000e 0x1d6c00880130ebe 0x400b85950ed6 0x13a2007c0050832)) (q (w 0x1b640ba885d0122 0x1d7c16480230322 0x66c00b816f1456 0x400781cb0192) (w 0x4e0088005001a 0xea00ac00f0119 0x5401b875b000e 0x3c0098011000a))) (q (q (w 0x1a5404b84e8801f 0x8c05f80030146 0x424b87511072 0xb441828007001a) (w 0xc33b4013800a 0x1416880230b9a 0x22001c00d065e 0xc411280130016)) (q (w 0x15d43198011001a 0x1d84168857d0b86 0x14007800100be 0x1cec0018768800b) (w 0x17c3b08005006e 0x4400786331456 0x1000e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h92 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u120 := (R (R (R Z3957 u14 14) u56 56) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2676426 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1129,(R (R Z2140 u44 44) u58 58),Z3434⟩,⟨Z405,Z1353,Z2372,Z3660⟩,⟨Z559,(R Z1603 u127 127),Z2683,Z3854⟩,⟨Z922,(R (R Z1842 u44 44) u52 52),(R u57 Z3112 57),Z3979⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3510⟩,⟨Z474,(R u21 Z1449 21),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3716⟩,⟨(R Z615 u92 92),(R Z1655 u92 92),(R u120 Z2792 120),Z3886⟩,⟨Z956,(R u37 Z1911 37),Z3200,Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),(R u124 Z2257 124),Z3568⟩,⟨Z513,(R Z1521 u14 14),(R (R Z2562 u52 52) u58 58),Z3762⟩,⟨Z785,Z1751,(R u120 Z2893 120),Z3923⟩,⟨Z995,(R u101 Z1986 101),Z3306,Z4077⟩⟩,⟨⟨Z181,(R Z1282 u81 81),(R u101 Z2320 101),Z3617⟩,⟨Z538,Z1559,(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨Z822,(R Z1791 u33 33),(R u57 Z2928 57),(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),Z2064,Z3333,Z4134⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1140 21),Z2154,Z3446⟩,⟨(R u1 Z421 1),(R (R Z1364 u28 28) u59 59),Z2413,Z3666⟩,⟨(R Z586 u28 28),Z1609,(R u124 (R u120 Z2690 120) 124),Z3873⟩,⟨Z927,Z1865,(R u121 Z3137 121),Z4022⟩⟩,⟨⟨Z88,Z1193,Z2205,Z3517⟩,⟨(R Z481 u14 14),(R u85 Z1482 85),Z2484,Z3722⟩,⟨(R (R Z643 u5 5) u14 14),Z1712,Z2798,Z3900⟩,⟨Z967,(R u101 Z1934 101),(R Z3207 u122 122),Z4054⟩⟩,⟨⟨Z150,Z1235,(R u124 Z2263 124),Z3574⟩,⟨Z518,Z1533,(R (R Z2567 u52 52) u58 58),Z3774⟩,⟨Z795,Z1757,(R u120 Z2900 120),Z3929⟩,⟨(R (R Z1014 u28 28) u52 52),Z2011,(R u120 Z3310 120),Z4106⟩⟩,⟨⟨Z187,Z1305,Z2335,Z3632⟩,⟨Z543,(R u63 Z1563 63),(R Z2641 u123 123),Z3818⟩,⟨Z883,Z1801,(R u121 Z2942 121),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3341,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R Z2166 u122 122),Z3467⟩,⟨(R u65 Z446 65),Z1378,Z2426,Z3691⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),Z2753,Z3878⟩,⟨(R Z932 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,Z4026⟩⟩,⟨⟨(R u1 Z100 1),(R Z1206 u56 56),(R Z2221 u123 123),Z3525⟩,⟨Z495,Z1500,(R u57 Z2490 57),Z3742⟩,⟨(R Z749 u47 47),Z1727,(R u63 Z2824 63),Z3907⟩,⟨Z972,(R u101 Z1941 101),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4058⟩⟩,⟨⟨Z156,(R u57 Z1248 57),(R u124 Z2269 124),Z3579⟩,⟨Z522,Z1544,(R Z2591 u122 122),Z3780⟩,⟨(R Z801 u14 14),Z1765,(R u120 Z2909 120),Z3933⟩,⟨(R Z1037 u92 92),Z2029,Z3321,Z4115⟩⟩,⟨⟨Z331,(R (R Z1314 u28 28) u58 58),Z2346,Z3644⟩,⟨Z547,Z1574,(R u120 Z2674 120),Z3824⟩,⟨Z897,(R Z1814 u97 97),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3965⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),Z3412,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1168 85),Z2170,Z3501⟩,⟨Z462,(R (R Z1391 u92 92) u123 123),Z2450,Z3710⟩,⟨Z598,Z1646,(R (R Z2776 u53 53) u56 56),Z3882⟩,⟨Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3180 u58 58) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1218 120),Z2253,Z3560⟩,⟨Z505,Z1511,Z2541,Z3758⟩,⟨Z775,(R Z1734 u33 33),(R u120 Z2842 120),Z3916⟩,⟨(R Z985 u81 81),(R u37 Z1962 37),(R u124 Z3302 124),Z4069⟩⟩,⟨⟨Z160,(R u121 Z1268 121),(R u101 Z2304 101),Z3613⟩,⟨Z531,Z1554,Z2606,Z3786⟩,⟨Z811,Z1774,(R u57 Z2924 57),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),(R u120 Z2051 120),Z3326,Z4124⟩⟩,⟨⟨Z400,(R Z1339 u122 122),Z2356,Z3653⟩,⟨Z555,Z1585,(R u124 (R u120 Z2678 120) 124),Z3835⟩,⟨Z903,Z1825,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3971⟩,⟨(R u85 Z1108 85),(R Z2112 u97 97),Z3427,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),Z3436⟩,⟨(R u1 Z408 1),Z1355,(R Z2379 u78 78),Z3661⟩,⟨Z560,(R Z1605 u127 127),(R u124 (R u120 Z2684 120) 124),Z3861⟩,⟨Z923,(R (R Z1843 u44 44) u52 52),(R u63 (R u57 Z3117 57) 63),Z4017⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2198,Z3512⟩,⟨Z475,(R u21 Z1452 21),(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨(R Z616 u92 92),Z1656,(R u120 Z2793 120),Z3895⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),Z3204,Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1226 120),Z2258,Z3569⟩,⟨Z515,(R Z1525 u14 14),(R (R Z2563 u52 52) u58 58),Z3763⟩,⟨Z786,Z1752,(R u120 Z2894 120),Z3924⟩,⟨Z1001,(R u101 Z1995 101),(R u124 (R u120 Z3307 120) 124),Z4103⟩⟩,⟨⟨Z182,Z1288,Z2329,Z3618⟩,⟨Z539,(R u63 Z1560 63),Z2630,Z3813⟩,⟨Z823,Z1796,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3951 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),Z3335,Z4139⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2156,Z3449⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),Z2415,Z3668⟩,⟨(R Z587 u44 44),Z1614,(R u124 (R u120 Z2691 120) 124),Z3874⟩,⟨Z929,Z1867,(R u121 Z3138 121),Z4023⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R Z2217 u123 123),Z3519⟩,⟨(R Z484 u14 14),(R u85 Z1488 85),Z2486,Z3724⟩,⟨Z724,Z1723,(R Z2804 u117 117),Z3901⟩,⟨Z969,(R u101 Z1936 101),(R Z3210 u122 122),Z4055⟩⟩,⟨⟨Z151,(R u57 Z1239 57),(R u124 Z2265 124),Z3575⟩,⟨Z519,Z1537,Z2583,Z3775⟩,⟨Z796,Z1758,(R u120 Z2905 120),Z3930⟩,⟨(R (R Z1015 u28 28) u52 52),Z2016,Z3317,Z4107⟩⟩,⟨⟨Z285,(R (R Z1310 u28 28) u58 58),Z2340,Z3635⟩,⟨Z544,(R u63 Z1566 63),(R Z2642 u123 123),Z3820⟩,⟨Z894,Z1808,(R u121 Z2943 121),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3384,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R Z2167 u122 122),Z3471⟩,⟨(R u65 Z447 65),Z1384,(R Z2429 u127 127),Z3694⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),Z2770,Z3879⟩,⟨Z936,(R u101 Z1889 101),Z3166,Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1215 120),Z2250,Z3545⟩,⟨Z499,Z1501,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3746⟩,⟨Z760,Z1728,(R (R Z2829 u53 53) u56 56),Z3909⟩,⟨Z980,Z1958,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4063⟩⟩,⟨⟨Z157,(R u57 Z1251 57),Z2271,Z3598⟩,⟨Z525,(R Z1547 u78 78),(R Z2592 u122 122),Z3782⟩,⟨Z808,Z1770,(R u120 Z2910 120),Z3938⟩,⟨(R Z1039 u92 92),(R Z2034 u56 56),Z3322,Z4116⟩⟩,⟨⟨Z334,(R (R Z1336 u92 92) u122 122),(R Z2351 u14 14),Z3645⟩,⟨Z548,Z1580,(R u124 Z2675 124),Z3825⟩,⟨Z898,(R Z1817 u97 97),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3966⟩,⟨(R u85 Z1104 85),(R u121 Z2100 121),Z3415,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3505⟩,⟨Z463,(R (R Z1392 u92 92) u123 123),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3712⟩,⟨Z604,Z1648,(R (R Z2777 u53 53) u56 56),Z3883⟩,⟨Z945,(R u37 Z1907 37),(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1221 120),Z2254,Z3563⟩,⟨(R Z506 u78 78),Z1513,Z2548,Z3759⟩,⟨Z777,(R Z1735 u33 33),(R (R Z2858 u117 117) u127 127),(R (R Z3918 u14 14) u78 78)⟩,⟨Z989,(R u37 Z1970 37),(R u124 Z3303 124),Z4070⟩⟩,⟨⟨Z161,(R u121 Z1271 121),(R u101 Z2310 101),Z3614⟩,⟨Z532,Z1556,Z2613,Z3787⟩,⟨Z812,Z1782,(R u57 Z2925 57),(R (R Z3945 u14 14) u78 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2054 120),Z3327,Z4125⟩⟩,⟨⟨Z402,(R (R Z1340 u92 92) u122 122),Z2361,Z3654⟩,⟨Z556,Z1587,(R u120 Z2680 120),Z3837⟩,⟨(R Z906 u17 17),Z1831,Z3105,Z3972⟩,⟨(R u85 Z1109 85),Z2117,Z3428,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),Z3437⟩,⟨(R u1 Z411 1),Z1358,Z2409,Z3663⟩,⟨Z565,Z1606,(R u124 Z2687 124),Z3866⟩,⟨Z924,(R (R Z1844 u44 44) u52 52),(R u63 (R u57 Z3118 57) 63),Z4018⟩⟩,⟨⟨(R u65 Z70 65),Z1188,Z2200,Z3514⟩,⟨Z479,(R u21 Z1458 21),Z2474,Z3719⟩,⟨(R Z617 u92 92),(R Z1657 u92 92),(R u120 Z2794 120),(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z959 u17 17),(R u101 Z1932 101),(R Z3205 u122 122),Z4050⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R u124 Z2259 124),Z3570⟩,⟨Z516,Z1527,(R (R Z2565 u52 52) u58 58),Z3764⟩,⟨Z787,Z1754,(R u120 Z2897 120),Z3925⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1996 101),(R u124 (R u120 Z3308 120) 124),Z4104⟩⟩,⟨⟨Z183,Z1294,Z2330,Z3619⟩,⟨Z541,Z1561,Z2636,Z3816⟩,⟨(R Z825 u78 78),Z1797,(R u121 Z2939 121),(R (R Z3952 u14 14) u78 78)⟩,⟨Z1076,(R u57 Z2070 57),Z3337,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),Z2158,Z3460⟩,⟨(R u65 Z440 65),(R (R Z1366 u28 28) u59 59),Z2417,Z3670⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R u120 Z2692 120),Z3875⟩,⟨(R Z930 u81 81),Z1870,(R u121 Z3150 121),Z4024⟩⟩,⟨⟨(R u1 Z92 1),Z1199,(R Z2219 u123 123),Z3521⟩,⟨Z488,(R u85 Z1490 85),Z2487,Z3733⟩,⟨(R Z747 u47 47),Z1724,Z2806,Z3903⟩,⟨Z970,(R u101 Z1937 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4056⟩⟩,⟨⟨Z153,(R u57 Z1242 57),(R u124 Z2266 124),Z3577⟩,⟨Z520,Z1539,(R Z2588 u122 122),Z3776⟩,⟨Z797,(R Z1760 u97 97),(R u120 Z2907 120),Z3931⟩,⟨Z1016,Z2018,Z3318,Z4112⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1311 u28 28) u58 58),Z2341,Z3639⟩,⟨Z545,(R u63 Z1571 63),(R Z2644 u123 123),Z3821⟩,⟨Z895,Z1811,(R u121 Z2944 121),Z3963⟩,⟨(R u21 Z1083 21),(R u57 Z2083 57),Z3388,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R Z2168 u122 122),Z3495⟩,⟨(R u65 Z450 65),(R (R Z1389 u92 92) u123 123),(R Z2432 u127 127),Z3707⟩,⟨Z592,Z1635,Z2771,Z3880⟩,⟨Z941,(R u101 Z1891 101),Z3178,Z4034⟩⟩,⟨⟨(R u1 Z103 1),Z1216,Z2251,Z3546⟩,⟨Z500,Z1504,(R u121 Z2516 121),Z3749⟩,⟨Z771,Z1729,(R u120 Z2838 120),Z3910⟩,⟨Z982,(R u37 Z1959 37),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4067⟩⟩,⟨⟨Z158,(R Z1256 u17 17),(R u37 Z2285 37),Z3604⟩,⟨Z528,(R Z1550 u78 78),(R Z2593 u122 122),Z3783⟩,⟨Z809,Z1771,(R u120 Z2911 120),(R (R Z3940 u14 14) u78 78)⟩,⟨(R Z1040 u92 92),(R u120 Z2045 120),Z3323,Z4117⟩⟩,⟨⟨Z335,(R (R Z1337 u92 92) u122 122),(R Z2353 u14 14),Z3649⟩,⟨Z550,Z1582,Z2676,Z3830⟩,⟨Z899,Z1818,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3969⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3417,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3508⟩,⟨Z469,(R Z1393 u123 123),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3713⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),(R u120 Z2790 120),Z3884⟩,⟨Z946,(R u37 Z1908 37),(R Z3183 u58 58),Z4040⟩⟩,⟨⟨(R u65 Z118 65),Z1222,(R u124 Z2255 124),Z3564⟩,⟨(R Z507 u78 78),Z1515,Z2551,Z3760⟩,⟨Z783,(R Z1737 u33 33),(R u120 Z2887 120),Z3919⟩,⟨Z990,(R u37 Z1974 37),(R u120 Z3304 120),Z4071⟩⟩,⟨⟨Z172,(R u121 Z1274 121),(R u101 Z2316 101),Z3615⟩,⟨Z533,(R u63 Z1557 63),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z813,Z1783,(R u57 Z2926 57),(R (R Z3946 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),(R u120 Z2056 120),Z3328,Z4126⟩⟩,⟨⟨Z403,Z1341,Z2366,Z3656⟩,⟨Z557,Z1591,(R u124 Z2681 124),Z3840⟩,⟨Z920,(R (R Z1839 u44 44) u52 52),(R u63 (R u57 Z3106 57) 63),Z3973⟩,⟨(R u85 Z1111 85),Z2135,Z3432,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),Z2147,Z3439⟩,⟨(R u1 Z414 1),(R (R Z1363 u28 28) u59 59),Z2412,Z3665⟩,⟨Z566,Z1608,(R u124 Z2688 124),Z3868⟩,⟨Z925,Z1853,(R u57 Z3124 57),Z4019⟩⟩,⟨⟨(R u65 Z71 65),Z1190,Z2201,Z3515⟩,⟨(R Z480 u14 14),(R u85 Z1475 85),Z2482,Z3721⟩,⟨(R (R Z639 u5 5) u14 14),(R Z1658 u92 92),Z2797,Z3897⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),(R Z3206 u122 122),Z4053⟩⟩,⟨⟨Z149,(R u120 Z1228 120),(R u124 Z2261 124),Z3572⟩,⟨Z517,Z1530,(R Z2566 u58 58),Z3769⟩,⟨Z794,Z1755,(R u120 Z2898 120),Z3928⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R u124 Z3309 124),Z4105⟩⟩,⟨⟨Z184,Z1296,Z2332,Z3620⟩,⟨Z542,(R u63 Z1562 63),Z2639,Z3817⟩,⟨(R Z826 u78 78),Z1799,(R u121 Z2941 121),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3339,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1145 21),(R Z2164 u122 122),Z3465⟩,⟨(R u65 Z441 65),(R Z1367 u59 59),Z2421,Z3690⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),(R u124 Z2693 124),Z3876⟩,⟨(R Z931 u81 81),(R u37 Z1879 37),(R (R Z3155 u117 117) u127 127),Z4025⟩⟩,⟨⟨(R u1 Z99 1),(R Z1205 u56 56),(R Z2220 u123 123),Z3524⟩,⟨Z489,(R u85 Z1493 85),Z2488,Z3735⟩,⟨(R Z748 u47 47),Z1726,(R u63 Z2823 63),Z3906⟩,⟨Z971,(R u101 Z1939 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4057⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R u124 Z2268 124),Z3578⟩,⟨Z521,Z1541,(R Z2589 u122 122),Z3778⟩,⟨(R Z798 u14 14),(R Z1761 u97 97),(R u120 Z2908 120),Z3932⟩,⟨(R Z1036 u92 92),Z2022,Z3319,Z4114⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1312 u28 28) u58 58),Z2343,Z3641⟩,⟨Z546,(R u63 Z1572 63),(R Z2645 u123 123),Z3823⟩,⟨Z896,(R Z1813 u97 97),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3964⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),Z3390,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R Z2169 u122 122),Z3500⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),Z2435,Z3708⟩,⟨Z595,Z1642,Z2773,Z3881⟩,⟨Z943,(R u101 Z1895 101),(R (R Z3179 u58 58) u64 64),Z4035⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1217 120),(R u124 Z2252 124),Z3557⟩,⟨Z501,Z1507,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨Z773,Z1732,(R u120 Z2839 120),Z3911⟩,⟨(R Z983 u81 81),(R u37 Z1961 37),(R u124 (R u120 Z3301 120) 124),Z4068⟩⟩,⟨⟨Z159,(R u121 Z1265 121),(R Z2299 u47 47),Z3608⟩,⟨Z530,Z1553,Z2594,Z3784⟩,⟨Z810,Z1773,(R u57 Z2923 57),(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z1041 u92 92),(R u120 Z2047 120),Z3325,Z4122⟩⟩,⟨⟨Z360,(R (R Z1338 u92 92) u122 122),(R Z2354 u14 14),Z3652⟩,⟨Z554,Z1584,Z2677,Z3833⟩,⟨Z901,Z1822,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3970⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3424,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1180,(R (R Z2194 u44 44) u59 59),Z3509⟩,⟨Z473,Z1447,(R (R Z2459 u47 47) u64 64),Z3715⟩,⟨(R Z614 u92 92),(R Z1654 u92 92),(R u120 Z2791 120),Z3885⟩,⟨Z954,(R u37 Z1910 37),(R (R Z3184 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1223 120),Z2256,Z3566⟩,⟨Z512,Z1518,Z2560,Z3761⟩,⟨Z784,Z1749,(R u120 Z2888 120),Z3922⟩,⟨Z992,(R u101 Z1985 101),(R u120 Z3305 120),Z4072⟩⟩,⟨⟨Z178,(R u121 Z1277 121),(R u101 Z2317 101),Z3616⟩,⟨Z534,Z1558,(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨Z820,Z1785,(R u57 Z2927 57),(R (R Z3949 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R u120 Z2057 120),Z3331,Z4133⟩⟩,⟨⟨Z404,Z1352,Z2367,Z3658⟩,⟨Z558,Z1596,(R u124 Z2682 124),Z3841⟩,⟨Z921,(R Z1840 u44 44),(R u57 Z3111 57),Z3974⟩,⟨(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),Z3433,(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
