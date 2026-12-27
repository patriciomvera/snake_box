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
private def s2696165 : Store4 := (node (node (node (node (node (lf 57349) (lf 11611185293) (lf 6510223433) (lf 3457321)) (node (lf 9961593105863934074886) (lf 1387137825643986964) (lf 12839366271999406669900) (lf 3424599)) (node (lf 1253401) (lf 35738356146207) (lf 1049465172316979368) (lf 3506559)) (node (lf 95119098552453) (lf 12027736546106405347334) (lf 141304224768237) (lf 116560312827956))) (node (node (lf 11074084997) (lf 12819226791) (lf 981902380739747986) (lf 3522869)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 17248821409) (lf 3490145)) (node (lf 1270046982769172498) (lf 1581121) (lf 7449927727) (lf 86871619387416)) (node (lf 56627600613383) (lf 1477220814650114056) (lf 141304224555201) (lf 117660629778496))) (node (node (lf 10134560903) (lf 4362477585) (lf 1540278906820018198) (lf 3522881)) (node (lf 117110136316053) (lf 12819325083) (lf 130307766132901) (lf 3457383)) (node (lf 8191210140077751713934) (lf 1153027620231151792) (lf 202317522141232) (lf 1572928)) (node (lf 1035923583082487942) (lf 7315529805) (lf 3547567) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 3691405331) (lf 1646745) (lf 3244363)) (node (lf 47832446984199) (lf 106115557187765) (lf 127008828350631) (lf 3252619)) (node (lf 123708011454623) (lf 125907571875973) (lf 2097384) (lf 125354929586206)) (node (lf 163831125229612) (lf 12322920481182758518798) (lf 3359007) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 1433647) (lf 101553310987325458780586000) (lf 3195179)) (node (lf 44531361898505) (lf 103366241173652) (lf 139103053717709) (lf 3391835)) (node (lf 18143619751945) (lf 4228341791) (lf 7315693613) (lf 92368640737296)) (node (lf 125905424130181) (lf 127007083520135) (lf 1153060609606910172) (lf 126455917625396))) (node (node (lf 11074183301) (lf 16040452239) (lf 1531274456545771588) (lf 3473719)) (node (lf 29138736029715) (lf 104465887019174) (lf 15504023779) (lf 3228003)) (node (lf 1302559) (lf 35738221944865) (lf 7449927727) (lf 105563317338136)) (node (lf 10847144907794660253702) (lf 13490495625) (lf 3187075) (lf 138551351017536))) (node (node (lf 11208417415) (lf 106114751783057) (lf 14967038151) (lf 3211591)) (node (lf 17044108140563) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3285391)) (node (lf 53328528793625) (lf 1153027620096835744) (lf 1007667) (lf 1835104)) (node (lf 1333091880732508196) (lf 14027432133) (lf 3178773) (lf 125359358771296))) (node (node (lf 79791760605864921497911300) (lf 12148170899) (lf 6241869851) (lf 3359055)) (node (lf 87421443301511) (lf 139101174472885) (lf 1044962122311188646) (lf 3375485)) (node (lf 1008911880453079192) (lf 1026937276964864197) (lf 8389615675) (lf 100066832859176)) (node (lf 12483674284) (lf 16040714439) (lf 3326241) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 4228243495) (lf 5839167571) (lf 3522863)) (node (lf 7674638247921714299016) (lf 1499191) (lf 1843297) (lf 3277149)) (node (lf 1261025489527685128) (lf 106115691405471) (lf 13429788191944442740780) (lf 109960827043856)) (node (lf 810742502202318980) (lf 1035941177416278150) (lf 1153060608667254972) (lf 116560447045686))) (node (node (lf 1543577607) (lf 3288719401) (lf 1531274456545656852) (lf 3244349)) (node (lf 46730922074117) (lf 855784546461073558) (lf 59930162520101) (lf 3391845)) (node (lf 10551816850933027094542) (lf 1441187619047604256) (lf 7449976913) (lf 123155503644696)) (node (lf 127005338443943) (lf 745551) (lf 3260675) (lf 125357748158536))) (node (node (lf 22541666164743) (lf 106114751733905) (lf 1843415) (lf 3375433)) (node (lf 30238650343447) (lf 68723570860085) (lf 61029808136231) (lf 3457393)) (node (lf 35736342700049) (lf 55531042054213) (lf 1666398938913718322) (lf 92369580261406)) (node (lf 128104447385737) (lf 15906611405) (lf 3375385) (lf 138553766936676))) (node (node (lf 84122371432581) (lf 837769598330101906) (lf 1810525) (lf 3375445)) (node (lf 100615985488019) (lf 1135012671898730668) (lf 128108608659657) (lf 3473789)) (node (lf 29139809902597) (lf 47834058006599) (lf 16980598971) (lf 117659019165736)) (node (lf 7315267629) (lf 1712209) (lf 3326245) (lf 7315267629)))) (node (node (node (lf 4630683653) (lf 91277957943850287122137102) (lf 5839151123) (lf 3391797)) (node (lf 1543675923) (lf 1396149973036711974) (lf 1585320401323032608) (lf 3375457)) (node (lf 10268893321) (lf 105015911309471) (lf 138554371571884) (lf 125353990062096)) (node (lf 30239724216359) (lf 40136939708425) (lf 25636487230) (lf 126456051843126))) (node (node (lf 2617434119) (lf 4362477613) (lf 990909030104334484) (lf 3408193)) (node (lf 10182981059645083369476) (lf 4228341811) (lf 1603340847750594596) (lf 3539301)) (node (lf 8191075032088930599054) (lf 141300197744801) (lf 202317522370640) (lf 1294366)) (node (lf 127005875364007) (lf 1794255) (lf 3416479) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 3691421747) (lf 1745097) (lf 3490121)) (node (lf 47832447000599) (lf 68723570810925) (lf 1612349146650951718) (lf 3391859)) (node (lf 10625612834976808763408) (lf 55531042021381) (lf 1859763) (lf 109961766567966)) (node (lf 1044928033423917192) (lf 7449747535) (lf 3490073) (lf 1044928033423917192))) (node (node (lf 92919001391241) (lf 29140480991253) (lf 53332555767885) (lf 3490133)) (node (lf 118209782145159) (lf 4362592315) (lf 128108608430249) (lf 3383707)) (node (lf 55528894275589) (lf 56629748359175) (lf 1711436586065690684) (lf 138549740404776)) (node (lf 11879686309) (lf 53331750412305) (lf 3326247) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 53331750363153) (lf 3506473)) (node (lf 96217938927759) (lf 11363464594523139899412) (lf 12839492374438441861196) (lf 3473751)) (node (lf 18143619768341) (lf 4362592303) (lf 1941613) (lf 3539327)) (node (lf 125905692598437) (lf 12027736550504854511622) (lf 141304224768189) (lf 117659824472116))) (node (node (lf 13221568645) (lf 11745419407) (lf 1744981) (lf 3359031)) (node (lf 14161207443) (lf 105015642841255) (lf 1859683) (lf 3514795)) (node (lf 1270064576834265106) (lf 35738356260913) (lf 909391) (lf 92369177608216)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 17248821441) (lf 123158187999296))) (node (node (lf 13355786375) (lf 91880723694654925561987088) (lf 188022327394326) (lf 3547567)) (node (lf 117110136283269) (lf 16845889723) (lf 130307497435301) (lf 3506535)) (node (lf 1318945) (lf 1153027620231151776) (lf 202317387923504) (lf 1638472)) (node (lf 1384489) (lf 6241755205) (lf 3383707) (lf 125358687682646))) (node (node (lf 40134926016521) (lf 11289668611578937106450) (lf 1008923978503880856) (lf 3260747)) (node (lf 84022336846697872777953286) (lf 139101174472891) (lf 131407143297191) (lf 3449251)) (node (lf 106113677861009) (lf 125908377247941) (lf 2056315) (lf 126454441230366)) (node (lf 1433773) (lf 14027448519) (lf 3522847) (lf 1433773)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 114912858284177) (lf 3244331)) (node (lf 97317584773263) (lf 99517749035156) (lf 1008927827197329612) (lf 3440987)) (node (lf 10330320810210796666888) (lf 4228309039) (lf 8389501005) (lf 98965710602256)) (node (lf 125906229502117) (lf 127008023109831) (lf 1153060609606910140) (lf 138550545711156))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 1531274456545771540) (lf 3506487)) (node (lf 46730922074131) (lf 104465887019158) (lf 15436906723) (lf 3309923)) (node (lf 34636831121431) (lf 1441187619047702576) (lf 7449731119) (lf 109961363914776)) (node (lf 10847144912192706764806) (lf 8560226109437932765320) (lf 3195139) (lf 116561655005256))) (node (node (lf 13355901063) (lf 106114751766697) (lf 14430036119) (lf 3227975)) (node (lf 30238247673875) (lf 1548349) (lf 1062977070777794724) (lf 3375473)) (node (lf 35736342749201) (lf 1613893) (lf 811091) (lf 1867876)) (node (lf 1333088032240467976) (lf 15906513101) (lf 3227925) (lf 126458870415456))) (node (node (lf 84122371432583) (lf 12550856883) (lf 12765696388745191374874) (lf 3211601)) (node (lf 100615985504407) (lf 139101174472877) (lf 1071984270166769830) (lf 3391869)) (node (lf 1351717) (lf 954875284611965060) (lf 1007707) (lf 105564391079976)) (node (lf 1417261) (lf 13893165199) (lf 3178789) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 6107603027) (lf 3326257)) (node (lf 7674638256168252850316) (lf 34638307680295) (lf 53332555735073) (lf 3293533)) (node (lf 1261025489527668744) (lf 106115691372719) (lf 139104127590605) (lf 116557896908816)) (node (lf 1026915284316102788) (lf 1035945575462789254) (lf 25636585582) (lf 117659958689846))) (node (node (lf 2617319431) (lf 4362477615) (lf 14295916741) (lf 3326269)) (node (lf 46732801155093) (lf 4228358203) (lf 55531981545509) (lf 3424613)) (node (lf 105014166282391) (lf 1441187618913386528) (lf 7449976881) (lf 125354526933016)) (node (lf 100616656707719) (lf 181425459019852) (lf 3293443) (lf 126457259802696))) (node (node (lf 40133852209159) (lf 864788446912544936) (lf 1761481) (lf 3408201)) (node (lf 47830836387863) (lf 35738221977645) (lf 1612349146651181126) (lf 3482023)) (node (lf 53328528744465) (lf 46734143692805) (lf 2056419) (lf 98966650126366)) (node (lf 792726454291169416) (lf 15906480269) (lf 3408153) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 1482805) (lf 53332555817045) (lf 3391829)) (node (lf 118209782145171) (lf 1564735) (lf 128108608659625) (lf 3506557)) (node (lf 55528894308389) (lf 56630151028807) (lf 138555311210682) (lf 123156577386536)) (node (lf 4094009381) (lf 53331750412361) (lf 3211559) (lf 4094009381)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 14295916691) (lf 3424565)) (node (lf 1812111379) (lf 1396149973036711958) (lf 193520556703776) (lf 3408225)) (node (lf 10805780629) (lf 105015642808479) (lf 1957999) (lf 126453501706256)) (node (lf 56628003282983) (lf 44535120437257) (lf 210014909087806) (lf 138550679928886))) (node (node (lf 4764917767) (lf 35737416572945) (lf 1761367) (lf 3440961)) (node (lf 99516071190675) (lf 12819341499) (lf 1603336999258325028) (lf 3359079)) (node (lf 8191210140627843104918) (lf 106115557105825) (lf 202317522370608) (lf 1376296)) (node (lf 127005338427527) (lf 14631420108) (lf 3449251) (lf 125358553464916))) (node (node (lf 40133852209157) (lf 3959857203) (lf 1745049) (lf 3539273)) (node (lf 47832446984211) (lf 11658630518499585720364) (lf 128108608413863) (lf 3424627)) (node (lf 88521357598865) (lf 11953868503918762827780) (lf 1728691) (lf 116558836432926)) (node (lf 1044931881915957384) (lf 7449731143) (lf 3522841) (lf 1044931881915957384))) (node (node (lf 110512261177481) (lf 33538661720085) (lf 68725987057749) (lf 3539285)) (node (lf 6715326495144419672198) (lf 35738356211759) (lf 15638241481) (lf 3408255)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 1711436586065559612) (lf 100067638165556)) (node (lf 12685025453) (lf 53331750395977) (lf 3375401) (lf 12685025453))))) (node (node (node (node (lf 141838207991812) (lf 15906349229) (lf 5436416017) (lf 3522857)) (node (lf 96217938911367) (lf 1387141674136010772) (lf 12839492372788973043788) (lf 3490135)) (node (lf 13745439023113) (lf 4362592287) (lf 8389501029) (lf 83572547584016)) (node (lf 99517145063557) (lf 127007486189767) (lf 139105067180253) (lf 123157382692916))) (node (node (lf 11074117765) (lf 16040452263) (lf 46734814781461) (lf 3408183)) (node (lf 12013756563) (lf 100617327796375) (lf 6913040483) (lf 3539297)) (node (lf 102815008776339) (lf 35738356260897) (lf 909359) (lf 98966247473176)) (node (lf 56628540137479) (lf 1477224663142137864) (lf 141304157438144) (lf 125357211287616))) (node (node (lf 10134610055) (lf 106114751783081) (lf 14430134471) (lf 3178821)) (node (lf 954846693886673028) (lf 12550824091) (lf 1062977070778040516) (lf 3539303)) (node (lf 18144022437905) (lf 9445602264933595480224) (lf 1007715) (lf 1736788)) (node (lf 26940786663461) (lf 7315497029) (lf 3178761) (lf 126458199326806))) (node (node (lf 40134926082057) (lf 12282405043) (lf 6241869907) (lf 3293515)) (node (lf 84023517546408279781031942) (lf 139100906021045) (lf 1071984270166999238) (lf 3187075)) (node (lf 123708011454617) (lf 125907840311429) (lf 1024123) (lf 138549069316126)) (node (lf 1532077) (lf 16040730831) (lf 3211553) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 4228259887) (lf 1008921229322191048) (lf 3309867)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 1135030266232520908) (lf 3178845)) (node (lf 1261025489527685140) (lf 4228309023) (lf 8389500973) (lf 100065222246416)) (node (lf 125905692565637) (lf 127008023044231) (lf 1153060609606779068) (lf 105565330604086))) (node (node (lf 13221798021) (lf 1450033) (lf 1531270608053633044) (lf 3522871)) (node (lf 46732801122323) (lf 100617260679318) (lf 1876069) (lf 3342691)) (node (lf 10551816850933027127318) (lf 1441187619047702560) (lf 131407143362735) (lf 116558433779736)) (node (lf 10847144912193109417990) (lf 647245) (lf 3227907) (lf 117661166649416))) (node (node (lf 13356032135) (lf 97318390276241) (lf 999917328870719638) (lf 3293511)) (node (lf 47830433718291) (lf 35738222026805) (lf 1892455) (lf 3408241)) (node (lf 53328528793617) (lf 46734412161093) (lf 811059) (lf 1884262)) (node (lf 1333091880732508168) (lf 15906480325) (lf 3277077) (lf 138553498501216))) (node (node (lf 92919001325703) (lf 12282388627) (lf 14967070875) (lf 3293521)) (node (lf 100615582834823) (lf 139100905971885) (lf 1071983720075411622) (lf 3416479)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 1007675) (lf 109962437656616)) (node (lf 3288703013) (lf 16040845519) (lf 3227941) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 5704933395) (lf 3227955)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 193520556802128) (lf 3342685)) (node (lf 10268893333) (lf 106115691372703) (lf 139104127590573) (lf 117657408552976)) (node (lf 1026919682631049348) (lf 1646665) (lf 210014909087806) (lf 123157516910646))) (node (node (lf 4764803079) (lf 35737416605737) (lf 14832803989) (lf 3350935)) (node (lf 46732801122309) (lf 4094124083) (lf 59930162274341) (lf 3457381)) (node (lf 122608365609119) (lf 106115691421873) (lf 7449747505) (lf 126454038577176)) (node (lf 127005875314855) (lf 1695949) (lf 3326211) (lf 138551887888456))) (node (node (lf 40134925950983) (lf 864788446912544912) (lf 1761433) (lf 3424585)) (node (lf 30238247673863) (lf 68723839311925) (lf 1612349146651181094) (lf 3539313)) (node (lf 53330676293657) (lf 55530236715013) (lf 2056371) (lf 100066161770526)) (node (lf 1044931881915957412) (lf 1695823) (lf 3424537) (lf 1044931881915957412))) (node (node (lf 92919001325701) (lf 33538661834789) (lf 68725987057755) (lf 3424597)) (node (lf 100615985488007) (lf 35738356244535) (lf 15638257865) (lf 3539325)) (node (lf 55528088969221) (lf 56630687899719) (lf 2072701) (lf 125355600674856)) (node (lf 7315234853) (lf 5436465225) (lf 3227943) (lf 7315234853)))) (node (node (node (lf 9463472261) (lf 12819243183) (lf 14698602707) (lf 3473717)) (node (lf 10134659219) (lf 1396146124410372118) (lf 1585320401323032608) (lf 3440993)) (node (lf 10268876937) (lf 864796144299327662) (lf 909415) (lf 138548129792016)) (node (lf 30239321546759) (lf 1477224663142154308) (lf 17249050849) (lf 109964048269376))) (node (node (lf 4765048839) (lf 4362477609) (lf 188022327492678) (lf 3473729)) (node (lf 117110136283283) (lf 16845873339) (lf 13134568224772871192612) (lf 3408231)) (node (lf 8191210140627843104910) (lf 141300197630113) (lf 1657385143260282928) (lf 1474612)) (node (lf 127005875298439) (lf 5436448837) (lf 3482023) (lf 126458065109076))) (node (node (lf 40134925950981) (lf 3557187603) (lf 1843401) (lf 3162443)) (node (lf 47830836371463) (lf 11658900736126696767532) (lf 131407143526599) (lf 3506547)) (node (lf 106113677910169) (lf 11953940561512800755716) (lf 137454121795762) (lf 117658348077086)) (node (lf 1044931881915941000) (lf 5302181903) (lf 3293467) (lf 1044931881915941000))) (node (node (lf 7379382255801213173892) (lf 1387141674136125476) (lf 68725987057741) (lf 3359063)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 15638241449) (lf 3441023)) (node (lf 10773348923201055662084) (lf 47834057990151) (lf 14020088513050138345532) (lf 105565196386356)) (node (lf 15906250925) (lf 5436448841) (lf 3408169) (lf 15906250925))))) (node (node (node (node (lf 1106053) (lf 15906218125) (lf 6510223377) (lf 3162411)) (node (lf 113811198828687) (lf 103366241173668) (lf 139103322218715) (lf 3539287)) (node (lf 18143619768329) (lf 4228341815) (lf 7315693645) (lf 1179664)) (node (lf 125906229469349) (lf 127008023060679) (lf 141304224653533) (lf 125356405981236))) (node (node (lf 13221601413) (lf 16040583343) (lf 51132995510293) (lf 3424567)) (node (lf 1220629) (lf 105015642742935) (lf 194620404039779) (lf 3195235)) (node (lf 119859250946194) (lf 35738356162593) (lf 7449927759) (lf 100065759117336)) (node (lf 10846928735012546469894) (lf 13490512009) (lf 3162371) (lf 126456722931776))) (node (node (lf 13355835527) (lf 97318524493969) (lf 14430134423) (lf 3227973)) (node (lf 1237015) (lf 16845856923) (lf 1062977070778040484) (lf 3309933)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 1007699) (lf 1753174)) (node (lf 22542605918217) (lf 7315628109) (lf 3326223) (lf 138552827412566))) (node (node (lf 79790579942186610048679940) (lf 12550840499) (lf 8255152219) (lf 3342667)) (node (lf 100615582834835) (lf 106115557138605) (lf 1071984270166999206) (lf 3219847)) (node (lf 123708011454609) (lf 125908377182341) (lf 8389615707) (lf 98967321215016)) (node (lf 1532079) (lf 14966972615) (lf 3293473) (lf 1532079)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 1728595) (lf 3326251)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 1008928926708973774) (lf 3244381)) (node (lf 1261021641035644936) (lf 106115691405495) (lf 68726792429645) (lf 105562780467216)) (node (lf 125906229436549) (lf 963883583378350214) (lf 1139548160517701820) (lf 109963377180726))) (node (node (lf 1105927) (lf 35737416622121) (lf 12544200348022960848916) (lf 3178813)) (node (lf 29138736029701) (lf 104465886920854) (lf 59930162520133) (lf 3375461)) (node (lf 10551816850933027127310) (lf 11806208975238779502624) (lf 16040706222) (lf 117657945423896)) (node (lf 100617059377319) (lf 745549) (lf 3252619) (lf 123158724870216))) (node (node (lf 1122313) (lf 106114751766673) (lf 1761493) (lf 3342663)) (node (lf 17044108140551) (lf 68723839311931) (lf 61029808365639) (lf 3441009)) (node (lf 53330676293663) (lf 55530505183301) (lf 679987) (lf 2064508)) (node (lf 1333091880732491784) (lf 13758931085) (lf 3277079) (lf 126459138850916))) (node (node (lf 110512261111943) (lf 12550824083) (lf 9224371956933029675162) (lf 3342673)) (node (lf 118209782161559) (lf 864795044787683500) (lf 15638257893) (lf 3441021)) (node (lf 55528357437477) (lf 1630279) (lf 16980599003) (lf 116559507521576)) (node (lf 4094042157) (lf 16040714383) (lf 3309861) (lf 4094042157)))) (node (node (node (lf 2483200005) (lf 7449468943) (lf 6107619411) (lf 3375413)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 193520556802080) (lf 3318163)) (node (lf 10805780631) (lf 106115691307167) (lf 130307430383788) (lf 123154966773776)) (node (lf 1368103) (lf 44535120453701) (lf 25636585534) (lf 125356540198966))) (node (node (lf 1543626759) (lf 3288703017) (lf 14295802005) (lf 3375425)) (node (lf 10182836929063844724740) (lf 8254890043) (lf 1603340847750594628) (lf 3506533)) (node (lf 7010483411371519295630) (lf 141300197744817) (lf 7315529777) (lf 138548666662936)) (node (lf 127004935774343) (lf 1794253) (lf 3350935) (lf 117661971955796))) (node (node (lf 40133315338245) (lf 1466419) (lf 1843413) (lf 3457353)) (node (lf 47830433718279) (lf 68723839311917) (lf 1612345298024710182) (lf 3359091)) (node (lf 53330676293649) (lf 55531042086981) (lf 1859795) (lf 105563719991326)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 3473689) (lf 8560081976655523119240))) (node (node (lf 110512261111941) (lf 33538661834773) (lf 68725718605909) (lf 3473749)) (node (lf 118209782210711) (lf 35738356244511) (lf 15638257833) (lf 3359103)) (node (lf 55528894341157) (lf 47833655336967) (lf 1711436586065690716) (lf 126455112319016)) (node (lf 7315365933) (lf 6510223439) (lf 3309863) (lf 7315365933)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 14430134419) (lf 3506485)) (node (lf 14161191059) (lf 1396149973036613654) (lf 15101304993) (lf 3473761)) (node (lf 720660063086346376) (lf 864796144299262110) (lf 7449927759) (lf 1245208)) (node (lf 56628540153895) (lf 12101424440460528091144) (lf 17249050817) (lf 116561118134336))) (node (node (lf 9597689991) (lf 3288670225) (lf 188022327492630) (lf 3506497)) (node (lf 99516071190661) (lf 12819325107) (lf 1603340847750348836) (lf 3424615)) (node (lf 8191210140627843072142) (lf 869299194305052832) (lf 1657385143260282928) (lf 1490998)) (node (lf 819750800968704134) (lf 6241787981) (lf 3514795) (lf 138552693194836))) (node (node (lf 22541666230281) (lf 3959873587) (lf 1843353) (lf 3195211)) (node (lf 47832447049751) (lf 11658900734477227950124) (lf 131407143526567) (lf 3539315)) (node (lf 106113677910161) (lf 11953940565911115702276) (lf 2105577) (lf 123155906297886)) (node (lf 385069) (lf 7449731087) (lf 3326235) (lf 385069))) (node (node (lf 112161729912964) (lf 1387141674136125460) (lf 68725718556749) (lf 3408215)) (node (lf 7896026202252887867526) (lf 4362592311) (lf 15638012073) (lf 3473791)) (node (lf 99517413531813) (lf 56630687883271) (lf 1711436585126035516) (lf 109963242962996)) (node (lf 12684992677) (lf 6510223437) (lf 3424553) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10f23eac3750879 0x1b8c34e47d786f6 0x125c3edc5d50fb3 0x1f7e13282aa8fbb) (w 0xc343f0c5650b2d 0x1f96208843e8fc7 0x19dc2bb85470851 0x1ad42dd85bd0dde)) (q (w 0x14141a884bf0d66 0x1fa62a385968fcf 0x1ac23f5c4f90755 0x1fbe36687ed8dda) (w 0x9643f8c0b304fd 0x1fd637c867c8fe7 0x1fe622187f78ca2 0x17443fdc6f90c45))) (q (q (w 0x964086829b0ffb 0x1baa400c0b30fff 0x201634d88038dda 0x202624b88078aee) (w 0x78418581990531 0x16bc2f5860b02fa 0x142d385ad0b52 0x20362ac84e69017)) (q (w 0x1652407c0d90219 0x1fd42e848118a3a 0xa6a40ac43f1027 0x18ac40bc5970a92) (w 0x1a142dd85bf0dfa 0x153c21f48198d02 0x207612c829a9037 0x3240fc4110855)))) (q (q (q (w 0x1bda410c0bb017e 0x209637488238df2 0x209e2b2857b0b2e 0x104406f8819087d) (w 0x20ae40186cc9053 0x110a416c5390aee 0x15142cd482f81a6 0x170c37b85989063)) (q (w 0x167c2ce87a29067 0x1f342d187a8906b 0xc5c0f447cd906a 0x129426948378622) (w 0x1dfc22c87809073 0x1e7422c879e9077 0x116c23087aa907b 0x1cac22c872c907f))) (q (q (w 0x117c3d74841907e 0x1174398484388c2 0x19c2421c8430e56 0x134a422c67d0df2) (w 0x1bb431c48319062 0x212637c8698908f 0x213624d884b8dee 0x1b5e2e186d70aa1)) (q (w 0x1822427c6e30c35 0x1a6c24c48518dce 0x1a6424d44998b72 0x1b04369868290a7) (w 0x215e2a584ba90ab 0x21662e186f70b25 0x1afc2dd86fd0b35 0x216e37686728b37))))) (q (q (q (q (w 0x212433e485d8d36 0x1a6242fc43d1093 0x1a8c35048339066 0x126c430c63f0d43) (w 0x2196423861890c7 0x219e2dc86190501 0x164a24cc4990ce5 0x4414048698aca)) (q (w 0x21b6371867490d7 0x19e42df861f0501 0x21c62a3859290df 0x16fc3804873887a) (w 0x21de426859690eb 0x165a43cc8630665 0x21f62b2887b85fe 0xcc243fc6f90c6d))) (q (q (w 0x1bdc2e188818c6e 0x221637c86e89107 0xcc414c87fb0c6d 0x22260bf81e8910f) (w 0x222e39e80c10e89 0x7a2446c4610e85 0x11843bf488f8496 0x224e17f83309123)) (q (w 0xa0244ac6230531 0x1be4365489784b2 0x226e2aa858a9133 0xecc30686970cc9) (w 0x2f4006489d83c2 0xf741ef8872913f 0x2286174858c90e7 0x183e0f085b70c1d)))) (q (q (q (w 0x10f2451c0df0e7d 0x153425d48a58fd2 0x22a61b7843c914f 0xcc2455c57103d1) (w 0x14742cc48ad90c6 0x22c61328288915f 0x1862459c1f903d1 0x1a8c30f48b58dda)) (q (w 0x21bc21648b78cf2 0x1eb245dc2591173 0x19da45ec46108aa 0x10b445fc6b50da6) (w 0x6d427548c18976 0x23160d782ae9187 0x166243fc87f0ded 0x219419948c79106))) (q (q (w 0x232e24c84309193 0x1cda466c6a30cf1 0x140c2c848cf88f6 0x234e37c86ba91a3) (w 0xab246ac56b0b2d 0x15242cb48d78ab6 0x236e2b7846e91b3 0x78246ec54f0859)) (q (w 0x226437b460d8c1a 0x237e2cc85411133 0x76a470c8990b29 0xa02471c4f9036e) (w 0x1bdc30c85970a92 0x18dc31c85c30b72 0x239e441881091cb 0x1892474c7e9087d)))))) (q (q (q (q (q (w 0x39c00648eb8b72 0x1eb2477c0ed11db 0x1bba478c38b070a 0x1b8c377484f909e) (w 0x227e061889e91e7 0x5cc11e88c90509 0xbfc11e888691eb 0x23e62b2857a91ef)) (q (w 0x188c47dc2ff0531 0x23fe30b88fd8b86 0x17f2423c8470dd5 0x240e30c89018dda) (w 0x5cc11e827d0392 0x17fc371863a920b 0x24261e68518920f 0x4dc1f3846d091d))) (q (q (w 0x23f431b4137827e 0x1bd247ec89308db 0x19f421e490b8b82 0x153c13f490d8b86) (w 0x24460a78720921f 0x16fc37e86851149 0xa64313862b0b76 0x1b8c34048a585fe)) (q (w 0x10f448ac6fd1227 0x15242a7887b122f 0xc1419848a5914a 0x1b8c32a4919829e) (w 0xe8c48ec69d1237 0x242c2bc491f8936 0x1b8c313490b8c5a 0x18c38246278dfa)))) (q (q (q (w 0x248e37085ac9243 0x131426482030a31 0x7f410181dc924b 0xbb40f449278a32) (w 0x10f42a782809253 0x170c2dc867d0c32 0x5cc0e485fb0bfa 0x24b637185fe9257)) (q (w 0x150c0e4892f8d9e 0x1314264850302d6 0x24ce17289289263 0x248c33049358512) (w 0x72a491c3b3000a 0xb0c2b949378036 0x24e6136855d0556 0x15ea403c8070929))) (q (q (w 0x22241454805900a 0x24f61b389249277 0x198249fc25904f9 0x99414549418dc2) (w 0x251648686709287 0x251e33986ed0ca5 0x194444ac5c31129 0x252e13381e89293)) (q (w 0x15724a6c513098d 0x2546137894f8ae2 0xd940c1800d03d2 0x254e28984c5098e) (w 0xa624aac2cb0511 0x212c2cb495784b2 0x21de182887692b3 0x4fc09c82c10639))))) (q (q (q (q (w 0xb063fd86508273 0x242218ec5b70b69 0x131c0ee84c903fa 0x152c25b45b5830e) (w 0x19cc35884290b6f 0x7fc0f4495b8b72 0x1f7c14582890632 0x9ac2ae495d84ca)) (q (w 0x258619085a492bf 0x1a8424a49638922 0x259e3f189658e02 0x164a4b4c69b092d) (w 0x12544b5c5770a62 0x16ec34c86e90dfa 0x25b633e86810b86 0x1a8c342496f887a))) (q (q (w 0x3fa4b9c62b12e3 0x5cc0e440a18142 0x25de13581e892eb 0x125c2bd83250fc1) (w 0x16ec34c86e90dfa 0x10f433e86810b86 0x1a0623d85650822 0x255a4bcc5650aed)) (q (w 0x15bc2ae497b85fe 0x25fe0b984be92fb 0x1e724c0c85f092d 0x1c3a4c1c7a506a2) (w 0x14143cb4985812a 0x2626208843c930f 0x262e13f88650659 0x125a4c6c4010939)))) (q (q (q (w 0x8f4198498f900a 0x50c09b87549323 0x110c24d80c701b2 0x16ec33e869d105e) (w 0xe8c32886550b86 0x12441b7840100ca 0x26564b9829c9327 0x265e06c82590886)) (q (w 0x19624ccc50d0af1 0x2676301899b8d46 0x8f420081cd0746 0x26862998578933f) (w 0x268e3c689970ef9 0x44c2edc5c10bb5 0x269e03283a2934b 0x126a4d4c0c70221))) (q (q (w 0x136c2b049ab880e 0x1e4c1c3878e935b 0x10ac218841106a2 0x26c61a88428935f) (w 0x10c44d9c86d0ddd 0x1324281834b0aee 0x151c21549b5898e 0x16fc37786790af6)) (q (w 0x26de30d861f0b76 0x7824d7c9af0f2d 0x16b42d789b98c16 0x16b400249bb800a) (w 0xb2c3f949bd8b5e 0x16ec33a842a937f 0x15ec13f86ef0a9e 0x251c1cf49c1936e))))))) (q (q (q (q (q (q (w 0x251421549c38862 0x240433949458822 0x271603287429203 0x1ec24e3c065133d) (w 0xbfc4c849c98a0a 0x1db43ce878f02aa 0x272e02f81109323 0xe824e6c02d0321)) (q (w 0x1d9c3bf89cf80ca 0x1dfc1a8878693a3 0x2cc16a89c093a7 0x1e5c1a8878e93ab) (w 0x27661e2857693af 0x1cea4aac0a712a9 0x25dc15549db938a 0xd443ba49dd8372))) (q (q (w 0x277e4eb81b50eda 0x24e24f0c0b30ef5 0xb4006836b076e 0xa1a49cc4c5098e) (w 0x1f642ff49e384ca 0x9ac161855c8fb3 0x27960dc81e913ba 0x18b2302c5c10c09)) (q (w 0x279e14c862d8b82 0x324a4c2ff1291 0x6c40f449e984d2 0x27b625b878693d7) (w 0x27be4d6857512c5 0x1acc21880b313d9 0x15dc37785bb0cea 0x27c6282878693db)))) (q (q (q (w 0x1dd44f9c9cf0f61 0x19cc2dc86530a0a 0x27b44f880b30862 0x2cc32989d093db) (w 0x80c37589b50b72 0x24e428189e50aee 0x103c2a589ed0896 0x138426d804d06de)) (q (w 0x108c1c385650aea 0x111449c49d1836a 0x14143ba49398896 0xa0425889f293eb) (w 0x27c42a680b313ea 0x15dc281893913da 0x16fc32986ef0c3e 0x19d433c85b90b76))) (q (q (w 0xdbc4e884290ce6 0x15d427084db009a 0x6d421183870aca 0xcfc17985948963) (w 0x7340a1822d0a66 0x1bdc34e8603093a 0x19642e185bb0b7e 0x10041d186510caa)) (q (w 0x159428287b100ca 0x15d424885a508f6 0x27b620083a293a3 0x5cc3d889f380ca) (w 0x19d4215854f0502 0x16e42dd86530c36 0x27442bb86eb0dde 0x277c05989c10596))))) (q (q (q (q (w 0x11ec2b2819713a6 0x112c22289e493a3 0x274426284c90406 0xdbc14884b10696) (w 0x11ec1c384e109b6 0x225e05988968963 0x16ec30d873f0e7a 0x140c0b585770dde)) (q (w 0x11ec2b284c50992 0x18862e086208c37 0x10c40b5867b112e 0x159439e80b3136a) (w 0x274630d834b08f6 0x1c343b48251012d 0x13c03283c9079e 0x270c1b5814302a6))) (q (q (w 0x26d4200802d1196 0x1e343bd878f0166 0xdbc30d834b13a2 0x25e23d84230aca) (w 0x261c2dd86ef0aed 0x270a30dc9af0cea 0x5e43d8801b0802 0x16bc2d680050026)) (q (w 0x35406581e10c16 0xa6414e88970616 0x170c2df86230c3e 0xb6412c86710cf2) (w 0x2cc2b289c105a2 0xd4c3d8460b88f6 0xd443a5467986b2 0xdbc30584310e86)))) (q (q (q (w 0x186c23d80b3032e 0x182e23d85650166 0x10042dc86530739 0x27c44e985770dd6) (w 0x12c404b860b0efe 0x159427084db06de 0x26b438f847b070e 0x62c4f1409793de)) (q (w 0x182e1e6836a8963 0x131c264861b8046 0x6fa375c1870b6a 0x15742b981e71272) (w 0xdac20f8269076e 0x1314263802d001a 0xedc4924939809a 0x15d40df81e70ae6))) (q (q (w 0x26bc07989e4935f 0x3420f82690aba 0x26be264818b031e 0x250c0df81e30a31) (w 0x130c1e68431014e 0x16ec33a89af0696 0x140c37585770dde 0x108c27084db009a)) (q (w 0x159423d8575070e 0x61c49c44c3812e 0x136c04b84c3098e 0x15d41c3842309c2) (w 0x130e1a584c8812f 0x19d62a489b704fd 0x1bae4ea82d50166 0x24e62bb89b30855)))))) (q (q (q (q (q (w 0x26be3b681b50f1d 0xeca4dbc545096d 0xb840f449c38cc2 0x15dc401865293a3) (w 0x10042828351073a 0xdbc23d874b0e86 0x25e04b83870aca 0xa3c144818513d1)) (q (w 0x27a6423857e93ab 0x24ee2aa82bd1275 0x1a7c368c6d30da1 0x27c624e854313df) (w 0x25424fac3510739 0x60c00681e9083e 0x1bb42e949518312 0xb41b549f78c32))) (q (q (w 0x27ee3f6865293f3 0x1ec44fec23d12e9 0x72a4ffc76d0efe 0x1944f6865b0c0a) (w 0xa02500c79d0ed6 0x18643398a0391ba 0x17f2502c5b90c33 0x170436a4a078fda)) (q (w 0x26422e0c6410a86 0x95c236c78f08da 0x1604101855d13ca 0x1e72504c79d032e) (w 0x240c4ff446d88da 0x1dfc0c680b30502 0x27941368265001a 0x5ac0cb825708da)))) (q (q (q (w 0x17fc0e449e58f3a 0xbcc198863b0b76 0x8f40b581970556 0x13124ffc79d0eda) (w 0xa421681930696 0x1dfc3398289014e 0x18e42a782590b72 0x1e3c4c8846d03c6)) (q (w 0x15742c189ff037e 0x1e740aa8a0913ca 0xa22236c59f032e 0x281432949e58052) (w 0x1cea4ffc9f50166 0xdbc5008a05938e 0x11b42cf816b032e 0xe1c4d6844b088a))) (q (q (w 0x13426d84e10e3e 0x28260ff828888db 0x5fc134894f03d1 0x255c4758618929f) (w 0x23ec4f046198166 0x12ec2a5854d085a 0x16e431186730d62 0x27d432886530b86)) (q (w 0x1e1c17f86188d63 0x225a30cc6b10f2e 0x277c358c25911fe 0x18660cb861913a6) (w 0x1df44c189ff0f49 0x1dfa30cc4010c32 0x18643ce878f0d62 0x25444a78619832e))))) (q (q (q (q (w 0x1384026836f001a 0x6d40e1816b070e 0x62430c46b18362 0x70c0da86b1030a) (w 0x26b42cf844508da 0x1c7c1c3836f02d6 0x1866059828088db 0x1ac6068830d1001)) (q (w 0x1572475c59f0ac1 0x1cfa47fc2870b06 0x1c3a4a7c19711fa 0x1e7403081e9049a) (w 0x13c0ee822d129e 0xe7c26187a492a3 0x130e3ce840113ea 0x2754116801f03b9))) (q (q (w 0x195c2618929129e 0x254408985d70b7a 0x27524a7c04d06de 0x134494894f014e) (w 0x253e0aa87409253 0x9a4133800d1252 0x23fe02688ff04ae 0x175c494c6d30cad)) (q (w 0x130e08984c312a3 0xafc0a0808b0275 0x7a42b8855d058a 0x1840ee870f049a) (w 0x2cc3ab84c3009e 0x1e743c6877d0d62 0xd2c264874a8117 0x195c20089f5073e)))) (q (q (q (w 0x1dfa09dc5d70b7a 0x188c09d878f12f6 0x1cf209dc5d10b86 0x4ec089439f8166) (w 0x294138413b873e 0x27d412c8948814b 0x1c64385870d0802 0x13c09d44c38e22)) (q (w 0x221a09dc24d03ba 0x16f60ee82ff045a 0x9bc00680730e7e 0x7a42b8855d04ae) (w 0x136c0cb836f0276 0x1340d881b509c2 0x157416281e88277 0x161c2c0851508de))) (q (q (w 0x11be4a984c70776 0x65c237813b0985 0x23fc026894f0116 0x136c27081b50362) (w 0x19544fa413b86de 0x18ec3bf87870b76 0xbfc47e833104b2 0x161e4a881128987)) (q (w 0x1e5c03080b313ea 0x11bc261878f0ef6 0x22c09d8241080e 0x112c22288ff129e) (w 0x1340cb836f0892 0x6d41c5838709c2 0x22e26d88eb0362 0x21ea09dc9470859)))))))) (q (q (q (q (q (q (q (w 0x1bdc47d846f8a92 0x126c34c85c30c46 0x52435844c382aa 0x100420387108d63) (w 0x1c7c236808a910f 0x1da2045c4db0ac2 0x1d02236c78d138e 0xdbc50248ff940a)) (q (w 0xdbc0cb88fe928f 0x1c22045c08b0e3e 0x27b247fc06500c2 0x22a2c3c0650b0e) (w 0x1d62045c4db11d6 0x25260a18149027e 0x1d0a4a9c515098d 0xa7a045c08b070e))) (q (q (w 0x216c2e949df81a2 0x16a42d3800493c3 0x277e18689de93ff 0x22e04b808b0e9d) (w 0x25e2dc86730855 0x18022dcc7f50c2d 0x282e2eb8a058da6 0x36440788130881)) (q (w 0x21d42c9480f8822 0x152421e83d90d0a 0xecc0b986190936 0x16bc322866106ba) (w 0x142d385ad0b52 0x10b40288059019a 0x19c434c8113021a 0x2cc20885d10c2e)))) (q (q (q (w 0x1a16239847902aa 0x110a43ac9950881 0x188430c4a0d818e 0x31c17987de941f) (w 0x10ac4f0810c9423 0xdbc2b2896e9427 0x1d3c3a3841108f6 0x354088496f8116)) (q (w 0x285e0af833e942b 0x25bc50cc59f0e81 0x140b881ca92df 0xecc33085af0b5a) (w 0x13243d24a1b8a46 0x1d1a50ec16b02e6 0x287e059836f128a 0x1a1403483f90765))) (q (q (w 0x16a42d785c50cc2 0xe6c00285a70b5a 0x126c06680d7002a 0x1a640868113085a) (w 0x19f42e185d10ce2 0x5541b78411087a 0x287c23984790166 0xfe637185d480d3)) (q (w 0xcc42d3c10d0c76 0x1a603487468b53 0xa2406380a70219 0xccc17982cb0fbe) (w 0x170c2e886370662 0x1cec11e843d0cfa 0x5541b781b504ca 0x16be452873e8b5b))))) (q (q (q (q (w 0x1cf40cb836f0b5a 0x1c7c045896f00d2 0x158404587470822 0xe143a1406989b6) (w 0x16b64fb82808117 0x28022eac401123d 0x1df43d2845902e6 0x268a330c79f0ed6)) (q (w 0x1a43a246858b5e 0x268e227874692df 0x10f42218a110fd1 0x1eb2508c67d0dee) (w 0x271e3d08771138e 0x6d40cb89470115 0x257a045c04d071e 0x10cc4a3c1e90b02))) (q (q (w 0x5ac50e8953098e 0x1dac3be86611402 0x116404584590b3e 0x136c0cb836f089e) (w 0x26b44b7806909c2 0x22e0dc81b50e3e 0x126a219c0650ba9 0xdbc34245d58a6a)) (q (w 0x167c0cb83870e8e 0x1d0c20084c28cc3 0x167c0cb873f0e82 0x1c7c4d6808b0cc2) (w 0x6c449989d48117 0x1a16227838e8cc3 0x280611081b91325 0x24d60df82651269)))) (q (q (q (w 0x280441e88a50f1d 0xe2c4e389350372 0xdbc22c868507d6 0x227c2cf8069032e) (w 0x26b44b7808b009a 0x2842500c1c30e3e 0x126c23686990df2 0x10041c589c70986)) (q (w 0x55422c876d0d0a 0x1340cb836f0ed6 0x22c44f8a010cc2 0x1344d6859f12de) (w 0x8c006408b8e3e 0x7742ad82690872 0x27540bf81fb0516 0x106c006446d913e))) (q (q (w 0x227c145855d030a 0xee4246846d1296 0x113c22c838f076a 0x136c0d889d51276) (w 0x11b6026889f09c2 0x123604584910e76 0x1d1a1b3c3670991 0x6e422c87431326)) (q (w 0x1c7c24682230442 0xb4006448d889e 0x1a1603281108987 0x7fc0f482e10b49) (w 0x9944a185610512 0x227c236848d037e 0x22c26d804d0922 0x44a034c0690e8a)))))) (q (q (q (q (q (w 0x5cc0e542e1815e 0x1236227896e88db 0x1c7c24689970e8d 0x252e39f836f032e) (w 0x2522478c40111e1 0x31c08382f30746 0x1bdc32a84430fc2 0x1a742e185bb0cfa)) (q (w 0x1cea4a4c4950d32 0x19f42e1865113e6 0x264e1b780c70886 0x286a4cbc315026d) (w 0x110c2c9841901ae 0x19f437b8603087a 0x194432c85c30b7e 0x265c3a8806513e6))) (q (q (w 0x252423e84751326 0x15940cb836f0802 0x50c0a487470e86 0x1341c783eb07ce) (w 0x212424d45bf8922 0x4424a4c4430def 0x10cc39d499392a2 0x113c22c85bf0e86)) (q (w 0x6d44b7871f06de 0x4fa219c7411296 0x1d940638143062a 0x1a7441784430936) (w 0x19542e185bb0cfa 0xf9c20089f30ca2 0x1f1c1c787b507d6 0x1ea43bc844f08b2)))) (q (q (q (w 0x1c7c026836f0866 0x252c0da896f0116 0x1d6403287508867 0x106c136855c8b77) (w 0x16fe04589628837 0xbcc063813f0ea5 0x165c221882f0286 0x1a7437e86830936)) (q (w 0x195432b86e30da6 0x1d9c2b2840113e6 0x10cc3c1878b0efe 0x22c38f836f0b7e) (w 0xe2c1f583e700d2 0x28409f408b870a 0x5241798753027a 0x110c4a488190286))) (q (q (w 0x1e0c3bd80d90802 0x22c0da894b0efe 0x1a438f804d06de 0xe141c583eb07ce) (w 0x26943524069935a 0x1a4246838e8117 0x1a64b78459009a 0x218424e40a188b6)) (q (w 0xe741a589308867 0x1d9c4fa823d0f0e 0x1dec37c81b50ca2 0x10f420088a50cfa) (w 0x1e0c2cf84110efa 0x65c44887810f16 0x115405084e106de 0x126a246c06909b6))))) (q (q (q (q (w 0x1c3434c80950286 0x19f402780630df2 0x1da44c48401133e 0x16fe45287910f1e) (w 0x9447b82570515 0x254048814300fe 0x267c02780630e2a 0x16fc45e87710f26)) (q (w 0x26122dfc46108aa 0x126c02780630286 0x1be4328869913da 0x1e744c484010cfa) (w 0x16fc3cf876b0f42 0x24d40f1821b0372 0xdbc0cb859f0cc2 0xe3c1f583e3076a))) (q (q (w 0x134410846108aa 0x284246874f00d2 0x1a2050c4db0ac2 0x1a0c4c4448d88aa) (w 0xd441ce86570da6 0x170e038808e8b7f 0x131c4a98421128d 0xda41b5802d0012)) (q (w 0x24210855c86d3 0x14540f4819104d6 0x195e26284c90b02 0x1d2c44684010b7d) (w 0x27d44ce89fc8b7f 0x1dc447887a10f86 0x195c2df836f117a 0x9cc3a7859f06d2)))) (q (q (q (w 0xe3c1dc83b50372 0x6d4270848d009a 0x136c0cb836f0142 0x31c08f45bf80d2) (w 0x1a0c24d84430286 0x29c37186d30d3a 0x25d449585ff0c02 0x100411e87bb009e)) (q (w 0xda43cf8657133e 0x1efc3db876f0b3e 0xed41dc85bf107e 0xdbc0cb848d071e) (w 0x6d40dc8273009a 0x136c27080690142 0x1a2050c4db0ac2 0x1a422d80a108c2))) (q (q (w 0xda64e684c48143 0x138631186f90bf5 0x1d1c1b781970b5d 0x20a2050c48d0142) (w 0x28642b0448d861a 0x1d3c26d80a10b5f 0x1b9c30481e08143 0x16fe23d874489b7)) (q (w 0x1d1a2ffc5050aed 0x1826034860188aa 0x11ec2b2896d1311 0x2841b786090c47) (w 0x182622d87448143 0x1572034c0a100d2 0x15e2050c2c7058a 0x1252163c50d05b2))))))) (q (q (q (q (q (q (w 0x25cc22046579092 0x1de637985fe8cc3 0xbc23c1c2e713a1 0x79c178478b83fe) (w 0x226429d42f183c6 0x149411887938b26 0x20a64fc84c68f8f 0xe82417c3cd098d)) (q (w 0x26cc2144861933a 0x732478c3510afe 0x169c19948f7925e 0x24ae37c86ae8b4f) (w 0xaaa497c3050b2d 0x153425c493181d6 0x44a4a5c281128f 0x258e03281cd1416))) (q (q (w 0x25b61c5838508c5 0x14ea4b7c0650399 0x152c26948e191c2 0x9243c149738882) (w 0xa1a4bac3470686 0x3124c2c58b0982 0x7e41434997813a 0x267e0fe858b0aaa)) (q (w 0x1bf24d2c51d0b25 0x21442f949ad8dc6 0x271e0d6885183c2 0x27360f181e5063d) (w 0x274627784a909d1 0x2756004800701f9 0x15e4479c8f30d65 0x27944f149ed897e)))) (q (q (q (w 0x215c21649e584ca 0x3cc006485786a2 0x27e62a2857693eb 0x28063f288450855) (w 0x2846032805f0e21 0x10b250dc6a30d85 0x221435d4a1d9306 0x129428284d50af2)) (q (w 0x136442a84408d77 0x196650d8658910b 0x7941338193050d 0x287e37686bc9437) (w 0x2886025804d0559 0x14ba511c16b051d 0x27ec1d04a2587d2 0x149c294889c944f))) (q (q (w 0x28ae2a584d69453 0x1b3a516c4a909cd 0x1afc29d8a2f8dc6 0x1b8c37e85929463) (w 0x15940cf84d90d7e 0x1b2c2a04a338a3a 0x28c651884d4946b 0x147435d4a378a0a)) (q (w 0x211422046bb8aca 0x28e62088375103e 0x28de252851d146d 0x134a51dc7ef0a75) (w 0x15142694a3d8a3a 0x10bc4d9857c947f 0x1aca217c3570a1e 0x22fc25b46b38dc6))))) (q (q (q (q (w 0x26b64d686be917f 0x19ca360c6d30d81 0x3b40e04673943e 0x287e15482ab0436) (w 0x1f82520c5050af1 0x14144f64a4385e6 0xe6c25f49ed86a2 0x1ad636986b4948b)) (q (w 0xa2c14482bb0f15 0x195651786548da7 0x18c20283a50a86 0x28be10d83468f17) (w 0x291e1738783106e 0xd0c1a4824f106d 0x924041822a9493 0xb9c3c18a47106e))) (q (q (w 0x155414440839492 0x65c1b784e88457 0x292e0dc82a8948f 0x7a2515ca2b0881) (w 0x24543f24a4d861e 0x7c010828e949f 0x288e0538a2294a3 0x19f2529c51d0f79)) (q (w 0xd4422084bb1256 0x22ca33ec4a506ea 0x293c3f148b3843a 0x99c459492b81be) (w 0x29561a48289051e 0xe9252bc559050d 0x10141d24a598696 0x29762ac828a94b7)))) (q (q (q (w 0xe9218ec31d0009 0xbcc1a14a5f80c6 0x6f41564a618596 0x299615d831e94c7) (w 0xa2a533c305104d 0x8941544a69831e 0x1f7c11082ac94d7 0x15c40f48a6d84ca)) (q (w 0x150432a83a294df 0x1352538c4050a3a 0x29b45324a73894a 0x28241454a658fbe) (w 0x29d609d83a09413 0x29de0cb82f3055d 0xaba320c6430c81 0x129426b4a798436))) (q (q (w 0x245421f4a7b86ea 0x29fe2b2892f14fb 0x2992540c1f904a5 0x9941448a6d12ba) (w 0x2a1611f87049507 0x2a1e28e83751109 0xd1a544c23f0e21 0x312545c161106e)) (q (w 0xaa2546c00b000e 0x26b42cc4a8f8092 0x1afe37186be9523 0x2a4e17582e303d1) (w 0x29e61898a79068d 0xaba500c4111401 0x15944f64a95862a 0x178e32185e2952f)))))) (q (q (q (q (q (w 0x191a54cc565125d 0x25061ae83b31282 0x220e54c83051105 0x29561748a550685) (w 0x2a6e3b180df0f31 0x2a763da83510fa1 0x2a7e01282010325 0x238a052c2c50149)) (q (w 0xbb44cf42c580de 0x267e0af8a4891c7 0x1e2a217c47f085d 0x57c041478b847e) (w 0x2576536895c8107 0x122d9c5b30009 0x16c400245ab8b56 0x78630381e0800b))) (q (q (w 0x98a10cc6110431 0x19741d942638c2a 0x181e32f83b28b63 0xeca308c6630765) (w 0x199c1d946158cca 0xf8633483e08767 0x11aa32ec68908d5 0x1aa4253446b8d16)) (q (w 0x198e35684a68cbf 0x129a332c6a7094d 0x1b642a844a78d56 0x19a636d85508ccf) (w 0x1542344c6df0aa1 0x1be42f045518dba 0xf8637c83e08bc3 0x199a32ec6ed0cb9)))) (q (q (q (w 0x1b8c33446678dda 0x176635185d88cd3 0x78210cc6430431 0x1b942d841e18dca) (w 0x16ae37385aa8b63 0x1992303c6e70c0d 0x1b842e546438dce 0x17b637085ec8b97)) (q (w 0x191a2fac6e10be9 0x1b8432546478dc2 0x98e37082628c97 0x1232fc6e10cbd) (w 0x1b2430840058d92 0x177634b85dc8c23 0x19322f3c6970bcd 0x1a5c336464d8d2e))) (q (q (w 0x19b634b86928ccb 0x18522d9c6970b65 0x18d42e346158d2e 0x17c631a85f08b8f) (w 0x17e22efc6350bbd 0x18d431945f98c6a 0x17a631a85e88c67 0xaba309c6350c25)) (q (w 0x53c43b463593ba 0x16d627e85b48d17 0x9f2349c1731295 0x26ea34bc173114e) (w 0x64a351c25d04b6 0x1a9e1458a090042 0x1a5e45a87ed0d2d 0x9f2354c7ed0971))))) (q (q (q (q (w 0x1bbc31086b3128e 0x5cc28285790dea 0x1ab60da84e88d57 0x1c0c364c62d0535) (w 0x145c102858c8db3 0x1b7610e82548db7 0xb140ec81f90329 0x26f236fc1b709f2)) (q (w 0x10fc221841906ee 0x1b8e28e87888dc3 0x1b9613281850515 0x1f9236dc6db0b11) (w 0x1ad425c46e79032 0x151437cc61d0ddb 0x14140b986ab04fa 0x9241278a4c90ef))) (q (q (w 0xd1a453c3490686 0x229c54982490626 0x1aac2a48876928f 0x21de0aa898c8d57) (w 0x99c4a5c029050d 0x8740f489dd9436 0x29541a4834311c6 0x200c4fc84b89437)) (q (w 0x104c49149f98fda 0x10041d24a49882a 0x2a861748740949b 0x1d0c4ed83511499) (w 0xffc4f849db8e8a 0x5ac25d49f18a0e 0x10a4053854b051e 0x80c28b4aa38862)))) (q (q (q (w 0x216c3f68aa2954b 0x2a9e1e88aa49547 0x22d442d88dd04fd 0x16340fe88aa91bb) (w 0x19d44e048ab8b22 0x66c0d089ba8ceb 0x27061748a1a8343 0xa2401482030325)) (q (w 0x16442c68555050e 0x2aa60cb81c89437 0x2aae13389dd0511 0x2ab6127824903d1) (w 0x1352557c0cb1379 0x2ac6252851d033e 0x2ace1fb83ff0765 0x166255ac56b0b25))) (q (q (w 0x67c5394ab78a6a 0x44414b81cc9573 0x78431782de9577 0x2af611e833285bf) (w 0xeca55fc5db0da9 0x2ab43864ac188e6 0x18142ed8aba9587 0x2b16352849a9577)) (q (w 0xe407280050b9d 0x4440e680b10156 0x39630285db0226 0x144630a86c70a21) (w 0x2c405580d50639 0x432363c1130222 0xc72563c0cb0156 0x2b1c363805900a2))))))))) (q (q (q (q (q (q (q (q (w 0x2b26559849a958f 0x212c24b4acb958e 0x2b3e23988d5159b 0x150428385230765) (w 0x2acc34f86d10a86 0xa6a565cac71596 0x2b4e0658ad184c2 0x3dc56ac3150555)) (q (w 0x125a56cc26515af 0x11c44684adb88e6 0x2ac064810c95bb 0x162c1e885168193) (w 0x93c12485711156 0x208c3f4842a849f 0x125c34d869910b6 0x2b7e2a7829a87a3))) (q (q (w 0x2b2a570c51b0a81 0x2b2e567863b07f2 0xcfa4f8c47913e1 0x142e64ae3955a) (w 0x2b9618685988b9b 0x150a51ec4a51479 0x11e444e4ae7896a 0x165c24a85230ada)) (q (w 0xe92574c8d50b32 0xa72575c06506a2 0xc5419f4aed833a 0xffe1ff849c95df) (w 0x442184c3090b2d 0x2aba067c051019e 0x2bc614e8aaf81aa 0x1a643168823102d)))) (q (q (q (w 0x141425b48178d4a 0x2bd62b28a4095e7 0x2bde0f0862f05b5 0x27e6282847b13f1) (w 0x2be605880ab1379 0x25e257dc5690af5 0x3e44fa49798a0a 0x834107859493eb)) (q (w 0x2bfe00c84be95fb 0x98e15c82631371 0x2bea15cc1ef0afd 0x173405c4afb859e) (w 0x173601d84d68173 0x2c06107820b14e5 0x2c0e02c80b10225 0x22c2582c2e90e9d))) (q (q (w 0xe42e64b0785d2 0x2bfe0ba8afe8b9b 0x1212584c2e913c5 0x18444de86910156) (w 0xf1c25b4b0b9386 0xe1e1c384e4878f 0x1622586c2cb0659 0x26dc2bc4b0f8a06)) (q (w 0x2c461f983a2936f 0x2852589c0990171 0x1642d94a1580a2 0xae60f882b8962b) (w 0x2c5e0ba8059039d 0x73258cc5d90219 0x73a58dc5d7140a 0x165a58ec1131416))))) (q (q (q (q (w 0x12d42bb4b1f85e6 0x2c8e2b685949643 0x2b6c06780c91245 0x8d430640c99606) (w 0x24741d240cf845e 0x241c0e6491d8936 0x190419649078662 0x2c9e2098428964b)) (q (w 0x163a18cc31903d1 0x11bc14d4b298ae2 0x18dc237c7fb1046 0x24a41d24b2b8662) (w 0x67c0e54b2d8bae 0x23ce47984b6965f 0x2cc628783bd0aee 0x164a599c30b0c19))) (q (q (w 0x2b343f04b358a36 0x2b1c3fe8ad2959b 0x2b1e4e183b3137a 0xfe44f2863b1619) (w 0x3e40798111001a 0x277418f40f3818e 0x1f7c5368a8314ca 0x278c4f2819281f3)) (q (w 0x44c50581ca863f 0x29961a583a093bb 0x17ea586c565131d 0x208c2ca4895912a) (w 0x126c1ed8832966f 0xd3456383f3123e 0x276a563cacf0cf2 0xbcc198863b1236)))) (q (q (q (w 0x8f40e180f70fbe 0xfe435080c89673 0xcc4291863b0c7e 0x2ce42dd8305118e) (w 0x4422ddc7ab13e2 0x282e0e689f19416 0xaa43ef8197018e 0x65c1564b3984ca)) (q (w 0x2ce417980f3120e 0x3ce3c8823d04ca 0x65c1fc89a90559 0x26a619889070c76) (w 0x8f41328b3905e6 0x3945624b398f1e 0x22b2072c23d0802 0x394182823d0802))) (q (q (w 0x8f422785ba81cb 0x1943d8879d0f1e 0x2ce43ce45bb8386 0x3ce22780f2915b) (w 0x3cc59cc44f0f3d 0x100448e40f38b76 0x3cc07289831677 0x2642072c5bb115a)) (q (w 0xa440e182ff1596 0x2c4a079c79d047a 0x44408980f3162e 0x18ec0ce83f9125a) (w 0x8f417f8991120e 0x70c13987b10f3a 0xcc2079c9c50522 0x126c35286411576)))))) (q (q (q (q (q (w 0xd4448e45bb847a 0x1e94227879f115b 0x271407984010b76 0x89c3c140e581ca) (w 0x57c4cf808312ea 0x3ce23d83d08107 0x322ddc44f0e89 0x11ec404490793ca)) (q (w 0x1eac3da85651392 0x26463ed849a92eb 0x155c27449c58226 0x15944034557889a) (w 0x2b2e23d879a9577 0x141423d84011575 0x216642c86989577 0x44c04c803b0171))) (q (q (w 0xd5435285db0222 0x247424d891f06a2 0x2b1a59ec2730802 0x18c43cb82db060e) (w 0xec05389bd1162 0x176c08881130132 0x19e4352850d0596 0x126c48f8809131e)) (q (w 0x10042b2847b123a 0x19459e87bb0fa2 0x9cc2cf844f12ea 0xd4459d42db8642) (w 0x198c12b86688c63 0x29c212831d0512 0x44408980990076 0x1a9434e82cb0bb6)))) (q (q (q (w 0x126c48f898f0cf2 0x10042b2847b123a 0x162a212c6310fa2 0xa241478555154e) (w 0x176c08980a70c63 0x286c23884970d4a 0x16ec266842505d2 0x15843a1850100ca)) (q (w 0x3960e180e505b6 0xb6e23d850512b5 0x1d3c4ed83510ca6 0x113c3a187450e96) (w 0x3940e1894f0b3e 0x1d640418710884b 0x1d6c04187128cf3 0x25d60a4873892b7))) (q (q (w 0x73c0cc816f15d1 0x1814411869f12de 0x2bac32d86511252 0x1c624edc40100ca) (w 0xbcc4ed47198106 0xd0c555822d1586 0x194c16d8b050692 0x100438c835115d6)) (q (w 0x19e44ad897515b2 0x54c212844f129e 0x70c07281430292 0x18dc3fd829a81cb) (w 0x1c662b38576884b 0xb5c28689e90665 0x11be17f846e8a1b 0x13a42728225037d))))) (q (q (q (q (w 0x25d642e843092b7 0x231a4edc2ff1655 0x8f428e89e9860a 0x125c42e842a958f) (w 0x252e4a5828895d3 0x239a595c2030b1d 0x71429d48e78aca 0x71636884b914e6)) (q (w 0x1bf437f87ed0d7e 0x12942b285930df6 0x2cf62828b3b8a3a 0x1aec3a74b3f8f36) (w 0x216642c84969683 0x20225a1c5650a3a 0x3925a2c47b0aca 0xc6c52540e588a6))) (q (q (w 0x3960728746968f 0x27415480490019 0x2d2e1f2852e9693 0xe0a5a6c47b0fcd) (w 0xfcc24d4b4f8c9e 0xe74029838296a3 0xdbc1ce4b53874a 0x2d5e0d782a896ab)) (q (w 0x10825acc2d50af1 0x173c0714b5b8146 0x7403f4005800a 0x20b200ec093012a) (w 0x1bea03fc51d0aca 0x15943c940e38cce 0x159447045cf8a3a 0x2a4c1a147938a0a)))) (q (q (q (w 0x1502470ca79105b 0x143c2be4b5d8da2 0x29c61ba8a708afb 0x10fa5afc5030995) (w 0x125c34c8b618fea 0x2d9628184b696c7 0x13411284e30381 0x147c1b984d296cf)) (q (w 0x2da618288ae8a3f 0x232a5b5c0bb0019 0x151c5b14b6d86a2 0xdbc2724b6f931e) (w 0x27fc322835c96e3 0xa2c504819286bb 0x14942b6889c96e7 0x10f42cc859707b6))) (q (q (w 0x139a5bac7f51046 0x126a034c4e500d2 0xc6c4984b77829e 0x1f5442289b096f3) (w 0x13bc25484c496f7 0x29aa5bfc50316fb 0x3d40064a6b844e 0x114c3b64b8181e2)) (q (w 0x2e160de89d09707 0x2a3e1328a8f0fbd 0x1a2c34c854716c1 0x1240e0468b8936) (w 0x2d265a482aa8093 0x1a25c3c959092d 0x15825c4c4ef0952 0x148c2c94b8b89de))))))) (q (q (q (q (q (q (w 0x33406b831c971b 0x270c1d986e1171f 0xdc443983e09723 0xf8641187f50a46) (w 0x110c439c85509a5 0x2bce2528af29727 0x14e25cac85509ad 0x14744d288999132)) (q (w 0x12941a888c0972f 0x2b8e0af8ae29733 0x25ca093c1270281 0x22ca0a0c7f511a6) (w 0xe8a4b9c9e3061e 0x22fc2164b9b8ca2 0x251e0b38946973b 0x10c25cfc411150d))) (q (q (w 0x129425c4ba186a2 0x11d420b8b629747 0xb5c15c8332974b 0x2e9e06c84408573) (w 0x9fa5d4c4a90ab9 0xbfc14d4bab84b2 0x2c6658c861e975b 0x2ebe31486c109ad)) (q (w 0x20625d8c1550219 0x26842ca4bb385fe 0x146c5c449a18656 0x2ede2cf88a0976b) (w 0x19425dcc8b704fd 0x188435c490d921a 0x1b5c30b827e9777 0x56c03c811e977b)))) (q (q (q (w 0x2f0646e867e977f 0x15425e1c23b0661 0x18841404bc592e2 0x2f261e68516978f) (w 0x1fbe25b87ef0a71 0x2f2e1d087f7174d 0x26aa452c19f1149 0x20dc19f4bcd82a6)) (q (w 0x2f460a3832c979f 0x1322103c2070a31 0x2ee42164bd38952 0x266616b89989773) (w 0x3645d6c2591759 0x2f5e102851897ab 0x1502243c4870db5 0x21342cc46db847a))) (q (q (w 0x2f6e4f0810e97b3 0x7625eec1b703b1 0x11c45874bdf836a 0x9e43334be1896e) (w 0x2f960da82ac97c7 0x2f9e0c380bb0515 0x6425f4c5f50359 0x4941644beb8402)) (q (w 0xb260c38942824b 0x76221bc4370991 0xa725f6c4f900ee 0x87c2974bef9036) (w 0x61c133828697e3 0x223e122888e97e7 0x2fd6183830b1139 0x21625fbc4a90d59))))) (q (q (q (q (w 0x2fee23d8bf98aca 0xc72488c1551221 0xa6a5fec0ad016a 0x1fd43fd80d91036) (w 0x3006316867a97ff 0xa6014801f03a5 0x29520e9c6a304fd 0x9340eb46a38b3e)) (q (w 0x2fda039c0730302 0x2bb40be41d789e6 0x26e42d985ed01c2 0x7d42bf4bf78c1a) (w 0x200c45a82d904fa 0x15fe1eb838083eb 0x18ac601c9710fc9 0x19f6208867c980b))) (q (q (w 0x19a633486fd0b2d 0xa2603c36f0885 0xc4c5ab402983f6 0x302e1a884ba9813) (w 0x30360c2801f03b1 0x10fa516c1b91459 0x17c089487190e2 0x304636084d4981f)) (q (w 0x14ba4cac995087d 0x87c5124c1387de 0x2a4654884d4982b 0x305e17f86270b29) (w 0x207a60cc5651349 0x5745e74c1b88f6 0x30761f4838e979f 0x146c29c4c1f89ce)))) (q (q (q (w 0x308e28d88689843 0x2902612c26b0551 0x309e2b286d70dd2 0xffa468c2cb11a1) (w 0x188436243ff88f2 0x30ae2b586669853 0x19d2242c3bf0909 0x58c1a44c2d88f6)) (q (w 0x30c6165827c985f 0x81a619c9ad1349 0x1c36f420787a6 0x1b7e1df8b3087a7) (w 0x251a4f4c14f13d1 0x8e428649478b42 0x2cc61348be68a1b 0xf821e9c06f07a5))) (q (q (w 0x2c06243e187ea 0x2ff4560842897cf 0xfec1f980551492 0x2b0605a839d0742) (w 0x30d623984790765 0x248650889210e55 0x26ea5f1cbe30859 0x83415980990b9a)) (q (w 0xa740e4828104fa 0x18b4302862112ae 0x9f261bc19f04b2 0x188461b81c903de) (w 0x30de0cf82590c0a 0x2c0410a88950391 0x16ca44acab9033e 0xa7400c85cd0132)))))) (q (q (q (q (q (w 0x1fb43fd82810976 0x9642fe85fb116a 0x17360cf8173094a 0x964310886b186d) (w 0x1ae429984b890d7 0x72c0e486b990d6 0x12940cf860d0b9a 0x2ae40b98259112a)) (q (w 0x72435c8ab88b9b 0x1ae6252819f0396 0xacc4dc8a290cbd 0x1f842c981f7042a) (w 0x199c32e87010aee 0x1f9433f89711006 0x104413080db0136 0x85415989b88137))) (q (q (w 0x15dc3f0859303ee 0x19fc4b888030e02 0x27fc1bb80e10882 0x2cca2e5c5c90b96) (w 0x15dc3f081f70566 0x19fc4b888030e02 0x15dc0fb89b88cbb 0xacc18586d70dd2)) (q (w 0x9dc05b465f852a 0x197c2cb86fb0cce 0x197421e83750cc6 0x3644de85b3063a) (w 0x11aa2e5c5cb01c2 0xacc29186150242 0x1c042ee87e10b26 0x1f944b889130cba)))) (q (q (q (w 0x24ac208809b0b96 0x26e1a6835306a2 0xa5418e86630dad 0x1f841bb837501b6) (w 0x1fd4411843d087e 0x15ec04d842a8243 0xd4c09086e90ce2 0x198a04dc41106a2)) (q (w 0x7dc2a8860f0a0a 0xdd414a82b30616 0x10fc3f085770af6 0x1fd441186f3087a) (w 0x26c2148671119a 0x5e4140409b8822 0xa5645b82848243 0x2fba235c0d91401))) (q (q (w 0x2e9a2e5c7fb0fea 0x1941ba810f1026 0x2ff461a45dd81b2 0x12ea32ec9b1085a) (w 0x1f9232fc2811776 0x23ba409c10d1026 0x13f40ea486b817e 0x22de06c8a38912b)) (q (w 0xa6615982b50531 0x134a51cc06d0019 0x36408744d386ea 0x1b40d981d89573) (w 0x2cce1bd89229603 0x2eee3f2843d019a 0x12da61bc3750881 0x30e62a5834f0a0e))))) (q (q (q (q (w 0xd741d984770851 0x98414e4c3b863a 0x27642144c3d81b6 0x2766401885b08fe) (w 0x2de4ff85c9016d 0x1c1a2e4c3711311 0x1f9261fc739029a 0x212623d84951092)) (q (w 0x36406d80e1016d 0x82c10985409883 0x2e362a38b8c9887 0x14e42a081f10a21) (w 0x311e42689a4988b 0xbfc12c84250655 0xf14284889c884b 0x21c21e2c4bb0972))) (q (q (w 0x34c21f4c4981a6 0xc7432783809897 0x1fc612d87f0989b 0xefe24d83bf092d) (w 0x1cba5e8c30517a1 0x1f3a627c44f08b6 0x652628c4f709fa 0x11543964c53939a)) (q (w 0x53c4c54c558f6e 0x6a262bc30511b2 0x4ba2fbc5b30bee 0x2ff4091812d006e) (w 0x177c3468485015a 0xefc1ec83b30b62 0x18dc2f084970936 0x53c196863f0d42)))) (q (q (q (w 0x15b446a87e10b32 0xde62b83050b2e 0xab2091cc4f18a9 0x13cc273412f901a) (w 0x1c0a1ecc4a9036a 0xc1401b8485964a 0x14745484037829e 0x16cc2f745df894a)) (q (w 0x17d40d345e182fa 0x100446f48d59372 0x31562008540964b 0x204a62bc47315d1) (w 0x9dc05b4c5981b2 0x12bc04c803b0cce 0x15dc21e87e50032 0x244c21584290af6))) (q (q (w 0x1bec37e885b1006 0x12be208856510d2 0x316e1f983710739 0x3262ec1730501) (w 0x13e416281db00ee 0x76c01081d498bf 0x318e2aa858898c3 0x139a632c0b30e89)) (q (w 0x12da633c55909f2 0x1a342404a27944e 0x5c2f04c698b62 0x198a2f0c27d04fe) (w 0x31ae1ba837717fa 0x31b60db838d09d1 0x25da637c099016d 0x25de15782ab035e)))))))) (q (q (q (q (q (q (q (w 0x248a638c0bf14d1 0x5cc5a64c73869a 0x96406c829a969b 0x10e021838e98eb) (w 0x192e4e1864b0701 0x255a04dc5650135 0x15944084c77833e 0x1e4a63dc82318f3)) (q (w 0x51408847938a3a 0x31f6059810e828b 0x134a63fc5db021d 0x7dc2e64c818a9a) (w 0x96463b827d060e 0x17ec46987fb116a 0x5cc2fe87ed0972 0x12415545cd894a))) (q (q (w 0x240c13e40498552 0x321606c85ca9907 0x732643c0d90885 0x19452c4c8980be) (w 0xac41b78a0c94b3 0xda61b484c6941b 0x49a645c0db087d 0x2e005804b008e)) (q (w 0x11e21480191881 0x49e0aa80d913b5 0x276e228845d071d 0x323618281470661) (w 0xcaa647c2650551 0x11ec375486590ca 0x324e18e864e9923 0x28ae1bf80e11455)))) (q (q (q (w 0x15da64ac1550661 0x11322b3c56708ee 0x73a46bc0f711ae 0x9ec1994c9780ca) (w 0xd442088b9c9933 0x1b642cc4c9b8166 0x36417f8bb31036 0xa6c04c85e0993b)) (q (w 0x69412c8c7704fe 0xb544bd89991482 0x1c0c310862d0aca 0xbfc63c86fb1006) (w 0x327e20088529333 0x712650c16b0509 0x1bbc37888d30d66 0x28f20e2c4a50dd2))) (q (q (w 0x31ec3574ca386ea 0x3645cf4ca59746 0x152c2694ca7833e 0x1bf448986bf0faa) (w 0x5246234ca990d2 0x32b620084949957 0x290429d83231021 0x1b0440186cb0dfe)) (q (w 0x147428286bd11a6 0x2cc46e4caf8aca 0x12dc4fd839c9963 0x1424283889c93f7) (w 0x1b6640d86d89967 0x36443e8cb59032 0x26cc4d84cb785fe 0x269265dc5771973))))) (q (q (q (q (w 0x32bc51e4cbd922e 0x152c35f84d2997f 0x14744d28cbd0dfa 0x5cc13e4cc186ea) (w 0x22e045898c9987 0x331663c887f0655 0x26e2663c3510859 0x32c0864cc9955e)) (q (w 0x333612d827c9997 0x2c4a667c5270b25 0xd4446e4b138032 0x11dc5934cd18166) (w 0x8d40e74b2786a2 0x2ac087423582de 0xd6425d4cd3819a 0x2e3421e4cd582ea))) (q (q (w 0x65c1544cd787ae 0x336e291854099b3 0x1fc266ec0650749 0x6744de4cdf8566) (w 0x11d45594ce19372 0x15e2671c4970936 0x2274672c56905a2 0x1844348848299cf)) (q (w 0x1272348c3c30c23 0x21440d44ce988f2 0xc0c17c860c90a3 0x276620889d899d7) (w 0x1352676c5f30351 0x14744d28cef8a8a 0x78431782dc99e3 0x28ae0d28a2a83c3)))) (q (q (q (w 0x2b04213839b0929 0x2a8e1a88aa299e7 0x26525e1c1571785 0x35c0874cf584b2) (w 0x16cc6754cf780a2 0x324e649857e99f3 0x110267dc35d0851 0x33f65c7831d06fe)) (q (w 0x10a267fcceb0b31 0x120a1e3c357078e 0x2c9c1c046958d2a 0x2c9e18e864f0766) (w 0x6b2680c56b0dad 0x340e0e581cf0416 0x72a682cb8f1869 0x168450d4d07807a))) (q (q (w 0x158c2c94d0985d2 0x311628e8c449a17 0x32686c23d0399 0xbfc2ca4d0f831e) (w 0x541cc835c9a23 0xb4c0bb82848733 0x345619288d89a27 0x2ad41c084cf0dad)) (q (w 0xe0641183b108ce 0xdd40cf893706b9 0xdc449144678732 0x16841a4493786a6) (w 0xadc36b4d1785d2 0x33c453b88ae856f 0x34660de84e894ef 0x2c7e2b18b1f0555)))))) (q (q (q (q (q (w 0x346e187831303d1 0x5c0e74d1d8556 0xf6c29c4d1f8022 0xb4c1424d2187ae) (w 0x15b41844d2382da 0xf6c2b583b28613 0xc621edc5990b2e 0x349631a83198636)) (q (w 0xd3449b8c6b1a01 0x31ae056841106a2 0x5cc12c816d1015 0xc7459386629a03) (w 0x15b415985969a4f 0xdd430a84a69a53 0x8c44dc4d2b86e2 0x11dc4e14d2d846e))) (q (q (w 0xb446664d2f88fe 0xbdc18089b8999b 0x10b41e1835c85ef 0x15242bb4d318856) (w 0xa5e14b832a9a67 0x34d61a68377126d 0x72a683c0351a0d 0x341c22080390062)) (q (w 0x2fae0128bea9a0f 0xe8213ac2750dad 0x136202ac37700aa 0x36c5684d37833e) (w 0x34e628a819095a3 0xada69dc25f0dad 0x26400242b784be 0x34ee2b48d3a9a7b)))) (q (q (q (w 0x183269fc23d0a85 0x57c3834d4185f6 0x211461b4d438e82 0x1d240b08738908b) (w 0x351e0d787829a8b 0x1ce26a4c1610685 0x6240ec4d4b82ba 0x1dec05987269a9b)) (q (w 0x35462a4827c9a9f 0x354e11c85090a85 0x198a03cc0790e21 0x13cc5e94d558c1e) (w 0x17840f6832a9aaf 0xb4c3064d5984fa 0x3c40064d5b859a 0x357e1bb84409abb))) (q (q (w 0x1cca6b0c39f0e3d 0x1faa6b1c7870166 0x357a205c40b070a 0x56c3834d6581c2) (w 0x8b45704d678e72 0x1fac63084eb07e2 0x12fa3f5c1b509f2 0x61c6ab4ae18a0a)) (q (w 0x35ae0b087549ad3 0x357a6b6c1d70f4d 0x61c4f14d6f81ba 0x34f605a8d3c9ae3) (w 0x2f926b9c01b1a61 0xd644914d7584da 0x35e629085409aef 0x1ab26bdc26517c9))))) (q (q (q (q (w 0x35f627c8be50ab2 0xeca6bfc2110351 0x2b6c1df8b8f07ae 0xf5e08180b10936) (w 0x1e526c0c1b50551 0x8ac4504d6b9ad6 0x3a408f422b85d2 0x92c41b4d8380da)) (q (w 0x361e10981a89b0b 0xc72639c35318e5 0x10b46c4c0ab0162 0x363629285949b17) (w 0xe826c7c0750019 0x198c6154d918062 0x216c25283c69857 0x61c5e94d938fda))) (q (q (w 0x26942b5861097a7 0x28941ec4d9586f6 0x9cc6b04d9783ae 0xdbc0eb87629b33) (w 0xcaa6cdc441186e 0x149429d4afd95fa 0x2d44de8d2e9b3b 0x367e2168429015a)) (q (w 0x7526b6cd6d1439 0x270a6d0cc61032a 0x69a6d1c1a70bea 0x7cc0be41a78422) (w 0x255c6c3859882fb 0x31cc18e8c2a9b0f 0xd72615c35306a2 0xa041e1801b0966)))) (q (q (q (w 0x215453d435d885a 0x307c2744855986e 0x28942734a7b89ee 0xb2c54b8758983f) (w 0xa2422e816b0ec2 0x1d4c4a182650592 0x369e4f785409b4b 0x1b4c6d28a8f1ab9)) (q (w 0x614208857514fe 0x2a0c06382651286 0x2a7425d4da98642 0xedc2434a9d8fa2) (w 0x13dc255855d16b6 0x151454e859d0ac2 0x121e13284230ac6 0x2a3c00680f10e71))) (q (q (w 0x121c497859705e6 0xb2421d845d1b52 0x1c044a1818502d6 0x1f9433f87ed12e2) (w 0xc840538a83018e 0x23e423d8748890f 0x2ddc29a832e9b53 0x1ce447787491222)) (q (w 0xaa4179831b0b32 0x36a43a78933035e 0x200c34c8701090e 0x19fc3fa89710c82) (w 0xb2c06387e50d0e 0x250c1448a83030a 0xc6e19080a704ca 0xabc197c2271449))))))) (q (q (q (q (q (q (w 0x6d46be8be518ce 0x1f941eb843c890f 0xf5e20889710d42 0x3218dc31b0e79) (w 0x14d6255855d0146 0x9945048d1d1505 0x250c0c288ee9afb 0x1d046a382a89b53)) (q (w 0x351e13287e105e6 0x1c046a38b050e81 0x35f406387e512e2 0x351e05382650512) (w 0x8546d5c1f715ed 0x21a42bd85770566 0x36b62b2847b0fc2 0x1e0a6a3cd470e79))) (q (q (w 0xc6c6a34c099812 0x351e0698a7e8637 0x1d7c079c15501e5 0x104453f8da50e42) (w 0x149429183c49b4b 0xc242cc85450ad6 0x25c43f68701125e 0x1ccc39087e50cfe)) (q (w 0xfc411688de9b5f 0xd2c27f83ab03b6 0x2e6446087590a3a 0x10443b08763094a) (w 0x1a2c04480809b63 0xf0c1d986110b8e 0x1664234821707be 0x42c0968131085a)))) (q (q (q (w 0x176c2f1885b0e02 0x1f94343867f12e2 0x20620881471402 0xe4c6d88a4f125d) (w 0x160c2b084ff03a2 0x10ec255855d0ac6 0x5ac13282890592 0xe9c1c740899286)) (q (w 0x76c275859d12da 0x28c04484f70ac2 0x31c21d842301fa 0x13dc0408db08113) (w 0xbc510804103b6 0x22cc6d78a6b0112 0x1b4c15d8da51266 0xc8417982a70632))) (q (q (w 0x282414482c9018e 0x36a44a1816b04ca 0x24ec29a40818636 0x2a3c15481af036a) (w 0x250c14481850102 0xc62040c2650592 0x1d2a014c2a70052 0x28c2044c74d0d76)) (q (w 0x140c11684a30a3a 0x13f426581dd0992 0x1d3c165874d0112 0x65c0d781b51266) (w 0x7c01580290552 0x3144f289d5030a 0x108c040809d10d6 0x1362014c2650876))))) (q (q (q (q (w 0x20628e8c79135a 0x1d2422e874306ea 0x22638f874d01e6 0x1d3a079cc730859) (w 0x29bc2ae40898112 0x3140bf84ab013e 0x24cc4f289e31ae2 0x6cc6be88210112)) (q (w 0x29b415682f3032e 0x108c0148d7b0fbe 0x312014c2650636 0x22604e800701da) (w 0x28243c18d1b16ad 0x3022096c2650512 0x22448381b384ca 0x108c3a0812d013a))) (q (q (w 0x34740bf89e28113 0xa404487410366 0x1c04678402984ca 0x22634189710d82) (w 0x1ab2096c04303b5 0xabc27b880d065e 0x2a620d9c2ad0ab2 0x19cc51e41d1922e)) (q (w 0xa6014873c854f 0x254a164c4f70ac1 0x20ac520431b8306 0x1c0443e8dac865f) (w 0x1f9433f89711006 0xf7e5ed842c8727 0x1842234cb95174d 0x2ecc3f244ab86ae)))) (q (q (q (w 0x26c229ac0d90997 0x33b22c1c411108a 0xdc45cd45c78c86 0x147451f464387c2) (w 0x1aee4a981e88ce7 0x1aea410c4f917b9 0x86c4998bf314ae 0x15ea35dc1d903ba)) (q (w 0xa439f482b9972 0x21ae412887c908b 0x76a04dc47b0135 0x26c3a44907848e) (w 0x28ac18e49178e86 0x245a3ebc7d70766 0x28e2422c84508be 0x21143a7491780ea))) (q (q (w 0x24be63d86e8908b 0x132449dc60b098d 0x28ae4958762935b 0x28f2422c4611089) (w 0xdd43ea86830d82 0x28c63a184110e9a 0x1b453d4a3989ee 0x28e451881b103b2)) (q (w 0x10ec1478a5d1266 0xdd4153842c80db 0x1e3c3cc89d7054f 0x6dc0064a398822) (w 0x13dc08e81d9147f 0x1b405f80bb1462 0x47632086d480db 0x2da036c06d0e95)))))) (q (q (q (q (q (w 0x1adc4cd83a10022 0x19f425d80db01c2 0x104425283751732 0x146c273401186a2) (w 0x117c3a4499b8b2a 0x2dd43668d52949f 0x2d52537c6af0fda 0x128c5ba84e90ca2)) (q (w 0x29bc25f84bb0a12 0x11e42398aa105fe 0x29be20083510822 0x26c4550c85d1959) (w 0x27ac2088a6f16ab 0x29be0bf816b05ca 0x87c296812d09d1 0x99c03481e913d6))) (q (q (w 0x293c53782890ab2 0x1d0c21d84f702fe 0x2114036873f1462 0xdfc18e412d8052) (w 0xbfc0db899a9463 0x1a20dbc7a3001a 0x15842cf81b7166a 0x19c4411874d09ee)) (q (w 0x230421685450946 0x1d0c20883511732 0x29c05d845f0e7e 0x1b40c2816b025a) (w 0x32b2036c029108a 0x1b43a5412d90be 0x245c0c386ba80db 0x211403684fd1662)))) (q (q (q (w 0x32fc3c6406d88c2 0x1e641ba879b0f32 0x1b2437a41b78f1e 0x159452082ff01b2) (w 0x1f4c3d387350d77 0x15945d387368d93 0x1af4361866712e2 0x1ed2422c4a5147a)) (q (w 0x12944228375184e 0xa2c16582570d92 0x32dc39a46c9851e 0xa9a42fc7d30f4e) (w 0x1e72153c41106a2 0x1cac3da8917996e 0x29c42fc85f054e 0x10442d181b70d92))) (q (q (w 0x266e51587d2836f 0xdd43da892b0eb1 0x223c545899b108a 0x99c39f86c905ce) (w 0x1044147828b04ae 0x1844948a5a8d93 0x10b438d88458cee 0x1cd44cd83510106)) (q (w 0x1d0a4cdc4110f66 0x28e442f899b054e 0xa40db86c9014e 0xa820dbc74b00da) (w 0x1ca40ef82ff0352 0x5c6c4817b1882 0xecc21685f10bf2 0x1fd41f0886d1aca))))) (q (q (q (q (w 0x1bbc23f84770c5a 0x290441586f50dd2 0xd442088565152e 0xa86602829a802f) (w 0x1cdc3e680d905fe 0x1aec3ce4017802e 0x95c00b872b0f6a 0x5e147828b0596)) (q (w 0xa7c027819703b1 0xa9e17f80d9021e 0x4c28d8b710741 0x128c5fa817b0b2a) (w 0x11fc23b85ed03e6 0x17fc6978a41096e 0xd442b2850515c2 0x1cdc15387cc8be3))) (q (q (w 0x1ad437983e10be2 0x18b42ed88231252 0x19ec3388677119a 0x70c2088351085a) (w 0x1d0c27b856100da 0x70c39f8017014e 0x1334248806d0052 0x6dc27b85610b46)) (q (w 0x147465440178e96 0x1e6c3c78799036f 0x108c00b8462854f 0x357a00bc06d0876) (w 0xecc2168d8901ae 0x1adc3fa83e1119a 0x12fc23f84770d5e 0x1e6c39389870fce)))) (q (q (q (w 0x1cd22f8c3510822 0x362c1d940118022 0x1fd41f088cd1aca 0x1abc35b847f08ee) (w 0x10440088ae10fce 0x11dc5ba401186a2 0xbfc16b86af08fe 0x1ca454b8ae10fce)) (q (w 0xeca35dc3510822 0x1fd41f08d651b12 0x1f9c357847f08ee 0x1aec1a8841115c2) (w 0x19dc35a8ae08d77 0x15842d186bb085a 0x1b4208801109ee 0x3643f2401186a2))) (q (q (w 0xa6c2a68a9c8d77 0x1a1c33f862d0fda 0x15843e682ff0d76 0x36433e87d309ee) (w 0xa42f880110e6e 0x124400b816b00da 0x135414985948023 0x1abc46988230dae)) (q (w 0x17c6252851d1746 0x13dc2b085a3122d 0x10442b285f10f66 0x1e3c39587b51392) (w 0x5ac03680290022 0x31fc3434011802e 0x118c008874a802f 0x4603684230876)))))))))) (q (q (q (q (w 0x16742f8c2c90e99 0x1f36036871e8d93 0x29c2818c630515 0x216c3f6842d096e) (w 0x160c33f816b08e2 0x1f3406c8ba70cfa 0x167436484a506ea 0x1cfc23183510822)) (q (w 0x1b4014843b0846 0x463a587430022 0x2f4c2da861b098d 0xa2e0c384fd0952) (w 0x132426382051211 0x61c27e8a5d051e 0x131c015860a8b07 0x1bfc63c460b8992))) (q (q (w 0x1ca426982ff0d82 0x1c9c39b87350a3a 0x764027810e89a7 0x176c36084d7032e) (w 0x3645d386870d06 0x134c3a683750e7e 0x134e05381870822 0x33140cb822d1129)) (q (w 0xbfc06c8c05053e 0x1e743c7872b0f6a 0xb2c2d184d30f66 0x182c2518a570ac2) (w 0xa2c0c384fd0b06 0x1584231859d0846 0x10ec211801109fa 0x1174008c06d0052)))) (w 0xdb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16321605477540953080250372),(5,67103426665348848495616135),(8,7379512873930946420788),(11,1544748417559986184),(14,62871669684270893737582734),(20,824251646380515380),(27,436884902009806879),(33,963883583378350217),(35,6896247072506069346548771553730581),(36,8486358058452854882472),(42,12101455965657785245703),(52,1071984270166999137),(54,8301850077616424001588),(57,8560068465856640852101),(60,7379458821942680289296),(63,563009333962178640),(64,563006582968270886),(65,1153027619626934417),(68,23019184166),(69,29319845655344686706098184),(75,1878051627853299732),(77,4612122915425703501879),(80,124258908332187),(82,100067639189659),(91,1918569481602930360324),(92,3099287203109908037636),(100,58491711129411381048551171695594168345),(103,1819489987478298665),(113,1724945734069534770),(114,8412530502476195242009),(121,6896242120141338596751410060214278),(124,68915856092016416312770710),(142,3023169),(144,11363649242107861958661),(145,5772050456),(146,75564874335441879278280851),(147,3579060199205053530137),(150,3579082729299630432326),(151,8781695141205171814550),(155,554661822473859659052858130574),(156,549703412597448901392638066830),(157,1481731012152557588),(160,15237506057473788264470),(162,10330316306611169271816),(190,10773348932546904498180),(208,31131979875570177766735876),(211,10846969271807239315462),(217,1040432130579284118),(219,68726389661769),(226,14056914439506230026281),(232,4612077876679644028959),(233,762589200042650530362150666244),(235,1040457421293019305),(240,4575080794195117850668),(250,15385147558008279416877),(259,16913375373),(268,130870278536229392593764366),(277,9445872497404247711892),(282,10920927390935567114248),(295,633901773084789921749933629585),(305,19042574141505591390339090),(314,124826092322162294972129317),(330,1535760461839237140),(331,96716463916146133651742743),(332,1396149423549374502),(336,3210116308882340331542),(339,9298194951027286532150),(347,15237452002731642806327),(348,114859759342597481028755488),(352,2695479),(354,1040442026653720711),(355,1711436586065240109),(356,17181761705),(365,15385147562959034818628),(367,4575067281746565644332),(368,10330415389651463372805),(376,138551351550127),(379,1783461190794838047),(388,25636069407),(396,105015642783903),(397,9335097462319832473769),(398,224851335888900),(399,8412562074958963245224),(407,1661896990164557884),(430,3791545928077335452654124830787228374283730950),(435,8560320698775009263749),(436,71335183677961894102401192),(448,8377442331324636935825749088550918),(451,8781695141208057897161),(457,37782510923167361879408662),(460,30225949715258441121996806),(463,98961750958101),(473,224306412503116),(479,193520556679200),(482,881443836964103230413219414052),(483,107606942186589563183054925),(488,3579082728198776291348),(489,8523422693281852891271),(491,15827743312241110491157),(492,1071983720276615337),(493,1837678659788922942),(495,25692699239097478362071048),(496,227054990254153),(508,3449113),(511,1585320400853245984),(517,69823103940122639177228424),(525,1126024165952250003),(530,2398346975800010866710),(535,309521885785468468857410125844),(537,1445708812874547232),(539,8560320698775009263765),(563,402911438273293256436712191392706933702662),(564,255045269985471697525504524313),(565,3394592769463074103316),(566,10920927384338228887560),(567,227053513662486),(578,1724914395572043808),(579,1040442027123482774),(582,47834460512287),(588,1535780805421957152),(595,222108194734179),(597,307039658661913323962951647301),(599,37782990601567523549388824),(600,1031427681043259565),(609,108312969494662),(613,391859901187940374),(621,216057927548972),(624,2548009),(646,563000535318634528),(648,37480722248671019093557292),(655,1612345298024783945),(666,391859901187940377),(680,1927607717301207090),(683,70126220933327874010955926),(691,1711436585126027349),(702,114852565098902885036040252),(703,12027736547755672788998),(707,29319144665564035133153300),(717,197370525368382),(723,19647258394216945212899348),(724,19647332181193240051105812),(725,216055242866692),(726,1265540635704983572),(727,16980443200),(728,213861052039244),(729,222652312633348),(730,9298190461721243885704),(731,1603340847750471748),(732,2810165),(733,1761364),(734,4705937501351442408240739067936800),(735,116556621946973),(736,176478864670768),(737,62870046267194771252543621),(739,30831298194869440427122694),(740,1540278907021418569),(741,1860034478551121942),(742,10957829906074121445417),(743,68726725337136),(746,1585328098239717408),(748,3514649),(749,3547417),(750,255041945254959775914255392788),(751,56631627333670),(752,6247229764068414440926157362839558),(753,3547423),(755,3318049),(756,3350817),(758,3252517),(760,17181253734),(762,3252519),(763,30829305680793252013326340),(764,3350823),(767,1711436586065633372),(768,1253462),(770,3547433),(771,216060075294796),(772,1253460),(773,70126147164364328548991125),(774,222105241501740),(775,224854020571180),(776,4575224926977527496780),(777,3350833),(778,222657145061452),(780,11363577184513824161817),(784,3547445),(785,563003285574426694),(787,3137847),(790,3547447),(792,77380587534779787907604628),(793,3350845),(794,1040435979809554582),(800,3547457),(801,391857153348542472),(803,3252549),(805,30830929165428868883472390),(806,3318087),(810,3023177),(811,188572754477136),(812,2941257),(814,56494238584414953737772551930726752262),(815,30528992813381748808515604),(816,1400667318371532822),(817,224307217989731),(818,3318097),(819,1878068121400131634),(820,549493036112396338),(822,3318109),(825,196820836606022),(826,4612100396326377136148),(828,77378632022259989718745104),(830,31133566489239492302766102),(832,4612122915425703477313),(834,10330505466592283009046),(836,1945622115810689074),(837,29319661219447289413885974),(840,4575224926977527496773),(841,107605761626495690282967060),(842,15053101663283588055116),(843,15385039458423552778281),(848,3514721),(849,1139516820744831124),(851,8412530547011919970441),(852,1878060425020194852),(853,563005482785480745),(854,8560329705973257527465),(856,3579051186508106293273),(857,3449189),(858,3481957),(860,886454532439467932373360123940),(861,1540278907021221913),(863,3449191),(864,3481959),(867,123622995615113317506555912),(872,3481969),(873,9298023809293577765012),(875,1860053722890649650),(876,14131746239366994255894),(877,1657385141381111849),(878,864796143695265936),(879,4612235513113841639501),(880,14648255073431599628292),(881,126455917699124),(882,824258248953725061),(883,391859900986613782),(885,4612100396326712680473),(886,1914089222039158820),(891,188572754378784),(892,1391671665264181284),(908,1711436585126035547),(956,1927609368179417180),(961,106115557138606),(965,486428896494166033),(969,563006585048645680),(995,67077457436713),(998,6678482510854343786520),(1002,1540287703248683081),(1003,59489889650502286317562827473175068676),(1004,2892073),(1005,2892057),(1006,154487894016032),(1007,104465887043734),(1008,25636610110),(1009,210015109963807),(1010,188022327517206),(1011,4612140932572992053284),(1012,25636266046),(1013,7464498723197792790794040501141637),(1014,3416421),(1015,4058770140507771895876),(1016,11363577188362718978073),(1017,11363577188362450542617),(1018,3383639),(1019,2810185),(1020,180875501813782),(1021,3383607),(1022,2547993),(1023,18740379584583234373206036),(1024,25691961310803128658108438),(1025,3416445),(1026,1589839396126556220),(1027,4612235516962065317968),(1028,4612235516962065317920),(1029,51509613221243524374061317447175159812),(1030,1071984270166614182),(1031,26297272838392927807021076),(1032,210014909030462),(1033,3210116292387652419604),(1034,154487222845462),(1035,194067963502614),(1036,188570405363734),(1037,188022327238678),(1038,1396149973036736534),(1039,1531274456680013844),(1040,8523301078498653831303),(1041,3383679),(1042,3137917),(1043,68725651259452),(1044,584377824689863854081204355269),(1045,309521885785499995704404811836),(1046,9445872482560639352992),(1047,8560320698774472663204),(1048,14094924821460748386366),(1049,23690330174),(1050,141304223498304),(1051,106115691282591),(1052,1612349146651205702),(1053,98961684234292),(1054,105558754000960),(1055,10268344392),(1056,5637734424),(1057,6443040792),(1058,1535767609671360529),(1059,3121473),(1060,4612122915425703559190),(1061,3137889),(1062,210562986934304),(1063,3121461),(1064,30829748429675369062522886),(1065,226505905537056),(1066,31133566489237843035340822),(1067,107606942186582415551791124),(1068,549499634189041696),(1069,3416405),(1070,2892117),(1072,1337609226201628680),(1073,176478126473248),(1074,1391648023146627120),(1075,1878030185027371028),(1076,25636610158),(1077,209465354231863),(1078,3449173),(1079,1535756613347213332),(1080,1720563081526566934),(1081,1544795152240623686),(1082,26297162157928486757777430),(1083,12986944727637813633049),(1084,3579028674007997480992),(1085,210014908719159),(1086,210015110045751),(1087,3137857),(1088,1855518784765689888),(1089,562985690770702367),(1090,33249260460539738727956502),(1091,109960827248721),(1092,837769048171552933),(1093,84122639433780),(1094,1253448),(1095,106115355779241),(1096,98966314745908),(1097,1441187618577842208),(1099,11363577185613537116185),(1100,210563859578960),(1101,1153060608666992819),(1102,3320765255823988736044),(1103,117110136283270),(1104,9445872513898734166197),(1105,100061396852759),(1106,3800421130839018364969),(1107,9445602263833748177041),(1108,188029843726418),(1109,9445872497403912134830),(1110,30528955996469640005156872),(1111,25636429886),(1112,103366375415956),(1113,105015844151461),(1114,3416373),(1115,255043456596755788029891911700),(1116,25692699239112873404039188),(1117,25692699239113973116993556),(1118,10268360776),(1119,1535786853340037188),(1120,30528992889958886600376340),(1121,8781695141206178586793),(1122,855784546259771542),(1123,495431697299800096),(1124,1391648023012311072),(1125,29319845709414273399390228),(1126,3514709),(1127,9297843613625530097688),(1128,1153060607592603709),(1129,3383655),(1130,17531416839961858464342022),(1131,8191322751510859006111),(1132,25636094003),(1133,9335052421375286984858),(1134,15384967400829514850324),(1135,60478508744752),(1136,77380587377136758183690390),(1137,1153060604975915181),(1138,1445689568803454996),(1139,4612149924927296110624),(1140,1720563079982858262),(1141,16980443329),(1142,824242854582861956),(1143,100615582834820),(1144,309517654545131344502293340220),(1145,1715930838434857028),(1146,30527775292244086355132436),(1147,1661854653530554376),(1148,208915598639164),(1149,1396151622304153638),(1150,2398324455052759318560),(1151,756683907134595081),(1152,2793769),(1153,2531625),(1154,30527775292244086959185958),(1155,8560077473055895593096),(1157,1400688211777126460),(1158,180875501912134),(1159,1387154318989631508),(1160,711652310518341665),(1161,3449175),(1162,3137879),(1164,1441205211434975263),(1165,3449161),(1166,3579028678406580731912),(1167,3579028678406714949640),(1168,900803498021822473),(1169,3320765255821304053764),(1170,9298203974172413624516),(1171,9298226493818341236872),(1172,3481929),(1173,562997787881824287),(1174,3449129),(1175,209465354543166),(1176,855784546461016217),(1177,139100905971886),(1178,76471236595698683505442950),(1179,1825632291587963895034968969199622),(1180,37783433354950489835978772),(1181,574473397570472579475550011524),(1182,76170886956420413016080517),(1183,1387141674270367780),(1184,30226466255621554296102916),(1185,100617461989524),(1186,414379000178720788),(1187,1139534413736370321),(1188,3579060207452397240342),(1189,103366241173637),(1190,9335097462319832735908),(1191,105559626096665),(1192,2695449),(1193,9335097462319832473764),(1194,99517748191253),(1195,1396149973036736550),(1196,23690428478),(1197,70126220951332925597876358),(1198,824258248282652820),(1199,1126024165750956215),(1200,141304157438017),(1201,22064667280066536146149396),(1202,210562987032656),(1203,4612122918174146879519),(1204,228704928890912),(1205,14095023908900162994257),(1206,8523404684932469547160),(1207,10920801280799883444249),(1208,3514711),(1209,7121303503347090104497),(1210,1589821251701473300),(1211,855784546058444950),(1212,208915598712924),(1213,1396151622304178214),(1214,1139534965237235890),(1215,13134568224770857803817),(1216,3579082729299630407712),(1217,8412616123095850721344),(1218,633901773896626827518304231602),(1220,188022327517254),(1221,19647332235247982129446932),(1222,1585320401322975264),(1223,4612235510914415558688),(1224,154487893917728),(1225,1481701871268839432),(1226,3210102794234831880214),(1227,954846694020915332),(1228,563006582632669237),(1230,2695465),(1231,1153027620096696465),(1232,945901049773373143996634218556),(1233,1744982),(1234,25636585575),(1235,12101424440460527869977),(1236,3712121683769573464158399396782088),(1237,193520556310545),(1238,70126147164364328548991108),(1239,8523296573793340145704),(1240,12544240884268099321929),(1241,3121493),(1242,4706086072895540145821421006397460),(1243,114861087508179586625601596),(1244,217707194990636),(1245,2140029502323630850052),(1246,218254266122244),(1247,11364045576467592421401),(1248,77380587534764394274947232),(1249,217709342736460),(1250,3579028655863706583048),(1251,30829748465705265861550086),(1252,1026930674592751688),(1253,10330361346455935041553),(1254,105565935476894),(1255,12101392913613734617113),(1256,127008962560166),(1257,8412616116498780954676),(1258,963857191877664901),(1259,8412616117598292582454),(1260,15385147574503235821645),(1261,123708884181126),(1262,12392891765746731415928840),(1263,1396146123605008409),(1264,2793753),(1265,103366375415972),(1266,103366375415941),(1267,1950092727203282982),(1268,495449289687171103),(1269,1040433780048076967),(1270,37783433323421443348201508),(1271,3023201),(1272,1337586683192983560),(1273,12101501001654193168409),(1274,118209782145156),(1275,2531609),(1276,15385147562959034818596),(1277,32644723813294625893433412),(1278,10920927390936103985190),(1279,213856219611140),(1280,414379000178327572),(1281,102770058244436240212721684),(1282,3481897),(1283,2924841),(1284,99517749108884),(1285,14508622639543973983731720),(1286,103370500236976677299994711),(1287,15975263202941212065817),(1288,900799093062967305),(1289,27808430166941764950343700),(1290,10330424401798990340103),(1291,7121298999746992791697),(1292,17249050688),(1293,77380587534779238151790760),(1294,841868142865338988141386137620),(1295,69520245214845787398537369),(1296,109413689344135),(1297,103366240018453),(1298,16040648878),(1299,32644723813290777401393160),(1300,4095641104608263618604),(1302,8781695141208258961583),(1303,9445602264932722991264),(1304,15089900570889553068036),(1305,563006582968213545),(1306,226506777952304),(1307,563006585048530982),(1309,196270208417840),(1310,196819494412358),(1311,1040424433863508100),(1312,1711436586065633340),(1313,25637150845),(1314,107598382897330015296585737),(1315,1044962122310148135),(1316,3136320334185749331972),(1317,1040435979809603759),(1318,1477234008990973960),(1319,1253472),(1320,103366240837765),(1321,126458065182804),(1322,9445872482560035258516),(1323,124807187701924),(1324,12101951365465422241817),(1325,1477220814515478536),(1327,12101424440460393652241),(1328,1153027618216861757),(1329,1040432131183132807),(1330,1477288984572379144),(1331,563000535318757407),(1332,1031423832416747653),(1333,131403921899695),(1334,100617462079638),(1336,3800421132487144644616),(1337,1612349146651205670),(1338,25692699261640218597556232),(1339,1720571882519052391),(1340,9445602261084432236694),(1341,69823804974946434319433862),(1342,210562315862038),(1343,4612077876679308206102),(1344,864788446912512165),(1345,864791745917010068),(1346,684626311486185496),(1347,3800421137436624863254),(1348,900799095143538729),(1349,9445746381770133438623),(1350,116558434312327),(1351,104465887043719),(1352,495452590436761638),(1353,139101174472878),(1354,869295344537821334),(1355,4612140928723895943204),(1356,210015110045727),(1357,8486322015906839584791),(1359,125355601207437),(1360,187473242849353),(1361,126037453485803870320500809),(1362,130307430383781),(1363,130307430523045),(1364,1333157302144147492),(1365,1026924081684324520),(1366,106115355779217),(1367,1787959290313760772),(1368,1612345298225913897),(1369,224306882363473),(1370,25636487259),(1371,210012157231153),(1372,10330568524683177787400),(1373,563005485268770889),(1374,1441187618913329184),(1375,3023129),(1376,56498842691394982334881363083191984149),(1377,7121280982050014674960),(1378,237501021814816),(1379,463906498498789407),(1380,1837662168523948064),(1381,9297978721614351212598),(1382,563003285909782560),(1383,436899197338763296),(1384,1396163717401862163),(1385,1396149973036507155),(1386,869295345343127702),(1387,968380035039117471),(1388,968380035039142047),(1389,1585320401255964704),(1390,1153060605445120093),(1391,1396161518378606614),(1392,1603350193599184932),(1393,7121298999747663880337),(1394,210014103330847),(1395,13577258545797690425381),(1396,3579082728200118468628),(1397,99135643833552435346219033),(1398,11437229051169969717255),(1399,7121289989798958989471),(1400,119997324825803115358003204),(1401,1603350193733673028),(1402,208915598712892),(1403,2361457992901419450412),(1404,1787975782988161030),(1405,1711436584052072507),(1406,115464222238879153125818415),(1407,13134568224769045602309),(1408,8560113501852780404871),(1409,10330559509787811454981),(1410,106115557138556),(1411,1139516820879220884),(1412,1139516820879220900),(1413,2515249074903823188992562502352900),(1414,563003285909766176),(1415,1153060609606778989),(1416,12101501004952929615880),(1417,3099363781346339233798),(1418,14942047361034562379782),(1419,10920927381589449711621),(1420,1391629878721429524),(1421,1265537886321950728),(1422,14508622630536774728974344),(1423,1720513058647195798),(1424,114852565098902885035974693),(1425,210014103388219),(1426,495449290224156720),(1427,462804790268966318773661319349645105741828),(1428,1139540462862303419),(1429,9335178522162772680869),(1430,1265555480655724552),(1431,10920936392636995239944),(1433,255042852133805447216663412740),(1435,227057339318334),(1436,118210385576000),(1437,563009333962252329),(1438,68726389776425),(1439,9297978724913422712873),(1440,1134963737724682278),(1441,563006584780455968),(1442,563009333559468064),(1443,1040432131183337631),(1444,855784546460934276),(1445,16040730798),(1446,37782658542155949037494313),(1447,15053002578593220976646),(1448,1585320400450560032),(1449,6653437517734143567478510691319833),(1450,3726679202636424167497),(1452,14020088513050138124341),(1453,981902380739747991),(1454,233653603532848),(1455,1044961020786016365),(1456,227054990278678),(1457,3579082729299630096406),(1458,1603411766250586180),(1459,131404995559591),(1460,210013633650719),(1461,815235655193903236),(1462,250093207781356229803358027796),(1463,37782510945686459863269398),(1465,8412530547011919970436),(1466,124824911681001982666457132),(1467,1585320400517603359),(1468,824256600089026713),(1469,31133566511758590756929609),(1470,129757876101316),(1471,127008962543725),(1472,100615985488004),(1473,118208774864936),(1474,1040457421293019271),(1475,549492487027671072),(1476,130857387728993),(1477,17181761765),(1478,25636266063),(1479,1842020078028251140),(1480,846778190912226228570169745412),(1481,4058747620859629322262),(1483,67077457895504),(1486,32644723813297375276466196),(1487,3800421139085892304918),(1488,12544240884268099248148),(1489,1603340847884836900),(1490,4612122917624860639254),(1491,12617964804669589348377),(1492,1126026915805282482),(1493,1387141674270367764),(1494,1396151622304178198),(1495,1400676115538296870),(1496,10330613566177009647636),(1497,188570606690326),(1498,127008961847393),(1499,1139548159443738805),(1500,25692699239116721896177684),(1501,56826586130849834032952315543447191556),(1502,36875853429412795251048468),(1503,6235715653377287422097),(1504,12654849277920501211156),(1505,11806353092076256960529),(1506,1544801748974714930),(1507,1950087779065298964),(1508,130307430326444),(1509,215426352508498191853126098952),(1510,193520556253201),(1511,7121289985950399848601),(1512,1441187618913247257),(1514,11437373174605322559513),(1515,138554371571901),(1516,495449290693918752),(1519,8560329682331811217544),(1520,881490688558824548731148017732),(1521,8458606640825314068308624958464037),(1522,1040432131183288470),(1523,954846693886582916),(1524,14647174191377277050886),(1525,98967322140813),(1526,8523301078498788278405),(1527,12618969110134265266198),(1528,16040706225),(1530,3320765255824324354092),(1531,421966752096624259329823143097241952206852),(1532,563010433071153184),(1533,563010433071095840),(1534,1842018980395655174),(1535,1860034479021023257),(1536,2793783),(1537,235851083325462),(1538,170979897286678),(1539,188029843726358),(1541,13134536697925339783204),(1542,8560104494653659848837),(1543,10330361346455935025169),(1544,1914090321685004326),(1545,16040444047),(1546,16040648881),(1547,1400686561704026167),(1548,25636610151),(1549,12544348973408069525524),(1550,1076477972109123718),(1551,8560329705973324562598),(1552,202326179414096),(1553,25637544061),(1554,104466155495590),(1556,2941237),(1557,69288078296542904881331808475671576582),(1558,4612122914324513988628),(1559,9445602263833278357649),(1560,1387212592636117028),(1561,24093081703),(1562,1837521980522930254),(1563,12618036865013211799574),(1564,1603336998251765833),(1565,462804790228361884578406481622531705978884),(1566,1396163716931960851),(1567,86871083065377),(1568,3209981195393813356548),(1569,202315508604967),(1570,911161349414927624460468600908),(1571,549495785898246176),(1572,14094852763865636397081),(1573,1540278906819698713),(1574,30830486416546749686530052),(1575,14294892568),(1576,128104446869604),(1577,68915856128044663374594180),(1578,1657385142522028080),(1579,3579078224600491098132),(1580,3210116305032505925652),(1581,12101501009351378804804),(1582,11363649242107862130708),(1583,8523301082347280318610),(1584,1044931881915957381),(1585,1153060608667254963),(1586,116551789518869),(1587,8781690621112601616550),(1588,3542193746401240399948),(1589,68623160062503671828456972594582822918),(1590,8560329705974398263431),(1591,1918569482702643314692),(1592,1031423832416788613),(1593,27203967239142594794635270),(1594,11437373172956055117849),(1595,11437445230550093045801),(1596,210015110357054),(1598,10330559516384411435016),(1600,13208364209365737611315),(1601,1337602078235050020),(1602,1860034478551121945),(1603,1540278906014588953),(1604,10920688686960707051537),(1605,1540278906819895315),(1606,1441187618107940889),(1607,104465887043750),(1608,4612122914324849532953),(1609,30830597097011191943839748),(1610,11806353092076257017881),(1611,10920801280799883427865),(1612,96716463884617087231197205),(1613,267425577478541107113669074969),(1614,495443792129089561),(1615,226505905479712),(1616,1387199398966370324),(1617,1612345298226176073),(1618,4612172463818771251236),(1619,31133049971391630902894617),(1620,563010433473765449),(1621,4501469478078432665625),(1622,193520556802121),(1623,1616860992615784513),(1624,15384967400829514850329),(1625,4021845121114304888878),(1626,1724926490199908374),(1627,562997786539647001),(1629,309521886043794948981476966473),(1630,549495785227173958),(1631,563006585048711233),(1632,67077122220105),(1633,11363649245956354228265),(1634,4612149924927296208944),(1635,12544240880419607224340),(1636,17531453733450004876681220),(1637,10330424396850718212115),(1638,1387177408666705956),(1639,210014909030479),(1640,126034243319974085320417305),(1641,10330568541175852195848),(1642,13134536697925339521029),(1643,1720563079983013967),(1644,104465887019047),(1645,202315508867120),(1646,12101424440460393652249),(1647,11363577190011986419737),(1648,143617668984422448746939432964),(1649,1837662170403053600),(1650,1711436585125765173),(1651,7707625167041774001019491640000556),(1652,12986944723789992796192),(1653,222105711403052),(1655,1612356293946564646),(1656,210030746722342),(1657,479174071467372751538766328618765691035657),(1658,3210102794235033206806),(1659,10330568516986596392967),(1660,2398360480549229871108),(1661,56494218289625949693239317482117840900),(1662,1012738319093439253095324467204),(1663,1819664263561093164),(1664,6287690594801260494776427457069060),(1665,732949363068065805943653335046),(1666,240188478356786131135161884676),(1667,103374078441400680801665031),(1668,76472970819353782246613160),(1669,25637642350),(1670,1333101226581344264),(1671,1031423831544316038),(1672,1720442135247331383),(1673,11363649248705133256724),(1674,1720410795877490721),(1675,9335065917328211706016),(1676,8560329705973257527431),(1677,106115691372716),(1678,869295345343234198),(1679,1333091880732368901),(1680,202317387915335),(1681,11363487112520941248532),(1682,1040432130780553366),(1683,462804790268961367013504177828545509244932),(1684,25636085819),(1685,30226798351064124178899015),(1686,217707195015209),(1687,1783494178157273166),(1688,6896266878942124277306173086023684),(1689,1711436585126035507),(1690,27204041057644087159070738),(1691,13208364209364596613161),(1692,76473302878739515617616004),(1693,15237573608719084118071),(1694,210466129132569437224426446854),(1695,1657384041869484073),(1696,14905261980171605827628),(1697,88521356869648),(1698,106113677393950),(1699,4612077876679308206105),(1700,9445746381771073093791),(1701,106113677860894),(1702,8560320667435773526149),(1703,6715425574331791884309),(1704,1387176309222187044),(1706,3763586205429203845164),(1707,1040457421158686884),(1708,435612606965040863805064487948814198652934),(1709,1819489987679658030),(1710,824246153117745284),(1712,98966247743509),(1713,8412526029114077519893),(1714,12617964804669790674951),(1715,88520953937936),(1716,1040457421158785193),(1717,7121262956101197283358),(1718,462817253728763459019720097530924105203732),(1719,12617964804669790478343),(1720,1031427681043259561),(1721,56494218272293882079912856748747276294),(1722,1040432130579153043),(1723,250091091902885959773685170182),(1724,1657381293090275375),(1726,100617461874836),(1727,10847144917140509089798),(1728,1040435979809603753),(1729,6235720160275651002503),(1730,869299743322611871),(1731,7748648080279106194437985561542662),(1732,1842018978516606982),(1734,210014908694575),(1735,761192459464155270),(1736,12101392913613734469639),(1737,15385048483766427336781),(1738,945823670514900259408871784519),(1739,1040457420286312617),(1740,83568588398613),(1741,56829141944741527123055719987915505686),(1742,202317387661359),(1743,841837008782237374678699515910),(1744,70126110063690805182537894),(1745,222852783928999253625931096070),(1747,194071184932912),(1749,4021678471983831351342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b412f80e31645 0x1be037882081c7 0x2222145c21f18bd 0x134e144828f04ce) (w 0x3643a483930e9d 0x1f3403680290e7e 0xe4e23d8a1280db 0x2dd226bc5350e7d)) (q (w 0x20d42b0458399d6 0x135c27f85ae8c37 0x4401487cd00da 0xa61d485b48023) (w 0x1b629081a309a9 0x10a2008c0110e79 0x15143bc44d5917e 0x141421484d5119a))) (q (q (w 0x47608e833089ab 0x135e1f0865118b5 0x1652290cbe10851 0x8cc19842138426) (w 0x16d659681108b5f 0xe8a364c36b1249 0x1c0441847799252 0x10f434189710d82)) (q (w 0xa6a3e6c37b0a4e 0x1a0c31686c11902 0x2f8a410cc370d0e 0x30dc33e867f10b6) (w 0x20d625283510822 0x199c21682790975 0x22ea13cc85b0fda 0xecc4de8bfd02f2)))) (q (q (q (w 0x217e23b847f1a5e 0xdc443e89151311 0x36c070885f1113 0x2bf242fc3510822) (w 0x344c0bc81d30606 0x1bec33d8621050a 0x225621688dd0c72 0x34841bb80ad1a4d)) (q (w 0x1b44220842d096e 0x1bc43fa886d0d66 0x20d40bc86e90dde 0x11fc1a889ed1482) (w 0x20d6208850511e2 0x11046908377164d 0x1fd446686cd186e 0x2d435786b70fda))) (q (q (w 0x15145ce84b7015a 0xd44478847f106a 0x367241ac5050822 0xdf421e48bf8466) (w 0x96c45f81d3113a 0x14c08741d384fe 0x34f41bb8d9086fb 0xd4441a882b10be)) (q (w 0x2cc377891b0822 0x290437488231532 0x44059884305aa 0x11dc1ac81d29057) (w 0x24e4217842d1a26 0x1fd443686d11056 0x1ba437786f10c42 0xb542088a410dea))))) (q (q (q (q (w 0x12442b280110a0a 0x146c27541d38e9e 0x20ae0da81b2885f 0x10b446082750ce1) (w 0x20d61bd8b9284eb 0x1c0c44e86210fe1 0x31e43e681eb0466 0x10441798319198a)) (q (w 0x1bac23b847f05aa 0x217e6028c748f9b 0x74c3a548f181b2 0x2d641a58b5e83a7) (w 0x242616a88031962 0x1a1c33f86211942 0x356248bc0b305aa 0x31ca4c3c6410c42))) (q (q (w 0x1bd46cf88f908ee 0x36c44489870cf6 0x104417f84cb01c2 0x1f92444c25905aa) (w 0x1fcc4cdc6170fea 0x28e60da8a7a9457 0x330439a4a5d8952 0x1c8407a8a5d14df)) (q (w 0x29fc2b2843b1086 0x9745de4a9d818e 0xecc006800f063a 0xddc69580f101ea) (w 0x245c2208d9b06e2 0x29fc2b282d5095a 0x11fc0598411018e 0x221248bc6eb08ee)))) (q (q (q (w 0x20d40cb83b31462 0x95c2a6825d0552 0x14743e6899b04fe 0x3452e800f0f66) (w 0x245c3ac80f101ea 0x29fc16a84fd0876 0x11fc0598411018e 0x2a7400886eb08ee)) (q (w 0x1f36248841108be 0x31c3e684cb0e7d 0x245e0258a5c8f9b 0x140c21689b316b1) (w 0x26ce26484c70696 0x2374518c5d3021d 0x2f0253fc01b0026 0xecc53f8cfd1282))) (q (q (w 0x12a43cc851d106a 0x153412e816b1366 0x11fc23b827f050a 0x1c9c6a786eb1336) (w 0x1f3622e87cc9283 0x44059882b14dd 0x290c1554a6f8aca 0x24244d986fb0ab2)) (q (w 0x25da484c5650822 0x24240c18a438632 0x2cda53fc01109fa 0xa144bb861705e6) (w 0x1d8c0b581830a3a 0x351c53f882b1212 0x13f42088a6f0e3e 0x1d0c2b2801105aa)))))) (q (q (q (q (q (w 0x26ca0c1c45d08be 0xa143cc816b0952 0xb54208899b036e 0x233407949098aca) (w 0xa1430b861f07c2 0x1e6425489b302d6 0x242406680d7036e 0x1c9c6a786eb08ee)) (q (w 0x9cc0e184111112 0x159400882d5095a 0x10442658940836f 0x159416a84ad04e6) (w 0x2ff433186889113 0xbfc4cc80e1130e 0x10440568d4f04b2 0x1a262b282d504e6))) (q (q (w 0x1bd438186391341 0x36c13f8987116a 0xb5412c82ff01c2 0x2224344873f0aca) (w 0x12b40e1845f036e 0x28aa0dbc01109fa 0x60c0db468981b2 0x25843a781d30f9a)) (q (w 0x6de1a884d48307 0x2e8a0e9c59b14e5 0x85c44e44d582d6 0x166e510800c842f) (w 0x1f923e6c41116f5 0x2ff461a8c5b0fee 0x3b452e87628fef 0x249a444c46101d6)))) (q (q (q (w 0x131c00683cd00ea 0x2c042ac826d0992 0x242661a842880eb 0x60c3a485a30e81) (w 0x2586291889c9283 0x22724c3c1830e81 0x209a4ccc47f08ee 0x1f52095cb0d0256)) (q (w 0x25aa32bc4010cae 0x25c440187010aca 0x31c3f288490cfe 0x118403c482788f6) (w 0x269439a4079823e 0x1c0403c882b0aca 0x25c40a18401080e 0x1f945b18849014e))) (q (q (w 0x25ae23d84111402 0x195c62880750f9d 0x1d0c23d8411036e 0x1184125833f03fe) (w 0x5740da89770556 0x31aa03aca95062a 0x10f46b7812b04ee 0x1fd43b1881f0852)) (q (w 0x1a6c34c882b10b6 0x10442008657092a 0x148c626412b88f6 0x26045fd8c4703ff) (w 0x1d64203814d01ba 0x11ec208846100f2 0x14c449c414d8aca 0x11ec208856510d2))))) (q (q (q (q (w 0x216c411869b092a 0x223213bc42b0ce2 0x261c00880750256 0x2d461d40759282) (w 0x216c4ec842b015a 0xdec25786fb0076 0x14744d28cc1197a 0x1d441585650e6a)) (q (w 0x44208882712d6 0x183203ac94108f6 0x101c0fa81590bce 0x212418583070cfe) (w 0x4ae37387e516c6 0x1e20fac8271281 0x29c0a18401080e 0x10445008b631092))) (q (q (w 0x208c611453188f6 0xa9c3cb86991712 0xe5404d81b7195a 0x33ea153c47b0822) (w 0x1a6c285850510b6 0x101c2f3c495100e 0x11ec05380b500f2 0x11ec20882768caf)) (q (w 0x1cfc070865684ef 0x195e056841102ba 0x195c0a688a31a95 0x9dc05380ad016a) (w 0x5362988565054e 0xa9e29c834b16fd 0x25044c3814d0021 0x11ec208812a829b)))) (q (q (q (w 0x15fa095c2591256 0x5644c08bfb0a3a 0x179c23d8411080e 0x2ff42d5864f0bca) (w 0x2b405a812b01c2 0x24ac04d856504ee 0x1d40fa814d0e4e 0x60c008841108f6)) (q (w 0x21ca03ac74f1282 0x33041ba87d50a8a 0x15c0ac412b8a3a 0x24a434d8a4d0936) (w 0xc74216867710b6 0x30d449b85e917fa 0x1004208847908e6 0x101c24e405786e2))) (q (q (w 0x2cc13b414d82a6 0x1b043808a7682b3 0x1d3a0c1c68312e2 0x444a0807502b2) (w 0x223c19b8c2480eb 0x14c643588f883eb 0x1796215885d0929 0x179e06c82ff10bd)) (q (w 0x1c7a2f4c4fd0ac1 0x209e3a4865788be 0x209c424c47b036d 0x11ec257485d8822) (w 0x118416487b2895f 0x21ae164873490bf 0x1474257485f90be 0x1d4413885d10be))))))) (q (q (q (q (q (q (w 0x12942828b9c895f 0x2176059841106a2 0x17c2439cc610329 0x44257807510ba) (w 0x1ab41d381da8be3 0x11743a4485d836a 0x17c449bc7431147 0x12be00884af02b2)) (q (w 0x1c7a2f8c5e90e95 0x25ae3a1894188c2 0x1d625780750be1 0x12be3e4845d0f61) (w 0x2cca03ac0750e9d 0xdbc217497786fe 0x4ee09d8a4c885f 0x261e1ba81830879))) (q (q (w 0x1fec41185f31b0d 0xa041a986170b56 0x268617f82591176 0x2ad41bf82111b45) (w 0x28f44578cf1106a 0x1044252851d1b26 0x1a0c360867f0386 0x26ce3f289710e02)) (q (w 0x1b430681770789 0x199c36086150ada 0x1a0c23c84730fda 0x1f9450088350cfe) (w 0x147425282590822 0x4842b587d680db 0x364c33389130d7e 0x1c0c37d86fd0c42)))) (q (q (q (w 0x129412c8411115e 0x1502036c06d01b6 0x6c21643c5880e 0x22d442d82811a62) (w 0x55c12083308d7f 0x17062e0832a8faf 0x17dc37f86d11885 0x17cc17f897b1b0e)) (q (w 0xc9424d48358b56 0x188434c829b04fe 0x1f9434387f50c5a 0x11cc69a49d984b2) (w 0x10b4255842a9457 0xd5c6bb44ab90b6 0x93412381e894bb 0x262423c83da849b))) (q (q (w 0x216c4b887030852 0x1044312862b0c5a 0x55c43187d694df 0x13446c34a7f880e) (w 0x1fd441189890b32 0x18b42d5897b0be6 0x22ec33d867102f2 0x38417f8411085a)) (q (w 0x2b2254ac4cb01b6 0xb4c192860f18ae 0x9d444a4a9d8822 0x297413ac54d0a92) (w 0x141c45f489584ba 0xc744de83b31372 0xb4c16686210242 0x29742168bb90cf6))))) (q (q (q (q (w 0x10ac1ac8d0494bb 0x150a57ec411085a 0x19b467f4b278466 0x120e34884830a46) (w 0x1994142840915cd 0x165c6758325064e 0xd5c24183b10ad6 0x1c04689842d06a2)) (q (w 0x544310885b0da2 0x1a1c33f868312e2 0x10443f28a011026 0x4405980750aea) (w 0x12ac3668a5c864f 0x2e3c34a4483912a 0x1044216842b06b2 0xc8c2a044ab8166))) (q (q (w 0x1b4413f8cd70b32 0x19dc31087f51046 0xeb4255867b0ce2 0x33406b84830a46) (w 0x1d42ba80b3064e 0x862191c4110022 0x33ac1ee81ab0466 0x344c21e8bbb0c1a)) (q (w 0x16cc31089130be6 0xd6438186fd0b56 0x152412d82750b26 0x120c1d685230646) (w 0x1d42ba81c30822 0x33406c80110166 0x19a20d5c32701ae 0x10ac689835d19d6)))) (q (q (q (w 0x10b41ac85b306a2 0x1fd41c0843c8433 0x2e3c32782190c2e 0x10b4215835106b2) (w 0x35c06680b30822 0x33e42cb42198ad6 0x18844118d130242 0x2cc10c867b0ce2)) (q (w 0x8662b580d7019a 0x231c46f81510811 0x183467582330a4a 0x5dc28486f88647) (w 0x16cc33783231a26 0x9d41a88359171e 0xebc10c854d04b6 0x33406b81ab0762))) (q (q (w 0x440598411064e 0x48468284968357 0x19ec42d86210d36 0x8660aa80b315fa) (w 0xb3425a8b270c19 0x9fc30c842d0b66 0x216c3688d130242 0x1a9434d869f0c42)) (q (w 0x104410c83f70936 0x35c06681550166 0x10f455986f68433 0x33400a8399171e) (w 0x1534141427581ae 0xdfc43a43239182 0xe3c2764327834a 0xe9401a839c86bb)))))) (q (q (q (q (q (w 0xd444d884030fee 0x189c41a40358822 0x30d455985230b32 0xbfc00881c308e6) (w 0xbd46a04381863a 0xfdc426859285eb 0x8642a488950a46 0x204c06b841118ae)) (q (w 0xa1210cc0b302aa 0x22d442d88dd1ae6 0xeb619986390733 0x7821d7c47115d1) (w 0xec615981e183e6 0x1d220eec07b03b9 0x120e03a83dd8b3a 0x2efc3d980350e35))) (q (q (w 0x120c00880eb1056 0x24a433f885b014e 0x108c23187e50d06 0xd603a859d0876) (w 0xaa41c28bf118cd 0x60401683190fd6 0x317c006807717da 0x20ac0da83d301e2)) (q (w 0x26cc01a84610e6a 0x1b440088273095a 0x26aa01ac7e50d06 0x20ac38d407782ae) (w 0x1b040758a77177e 0xe164b887010d06 0xf646cb80f10515 0x32145c82b036a)))) (q (q (q (w 0x3d407881971a9a 0xa2c39a818319e2 0x1c1427e846300f6 0x108c01a83851ac6) (w 0x167400882730876 0x1a0c36080a700ea 0xd63f289710e02 0xc143458ab71231)) (q (w 0xd439c428b829e 0xa2c3fa869900ee 0x1a1c32089710e02 0xd639f84830fca) (w 0x1d02145c3770739 0xd603a859f006a 0x1fd41c2869900ed 0x4a469e803b087a))) (q (q (w 0x1d8a094c0a70822 0xe163ac812b1056 0x1834292823313d1 0x37416982cd0b66) (w 0x11841c240dd806e 0x4a606384110252 0x4a43aa8bbf0e19 0x1a6403b80c7014e)) (q (w 0x34f401d843d0fea 0x20ac6a741298822 0x1c0467881290e6a 0x10f434189710d82) (w 0x37469e803b0072 0x2b424182730822 0xd40638011016a 0x1e9c4c3879c870b))))) (q (q (q (q (w 0x1ca43c6882b08c2 0x104401a80c7070a 0x1d8201ac0750b3e 0x1d6409583511112) (w 0xe1607584110876 0x4c42cc83f7042d 0xc14345830905a6 0x1d32098c14f006e)) (q (w 0xe140c182179056 0x4c439f871f08c2 0x120c500847308f2 0x25c438086870bc6) (w 0x1f9433f885b085a 0x4c601a80110822 0x1e9c6b689171055 0x11843ce8a1d0256))) (q (q (w 0x216c09887290f1a 0x104421d87e50cfe 0xd601a80750b3e 0x104410b89870e85) (w 0x369c03b413188c2 0x1c7a0c1c4070482 0xd4063873f0262 0x18b45d68740806b)) (q (w 0x1d42cf87e50d0e 0x29ba098c011006a 0x190c41a86251856 0x96420884010256) (w 0x27fc2e2806717fa 0x29fc09880e101b6 0x70c01a82ff0906 0x29c03c8011016a)))) (q (q (q (w 0xbfc53f8d67018e 0xd409880df0906 0x4c316880a80cf 0x4ec33d82d3059a) (w 0x9642168a951772 0x36c241812b1342 0xd409880e100ce 0x1e620881c30022)) (q (w 0x20d41c080970c49 0x4ac03c809786a6 0x120c0e184110802 0xd409880db01c2) (w 0x1bea01ac0670022 0x1044457806d0d7e 0x1d0a033c2ff04b2 0x1d0438f8461006a))) (q (q (w 0x32b201ac0750b3e 0x1fd434d898900ae 0x14e202bc67110b6 0x1252036c3e10d96) (w 0x1a6c18e8c5b186a 0x19dc42d80131252 0x104421688bb0276 0x10044ec80db01c2)) (q (w 0x216c1f080f28027 0x100424d869b0d32 0x22ba03cc41118ae 0x17e43258cf1034e) (w 0x126c1df8ab307ee 0x234c411869b1312 0x3ce338885b0fea 0xb3446c83031539)))))))) (q (q (q (q (q (q (q (w 0xe6435f88230d4a 0x44c2e985d10bb6 0x3cc2168d31002a 0x315c2f381c30432) (w 0x33406b80790822 0xd405981551026 0x1d201ac0110906 0x1f2a01ac0351432)) (q (w 0xff4308407588be 0x21ac164807480f3 0xd4208812b01e7 0x2cc4b580110166) (w 0xa2c32e41318022 0x19fc341885b1252 0x4a20d3c3510822 0x135c0d387e501ba))) (q (q (w 0x2b42f487cf06a2 0xb2400880b3016a 0x4c40958401006a 0x2efc38d40dd8822) (w 0x132c53f80c71536 0x4ac06e829105fe 0xb2409880a70822 0x1c7c2308743006a)) (q (w 0x198a06ec0110166 0x2ef41a98351063a 0x6ac3e741299772 0x3cc01a85e90592) (w 0x3ce01a84110256 0x290c30a81eb0b05 0x31c3b1847908e6 0x1a6c3f28b77195a)))) (q (q (q (w 0x135c338885b034e 0x17a43e78351085a 0xd400882c90f32 0x3cc095840101ba) (w 0x6ac25741318822 0x6ae42180350bd2 0x85e2b084ff0e85 0x25a098c131006a)) (q (w 0x132c00980e101b6 0x104407984010256 0x4c400880dd0386 0x217a04bc1ab0027) (w 0x179c07080db00ce 0x4c400980970996 0x4e01a801101ba 0x1fb413c85630a41))) (q (q (w 0x27bc24d406790b6 0xd4403340978a72 0x1f5433f85f1094a 0xd4164874d0822) (w 0x19e01a82170022 0x37606f8a7d15c9 0x342a079cd850685 0xb2c0f9858d1452)) (q (w 0x188438087f3112e 0x11cc23c868712e2 0x280421f830708e2 0x96405984110542) (w 0x163431089be8263 0x280421f84710d0e 0xd220d5c0b30822 0x1c8a079c16101e6))))) (q (q (q (q (w 0x1ae210bc76d08c2 0x1734140861711a6 0x10aa13cc25902e6 0x187c23388cd08f2) (w 0x964208827f1772 0xc260b88d008517 0xb2c1a0822d0392 0x10f417983070516)) (q (w 0x18942fe867f18ee 0x104406d80e10d7e 0x9e613c819f04b2 0x9e4145c88d1ac1) (w 0x104410b819f132a 0xc9a10bc25904e6 0x85c421427981c2 0x33cc0e5421780ce))) (q (q (w 0x9e418383090502 0x1cec0cf8c77187a 0x188442d89290d32 0x1a0c3fa862d0c0a) (w 0x104421e86870cfe 0x22aa13cc37504b2 0xc9e1a48343043a 0x19c10b8279104d)) (q (w 0x1c8c22f8772842f 0x5cc1a888b884f3 0x1f2c5c587c88703 0xe665b08616870b) (w 0x117c3998b8b0e69 0x9642088381070a 0x293c6b043d384f2 0x15a1e9c27307a6)))) (q (q (q (w 0x359421f865d01b6 0x100424684d7034e 0x1584277877506a2 0x10f202bc4110eee) (w 0x185c2b587f51a6a 0x104413f8bb90252 0x10ac515842c8253 0x187c3fa88cd087a)) (q (w 0xc22233c4110c2e 0x19ec338862d056e 0x120e4b8843c856f 0x11cc2b68d350aa2) (w 0xadc215842d05ba 0xc744ff86630c5e 0x119c14081f302e2 0xe0406d80e10252))) (q (q (w 0xa0215bc41104b2 0x1a1c310827f03c2 0xa843f283070616 0x242215bc259056e) (w 0x233421e85c918d6 0x104430b861f0fea 0x1d2a233cbfd04b2 0x12be3a684ab9716)) (q (w 0x216c3fa85c90cb9 0x8b40e785fd0bf6 0x119c13e82cb0692 0x10446a5811f009e) (w 0xd440b980a704b2 0x31c06f80e1095e 0x10ec1ca849108c6 0xc2461844678846)))))) (q (q (q (q (q (w 0x352c31686210686 0xc1c1868687033a 0xa843f2899505e6 0xadc056846308ce) (w 0xe541e9849100ae 0x15d4208843b0846 0x15e10b825900ce 0x158215bc86f0855)) (q (w 0x1cac39a83d389ea 0x15e10b8057111a 0x13940cb836f10e9 0x34a416e421789ce) (w 0xfbc09c42dd83ee 0x274209cc52d07da 0x8941138229026e 0x15c3a044678a5e))) (q (q (w 0x10fc0638a7680af 0x14863fa88d31046 0x152412e89771979 0x160e34d8cac8ad7) (w 0x19745fe885b186a 0x135c0d3843d06ee 0x69e1a884110802 0x1d2438f84af111a)) (q (w 0x296a2e2c71f08be 0x100c52f45c980c6 0x1c345618c2e8807 0x15542b88403163e) (w 0xc8c28182cb0b16 0x19ec310817312fe 0x1ad449486711046 0x31c1a8842d0cee)))) (q (q (q (w 0x19c43fa843f0e76 0x22342088351085a 0x1044550842a8807 0x100e20184ae8b9b) (w 0x172438b8163114d 0x188449482830596 0x230433d86770a9a 0x1e541a88173085a)) (q (w 0x13bc22f87af0f92 0x100c13c807508c2 0x1c7c20885610b8a 0x223202bc06700ae) (w 0x15c38f84110256 0x1e3c27d879680af 0x13bc0d387a480eb 0x69e208812a82c7))) (q (q (w 0xc8c4bf863305b9 0x208c35a83e1186a 0x19c433b85cd0c42 0x260c50e81730cf6) (w 0x1e9c27781630f4a 0x1584230879d034e 0x1ca43b5845f0f46 0x19c2ba841100ae)) (q (w 0x162c27d8aa680af 0xa3c14485550ac2 0x1c9439582e90456 0x162c2608aa682c7) (w 0x8ac14782890aaa 0x69e2b0889105d2 0x9e621e8ab512ed 0x58a141c2e90e79))))) (q (q (q (q (w 0x58e02b80a7034e 0x270450d8143075d 0x10442b0884309f6 0xb7639282e90e56) (w 0x1d428e80dd0eb1 0x238c4b987b3106e 0xd0c1a484ad09de 0x224408d82e91382)) (q (w 0x10442b081a708c2 0x15c033816305ba 0x69e2088b5482c7 0xb7639e86310455) (w 0xa3c14484c11135 0xebe09587888647 0x104416e84ef0646 0x69c3c342dd8ac2))) (q (q (w 0xa0c16e43238f0a 0x270424f8a1a85bb 0xbcc647440385d2 0x34dc41881970e4e) (w 0x25c4360870109b2 0x14741ba843d0d06 0x118c20184ef0e6a 0x1c8c1ca843b0ac2)) (q (w 0x11c445544c18e4a 0xd0c10e89c10646 0x99c4c243238692 0x171647181e90ae2) (w 0x87419184ef075e 0x158420883430692 0x130422f811b0506 0x1044211816305ba)))) (q (q (q (w 0x28643a0805700ce 0x46e09c846680af 0x315209ccc1d12b5 0x54c4e541638da2) (w 0xd141278aac85bb 0xc8e27a88ea849f 0x10b40e384b30ee9 0x188442d810f112e)) (q (w 0x19fc4b885510bb6 0x1f944ca85630d0e 0x104406c82590356 0xc8c23143af8166) (w 0x15c080843b0846 0x2ab41a243238922 0x364098874c88cf 0x12ce0a98c0e8263))) (q (q (w 0x167c19181310e7d 0x15ac30c413180ae 0x11cc3a5835902e6 0x19c4215842d08f2) (w 0x10443a685210c2e 0x118c27d873b0166 0x10ec21181310ac2 0x167c02b810100ce)) (q (w 0x1a0a098c3230922 0x26543f2854d1822 0x1dec371819f01b2 0x9e2260c4110f12) (w 0x14742528cd5078e 0x216c3f687f51046 0x1a6c34c879900ea 0x2d8c24b80d9019a))))))) (q (q (q (q (q (q (w 0x270450d814308e2 0x1584231839509f6 0x10ec21184c105d2 0x167c24881010822) (w 0x1c240a189aa80eb 0xbcc04186990686 0x1f9437387510fea 0xba428e80d901ba)) (q (w 0x1d43b387770ed2 0xab203ac59f0822 0x3140e080dd813a 0xc7c4f28a8d03c6) (w 0x9e61748265160e 0x158423184fb0e7a 0x1244191813100ea 0x404033843b0846))) (q (q (w 0x230203ac59f00ae 0x5cc098c3810a9a 0xebc3cb89d70f1e 0x1e52191c0b30822) (w 0xe061d7832308ba 0x11c41a2821f1155 0x85c17981430596 0x23c462c86891402)) (q (w 0x10443ca80d904b2 0x71c08742178166 0x265434388970bb6 0x36412c87e51336) (w 0x1f920e3c0b30822 0x65c4e84345802e 0x10f40e583c786de 0x185c30e87f5140a)))) (q (q (q (w 0x73c2fa8d2c8983 0x146c29e456b9a06 0x26f427285031a5a 0xd4c1b783970b22) (w 0x207c216843d08e2 0x181442d87f50daa 0xb2c2b585fd0bf6 0x130430c828504b6)) (q (w 0x71c25484cd0822 0x1941a280cd01ae 0x1fd445444c18166 0x10b4003867112b6) (w 0x13244a6834b06d6 0x71c3c784c102d6 0xe04254821708ba 0x167c05984110846))) (q (q (w 0x13d42778322842f 0x154210bc59f042e 0x25c4019830b0b8e 0x265415084ad0ac6) (w 0xebc0d587e5068a 0x96406c80b30822 0x13342cf82170ed2 0x85e4a38a108357)) (q (w 0x5841a182eb0c69 0xd4409842a1862a 0x1d643b0813182e6 0x104406380d30542) (w 0x2cc10b83450166 0x1c24422842c8543 0x1db43ba894706a2 0x13d427784630542))))) (q (q (q (q (w 0x10ec21181ab0ac2 0x2cc2cf81010822 0xa860e387948357 0x73c30c825b1a59) (w 0xa82175c6050c42 0x5c61b42a188ba 0x20c466f81a0802f 0x1c0428e816d09b2)) (q (w 0x25c431082eb0d82 0x26f421e86870d06 0x35c1ba8a7506a6 0x1e3c0328017019a) (w 0x1e6420880b3038e 0x6860d582a1038e 0x1c242b882f308cd 0x1842c6814318ea))) (q (q (w 0x11c440782cb180a 0x22dc1ba8689002e 0x1da406c845d0eda 0x10440d087770ee6) (w 0x6860d580b30b3e 0x188445382cb0509 0x17c34381430e2e 0x2cc1a287e51026)) (q (w 0x18646148a728543 0xaac1578257032e 0x31c069875f062a 0xd1c1718aac85d7) (w 0x57e18a815f114e 0x14740b982eb0541 0x117427d87cb0f92 0xd12150c59f0ac2)))) (q (q (q (w 0x58447042eb81a6 0xe063b18323862a 0x20c21d7c3230eb1 0x29e441682f30a3a) (w 0x1b0438081130286 0x1a1c34189710bb6 0xe041d78375087a 0xbac2088345018e)) (q (w 0x108c1508463042e 0x6ac05981010876 0x1d42150c59f0342 0x5c17580c70646) (w 0x1174384876d00c2 0xa843bb8773128e 0x104405981ab0342 0x277c6a241a18b3e))) (q (q (w 0x270455886c50c5a 0x15840cf84fb0f92 0xf4c3c287950f96 0x6ae0d0845d0b3e) (w 0xa860538a55073d 0xa8424f8d09073d 0xa862cf8b8b0b3e 0x1dfc06c80650689)) (q (w 0x13bc20143238ef6 0x167c15083230ac2 0x1a8c24f822a8647 0x8ae2cf80a7073e) (w 0x1e243bd85dd0efd 0x345c12485c48703 0x43a124c2e902ce 0x3640cf8a891636)))))) (q (q (q (q (q (w 0x404490878f0f66 0xd0c18b85c4875f 0x119e17481611a2e 0x119c3b18ca70ea9) (w 0x92449082eb075e 0x8ac1c085610806 0x108c0d584630646 0x167c08084110876)) (q (w 0xc3441041ab8342 0x119c3bb87510a3a 0x1174201876d09de 0x1dcc3b4856101b2) (w 0x167c20881ab0ece 0x13ec13c41ab8342 0x15843c2846307a6 0x24a42e4422b8b3e))) (q (q (w 0x251c216870b0cee 0x13bc201877f13a6 0x167c22e85610542 0xa86583873c8493) (w 0x31c4704323814e 0x1d4c00b831502c2 0x347200bc7890efe 0x27940c58161932e)) (q (w 0x9945838b0904f2 0x924175801705d2 0x4042088423042e 0x5e191859f08ba) (w 0x27945a4818b1a35 0x9945838b090806 0x5c2cf876705d2 0x1d40d081ab0456)))) (q (q (q (w 0x404033843b0846 0x1ad4349401780ae 0x15e33d86770c42 0x18843f685030d25) (w 0x11c4343867f0b22 0x1d62088a01087e 0x1d0202bc0570855 0x146c0344017802e)) (q (w 0x6ae08382748343 0xb2c34386210509 0x1d60b980750fca 0x85e14288d10d25) (w 0x2b6c02883f71615 0x4445b1849b07fe 0x1a1c2ed80b10822 0x8ae3f287f50d32))) (q (q (w 0x43a124c3090501 0x6744ca427593ee 0x3484325427981c2 0x131469c84c885d7) (w 0xd840c784c88647 0xebe44781da8703 0x119e1b081891aad 0x33c224fc70319e1)) (q (w 0x1a4a260c8d31046 0x216c3f6842b15ba 0x87c516453d916a 0x15ae60f84e8843f) (w 0x1fca2e2c5170b1d 0x2ba20bec89702fa 0x1d0a2e3c0b302aa 0x21fc46c45c988ba))))) (q (q (q (q (w 0x178e0cb842e8bbb 0x2b022f3c3751149 0x19fc341885b1252 0x109c61a8371087a) (w 0x36c2f3812917fa 0x104412c82790996 0x15e20880568253 0x19c44118d1515d1)) (q (w 0xa1415b84110856 0x1044215867b0c42 0x341c175843c856f 0x14f42fe867f0d9a) (w 0x1334208847908e6 0x1eba2f8c50302e6 0xf4e2c885f107a6 0x23d4325849319b5))) (q (q (w 0x10f43f2803b047a 0x17c6266841108e6 0x73c03a81070e61 0x1ebc11e88f508c2) (w 0x233421683570be2 0x187c3fa8a050da2 0xb2c14286170c3a 0x5c208817307a6)) (q (w 0x216c5818d3080eb 0xf4e38186fb0bb6 0x341c21e89a505d5 0x17f433f86cd0df6) (w 0x104423c84730a7a 0x1b3429d42eb82e6 0x1f2c11e851d0a7a 0x140c2b1805705d6)))) (q (q (q (w 0x5c20885910b1a 0x15042918cb280af 0x124c17c83031a7e 0x11cc11e88f50656) (w 0x22d431c861d0da2 0xa1430f88cd0856 0x28f2175c41102e6 0xd5c17587cb1b2a)) (q (w 0x208c466842b085a 0xa1430b861f11a6 0x10440b980570596 0x1d2202bc0170aea) (w 0x11c403a42eb856e 0x1d2c00b817305d6 0xbac238805680eb 0x1d43a5801702e6))) (q (q (w 0x2e8a02bc5c90516 0x15c39d40759476 0xb4c5ba863680af 0xde01b8919060a) (w 0x17e02f81511639 0xd6458b89010859 0x1d2c10c894085d7 0x16743a480170e86)) (q (w 0x13844ab405780ae 0x86617d819913fa 0x1fd431c82970fc9 0x9f44828617116a) (w 0x104413c85b31ab6 0x86412c8173047a 0x148c5ae86828433 0x34f461a8ab3087e))))))))) (q (q (q (q (q (q (q (q (w 0x11cc059841117fa 0x17f433f8d0684f3 0x18144898d06852f 0x25821abc7030dfa) (w 0xd5c2c983598a4a 0x12ec16982cd0a8a 0x9e414b87ed0d2e 0x109c23c8473006e)) (q (w 0x5cc10c823d0822 0xeb210cc0b5015a 0x10442d380d7019a 0x148c30a8cea84f3) (w 0x5541e985930b2e 0xb2c169858d0ac6 0x35c066823d04f2 0x204c62b847108f2))) (q (q (w 0x5c20881550b8e 0x14745c48734852f 0xc2400243578a36 0x5c401d814f0c5a) (w 0x25145748a010cf6 0x1634238842b056e 0x5c20882cb059a 0xade27d8560800b)) (q (w 0x1214bc4ad052d 0x1bec195887b0ac6 0x38406d86bf0c72 0x104412c82ff0996) (w 0xfdc2884005802e 0x1b6c29d847908e6 0x19c43658d230856 0x1ecc28e85210c2e)))) (q (q (q (w 0x143c7856109de 0xadc3b6823d052e 0x12b400b85750822 0xcc45818cf8800b) (w 0xa5e2ed8641047a 0xade06b80510689 0x34fa002c0051145 0x143a143458da2)) (q (w 0x2c72002c28b00ae 0x10b469881ab02e2 0x33416982970cf6 0x315c409827908f2) (w 0x10440aa85c7056e 0x5c2568941047a 0x46e08d8b888357 0x1cea13cc60f1591))) (q (q (w 0x16743a487430356 0x1602b80050516 0x1cf202bc0510221 0x1944e24005800a) (w 0x5542c341ab82aa 0xa5e20081aa8517 0xeb620881310955 0x18841f08d231139)) (q (w 0x124e095874c87a7 0x1f2a1d6c411075a 0xdac19144fb8256 0x124a2a0c0070a7b) (w 0x8640d344938822 0x31ac12c8d3c8433 0x1fd448c84290fca 0x1a641bb864110b6))))) (q (q (q (q (w 0x32b409686a50d36 0x152096c0b30822 0xecc5fe8377121a 0x109c23c847309ae) (w 0x4b611e8411025a 0x2e2c3a482190e95 0x5a10cc017075a 0x86427d812d825a)) (q (w 0xeb210cc3ad0822 0x1cec10c845f1ac2 0xbe418183d28433 0x315446f86d50d96) (w 0x8f43998357075b 0xeb21abc4010356 0x17021d6c401047a 0x7ac1e9c51119d6))) (q (q (w 0x4a43cb80eb1a4a 0x149429186151ab6 0x15d401b8761075a 0x11cc1ab8401047a) (w 0x104409885cd08f2 0xeb428d8b89002e 0x5c2e6847908e6 0xf4e30a83d2884f)) (q (w 0x18741578a051551 0x7ac0b68d230632 0x1d8c3cc80eb07a6 0x18546ad8129084e) (w 0xeb42928523006e 0x173423c847306ae 0x8f42ba84010256 0x1d242088131002e)))) (q (q (q (w 0x148c51a40378b3a 0x1d22094c3f507c2 0x8642ce8037025a 0x4b61198d5a806f) (w 0x293201bc0370e75 0x33ac1ed4131933a 0x334c2d98b8f07fa 0xf7c57589cf046a)) (q (w 0x8f4208806505d6 0x1cf210cc35100aa 0x181468f4037806e 0xd441d2865b18de) (w 0xde01b8004846b 0xbf41808be905ed 0xbde0b6827c85d7 0x25ba17ec5dd1315))) (q (q (w 0x236413f43018c0a 0x18dc31c8823116a 0x219413f43578656 0xd721d6c25905fe) (w 0x21604380850452 0x102a043c26518e1 0xcd44b9435d80f6 0xf4e27c885c866b)) (q (w 0x2c7a042c2230109 0x168420143db8aaa 0x100e1fa864287bf 0x2ae2071c30701c5) (w 0xbcc64a440b80ca 0x2624649849a884f 0x176c48986a11606 0x135e38186fd0e02)))))) (q (q (q (q (q (w 0x2e242388b2b063d 0x16641ed851b15d2 0xbcc49989e309ae 0x31c0668a6d0fbe) (w 0x10440aa82b71026 0xade4b58017099a 0xf742b084f50e85 0x2f9a15bc037056e)) (q (w 0xc8454184230202 0xab40e08007002e 0x204c0638a6d04ca 0x24dc4b5801702aa) (w 0x5a15bc037056e 0x135e39f83dd8a6a 0x279a27cc19f0bbd 0x13ee54887030a9a))) (q (q (w 0x14d628e8511915e 0x1d0c15b84d71281 0x216c66342b78e76 0x208c494821889af) (w 0x19c433b85db0c0a 0x1d2210cccc70cf6 0x86214bc017052e 0x5c277874b0822)) (q (w 0x86614b859d0ac2 0x196a2c3c4ad095d 0x4ac2c343018602 0x10442b082190a02) (w 0x86614b859d072a 0x140c1ed89330b1d 0x11c469f80c716f2 0x2464200843f0e72)))) (q (q (q (w 0x8f41328411034e 0x208c3688749002e 0x19c433b86410fea 0x1c7c2088cc70cf6) (w 0xaaa14bc74b0432 0x13a41798935022a 0x29ac5128b25170a 0x13bc1328b890a36)) (q (w 0x118c11e87490952 0x5c1ca843b0846 0xa5e39f8493052e 0x86622f82190e3d) (w 0x17418e4297852e 0xd440d3813b186a 0x38406d874b0822 0x1d2411e81290996))) (q (q (w 0x2c9206dc017052e 0x8f43a48129976a 0x5c14b82ff01b6 0x5c2f3874c81b7) (w 0x86414b80db0277 0x19c01b82b70e76 0x544030811280cf 0x5466b3811a81b7)) (q (w 0x69e291851d1899 0xa020fbc1f70a75 0xbf4196421982e2 0x15d4115873a852f) (w 0x55438f422b8e3e 0x31c3a4822b056f 0x19c115c0a71afa 0xbf61ca8005002e))))) (q (q (q (q (w 0x2c439f8c410995 0x1c7c1edc273002e 0x11a42a688748927 0xbf4249446981b2) (w 0x161ca8067000a 0x2da115c22b002d 0x4a4399823500ba 0x2640708401047a)) (q (w 0x179c26582ff0e6a 0xf6c39587230e4e 0x1d241158273002e 0x160338005006e) (w 0x10043a1409988c2 0x1fd434c873916ee 0x3ac0638411087e 0x29c00b83211506))) (q (q (w 0x26403380370e92 0x17463740b7800a 0x1d2c11e8401046a 0x1b9c07082730202) (w 0x1cfc446801705fe 0x67c29a41298e76 0x56c08d87b30457 0xc843ac8a7f0e22)) (q (w 0x54439c423585fe 0x166438186411786 0x8d409d8b890a36 0xbfc373848d018e) (w 0x5c190843b0e7e 0x46c0ad87088277 0x1d44063877714fe 0x1234265812b05fe)))) (q (q (q (w 0x4a409d876d0ed2 0x5c19084110876 0x26401b80b70e92 0x2aaa002c067000a) (w 0x4c40e7409985ca 0x101c21987d6816f 0x21543a5411b82ae 0xaa40cb874d0b92)) (q (w 0x7a44ea8319168e 0x2645048193018e 0x10ec13289431afa 0x1403380a70822) (w 0x1c7a04cc73f006e 0x26422f812987ba 0x73a04cc00508be 0x147411e81410bf6))) (q (q (w 0x1c7c03284af06ea 0x17246be816b018e 0x29c39d873f1286 0x4a425680170b3a) (w 0x26401b800500ce 0x231a002c00508be 0x33bc40840378a4a 0x5c009800480cf)) (q (w 0x76c135824c800b 0x8cc30740178552 0x24cc26940998472 0xac417985988253) (w 0x13a427585590a36 0x10f421f836f018e 0x365a098c7f51046 0x115c3d7413b844e))))))) (q (q (q (q (q (q (w 0x1fb410b41418f56 0x1d120a8c173116a 0x20540864193800a 0x8d64728c94842f) (w 0x9740668b190501 0x33c6758234849b 0x33e0b982cd05a6 0x2c7406780511629)) (q (w 0x5cc126823d11ea 0x232469140cf82aa 0x16cc1818ceb1ab6 0x1440aa824d046a) (w 0xdc306423580b2 0x33410b403799d6 0xb341ab40cd8832 0x5b42d98ceb006e))) (q (q (w 0x8f40288059046a 0xda10bc155019a 0x1d2a01bc2cd05a6 0x119421e40cf819e) (w 0x8d632686150afe 0x10fa01bc12d006d 0x185411a846501ae 0x1cf4067873a825b)) (q (w 0xdc675832c819f 0x16cc6c68d5a846b 0x97419284bb06aa 0xa1467b85490a9a) (w 0x1fb441185d90502 0x17f42fd8603116a 0x5040328b1d039e 0x506002823d02e6)))) (q (q (q (w 0xb963dd84570f91 0x1417288a30281 0x1dbc22b87728283 0x1e0422b878485cb) (w 0x1406782e50282 0x17cc01981ac819f 0xb34169821109b6 0x33e067871e8283)) (q (w 0x1a946918ab504f1 0x17442ed88b51046 0x44c17c83030ba6 0x55411e8217118e) (w 0x258a0d6cb890a36 0x8f40aa828b078e 0x9e61b78a64842f 0x1d1417ec4570e91))) (q (q (w 0x33c00281ad064b 0x16cc6ad827e835b 0x35c02d85490606 0x43408985930b32) (w 0x1a642ed86211046 0x55424d80cd0d4a 0x1a43b6851b0802 0x1dbc27782e508b2)) (q (w 0x33c2548005035a 0x1dfc10b8784819b 0x1e043b3845908ae 0x1c7c0678005019a) (w 0x33e475879e819b 0x33a0d6cda70935 0x33427a800508b2 0x19420089c4842f))))) (q (q (q (q (w 0x26321edc79d06af 0x176c0a886a508e2 0x1d0c03281130ba6 0xf741ab87b087bb) (w 0x1ce21edc3db0b3e 0x1cfc2cf870702be 0xf6c0a48153129e 0x1d4c0af870a87b7)) (q (w 0x10044e2814902a6 0x1df43bf859f00ca 0x33410b83db0ef6 0x85c0028324842f) (w 0x126c3ed810c842f 0x1c22069c0d3064b 0x1d4403083db82be 0x1d421eec0d3138a))) (q (q (w 0xf740a4815307b6 0x13d43b9876d0802 0x1dac2cf856108ae 0xf6e002876f0ed2) (w 0x1e74200894f1389 0x1e7403284ef0c36 0x13bc067845907b6 0x85c27788eb000a)) (q (w 0x33638f80cd07b6 0x9fc292812d1ab5 0x2e3424b83bf0936 0x4c4352881b10e2) (w 0x176c45a87f51046 0x31c08685d30ba2 0x5542318395090e 0x10ec3dc879f09ee)))) (q (q (q (w 0x33e0da8005099a 0x432096c0c71055 0x11c44a7812d0fba 0x28e402586ac825b) (w 0x80c0ca421789ee 0x34a1dfc1d518c2 0x325441e87570802 0x34e08685d90c7e)) (q (w 0x34c48881490ead 0xefc11681fd0632 0x12a42c782a905e6 0x31c10b85530ab2) (w 0x10ec27b882b08b2 0x33c09681b5000a 0x8740f440d3819a 0x156415482bb025b))) (q (q (w 0x11640ea821703f6 0x5ac0da84f71056 0x10ec06982cb050a 0x4c2069c0cd019e) (w 0x156415482f30fd2 0x13dc4158459042e 0x185c41181b50876 0x33e06680cf01a6)) (q (w 0x1ce5c080730631 0xc92067c0cf0e91 0x6cc41d80c70802 0x33c3be878502aa) (w 0x33e06681b5000a 0x1fd4411851b10e1 0x126c1b7869909d6 0x1cc38740d39292)))))) (q (q (q (q (q (w 0x34c0a481530eae 0x100406385590552 0x116441e882b042e 0x1421d879f09ee) (w 0x33c39f4073836a 0x34e2ce82c8819f 0x18420287790bad 0x34c06740db81b6)) (q (w 0x167c16440cf819a 0x33606680cf0367 0x33aa067c1550e91 0x203450643258472) (w 0x164c179851b09d6 0x1fd409885470fd2 0x6045ef41319046 0x3d4078800d0632))) (q (q (w 0x4ee09d83d8877f 0xcca067c0cf0219 0x270a192c32d064a 0x10fc37084171872) (w 0xf6e3fa83e107b3 0x8d419281df1ab5 0x33438f41df8b66 0x13b42ac82a8819b)) (q (w 0x1fa41b7851b05e6 0x208c21f844310e2 0x178c43842358fea 0x1d12192cc870b96) (w 0xf8600283dd88ae 0x1e8a067c0d9019d 0x36408680cf129e 0x321c2178870819f)))) (q (q (q (w 0x208c14e819709ee 0x33c2e887fb0fea 0x33412c80d907c2 0x1fd44118324819f) (w 0x1b2c610432581b2 0x33e0d980ce87c3 0x1e145d883250ba1 0x13dc0d984570efa)) (q (w 0x33406c80cf0f02 0x106412440cf800a 0xa740ce8307087e 0x1fec3fa8c7504b2) (w 0x102c2e985d1116a 0x33406780d90e76 0x101622c87428493 0x92612480050e8a))) (q (q (w 0x10be00284570f01 0x364526835507b5 0x65c1b789d10f0e 0x10bc3c285cb0886) (w 0x175c3f687f51252 0x102c03285d30ba2 0x1e043b384590efe 0x1406c80cf0492)) (q (w 0x77a066c71f019a 0x2a4057810900a2 0x4260da8130819f 0x2bc06b810303bd) (w 0x12c15741df8152 0x10be0b98d028493 0x270c21c83fd14b1 0x10fc370840f082e))))) (q (q (q (q (w 0x10e6322835e8867 0x21c4032805103fd 0x15a0ffc1110886 0x5b45fb405781ae) (w 0xb2c13e873b02e6 0x42439f443d84b2 0x2754629410989ee 0x13c15483bf17be)) (q (w 0x85c08885590952 0x6d4415845902aa 0x6cc27b843b00e6 0xbf439f882b018e) (w 0x109a039c1090ba2 0x1c4c0ed8017045a 0x1a640888077009e 0x31c0aa86370ba2))) (q (q (w 0x6d441587b90262 0x1cc3c8879f01a6 0x5e0d984f7000a 0x18fc039cc99039d) (w 0x4442eb85d9140a 0x176431f80cf047a 0x2a4057815503fe 0x1d0439d87f51046)) (q (w 0x10044314077899a 0x1d043a1810303be 0x1db203bc45900ee 0x126c2008459019e) (w 0x174431b81550222 0x10bc1af40cf8d32 0x27fc2d586450be6 0x293465683770786)))) (q (q (q (w 0x19442fd806513e6 0x33c3a040d38d32 0x77c3ce40cf80ee 0x40c24d84590802) (w 0x1dc31b8699019e 0x1de17e8017019a 0x2b142ed81ff0e75 0x8d40dc882d0286)) (q (w 0x1fa4179859f099a 0x1cfc41187f5087e 0x33e20282fd0802 0x13bc39d842f0e95) (w 0x18142cf84cd0ac2 0x1d0c200849b0d4a 0x41408185ab0be6 0x2a405780cf01ae))) (q (q (w 0x1cea067c2fd08b2 0x1d0c266800501a6 0x2a405782fd019e 0x5c066807708b2) (w 0x23a200bc0050e8a 0xbfc5d68bb30c4e 0x1dc0d9874080ef 0x34b40e740cf81b2)) (q (w 0x206431683070612 0xddc21989bd0d0e 0x36403b874081a7 0x93c310843c80ef) (w 0xbcc18583070cb6 0xc945ff843309de 0x167c06c87fb0fea 0x50c39d80650806)))))))) (q (q (q (q (q (q (w 0x27ca06bc1530e0e 0x3642fd865101a6 0x7fa069c0650806 0x208c06b843312a2) (w 0x36426680d30fea 0x34e39d80650806 0xc941ed84ef0e95 0x32b434d86990fda)) (q (w 0x29c06c80d308e2 0x1dc06780a9015e 0x5c06682fd080a 0x5e39e80050e8a) (w 0x2b14320860500e5 0x1942008155047a 0x1de00b871e80e7 0x255a066c4191915))) (q (q (w 0x21e2067c30b0332 0x1c22069c401047a 0x35d206bc23d0482 0x273436e410981ce) (w 0x3860708aec8263 0x2eaa0efc2591985 0xe8a0ffc10d13ee 0x152c5d7424f9326)) (q (w 0x11a42a78875053a 0x1554552858a8787 0x122421a8289051e 0xf0a201c2e91436) (w 0xf0e0cf837501b2 0xdaa213c5ad0815 0xcc2191c323076a 0xba450d442f845e)))) (q (q (q (w 0x206436c88e88867 0x10ba06fc30d01be 0x158c587442f8606 0x26942a38520887b) (w 0x33042a3812a88cb 0xcb411c82f48257 0x9ac57143338666 0x1ae035811e88d3)) (q (w 0x17602e83551499 0x11921ecc37107b1 0xf2426244659046 0x30921e4c40d0796) (w 0x285a187c3af061e 0xf64221448784a2 0x1226095874c87b3 0x12d40e7448d8e86))) (q (q (w 0x100411e8a4d1a7e 0x124e3688929140a 0x1cfa0abc1570e0d 0x12be38f823d024e) (w 0x227c49a44b58e76 0x99454782a90372 0xbfc3b444eb80ee 0x123417984eb095e)) (q (w 0x19411e89a8895f 0x1d0c39d82b70e3e 0x1dc25784b504ca 0x12be3a4845b091a) (w 0x100c3a044b59432 0x123425a84af00ee 0xb6a201c45708b6 0x153c46042db86a2))))) (q (q (q (q (w 0x12be0b983510cbe 0x43225ac90f0855 0x66467044eb8166 0x2a40578af109db) (w 0x68c0e9452184b2 0x1340df41a38616 0x28ba026c4e709ca 0x143a341bf8442)) (q (w 0x318403e81da83a7 0x14d60e983dc8443 0x148c2cc457f88a2 0x44c00a84308b0f) (w 0x216c35285db0162 0x2bec4dc458b8d36 0x13bc27242b98572 0xb8c09245938952))) (q (q (w 0xb6417b42e38ae2 0x165e23a83b285ef 0x10ac01880151491 0xc608681130862) (w 0x4ba2d0c4ef0991 0x78c0dc8635044e 0x17060d088688b5b 0x33122e3c2d50655)) (q (w 0x27407e45cd847a 0x178e27b8bde8bbb 0x363a2f3c023124d 0x4240da81d91602) (w 0x17c63c184d283b3 0x331a302c0e50ee1 0x10aa308c4af0a96 0x47462a461b882a)))) (q (q (q (w 0x189e4ba8494823b 0x2c8a121c6130485 0x2cc3084613860e 0x8f428e89e88c23) (w 0x18c623a87188c5f 0x2c72319c5450dd9 0x2e9a321c155047a 0xcbc29d45b98b72)) (q (w 0xcbe282851d0aca 0xbd619982d705e9 0x16ca325c397096d 0x14ba326c0ab0162) (w 0x196e27484e5044a 0x18a431686c1093d 0x19760328c7c893f 0x198e1a188b30691))) (q (q (w 0x10ac49c86330ced 0xb640bb8d508c67 0x27846634665858e 0x26da334c4110816) (w 0x200c66384bf04f6 0x12fe1a8885b0fda 0x220a0a5c14b1105 0x151c220466d828e)) (q (w 0x44458981128cdf 0x64401083aa8d13 0x249426282030796 0x1a4620b8d3a8d17) (w 0x2e2349c0a90b55 0x1fca34acad118ea 0x9322dcc4110b72 0x1692126c0a902e6)))))) (q (q (q (w 0x27c40e746978252 0x109e12c84268d47 0x1fd437a866f0aed 0x2522337c6170c42) (w 0x78c29746b987e6 0x1b160328b2e8d7f 0x1b6602980390221 0x1b7603289f108d9)) (q (w 0xd7a371c2d109d9 0xfd403c43bd877a 0x168625485a080f3 0x1b9e24d87db0d09) (w 0x1fd46428a470885 0xbfc662444381b2 0xcbc53087928ddb 0xbcc4978578865f))) (q (q (w 0x8b41a483470596 0xcbe2b28505065e 0xa7c316870310f9 0x152c65d46f785fe) (w 0x17fc37786b3096e 0x22424f8bee8df3 0xbfc1154089833e 0x16b4512812e8457)) (q (w 0x2c458e449f8896 0x192c41c417582ea 0x1ba437788d30d66 0xf342f3464b894a) (w 0x179e0c484c70992 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(5,67103426665348848495616135),(8,92914571714612),(9,92914571714625),(11,9335092931777203462169),(14,62871669684270893737582734),(20,76170776262431426907381929),(24,6896712539471997906047565113270292),(26,141298586280021),(27,1819489987679658016),(33,963883583378350217),(35,6896247072506069346548771553730581),(36,8486358058452854882472),(38,71939646596776408078729384),(42,12101455965657785245703),(43,10330568516987066195975),(46,12101519029247043510277),(47,19646815640836177815306257),(51,14094924821460748320806),(52,1071984270166999137),(53,5903647236803349586055),(54,4058770132809982533705),(55,1040442026183917703),(57,29319144643052634670047253),(58,4058770141607484588068),(59,1139537711398584407),(60,4575224926977527521353),(63,563009333962178640),(64,563006582968270886),(65,1153027619626934417),(66,69823804974946434722029711),(67,1031424932129742981),(68,463918594066292758),(69,29319845655344686706098184),(75,495455339148869664),(76,224854490431537),(77,4612122915425703501879),(80,124258908332187),(82,100067639189659),(91,29319144656560684773179400),(92,3099287203109908037636),(100,58491711129411381048551171695594168345),(102,188022327271443),(103,1396146124611772457),(105,3578997148810605830176),(107,92368640942129),(109,2693539922471316258833),(110,824256599484965011),(111,5838921759),(112,11437373169107428777991),(113,495449840583925815),(114,8412530502476195242009),(121,9445746381770938720415),(124,68915856092016416312770710),(132,1040432130579177619),(141,436899745752399889),(142,33249039036551113044525088),(144,11363649242107861958661),(145,5772050456),(146,75564874335441879278280851),(147,3579060199205053530137),(148,1139510223205376148),(149,6912925769),(150,105015844151468),(151,8781695141205171814550),(152,864796143695151248),(155,554661822473859659052858130574),(156,4848070369274782622717381442863238),(157,1040457420823257257),(160,252559415383350816358554460169),(162,10330316306611169271816),(165,562985690770694161),(166,1585320401322582033),(168,1032519373351505834276999733268),(171,79171347292193),(172,4612122915425703338009),(175,9445872482560169468049),(176,524944914080107708694477840516),(177,1914090321282146352),(186,250089579380385722654288576517),(190,6247705145133938837241673724141572),(193,60479649619985),(201,16980279383),(208,1044962122310475873),(209,4501501006575768625199),(211,4095501482570561929220),(213,29319402933505060692500500),(214,495449290693804064),(217,139103724642473),(219,4612140932572992127049),(223,1153027619224346784),(226,14056914439506230026281),(227,3210116305033915342873),(232,4612077876679644028959),(233,16980295765),(235,1040457421293019305),(236,8560329682331811217561),(238,8560194570494699405457),(239,11363649245956488470569),(240,4575080794195117850661),(250,9482495749231985631398),(251,1657385140105904173),(255,18135916674775919785852948),(259,16913375373),(265,1720442132025958439),(267,69823804974946435258982551),(268,11363433067675876753413),(271,8560329707621518287023),(272,574464631013412292564383563910),(277,56629211357225),(282,15238051037014466945046),(289,123615026459538941398024208),(292,896320791733649543),(294,30528586917451534510006291),(295,24181209932196912868540424),(305,19042574141505591390339090),(314,1391626030229389320),(315,563003285574426644),(316,1477290092405530632),(321,139101174472756),(325,29319144665577229876666388),(330,1535760461839237140),(331,2398355985748044546068),(332,1396149423549374502),(336,1139516820878950452),(339,13577844095665616584773),(347,83569393803297),(348,980563370873363775201135149088),(352,2695479),(354,1040442026653720711),(355,1711436586065240109),(356,17181761705),(365,15385147562959034818633),(366,10330613552982870114321),(367,4575067281746565644332),(368,10330415389651463372805),(369,76471679389624492671361171),(370,92365419872296),(373,30830006760653594594369542),(376,138551351550127),(378,122113314260270412535881760),(379,11363757328498919055401),(382,1744992),(384,12138286389664713850905),(388,767540355810700743991263117318),(391,8560158545545971155080),(396,105015642783903),(397,9335097462319832473769),(398,224851335888900),(399,8412562074958963245224),(401,42041541452770861791985488834793373828),(402,15238055566997071519769),(403,9445872497404247769248),(407,9445602248436692607077),(409,14906410399176231149600),(410,869299743725363377),(418,1914089220629602345),(427,3578997135614587117588),(428,499949041762123820),(430,8523328117690751852689),(435,8560320698775009263749),(436,71335183677961894102401192),(446,10330505457795518857223),(448,8560320698774204096645),(450,1153044656755081312),(451,8781695141208057897161),(457,309514329408786528776199782420),(460,169880385634326),(463,98961750958101),(470,2398346975800010866708),(471,8560158547195238596744),(472,4575080795294830805029),(473,224306412503116),(478,11953940565911451246596),(479,574474000741979680196294533256),(481,3800421132487614603289),(482,1657385142521823249),(483,127008961519655),(484,70126147164370926223081672),(488,3579082728198776291348),(489,8523413686082799534249),(491,15827743312241110491157),(492,107607015973559809901510660),(493,124834725411902339508518916),(494,1843284),(495,9335079445720085209256),(496,226515435225168),(508,3449113),(511,1585320400853245984),(513,9335079439123485098071),(514,1744968),(517,84628017435285879810891796),(525,1126024165952250003),(530,2398346975800010866710),(531,215423631761244696245591810068),(535,1441187618040913952),(537,77380587534779238487335080),(539,8560320698775009263765),(540,14315123807345938309124),(542,1153060607592718445),(545,124830151204916428095807513),(562,227061432901719),(563,1040457421494231173),(564,58337681405931214582571153),(565,3394592769463074103316),(566,10920927384338228887560),(567,227053513662486),(577,235851083300934),(578,1724914395572043808),(579,7121298999746523029649),(580,15435751497),(582,15436677207),(585,128452095013246539533721608),(588,1535780805421957152),(591,8560329699926010683558),(595,222108194734179),(597,17181761636),(599,30528992889953937791459348),(600,1031427681043259565),(601,10330613552982870097937),(602,102770058275970783923052564),(607,1032479775680821736645954445365),(608,27716804646),(609,108312969494662),(613,391859901187940374),(617,846776247426293908),(618,1603372184301789285),(619,15385039467770878173204),(621,216057927548972),(624,2548009),(629,10330559516384881221654),(630,17531453724441157293981700),(636,463926291117563945),(637,14130701413049537323046),(646,563000535318634528),(648,495452588020785190),(655,1612345298024783945),(656,8052884153005523859052699559600149),(664,563000535318757431),(666,16980386006),(670,42041541452770861791971978035911262340),(672,42041541452770861791971978035911262343),(680,1927607717301207090),(683,70126220933327874010955926),(691,1711436585126027349),(693,1044962122310992038),(702,114852565098902885036040252),(703,2072801),(705,228704928890953),(707,25636233278),(709,13023815693936053395461),(713,130857387729094),(715,15053106167432971141196),(717,896316943107244164),(720,127008962543780),(723,19647258394216945212899348),(724,19647332181193240051105812),(725,216055242866692),(726,1044962119425319062),(727,1441187619047596064),(728,213861052039244),(729,222652312633348),(730,24181209923189713613799432),(731,1603340847750471748),(732,26297272838395678129823769),(733,1761364),(734,4705937501351442408240739067936800),(735,116556621946973),(736,14094357434436408025185),(737,62870046267194771252543621),(738,76473782489603825087250604),(739,11806479192865823432752),(740,1843272),(741,1860034478551121942),(742,4612149924927296208937),(743,68726725337136),(746,1585328098239717408),(748,3514649),(749,3547417),(750,7895918115861831000198),(751,56631627333670),(752,6247229764068414440926157362839558),(753,1040432130579267720),(754,3579082728200118861844),(755,9298203974172413337733),(756,17181745321),(758,3252517),(760,869294245563146388),(762,3252519),(763,30829305680793252013326340),(764,3350823),(767,1711436586065633372),(768,1253462),(770,68916667739741308687400985),(771,216060075294796),(772,1253460),(773,70126147164364328548991125),(774,222105241501740),(775,224854020571180),(776,102762421292392473237463065),(777,210014103363639),(778,222657145061452),(780,11363577184513824161817),(781,1531274456545263635),(784,3547445),(785,563003285574426694),(787,3579082728199984545812),(790,3547447),(791,463924092295520287),(792,1711436585126076507),(793,309517654545131344502293037076),(794,1040435979809554582),(800,3547457),(801,29318849387051717337710600),(803,3252549),(805,115154243088435036375621705),(806,1824004580007124998),(810,3023177),(811,1843224),(812,2941257),(813,1044962122311254214),(814,84627943648308485461057558),(815,30528992813381748808515604),(816,1400667318371532822),(817,9445602263833949544608),(818,14020912673430744506413),(819,1878068121400131634),(820,250090185208498719256916205588),(822,562985690770694169),(823,93394131737687874263891990),(825,196820836606022),(826,4612100396326377136148),(828,77378632022259989718745104),(830,31133566489239492302766102),(832,4612122915425703477313),(834,10330505466592283009046),(836,693271811987909748102583615494),(837,41875387953297746902003608734978605221),(840,124826203002631686776643639),(841,14499379546461262888964),(842,6287762404088583343475557809569796),(843,77681748916375592289771668),(848,3514721),(849,14508622630536774728990728),(851,8412530547011919970441),(852,1878060425020194852),(853,563005482785480745),(854,8560329705973257527465),(856,3579051186508106293273),(857,3449189),(858,3481957),(860,29319661214948090383171606),(861,1540278907021221913),(863,16040706221),(864,3481959),(866,89464311009554755215458329),(867,123622995615113317506555912),(868,623991905946996022877976330372),(872,3481969),(873,9298023809293577765012),(875,1860053722890649650),(876,10330505465492771381255),(877,1657385141381111849),(878,250085952787394322802864758806),(879,4612235513113841639501),(880,14648255073431599628292),(881,2535452245765937192140834678652932),(882,824258248953725061),(883,29319402933491865948987414),(885,4612100396326712680473),(886,4612149924927161950256),(891,562985691240513558),(892,309521886043794948981476892740),(961,106115557138606),(965,486428896494166033),(969,563006585048645680),(995,67077457436713),(998,3800484193329906098249),(1004,2892073),(1005,2892057),(1007,104465887043734),(1008,25636610110),(1009,210015109963807),(1010,188022327517206),(1011,4612140932572992053284),(1012,25636266046),(1014,3416421),(1015,4058770140507771895876),(1016,11363577188362718978073),(1017,11363577188362450542617),(1018,3383639),(1020,180875501813782),(1021,3383607),(1022,2547993),(1023,18740379584583234373206036),(1024,25691961310803128658108438),(1025,3416445),(1026,1589839396126556220),(1027,4612235516962065317968),(1028,4612235516962065317920),(1030,1071984270166614182),(1035,194067963502614),(1038,1396149973036736534),(1041,3383679),(1042,3137917),(1043,786456),(1044,584377824689863854081204355269),(1045,127005875314838),(1047,8560320698774472663204),(1049,23690330174),(1051,106115691282591),(1054,105558754000960),(1055,10268344392),(1056,5637734424),(1059,3121473),(1060,4612140935321771196489),(1061,3137889),(1062,210562986934304),(1063,3121461),(1064,30829748429675369062522886),(1065,226505905537056),(1067,107606942186582415551791124),(1068,549499634189041696),(1069,3416405),(1072,1337609226201628680),(1075,1878030185027371028),(1076,25636610158),(1078,3449173),(1080,1720563081526566934),(1081,574473093641755076055350427813),(1082,26297162157928486757777430),(1083,12986944727637813633049),(1086,210015110045751),(1087,3137857),(1088,1855518784765689888),(1089,562985690770702367),(1090,33249260460539738727956502),(1091,109960827248721),(1093,84122639433780),(1094,1253448),(1095,106115355779241),(1097,1441187618577842208),(1099,11363577185613537116185),(1100,210563859578960),(1102,3320765255823988736044),(1104,9445872513898734166197),(1109,9445872497403912134830),(1110,30528955996469640005156872),(1112,103366375415956),(1114,3416373),(1116,25692699239112873404039188),(1118,10268360776),(1119,202317387800623),(1120,30528992889958886600376340),(1121,8781695141206178586793),(1122,855784546259771542),(1123,495431697299800096),(1125,29319845709414273399390228),(1126,3514709),(1127,9297843613625530097688),(1129,3383655),(1130,17531416839961858464342022),(1131,8191322751510859006111),(1133,9335052421375286984858),(1134,15384967400829514850324),(1135,60478508744752),(1137,1153060604975915181),(1139,4612149924927296110624),(1141,16980443329),(1142,824242854582861956),(1143,100615582834820),(1144,3210116308882340356121),(1145,1715930838434857028),(1146,30527775292244086355132436),(1147,1661854653530554376),(1148,208915598639164),(1149,1396151622304153638),(1150,2398324455052759318560),(1151,756683907134595081),(1153,2531625),(1155,8560077473055895593096),(1157,1400688211777126460),(1160,711652310518341665),(1161,3449175),(1162,3137879),(1165,3449161),(1166,3579028678406580731912),(1167,3579028678406714949640),(1168,900803498021822473),(1169,3320765255821304053764),(1170,9298203974172413624516),(1172,3481929),(1173,562997787881824287),(1174,3449129),(1176,855784546461016217),(1177,139100905971886),(1181,574473397570472579475550011524),(1182,76170886956420413016080517),(1183,1387141674270367780),(1184,1646616),(1185,100617461989524),(1186,414379000178720788),(1189,103366241173637),(1191,105559626096665),(1193,9335097462319832473764),(1194,99517748191253),(1195,1396149973036736550),(1196,23690428478),(1197,70126220951332925597876358),(1198,824258248282652820),(1199,1126024165750956215),(1201,22064667280066536146149396),(1202,210562987032656),(1203,4612122918174146879519),(1204,228704928890912),(1206,8523404684932469547160),(1207,10920801280799883444249),(1208,3514711),(1212,208915598712924),(1213,1396151622304178214),(1214,1139534965237235890),(1216,3579082729299630407712),(1217,8412616123095850721344),(1220,188022327517254),(1221,19647332235247982129446932),(1222,1585320401322975264),(1223,4612235510914415558688),(1224,154487893917728),(1226,3210102794234831880214),(1228,37782363340203724858834988),(1231,1153027620096696465),(1233,1744982),(1234,25636585575),(1235,12101424440460527869977),(1238,70126147164364328548991108),(1239,8523296573793340145704),(1240,12544240884268099321929),(1242,4706086072895540145821421006397460),(1243,114861087508179586625601596),(1244,217707194990636),(1245,2140029502323630850052),(1246,218254266122244),(1249,217709342736460),(1250,3579028655863706583048),(1251,30829748465705265861550086),(1252,1026930674592751688),(1254,105565935476894),(1255,12101392913613734617113),(1256,127008962560166),(1258,963857191877664901),(1261,123708884181126),(1262,12392891765746731415928840),(1265,103366375415972),(1266,103366375415941),(1268,495449289687171103),(1269,1040433780048076967),(1270,37783433323421443348201508),(1273,12101501001654193168409),(1274,118209782145156),(1275,2531609),(1276,15385147562959034818596),(1277,32644723813294625893433412),(1278,10920927390936103985190),(1279,213856219611140),(1281,102770058244436240212721684),(1282,3481897),(1283,2924841),(1284,99517749108884),(1285,14508622639543973983731720),(1287,15975263202941212065817),(1289,27808430166941764950343700),(1290,10330424401798990340103),(1295,69520245214845787398537369),(1296,109413689344135),(1297,103366240018453),(1298,16040648878),(1299,32644723813290777401393160),(1302,8781695141208258961583),(1304,1873511190358032392),(1305,563006582968213545),(1307,563006585048530982),(1310,196819494412358),(1311,1040424433863508100),(1312,1711436586065633340),(1314,107598382897330015296585737),(1316,3136320334185749331972),(1317,1040435979809603759),(1318,1477234008990973960),(1319,1253472),(1320,103366240837765),(1321,126458065182804),(1323,124807187701924),(1328,1153027618216861757),(1329,1040432131183132807),(1331,563000535318757407),(1332,1031423832416747653),(1333,131403921899695),(1334,100617462079638),(1336,3800421132487144644616),(1337,1612349146651205670),(1339,1720571882519052391),(1341,69823804974946434319433862),(1344,864788446912512165),(1345,864791745917010068),(1346,684626311486185496),(1347,3800421137436624863254),(1349,9445746381770133438623),(1350,116558434312327),(1351,104465887043719),(1353,139101174472878),(1355,4612140928723895943204),(1356,210015110045727),(1359,125355601207437),(1361,126037453485803870320500809),(1367,1787959290313760772),(1368,1612345298225913897),(1369,224306882363473),(1373,563005485268770889),(1374,1441187618913329184),(1375,3023129),(1379,463906498498789407),(1381,9297978721614351212598),(1382,563003285909782560),(1383,436899197338763296),(1384,1396163717401862163),(1385,1396149973036507155),(1386,869295345343127702),(1387,968380035039117471),(1388,968380035039142047),(1389,1585320401255964704),(1391,1396161518378606614),(1392,1603350193599184932),(1394,210014103330847),(1396,3579082728200118468628),(1399,7121289989798958989471),(1401,1603350193733673028),(1402,208915598712892),(1403,2361457992901419450412),(1404,1787975782988161030),(1405,1711436584052072507),(1407,13134568224769045602309),(1409,10330559509787811454981),(1410,106115557138556),(1412,1139516820879220900),(1413,2515249074903823188992562502352900),(1414,563003285909766176),(1416,12101501004952929615880),(1419,10920927381589449711621),(1424,114852565098902885035974693),(1428,1139540462862303419),(1436,118210385576000),(1437,563009333962252329),(1438,68726389776425),(1439,9297978724913422712873),(1440,1134963737724682278),(1441,563006584780455968),(1442,563009333559468064),(1443,1040432131183337631),(1445,16040730798),(1446,37782658542155949037494313),(1447,15053002578593220976646),(1448,1585320400450560032),(1449,6653437517734143567478510691319833),(1452,14020088513050138124341),(1453,981902380739747991),(1456,227054990278678),(1457,3579082729299630096406),(1458,1603411766250586180),(1459,131404995559591),(1460,210013633650719),(1461,815235655193903236),(1462,250093207781356229803358027796),(1463,37782510945686459863269398),(1465,8412530547011919970436),(1470,129757876101316),(1472,100615985488004),(1473,118208774864936),(1474,1040457421293019271),(1475,549492487027671072),(1476,130857387728993),(1477,17181761765),(1478,25636266063),(1480,846778190912226228570169745412),(1483,67077457895504),(1487,3800421139085892304918),(1488,12544240884268099248148),(1489,1603340847884836900),(1490,4612122917624860639254),(1491,12617964804669589348377),(1492,1126026915805282482),(1493,1387141674270367764),(1494,1396151622304178198),(1496,10330613566177009647636),(1499,1139548159443738805),(1506,1544801748974714930),(1507,1950087779065298964),(1508,130307430326444),(1509,215426352508498191853126098952),(1510,193520556253201),(1511,7121289985950399848601),(1512,1441187618913247257),(1514,11437373174605322559513),(1515,138554371571901),(1516,495449290693918752),(1522,1040432131183288470),(1525,98967322140813),(1526,8523301078498788278405),(1528,16040706225),(1530,3320765255824324354092),(1532,563010433071153184),(1533,563010433071095840),(1536,2793783),(1537,235851083325462),(1539,188029843726358),(1541,13134536697925339783204),(1542,8560104494653659848837),(1545,16040444047),(1546,16040648881),(1547,1400686561704026167),(1548,25636610151),(1549,12544348973408069525524),(1558,4612122914324513988628),(1561,24093081703),(1564,1603336998251765833),(1567,86871083065377),(1569,202315508604967),(1570,911161349414927624460468600908),(1571,549495785898246176),(1572,14094852763865636397081),(1573,1540278906819698713),(1575,14294892568),(1578,1657385142522028080),(1580,3210116305032505925652),(1582,11363649242107862130708),(1584,1044931881915957381),(1585,1153060608667254963),(1586,116551789518869),(1588,3542193746401240399948),(1590,8560329705974398263431),(1593,27203967239142594794635270),(1594,11437373172956055117849),(1595,11437445230550093045801),(1596,210015110357054),(1601,1337602078235050020),(1603,1540278906014588953),(1604,10920688686960707051537),(1606,1441187618107940889),(1608,4612122914324849532953),(1610,11806353092076257017881),(1611,10920801280799883427865),(1613,267425577478541107113669074969),(1614,495443792129089561),(1615,226505905479712),(1617,1612345298226176073),(1618,4612172463818771251236),(1620,563010433473765449),(1621,4501469478078432665625),(1622,193520556802121),(1623,1616860992615784513),(1624,15384967400829514850329),(1626,1724926490199908374),(1627,562997786539647001),(1629,309521886043794948981476966473),(1631,563006585048711233),(1635,12544240880419607224340),(1636,17531453733450004876681220),(1637,10330424396850718212115),(1638,1387177408666705956),(1639,210014909030479),(1640,126034243319974085320417305),(1644,104465887019047),(1646,12101424440460393652249),(1649,1837662170403053600),(1650,1711436585125765173),(1651,7707625167041774001019491640000556),(1652,12986944723789992796192),(1655,1612356293946564646),(1658,3210102794235033206806),(1670,1333101226581344264),(1671,1031423831544316038),(1672,1720442135247331383),(1676,8560329705973257527431),(1677,106115691372716),(1678,869295345343234198),(1680,202317387915335),(1681,11363487112520941248532),(1682,1040432130780553366),(1686,217707195015209),(1687,1783494178157273166),(1689,1711436585126035507),(1693,15237573608719084118071),(1695,1657384041869484073),(1697,88521356869648),(1699,4612077876679308206105),(1700,9445746381771073093791),(1706,3763586205429203845164),(1710,824246153117745284),(1716,1040457421158785193),(1717,7121262956101197283358),(1720,1031427681043259561),(1724,1657381293090275375),(1726,100617461874836),(1727,10847144917140509089798),(1728,1040435979809603753),(1729,6235720160275651002503),(1732,1842018978516606982),(1740,83568588398613),(1744,70126110063690805182537894),(1749,4021678471983831351342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13664f9865909b1 0x196623d841115d1 0x1c2623d88050929 0x54c16e84071321) (w 0x1c2e12f84ec85bb 0x2bda386c23f1911 0x1652387c3070616 0x78c6d044fb89f6)) (q (w 0x1c6665a87e08e23 0x321a392c2370a85 0x36438c475186e2 0x1d562a588f28ea7) (w 0x26f23abc3b50cb5 0x1c3a3b3c05b00a6 0x1a2466e470f85fe 0x126a02bc06500ae))) (q (q (w 0xa9422646898292 0xfcc24a47698ab6 0x12a42798c6c8eef 0x1dee1868bd88ef3) (w 0x1df63f68803136d 0xc6a3bfc2270a5d 0xdaa18dc4a909e6 0x331a1e7c027079e)) (q (w 0x216c1a885050b6e 0x208c43444f38fda 0x2bc34945b78c2e 0xaec0fd812c8d27) (w 0x13dc6068942825b 0xd6a0fdc185036a 0x152c32f4015802a 0x1e061c48d188cbf)))) (q (q (q (w 0x62c263820513c5 0x62c4d684f10952 0x89c15847858952 0x22c2158c1b9145a) (w 0x28c3ef47878576 0x1f7a04fc09f0f0e 0xaf416188b1013a 0x994254809f0aba)) (q (w 0xa3405e8784813f 0x7a40c584c7040a 0x2413284a90372 0x99406e42bd813e) (w 0x81414640dd857a 0x7a2102c18b098e 0x139c06e820514d6 0x994254809f057a))) (q (q (w 0xe043058a68813f 0x288427440dd831e 0x3413284a9037a 0x99425480dd013e) (w 0x8160de8d0e81bb 0x814146c3670019 0x63c1464205837a 0x814273428d801a)) (q (w 0x81606e809f0952 0x13a402582b11449 0x994254828d037a 0x27e10280dd013e) (w 0x25f206ec38d1a31 0xee42974205883a 0x2a643ac428d8ae6 0x34343b842b18f6a))))) (q (q (q (q (w 0x346c3c184b0857b 0xd9e0a387388587 0x27a1c0c0ed14c5 0x14397409f89de) (w 0x74c3a2438d8e5a 0x1dbc00287708963 0x1e1e36d87728f0b 0x1e262bd82b31b55)) (q (w 0x37c3ad47d58aee 0xed41db848e8faf 0x1ae074806a891f 0x1f7614d8d7f0539) (w 0x27fc3268415198d 0x14c02d85eb0bde 0x17be57c8d2e8bd7 0xb5c19581f10af1))) (q (q (w 0xa5614a842c83e3 0x104406c8661053d 0x198618988c48657 0xb8a3f5c15d1b05) (w 0xc4c16142e38622 0xc461b886b88587 0x5d202fc23b00bd 0x119c006417580b2)) (q (w 0x346c6c0423b84da 0x35a40c3893a88cf 0x21fc5e846b98952 0x244c21f47f79532) (w 0x269442c86fd0206 0xfec67448058a3a 0x2abc5858bb087f7 0xecc363805b00a6)))) (q (q (q (w 0x11cc23d81551386 0x3624665480b88f2 0x1b1c02d8053063a 0x150c0f684b88d8f) (w 0x1bc436886ef0d66 0x346c15441ed8a96 0x13c41b084c88d67 0xad4159829a8993)) (q (w 0xad605f828e8567 0x10fa278c0d916c1 0x7c427646f181b2 0x98412f85490526) (w 0x7c617f829b053e 0xe820eec25103b9 0x9fa128c3a3077a 0x97e12c829b14c2))) (q (q (w 0x275407f83bf1b01 0x104466340ff8012 0x67c28e84fa8747 0x19ec2a68a0e877b) (w 0x2cc0b98611095e 0x216c3f68856895f 0x18461c7865a8a9b 0xfa41e9849f0085)) (q (w 0x2034356888f075e 0x10e0da855904d6 0x89c1c7804b026d 0x21651283e9010a) (w 0x256c1da80070d91 0x22209bc4a90cb6 0xc54498408981b2 0xebe247813e84d7)))))) (q (q (q (q (q (w 0x31ca035c15b00d5 0x10c42158413082a 0x203e13282ac82b7 0x233430386f30acd) (w 0x29241c18cc70c92 0xff41fa803909a2 0x14ec0878b17139e 0x194c366854312de)) (q (w 0x141411e85d30bfa 0xe6032835109e6 0x2d3a1c1c41300f1 0x6d4187453b9b12) (w 0x14143188ab2861f 0x143c23f8cba8acf 0x19261b88b108c0f 0x5ac4e882790b41))) (q (q (w 0x24b40e68c97032e 0x16ba13cc0651236 0x1d9c2d982b905ea 0x2ec408880ab00a6) (w 0x1a6c32085db1006 0x15a15cc98d0d4a 0x9e436740579236 0x10045c4851b0db6)) (q (w 0x1b1c1d942f5847a 0x8cc17d8c948b5f 0x162c15c8aaf1372 0x2bec35286410a1a) (w 0x5544c6869b1006 0x6060c08bec8573 0x11f424a83c10aed 0xf0606a837c85f7)))) (q (q (q (w 0xd0a0bdc5eb02f5 0x1cf2174c2e90b3e 0x14740d643438f06 0x1e0c0c5828e8a1b) (w 0x3922c5c317106e 0x52437345eb8876 0xf6e3f683da8db7 0x10de52b8437051d)) (q (w 0x1b9e3f48b8d17e9 0x4ee0da813b0551 0x1c2a339c6731349 0x2dac5b9426184c2) (w 0x1fa62688c868e17 0x1d3a408c47b0855 0x2cc61641938326 0x2cc23d846a9027))) (q (q (w 0x74e0e9874e88d7 0x3174238854f1425 0x13ac2e988b502a2 0x153c43341518166) (w 0x2cc27583930ba6 0x85401d89ba8727 0x2d45c382d905a2 0x2c345fd8b63015a)) (q (w 0x104432c89810aca 0x151c5c3421588f6 0x18b456f454f96c6 0xe7e1cf8744902b) (w 0x1f0a40cc0770e8d 0x100455d85e50822 0x115c2d245e588f6 0x131c1b185189037))))) (q (q (q (q (w 0x64427784a90b42 0x171c4238b58903f 0x131c0c783688b8f 0xed4492851906d6) (w 0x13940f181bb071e 0x136254804d09ce 0x12a46b480290d71 0xed4297402989de)) (q (w 0xda401681e306d6 0xa9c52641bb898a 0x12a4034851b0802 0xfcc0d542a789de) (w 0x10be0aa842f113a 0x2b6c21782cd0fe1 0x18fc3528d2307f6 0x174c2ec85db116a))) (q (q (w 0x1940aa80b30226 0x6f41248b84885f 0x131617a87708493 0x124435cc5a51715) (w 0x85c41548218642 0x12a4146841a842f 0x27c40f81e503c6 0x20b628c83688837)) (q (w 0x13bc2548c1300d1 0x10361f2840c9063 0x1a420688310121 0x103624884ef0952) (w 0x280a418c4530e8d 0x1b54366862110b6 0x208403b8830906b 0x127c10b4839813e)))) (q (q (q (w 0x13bc25481b503ae 0x20ee5b3849e83af 0x18f436888870a7d 0x18d448882f30662) (w 0x103422380d71a4a 0x160412980d79752 0x9c26389530a06 0x1a428d84c30046)) (q (w 0x118c06e8b8b0642 0x27c29e80090922 0x12a4277882103ae 0x8454080d6804f) (w 0x140c28a858117d6 0x1da40138b7d0b42 0x6e41da83ed0a7a 0x118c41d84e90cb6))) (q (q (w 0x1a428d84911716 0x208419084ef0952 0x1cfc41c809f03ae 0x14bc0c68322804f) (w 0x3ac69285ad12a6 0x1411e89e90eba 0x11543a281d70f0a 0x146c04f802708c2)) (q (w 0x208427784a900d2 0x13143d640278e7e 0x208403b872f03ae 0x116c22c844f013e) (w 0x2ea2013c73f004e 0x374261826d083e 0x1d0206bc4ef0952 0x1b441534027804e))))))) (q (q (q (q (q (q (w 0x37637e86ff1236 0x2e1449e841b0019 0x12a42978a25076a 0x6365c5859f09de) (w 0x89c4e88249071d 0x11640c681b90a5a 0x54c1c9418d889e 0x18620a9c7b70e2a)) (q (w 0x1c4a129c47b0cde 0x54c129876f05ba 0x1d3c1d3816b0122 0xdbc24f838f0b42) (w 0x140c1e683cb040e 0x27441248257018e 0x29ac2d68369105a 0x6e429682270452))) (q (q (w 0x2e2c2cf81e3043e 0x1a40c6809f0e7a 0x2fe20a9c4ef0952 0xcdc04a8c3f0b7e) (w 0x28c1558ad50672 0xea4006826d0aba 0x1244231874f06c2 0x4045c5859f0a36)) (q (w 0x13bc254806907de 0x1c4c3c587aa8147 0x24844d742078ede 0x19ec2ed811311fe) (w 0x30fc1cf8207085a 0x103c28181fd081a 0x2b5c2ae84c70046 0x1da406b86c9079e)))) (q (q (q (w 0xd2c14680a308a6 0x2e14416892503ca 0x2d2c1da83ed09d2 0x6340a9852f144a) (w 0x13bc2548069013e 0x9c39f8b8b0b3e 0x10c09d40a38202 0x140c403404389de)) (q (w 0x131c23d85650802 0x114c06b81230e56 0x24943a7843b08aa 0xed441681e5051a) (w 0x29ac04f80430a5e 0x167c27784a900d2 0x30fc10a40d79716 0xea404a88410e5e))) (q (q (w 0xce419b839508c2 0x241558ad50d92 0x157406b842116b6 0x20b449281e5051a) (w 0x2d2c1da83b907de 0x27c39e8a6b0a5e 0x12a40348043031a 0x13bc5c5859f0e9e)) (q (w 0x13241b7868a812b 0x1cbc006862306c2 0x27c25484610f02 0x184206bc4ef0e9e) (w 0x80c0c883b5000e 0x12a45be85a1124a 0x50c5a2415389de 0x289427482a5023e))))) (q (q (q (q (w 0x20b426381e30a06 0xd94016802b0046 0x13bc2548069013e 0xae0218b8b0b3e) (w 0x23bc1da85ad0a5d 0x118c0a9802b0d92 0x634248809f01ae 0x1d3c25480690086)) (q (w 0x9b42778b8b0b3e 0xfb43b4402b812a 0xac41d84e90cb6 0x63405180950e8a) (w 0x12a403480270086 0x1d22013c73f09de 0x10e5c5802b8b46 0x8f45ac82790ddd))) (q (q (w 0x325c2a48c82812b 0x1d0416a823d012a 0x213c2bc40958e7a 0xb540598565050a) (w 0x2543ce87ab0147 0x114c38f873d0e9e 0x140c2d0816b089e 0x25604f845516fa)) (q (w 0x1c8c3b580a30edd 0x10c22a874f012a 0x113c0b585030e7a 0x2562d0809f16fa) (w 0x2cc04880db0e2d 0x1cc43dc87af0792 0x28b411484510f46 0x10744af81e9043e)))) (q (q (q (w 0x12a428983bb0ade 0x2fac39e804308aa 0x6440108453089e 0x168404f8b7d0406) (w 0x2541c5836f09de 0x1c5c059805e812b 0x1dcc3d187310f72 0x2d2c1f7809108a2)) (q (w 0x13940dc8a810cb6 0x113c010809509d2 0x5ac5f582030322 0x1cf42548b7d0b42) (w 0x13bc22a8043013e 0x194430896e8043 0x1e8c39887af047a 0x65c1b784510ee6))) (q (q (w 0x12a41c384e709ca 0xd2c02184ef08aa 0x1e43c3405f8042 0x10b421882d50826) (w 0x2cc329885b11ba 0x10c416a838280f3 0x17f442d88dd085a 0xdbc274819712de)) (q (w 0x1b3c03c8cdd0742 0x8f4059806504f2 0x1e8c39887b90f5e 0x1144229844f0ee6) (w 0x17c28d84ef0952 0x1cf422a80210696 0x1cfc0138043013e 0x1f0403b85a48043)))))) (q (q (q (q (q (w 0x140c2a48b5880bf 0x188437984c704fe 0xa5433d88cd02d6 0xb540598411085a) (w 0x2a140a5872080f3 0x1d6a04ac7230e0a 0xb5404a80790fee 0x2e2c250813f0e82)) (q (w 0x157404882a50546 0x1084263857303fa 0x24016802303ca 0xd2c1b583cf105a) (w 0xee41f183eb07ce 0x11744ed8153076a 0x139404f873d08ae 0x12a427784e7037a))) (q (q (w 0x1cea03cc0430e92 0x2443a187070f16 0x8c263850303fa 0xfbc41686c9005a) (w 0x12a432d83b507ca 0x54c1e7834b09de 0xb622e8457013e 0x78c1b483cd1059)) (q (w 0x11740a9802d144a 0xb604f84ef0952 0x1e401685a50709 0x10c3a784ad099a) (w 0xb639f80270042 0x194c15e83c70741 0x1dc40328cb10bfa 0x1e41a5815280f3)))) (q (q (q (w 0x115c22e87b70f5a 0x1e8439787c105aa 0x10c04f873d005a 0x9c3a7873f0042) (w 0xb422f86b8805b 0x1f02016c0270086 0x116c021c745000a 0x84016881908be)) (q (w 0x8639f8027013e 0x75c09d87810475 0x12a4277873f0042 0x139c60a83d28043) (w 0x9e0da84f70d5a 0x7e44e6806f1ab9 0x15646c081b50302 0x27541b6835c805b))) (q (q (w 0x7d4016831904aa 0x360429783b5036a 0x652016c55914d6 0x125a037c4670d2e) (w 0x30fc2df80799066 0x27340d9874f0e92 0x34078809d00de 0x7540ed82c500f6)) (q (w 0x146c535802d18c2 0x11742308459036a 0xbcc229882b0ac2 0x13dc01385591b02) (w 0x7e410e806e805b 0x342f181db013a 0x230c1c483a701fe 0x9c2ac8d81005a))))) (q (q (q (q (w 0x118422e84531056 0x9e0da84f70ac2 0x1564356844b042d 0x13dc0da82a9055e) (w 0x145c245858e805b 0x7d409689cd0b4a 0x114446b89f518c2 0xed42b081b5089e)) (q (w 0x154c3bf83ed0772 0x2894356855917ca 0x84013802d044e 0x55408e406f89ee) (w 0x1dc3d0872f0f5a 0x171202fc5a500be 0x4a4143843503f2 0x8b423185a500be))) (q (q (w 0x1f0c624876080bf 0x1fd441182b11816 0x2462e985d10fda 0x1d8404ac4111a8d) (w 0x104446040a38f86 0x292446040d786a2 0x16c1a887e708fe 0x1eb404a875881b7)) (q (w 0x24408580a301b6 0x25601a87a08123 0x51c3ae80d70eb1 0x1cba048c0a30122) (w 0xbc04a8091006a 0x5ac0fc800d0632 0x134c14380a7013a 0x128c1ea81fb0e8a)))) (q (q (q (w 0x1d3c22b8be5018e 0x7d4096805f0b3a 0x154c2ac806f036a 0x1dfc1da8a250d5a) (w 0xb4179851b044e 0x13dc01080270ac2 0x14142b285c68123 0x1d3c116802d05e6)) (q (w 0x13dc01385610b3a 0x1e7a051c74b0e7a 0x115c04880a3012a 0x6d40fa812d00be) (w 0xed428d82f30ac2 0x1ab42ac85530efe 0x9c0168227144a 0x17e03784f70042))) (q (q (w 0x273410083390125 0x65415d84d280df 0x3c404e806f03d2 0x76c020807d001a) (w 0x6d402f8c6103aa 0x1dfc1f78b4b0ac2 0x2894356855917ca 0x84013802d044e)) (q (w 0x942e1405f89ee 0xc3c0ed800d0262 0x3ac08b811901da 0x2f9402f81d90212) (w 0x2d2c1f786ad0ab2 0x6d4113877f144a 0x84013802d09ee 0x94047813080bf)))))))) (q (q (q (q (q (q (q (w 0x4642cd830f03b6 0x76408480eb022e 0x20642d24025836a 0x13dc2b081f50146) (w 0x1dc40d407d836a 0x1f404a87a10f3e 0x3f404e88b100fb 0x6d427b856103ea)) (q (w 0x23e013802d025a 0x166c00f8a0900f9 0x23c07883bf0632 0x942b081b503ea) (w 0x112c1c783e307d6 0x13dc013802d0096 0x1d6454b875a803f 0x12840b4407d8ec2))) (q (q (w 0x3c40378467003a 0x31840ea8221001a 0x15840da8025003e 0xfac1f183b5005a) (w 0x9c27b844b071e 0x230c097880d0096 0x13dc01081b500be 0x15c367401d8e7e)) (q (w 0x10042498d3f0bae 0x19428280e502aa 0x1fd45c8401f84e6 0x247c24d83710d32) (w 0x21a2012c0650802 0x200c31840279132 0xd541a7869b004a 0x26da012c91d0936)))) (q (q (q (w 0x19dc46686b50de6 0x12e00e873a805b 0x250a02bc2d70c1d 0x13cc57080a702d6) (w 0x331a02fc3510fda 0xb62828351005a 0x1e943ce8a970f3d 0x19402f8a3080df)) (q (w 0x17e3d2879d0f3e 0x59c0b5892113b9 0x1e0c1a489e30286 0x65c07c85a3066a) (w 0x17743ef8a6d055a 0x40454680a704ca 0x24656a8740811f 0x3144f2878300bd))) (q (q (w 0x2d1c04880c7013a 0x195c080801d011e 0x1cfc22e802104ca 0x2d1c3c1405f814e) (w 0x1c6be806f01fa 0x2dcc0b582cb0012 0x114402f89430512 0x99432b8101003a)) (q (w 0x115c39f845d0042 0x1d141a88ae080bf 0x17f43f6874b0e86 0x5ac15481970392) (w 0x9942ba89430da6 0xb2047c23d0642 0x1d1c3a187450822 0x23c05384510e96))))) (q (q (q (q (w 0x8422e805f08ae 0xb639f89e50596 0x1d2c3a283a30071 0x65c4b785fd10b6) (w 0xb4062809d055a 0x115c04780a70e86 0x404010805f047a 0x1cfc22e82650cae)) (q (w 0x1722016c01d0e76 0x1d2c39d8745095e 0x195c016873d08ae 0x12c2016c01d0042) (w 0xb6016874f08a2 0x1e943cf84af0f39 0xb622b802c8073 0x270a02fc3131495))) (q (q (w 0x2a408287670622 0x27f40a081ce811f 0x18e42fe8abd0662 0xda048c23d02e6) (w 0x190c02880378b66 0x5cc11e87ab02ea 0x1d2a049c15511ea 0x35e3a180a3895e)) (q (w 0x317206dc4550e3d 0x72c2fe88b5073e 0x1eec3d5817300ca 0x95c157819701ae) (w 0x2b6456b83150e7a 0x22b207cc44f08a6 0x5243a1840100ca 0x12c06d85bb08a6)))) (q (q (q (w 0x12c06d80f90e72 0x843a580210e7e 0x175c039811281f3 0x3940aa84930e7a) (w 0x1cf2039c0650f3e 0x97404940fd81ca 0x2cc04888b50c32 0x3940aa873d02e6)) (q (w 0x12bc07e40918f3a 0x36c21d84cd0122 0x3e4025802108a6 0x10bc39e4093889e) (w 0x24c3d287b101ca 0x36c025843b0042 0x1eaa049c0f908a6 0x113c04987bb00e6))) (q (q (w 0x10ec010845301f2 0x1a8a039c0db0096 0x24e0328155047a 0x3e606381731672) (w 0x1d0c07c844f0f75 0x1cc06d85eb0e7a 0x3e6025802108a6 0x282c0b6803d05d5)) (q (w 0x8f4049828b0b52 0x12bc3d2876102aa 0x1ec2049c0b300ca 0x3f2048c4230122) (w 0x133407c80910126 0x3dc06380db0876 0x84229873f00e6 0x17c3c140918096)))))) (q (q (q (q (q (w 0x1b6a049c26513ca 0x1ec43b080f98802 0x5440a4875881ff 0x113c3df4105895e) (w 0x4263e887b5095e 0x4143ad80f90f55 0x31c227859f01fe 0xf44e340f981ee)) (q (w 0x93c36e86a30416 0x1d0c0b9840100ca 0xb4416c80c7099a 0x114c07c81090d56) (w 0x1cf4010804b01b6 0x1cc4fa80910126 0x113c3ad40f98e7e 0x3e40a48759095e))) (q (q (w 0x27d404880930e7a 0x1cfc03980f708a6 0x114c07f804b01b6 0x36c03980c701ee) (w 0x12e39f80210096 0x21a43f2803b034d 0x2b405a803b9312 0x27e4319867f0df6)) (q (w 0x100c3a2407388f6 0x2d340e94091800a 0x1854291806c815b 0x201c306847d08ea) (w 0x1b620085650f8e 0x141435582d905a2 0x1d1c201874f0e8e 0x12c3a180ad0e8a)))) (q (q (q (w 0x843a58021003a 0x5642308732815b 0x1f0c3dd80050fa2 0x104403940b588b2) (w 0x1ce0b987450a0a 0x1cc3a7846100ed 0x2d422c839504e6 0x1d1c010804b015a)) (q (w 0x1ce00e873b0096 0x1d2c3a1805d07b1 0x1bf432886af1226 0xbcc06387e1046a) (w 0x340de8a8f14c6 0x24c3a78b73017a 0x17622c840304ca 0x100403285050049))) (q (q (w 0x963ce87a50f52 0x10040d5895501a5 0x99402e80250e86 0x1ca2012c4590806) (w 0x126c02e869f068a 0x1ccc3a784010a0a 0x116420180250e56 0x2bbc0468c3e804b)) (q (w 0x7e45318041008a 0xc7c4f1800d153e 0x17c5b98783017a 0x1060a182650126) (w 0x1044a782b70e51 0x9639d845b004a 0x1cec01280e5189d 0x1bc533807c804b))))) (q (q (q (q (w 0x250c541816b01d6 0x279405f847b0596 0x1d14048870b0e9e 0x1d1c13284610702) (w 0x12c42d24041804a 0x118c01284f50ac2 0x1d3a020c0250082 0x1163a280050bca)) (q (w 0x1d3c23d89c90c65 0x1ec43d58411000a 0x1d3c13b874480bb 0x17427a85610b3e) (w 0x29c4f1816b008a 0x24c02f8b730f06 0x99401287470082 0x7c3a140258e7a))) (q (q (w 0x7e3a587410e3e 0x8402580730049 0x76016873f003a 0x7600e802d0e91) (w 0x1ca2010c0d70e3d 0xb63b580258072 0x1c7a01cc4b10e9d 0x13c430b404188b6)) (q (w 0x256c1da8540808b 0x12e2548a250a5e 0x1760d8824503a9 0x16841b18bd7086d) (w 0xf82037c4a9098e 0x1ce00e80690886 0x1de36683db0d95 0xa2037c18700dd)))) (q (q (q (w 0xa627b84a90bce 0x33421480190075 0x1bbc3fa882310da 0x1043a240198dd2) (w 0x2143ab86c88077 0x12a45c485e708c2 0xb1c673404189ee 0x1b5c0f686e680fb)) (q (w 0x128c03e86e91046 0x146c292852300d2 0x201c23a847d004e 0x159400e82590802) (w 0x301c4e8407d8a0a 0x104423d8018810b 0xb2200cc09b04ee 0x1eb2048c03b006a))) (q (q (w 0x1d544bc409388c2 0x1f0c42483510a0a 0x259c3ae815d0082 0x124400e80930802) (w 0x108c0d9874f08f6 0x209c38f803b0122 0x1e8c009803a8083 0x1cba048c0410f82)) (q (w 0x24401d845f0026 0x24c22f87288127 0x72048c0410122 0x11843a1803b0136) (w 0xd62049c7470122 0x24c01c40ad85a6 0x306a01cc03b0846 0xb5442d84cb008e))))))) (q (q (q (q (q (q (w 0x104443e85310df6 0x1ca400e804788f6 0xe3439b872f0082 0x24401d84230072) (w 0x9bc5d4403981b6 0x138c388403b8ae2 0x10632d8a2517e2 0xa7a048c4510e91)) (q (w 0x1df2049c29b04c2 0x1be205ac50506a2 0x34e2b283510a0a 0x1d3a06bc2d90dc5) (w 0x182207cc0050136 0x1d1207fc45503a6 0x116c413801d0136 0x1b204dc0ff0c02))) (q (q (w 0x79c005406d8a0a 0xedc24787590efe 0x1b2449583e9144a 0x2e2409c8007026e) (w 0x7414884a909de 0x15d422a84910072 0x644bc400b904e 0x2c3d8803988f6)) (q (w 0x116c04d883f117a 0x3fc413801d08c2 0x128c0d0400b8e3e 0x4162cf84328137) (w 0x74148852d0095 0x20bc2d0404b89de 0x42e144873c8213 0xda208cc0df0ec1)))) (q (q (q (w 0xd443b741298d7e 0x205c2ea412f8eda 0x55417f854e8263 0x2dc1aa8076826f) (w 0x1b411b816f0e4a 0x194200874b0a0a 0x1cec3a18719060e 0x1b600e800b01b2)) (q (w 0x4da03bcb890e91 0x34bc0db40b781b2 0x18ac0f84137937a 0x7400580d90c7e) (w 0x1540ce83008277 0x18b417f869480ab 0x33209fc01d0016 0x15405c813f0d0e))) (q (q (w 0x15600e800b047a 0x15457f8a07162d 0x156282823d0016 0xb5c58b82ff0125) (w 0x175c3be87fb140a 0x15420585d30ba2 0x8f4005801d01b2 0x200c09d40558a0a)) (q (w 0x150a049c5d30bb2 0x1a1c36a8ba7072e 0x8f405c813f0832 0xd54282801d0016) (w 0x2e40ce86f68173 0x1541aa80930816 0x1eec005801d01b2 0x34841ce40558326))))) (q (q (q (q (w 0x24e366865307ea 0x2f6205cc47b0571 0x248a066c9c30a46 0x4ee5818a1507fe) (w 0x244c14f83c7174d 0x344438186fd0c5a 0x7400580d905fe 0x4fc40a8702827f)) (q (w 0x2c06c82ff1a22 0x1d1c3a0813f803a 0x12a408441418a36 0x504026410989de) (w 0x16743a780290aca 0x7414884631716 0x13bc39e800b0202 0x4fe2b2813e809b))) (q (q (w 0x139c1b781970655 0xbfc09f851b0b26 0x1e8c3e080430e9e 0x74026845d0f72) (w 0x24427784a90016 0x4fe65b874e809b 0x10c00587c1003a 0x26c2021c0910f46)) (q (w 0xdc420883a30bde 0x2ac09b414186ee 0xddc1b884110162 0x4c39d41378016) (w 0x2c2e481370cd2 0x7cc0bd4013803a 0x1fb457080b51796 0xd443418929139e)))) (q (q (q (w 0x19fc42d83a30162 0x4c20880d90882 0x4e00e800b0b92 0x25627b80950ac1) (w 0x502058c67f0d75 0x1940588bcb10b6 0x260c04a876b0163 0x7420880130f3a)) (q (w 0x288a009c45d0016 0x2d42798ae10596 0x1d1a04ac3510fda 0x10c3a581d30026) (w 0x1eda009c091009a 0x1ee422e87ab00aa 0x15842ce813e8087 0x1edc021876f09ee))) (q (q (w 0x244009879f0f72 0x4e005801d009a 0x10e3d184510f41 0x1cf2009c2fd0025) (w 0x2f451f404d80de 0x295c2f8856b0186 0x12aa02ac05d0f06 0x2c400e406f8b46)) (q (w 0x1bc1a884110016 0x2e2c16483df0e9e 0x1cf400987490b46 0x1d242d182c90e76) (w 0x1d2422e87430026 0x1d1c3a484570e8a 0x21a2009c74908a2 0x167c28d874f01ba)))))) (q (q (q (q (q (w 0x3940328b8b1712 0x1cec39e80130016 0x1d3c55d801280df 0xa43a2874b0366) (w 0x1bc4d1873d0366 0x12e419286ae8053 0x9c28d80690946 0x7400584010a0a)) (q (w 0x13dc02a816b0026 0x404014843b08c6 0xe5400984910016 0x1343a7874b0e7a) (w 0x10ec23184f70366 0x124400581010052 0x1b2013c3950026 0x1b2c39d8065054e))) (q (q (w 0x23ac3a783250ca2 0x9c1ca80130052 0x1c1a026c01d0016 0x1b6c39c808305ba) (w 0x7406c873b0802 0x2c014804d0abe 0x9e39e80270026 0xa61b887f90c91)) (q (w 0x1a741a6891b16a5 0x1b1c4c6864f0766 0x10040aa8acf1016 0x6a2026c2ff0b0e) (w 0x17e4159829901aa 0x8cc11c83b3113a 0x1a94449832d07f6 0x1342ec85db0c7e)))) (q (q (q (w 0x2b3c3fd88230b0e 0x2a026c15505fe 0x7c3a7405585ea 0x108c39e82a70806) (w 0xe54248810108c6 0x175c368892900ca 0x2c06c894f0d0a 0x1cec0098027003a)) (q (w 0x154072401f8e8e 0x1cf4005801f0876 0x1cec01387410026 0x2e8442d8968803f) (w 0x1b617f8acc80ab 0x253c3a38325193d 0x2d44405887680df 0x1d1402685d10d32))) (q (q (w 0x10ec0e1894f099a 0x7c27b806f089e 0x740058013004e 0x2e0a00fc0270e82) (w 0x1cf4005860501ca 0x19e2013c01f0026 0x157c3b6879d05ba 0x7c009873d09ea)) (q (w 0x7c3a1404d8016 0x11642df87d480df 0x13419286e900de 0x159406f87530616) (w 0x2c06c8013196e 0xd43a240b1803a 0x13dc2b0874308b2 0x1d0c418801f0162))))) (q (q (q (q (w 0x113c3d640b1803e 0x114c3b840b588b2 0x184c00e40bd8eda 0x114c3db40c38a36) (w 0x9a06ec0b50f56 0x1ba072c4f709de 0x146c463406f88a6 0x9c05e8b89047a)) (q (w 0x23ac3d082ff02aa 0x1d3c00280e500de 0x2c009801f0162 0x6c44834027803a) (w 0x134c05383d0817b 0x9c03d80bd1266 0x1eb417f811b0e2a 0x23ac3d08155003a))) (q (q (w 0x1d3c002873d01ca 0x4c037801f0162 0x11643da40278016 0x37c026406f8f7e) (w 0x2dc41e81b311d6 0x9c06e80d900de 0x7c009800b003a 0x2e2c08240278162)) (q (w 0x11c439e81b30b3e 0x327441e4027804e 0x1a642ea404d800a 0x20f42378155024e) (w 0x13606c8005009a 0x7c05a84530961 0x9c026801f0e86 0x7c009800b003a)))) (q (q (q (w 0x1d0a009c0b10e9e 0x24138401f88a6 0x5e00b8746804f 0x9cc0058101003e) (w 0x9cc00b404d8026 0x5e00581010026 0x13bc254882916f9 0x14544f589d080df)) (q (w 0x236c037853d0892 0x113c0268395076e 0x156c27784a9002e 0x9cc1388009014a) (w 0x2600e82910026 0x163c2cf831b05dd 0xeec28985890252 0x4c13985550012))) (q (q (w 0x265c484ef0952 0x208c30c8d110f3d 0x9642e985d1116a 0xb3436c8850814b) (w 0x224c19688fb03de 0x344438186410c5a 0x253c3a0825905fe 0x11145d48563014a)) (q (w 0x196c0e181b30412 0x424094816b0a5e 0x2410283bb0a26 0x9cc005801d099a) (w 0x2e2428d844f0026 0x5c277804d0952 0x55417f80788013 0x146c00e81b30e82))))))))) (q (q (q (q (q (q (q (q (w 0x2c00484711712 0x14f40138ba880f3 0x11141b485130b0a 0xa44297865b03c6) (w 0xe540098273003a 0x12a400b844f009a 0x2e24004807909de 0x2600b84510e92)) (q (w 0x79c228852f00ed 0x10b2004c0170012 0x1e8c059897b1802 0x5542de40278f72) (w 0xd2c013802304b2 0x107c00681890b42 0x27440cb840f0ef2 0x139402581b3003a))) (q (q (w 0x2c080845112da 0x1341ca84ef0952 0x4c1398017089e 0x12c0d987410012) (w 0x404228896d09ca 0xe5427784a90016 0x9cc00b844f009a 0x432011c0090026)) (q (w 0x18ac0a185d9073e 0x31c07d829d027a 0xec5d4844d057e 0x1de42b880230142) (w 0x12c1f683ef03d2 0x139428a8197044a 0xed44b6806f13a2 0xa4425484ef0012)))) (q (q (q (w 0x4c12c82730202 0x1341ca800b003a 0x2600b844f08a2 0x482011c5bb002d) (w 0x1d9c013c2e113ee 0x33406580d5137a 0x11e420082591002 0xee059805508e6)) (q (w 0x14e2013c05b004d 0x148c2848177106a 0x1f72025c9c31372 0x16d42ec80530c56) (w 0x12c2fa8aaf09d6 0xec183830b004e 0x96402a847908e6 0x189201dc4010166))) (q (q (w 0x26f43ee841509ae 0x22e2025c5f5155e 0x174c1be405b8cbe 0x26e46688aaf0096) (w 0x964183830b03c2 0xe92037c1770166 0x354029881d0582 0x161c61c8a4880ef)) (q (w 0x216c3f68703198e 0x310a03cc6250c5a 0x41c2fb83a50caa 0x1e4569829b12ae) (w 0xec200806f00ee 0x5e412c80b300b6 0x1e944c1803b80b6 0x1be059839504b2))))) (q (q (q (q (w 0x26e41f9852b17b1 0x1d9c4e240779386 0x32c17f815500ee 0xd3446540778802) (w 0xb4c200807708f2 0x262c4008acf059a 0x2cc12c815505fe 0x1dc012806e80ef)) (q (w 0xea012c3950202 0x2cc12c8775025e 0xee1ca80250642 0x8c00480a30099) (w 0x6cc01d800b0026 0x113c0048023004a 0x4c2ba804d002e 0x96266801d0016))) (q (q (w 0x200406580d5006d 0xbfc05982591316 0x18ac2ec810e806f 0x2abc0258bad00a6) (w 0xee25780b304b2 0x270c42d8413198d 0x16641fe83f50df6 0xca44dc852511be)) (q (w 0x5dc01b82ff059a 0x964059805b02f2 0x3542fb403786a2 0x8cc47d8bad15a6) (w 0xdc66883ad0c4a 0x5e43d182ff0076 0xd443b9805b0366 0x2cc01287c9095e)))) (q (q (q (w 0x4c12c84cd0046 0x1144026800b003a 0x9a004c009002e 0x40c14e4017815e) (w 0x17ec45a87fb18ba 0x19412c846d0bfa 0x9613a8c5c8047 0x1972013c2cd1315)) (q (w 0x13b4557829d0ffa 0x214201bc2591372 0x43c62e82110066 0x18b42ed8621103a) (w 0x21d416c82d10d0e 0x2cc20885b90882 0x1f043e487b901b2 0x243a7403b84b2))) (q (q (w 0x159460b8bac8097 0x1fcc2218616809b 0x20442a385fe80b7 0x1bd40e387c108f6) (w 0x225c30f8621119a 0x1174005801d0166 0x5cc004874f08a6 0x143c00a406f8026)) (q (w 0x27fc32284bb0972 0x187402880590d6a 0x5cc12c8c5d004a 0x14623e857c802b) (w 0x1441ad85050979 0xa744ff80d70c8a 0x1fec35a86f501c2 0x96430b861d0c42)))))) (q (q (q (q (q (w 0x116422e87b902e6 0x106400a80af0a8e 0x1bc06e80d90a96 0x741ca80090e9e) (w 0x1aa2028c00b0026 0x35c14e86250a0a 0x54057805104fa 0x1d3c12c854b0832)) (q (w 0x36400981730012 0x2c1ca806f01ba 0x33d40094015803a 0xe5403780dd01b2) (w 0x14600a801d0016 0x1de06b839903bd 0x16605780590049 0x1dc054804518b9))) (q (q (w 0x36400a805100b2 0x7412c806f01ba 0xe54004874f0016 0x1bc400540158026) (w 0xb444284045803a 0x1a4c1408bab02ee 0x31d43ee82110be6 0x114343862d0c42)) (q (w 0x243a78259099a 0x2c06c80150026 0x26c3334045803a 0x25c4380856510d2) (w 0x133401d8ba70cfe 0x117427a800b04b2 0x243a7845308b2 0xee00e84ad0026)))) (q (q (q (w 0xee01d803d0089 0x5340b581dd0e29 0x188434d8045912e 0x20443d0867b10b6) (w 0x1dc423d8c910166 0x2c00e87c10f6e 0x114c22c845d09ea 0x14600980090e9e)) (q (w 0x14406c803b1329 0x2c00e801304b2 0x1a84022403b802a 0x17fc37a86f30c42) (w 0x1dc423d8c910f42 0x2c00e87c10f6e 0x116422e84f50026 0x54004874f08a6))) (q (q (w 0x1c4a022c03b0a8e 0x29045e682cb090e 0x1ba434c82f30eb6 0xc943a980df107a) (w 0x10443dc876f196e 0x5401d8547008a 0x117427a800b003a 0xe54004874f08b2)) (q (w 0xa740cb8084802b 0x1c0c37e862d1226 0x1eec5c4851b10d2 0x117400982590f72) (w 0x54004874f08b2 0xee00e800b01b2 0x1dcc3e480350bd1 0x2c00e803b08d6))))) (q (q (q (q (w 0x4c004874f08ba 0x562298747002a 0x2c00e81c70025 0x11643a28831002a) (w 0x5ac2db8280802b 0x2e2428d8565136a 0x7412c84a909de 0x4c005847b0166)) (q (w 0x2fd4557881c806b 0x154428784131386 0x18b42b287770aee 0x2334379885b0d36) (w 0x225c0bb82590242 0x2cc5d0867b0c42 0x1704251803b88f6 0x1e745d086711046))) (q (q (w 0x11ec05980151922 0x13dc009801d0016 0x324401a87a5005a 0x4c00581010846) (w 0xb62dd804b002a 0x21a2012c0650049 0x26e201ac62d0e06 0x2abc3a2881305b2)) (q (w 0x113420f800d001e 0x255c063830b060e 0x13a40cb8035053a 0x31b4020896d07da) (w 0x124412c82730202 0x2c84218400f8a36 0x216c401817d112e 0xcc08785d3116a)))) (q (q (q (w 0x26e442885ed0002 0x11ec40982d90166 0xc2c18387450aca 0xd4063829b053a) (w 0x96426683ed0aae 0x172000c51b0386 0x2fc40f1803390e6 0x137426f80010a5e)) (q (w 0x9cc005801d001e 0x13dc227804b0026 0x6c412280328003 0xec3a1400f83c6) (w 0xce3a284a30e96 0x9cc165839f1755 0x40198068806b 0x12c00e801309ee))) (q (q (w 0x600a844f0016 0x863a280210e75 0xce25987db0299 0x4c08080010041) (w 0x60058015089e 0x3440308d430e71 0xc840a1810d0226 0x9cc0dd84c68043)) (q (w 0x13bc25480150026 0x5ac5e386f48077 0x159428189b50aee 0x12a400e82590076) (w 0x2c0598b8909de 0xcfa01dc47b0026 0x1dfc5f885d90042 0x1b2414083b50c3e))))))) (q (q (q (q (q (q (w 0x204c2f3816b0596 0x11ec01d8565136a 0x2400e82590166 0x5422780130096) (w 0x2e2427784a90016 0x1d0c22787450002 0x1d0a000c015005a 0x4048402d802a)) (q (w 0x83c30640018e8e 0x199467285390a86 0x18a445a88030da2 0x35a01dc5050c4a) (w 0x36435586dd049a 0x1df2020c259002e 0x1f74312803b0736 0x14c34985b30be6))) (q (q (w 0x5c2828111021a 0x151c278404584b2 0x174c2e888031482 0x43405480448097) (w 0x11602080d90096 0x1fec14e821110a1 0x2a43ff810d0ba2 0x1742001c2590006)) (q (w 0x5c06c85d307b6 0x1fb4522404b84b2 0x17cc3ee86250076 0x14c13d86930b66) (w 0xc0258111021a 0x10402282d905a2 0x36412c84cd002e 0x4c00e800b0002)))) (q (q (q (w 0x15aa001c02d0a0a 0x24003881f03c6 0x13bc09c801304e6 0x12a4000843b002a) (w 0x214a003c01d0522 0x2c00e84f7064a 0x11f404740178002 0x1a84088810d131a)) (q (w 0x65c14e862b0bb2 0x1dd43b78b89000e 0x10045d2846b002e 0x7406c801304b2) (w 0x2c000802d0006 0x5e0598c58800f 0x4c3b984570ede 0xee00e800b0002))) (q (q (w 0x2eac06182d909b5 0x174c2e888b51046 0x1f742f98693021a 0x84453d84e7005e) (w 0x133463a829d032e 0x10ec00a801304b2 0x74005800101b2 0x17a2020c4a909ee)) (q (w 0x1d2422b879f0b46 0x131a022c01305aa 0x7ac0b581090a32 0x2a402285e1127e) (w 0x1764088810d00a6 0x104312862b116a 0x3640048259002e 0x2c000802d003a))))) (q (q (q (q (w 0xc003803b09ee 0x1eea00bc4a90026 0x4c0ff80b308ae 0x74005800101b2) (w 0x168c07981188083 0x10416582d50f4a 0x1c01d80170f92 0x40018013003a)) (q (w 0x109c0b886e0800f 0x6643fa89b90a42 0x96406c87fb053a 0x338c3488480802f) (w 0x16cc18e868f094e 0x15ec28580a9137a 0x1fc467281ff02e2 0x5c1688ccd0ad2))) (q (q (w 0x1fec35282f701c2 0x17442ed88b51006 0x1c03281110ba6 0x9642668003005a) (w 0x74005800101b2 0xdc463440038026 0xd7c1288417149a 0x27fc25386451a76)) (q (w 0x15ec28580a90b66 0x1fc46728bab02e2 0x5c1688ccd0ad2 0x1fec49482f701c2) (w 0x17442eb88b51006 0x1e03282590ba6 0xee3fd830718e9 0x11d452685b10871)))) (q (q (q (w 0x129c5e240298052 0xddc20b85b3087e 0x191434682510902 0x14dc0e640418af6) (w 0x27fc1bb819d134e 0x15ec28580290082 0x1ba42fd865119ca 0x96416885690076)) (q (w 0x2a406c865d00ca 0xa6003840b015e 0x191c4de837704a1 0x17ec32881cd1a5a) (w 0x5e032801709da 0x5b417b8903192d 0x2a400b403b846e 0xa420580af0cba))) (q (q (w 0x96406c803b000e 0x4005801d099a 0x244c3a840078026 0x1bf41638475113a) (w 0x1a6424a82fb060e 0x1d4c18588690dd2 0x146c2008565064a 0x7400984ef1712)) (q (w 0x5e3a5800b0002 0x2f5402685331215 0x159406c82d5084a 0xb441858d548053) (w 0x16c478855105b2 0x96426684111806 0x17a2020c56501b2 0x4c02082e50056)))))) (q (q (q (q (q (w 0x12a40058001003a 0xa43a0402b89de 0x1c00b874b0056 0x2c0008013003a) (w 0x5e03e8012800f 0x300c312861f04bd 0x3640598411097e 0xa740cb856a8057)) (q (w 0x12b400780d904b2 0x3cc3eb400f84e6 0x3c31288b5006a 0x7400985a30056) (w 0x2c00080030286 0x3e3a480070a0a 0x104466384f10ce1 0xa43cf402b8166))) (q (q (w 0x74007802b0053 0x1c00980010016 0x1c00b874908ae 0xac22b876e801f) (w 0x4009800b003a 0x1ca015c00f000e 0x3c01587730802 0x1c28280010016)) (q (w 0xae00b8006801f 0x1dbc25b8c030d6d 0xac3b98457025e 0x2c00080d9002a) (w 0x128c0038505003a 0xa400e4015801e 0xa600080130016 0x115c01485a30591)))) (q (q (q (w 0x3c2518c9b002a 0x4c00080070a0a 0x1c00b87490016 0x3c27b873a801f) (w 0xb4405484ec801f 0x8c01d8059004a 0x964003800f0d56 0x74005800101b2)) (q (w 0x1d3c01680030026 0x209457a40018012 0x9da003cc190007 0x159423d8411100a) (w 0x2e4b28c188013 0x3e0c582e7050d 0x4e60c882512f1 0x216200ac51d0ef5))) (q (q (w 0x252c39e40178a8e 0x8e3ef873c803b 0x1cf2012c2690e79 0x5fc39e402993ca) (w 0xb6143873c8057 0x1cf201ac2e70e79 0xa3c39e403b8182 0x11605d873c8083)) (q (w 0x1cf2025c0bf0e79 0x99439e404d830a 0x14e133873c80a3 0x1cf202cc1870e79) (w 0xbb439e405b831e 0x1a64f1873c80bb 0x1cf2037c95d0e79 0x294439e40739286))))) (q (q (q (q (w 0x1e6471873c80ef 0x1cf203ec9330e79 0x29b439e40859506 0x26e534873c811f) (w 0x1cf2050ca570e79 0x2c2439e40a38d4e 0x2a6458873c814b 0x1cf2058cad90e79)) (q (w 0x20c39e40b5960a 0x2de547873c8107 0x1cf205dc6790e79 0x2edc39e40bd9142) (w 0x21e043873c817f 0x1cf2060cd7d0e79 0xb0c39e40c39ae2 0x27e04f873c819b))) (q (q (w 0x1cf2068c80f0e79 0x1b9439e40d5856a 0x3862c5873c81bf 0x1cf2072c2e90e79) (w 0x25439e40f39546 0x3e007873c812b 0x332207dc0010f79 0x33e12c829d019e)) (q (w 0x33a057c0af0431 0x5c40b68957060e 0x18743fd8a050d8a 0xb3c02b40cf8c2e) (w 0x16002874e80af 0x12d2081c30d0bbd 0x13e2082c8b510b6 0xc63c410785fe)))) (q (q (q (w 0x13ec3608cee8007 0xbfc27d41098c52 0x147c622410d833e 0x46623d8012821f) (w 0x46e24a884b15c9 0x4260cf810918ed 0x1772090c2311af1 0x2afc25941299702)) (q (w 0x4be11f84070a86 0x21c209bc9f50045 0x4e63fa88230a3a 0x4f641187f510e1) (w 0x4fe54c83050909 0x1201ec03d11a9 0x2d942c74047808e 0x1cb20a0c5630a8a))) (q (q (w 0x42a0a3cc651b32 0x134020414b8506 0x5466198a3c809b 0x1fec411821312ad) (w 0x208c03341538616 0x177a033c51d11a6 0x30c39d4169832e 0x1c1454283c48187)) (q (w 0x5be565879082db 0x122a0b8c5bf0e9d 0x2ba20b9c3b50772 0x58c2eb4017802e) (w 0xa2c4b1811309a2 0x44e0aa823d00ca 0x8a0b1c8990b29 0x4da094c0b70252)))))))) (q (q (q (q (q (q (w 0x15640854175819a 0x16602c873a82ef 0x8a06ac05b01a9 0x4c3d94179819a) (w 0x5ee2aa810a8027 0x5f607d812b107d 0x43cc87e30ec5 0x60622d85be82ff)) (q (w 0x5fc38086a1195a 0x1d2444686010256 0x198a07fc0a901fe 0x5fe08580530b46) (w 0x3fe02080ff02ca 0x3444780250249 0x1343f58837179e 0x3fc020817b0056))) (q (q (w 0x5740bf8040809b 0x3e43cb412581fe 0x1f2a0b2c7c90f62 0x1fb428289f91746) (w 0x5ee3f2867f02ca 0x5ea0bfc12b01f5 0x35403b811f018e 0x167c3a7805102d6)) (q (w 0x5f400080530cc6 0x574085846108b6 0x1804020812501fe 0x1c5c11f8a7080ef) (w 0x1b2206ac7cb0f5e 0x1a6a0bdc0e1075e 0x5ec0b2849513f2 0xfc06a888708f6)))) (q (q (q (w 0x3a4035811f009e 0x157c0be8077001a 0x167c3a7846108b6 0x9433181250002) (w 0x1cec085805300a2 0x10ec07f815d009a 0x1040b581770c02 0xfe61f8748804b)) (q (w 0x294c07d8ca90f55 0x100400c878e809b 0x118402687090af6 0x430085650596) (w 0x116c141874f0302 0x6622f8749004a 0x45c046803f1619 0x1acc50f8a9f0446))) (q (q (w 0x9ac03980230146 0xd468d85bf0596 0x64028834300be 0x1d2401282830e9e) (w 0x8c05b88ec807f 0xd468d803f010e 0x23ba01fc019004a 0xd0c01f866101be)) (q (w 0x117c22d8019004a 0x1d22012c88b0033 0x29c002803f84ee 0x1804012845f0032) (w 0x142df89448033 0x1360958742804b 0x180423080010919 0x17e4118c18809f))))) (q (q (q (q (w 0x1f12035c3751465 0xbc402440778002 0x1c7a024c051003a 0xadc3a4408d86ce) (w 0x117c0a787488147 0x1d6433e876081ab 0x21c3b1874502d6 0x422d807308c2)) (q (w 0x31c08a80d5001a 0x1d1c07380ed01d6 0x55c3a440d581de 0x50c025811f00e2) (w 0x92038c0d508be 0x11843a3874306ea 0x34531874d08aa 0x29c01d80451116))) (q (q (w 0x30403880d500a2 0x2a32012c0d5149e 0x3d405180c108ae 0x173201dc025011a) (w 0x7402482cb05e6 0x1cec3a6832100a2 0xab404781c08093 0x1243a7407180a2)) (q (w 0x40388d5d0002 0x12400883dc8093 0xec22887470a6a 0x46012808d0146) (w 0x12012c26f05c5 0x1964002403b8d02 0x1c602886b28093 0x12046c1590009)))) (q (q (q (w 0x14a40d140398072 0x37e125873a81ab 0x1cea015c02b0e75 0x13f439d40e7848a) (w 0x3ae27f873a81d3 0x1cea076c2470e75 0x6bc39d407b80f6 0x3fe0ea873a81eb)) (q (w 0x70208ac1db0e75 0x70c28041178386 0x193430d85b2823f 0x40278734824b) (w 0x1c043618672829f 0x234c4118a7682af 0x564179888082b3 0x56600880f70046))) (q (q (w 0x4b6154812d01fd 0xd41a180f500e1 0x1c6c030814482bb 0x5163d987350ec6) (w 0x17602e802b00d1 0x1c9a04cc0990765 0x3fa0b2c1550022 0xfdc24d4177832e)) (q (w 0x25bc06580d682f7 0x2abc69640d78cba 0x32206bc65d01ae 0x182a064c3ff02f6) (w 0x78c08b40a18142 0x1e3400c872682f7 0x60607b872082fb 0xa020c2c0f51525)))))) (q (w 0x9a0c3c27f0762 0x3bc0c0402784b6 0x126c350815681df 0x6b4200809906e6) (w 0x60617c84010a3a 0x2f6446383f70131 0x11cc0138297015a 0x13c0b308f2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,563006585048645692),(2,8322211925),(3,68726389776444),(4,4612149942521160179737),(5,563006584780456016),(7,1031430429486719028),(8,100609676443681),(9,8486403062558123327560),(10,3800466172332178931743),(11,4058720595963195686932),(12,12953264180),(14,103366039478324),(15,1761352),(16,84631928541356169988612116),(17,104465886789684),(18,1139516821147476115),(19,240188478282909074053562368025),(20,103366375022644),(21,95118829191208),(22,103366039732276),(24,6896712539471997906047565113270292),(25,3579082704007037354001),(26,106115557072948),(27,115708135135096561370970298714948842438660),(28,454916894517534775),(29,436896998315573313),(30,21460573363691889757585447),(31,1008875041846894612),(32,103365100077108),(33,105559559422016),(34,84122639949876),(35,436896998315532343),(36,436896998315261972),(37,84122639835188),(38,13422616663),(39,153),(40,12282388532),(41,12550823988),(42,30528956027997586175819796),(43,1842040971433844782),(44,125905154768936),(45,125905155432500),(46,1139511322648936488),(47,27716984935),(51,227056063856678),(52,103366375276596),(53,4612149937022662271017),(54,4612122918173140246560),(55,824246153050751028),(56,869295344940531764),(57,100616321007668),(58,4058770141607484588068),(59,14362132566),(60,1153060604707446836),(61,110510650499112),(62,139100905914420),(63,563009333962178640),(64,563006582968270886),(65,1153027618150424628),(66,864791743836618804),(67,1031424930250530868),(68,463918594066292761),(69,29319845655344686706098184),(70,436896998315434009),(71,100617059221556),(72,1761376),(73,1873556823916224580),(74,15385147562958229413940),(75,495455339148869664),(77,1031422181135917108),(79,127008962437172),(80,574473397053909695616869638196),(81,123155503390753),(82,1139516820879081524),(84,103366375145524),(87,11363433067675876794373),(88,968380035038961716),(90,106115556671540),(91,104465886666804),(92,37782510914153566226014233),(93,77378632022200064992854032),(94,9445872513898734166068),(95,1139548159443738676),(96,100615381483572),(97,1031427681042202664),(100,871594416043331916381328498713),(102,1031430430359216180),(103,765078076811692448469817278489),(104,100616455241780),(105,563005484933226569),(106,549495786166476847),(107,3300891426404395295739670184504984816331202564),(109,1761304),(110,5772050504),(111,106114751766568),(112,8449478085501089120308),(113,495449840583925815),(114,1139516821348810804),(115,106114751782952),(116,15638241320),(117,15638011944),(118,97318524297256),(119,968374535332282392),(121,126037453125510951858675764),(122,100617059360808),(124,436896998315597879),(125,14227914836),(126,8412152194057900466201),(127,1044931881714614312),(129,463926290647662623),(130,15384998935372755279892),(131,463926291318890537),(132,4058747601066272399401),(133,103366039601204),(134,4501501006573352706089),(135,61151749215784500724006499753872949321),(137,31133418852225510579314708),(138,1044931881714384936),(139,1035923583015108649),(140,563006585048932437),(141,4058720595962860331039),(142,33249039036551113044525088),(143,1049465172316979241),(144,1657381293090267177),(145,5772050456),(146,122416283436329223074136068),(147,3579060199205053530137),(148,64684541936372975169208372),(149,6912925769),(150,70124671231164953828556840),(151,3984933591626784342033),(152,33551270441909676006440982),(155,968378385771298868),(156,227056064061462),(157,479164097572150415065818086690294964887570),(158,227056533823510),(159,562985691576008735),(160,107603732989098573951705156),(162,693315942613850076918548578326),(163,116558433525781),(165,1139516820543406132),(166,1585320401322582033),(167,835608),(168,67077122334790),(169,1860053720004730927),(171,28723437638),(172,64986515028746265799589936),(173,102762089251001896586608646),(174,869298644212678696),(175,9445872482560169468049),(176,524944914080107708694477840516),(177,549499634927140926),(178,5608247083309310836769),(180,91816133959742),(182,111226783863323117767434264),(183,9298113876332685008950),(184,138552692973661),(185,123160135106767),(186,8449577165794013380660),(187,1044931881579380775),(188,1031430429822074932),(189,1035923033259294761),(190,819690320177823768),(191,116554071703625),(192,255044967864670238362642669600),(193,60479649619985),(194,9334921799941246738472),(195,762608543261669300194037317652),(201,14228095063),(214,495449290693804064),(223,1153027619224346784),(226,14056914439506230026281),(232,4612077876679644028959),(233,14362312789),(251,1657385140105904173),(277,56629211357225),(289,123615026459538941398024208),(305,19042574141505591390339090),(315,563003285574426644),(321,139101174472756),(336,1139516820878950452),(365,15385147562959034818633),(367,4575067281746565644332),(388,767540355810700743991263117318),(396,105015642783903),(403,9445872497404247769248),(407,9445602248436692607077),(409,14906410399176231149600),(427,3578997135614587117588),(465,12544240881519320178708),(473,224306412503116),(478,549495783549231145),(480,10330505474288394600455),(481,3800421132487614603289),(491,15827743312241110491157),(508,3449113),(509,12986944723789791436832),(514,1744968),(542,1153060607592718445),(562,227061432901719),(564,58337681405931214582571153),(577,235851083300934),(580,15435751497),(582,15436677207),(588,1535780805421957152),(608,27716804646),(618,1603372184301789285),(620,272377942061635888737165819929),(624,2548009),(646,463924093302210592),(648,495452588020785190),(666,16980386006),(669,252565763055637102942576877574),(678,15385039467770273890324),(680,1927607717301207090),(691,15054254600731650433105),(703,2072801),(705,228704928890953),(707,25636233278),(715,15053106167432971141196),(723,19647258394216945212899348),(725,216055242866692),(727,5679297543922090788354788400824345),(741,1860034478551121942),(743,68726725337136),(748,3514649),(749,3547417),(750,7895918115861831000198),(771,37783433323421443952320585),(774,222105241501740),(778,222657145061452),(787,3579082728199984545812),(790,3547447),(791,463924092295520287),(805,115154243088435036375621705),(814,84627943648308485461057558),(819,1878068121400131634),(822,562985690770694169),(826,4612100396326377136148),(836,1585320400517324825),(848,3514721),(856,3579051186508106293273),(872,3481969),(879,4612235513113841639501),(885,4612100396326712680473),(886,4612149924927161950256),(902,1333088032240377873),(903,283760315320401964),(908,562997786338320406),(937,562997786338320409),(964,7707625171273715408989293098991662),(969,563006585048645680),(998,3800484193329906098249),(1004,2892073),(1010,188022327517206),(1012,103367253218153752024113177),(1014,3416421),(1015,4058770140507771895876),(1018,3383639),(1021,3383607),(1028,4612235516962065317920),(1041,3383679),(1051,106115691282591),(1056,5637734424),(1062,210562986934304),(1068,549499634189041696),(1069,3416405),(1078,3449173),(1089,562985690770702367),(1090,33249260460539738727956502),(1097,1441187618577842208),(1099,11363577185613537116185),(1109,9445872497403912134830),(1114,3416373),(1119,202317387800623),(1123,495431697299800096),(1125,29319845709414273399390228),(1126,3514709),(1127,9297843613625530097688),(1129,3383655),(1139,4612149924927296110624),(1141,16980443329),(1143,100615582834820),(1147,1661854653530554376),(1148,208915598639164),(1150,2398324455052759318560),(1162,3137879),(1168,900803498021822473),(1184,1646616),(1191,105559626096665),(1196,23690428478),(1212,208915598712924),(1223,4612235510914415558688),(1226,3210102794234831880214),(1228,37782363340203724858834988),(1231,1153027620096696465),(1233,1744982),(1240,12544240884268099321929),(1270,37783433323421443348201508),(1274,118209782145156),(1277,32644723813294625893433412),(1299,32644723813290777401393160),(1307,563006585048530982),(1321,126458065182804),(1337,1612349146651205670),(1347,3800421137436624863254),(1349,9445746381770133438623),(1350,116558434312327),(1353,139101174472878),(1356,210015110045727),(1368,1612345298225913897),(1374,1441187618913329184),(1379,463906498498789407),(1382,563003285909782560),(1383,436899197338763296),(1384,1396163717401862163),(1385,1396149973036507155),(1387,968380035039117471),(1389,1585320401255964704),(1394,210014103330847),(1396,3579082728200118468628),(1401,1603350193733673028),(1402,208915598712892),(1403,2361457992901419450412),(1414,563003285909766176),(1428,1139540462862303419),(1437,563009333962252329),(1438,68726389776425),(1439,9297978724913422712873),(1440,1134963737724682278),(1441,563006584780455968),(1457,3579082729299630096406),(1460,210013633650719),(1462,250093207781356229803358027796),(1463,37782510945686459863269398),(1472,100615985488004),(1478,25636266063),(1483,67077457895504),(1487,3800421139085892304918),(1508,130307430326444),(1516,495449290693918752),(1533,563010433071095840),(1548,25636610151),(1571,549495785898246176),(1573,1540278906819698713),(1578,1657385142522028080),(1585,1153060608667254963),(1596,210015110357054),(1606,1441187618107940889),(1614,495443792129089561),(1617,1612345298226176073),(1618,4612172463818771251236),(1621,4501469478078432665625),(1623,1616860992615784513),(1627,562997786539647001),(1631,563006585048711233),(1635,12544240880419607224340),(1639,210014909030479),(1640,126034243319974085320417305),(1644,104465887019047),(1672,1720442135247331383),(1678,869295345343234198),(1689,1711436585126035507),(1697,88521356869648),(1700,9445746381771073093791),(1717,7121262956101197283358),(1732,1842018978516606982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2661f9852717b1 0x9a056c5550b1d 0x1c7c22987430302 0x11e43a684550146) (w 0x1d14000849108e6 0x3a42b04027889e 0x8f4200850c8303 0x9e01380908313)) (q (w 0x1e7c3d1847b0f51 0x6360b887488317 0xd5a067c19f019d 0xc2c0c3418f8292) (w 0x64612c80cf0212 0x4ba0cac18f0e71 0x57c63187070a06 0x1cfa097c59f15ae))) (q (q (w 0x1d3428e812f0322 0x114c2ba84710e86 0x6543a1412f8002 0x1d140598453025e) (w 0x604013844f0e82 0x4be01387410b3e 0x4229811f0ac1 0x6142c641918b3e)) (q (w 0xc5407b8555055e 0x25a0c2c59f15ae 0x58a0caccab087a 0x5240ca41638a3a) (w 0x1d3439c84010a3a 0x423881850e86 0xd1a0c2c59f08a6 0xc5c07385d30042)))) (q (q (q (w 0x16441658a9319a2 0x1ac43f787390a06 0x100425283510a3a 0x1d0c3a5874d0e7e) (w 0x114c3a280b3030a 0x4238812f0322 0x9c22787410b3e 0x1ef2010c7490e3e)) (q (w 0x322013c7d308f6 0x1c0c38085db0d42 0x4be467872c8193 0xf6260803d02ad) (w 0x86010844f0319 0x15b4284820d0079 0x6b45ec86990d42 0x147424d8c47012e))) (q (q (w 0xfcc4268cce807b 0x862288020812f 0x820c2c0150079 0xd4c0924021809e) (w 0x54c466860d0862 0x49605986170c3e 0x2bc2158415006d 0x174445a885b02a6)) (q (w 0xde12c80b30ba6 0x2bc18484e101ad 0xf040658125112e 0xb4412c80370cba) (w 0x1594059867505b2 0x67c47b8c54806f 0x18e031823f0a3a 0x1d0c20083510c4d))))) (q (q (q (q (w 0x1d243a581470e8a 0x167c0c0844f08a2 0x2e3401840af8e82 0x43c39a40318856) (w 0x10ac2a584130062 0x216c46988230da2 0x1a6c34c869f0bb6 0x232c24e834d0d4a)) (q (w 0x1d0c02a80318802 0x28c3a481470e8a 0x5545b6803080ab 0x2ba018c4010166) (w 0x4010857500aa 0x1d3a02ac451089e 0x4200874d0016 0xc2051c7430042))) (q (q (w 0x15405140318dd6 0x23da02ac4510e92 0x28e09082310336 0x96406781870211) (w 0x2bc0af873e815f 0x1c1c2cf851d0146 0x44a7874d0e72 0x15d40c780650802)) (q (w 0x22c01980010062 0x113c3a280b300ca 0xc542348ad68117 0x19d43cc80cb8596) (w 0x1f4c3b1871b006e 0xde05980010f4e 0x2bc08280cb0f35 0x1ea43b2871d0b06)))) (q (q (q (w 0xcc01b80a30a3a 0x19420080b3031e 0xcc04580370016 0x1d140598031031e) (w 0x1c7c0008401089e 0x8402a80910e86 0x25e4325807e8043 0xce28e80318a0a)) (q (w 0xde47c805f0dd1 0x1563e780d30f79 0x15428e80310e95 0x114c22a80208063) (w 0x34740bd82ac8043 0x196179816280bf 0x1fe2b2837b02a1 0x104462589151831))) (q (q (w 0x55c2a384828117 0xcec455409182a2 0x7a2051c33d01ce 0x12343a340af81be) (w 0x1cca059c0010042 0x13c39640cb809e 0x11640468744819f 0x843a3804f0e3e)) (q (w 0xcba046c7490166 0x117402640b39ad6 0x843a380010e9a 0x29c2d34021811a) (w 0x13c395404d8596 0x34e0278720811b 0x1fd409e87e90b95 0xd440308a2681af)))))) (q (q (q (q (q (w 0x1d2c3838375094a 0xbc00640618e9a 0x37e29a874e805f 0x1efa082c1ef03ed) (w 0x39c05741098afe 0x1eb400287aa815f 0x43e23e859681cf 0x84052805b02e9)) (q (w 0x422c848c80b7 0x4a2052c44f0e8e 0xa0c15080cd0052 0x6438f41218042) (w 0x43628e810c8033 0x43a00cc0210031 0xf0c3a6410f80ae 0x19e0cb8066824b))) (q (q (w 0x1d12094cb2903d1 0xbc0ad413d814a 0x84053804b008a 0x11656d85ae805f) (w 0x52025c15500d9 0x11c3a340158292 0x3e607c808c80db 0x12a050c0a10081)) (q (w 0x1e24699404b88f6 0x35c4ca830b0dd2 0x8406c85650ea6 0xc0c131855081af) (w 0x2ac1eb82d7099e 0x2c3401d8acd17f6 0x10440aa85650092 0xfec022403b8042)))) (q (q (q (w 0x18ec31f83f90d42 0x294050404582aa 0x36c3a340a18042 0x4f4229806c8157) (w 0x16407480a080db 0x20dc06940a18042 0xd2423880790236 0xa0c072851d064e)) (q (w 0x1ca40a7874f0b3e 0x13c38f40798042 0x4342a488fc81a7 0x1c3206dc19f047a) (w 0x4ea086c14d0fb2 0xfe43508ad30b0e 0x18ec31f87fb1046 0xbfc4498acf0c6e))) (q (q (w 0x3fa08dc23d02aa 0xcb4116863700ce 0x1eac17f8a53023a 0x29406981550002) (w 0x28416580e900b2 0x1d0a033c02100da 0x18dc4118587008a 0xb2c0aa82ff065a)) (q (w 0x1b4050806701ff 0x34c0aa80db01a6 0x1ef407f80a080cf 0x1ef408d8001014a) (w 0x4052806d00ce 0x1d1a033c73f01a6 0x1d3422981d30012 0x1b6069813d0002))))) (q (q (q (q (w 0x5c401b80210169 0x284165874111d6 0x1b43a680a501d2 0x2b9201bc0670002) (w 0x1d1a036c1490192 0x4229874d0112 0x1ed42cf80ba8193 0x100400540bb8042)) (q (w 0x167c4cf87068017 0x5c405a873900c6 0x18e010847b0e86 0x3843a78d4301c9) (w 0x216c0ad80a70e72 0x13642c1837306f2 0x1b4031810d0176 0x32405287410a3a))) (q (q (w 0x2d6010819f027a 0x18c05a800b0e85 0x1d04052851d00da 0x43a6813d0192) (w 0x1cfc03380d3006e 0xb6010802c8017 0xd201bc0210215 0x8402040358042)) (q (w 0x14601080508083 0xa0a029c02100a5 0x8403440638042 0x8e010802280cf) (w 0x1ca034c02100dd 0x84014406d8042 0x1be010807c8053 0x26a039c021011d)))) (q (q (q (w 0x84150407d8042 0x26e01080a8811f 0x3f2054c02105bd 0x8405b40b58042) (w 0x76010801c816f 0x2fa05dc0210179 0x8404340bd8042 0x2fe01080c0810f)) (q (w 0x1c3a060c02115ed 0x8406640c98042 0x2160108084819b 0x1c204fc021013d) (w 0x8406840718042 0x36e01080f281a3 0x2c2007c021001d 0x8404140b18042))) (q (q (w 0x25601080948107 0x162070c021026d 0x840bc40598042 0x3ce010814a81cb) (w 0xaa008c0210021 0x84061402b8042 0x3f601081748187 0x56202ec02100b9)) (q (w 0x840ae40ff8042 0x43601081648217 0x1d22010c02102f9 0x43d3411b8016) (w 0x4de228811a823b 0x4ee052845d0f55 0x46a0a3c22d02ed 0x14420a5c74308ba))))))) (q (q (q (q (q (q (w 0x147437682ff028e 0x1d3c24480770086 0xb2c0c0859d0b46 0x16400080e90142) (w 0xe5409b811b0016 0x14084400b8296 0x29408d81370e8e 0x1d1c035814e8087)) (q (w 0x10c09b814b0016 0x2c0008747024a 0x2e39f814b026e 0x4b407a806f0e9d) (w 0x30c02c805101d2 0x16942b040438016 0x10c2ba832101d2 0x1d02035c4510087))) (q (q (w 0x4ac09d40778216 0x2943de87b70086 0x286035800b013e 0x426050806b03a5) (w 0x31c08dc2f30045 0x1d0c1ba8a870102 0x11743a687470822 0x3a409681970086)) (q (w 0x14403580a10212 0x2c0618059013e 0x10e00580c300ee 0x14403e89f50109) (w 0x29454640598016 0x1cc546811680d7 0x3dc03480d100ef 0x2c021809f014a)))) (q (q (q (w 0x1d0c0c4874c8103 0x114c0088043013e 0x2b1c3e540a18016 0x2c008809f0142) (w 0x115403540a18086 0x3bc0688073022e 0x27c021832100b2 0x1d62035c0a10016)) (q (w 0x2043af87630226 0x27c050806b0202 0x16405384530086 0x16622883210016) (w 0x21416580c716dd 0x11ec57480a7006e 0x1d243a280050822 0x441908051014a))) (q (q (w 0x1ae00580590e8e 0xdc39a8999005d 0x8bc1ba837110b6 0x1bec16582d7059e) (w 0x2a6409f888303a2 0x10c008809f00a2 0x11743a180050822 0x1d1402c874700d6)) (q (w 0x1ef2017c00b014a 0x2c04f80a516d2 0x8f464686371046 0x74a035c043005e) (w 0x16411e806b0cda 0xda017c043005e 0x1d1a01bc0a70596 0x1dc034405980b2))))) (q (q (q (q (w 0x27c02880a5055a 0x263a034c00b0086 0x144024847b006e 0xde00285650016) (w 0x2e04014804d00f9 0x239a026c069018e 0x1d8c04388ef0236 0x8f4017809f0e42)) (q (w 0x4402c813d000a 0x2212035c0430016 0xdd406382f319b2 0x1cd4034851d11ce) (w 0x11743a1806b08be 0x8f404f80510e92 0x1401b84110086 0x2c0088059027a))) (q (q (w 0x1340178738806f 0x4402880370202 0x1d040058043047a 0xde0b88b0c805f) (w 0x5240b88b430f7d 0x33c3ad87b900b6 0x27c05287bd0f6e 0x1d3a026c00b005e)) (q (w 0x2c017874700b6 0x15d40a4803680b3 0x3f401482cb0e92 0xde005802f014a) (w 0x1f0428e814917f5 0x2c04f80370f8a 0x1ce402c804d01a6 0x1362288746806f)))) (q (q (q (w 0x2b5c3a34037806e 0x2c028802f006e 0x5240b88858806f 0x33c3ad8a530f72) (w 0x4843a78565013e 0xdc21d804f014a 0x1d3202cc02f0016 0x16406987490012)) (q (w 0x13c090874f013e 0xbc00580370876 0x1d145cf808c80b3 0x180c2ec8111028a) (w 0x50c0b389210396 0x16422e85a3037e 0x2942ee806d02d6 0x65c07280c7009e))) (q (q (w 0x27c02882a9022e 0xbc06680b70086 0x16601b843b0016 0x4843a7803f0279) (w 0x29c01b843b009e 0x164078800d00fa 0xbc06680b701ca 0x2a2a006c00b00a2)) (q (w 0x3c02c800d0b46 0x14415481170436 0x33405b8043013e 0x1d2c005c00b005e) (w 0x3e23d8acc801b 0x23c02e801d02c1 0xbe031804f00a2 0xde05380c7017d)))))) (q (q (q (q (q (w 0x31201fc53b198d 0x14c01280f3003a 0xfa00ec063009e 0x27ec46680930a3a) (w 0x140c35b87ed0fde 0x15142b1858f0282 0x26c2012c3510a8e 0x151c05d84710932)) (q (w 0x12c3e8403f8ac6 0x10e00587a50f76 0x1a6a011c3190045 0x125c3a2874305b6) (w 0x5c4086804b801a 0x46439a405388a6 0x2c00081230e66 0x1eec05c87b080b3))) (q (q (w 0x25c087405b8016 0x374019800301aa 0x3c17f856501f6 0x3e17f815500b6) (w 0x1e943d381190f3d 0x43a78059001e 0x14c3a7400f8016 0xcc3ce400f801e)) (q (w 0x3c3d287a70f52 0x113c22a845302e2 0x1d243a3800b0002 0x5ac2a686fa801f) (w 0x940568595005a 0xecc6c4801708e2 0x14742008099159e 0x17407b8022802f)))) (q (q (q (w 0xccc16580168047 0x14440228615034a 0x55417f8099159e 0xd443f785070a06) (w 0x5e252851d0802 0x1ce400b80230e7d 0x7c20081850e8a 0x1d343a3800d02aa)) (q (w 0x3c4d180010156 0x1ed2007c7490e82 0x4e00587b10026 0x5c400980310e9d) (w 0x2c2298001089e 0x50c0c240138e92 0x32c393872100f2 0x1941a040178016))) (q (q (w 0x16442b180a30a06 0x167c03180bd064e 0x1e5c00a8760803f 0x543ad40238016) (w 0x36c2c140158f22 0x7c2388023002a 0x15d40278321002e 0x256200ac40100c6)) (q (w 0x5241868689007e 0x1f3c3de87990ec6 0x167c0008015029e 0xe4200ac00b0802) (w 0x2a3405d844d02e6 0xb402085550ab6 0x20dc09981350056 0x7405783410692))))) (q (q (q (q (w 0x18c229804f0002 0x1d0a00bc44f0b3e 0xbc00b8749002a 0x3c2298013089e) (w 0x1dc05f400f8e8e 0x1cd2009c0ef01a2 0x2c3948733020e 0x5a200ac00108aa)) (q (w 0x4a00bc0d105e6 0x1ca4393844f0c5e 0x3c00a800108aa 0x4c22a87348027) (w 0x2c00780b50002 0x167c59e874e8027 0x1b2c390816d0106 0x14740cf88d30206))) (q (q (w 0x2d4065814f1562 0x47a00ac00b009e 0x2fec3e888eb08a6 0x113c3b087bb0292) (w 0x5400087970162 0x147400780130032 0x2c0c8401d8016 0x27d400b80e0803f)) (q (w 0x65c5a040178052 0x5c165803500e2 0x7c00a801d167e 0x202200bc00f0026) (w 0x113c3b180270292 0x1e642b285050162 0x7c00b87d30f9e 0x400980150032)))) (q (q (q (w 0x1d7a009c00b001e 0x1e540088ac701fe 0x1f24007823d020e 0x2c00080130f96) (w 0x28dc11b80c8802b 0x2bd42b2819f077a 0x5e28e8505038a 0x3840b582f31949)) (q (w 0x5c3ca802900ce 0x14140e28af50596 0x543d1801f0e9e 0x4c3e487cb0a3a) (w 0x1d1c005800f0002 0x4e023872c801f 0x199c38c829301ad 0x129420887e50cfe))) (q (q (w 0x10c3d3879f0316 0x15d400780d9196e 0x1f343c740158aca 0x5e00587970f32) (w 0x250400b80110095 0x5e3a2847b0002 0x53c3e684610119 0x11ec00b87a50e52)) (q (w 0xea00bc00b0e8a 0x15d43c8879902de 0x12401b8b628033 0x643a2841108f6) (w 0x40078cb702aa 0x49c0988c9c8033 0xbfc007815501b2 0x3c0958404803b)))))))) (q (q (q (q (q (w 0x210200fc0010e9a 0x3ec095879f003a 0x7c007843b03a6 0x8e0378128803b) (w 0x8c07a80ed0229 0x125c1d584711792 0xdbc389869900f6 0x2440c1846507e2)) (q (w 0x1e4402e8011007a 0x1e7c3a780eb003a 0x39c3dd800114a6 0x10ec0e980fb0256) (w 0x76005801f001e 0xbe455e81050151 0x231c31b86cb0606 0x8f43c8801108ca))) (q (q (w 0x3ec529801d0456 0x3c21d81d30f3e 0x1eaa008c01f0002 0x4c394401d81f2) (w 0x3e40bf801c8027 0x3c00a801308c2 0x4e008801f0002 0x40423180eb0ac1)) (q (w 0x3c21d8013002e 0x442ba85a5003e 0x1e9459e87a6802b 0x5400980170032) (w 0x3c000801f0022 0x7bc12140118016 0x173c37484070ace 0x1c06a8139172e)))) (q (q (q (w 0x5659e874c8027 0x2a34062809d00bd 0x1e44028808f0052 0x39c47580eb0112) (w 0x18c07d80010256 0x10ec002874f0e5a 0x7c008804f001e 0x208c60c814e800b)) (q (w 0x32c09789790dd2 0x5e0058575009e 0x2c3dd80090f9d 0x1ef459e80128033) (w 0x14142b280d90072 0x243a240138032 0x3c00f8005002e 0x42c053809a8013))) (q (q (w 0x2407d879904ee 0x1400b80010026 0x3c0088321003e 0x5c0008019002a) (w 0x1d24007801f000a 0x2621d80de800b 0x12007c0a70745 0x6c2d54011809a)) (q (w 0x2b4457984b90cd6 0x1b7c31687ed0812 0x58c38186fb0482 0x124417f8d110f26) (w 0x1fc2828565000a 0x32bc65184a50a3a 0x1d340088cbf06fe 0x4c0c980108027))))) (q (q (q (q (w 0x294006873f0002 0x4400480048027 0x7bc0f980748013 0x147406a80e30182) (w 0x141425280070822 0x443d2879f023a 0x1d0a003c00b0aca 0x59c005874500c2)) (q (w 0x140068505065e 0x11742d1874d0022 0x2400280d3000e 0x22c05940078002) (w 0x843cb87990b46 0x294003878d0f22 0x1424880090002 0x1e00580130022))) (q (q (w 0x1d143a6808b0e71 0x1354033400d8022 0xc37d82cb0fda 0x65c15482f318f2) (w 0x14428e8caf14e6 0xe0048505000e 0x29406980010019 0x1174002400d8012)) (q (w 0x2c001874a8027 0x21b4007806c8007 0x2bd44f686ef02d6 0x1b341d988bf00ae) (w 0x25430384770126 0x1ecc02a850506a2 0x159400080030f9e 0x4c3a284110012)))) (q (q (w 0x2c00880a5000e 0x42c18a8d488007 0x3400380050b46 0x1af4651811c800f) (w 0x1c3d2879d012a 0x29400987450006 0x1e00580090022 0x168c2b0845d023d)) (q (w 0x2c0038001000a 0x141459d8006800b 0x2400180050f4a 0xc00287a70016) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h92 h108 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1108 85),(R u56 Z2028 56),Z3512⟩,⟨(R Z323 u5 5),(R (R Z1312 u28 28) u58 58),(R Z2351 u14 14),Z3719⟩,⟨Z565,Z1561,(R Z2696 u120 120),Z3885⟩,⟨Z921,(R Z1788 u33 33),Z3186,Z4039⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R Z2112 u97 97),Z3570⟩,⟨(R u65 Z443 65),(R Z1367 u59 59),(R u108 Z2480 108),Z3762⟩,⟨(R (R Z639 u5 5) u14 14),Z1606,(R u56 Z2813 56),Z3919⟩,⟨Z946,(R (R Z1842 u44 44) u52 52),Z3306,Z4069⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1202 56),(R (R Z2194 u44 44) u59 59),Z3619⟩,⟨Z501,(R u85 Z1487 85),Z2580,Z3789⟩,⟨Z776,(R Z1654 u92 92),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z3946 u14 14) u78 78)⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),Z3339,Z4124⟩⟩,⟨⟨Z159,(R u57 Z1251 57),(R u124 (R u108 Z2269 108) 124),Z3665⟩,⟨Z532,Z1527,Z2636,Z3854⟩,⟨Z813,Z1754,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3973⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1983 u47 47),Z3460,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,Z2033,Z3519⟩,⟨Z360,(R (R Z1337 u92 92) u122 122),Z2372,Z3735⟩,⟨Z576,(R u63 Z1569 63),(R u56 Z2766 56),Z3900⟩,⟨Z925,Z1801,(R Z3205 u122 122),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),(R (R Z2138 u44 44) u58 58),Z3577⟩,⟨Z462,(R (R Z1389 u92 92) u123 123),(R u121 Z2516 121),Z3769⟩,⟨Z724,Z1620,(R u63 Z2824 63),Z3925⟩,⟨(R Z959 u17 17),(R u108 Z1859 108),Z3318,Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u108 Z2201 108),Z3644⟩,⟨Z513,Z1496,(R Z2591 u122 122),Z3823⟩,⟨Z784,(R Z1658 u92 92),(R u57 Z2925 57),(R (R Z3952 u14 14) u78 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1932 101),Z3412,Z4133⟩⟩,⟨⟨Z164,(R u121 Z1271 121),(R u37 Z2285 37),Z3680⟩,⟨Z543,Z1539,(R Z2644 u123 123),Z3873⟩,⟨(R Z826 u78 78),(R Z1759 u97 97),(R u57 Z3112 57),Z4018⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),Z3475,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1140 21),(R u57 Z2067 57),Z3543⟩,⟨Z402,Z1341,Z2435,Z3746⟩,⟨(R (R Z590 u28 28) u44 44),Z1582,(R Z2778 u53 53),Z3906⟩,⟨(R Z930 u81 81),(R Z1814 u97 97),(R Z3210 u122 122),Z4054⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1189 56),(R (R Z2143 u44 44) u58 58),Z3601⟩,⟨Z474,(R Z1393 u123 123),Z2548,Z3776⟩,⟨(R Z749 u47 47),(R (R Z1631 u28 28) u64 64),(R u56 Z2862 56),Z3931⟩,⟨Z969,(R u37 Z1879 37),Z3323,Z4106⟩⟩,⟨⟨Z149,Z1225,(R u124 (R u108 Z2255 108) 124),Z3652⟩,⟨Z518,Z1507,Z2613,Z3829⟩,⟨Z794,Z1726,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3963⟩,⟨Z1031,(R u101 Z1939 101),Z3432,Z4146⟩⟩,⟨⟨Z178,(R Z1282 u81 81),Z2329,Z3707⟩,⟨Z550,(R Z1550 u78 78),Z2676,Z3877⟩,⟨Z897,Z1770,(R u121 Z3138 121),Z4024⟩,⟨(R u21 Z1080 21),Z2011,Z3496,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1154,(R u57 Z2080 57),Z3564⟩,⟨(R u1 Z408 1),(R (R Z1363 u28 28) u59 59),(R (R Z2459 u47 47) u64 64),Z3758⟩,⟨(R u108 Z600 108),Z1591,(R (R Z2803 u117 117) u120 120),Z3910⟩,⟨Z941,Z1822,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4058⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1197 56),(R Z2168 u122 122),Z3615⟩,⟨(R Z484 u14 14),(R u21 Z1458 21),(R (R Z2563 u52 52) u58 58),Z3783⟩,⟨Z772,Z1642,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3940 u14 14) u78 78)⟩,⟨Z980,(R u101 Z1895 101),Z3331,Z4115⟩⟩,⟨⟨Z155,(R u57 Z1239 57),(R u124 (R u108 Z2263 108) 124),Z3658⟩,⟨Z522,Z1518,(R (R Z2619 u52 52) u59 59),Z3835⟩,⟨(R Z798 u14 14),Z1732,(R u121 Z2943 121),Z3969⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z3437,(R Z1039 u92 92)⟩⟩,⟨⟨Z184,Z1296,Z2340,Z3713⟩,⟨Z558,(R u63 Z1557 63),Z2683,Z3881⟩,⟨Z903,Z1775,(R (R Z3180 u58 58) u64 64),Z4032⟩,⟨(R u85 Z1103 85),Z2020,Z3506,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),Z2029,Z3514⟩,⟨Z334,(R Z1313 u58 58),(R Z2353 u14 14),Z3721⟩,⟨Z566,(R u63 Z1562 63),Z2753,Z3886⟩,⟨Z922,(R Z1791 u33 33),Z3188,Z4040⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),Z2117,Z3572⟩,⟨(R u65 Z447 65),Z1378,Z2488,Z3763⟩,⟨(R (R Z643 u5 5) u14 14),Z1608,(R u63 (R u56 Z2814 56) 63),Z3922⟩,⟨Z954,(R (R Z1843 u44 44) u52 52),(R u124 Z3309 124),Z4070⟩⟩,⟨⟨(R u65 Z118 65),Z1203,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3620⟩,⟨Z505,(R u85 Z1488 85),Z2586,Z3791⟩,⟨Z777,(R Z1655 u92 92),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z3949 u14 14) u78 78)⟩,⟨Z989,(R u37 Z1910 37),Z3341,Z4125⟩⟩,⟨⟨Z160,(R Z1256 u17 17),(R u108 Z2271 108),Z3666⟩,⟨Z533,Z1530,Z2639,Z3861⟩,⟨Z820,Z1755,Z3105,Z3974⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z3467,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2044,Z3521⟩,⟨Z387,(R (R Z1338 u92 92) u122 122),(R Z2377 u78 78),Z3737⟩,⟨(R Z587 u44 44),(R u63 Z1571 63),(R u56 Z2767 56),Z3901⟩,⟨Z927,Z1808,(R Z3206 u122 122),Z4048⟩⟩,⟨⟨(R u65 Z70 65),Z1180,(R (R Z2140 u44 44) u58 58),Z3578⟩,⟨Z463,(R (R Z1390 u92 92) u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3773⟩,⟨Z730,(R (R Z1628 u28 28) u64 64),(R u63 Z2826 63),Z3928⟩,⟨(R Z960 u17 17),Z1867,Z3319,Z4103⟩⟩,⟨⟨(R u65 Z129 65),Z1219,(R u108 Z2205 108),Z3645⟩,⟨Z515,Z1500,(R Z2593 u122 122),Z3826⟩,⟨Z785,Z1712,(R u57 Z2926 57),(R (R Z3953 u14 14) u78 78)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),Z3415,Z4134⟩⟩,⟨⟨Z172,(R u121 Z1274 121),(R Z2299 u47 47),Z3690⟩,⟨Z544,Z1541,(R Z2645 u123 123),Z3874⟩,⟨Z883,(R Z1760 u97 97),(R u63 (R u57 Z3117 57) 63),Z4019⟩,⟨Z1076,(R u101 Z1997 101),Z3488,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),(R u57 Z2070 57),Z3551⟩,⟨Z403,Z1352,Z2450,Z3747⟩,⟨(R (R Z591 u28 28) u44 44),Z1584,Z2796,Z3907⟩,⟨(R Z932 u81 81),(R Z1815 u97 97),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4055⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1191 56),(R u108 Z2145 108),Z3604⟩,⟨Z475,(R u21 Z1449 21),Z2551,Z3778⟩,⟨Z756,(R (R Z1632 u28 28) u64 64),(R u56 Z2863 56),Z3932⟩,⟨Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,Z4107⟩⟩,⟨⟨Z150,(R Z1230 u120 120),(R u124 (R u108 Z2257 108) 124),Z3653⟩,⟨Z519,Z1511,(R (R Z2615 u52 52) u59 59),Z3830⟩,⟨Z795,Z1727,(R u121 Z2939 121),Z3964⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z3433,Z4152⟩⟩,⟨⟨Z179,Z1288,Z2330,Z3708⟩,⟨Z554,Z1553,Z2677,Z3878⟩,⟨Z898,Z1771,(R (R Z3155 u117 117) u127 127),Z4025⟩,⟨(R u21 Z1081 21),Z2016,Z3500,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u121 Z2100 121),Z3566⟩,⟨(R u1 Z411 1),(R (R Z1364 u28 28) u59 59),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3759⟩,⟨(R u108 Z604 108),Z1596,Z2806,Z3911⟩,⟨Z943,Z1831,(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4063⟩⟩,⟨⟨(R u1 Z103 1),Z1199,Z2170,Z3616⟩,⟨Z488,(R u85 Z1475 85),(R (R Z2565 u52 52) u58 58),Z3784⟩,⟨Z773,Z1646,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z3943 u14 14) u78 78)⟩,⟨Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3333,Z4116⟩⟩,⟨⟨Z156,(R u57 Z1242 57),(R u124 (R u108 Z2265 108) 124),Z3660⟩,⟨Z528,(R Z1521 u14 14),Z2630,Z3837⟩,⟨Z808,(R Z1734 u33 33),(R u121 Z2944 121),Z3970⟩,⟨(R Z1040 u92 92),(R u37 Z1970 37),Z3439,(R Z1040 u92 92)⟩⟩,⟨⟨Z186,Z1305,Z2341,Z3715⟩,⟨Z559,Z1558,(R u124 Z2687 124),Z3882⟩,⟨(R Z904 u17 17),Z1782,(R (R Z3181 u58 58) u64 64),Z4034⟩,⟨(R u85 Z1104 85),Z2022,Z3508,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1111 85),(R u56 Z2030 56),Z3515⟩,⟨Z343,(R (R Z1314 u28 28) u58 58),(R Z2354 u14 14),Z3722⟩,⟨Z567,(R u63 Z1563 63),(R u56 Z2764 56),Z3895⟩,⟨Z923,Z1797,Z3192,Z4041⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),Z2126,Z3574⟩,⟨(R u65 Z449 65),Z1381,(R u57 Z2490 57),Z3764⟩,⟨Z656,Z1609,(R u63 (R u56 Z2815 56) 63),Z3923⟩,⟨Z956,(R (R Z1844 u44 44) u52 52),(R (R Z3314 u120 120) u127 127),Z4071⟩⟩,⟨⟨(R u65 Z125 65),Z1213,(R u108 Z2198 108),Z3632⟩,⟨(R Z507 u78 78),(R u85 Z1490 85),(R Z2588 u122 122),Z3792⟩,⟨Z782,Z1656,(R u57 Z2923 57),(R (R Z3950 u14 14) u78 78)⟩,⟨Z990,(R u37 Z1911 37),Z3351,Z4126⟩⟩,⟨⟨Z161,(R u121 Z1265 121),(R u37 Z2281 37),Z3668⟩,⟨Z538,Z1533,(R Z2641 u123 123),Z3866⟩,⟨Z822,Z1757,(R u63 (R u57 Z3106 57) 63),Z3979⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z3470,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1131 21),(R Z2058 u120 120),Z3524⟩,⟨Z400,(R Z1339 u122 122),(R Z2379 u78 78),Z3742⟩,⟨(R (R Z588 u28 28) u44 44),(R u63 Z1572 63),(R u56 Z2768 56),Z3902⟩,⟨Z928,Z1811,(R Z3207 u122 122),Z4050⟩⟩,⟨⟨(R u65 Z71 65),Z1182,(R (R Z2141 u44 44) u58 58),Z3579⟩,⟨Z469,(R (R Z1391 u92 92) u123 123),Z2541,Z3774⟩,⟨(R Z747 u47 47),(R (R Z1629 u28 28) u64 64),Z2851,Z3929⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),Z3321,Z4104⟩⟩,⟨⟨(R u65 Z130 65),Z1220,(R Z2222 u123 123),Z3649⟩,⟨Z516,Z1501,Z2594,Z3827⟩,⟨Z786,Z1723,(R u57 Z2927 57),(R (R Z3954 u14 14) u78 78)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),Z3417,Z4139⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R u101 Z2317 101),Z3694⟩,⟨Z546,Z1544,(R Z2646 u123 123),Z3875⟩,⟨Z894,(R Z1763 u97 97),(R u63 (R u57 Z3118 57) 63),Z4022⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z3491,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R u57 Z2074 57),Z3557⟩,⟨Z404,Z1353,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3749⟩,⟨(R u108 Z595 108),Z1585,Z2797,Z3908⟩,⟨(R Z934 u81 81),Z1818,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4056⟩⟩,⟨⟨(R u1 Z92 1),Z1193,(R u108 Z2156 108),Z3613⟩,⟨Z479,(R u21 Z1452 21),Z2560,Z3780⟩,⟨Z760,Z1634,(R u56 Z2869 56),Z3933⟩,⟨Z971,(R u101 Z1889 101),Z3327,Z4112⟩⟩,⟨⟨Z151,(R Z1232 u120 120),(R u124 (R u108 Z2259 108) 124),Z3654⟩,⟨Z520,Z1513,(R (R Z2616 u52 52) u59 59),Z3832⟩,⟨Z796,Z1728,(R u121 Z2941 121),Z3965⟩,⟨(R Z1037 u92 92),Z1958,Z3434,(R Z1037 u92 92)⟩⟩,⟨⟨Z181,Z1293,Z2332,Z3710⟩,⟨Z555,Z1554,(R u124 Z2681 124),Z3879⟩,⟨Z899,Z1773,Z3158,Z4026⟩,⟨(R u21 Z1083 21),(R u56 Z2017 56),Z3501,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R u121 Z2102 121),Z3568⟩,⟨(R u65 Z434 65),(R (R Z1365 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨(R u108 Z606 108),(R Z1601 u127 127),(R u63 (R u56 Z2811 56) 63),Z3916⟩,⟨Z944,(R (R Z1839 u44 44) u52 52),(R u124 Z3302 124),Z4067⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1200 56),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3617⟩,⟨Z495,(R u85 Z1482 85),(R Z2566 u58 58),Z3786⟩,⟨Z774,Z1652,(R u56 (R Z2882 u52 52) 56),(R (R Z3944 u14 14) u78 78)⟩,⟨Z982,(R u37 Z1906 37),Z3335,Z4117⟩⟩,⟨⟨Z157,(R u57 Z1245 57),(R u124 (R u108 Z2266 108) 124),Z3661⟩,⟨Z530,(R Z1524 u14 14),Z2632,Z3840⟩,⟨Z809,(R Z1735 u33 33),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3971⟩,⟨(R Z1041 u92 92),(R u37 Z1971 37),Z3447,(R Z1041 u92 92)⟩⟩,⟨⟨Z189,(R (R Z1310 u28 28) u58 58),Z2343,Z3716⟩,⟨Z560,Z1559,(R u124 Z2688 124),Z3883⟩,⟨(R Z906 u17 17),Z1783,(R Z3183 u58 58),Z4035⟩,⟨(R u85 Z1106 85),(R u56 Z2023 56),Z3509,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R u56 Z2031 56),Z3517⟩,⟨Z346,(R (R Z1336 u92 92) u122 122),Z2358,Z3724⟩,⟨Z570,(R u63 Z1566 63),(R u56 Z2765 56),(R (R Z3896 u14 14) u78 78)⟩,⟨Z924,Z1799,Z3198,Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),Z2135,Z3575⟩,⟨Z459,Z1384,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3767⟩,⟨(R (R Z669 u69 69) u78 78),Z1614,(R u63 Z2823 63),Z3924⟩,⟨(R Z957 u17 17),(R u108 Z1853 108),Z3317,Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R u108 Z2200 108),Z3635⟩,⟨Z512,(R u85 Z1493 85),(R Z2589 u122 122),Z3816⟩,⟨Z783,(R Z1657 u92 92),(R u57 Z2924 57),(R (R Z3951 u14 14) u78 78)⟩,⟨Z992,(R u37 Z1913 37),Z3390,Z4131⟩⟩,⟨⟨Z162,(R u121 Z1268 121),(R u37 Z2284 37),Z3670⟩,⟨Z541,Z1537,(R Z2642 u123 123),Z3868⟩,⟨Z823,Z1758,(R u57 Z3111 57),Z4017⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),Z3473,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1133 21),Z2064,Z3525⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),(R Z2429 u127 127),Z3745⟩,⟨(R (R Z589 u28 28) u44 44),Z1580,Z2770,Z3903⟩,⟨Z929,(R Z1813 u97 97),(R Z3209 u122 122),Z4053⟩⟩,⟨⟨Z88,Z1187,(R Z2142 u58 58),Z3598⟩,⟨Z473,(R (R Z1392 u92 92) u123 123),Z2547,Z3775⟩,⟨(R Z748 u47 47),(R Z1630 u64 64),(R (R (R Z2856 u117 117) u120 120) u127 127),Z3930⟩,⟨Z967,(R u37 Z1875 37),Z3322,Z4105⟩⟩,⟨⟨Z141,Z1222,(R u124 (R u108 Z2252 108) 124),Z3651⟩,⟨Z517,Z1504,Z2606,Z3828⟩,⟨Z787,Z1724,(R u57 Z2928 57),(R (R Z3959 u14 14) u78 78)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),Z3427,Z4141⟩⟩,⟨⟨Z177,(R u121 Z1280 121),Z2325,Z3696⟩,⟨Z548,(R Z1547 u78 78),(R u124 Z2675 124),Z3876⟩,⟨Z896,Z1765,(R u121 Z3137 121),Z4023⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z3495,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1145 21),(R u57 Z2076 57),Z3563⟩,⟨Z405,Z1358,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3756⟩,⟨(R u108 Z598 108),Z1587,(R (R Z2802 u117 117) u120 120),Z3909⟩,⟨Z936,Z1819,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4057⟩⟩,⟨⟨(R u1 Z99 1),(R u56 Z1195 56),(R u108 Z2158 108),Z3614⟩,⟨(R Z480 u14 14),(R u21 Z1456 21),(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨Z771,Z1641,(R u56 Z2875 56),Z3938⟩,⟨Z972,(R u101 Z1891 101),Z3328,Z4114⟩⟩,⟨⟨Z154,Z1235,(R u124 (R u108 Z2261 108) 124),Z3656⟩,⟨Z521,Z1515,(R (R Z2618 u52 52) u59 59),Z3833⟩,⟨Z797,Z1729,(R u121 Z2942 121),Z3966⟩,⟨Z1038,(R u37 Z1959 37),Z3436,Z1038⟩⟩,⟨⟨Z183,Z1294,Z2335,Z3712⟩,⟨Z557,Z1556,(R u124 Z2682 124),Z3880⟩,⟨Z901,Z1774,(R (R Z3179 u58 58) u64 64),Z4027⟩,⟨(R u21 Z1085 21),(R u56 Z2019 56),Z3505,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1159 85),(R u121 Z2106 121),Z3569⟩,⟨(R u65 Z441 65),(R (R Z1366 u28 28) u59 59),(R u108 Z2474 108),Z3761⟩,⟨(R Z612 u92 92),(R Z1603 u127 127),(R u56 Z2812 56),(R (R Z3918 u14 14) u78 78)⟩,⟨Z945,(R Z1840 u44 44),(R u124 Z3303 124),Z4068⟩⟩,⟨⟨(R u65 Z115 65),(R u56 Z1201 56),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3618⟩,⟨Z499,(R u85 Z1484 85),(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨Z775,(R Z1653 u92 92),(R (R u56 Z2883 56) u64 64),(R (R Z3945 u14 14) u78 78)⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z3337,Z4122⟩⟩,⟨⟨Z158,(R u57 Z1248 57),(R u124 (R u108 Z2268 108) 124),Z3663⟩,⟨Z531,(R Z1525 u14 14),Z2633,Z3841⟩,⟨Z811,(R Z1737 u33 33),(R u124 (R u108 Z3095 108) 124),Z3972⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z3449,(R u21 Z1044 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1311 u28 28) u58 58),Z2346,Z3718⟩,⟨Z562,(R u63 Z1560 63),(R u124 Z2693 124),Z3884⟩,⟨Z920,Z1785,(R (R Z3184 u58 58) u64 64),Z4038⟩,⟨(R u85 Z1107 85),(R u56 Z2025 56),Z3510,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
