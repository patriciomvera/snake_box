import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s1884154 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711950553) (lf 98965710602256) (lf 57349)) (node (lf 1297089471455625232) (lf 16510673094) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 32988905898004) (lf 9445872513900345000124) (lf 32988905898004) (lf 32988905898004)) (node (lf 1745093) (lf 3162411) (lf 1745093) (lf 1745093))) (node (node (lf 22541666164743) (lf 15101305051) (lf 2031736) (lf 22541666164743)) (node (lf 1315075283132653572) (lf 140753462198480) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12416524441) (lf 141304359002337) (lf 12416524441) (lf 12416524441)) (node (lf 745551) (lf 3211583) (lf 745551) (lf 745551))) (node (node (lf 46730922074131) (lf 140202699579599) (lf 139650862661696) (lf 46730922074131)) (node (lf 3288703013) (lf 2072821) (lf 3288703013) (lf 3288703013)) (node (lf 68723839311917) (lf 3260675) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040714439) (lf 3195211) (lf 16040714439) (lf 16040714439))) (node (node (lf 13745371906056) (lf 16376496324) (lf 13745371906056) (lf 13745371906056)) (node (lf 26941055115281) (lf 8389615675) (lf 26941055115281) (lf 26941055115281)) (node (lf 1581121) (lf 3326231) (lf 1581121) (lf 1581121)) (node (lf 50583239802900) (lf 3228003) (lf 50583239802900) (lf 50583239802900)))) (node (node (node (lf 1409359877) (lf 1794139) (lf 105563317338136) (lf 1409359877)) (node (lf 10805780625) (lf 200118431744044) (lf 10805780625) (lf 10805780625)) (node (lf 134152768102548) (lf 2089087) (lf 134152768102548) (lf 134152768102548)) (node (lf 1468229558850871302) (lf 3309867) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 10268844169) (lf 1826911) (lf 105564391079976) (lf 10268844169)) (node (lf 1324083581899038726) (lf 1007699) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 9150449853405299277976) (lf 141304358772929) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 5436448837) (lf 3178821) (lf 5436448837) (lf 5436448837))) (node (node (lf 46732801155093) (lf 53332622934096) (lf 138553901154406) (lf 46732801155093)) (node (lf 7315234853) (lf 2040055) (lf 7315234853) (lf 7315234853)) (node (lf 139101174472885) (lf 3350935) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 3342667) (lf 1843409) (lf 1843409))) (node (node (lf 972865490711117960) (lf 1892455) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953460881) (lf 17114833147) (lf 12953460881) (lf 12953460881)) (node (lf 35738221944865) (lf 3178789) (lf 35738221944865) (lf 35738221944865)) (node (lf 1761367) (lf 3244397) (lf 1761367) (lf 1761367)))) (node (node (node (lf 4630683653) (lf 8255168603) (lf 139648178307096) (lf 4630683653)) (node (lf 15101075617) (lf 1957999) (lf 15101075617) (lf 15101075617)) (node (lf 16510337208) (lf 69827176546366) (lf 16510337208) (lf 16510337208)) (node (lf 118761216065732) (lf 3277107) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 13892722831) (lf 69825364451415) (lf 105565196386356) (lf 13892722831)) (node (lf 468400752277372964) (lf 2023669) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 4228341811) (lf 17249018081) (lf 4228341811) (lf 4228341811)) (node (lf 7315497029) (lf 3293509) (lf 7315497029) (lf 7315497029))) (node (node (lf 47830433718291) (lf 53332488618016) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 2023655) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956091) (lf 3326217) (lf 69823350956091) (lf 69823350956091)) (node (lf 5839167571) (lf 3277149) (lf 5839167571) (lf 5839167571))) (node (node (lf 155037179535378) (lf 56631493189671) (lf 155037179535378) (lf 155037179535378)) (node (lf 1482805) (lf 68727731888189) (lf 1482805) (lf 1482805)) (node (lf 35738289045536) (lf 3309861) (lf 35738289045536) (lf 35738289045536)) (node (lf 47834259308566) (lf 3244399) (lf 47834259308566) (lf 47834259308566)))) (node (node (node (lf 2617434119) (lf 53332555767885) (lf 1736788) (lf 2617434119)) (node (lf 15101075617) (lf 17114718439) (lf 15101075617) (lf 15101075617)) (node (lf 12416622761) (lf 9445881521099733975230) (lf 12416622761) (lf 12416622761)) (node (lf 118761216065672) (lf 3244349) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 3422724115) (lf 140202833862875) (lf 139650057355316) (lf 3422724115)) (node (lf 12349415560) (lf 2023635) (lf 12349415560) (lf 12349415560)) (node (lf 68723839311931) (lf 3195139) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376005711) (lf 3260743) (lf 6376005711) (lf 6376005711))) (node (node (lf 18143619768341) (lf 9445746397716005126304) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 1121531563521802424) (lf 1450033) (lf 1450033)) (node (lf 1581247) (lf 3211543) (lf 1581247) (lf 1581247)) (node (lf 14698602707) (lf 3293535) (lf 14698602707) (lf 14698602707))) (node (node (lf 35736342700049) (lf 468430992672604198) (lf 35736342700049) (lf 35736342700049)) (node (lf 33538661720085) (lf 563017030879117372) (lf 33538661720085) (lf 33538661720085)) (node (lf 1613893) (lf 3227943) (lf 1613893) (lf 1613893)) (node (lf 1108007568621101254) (lf 3219847) (lf 1108007568621101254) (lf 1108007568621101254))))) (node (node (node (node (lf 155653) (lf 15101272217) (lf 105562780467216) (lf 155653)) (node (lf 1297089473536073744) (lf 66527500754985) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 103366442524820) (lf 9445872513899808129212) (lf 103366442524820) (lf 103366442524820)) (node (lf 1630279) (lf 3195179) (lf 1630279) (lf 1630279))) (node (node (lf 22541666164741) (lf 15101305045) (lf 2064508) (lf 22541666164741)) (node (lf 1315079681447600132) (lf 130857723101360) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 16711622809) (lf 141304359002305) (lf 16711622809) (lf 16711622809)) (node (lf 181425459019852) (lf 3277119) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 46732801122323) (lf 14967038159) (lf 126458870415456) (lf 46732801122323)) (node (lf 4094042157) (lf 16980549813) (lf 4094042157) (lf 4094042157)) (node (lf 68723570810925) (lf 3293443) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040714383) (lf 3244363) (lf 16040714383) (lf 16040714383))) (node (node (lf 17593863946248) (lf 1999084) (lf 17593863946248) (lf 17593863946248)) (node (lf 35737416605713) (lf 8523833435) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356260913) (lf 3162395) (lf 35738356260913) (lf 35738356260913)) (node (lf 46734747664404) (lf 3309923) (lf 46734747664404) (lf 46734747664404)))) (node (node (node (lf 4630585349) (lf 6376104027) (lf 123155503644696) (lf 4630585349)) (node (lf 12953329817) (lf 2072813) (lf 12953329817) (lf 12953329817)) (node (lf 134153036538004) (lf 69827243532351) (lf 134153036538004) (lf 134153036538004)) (node (lf 14430101703) (lf 3326251) (lf 14430101703) (lf 14430101703))) (node (node (lf 11342585993) (lf 53332690034775) (lf 123156577386536) (lf 11342585993)) (node (lf 1324114368627269638) (lf 1007667) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4228358203) (lf 17249050849) (lf 4228358203) (lf 4228358203)) (node (lf 6241787981) (lf 3195205) (lf 6241787981) (lf 6241787981))) (node (node (lf 46732801122309) (lf 436900847076114464) (lf 139653412798566) (lf 46732801122309)) (node (lf 7315365933) (lf 17114783959) (lf 7315365933) (lf 7315365933)) (node (lf 16980123837) (lf 3178761) (lf 16980123837) (lf 16980123837)) (node (lf 15101206673) (lf 3178845) (lf 15101206673) (lf 15101206673))) (node (node (lf 972878685320454292) (lf 61029942616135) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3959857203) (lf 16980599003) (lf 3959857203) (lf 3959857203)) (node (lf 292768064666468384) (lf 3195173) (lf 292768064666468384) (lf 292768064666468384)) (node (lf 52232641372183) (lf 3309933) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 4630814725) (lf 1810525) (lf 1376296) (lf 4630814725)) (node (lf 12953329817) (lf 69826438291535) (lf 12953329817) (lf 12953329817)) (node (lf 2015416) (lf 69827176415294) (lf 2015416) (lf 2015416)) (node (lf 972891882010476680) (lf 3309875) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 13825605775) (lf 69825364418639) (lf 123157382692916) (lf 13825605775)) (node (lf 468396903785332744) (lf 2056437) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4501284810151336230938) (lf 17248821441) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 7315628109) (lf 3342661) (lf 7315628109) (lf 7315628109))) (node (node (lf 47830433718279) (lf 9445746397716005191888) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228243495) (lf 2023639) (lf 4228243495) (lf 4228243495)) (node (lf 69823350956079) (lf 3178773) (lf 69823350956079) (lf 69823350956079)) (node (lf 6107603027) (lf 3342685) (lf 6107603027) (lf 6107603027))) (node (node (lf 990895282853150860) (lf 61029808136231) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 33538661834789) (lf 68727664902236) (lf 33538661834789) (lf 33538661834789)) (node (lf 35738154827808) (lf 3326245) (lf 35738154827808) (lf 35738154827808)) (node (lf 9076798002144061571270) (lf 3285391) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 4764917767) (lf 68725987057749) (lf 1753174) (lf 4764917767)) (node (lf 123708011454617) (lf 17114718415) (lf 123708011454617) (lf 123708011454617)) (node (lf 12416622745) (lf 9445881521099197104318) (lf 12416622745) (lf 12416622745)) (node (lf 118761216049288) (lf 3277117) (lf 118761216049288) (lf 118761216049288))) (node (node (lf 1812127763) (lf 123710025162959) (lf 123158187999296) (lf 1812127763)) (node (lf 385069) (lf 2056403) (lf 385069) (lf 385069)) (node (lf 68723570860085) (lf 3219847) (lf 68723570860085) (lf 68723570860085)) (node (lf 6375989319) (lf 3293511) (lf 6375989319) (lf 6375989319))) (node (node (lf 13745439023113) (lf 9445746397715736690848) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 2056315) (lf 35737416622121) (lf 35737416622121)) (node (lf 17114341567) (lf 3227927) (lf 17114341567) (lf 17114341567)) (node (lf 1744981) (lf 3318163) (lf 1744981) (lf 1744981))) (node (node (lf 53328528744465) (lf 495453140528185382) (lf 53328528744465) (lf 53328528744465)) (node (lf 32988906012708) (lf 68726725247036) (lf 32988906012708) (lf 32988906012708)) (node (lf 1459212463857246212) (lf 3260711) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15101272279) (lf 3277179) (lf 15101272279) (lf 15101272279))))) (node (node (node (node (lf 155655) (lf 16711884953) (lf 1245208) (lf 155655)) (node (lf 1319065) (lf 1941613) (lf 1319065) (lf 1319065)) (node (lf 134153036562613) (lf 9335178535360133824700) (lf 134153036562613) (lf 134153036562613)) (node (lf 56630687948871) (lf 3244331) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 22541666230281) (lf 15101305037) (lf 2080894) (lf 22541666230281)) (node (lf 56628003282983) (lf 140753461969072) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115288703129) (lf 17249067233) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794255) (lf 3326271) (lf 1794255) (lf 1794255))) (node (node (lf 29138736029701) (lf 1843297) (lf 138553498501216) (lf 29138736029701)) (node (lf 7315267629) (lf 2007253) (lf 7315267629) (lf 7315267629)) (node (lf 11658900736126696767532) (lf 3318163) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1712209) (lf 3260747) (lf 1712209) (lf 1712209))) (node (node (lf 17593863929864) (lf 1933508) (lf 17593863929864) (lf 17593863929864)) (node (lf 35737416572945) (lf 8523833403) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356260897) (lf 3293473) (lf 35738356260897) (lf 35738356260897)) (node (lf 50583239688212) (lf 3178861) (lf 50583239688212) (lf 50583239688212)))) (node (node (node (lf 4630618117) (lf 8255152219) (lf 126454038577176) (lf 4630618117)) (node (lf 15100813465) (lf 1941709) (lf 15100813465) (lf 15100813465)) (node (lf 1556664) (lf 69826438225983) (lf 1556664) (lf 1556664)) (node (lf 15503909063) (lf 3162419) (lf 15503909063) (lf 15503909063))) (node (node (lf 11342651529) (lf 53332690001999) (lf 138549740404776) (lf 11342651529)) (node (lf 1384489) (lf 811059) (lf 1384489) (lf 1384489)) (node (lf 4094124083) (lf 17249050817) (lf 4094124083) (lf 4094124083)) (node (lf 7315529805) (lf 3227973) (lf 7315529805) (lf 7315529805))) (node (node (lf 10182836929063844724740) (lf 53332622934048) (lf 139654889193596) (lf 10182836929063844724740)) (node (lf 3984766962290204639244) (lf 2089207) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 16980091061) (lf 3211529) (lf 16980091061) (lf 16980091061)) (node (lf 1712273) (lf 3195229) (lf 1712273) (lf 1712273))) (node (node (lf 972878685320454280) (lf 61029808365639) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3557187603) (lf 17114816731) (lf 3557187603) (lf 3557187603)) (node (lf 35738289143856) (lf 3227941) (lf 35738289143856) (lf 35738289143856)) (node (lf 51682885648454) (lf 3342701) (lf 51682885648454) (lf 51682885648454)))) (node (node (node (lf 1543577607) (lf 53332555817045) (lf 1474612) (lf 1543577607)) (node (lf 15100813465) (lf 69826438291503) (lf 15100813465) (lf 15100813465)) (node (lf 2015422) (lf 69826371108926) (lf 2015422) (lf 2015422)) (node (lf 114362498449544) (lf 3326259) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 7674638256168252850312) (lf 12913288357932669026382) (lf 126455917625396) (lf 7674638256168252850312)) (node (lf 468400752277372936) (lf 2007251) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 1548349) (lf 3162371) (lf 1548349) (lf 1548349)) (node (lf 1695823) (lf 3162439) (lf 1695823) (lf 1695823))) (node (node (lf 1252013892092182534) (lf 8302034753247350751392) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 7449468967) (lf 2039929) (lf 7449468967) (lf 7449468967)) (node (lf 1432179870104240174) (lf 3277077) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 5704933395) (lf 3211615) (lf 5704933395) (lf 5704933395))) (node (node (lf 122058542678158) (lf 495453140528414790) (lf 122058542678158) (lf 122058542678158)) (node (lf 33538661834773) (lf 68727664902204) (lf 33538661834773) (lf 33538661834773)) (node (lf 9445602264933595480224) (lf 3162407) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 999917878962176198) (lf 3252619) (lf 999917878962176198) (lf 999917878962176198)))) (node (node (node (lf 4765048839) (lf 68725718556749) (lf 1835104) (lf 4765048839)) (node (lf 29140078370853) (lf 139654017630414) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526441) (lf 9445881518900173848766) (lf 12953526441) (lf 12953526441)) (node (lf 647245) (lf 3326269) (lf 647245) (lf 647245))) (node (node (lf 3422740499) (lf 140202833862871) (lf 126456722931776) (lf 3422740499)) (node (lf 483373) (lf 137455464251602) (lf 483373) (lf 483373)) (node (lf 35738221977645) (lf 3227907) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449731143) (lf 3342663) (lf 7449731143) (lf 7449731143))) (node (node (lf 18143619751945) (lf 9445746396616225063072) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189333009) (lf 8523849851) (lf 26941189333009) (lf 26941189333009)) (node (lf 17114341567) (lf 3277079) (lf 17114341567) (lf 17114341567)) (node (lf 51132995510293) (lf 3342687) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 53330676293657) (lf 495452590436827174) (lf 53330676293657) (lf 53330676293657)) (node (lf 32988906012692) (lf 9445872513900345131228) (lf 32988906012692) (lf 32988906012692)) (node (lf 178125984538628) (lf 3309863) (lf 178125984538628) (lf 178125984538628)) (node (lf 14564384921) (lf 3342715) (lf 14564384921) (lf 14564384921))))) (node (node (node (node (lf 141838207991812) (lf 9150593986187843240088) (lf 98966247473176) (lf 141838207991812)) (node (lf 1843361) (lf 200119438647372) (lf 1843361) (lf 1843361)) (node (lf 1098981675520925844) (lf 9445872510601273245884) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 56630687883271) (lf 3260715) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 9739988966106397196292) (lf 16980386013) (lf 98967321215016) (lf 9739988966106397196292)) (node (lf 56627600613383) (lf 1007715) (lf 56627600613383) (lf 56627600613383)) (node (lf 101716973658265) (lf 17249067201) (lf 101716973658265) (lf 101716973658265)) (node (lf 14631420108) (lf 3350935) (lf 14631420108) (lf 14631420108))) (node (node (lf 46730922074117) (lf 53332690051105) (lf 139653010145376) (lf 46730922074117)) (node (lf 4094009381) (lf 2007221) (lf 4094009381) (lf 4094009381)) (node (lf 12953559221) (lf 3326211) (lf 12953559221) (lf 12953559221)) (node (lf 1712335) (lf 3293515) (lf 1712335) (lf 1712335))) (node (node (lf 828750302635262088) (lf 1999044) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11879653521) (lf 13946306041455445753914) (lf 11879653521) (lf 11879653521)) (node (lf 35738356162593) (lf 3326241) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003002018649834406084) (lf 3195245) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 2483200005) (lf 6376087635) (lf 138548666662936) (lf 2483200005)) (node (lf 12953329809) (lf 16980484301) (lf 12953329809) (lf 12953329809)) (node (lf 16510337208) (lf 69827176546398) (lf 16510337208) (lf 16510337208)) (node (lf 126458200178887) (lf 3227955) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 13691388045) (lf 69825498701911) (lf 139649252048936) (lf 13691388045)) (node (lf 26940786663461) (lf 67076786634802) (lf 26940786663461) (lf 26940786663461)) (node (lf 8254890043) (lf 141304224555201) (lf 8254890043) (lf 8254890043)) (node (lf 6241755205) (lf 3260741) (lf 6241755205) (lf 6241755205))) (node (node (lf 12147957909) (lf 53332622835744) (lf 12147957909) (lf 12147957909)) (node (lf 3288719399) (lf 16577781975) (lf 3288719399) (lf 3288719399)) (node (lf 1564735) (lf 3293449) (lf 1564735) (lf 1564735)) (node (lf 15101206673) (lf 3244381) (lf 15101206673) (lf 15101206673))) (node (node (lf 7969822190145161560200) (lf 61029808365607) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1378133375302656018) (lf 2072701) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 35738289143840) (lf 3260709) (lf 35738289143840) (lf 35738289143840)) (node (lf 51682885648406) (lf 3211631) (lf 51682885648406) (lf 51682885648406)))) (node (node (node (lf 4764803079) (lf 68725718605909) (lf 1572928) (lf 4764803079)) (node (lf 15100813457) (lf 1648378493358686254) (lf 15100813457) (lf 15100813457)) (node (lf 12953526453) (lf 9445881521099734106334) (lf 12953526453) (lf 12953526453)) (node (lf 118760544960648) (lf 3178813) (lf 118760544960648) (lf 118760544960648))) (node (node (lf 1543675923) (lf 123710025195735) (lf 138550545711156) (lf 1543675923)) (node (lf 468400752277356552) (lf 2056439) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 35738222026805) (lf 3187075) (lf 35738222026805) (lf 35738222026805)) (node (lf 5436465223) (lf 3227975) (lf 5436465223) (lf 5436465223))) (node (node (lf 1253401) (lf 9445746397716005191840) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 1153058410315284696) (lf 7449600047) (lf 7449600047)) (node (lf 1432213954964701230) (lf 3293461) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14430150867) (lf 3277151) (lf 14430150867) (lf 14430150867))) (node (node (lf 1318945) (lf 495453140528414758) (lf 1318945) (lf 1318945)) (node (lf 29140480991253) (lf 68727664771132) (lf 29140480991253) (lf 29140480991253)) (node (lf 9445602263833815416992) (lf 3211559) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108004270019068102) (lf 3187075) (lf 1108004270019068102) (lf 1108004270019068102)))) (node (node (node (lf 1122313) (lf 12839492374438441861196) (lf 1884262) (lf 1122313)) (node (lf 29139809902597) (lf 17248919761) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953526425) (lf 17249067261) (lf 12953526425) (lf 12953526425)) (node (lf 745549) (lf 3162431) (lf 745549) (lf 745549))) (node (node (lf 1220629) (lf 17114603743) (lf 138551351017536) (lf 1220629)) (node (lf 163831125229612) (lf 2040053) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723839311925) (lf 3252619) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449862223) (lf 3162443) (lf 7449862223) (lf 7449862223))) (node (node (lf 17593863946260) (lf 23757373539) (lf 17593863946260) (lf 17593863946260)) (node (lf 35737416605737) (lf 8389615707) (lf 35737416605737) (lf 35737416605737)) (node (lf 2089151) (lf 3293463) (lf 2089151) (lf 2089151)) (node (lf 50583239802948) (lf 3162467) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 53330676293649) (lf 16510730471) (lf 53330676293649) (lf 53330676293649)) (node (lf 29140413874196) (lf 9445872513900345131196) (lf 29140413874196) (lf 29140413874196)) (node (lf 1679557) (lf 3326247) (lf 1679557) (lf 1679557)) (node (lf 15101272277) (lf 1179664) (lf 15101272277) (lf 15101272277))))))
set_option maxRecDepth 65536 in
private def p1884154 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113e0c2822d03d9 0x7ba228c2dd0625 0xaa40ef445383a2 0xacc181445585e6) (w 0x9040f942b3860e 0xaec18b42418596 0x7440f042bb8572 0x7d415c81f88597)) (q (w 0x7e61f9837a83eb 0x1b215cc28b086d 0xc8c180408b8116 0x524161830385d2) (w 0xc5e0af810c860f 0x10ea1bdc28b04c1 0x80c22344578406 0x116e1ac805488b3))) (q (q (w 0xaca12ec1c904b9 0xd141af445d8516 0xe241ed83c6868b 0xc021afc0bf0346) (w 0xd241c5445f8292 0x57403a438b817e 0x534161830080eb 0xd6e1fa835a88c3)) (q (w 0x118e08d8121084d 0x78a1b0c34906c1 0x534083446583a2 0x10cc04d8430820f) (w 0x254049843a88cf 0xe261c480be812b 0x11a6046823f04b5 0xa72235c22708c1)))) (q (q (q (w 0x8fc03a41c18382 0xb4c08940758122 0x41e161810688db 0x24e049814b02ed) (w 0xbda034c02900d1 0x604133446f85ba 0x11ce1fa833c88e3 0xf0a23ac007070a)) (q (w 0x11ce0d1800708e6 0x1c19c833b08b5 0x116e14782608677 0x4421a3c349068d) (w 0xea40be434982b2 0x68c1df8477866e 0x11ee16e82f288f3 0xb5a15ec2eb0579))) (q (q (w 0xcf400342d7857e 0x4fc17b42eb867e 0xcfe0d882f2867b 0x2fa23ec3e50511) (w 0xaac07e447588ea 0x11fe19e813f0092 0xbca1c2c385017d 0x68a240c1e10552)) (q (w 0xaa417b43c38786 0x12407f42a983be 0x121615583128907 0xcde19b8335000d) (w 0xcd600384770669 0x7c223bc21b0499 0xfdc1b1448783a2 0x6060c081e686c7))))) (q (q (q (q (w 0x942037c02d00dd 0x48c16c41e78436 0x80416b4123857e 0xb5e1fc83aa8403) (w 0xa4e149829506bd 0x43a16cc2dd061d 0xbfa087c2cd02b6 0xd1c00342ff8516)) (q (w 0xb3e1678280868f 0x4321d5c1c90331 0xb74188448982b2 0xc6c15b831c8917) (w 0xce0e180328637 0x11c20e1c11b062d 0xd0c003431d858a 0xce619c80068687))) (q (q (w 0x2fa003c341000d 0xe0c05f43418702 0x2fe1c380be8703 0x3ba1c1c38f01dd) (w 0xe4c07743878722 0xe361c680ee871f 0x68a077c39501dd 0xf040d14391877e)) (q (w 0xe561e281a28727 0x68a1dfc3c70345 0xf8412f41a38792 0xf161f1825e8783) (w 0xb9a12fc3df04bd 0xff417343c787f6 0xe7e1fb839e85cf 0xed21bac3f706e9)))) (q (q (q (w 0xfdc1a043b587ee 0xe361fb838c8683 0x97a1c8c3f70721 0xfe41b5425f87ee) (w 0xf261fc83cc86d7 0xce21e6c3f907cd 0xfe41c0433987f2 0xe4e1fc83928703)) (q (w 0xde21b6c3f506d9 0xfd41d6437987ea 0xede1fa83b6875b 0xf021c1c3f50705) (w 0xfcc1b743c187ea 0xebe1f983ae86df 0x1a1dcc3f30771 0xfcc05f400787e6))) (q (q (w 0xe561f98394817f 0xd5a1a7c3db069d 0xf6c1b2435787b6 0xec61ed83b086cb) (w 0xf621ddc3db0775 0xf6c1a143d987b6 0xefe1ed83be8687 0xdca1d2c3a70749)) (q (w 0xe9c1bf4373874e 0xd461d3835086ff 0xd9a1cec3a70739 0xe9c0774367874e) (w 0xa06168828081df 0xa66166829904fd 0x7560ea81d308e5 0xe9e05280a708e9)))))) (q (q (q (q (q (w 0x1c21edc2e90631 0x45c1a4403b8076 0xd2601f81e280e3 0xf6a1efc21503bd) (w 0x5740ba43238646 0xe94172815487c3 0xf9e17082f687c7 0xf6a1f0c32707c1)) (q (w 0xe0c1c243db82be 0x4e41f343f38262 0x23e04783e087cf 0xf86011804700c9) (w 0xfd60a882e50625 0xc4a1fbc1490845 0xb9418843f9829e 0x6a40d6845487f7))) (q (q (w 0xff60a08474835b 0x115606d80df0711 0x77a238c14d0215 0x74c1ef448d83a6) (w 0xaf615e81a683a7 0xa240be83b107d5 0x32e0f080cb0022 0xbd2071c0e302e5)) (q (w 0xd0423e43df827e 0x123e142826488fb 0x782191c2cd0645 0x7fc0c044918092) (w 0x7fe0e4825a8303 0x83e105820f03c1 0x42a12dc32d08b9 0x7ec1294493858e)))) (q (q (q (w 0x73c12c44958392 0x11a224bc32b039f 0x52c1594469864a 0x52c15883008933) (w 0x11ae174846a8937 0x962044c08900d1 0xa2c131449d8132 0x128614d831a893f)) (q (w 0x117a251c1c904b1 0xb0417f445f865e 0x1296046825485ff 0x3ea12ac08704a9) (w 0x53422e44a7827e 0xba40a682fe8953 0x71e0e382a485ff 0x66a152c21b03bd))) (q (q (w 0x57c08a419b8392 0x1176195845c82bf 0xba4145831f05f9 0xb2409142fd8582) (w 0xb1c0844123840a 0x8161bc80aa8213 0x4220afc2cd02bd 0x56419141098232)) (q (w 0x9e406a80a88647 0xcb415940a984ea 0x12c1a340d58296 0x86c15442b38086) (w 0x12ae0a182f68553 0x40407680130675 0x11f2256c1dd01fa 0xbdc17a81b30192))))) (q (q (q (q (w 0x3ec06482fa8367 0x63416740fb8286 0xb3e1a88026831b 0xb2a042c08500cd) (w 0xa2417a447d8436 0x71e14d81c6895f 0x1ba12ec20304b9 0xb4033406f8406)) (q (w 0x5f41d7839a80cf 0x364049439b828a 0x23e074808e8127 0x117a074c2c50301) (w 0xc7c17f41818586 0x6b610e81ac858b 0xbfe10a82190345 0x73a22fc2270951))) (q (q (w 0xb341ed41cf864a 0x12a60e1844c87b7 0x12ce21b84b1881e 0x7b4028818508e5) (w 0xf5411a447388a6 0x85c0ef44b58726 0xd1c19a84b78346 0x87419f81de8973)) (q (w 0xbdc00883fc867f 0x1321fec1e103be 0x28a25dc33706a6 0x47408644bd8182) (w 0x50417b44bf82b2 0x38e03c80e28983 0x130e1718231061d 0xd7a262c3bd0311)))) (q (q (q (w 0xf6a263c2310466 0x6ac12643db8642 0xeb40be41ab849e 0xa7614e82a28993) (w 0xc52151c3370695 0x8bc18a44cb8466 0x103a1e3c2af078e 0xc16109821b060a)) (q (w 0x1a2082c1190209 0xdc25d406983fa 0x8b411583c2899b 0x3460688296899f) (w 0x9fa14bc2d10225 0xedc0c4427f85a2 0x4423c44d18786 0x13161a384c489a7))) (q (q (w 0x1aa26ac2d10229 0xa40cc44d7823e 0x13c08d806a8053 0xa60fe80288333) (w 0x45226cc09f016d 0xa8c01344db829e 0x137606381728547 0x137e16f821705e5)) (q (w 0xbd2270c0430675 0x1140bd44e385ba 0x2ca022c48301fe 0x82c179417b84e6) (w 0x16416542f385be 0x14c1a344e588a6 0xf4410f44e780a2 0x13ae0d784e9872a))))))) (q (q (q (q (q (q (w 0x13b60a981510711 0x1aa277c1d1067d 0x6f40d1406b8406 0xcbc113849889e3) (w 0xd041cb81448933 0x13d60a5817489e7 0x9de06980d704ed 0x1820c9c1c50325)) (q (w 0x2d20e2c02100a6 0x62400b84f7803a 0x13ee00d84cc89f3 0x13f60e8845303da) (w 0x2da1edc23f07b5 0x6ec0f844ff8026 0xe22281c4530a03 0xd0c069812b018e))) (q (q (w 0x5c40b980b5016e 0x141602c805b00a6 0x2c402e84dd0145 0x82c24644dd816a) (w 0x141e1d981a302fa 0x61c05a8015090d 0x13b426540a7814e 0x14260be84790762)) (q (w 0xe3c098812d02d9 0x5bc02c85028a17 0xabc10b81310786 0xe2417083e70272) (w 0x11c0e8834305d6 0x5f425b45038082 0x6f416c44b78766 0x81a286c23303da)))) (q (q (q (w 0x6560cb81950392 0x73a0cbc1a1043d 0x8427b41cf847e 0x13de273834703e2) (w 0xfc41c280d107f5 0x85c16f82f687e3 0x6dc10a83c285bf 0x93c0f681ab049a)) (q (w 0xc4c22041ab83a2 0x10ec1ed84408a1f 0x144e098838e8a23 0xca038c2d100e1) (w 0x1d412c831b0396 0xce048823f0652 0x1c62248071087d 0x2cc05b80cf0155))) (q (q (w 0x17c27382fe80eb 0x7440f08247045a 0x7600e80b28123 0xc6e029802103e2) (w 0x87a194c2c308e1 0x130c27444498796 0xf8c18a447185de 0x110423882ff061e)) (q (w 0x2cc052827302be 0x61419a800b0026 0x6bc0f6805300a2 0x114c0e881e103c6) (w 0x11c6028833487c7 0x145e0d7851580a6 0x7b40c182810879 0xf8e1f1828183a2))))) (q (q (q (q (w 0x11041f182d9087d 0x4c059827302be 0x14414083350016 0x6bc0f6845300a6) (w 0xa060e881e103c6 0x57c223832b08bd 0x9cc0b3831507c7 0xf8405980b700fa)) (q (w 0x117e19a800b0026 0x33c1bc80df0709 0x4c0598075016e 0x14c1fa85170016) (w 0xeec0cb81888a33 0x1f41bb837d0792 0x2c00983e100ea 0x7b4177845f0a2e))) (q (q (w 0x6bc029805103a2 0x117e17084ae832f 0xe441af851b87ca 0x57c226451d842e) (w 0x59c18a851d089b 0x5a4052827301be 0x4c1f080b3016e 0x6bc0c283350016)) (q (w 0x148617082f48a3f 0x6241c081a1043e 0xf241e683bb0512 0x33c1bb837d01be) (w 0x1d405b807d02d2 0x2c00983e10166 0xa040cb851f0a2e 0x7b40f081e3035e)))) (q (q (q (w 0x114c029805103a2 0xa060af8440832f 0x8740ef81b108f6 0x7440f681850972) (w 0x2d405d80aa8793 0x147e03a84bd0146 0x147c19483c9087d 0xce41bb834306e2)) (q (w 0x1154282432981e2 0x144029834307ea 0x31c0ab816a8793 0x12f405180bd0176) (w 0xb8410e82f682d7 0xf8c22685030272 0x29413880df08aa 0xf240b580b3016e))) (q (q (w 0xdc428f83290356 0xd0c17583770742 0x11c02c805b0672 0x1440788197007e) (w 0x7440f6845300a6 0x65e08b848882d7 0x40e0a381170205 0x65c0b54117807e)) (q (w 0xf8c119839082d7 0x91c177821f0796 0x9be13782ae8653 0x4ac281c12d07f6) (w 0x20c070851d098e 0x8cc16e81a306ce 0x74421f815f0882 0x148e19480cf048e)))))) (q (q (q (q (q (w 0x11261c8851d0891 0xd8c1a0803b0265 0xa9c17a828907ca 0x8cc13a844d055a) (w 0x37c0b38449037e 0x7ac194852302d2 0x2dc05980cf048e 0x11c41f0800b0026)) (q (w 0x78c10781c5035e 0xee0b581d103c2 0xe0429083e30899 0xa040b480df0512) (w 0xddc1e683930466 0xf84123803b00ea 0x4c05b80b3019e 0x7840d784710016))) (q (q (w 0x78c0b5820f038a 0x9bc245403b83a2 0xd7c224812b025a 0x20c11a80e105ba) (w 0xdfc1b383d700ea 0x91c0e881a3072a 0x20e05b80b3019e 0x11e201dc1970075)) (q (w 0x7c403081bb0046 0x78c10781af0076 0xee0b581d103c2 0x37c099c13908bd) (w 0x8cc140850508aa 0xd1c2678507043e 0xcdc1e583eb05d6 0x14c02380410686)))) (q (q (q (w 0x140c0b7426f8416 0x1154059815105ca 0x8d420b8505097a 0x9bc0ce82190503) (w 0xf5402c816b0416 0xd0c1b8851f03a2 0x16c020833906ee 0x3c4029803b008e)) (q (w 0xf5402c828084df 0xddc1a183710a3e 0x3c4029805b0672 0x6740cf81a904a2) (w 0x74413781df0a2a 0x164020804702d6 0xec01f81030076 0xd1c25e831a84df))) (q (q (w 0xc42140c37309ee 0x59c05982e504e6 0xca61b884bd08aa 0xabc063830b02d9) (w 0x2dc28582710146 0x13141b88329016a 0xfc2063c1bb0686 0x36c25e816706da)) (q (w 0x61c18d84f90182 0x7c40dd8063018e 0xaba060c281077a 0xfec0b7826d025a) (w 0x37c22a84ed05ca 0xc2c13882ae818f 0x31c0b884dd0a16 0x1741a184c506e2))))) (q (q (q (q (w 0x105c010c0c10042 0x10414083dd046a 0x7c40dd80f1008e 0x5ac10581d104de) (w 0x7c40dd82ff0076 0x104137828102d6 0x744078803b008e 0x31e0cf850680bb)) (q (w 0x6ec0104171846a 0x744023804103e2 0xf740f881bb02e2 0x74402380410502) (w 0xec137816b082e 0x6a40be402181e2 0x8420b807d04a2 0x11c02082810766))) (q (q (w 0x1740ef80f10076 0x12f405a402183a2 0x45c010405d8166 0x6bc19a40218076) (w 0x8601084128077 0x11e20b5c00b0669 0x7c403081bb0016 0x9be005806482e3)) (q (w 0x78c0f08091048e 0x83c0b8409183a2 0x7840f181af08a6 0xc5c21c424783a2) (w 0xb44166844a8617 0x145c229431b8226 0xca60e881e103c6 0x10dc21983db0871)))) (q (q (q (w 0x3ac06184f2866f 0x10c41b1c4830202 0xf2e139831486cf 0x5a408083370a32) (w 0x114c1b381ed02ce 0x33c0e881e303c2 0xaac0a7850e86cf 0x10c4241810d062e)) (q (w 0x10cc0e7840087b7 0x5a422881010872 0xd9c1ed807902ce 0xf8405980b700ee) (w 0x84c194800b0026 0xd9e0e881e103c6 0x11c21883c90615 0x114c09483670092))) (q (q (w 0xd9e16a80570042 0x10cc21b82b90931 0xf6e01984388793 0x85c0d181bd05b2) (w 0x57c21c43e38426 0x17428f827305b2 0xca4024805b0792 0xce41a1837706e2)) (q (w 0x7b4229805300a2 0xcbc27a43c983a2 0x1dc219843702b2 0x3640b0836307e3) (w 0xb64139807486c7 0xcc1f1843906fe 0x7440f6843302b2 0xd7a1f1c0b30426)))))))) (q (q (q (q (q (q (q (w 0xd7a1fdc2d9037a 0xb34225844d830a 0xfec0ac811505a2 0x120c08080eb0286) (w 0x33c1b1821707c6 0x6bc00980b3016e 0x8c1f081e103c6 0x14c1b383c9008e)) (q (w 0x840e8845303da 0x714238817086c7 0x7840f181af041e 0x8cc1ed417183a2) (w 0x5c60b88362838b 0x10021b3c343071d 0x1414072838f892e 0x10cc21b8227010e))) (q (q (w 0x304012838e8793 0x10dc1138337010e 0x10411483c90866 0x68a012c1d10092) (w 0x8c411982dd09de 0x304094830a8183 0x1041408431004a 0xb5402b836303a2)) (q (w 0x960b880490042 0x1cc14781cb005d 0x89c24c814b04b2 0x31a017c099065e) (w 0x84c01940738342 0x10e4029847103be 0x68c0dd823303e2 0x67411a409983a2)))) (q (q (q (w 0xf7421980730132 0x10dc060843902ba 0x10cc1408025005e 0x5c401f80490082) (w 0xd8c114802103a2 0x10e41198448804b 0x10c418b80df02d2 0x20a039c0570252)) (q (w 0x5841f88159038a 0x83c000843300e6 0x6bc109836307c2 0x2dc06780d903c2) (w 0x11c0f180130166 0x8c16a802103a2 0x9d403a4073804a 0xd7c1c081bf06ee))) (q (q (w 0x20e05980b7019e 0x40415680eb0186 0x7ac05b80730906 0x83c03081af0026) (w 0x11c01181e103c6 0x7441b180250002 0x52c1968174804b 0x2dc21880d902b2)) (q (w 0xf84009807700fa 0x86c21b83290046 0x8e0e881e103c6 0x77c12581a90669) (w 0xdc428f818505fe 0x139c19c834306ee 0x8c023805900b6 0x7b4229805300a2))))) (q (q (q (q (w 0x33c279402383a2 0x2cc05b80eb0186 0x145400984830202 0x86c0b5806500fa) (w 0x1240f081e30432 0x114c02880530046 0x1f4128402383a2 0x1ec047840080a7)) (q (w 0x10dc17d8251026a 0x6c402984310646 0x68c17f81df0352 0x24402380410502) (w 0x8b411481d10872 0x84011822b045e 0x1240484053804a 0x84012802300a6))) (q (q (w 0xc5410684f08043 0x8e1a184ed0626 0xb6422880d707f5 0x14e0108412804b) (w 0x11aa02cc32b04b9 0x102c208840f0642 0x70c223405b880e 0x1ce0e4819080c3)) (q (w 0x23e101808d0331 0xca048c125052d 0xce205841102ba 0x130c0c4826d055d) (w 0x87c04cc1a1041a 0xeb41da83cf018f 0xcd40be803d0752 0x7440f6801b035e)))) (q (q (q (w 0x5ec268412988a6 0x6f423c800b0026 0x41a0acc21705b2 0x10f2083c04f0236) (w 0x44c0a782d10796 0x7b4218811b021a 0x264226410d83a2 0xddc1c283830156)) (q (w 0x37c22a83bb0702 0x2cc067810d07ea 0xc0058013016e 0x7b400d81af0252) (w 0x6bc0ac845303a2 0x114c0e881ed0036 0x18404783368133 0xd6c02a4061866e))) (q (q (w 0x4a61a280548157 0x2c2030c09900c1 0x55c05d80d30146 0xb84178845502da) (w 0xe7c12f8373055e 0xf41d483b30762 0x11e419a817d030a 0x11220acc01b035e)) (q (w 0x57610b835f0272 0x4ce1e681330701 0x5740c2807506ee 0x2dc05980cf01be) (w 0x5c60d7800b0026 0x6c0e8841702b2 0x80c0444159842e 0x2640ac80608113)))))) (q (q (q (q (q (w 0x7440f681e103c6 0x186029840508a6 0xabc1b9827100b9 0x5f401e820d0766) (w 0x6c0d7833508f2 0xccc1fb81768133 0x96a092c1250136 0x49609284450292)) (q (w 0x10cc21b846700b1 0x4c05b80d9024a 0x114c109809900b3 0x7440f6818502c2) (w 0xabc13684c28133 0x5ac23c803d041a 0x6bc0c280990016 0x114c0e881ed0036))) (q (q (w 0xdd41b9851e8133 0x4960be83a90766 0x6bc109816100b2 0x24422140598036) (w 0x1c60b080710302 0x10cc101811f0115 0x97c15782db00e2 0x5ac0be803d0752)) (q (w 0x26402c801f0016 0x7b400d81af0426 0x5f202cc45303a2 0x22e1b880718762) (w 0xcdc183808f088d 0x16602c82130966 0xedc009817b0311 0xb640de83c308f2)))) (q (q (q (w 0x114c0e881ed0036 0x2460278102811f 0x24421c811f021d 0x85c0d7808f0123) (w 0x242047c05300b2 0x2c23c81bd05b2 0x18402c8217011e 0x78c0d78053080a)) (q (w 0x1660e881ed03c2 0x642011c3470045 0x84c1828461053e 0x86c207814d0586) (w 0x23e083843e80c3 0x6f412781670995 0xfd406d835f036e 0x614052835e8133))) (q (q (w 0x52610283848207 0x15204cc0df0131 0xbfc23c83610006 0xb6c18781bd02b3) (w 0x60c0d7817900c2 0x81c0bac2150036 0x9140ed82d503d2 0x5dc162841082ef)) (q (w 0x7b410d8407081e 0x5620bbc45303a2 0xeca0acc215035e 0x4960be8125059e) (w 0x1fc092800b09fd 0x56422781b7049e 0x6bc10a801b0132 0x26622981d103da))))) (q (q (q (q (w 0x86c04c808f0861 0x41c259408f82ee 0xae413040998436 0x23c04c84370582) (w 0x86c0bc805302ee 0x26608f8488811f 0x14c0478125880a 0x7440f081e300b2)) (q (w 0xb6c1fc811080b3 0x434059408f856e 0x6c2668009001e 0x102422981d103da) (w 0x2da086c05300b2 0x1152088c009001e 0xdc08881298252 0xfd40bbc33b0036))) (q (q (w 0x16401b8053021a 0x114c0e881ed0036 0x10ec22b8256821b 0x1104046823f064a) (w 0x5ee109843b0812 0x16e177810700b5 0x46c18d818502b9 0x16c20284a9043a)) (q (w 0x13f408880db01be 0x73a02dc1d103da 0x16c0bd4097812e 0x43602c8053021a) (w 0x11820c0c1070821 0x12c40c082e9063e 0x3c408b80588303 0xcea086c0f1021a)))) (q (q (q (w 0x7440f681178036 0x3741c2419188a6 0x7b400884fa81bb 0x14c0e8845303be) (w 0x434078819980b2 0x27409e8100821b 0x2dc0b184848343 0x2c00980ff0202)) (q (w 0x70e02584e082c7 0x6840d781630045 0x6c0bb402383c6 0x16421883f5006e) (w 0x7440f6810d00a6 0x30c080416388a6 0x6f42744177813a 0x716189831505c6))) (q (q (w 0x1c60e2807109d9 0x3f40e5c13508b9 0x784109819101da 0x68403841cf83a2) (w 0xbbc0f681cf0876 0x7440f081e3035e 0x4040e5843a8343 0x684001809f0046)) (q (w 0x7b400d81e10426 0x13820d0c45303a2 0x114c0e881ed0036 0x70c0d041cb8096) (w 0x7b400d805302c6 0x4420d0c45303a2 0x101c08f84fd0126 0x80c0394093865e))))))) (q (q (q (q (q (q (w 0x164049843280e7 0x24e029810d0342 0x44a0e7c0530809 0xb0418082b7023e) (w 0x83609a8205865e 0x84c0c880ed01fa 0x402125c1d103c2 0x84c125809f041a)) (q (w 0x812106c1d103c2 0x12c19d414b8296 0x72c10642058036 0x24c0d08053039e) (w 0x47c0354093883a 0x10cc0b1809b007e 0x4340298059080e 0x7b4038843e821b))) (q (q (w 0x7440f081e3035e 0x85c09d802480e3 0x3b407e8071023f 0x7b404f809d0322) (w 0x7440f081e3035e 0x85c0a1802480e3 0x3b40758023087e 0x6c03880ff0202)) (q (w 0x78c0d7845303da 0x103a012c1d103c2 0x3f408f80718132 0x78c0d781ed01da) (w 0x47e01281d103c2 0x1d413982d90289 0xe141a08379072e 0x2dc07580cf02ee)))) (q (q (q (w 0x2c07f81010166 0x114c0f6801b013e 0x47a0b1c1d103c6 0x64407680ff013a) (w 0x70c012816102c6 0x114c0e881ed0036 0x960298093021a 0xc3c28981bd077d)) (q (w 0x1d2049c2ab090a 0xd741c981f9089e 0xde403a410d86b2 0x40e05983850206) (w 0x74c10c810d00a9 0x24008800f03be 0x7440f6801b09fa 0x14c02c8453006e))) (q (q (w 0x113c23c410d804a 0xb940958312823f 0x86410a84d08257 0x6f4284839a82c3) (w 0x3f408f812b02c2 0x27c04e819101da 0x78c22981ed0036 0x78410d8219042a)) (q (w 0x58c0c8416183a2 0x58407f80ed0046 0x7440f6801b03c2 0x7b400d81c308a6) (w 0x14c086845303a2 0x6dc1274023804a 0x6c04f833a804b 0x2c09480b6821b))))) (q (q (q (q (w 0x43407f80eb022e 0x27c19a410d8036 0xec0f14117835e 0x7b400d803b83c2) (w 0x512094c45303a2 0xd040818397042e 0x2cc05b8177019e 0x40407581290016)) (q (w 0x6bc086811701fe 0x7b400d81e103c6 0xdea08bc45303a2 0x5860bc81298582) (w 0x5842228073081d 0x58e09f818302f2 0x87c1e883af02f9 0x13241c24191835e))) (q (q (w 0xea40c2825e8343 0xbc4157817d08f2 0x10920c8c1af0322 0x70e28882c10606) (w 0x70c038c071087d 0x84c0e88191042e 0x3b407e8163026a 0x7840f181170006)) (q (w 0x14c02c81d103da 0x26c26b40598046 0x1044220844708b2 0x87410b83c28137) (w 0x37607080dc822f 0x37406782a30165 0xca06ec2eb070a 0xdc10240338122)))) (q (q (q (w 0xe9c06e80b08123 0xabc13880b081bb 0x50c0a282e70186 0x30e175839901ba) (w 0x72a048c09103d9 0xcea06ec05900a6 0x7b400d80e1806e 0x10020b1c45303a2)) (q (w 0x16c21984070112 0x4408881df01ca 0xfc011805302c6 0x16e06e81d100b2) (w 0x77c109803302f5 0x8c02981630022 0x16c06e81d100b2 0x1660e8803a8067))) (q (q (w 0x77c02dc1b105f5 0x22617581170972 0x4dc0b2825f078d 0x3f412783a9075e) (w 0x113c0db81bd02fa 0x4340ac800301da 0x114c0e881ed0036 0x3760ee8219042a)) (q (w 0x43619a816b09b1 0x4bc157811f0789 0xec404e839d028a 0x5f407e80ff0766) (w 0x40a08fc00301da 0x3fc05980eb019e 0x5ac086809f02ee 0x77406e811f066a)))))) (q (q (q (q (q (w 0x114c0e881ed0036 0x78a06ec219042a 0x3760e880dd0396 0x12c19a81a90491) (w 0x3740f081df006e 0x114c0e881ed0036 0x12da06ec0530066 0x12c15981b70352)) (q (w 0x86c0f081df0492 0x114c0f6801b01ba 0x10da06ec03303a2 0x14c0c0843905fa) (w 0xcc10d82130046 0x3740cc402381ba 0x5840ef40238046 0x37610181fe8067))) (q (q (w 0x72086c15f0849 0x54059401d802e 0x7600e81f10032 0xffa08fc0870945) (w 0x372097c08d092e 0x117409a817300ee 0x8a4195812f01ca 0x7440ef82130046)) (q (w 0xcac08f412f883a 0x77c109812f0816 0x8c117822902c2 0x108c0e88053021a) (w 0x5e40948070823f 0x52c20b412f83c6 0x35614580d4826f 0xbc20441458876)))) (q (q (q (w 0xca017c145026e 0xfc0e8802f0426 0x434117812f00e2 0x14c08f822903a2) (w 0x3b419a402f8046 0x8d4149827a8067 0xd7c1e083d5014a 0x5f2038c3c30726)) (q (w 0x29413d40ed8766 0xe2c0be83a904be 0xabc03881bf01da 0x27409d82f10322) (w 0x86c01980ff01fa 0x78c10781e1043a 0xfac257403383a2 0x3cc038c17d0762))) (q (q (w 0x3b600e809d0556 0x3ce0be83b10789 0x7c40df801904f6 0xbc40c88479055e) (w 0x86c01980ed01fa 0x78c10781e1043a 0x40c041403383a2 0xab40758143019e)) (q (w 0x3fc08080b3016e 0xcc000809f0016 0x7840f1820f043a 0x6c419a403383a2) (w 0x3d415581dd05f2 0x12c0e880f7003a 0xcec28040838086 0x74400e82eb022e))))) (q (q (q (q (w 0x77c04fc0430096 0xcc0e880f70106 0xbec0d882888107 0x2ce1f6813f01f6) (w 0x102421d809501b9 0xb340ad8318812b 0x4ec06184c4819f 0xcec04481f101f2)) (q (w 0x2cc0be819d033e 0x12c15983b30182 0x7740e880830086 0x33c04a40898066) (w 0xfac14482fa812b 0x774025817d0762 0x74400e80f9013a 0x22400e80f900b6))) (q (q (w 0xbc01981d103ba 0x7c202dc0530046 0xd74044c1bb00aa 0x74415980070346) (w 0x1472003c0430096 0x8d2059c21d01b6 0xf54059816d09da 0x82c10d83bf0726)) (q (w 0x55c0b740b3843a 0x2fc1b283a30102 0xf041f440818712 0x148415780bf8512) (w 0x39406d808105c2 0x5400c80b504f6 0x6ec0df823303e2 0x87410d81d10166)))) (q (q (q (w 0x8d416e84ae8167 0xefc1c983eb07aa 0x30e10e820b0436 0x2fe15780bf05e9) (w 0x37621d8327019d 0xb6c06e83250129 0x6404d827b017e 0x6ec0df823303e2)) (q (w 0x3e400380b30186 0x82c10e809f013a 0x20c02d81df0436 0x8a40298033007e) (w 0x1e0e8802f0046 0x172019c4a30815 0x7c400a80190116 0x11e4029c0010376))) (q (q (w 0x234035405b8002 0x20e06480a280d7 0x97c157812d070d 0xb7c041836906de) (w 0xbc269821105e6 0x14c00e80050022 0x7440568023000e 0xea412f82ae812b)) (q (w 0x84425c817d0072 0xbc01181d109a6 0x26e04a8011015a 0x25404d80e10a01) (w 0x2b401080110046 0x5402e409583a2 0x13e404dc1f10032 0x7c204ec01d097a))))))))) (q (q (q (q (q (q (q (w 0xee404e80e10312 0x8d41ea83d706d6 0x6740cf81b108f6 0x8c01081d1012a) (w 0x774056802f000e 0xa6420f40958022 0x6ec04d409d884a 0xd4c1aa839106de)) (q (w 0x26e0028001009a 0x3840f881bb09a1 0xe4c1a28088813f 0x3c03a837706fa) (w 0x26c04f80030012 0x29c1b784bc8013 0x13425d8355003a 0x2b4010800703a2))) (q (q (w 0x14c07081f0801f 0x101a029c19d0376 0x1c01081970132 0x13e203ac0ad082e) (w 0xe041da8089814a 0x9c0f8834d0696 0x7405880b701c2 0x7c404480b4803b)) (q (w 0x1340028037004e 0xed41a0834f06ae 0x74051836906e2 0xbec03f814102d2) (w 0x134c0d481b104a2 0x8ac11680070042 0x2b410d83e70046 0x744152801100ea)))) (q (q (q (w 0x28c05280b0800b 0x115417d81410702 0xf541ec81b106d6 0x8c04a8235096a) (w 0x441f38005000e 0x744056807503be 0x20c06d80b0803b 0x141c13883730716)) (q (w 0xe426081f1055e 0x67c10882f3006e 0x8c04a801d001e 0x441f38005000e) (w 0x744056807503be 0x7440ef801100a6 0x2b400380230042 0x7c40dd84b4803b))) (q (q (w 0x8400381d1099a 0x2b4011820b000a 0x4cc1ac404d843a 0x6ec0f8805380aa) (w 0x44406d80df02ba 0x87404d804d0006 0x8c0e8801d0416 0x1d40568021000e)) (q (w 0x6cc058401d800a 0x54427680e50282 0x174245802702a6 0x7c4157827104da) (w 0x26c00784cd0072 0x13bc0048233077e 0x744003823105ba 0x74060835106e6))))) (q (q (q (q (w 0x2b403a80230042 0x36c06f815c8013 0x134c0ef80090222 0x8cc118800503a2) (w 0x7416e84ef0046 0xaba002c0ad00ea 0x682004c2f101e6 0xf4004827b014a)) (q (w 0x6ec0df81f10676 0x50409c805b096a 0x36c07280808013 0x2c404580a2801f) (w 0x740698148803b 0x2fc170800f02da 0x9d41538070801f 0xb5c0be400f801e))) (q (q (w 0x37c0b681570742 0xf400780bd0176 0x6ec0df81f10676 0x1c004805b096a) (w 0x8c10781e30042 0x140f0821d08fa 0x26056807503a2 0x7c406d80df00a5)) (q (w 0x4c0058171016e 0x78c02d847d0006 0x1410781e1043a 0x84011800700ea) (w 0x11e2003c1d1015a 0x78c00380090466 0x78410e8023041e 0xbc05681d1000a)))) (q (q (q (w 0xb40cd4005815a 0x260028412800f 0x7c2007c119039d 0x139c0318347002e) (w 0x5e0e8807d0082 0x101a007c11b001d 0x1ba00ec40f067a 0x1242194021811a)) (q (w 0xb41d540238816 0x80c00340278406 0x5e0238016800f 0xbe161814d0209) (w 0x51c020c2c70209 0x6c272833a808f 0x77c0f6824d0022 0x74422982cb006e))) (q (q (w 0x139c13781e28023 0x103a00bc1d1002e 0x124202402f805e 0x14e2488404809b) (w 0x194127801f0325 0x1560838426803f 0x1b202dc1090865 0x17601682030242)) (q (w 0x1f4126801705fd 0x240238416802f 0x11c25f8430808f 0x9b41e240098012) (w 0xb741878131055e 0x10ac03581ce808f 0x13c002810d045e 0x73c0028463039e)))))) (q (q (q (q (q (w 0x86c02a842c80c7 0x460e780050022 0x10ac027846300d5 0x140e780630022) (w 0xbd202ac1090023 0xb740208135091e 0x74401f81e302f2 0x6bc11784e9021a)) (q (w 0x78c11982310596 0x15408681d1007e 0x8402d40638022 0x16e0088021824e) (w 0x19c03b80ab0355 0x7b400d803700b6 0x15c031845303a2 0x56202dc011024e))) (q (q (w 0x19c03b824f036e 0x16c16581e30042 0x114c0e881ed0036 0x44093805700c6) (w 0xfc02a4021809e 0x1560e881e3009f 0xde01b81dd07f9 0x9b4157803d0125)) (q (w 0xdc165821709a2 0xb642778153037a 0x6c1fa82dd08a2 0x2422981d103da) (w 0xa5c20f4037821a 0xf9414380cc807b 0x9b4157838d07e6 0x5940b382e30986)))) (q (q (q (w 0x1940e284e902a6 0x3401e8185005e 0xfd40e8800b0026 0xf4c063400d835e) (w 0xfd41a38367077a 0xbe0e881ed0036 0x7440f6800d0021 0xb2c0d7802f0042)) (q (w 0x18c2298037009e 0x3c02a810d0012 0x144094840e801b 0x5e40108453001a) (w 0x3602a8063006e 0x2c0ba807d00c9 0x184007808e8023 0x81c0e881ed0306))) (q (q (w 0x76c16a81e9048a 0x1440088058801f 0x341228207001e 0x1540bc804f0596) (w 0xb540f481db0042 0x114c0e881ed0036 0x1054086800900c6 0x5c03e80248013)) (q (w 0xca006c1d103da 0x3c40248023010e 0x78c01f8084801f 0x4609081d1005a) (w 0x5b200bc4ed0915 0x78a010c31101a2 0x4400481d1009a 0x3e195800e8023))))) (q (q (q (q (w 0x4600280110825 0x1074011c08d00b9 0x13aa012c10d045e 0x43411782330462) (w 0x32400980a0805f 0xce09f82f50202 0x11415680a90079 0x91c000801303d6)) (q (w 0xea41bf840502fa 0x8c411984ef0722 0x9416e80c103ba 0x1408680090022) (w 0x744004802500a6 0x1401984168003 0xb7406083730012 0x408e8011021a))) (q (q (w 0x77400e8408806f 0x408e80370092 0x3c408682ef05ba 0x601280110012) (w 0x76000802f0021 0x8a41658227001d 0x103c086822f0816 0x744004801d0922)) (q (w 0x142098001004a 0x12c17581168003 0x3e0f181df0086 0xe84023803302a9) (w 0x45c1c983bf06da 0xb7427781dd042e 0xb640de800f01ae 0x3e0e881ed0036)))) (q (q (q (w 0x4ac021804b08e9 0x3c23781e10956 0x7b416c801b01ae 0x74416e845108a6) (w 0x4004810d000a 0x4c0b28100801f 0x1440b5803b00ca 0x6c0d781dd03a2)) (q (w 0x6bc0e28405003b 0x7b4004810d048a 0x96000845303a2 0xcbc047849b0225) (w 0x43420b811d0846 0x3c00080250426 0xc52011c0230022 0x12b2012c4ed0526))) (q (q (w 0x6bc1df8025027a 0x2e2012c01b030a 0x712016c121005a 0x760d7840b003a) (w 0x93c18a81650959 0x9426881b7037a 0xfd400e8215001a 0x7440f6801b035e)) (q (w 0xac201400d88a6 0x102400f819500f6 0x5e416a81e903b6 0x760e881ed0306) (w 0x55200fc0d5081d 0xab4075848504ee 0x7c23980130906 0xf40c282ff074a))))))) (q (q (q (q (q (q (w 0x85400e801b0426 0x114c0e881ed083a 0x81c086800f001a 0x8c0ed82d503d2) (w 0x440ee81af005a 0x7408e80090002 0xb540f4820703ba 0x44006841d03b6)) (q (w 0x3c011802d0012 0x114a006c10d0002 0x78424880010122 0x104c004800d03a2) (w 0x5fc1324001800a 0x5e41a44005851a 0x3614283de8013 0x127a007c0310069))) (q (q (w 0x47408740118582 0x760bf845a8027 0xcec00c818704f9 0x10bc141844a8033) (w 0x8e13581ec803f 0x3a012c31d0831 0x6c268400f8056 0x127200dc1ed03de)) (q (w 0xad40f9402b8666 0xc611c80ce805f 0x131a017c2b1005d 0x752019c1410272) (w 0x7940f080150016 0x992005c05f00ca 0x4fc07e82ab001a 0x560c6841a801b)))) (q (q (q (w 0x108201ac221034d 0x11b201bc4050246 0x484236403b8236 0xd61128034807b) (w 0x272022c14f09a9 0x11620f80450916 0x114023c0110845 0x9fc20f40458522)) (q (w 0xb42094045808a 0xc7420c80010506 0xb62028037008a 0x1052026c18b0579) (w 0xb420d84050076 0x9e40c180288077 0x3f408082ad015e 0xffc03481cd007e))) (q (q (w 0x5bc0b6807701ca 0xb4c08a814f027e 0xa601e84130506 0x69a00ec2c10039) (w 0xb040c5804d03b2 0x90c0d3403d803a 0xf40fb81f503b2 0x105c0148423003a)) (q (w 0x106c16981fd008a 0x101401b802d0076 0x124a014c125003b 0x75c074402d807e) (w 0x5e400640378446 0xf6024803b88ca 0x942026c2bf04cd 0x902027c21b035a))))) (q (q (q (q (w 0x136c24540518576 0x9fc148809d008e 0x5b2029c2d104d2 0x6fc1894055818a) (w 0xa241f283910916 0x85c09f82dd00aa 0xbdc09f84e3043a 0x14202ac13f05ba)) (q (w 0x94c01a829b0316 0xc940e4823d03f6 0x42c004826680a3 0x2a02cc1d1058e) (w 0x79c02781b9005a 0x107403e821b08ee 0x105402c841b00a2 0xd2005c135027e))) (q (q (w 0xffc1928097038e 0x36403e8079083a 0x53c005816d02de 0xc7420c801d082e) (w 0xbb4018400b808e 0x77c26981e0803b 0xb4109802a805b 0xae0e882290462)) (q (w 0xc01c847908c9 0x144c09680208007 0xabc00183870043 0xe4c1df83c107de) (w 0x1292018c3c3072a 0x32c24640358406 0x67c10b82df09be 0xa0c214403983a2)))) (q (q (q (w 0x84c01a404f887a 0xc01080ee806b 0xfbc21e82af007a 0xe4c1df802b0782) (w 0x143400d81a30786 0x74422582dd09de 0xa410480530392 0xa4c019851a8007)) (q (w 0xefc00b82950722 0x4240048264802f 0x1004073829c8013 0x138c14284130012) (w 0xf400b814101c6 0xb7427780010506 0x138a010c1d10a1a 0x1040048135050a))) (q (q (w 0xac01084168013 0xc0d280530392 0xb74277850d0052 0xb62019c1d10412) (w 0x401980238046 0x108c212800303a2 0x2c18c40038022 0xb3400e82ed0472)) (q (w 0x3a001c003064a 0x2c250400f81ce 0x104c0028013034e 0xc212823f0506) (w 0x1092001c001008a 0x1002001c003064a 0x5c007814101c6 0x72401e80870042)))))) (q (q (q (q (q (w 0x13bc286830900a6 0x8c004803905ba 0x40e880470006 0xab400c4005882e) (w 0x3240c384a7090e 0xc34159804b0086 0x5c02a803b07be 0x68c0028409080e)) (q (w 0xe4277850d0046 0xb740e880010012 0x10d2002c0470006 0x14206843d007a) (w 0xc02981d10012 0xf40184005808e 0xb742778039081a 0x104a004c1d10a1a))) (q (q (w 0x1402780090506 0x11c00180530002 0xac011801a800b 0xe4277850d000a) (w 0x744000800305ba 0x104a001c0470392 0x7440f68183004e 0x1600082830006)) (q (w 0x8a400181c90069 0xb74234801e8013 0x63c0da802d067e 0x77c0bc800700e6) (w 0x7a401c80050012 0x11c02981c903a2 0x107c00080030406 0xb24100400180a6)))) (q (q (q (w 0x11f421140038662 0x1052002c0490022 0xb1c20a40078216 0x1e01f80068013) (w 0x2e11b823b034d 0x98c15081c1005d 0x94c109847b050a 0xa140048262801f)) (q (w 0x952009c47b08fe 0xccc20b80130426 0x2c0288425001e 0x1064008817f0846) (w 0xdc0fd81c90052 0x1082007c1e9002a 0xc7420c80010006 0x1a001c00f0836))) (q (q (w 0x86c15481e5026a 0x7940248028800f 0x1e10d8007001f 0x86c003800f0011) (w 0x10740bc8419008e 0x99a001c31d0006 0x15c01440078012 0x105c19984948013)) (q (w 0x10740058213001a 0x12414284810436 0xa340238009080a 0x2e012800304ca) (w 0x101400080050839 0x1064005841b0012 0x1342104001863a 0x1a000c0030002))))) (w 0x10006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1884154 : (runProg 5 (evenMask 217) (s1884154,get4 s1884154 0) p1884154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h100 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1884154 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u100 Z2266 100),Z3901,(R u1 Z3 1)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z2644 u83 83) u113 113) u116 116),(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3207,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z3517,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩⟩,⟨⟨Z149,(R u78 Z2359 78),(R u81 Z4012 81),Z149⟩,⟨(R (R Z906 u17 17) u50 50),(R u120 (R Z2906 u116 116) 120),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u91 Z1428 91),Z3293,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z1879 37),Z3608,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z463,Z2425,Z4078,Z463⟩,⟨(R u21 Z1077 21),(R u121 (R u114 Z2977 114) 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1515,Z3323,Z1515,Z1515⟩,⟨(R u101 Z1996 101),Z3663,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u114 (R Z2588 u113 113) 114) u116 116),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1194,(R u57 Z3112 57),Z1194,Z1194⟩,⟨Z1606,Z3430,Z1606,Z1606⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z3769,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2276,Z3925,(R u1 Z37 1)⟩,⟨(R u79 Z808 79),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R (R Z1338 u82 82) u89 89),Z3211,(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3524,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z2382,Z4019,(R u100 Z185 100)⟩,⟨(R (R Z957 u17 17) u27 27),(R u57 Z2924 57),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨Z1446,Z3300,Z1446,Z1446⟩,⟨(R u37 Z1906 37),Z3632,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z475,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4152,Z475⟩,⟨(R u21 Z1083 21),(R u121 (R u91 Z3029 91) 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1539,Z3328,Z1539,Z1539⟩,⟨(R u120 (R u100 Z2054 100) 120),Z3670,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨(R Z613 u75 75),Z2594,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u120 Z1228 120),(R u121 Z3132 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1620,Z3488,Z1620,Z1620⟩,⟨Z2170,Z3813,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z2290 37),Z3939,(R u1 Z44 1)⟩,⟨(R u79 Z813 79),Z2806,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u91 (R (R Z1390 u75 75) u89 89) 91),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u91 (R (R Z1390 u75 75) u89 89) 91),(R u91 (R (R Z1390 u75 75) u89 89) 91)⟩,⟨(R (R u100 Z1865 100) u116 116),Z3559,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z2394,Z4035,(R u79 Z335 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2930 121),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1458 21),(R u120 Z3307 120),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u37 Z1911 37),Z3639,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z516,(R (R (R Z2461 u44 44) u64 64) u176 176),Z516,Z516⟩,⟨(R u21 Z1133 21),(R u121 (R u91 Z3040 91) 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1557,Z3359,Z1557,Z1557⟩,⟨(R u57 Z2067 57),Z3746,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2610,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1288,Z3168,Z1288,Z1288⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3495,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2194 u44 44) u59 59) u171 171),Z3821,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2340,(R u81 Z3996 81),(R u1 Z102 1)⟩,⟨(R u78 Z819 78),(R u120 Z2837 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u91 Z1422 91),Z3260,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u100 Z1869 100) u116 116),Z3601,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z2411,Z4049,(R u1 Z414 1)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u121 Z2937 121),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1504,Z3319,Z1504,Z1504⟩,⟨(R u37 Z1960 37),Z3647,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z566,Z2485,Z566,Z566⟩,⟨Z1182,(R Z3102 u116 116),Z1182,Z1182⟩,⟨(R u91 (R u79 Z1585 79) 91),Z3424,(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R u121 Z2102 121),Z3755,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z794,(R (R Z2618 u59 59) u179 179),Z794,Z794⟩,⟨Z1305,(R (R Z3183 u58 58) u190 190),Z1305,Z1305⟩,⟨Z1712,Z3501,Z1712,Z1712⟩,⟨(R Z2221 u75 75),Z3868,(R Z2221 u75 75),(R Z2221 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z2267 100),Z3903,(R u1 Z5 1)⟩,⟨(R (R Z801 u14 14) u15 15),Z2656,(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,⟨(R (R Z1335 u82 82) u89 89),Z3208,(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩,⟨Z1765,Z3519,Z1765,Z1765⟩⟩,⟨⟨Z155,(R u78 Z2368 78),(R u81 Z4014 81),Z155⟩,⟨(R (R Z908 u17 17) u50 50),(R u120 (R Z2908 u116 116) 120),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u91 Z1430 91),Z3294,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3610,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z469,(R u79 Z2426 79),Z4134,Z469⟩,⟨(R u21 Z1078 21),(R u121 Z2979 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1518,Z3325,Z1518,Z1518⟩,⟨(R u101 Z2000 101),Z3665,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u116 116),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1196,(R u57 Z3117 57),Z1196,Z1196⟩,⟨Z1608,Z3441,Z1608,Z1608⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z3773,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z2278 37),Z3931,(R u1 Z39 1)⟩,⟨(R u79 Z809 79),(R u120 (R u114 Z2790 114) 120),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1339 u82 82) u89 89),Z3227,(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R u100 Z1796 100),Z3525,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u100 Z186 100),Z2383,Z4025,(R u100 Z186 100)⟩,⟨(R (R Z962 u17 17) u27 27),(R u57 Z2925 57),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨(R u21 Z1449 21),(R u120 Z3304 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1907 37),Z3633,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z479,(R (R Z2457 u44 44) u176 176),Z4153,Z479⟩,⟨(R u21 Z1085 21),(R u121 Z3037 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u78 Z1542 78),Z3351,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u100 Z2055 100),Z3742,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩,⟨⟨(R Z614 u75 75),Z2600,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u57 Z1242 57),(R u121 Z3137 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1627 u28 28) u160 160),Z3489,(R (R Z1627 u28 28) u160 160),(R (R Z1627 u28 28) u160 160)⟩,⟨Z2188,Z3816,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2329,(R u81 Z3982 81),(R u1 Z45 1)⟩,⟨(R u78 Z815 78),Z2823,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u91 (R (R (R Z1391 u75 75) u83 83) u89 89) 91),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u91 (R (R (R Z1391 u75 75) u83 83) u89 89) 91),(R u91 (R (R (R Z1391 u75 75) u83 83) u89 89) 91)⟩,⟨(R u100 Z1866 100),Z3560,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2399,Z4041,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2931 121),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1470 u157 157),(R u120 Z3310 120),(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u37 Z1913 37),Z3641,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z521,Z2482,Z521,Z521⟩,⟨(R u21 Z1140 21),(R u121 (R u91 Z3041 91) 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1562,Z3412,Z1562,Z1562⟩,⟨(R u57 Z2070 57),Z3749,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u78 Z723 78),Z2613,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1293,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1293,Z1293⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3496,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨Z2217,Z3823,Z2217,Z2217⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2341,(R u81 Z3998 81),(R u1 Z103 1)⟩,⟨Z822,(R u120 Z2840 120),Z822,Z822⟩,⟨(R u91 Z1423 91),Z3261,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u100 Z1870 100) u116 116),Z3602,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z2413,Z4070,(R u1 Z417 1)⟩,⟨(R u21 Z1044 21),(R u121 Z2940 121),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1507,Z3320,Z1507,Z1507⟩,⟨(R u37 Z1969 37),Z3649,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z567,Z2486,Z567,Z567⟩,⟨Z1187,Z3105,Z1187,Z1187⟩,⟨(R u91 Z1586 91),Z3425,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2117,Z3756,Z2117,Z2117⟩⟩,⟨⟨Z795,(R (R Z2619 u59 59) u179 179),Z795,Z795⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3503,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u100 Z2254 100),Z3870,(R u100 Z2254 100),(R u100 Z2254 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u100 Z2269 100),(R u81 Z3921 81),(R u1 Z9 1)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2753,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1336 u82 82) u89 89),Z3209,(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨Z1782,Z3521,Z1782,Z1782⟩⟩,⟨⟨Z158,(R u78 Z2370 78),(R u81 Z4016 81),Z158⟩,⟨Z943,(R u120 (R Z2910 u116 116) 120),Z943,Z943⟩,⟨Z1432,(R u120 Z3298 120),Z1432,Z1432⟩,⟨(R u101 Z1895 101),Z3612,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z473,Z2435,Z4139,Z473⟩,⟨(R u21 Z1080 21),(R u121 (R u114 Z2980 114) 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1524 u14 14),Z3326,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2011,Z3666,Z2011,Z2011⟩⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R u114 (R (R Z2590 u82 82) u113 113) 114) u116 116),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1199,(R u57 Z3118 57),Z1199,Z1199⟩,⟨Z1609,Z3473,Z1609,Z1609⟩,⟨(R (R (R Z2143 u44 44) u58 58) u170 170),Z3810,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z2284 37),Z3933,(R u1 Z42 1)⟩,⟨(R u79 Z810 79),(R u120 (R u114 Z2791 114) 120),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u91 (R (R (R Z1388 u75 75) u83 83) u89 89) 91),Z3231,(R u91 (R (R (R Z1388 u75 75) u83 83) u89 89) 91),(R u91 (R (R (R Z1388 u75 75) u83 83) u89 89) 91)⟩,⟨(R u100 Z1799 100),Z3553,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u100 Z187 100),Z2387,Z4032,(R u100 Z187 100)⟩,⟨Z989,(R u57 Z2927 57),Z989,Z989⟩,⟨(R u21 Z1452 21),(R u120 Z3305 120),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1908 37),Z3635,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4167,(R Z480 u14 14)⟩,⟨(R Z1102 u150 150),(R u121 (R u91 Z3038 91) 121),(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R u78 Z1545 78),Z3352,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u120 (R u100 Z2056 100) 120),Z3743,(R u120 (R u100 Z2056 100) 120),(R u120 (R u100 Z2056 100) 120)⟩⟩,⟨⟨(R Z616 u75 75),Z2606,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u57 Z1245 57),(R u121 Z3143 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3491,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),Z3817,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2330,(R u81 Z3984 81),(R u1 Z90 1)⟩,⟨(R u78 Z816 78),Z2824,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u91 (R (R (R Z1393 u75 75) u83 83) u89 89) 91),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u91 (R (R (R Z1393 u75 75) u83 83) u89 89) 91),(R u91 (R (R (R Z1393 u75 75) u83 83) u89 89) 91)⟩,⟨(R (R u100 Z1867 100) u116 116),Z3561,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨Z404,(R Z2406 u15 15),Z4043,Z404⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 Z2933 121),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1500,Z3317,Z1500,Z1500⟩,⟨Z1958,Z3642,Z1958,Z1958⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z2483,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨(R u21 Z1142 21),Z3052,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1574 u15 15) u27 27),Z3417,(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨(R u57 Z2074 57),Z3752,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R u79 (R Z775 u75 75) 79),(R (R Z2615 u59 59) u179 179),(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,⟨Z1294,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1294,Z1294⟩,⟨Z1656,Z3498,Z1656,Z1656⟩,⟨(R Z2218 u75 75),Z3854,(R Z2218 u75 75),(R Z2218 u75 75)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2346,(R u81 Z4000 81),(R u1 Z104 1)⟩,⟨Z894,(R (R Z2858 u87 87) u117 117),Z894,Z894⟩,⟨(R u91 Z1425 91),Z3262,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z1873 37),Z3604,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u1 Z420 1),Z2414,Z4072,(R u1 Z420 1)⟩,⟨(R u21 Z1046 21),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1511,Z3321,Z1511,Z1511⟩,⟨(R u37 Z1970 37),Z3651,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z576,Z2487,Z576,Z576⟩,⟨Z1188,(R u57 Z3106 57),Z1188,Z1188⟩,⟨(R u79 Z1589 79),Z3427,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2135,Z3757,Z2135,Z2135⟩⟩,⟨⟨Z796,(R (R Z2620 u59 59) u179 179),Z796,Z796⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3205,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),Z3505,(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩,⟨(R u100 Z2258 100),Z3872,(R u100 Z2258 100),(R u100 Z2258 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2272,Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z2774 u50 50) u53 53) u56 56),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R Z1337 u89 89),Z3210,(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z1785,Z3522,Z1785,Z1785⟩⟩,⟨⟨(R Z163 u36 36),(R u78 Z2371 78),Z4017,(R Z163 u36 36)⟩,⟨Z946,(R u57 Z2923 57),Z946,Z946⟩,⟨Z1434,(R u120 Z3299 120),Z1434,Z1434⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3613,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z474,Z2439,Z4140,Z474⟩,⟨(R u21 Z1081 21),(R u121 (R u114 Z2981 114) 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u78 Z1538 78),Z3327,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u120 (R u100 Z2043 100) 120),Z3668,(R u120 (R u100 Z2043 100) 120),(R u120 (R u100 Z2043 100) 120)⟩⟩,⟨⟨(R Z612 u75 75),(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u116 116),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u120 Z1227 120),(R Z3129 u53 53),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1614,Z3475,Z1614,Z1614⟩,⟨Z2164,Z3811,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z2287 37),Z3938,(R u1 Z43 1)⟩,⟨(R u79 Z811 79),(R u114 Z2796 114),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 (R (R Z1389 u83 83) u89 89) 91),(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3557,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2388,Z4033,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z990,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z990,Z990⟩,⟨(R u21 Z1456 21),Z3306,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1910 37),Z3637,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u78 Z497 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u21 Z1130 21),(R u121 Z3039 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1553,Z3357,Z1553,Z1553⟩,⟨(R u120 Z2057 120),Z3745,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z617,Z2607,Z617,Z617⟩,⟨(R (R Z1256 u17 17) u27 27),Z3158,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3493,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2193 u44 44) u59 59) u171 171),Z3820,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2335,(R u81 Z3988 81),(R u1 Z92 1)⟩,⟨(R u78 Z818 78),(R (R Z2829 u53 53) u56 56),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u91 Z1421 91),Z3258,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u100 Z1868 100) u116 116),Z3598,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z2409,Z4048,(R u1 Z408 1)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2935 121),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1501,Z3318,Z1501,Z1501⟩,⟨(R u37 Z1959 37),Z3645,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z565,Z2484,Z565,Z565⟩,⟨(R u21 Z1144 21),(R Z3099 u116 116),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1579 u15 15) u27 27),Z3418,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u121 Z2093 121),Z3754,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z777,(R (R Z2616 u59 59) u179 179),Z777,Z777⟩,⟨Z1296,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1296,Z1296⟩,⟨Z1658,Z3500,Z1658,Z1658⟩,⟨(R Z2220 u75 75),Z3866,(R Z2220 u75 75),(R Z2220 u75 75)⟩⟩⟩,⟨⟨⟨Z141,(R Z2353 u14 14),(R u81 Z4004 81),Z141⟩,⟨Z897,(R u120 Z2899 120),Z897,Z897⟩,⟨(R u91 Z1426 91),(R u120 Z3292 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z1875 37),Z3606,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z459,(R u79 Z2418 79),Z4077,Z459⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 (R u114 Z2974 114) 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1513,Z3322,Z1513,Z1513⟩,⟨(R u37 Z1972 37),Z3661,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1193,(R u57 Z3111 57),Z1193,Z1193⟩,⟨(R u91 (R u79 Z1598 79) 91),Z3428,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z3765,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨Z797,(R (R (R Z2642 u83 83) u113 113) u116 116),Z797,Z797⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3206,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z3506,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u100 Z2260 100),(R u81 Z3899 81),(R u100 Z2260 100),(R u100 Z2260 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1884154 ok1884154)
