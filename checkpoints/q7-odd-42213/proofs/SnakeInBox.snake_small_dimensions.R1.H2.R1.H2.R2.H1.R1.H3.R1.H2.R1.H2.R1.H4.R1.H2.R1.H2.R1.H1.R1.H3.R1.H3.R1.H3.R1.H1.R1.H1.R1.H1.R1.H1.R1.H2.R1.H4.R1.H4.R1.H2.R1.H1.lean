import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15033761888) (lf 548869) (lf 548869)) (lf 62125695672337) (lf 123709085556881) (lf 69826572574799)) (node (node (lf 918828891648401540) (lf 138552693194836) (lf 918828891648401540) (lf 918828891648401540)) (lf 11658617006051033448476) (lf 1117015867454570696) (lf 16980549861)) (node (lf 102265051635858) (lf 125908377182341) (lf 53332488618016) (lf 3227907)) (node (lf 783718705347707014) (lf 1695939) (lf 136904835916005) (lf 3211631))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 1466419) (lf 14430150867) (lf 140203773255855)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100905971869) (lf 68725718605853) (lf 1121531563521933528)) (node (lf 846764701413228684) (lf 98531217821735768159698950) (lf 55531981545509) (lf 3309861)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 32988905898004) (lf 1098997070630109332) (lf 132506789224625)) (node (node (lf 29139004465171) (lf 16107044971) (lf 29139004465171) (lf 29139004465171)) (lf 1548465) (lf 69825498701915) (lf 68727731888189)) (node (lf 10805813393) (lf 44535120453641) (lf 1892455) (lf 3326257)) (node (lf 7315234853) (lf 16040730831) (lf 1925347) (lf 117658213859356))) (node (node (node (lf 9740205138888510980100) (lf 125357748158536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094124083) (lf 9076798002144061571222) (lf 2007251)) (node (lf 117110136348821) (lf 46734143692805) (lf 140202833862875) (lf 69827176546398)) (node (lf 99517413531813) (lf 128107668906121) (lf 9076843046387410583718) (lf 3195211)) (node (lf 4228243471) (lf 62128917192781) (lf 132507057823917) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 1925288) (lf 1106053) (lf 1106053)) (lf 132503030849705) (lf 132505178546321) (lf 110620845065368920025317422)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 16980091067) (lf 6241869907) (lf 16443547829)) (node (lf 119859250946194) (lf 8412670172895966150788) (lf 123709958062288) (lf 3326211)) (node (lf 11879653543) (lf 1925339) (lf 132506789404873) (lf 3342703))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 483379) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 8523341883) (lf 68725987057741) (lf 8389615675)) (node (lf 6375858209) (lf 127008023060679) (lf 468429893160960036) (lf 3227943)) (node (lf 1925293) (lf 1695823) (lf 9150666052579048063144) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 16443154581) (lf 1761367) (lf 1085498367650955440)) (node (node (lf 5704491029) (lf 16912449643) (lf 5704491029) (lf 5704491029)) (lf 565315) (lf 6510338135) (lf 68727664771132)) (node (lf 303139) (lf 468418346611163204) (lf 56631493189671) (lf 3309885)) (node (lf 11611185293) (lf 13893165199) (lf 62129722662989) (lf 10469859356))) (node (node (node (lf 110512261111941) (lf 131954818023496) (lf 110512261111941) (lf 110512261111941)) (lf 12819325083) (lf 123709622509781) (lf 2023635)) (node (lf 954862087049461892) (lf 55531042021381) (lf 140202699612375) (lf 572024230268092478)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 62129454243941) (lf 3342667)) (node (lf 12819243183) (lf 62127843385361) (lf 139104127590605) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 17047027838) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 44531361898505) (lf 136353804124246) (lf 44531361898505) (lf 44531361898505)) (lf 12685058221) (lf 14967070875) (lf 16712130791)) (node (lf 51131384569877) (lf 43435608825863) (lf 1013431976446263456) (lf 3227913)) (node (lf 15637749925) (lf 6241787981) (lf 128108608430249) (lf 3342715))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 51132995624981) (lf 508967238281003088)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 1040447) (lf 51132995575837) (lf 17114833147)) (node (lf 270365) (lf 127007486173319) (lf 128108474179749) (lf 3195179)) (node (lf 1532067) (lf 6375989319) (lf 9150666052578913616040) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 16644595832) (lf 11208417415) (lf 11208417415)) (lf 409638) (lf 5839142982) (lf 1007667)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 1614019) (lf 69825364451415) (lf 1139548161054703804)) (node (lf 1368227) (lf 468418346611146760) (lf 468430992672604198) (lf 3293509)) (node (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 62129722466349) (lf 138548935098396))) (node (node (node (lf 900812293645844612) (lf 117661971955796) (lf 900812293645844612) (lf 900812293645844612)) (lf 1548349) (lf 136904298930391) (lf 2056371)) (node (lf 2214764553) (lf 117111747322053) (lf 1144036915530088654) (lf 1148555360443678910)) (node (lf 8412526040113556504708) (lf 745549) (lf 62129454243913) (lf 3277149)) (node (lf 11745419407) (lf 123709085573321) (lf 9298240007368016167084) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 11879653521) (lf 5704933395) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980091053) (lf 68725987057755) (lf 16577781975)) (node (lf 103914654638229) (lf 56630687948871) (lf 15504023779) (lf 3227925)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 136904835899593) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 33538661720085) (lf 46734747664404) (lf 132507192107217)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 139650796044462) (lf 105181121531399715726917660) (lf 17114816699)) (node (lf 6509830161) (lf 8486466154191170060422) (lf 8707908163813707907236) (lf 3326251)) (node (lf 3288703013) (lf 7449731087) (lf 876643) (lf 10469531676))) (node (node (node (lf 1140924423) (lf 17047249022) (lf 1140924423) (lf 1140924423)) (lf 16711590057) (lf 135804250415255) (lf 67076786634802)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 1613893) (lf 6376054863) (lf 139104597409980)) (node (lf 55528894341157) (lf 119311039013061) (lf 131407143297191) (lf 3227975)) (node (lf 7449485359) (lf 62128917192783) (lf 110016824881924623630434348) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 33538661785629) (lf 136903762026697) (lf 9224480056518695862450)) (node (lf 2147647496) (lf 125907571875973) (lf 53332555735073) (lf 9408965512754617893054)) (node (lf 10847144907794593103878) (lf 1695949) (lf 66527500738633) (lf 3178861)) (node (lf 16040452239) (lf 123709085556937) (lf 1957999) (lf 1597608))))) (node (node (node (node (node (lf 155655) (lf 15302197348) (lf 155655) (lf 155655)) (lf 1369121227842879504) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 11658900734477227884572) (lf 1117015867454554312) (lf 16980549845)) (node (lf 119857237680274) (lf 7822338331541218279556) (lf 123710025179345) (lf 3252619)) (node (lf 1035923583015338118) (lf 1794255) (lf 128108608659657) (lf 3244399))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 434227) (lf 14698586323) (lf 9372026984762366017742)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 139100905906333) (lf 53332555767885) (lf 2056315)) (node (lf 846763051944411276) (lf 118211393167559) (lf 59930162274341) (lf 3326245)) (node (lf 1433773) (lf 13758931085) (lf 132506789159081) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 12148170901) (lf 9002984002601856041108) (lf 1085498367919587536)) (node (node (lf 46732801122323) (lf 16108052592) (lf 46732801122323) (lf 46732801122323)) (lf 1548449) (lf 6510338139) (lf 68726792364093)) (node (lf 123705863938193) (lf 57729259986953) (lf 61029942616135) (lf 3178813)) (node (lf 7315365933) (lf 14027448463) (lf 2056427) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 126457259802696) (lf 92918464454791) (lf 92918464454791)) (lf 8254890043) (lf 9076770979996205891734) (lf 2007219)) (node (lf 117110136283269) (lf 55530236715013) (lf 123710025162959) (lf 69827176546366)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3244363)) (node (lf 7449600047) (lf 53331750395921) (lf 139104396091597) (lf 15033720928)))) (node (node (node (node (lf 1204357) (lf 16107503728) (lf 1204357) (lf 1204357)) (lf 11879702673) (lf 132506252353681) (lf 110621361578709332567638062)) (node (node (lf 95667176464518) (lf 14362173526) (lf 95667176464518) (lf 95667176464518)) (lf 103916399665309) (lf 8255152219) (lf 16443416757)) (node (lf 1286173) (lf 1630279) (lf 1013431976446263456) (lf 3350935)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 132506789404841) (lf 3252619))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 417811) (lf 14698569875) (lf 1974385)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 53332555702301) (lf 8523833435)) (node (lf 34087008157710) (lf 118210990497927) (lf 486445941139210276) (lf 3309863)) (node (lf 1433763) (lf 5436465223) (lf 8855486620552901755048) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 9002857884217955877012) (lf 52232641470535) (lf 1085497268139327664)) (node (node (lf 3556941829) (lf 16913358972) (lf 3556941829) (lf 3556941829)) (lf 581699) (lf 69825498701903) (lf 563017030879117372)) (node (lf 319523) (lf 360328107062231048) (lf 61029808136231) (lf 3350935)) (node (lf 15906218149) (lf 16040845519) (lf 62129722662957) (lf 15771861020))) (node (node (node (lf 110512261177481) (lf 136352864600136) (lf 110512261177481) (lf 110512261177481)) (lf 12550824091) (lf 119311441764553) (lf 2023603)) (node (lf 10134634630) (lf 97926090784102505085681668) (lf 140202699579599) (lf 140204578824415)) (node (lf 125906229436549) (lf 8560262142083443769480) (lf 66527500755045) (lf 3178833)) (node (lf 11879702671) (lf 62128917192721) (lf 139104127590573) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 1728595) (lf 132507192058031)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12685058205) (lf 16846119067) (lf 16712130775)) (node (lf 88521223397525) (lf 56630687899719) (lf 123709555343520) (lf 3293449)) (node (lf 11879653513) (lf 7315529805) (lf 136905372803301) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 837768498751226002) (lf 51132995510293) (lf 508967238281003056)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (lf 8523341871) (lf 68725718556701) (lf 16980599003)) (node (lf 6509830173) (lf 127008023044231) (lf 130307497435301) (lf 3244331)) (node (lf 1925307) (lf 7449731143) (lf 1925227) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 507942) (lf 6308945990) (lf 811091)) (node (node (lf 46732801122309) (lf 138554572243056) (lf 46732801122309) (lf 46732801122309)) (lf 1630403) (lf 6376087639) (lf 139105000128700)) (node (lf 1466531) (lf 119310502125765) (lf 495453140528185382) (lf 3342661)) (node (lf 1433647) (lf 1712209) (lf 68726792429645) (lf 139648446742556))) (node (node (node (lf 9887797121271134789636) (lf 123159530176596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33539064504349) (lf 136903762043081) (lf 1859795)) (node (lf 262164) (lf 125907840344261) (lf 1843297) (lf 1148555360443547838)) (node (lf 1368103) (lf 876621) (lf 66527500755017) (lf 3342685)) (node (lf 16040452263) (lf 132505178595529) (lf 8855504637150434525356) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686377) (lf 6107619411) (lf 140203773452495)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16980091037) (lf 53332555816989) (lf 1144050661371723990)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 8634112179769926238370) (lf 3277077)) (node (lf 385069) (lf 14027432133) (lf 136904835899561) (lf 13087408144))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 32988906012708) (lf 50583239688212) (lf 132507192107185)) (node (node (lf 1946329107) (lf 136354877866086) (lf 1946329107) (lf 1946329107)) (lf 1564861) (lf 105181121517887267174711324) (lf 9372081034554964132026)) (node (lf 2214830097) (lf 8486466157489704943750) (lf 9003056068993060733092) (lf 3178801)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 1007723) (lf 13087506460))) (node (node (node (lf 4899020807) (lf 116561655005256) (lf 4899020807) (lf 4899020807)) (lf 2039977) (lf 135804653068439) (lf 2023669)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 46734412161093) (lf 8523604055) (lf 2089087)) (node (lf 55528894275589) (lf 128107668906181) (lf 9076870068535266394310) (lf 3293511)) (node (lf 4228243495) (lf 62127843434513) (lf 110016824868412175078228012) (lf 1597603))) (node (node (node (lf 112711552868493) (lf 15772319828) (lf 112711552868493) (lf 112711552868493)) (lf 68723570810925) (lf 136904298930377) (lf 16980582645)) (node (lf 1269787) (lf 125908377247941) (lf 53332622934096) (lf 3162371)) (node (lf 127005338443943) (lf 1679555) (lf 66528037642313) (lf 3244397)) (node (lf 8781505959783715618958) (lf 132505178579145) (lf 69826572574823) (lf 13423149128))))) (node (node (node (node (node (lf 548883) (lf 15436415078) (lf 548883) (lf 548883)) (lf 1369155862660497452) (lf 132506252353737) (lf 69826438291535)) (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 12685107381) (lf 1794139) (lf 16980549813)) (node (lf 119859250954395) (lf 8412634141899923931268) (lf 123710025113761) (lf 3260675)) (node (lf 11342766245) (lf 1925327) (lf 128108608659625) (lf 3285391))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 3959857203) (lf 14295916691) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 1564735) (lf 68725987057749) (lf 8523849851)) (node (lf 846764701413179532) (lf 127007486189767) (lf 486445941139456068) (lf 3162407)) (node (lf 1417379) (lf 15906480269) (lf 136904835670185) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 12685058213) (lf 1098995421161226388) (lf 1085498367919587504)) (node (node (lf 1946329093) (lf 16643981419) (lf 1946329093) (lf 1946329093)) (lf 104466222547104) (lf 53332690001999) (lf 68727664902236)) (node (lf 15100813469) (lf 44535120437257) (lf 57731273252903) (lf 3244349)) (node (lf 15906250925) (lf 14966972615) (lf 1941613) (lf 125354795368476))) (node (node (node (lf 110512261111943) (lf 13422649416) (lf 110512261111943) (lf 110512261111943)) (lf 12819341499) (lf 9076798002144061472918) (lf 2056439)) (node (lf 810733704834072708) (lf 55531042086981) (lf 140202833862871) (lf 69827176415294)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 9076870067985174806694) (lf 3260747)) (node (lf 4058562945784431820814) (lf 62128917192777) (lf 139104396091565) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 16644374648) (lf 1335429) (lf 1335429)) (lf 16174686383) (lf 8855446076609906966728) (lf 110621361574202983892762670)) (node (node (lf 113261375774854) (lf 15772336214) (lf 113261375774854) (lf 113261375774854)) (lf 139100906021045) (lf 6376087635) (lf 9298276040562678857908)) (node (lf 51131384569883) (lf 47834058006599) (lf 123709958062240) (lf 3178761)) (node (lf 15637749927) (lf 1679437) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 1744981) (lf 62129856946257)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 516143) (lf 68725987057693) (lf 8523833403)) (node (lf 51679194202126) (lf 127007083520135) (lf 130307766132933) (lf 3326247)) (node (lf 1532079) (lf 6376005711) (lf 9150634525732254580904) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (lf 4161159206) (lf 51682885648454) (lf 1007715)) (node (node (lf 5704425477) (lf 17046683755) (lf 5704425477) (lf 5704425477)) (lf 680003) (lf 6510338127) (lf 68726725247036)) (node (lf 417827) (lf 468414498119122952) (lf 495453140528414790) (lf 3178821)) (node (lf 15906349229) (lf 14966972559) (lf 68727060930637) (lf 131951865233436))) (node (node (node (lf 756683911430455428) (lf 138551887888456) (lf 756683911430455428) (lf 756683911430455428)) (lf 16845856923) (lf 136903762043093) (lf 2056419)) (node (lf 14362534034) (lf 97926681079912863791333380) (lf 1008928926708973774) (lf 140203773386943)) (node (lf 6641602578041397330052) (lf 8560262142083443753096) (lf 57731273498697) (lf 3277139)) (node (lf 16040468655) (lf 101553901283135817486237712) (lf 130307497500845) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 5839167571) (lf 140203907735759)) (node (node (lf 2951695242168969052168) (lf 139652339056726) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16980091061) (lf 1126021967331868826) (lf 17114783975)) (node (lf 86322065875085) (lf 47833655336967) (lf 1859683) (lf 3326217)) (node (lf 15637815465) (lf 6241755205) (lf 132506789388489) (lf 11275468816))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 50583239802948) (lf 508967238012370992)) (node (node (lf 12013756563) (lf 15435915366) (lf 12013756563) (lf 12013756563)) (lf 17114325179) (lf 68725718491165) (lf 16980598971)) (node (lf 270353) (lf 7896134315035445444742) (lf 9003074085041039229124) (lf 3260715)) (node (lf 1053944579064430754) (lf 5302181903) (lf 893035) (lf 11275567132))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 122610110881991) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 139654083887216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1728707) (lf 8523604059) (lf 139105000063164)) (node (lf 1859747) (lf 119311039013063) (lf 131407277777095) (lf 3162439)) (node (lf 3288719399) (lf 53331750412361) (lf 68726792429613) (lf 1376419))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 68723570860085) (lf 123709622493385) (lf 1859763)) (node (lf 163848) (lf 125908377215173) (lf 53332690051153) (lf 1148555359906676926)) (node (lf 6912598055) (lf 876623) (lf 66528037642341) (lf 3318163)) (node (lf 12819226767) (lf 132506252353743) (lf 9298240007368015970476) (lf 12080971828)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 132503030800529) (lf 5839151123) (lf 140203773452463)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996946589) (lf 68725718605909) (lf 2039929)) (node (lf 720662262378037388) (lf 98530627489893313900199942) (lf 1876069) (lf 3178789)) (node (lf 876589) (lf 15906513101) (lf 128108474212521) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 32988906012692) (lf 1098997070630109380) (lf 132507057856721)) (node (node (lf 3556941843) (lf 138553901154406) (lf 3556941843) (lf 3556941843)) (lf 1564849) (lf 1826911) (lf 2072701)) (node (lf 6509830173) (lf 1646665) (lf 9003074083391570215076) (lf 3211569)) (node (lf 7315267629) (lf 14027448519) (lf 1941739) (lf 109961632350236))) (node (node (node (lf 4899020805) (lf 117661166649416) (lf 4899020805) (lf 4899020805)) (lf 16644473000) (lf 9076798002144061571270) (lf 2056437)) (node (lf 99516339626117) (lf 55530505183301) (lf 8523604047) (lf 69827243532351)) (node (lf 10773132750418740527108) (lf 119310502109321) (lf 9076870068535266394278) (lf 3342663)) (node (lf 3154436111) (lf 53331750395977) (lf 139104396091621) (lf 13423108168))) (node (node (node (lf 95118293049477) (lf 131955623329876) (lf 95118293049477) (lf 95118293049477)) (lf 68723570810909) (lf 1117015867454570708) (lf 16712114405)) (node (lf 120407060603027) (lf 117111747289221) (lf 53332622934048) (lf 3187075)) (node (lf 127004935774343) (lf 1794253) (lf 13282160193960349040712) (lf 3309933)) (node (lf 1450033) (lf 114912724066449) (lf 62129856897103) (lf 14228455508))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1376363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702697) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 12685107357) (lf 6376104027) (lf 16443547861)) (node (lf 981886983818403986) (lf 8412670170696942895236) (lf 123709622460577) (lf 3293443)) (node (lf 92919941079177) (lf 1794243) (lf 136905372803303) (lf 3309935))) (node (node (node (lf 4630683653) (lf 131953475846196) (lf 4630683653) (lf 4630683653)) (lf 3557187603) (lf 14698602707) (lf 9372026984762365821102)) (node (node (lf 369322658980069395) (lf 126459138850916) (lf 369322658980069395) (lf 369322658980069395)) (lf 516155) (lf 53332555767837) (lf 8389615707)) (node (lf 4228128795) (lf 113812943986823) (lf 486445941139456036) (lf 3211559)) (node (lf 1532077) (lf 1062963875027648652) (lf 9150666052579048063176) (lf 9664552976))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 12148056213) (lf 1098997070629994644) (lf 1085498367919390896)) (node (node (lf 3557007381) (lf 16644923512) (lf 3557007381) (lf 3557007381)) (lf 1597507) (lf 69825498701911) (lf 68727664902204)) (node (lf 15100813457) (lf 57729796874249) (lf 61029808365607) (lf 3277117)) (node (lf 12684992677) (lf 16040714439) (lf 68727060930661) (lf 126454307012636))) (node (node (node (lf 92918464454789) (lf 15772221512) (lf 92918464454789) (lf 92918464454789)) (lf 12685107355) (lf 9076798001593970114710) (lf 2023651)) (node (lf 954848892909928580) (lf 46734412128261) (lf 140202833862863) (lf 69826371108926)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 1908841) (lf 3293515)) (node (lf 11879702695) (lf 53331750363153) (lf 132507057627309) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 132503030849681) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 139100906021021) (lf 16846151899) (lf 17114800375)) (node (lf 51131384602653) (lf 56630151028807) (lf 123709957996704) (lf 3211529)) (node (lf 11879653541) (lf 5436448837) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 51132995625029) (lf 62129722695761)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 8523341871) (lf 68725718556749) (lf 114248139091603012690067514)) (node (lf 1318945) (lf 127008023109831) (lf 130307766132901) (lf 3162411)) (node (lf 1925295) (lf 7449747535) (lf 9150666052579047833768) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 507954) (lf 6308946002) (lf 1007699)) (node (node (lf 5704687637) (lf 17047576702) (lf 5704687637) (lf 5704687637)) (lf 811075) (lf 8523620447) (lf 139105000128748)) (node (lf 1351843) (lf 468418346611163144) (lf 495453140528414758) (lf 3227973)) (node (lf 15906218125) (lf 16040714383) (lf 68727060930605) (lf 136349911810076))) (node (node (node (lf 900799099506311300) (lf 139651399532616) (lf 900799099506311300) (lf 900799099506311300)) (lf 9224227824150620029082) (lf 123709622509769) (lf 2056403)) (node (lf 14362534022) (lf 97926681115943859833552900) (lf 1144037465621479630) (lf 1148555360443678942)) (node (lf 8412490009117514285188) (lf 647245) (lf 66528037642343) (lf 3178845)) (node (lf 12819226791) (lf 101553901350691461298487312) (lf 139104127393965) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 16174686381) (lf 6107603027) (lf 140203907735727)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992669) (lf 53332555817045) (lf 17114783959)) (node (lf 103914386186389) (lf 56629748359175) (lf 6913040483) (lf 3244301)) (node (lf 15637749897) (lf 7315497029) (lf 132506789388457) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 33538661834789) (lf 50583239802900) (lf 508966138500743216)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 105180088500219139439820828) (lf 17114816731)) (node (lf 794657) (lf 8486430125394151096454) (lf 9003074085041039229092) (lf 3309867)) (node (lf 1417261) (lf 7449862223) (lf 909419) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 2039989) (lf 119311441649815) (lf 679987)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 1859779) (lf 69825364418639) (lf 1139548161054703804)) (node (lf 1351717) (lf 128107668906183) (lf 128108608413863) (lf 3211591)) (node (lf 4228259887) (lf 62127843434569) (lf 110016382146554406048989228) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 68723570860061) (lf 136904298930389) (lf 1728691)) (node (lf 262152) (lf 117111478853765) (lf 53332690051105) (lf 1148553160883421374)) (node (lf 6912532487) (lf 12175328519692063703106) (lf 62129454227529) (lf 3211625)) (node (lf 16040583343) (lf 123709085573265) (lf 9298226494919463764140) (lf 1376323)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 16174686353) (lf 102157552558725185994768402) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100905971885) (lf 51133398294557) (lf 16712016089)) (node (lf 846764701413228692) (lf 98531217785703672605851654) (lf 59930162520101) (lf 3227941)) (node (lf 876591) (lf 14027432077) (lf 136905372803273) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 29140413874196) (lf 972894631594852500) (lf 132507057660081)) (node (node (lf 5704425491) (lf 139653412798566) (lf 5704425491) (lf 5704425491)) (lf 1564833) (lf 53332690034775) (lf 68727732019293)) (node (lf 6509830161) (lf 40136939708425) (lf 9003074085041038983332) (lf 3309873)) (node (lf 4094009381) (lf 14966989007) (lf 1958123) (lf 116558702215196))) (node (node (node (lf 4899086345) (lf 123158724870216) (lf 4899086345) (lf 4899086345)) (lf 4228358203) (lf 8191327264458147414166) (lf 2007267)) (node (lf 117108525670533) (lf 55531042054213) (lf 123710025195735) (lf 69826438225983)) (node (lf 10773348923200854310916) (lf 119311039013001) (lf 8781695141208057757862) (lf 3162443)) (node (lf 7449468967) (lf 62127843418185) (lf 132507057823949) (lf 14228414548))) (node (node (node (lf 112711552966797) (lf 136353669906516) (lf 112711552966797) (lf 112711552966797)) (lf 68723570745373) (lf 1117012018962530504) (lf 16712114389)) (node (lf 120409073885339) (lf 125907840311429) (lf 53332622835744) (lf 3195139)) (node (lf 127005338427527) (lf 1925325) (lf 132506789404901) (lf 3342701)) (node (lf 62125695688721) (lf 132506252353741) (lf 62129856897071) (lf 14362673238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1132357c5bb0d5d 0x131422648dd8626 0x33c07948df8632 0x238e35286e491c3) (w 0x105422748e58562 0x1b14327843491cf 0xad415b81b491d3 0x23b632786e491d7)) (q (w 0x202477c59106cd 0x1a2c18448f18746 0x197436a48f38d12 0x132422946d58db2) (w 0x88c067823c8db3 0x1a5c275845c91eb 0x154432a825091ef 0x23ee26788e491f3))) (q (q (w 0x14fa47ec3a30245 0x57a29cc5390cbe 0x1c37d86fd0e3a 0x23fe2fd86e28a7f) (w 0x2406334866f0ddd 0x11042ee80370609 0x1a0c35986cf087a 0x99c08449038846)) (q (w 0x3da482c11d024a 0x1944127490780be 0x113a485c6e51213 0x198421f490d8cae) (w 0x19bc220443f888e 0x93a223c6830d9e 0x1ac4367490f8446 0x105421b49118d06)))) (q (q (q (w 0x245635286c89227 0x105448bc4db089d 0x117c33484649233 0x1196271832308bf) (w 0x246e07182f70885 0x207a48ec0c70479 0x247e413882b0bba 0x1532490c6650d9d)) (q (w 0x1ac436949238a2e 0x249e3c78760924b 0x2492494c4050a11 0x1a82495c2950d0a) (w 0x19fc350492d8cf6 0x24c62b78634925f 0x1582499c6530a51 0xca423149358652))) (q (q (w 0x24e635286e0926f 0x113449dc64f0dc1 0x24fe178843c927b 0x1b8a4a0c4150871) (w 0x1ac436849438d4a 0x59445581b4928b 0x117a0b0c14f02c2 0x252627289478656)) (q (w 0x6d24a5c56b112d 0x88c11f494d8422 0x7840ee824c929f 0x2546178843e83c3) (w 0x1b524a9c5c50dad 0x1a0c43f49558bba 0x1a0c40c49578cf6 0x1dd43b349598d0a))))) (q (q (q (q (w 0x256e0d083770e6e 0xee61da83b91279 0x1b4a49ec32b0035 0xa54369495d8d06) (w 0x1c2c39c495f8d0a 0x198423147398342 0x258e210844092c3 0x1b4a4b2c6550a51)) (q (w 0x6d24b3c2a10d0a 0x17ec37349698d6a 0x25b6341844092d7 0x25be1b4839b06d5) (w 0x21463f788510035 0x10fa4b8c5e30da9 0x24f24b9c2f101b2 0x137c4a3493d85a6))) (q (q (w 0x25d63598494928f 0x6824bbc6570871 0x1a0c49247378e6e 0x10ac07e849492f3) (w 0x10ae476844e81fb 0x23b6256827d0d91 0x9f44bdc2230479 0x25fe2e386cc92fb)) (q (w 0x13fa4c0c2f50a75 0x249c3c0498387ca 0xd22493c60906ee 0x88c126498585b2) (w 0x262635886ee930f 0x17d24c5c78b0e01 0x263629a853b0396 0x263e146829f0369)))) (q (q (q (w 0xddc003898b0ec5 0x2646111823a9317 0x149a4c9c78b0ec5 0xb7c21a49958c9a) (w 0x266616c8434932f 0x14da4cdc5e90a69 0x1ad433c499d8bd2 0x1954126499f8462)) (q (w 0x268603c8098849b 0xa3e14782a30369 0x1c220f8c1f10119 0x194c29242a38e16) (w 0x14d2385c4350e13 0x1a9436249a385b2 0x269e3598678934b 0x6024d4c13709f9))) (q (q (w 0x5444d5c1ef04b6 0xb7c21d49ad80aa 0x26c612d87fe935f 0x13b24d9c2710589) (w 0x197435b86a108aa 0x1a441e289ad0de2 0x13b62ac855709e6 0xe2a4d6c3e50a01)) (q (w 0x192432283bd0bce 0x26ac37b49b585a6 0x1540a8869109da 0x71432144ed8ab2) (w 0x197435049ab8c92 0x115637b86f108aa 0x1a824dbc22304a1 0x6024dcc67f08da)))))) (q (q (q (q (q (w 0x6d20c4c1e70312 0x131c22949bb8d72 0x26fe408830b137b 0x48a4e0c5cf0d8d) (w 0x96c3fe49c38172 0x271e1f584fe938b 0x1a4e4c0c90f6d 0x14d2380c7030e02)) (q (w 0x96c40847038cfa 0x10da276c4ed1397 0xb124e6c23f0cae 0x13b24e7c1ef03ce) (w 0xe742fb44ed91f6 0x1b124e8c6450c92 0x105422849d38b8e 0x205c16f881e93ab))) (q (q (w 0x27661cb86c493af 0x253a4edc17b0369 0x86405049dd819e 0x278612d87fa93bf) (w 0x19e24f1c25b0fe9 0xd22118c6b90462 0x1ccc0d049e587ca 0x10dc32786c48e67)) (q (w 0x27a632886c493cf 0x3e24f5c64d0a49 0x1d8c1bb49ed825e 0xa1614281b48ec7) (w 0xa2e14e828b0369 0x10d414ec64f0d91 0x27c6067843a93df 0x27ce16f85770691)))) (q (q (q (w 0x3e24fac6710495 0x17b429b49f780ae 0x27e612d880e8bdb 0x8fa4cfc429133d) (w 0x26b43fd49fb92ee 0x27fe067823e93fb 0x8ca4e4c0cf1391 0x1dc0e840b5816a)) (q (w 0x280e09b88e09403 0x28161f283eb0f39 0x1fd2503c05f0f29 0x282612d82571406) (w 0x1b92505c5eb0a6d 0x1bec0034a0d8ca2 0xac412946fb8dfa 0x283e25384368dfb))) (q (q (w 0x13f2508c4a709f9 0x33c4894a13827a 0x274a50bc4a5142b 0x170c4dd4a198d4a) (w 0x286e18589d49377 0x1bc250ec0b901e5 0x5440c44a1f8d62 0x288615282528313)) (q (w 0x1ffa511c4790669 0x19ec350846d137e 0x6040f787fd143e 0x1540a8869104b6) (w 0x26fe50485590aae 0x2896228865704a1 0x3e2513c3010a75 0xc2c5124a298196))))) (q (q (q (q (w 0x13b44404a2b82e6 0x272516c9bf1412 0x19443644a2f80ee 0x224a519c23d1463) (w 0x9f411e4a358db2 0x28e61118a37818e 0x1ed251dc0bd01e5 0xc0421f48ed91da)) (q (w 0x28fe05c8444947b 0x29063ff84c71021 0xc2c19784ed1469 0x26e451144ed937e) (w 0x13b433f82d30d42 0x1a4402a8557145a 0x25c1cf840c89db 0x34411e49bf813e))) (q (q (w 0x10842304a2384fa 0x173c13d86c6945b 0xa161488284946b 0xcd4148c47b1001) (w 0x1bdc32e83c50d42 0x6040f784550de2 0x96c02a82d302a2 0x13b42ac85570d22)) (q (w 0xe8429b44559396 0x12cc48944ed8a76 0x19241ce86448aaf 0xc4c26d84528ab3) (w 0x2916329854c9487 0x3242ab4a4788a2 0x29261f4834e8aaf 0x10da525c5fb0dc1)))) (q (q (q (w 0x18740da4a4d8966 0x2946271845c949f 0x294e21384df08b9 0x1bca52ac1450249) (w 0x232c1424a5789ca 0xa5c0da4a59852a 0x145c2a74a5b850e 0x297e1e3862694bb)) (q (w 0x2986302860712b5 0x2392531c6530aa1 0x51c2874a6589b6 0x29a6326854c94cf) (w 0x1442535c3f90a25 0x1432536c3f509c6 0x171c3634a6f89be 0x29ce2e3852a94e3))) (q (q (w 0x29d60b9830b0ac1 0x114a531ca6308a1 0x11a45164a778626 0x29e62ee86d0945b) (w 0x158253dc4db11c5 0x19b43784a7d8092 0x187453fc6950aca 0x2a0e1f483509503)) (q (w 0x144a542c6990ac9 0x10143244a87873a 0xa8c0034a898b2a 0x2a2e34a855c8547) (w 0x117a546c4df08bd 0xcb41b54a8f89ca 0x2a4e2fd86329523 0x28254ac3e90c6d))))))) (q (q (q (q (q (q (w 0x145c2a84a978816 0x2a6e4dd86f09533 0x3b6077801101d9 0x3be14c82890369) (w 0x156a54ec0d11499 0x185c4dd4a9f8a32 0x1bca550c6f70de6 0x1944351824f054a)) (q (w 0xddc4c9874e9547 0x19b429e499385da 0x199437b4aa58d9e 0x7240b746f58dea) (w 0xcc47846f78062 0x13602681f091e3 0x8ca0f8c14f0ded 0x170c35d423382a6))) (q (q (w 0x18a62df86288d77 0xcea311c5bf0c45 0x16fc312433b85a6 0xcde16983368c4b) (w 0xcd228dc2d70a35 0xb44184433585a6 0x1bde16888f28613 0xc12181c2d10605)) (q (w 0xb44183430585a2 0x11962378464860f 0x60a0c0c1510301 0xb4c19c418382a2) (w 0x189e2df86268673 0x17d22f9c5bd0be5 0x16f42f845f58b7a 0x17de2de85f68be3)))) (q (q (q (w 0x5b20b7c14f02dd 0x53c0b8416d829e 0x23ce34989b882e3 0x297a05ac26b0169) (w 0x16d42ed426b8b7e 0x17662da85d88bb7 0x5e22ebc5b50bad 0xb3420f41798296)) (q (w 0xbbe16482ee883f 0xc72176c2c905d9 0xb2c190431d8596 0xc7e165831e8643) (w 0x182a0aec14902b9 0xb24175460b8b6e 0x18362db860c85d7 0x57a304c5b70c11))) (q (q (w 0x11bc4a4415f8292 0x2676340899c9293 0x282a4c0c6871301 0x1a1c51349b98d02) (w 0x289e3408aa49417 0x240a4dac1a91369 0x135c1dc4903870e 0x297e2db8a608773)) (q (w 0x1a0a4c1490a7d 0x1bfc003453f8e0e 0x1e38280068dff 0x682382c72f0341) (w 0x1cd40d047078e62 0x1cbe3af83768343 0xdda398c76106ed 0x1d9c1bb47358eca))))) (q (q (q (q (w 0xdde3b483768ebf 0x1aba20fc76d083d 0x1e3439246af8f22 0x1d563c687548e4b) (w 0x1cba382c78d0e09 0x1e3c37f472f8f1a 0x1c1e3c787068dff 0x1c42398c78f0e61)) (q (w 0x1e2c38c47118f16 0x1c7e3c5871e8e33 0x1d3a394c78b0e51 0x1e2c3ac474f8f16) (w 0x1e3c280068eb3 0x1cd20d0c7850341 0x1dd438947358f0a 0x1d463ba87508e27))) (q (q (w 0x14fa3adc7750eb5 0x1dd43af453f8eea 0x1c8e3a587228ebf 0x1c52396c74b0e59) (w 0x1d2c3a047158e96 0xe061c0801a8e83 0x6a16ac2d50035 0x212400d42d185a2)) (q (w 0xb1e163801a8e97 0x6a169c2d30035 0xdec00d42d785ae 0xe1e1c3801a86f7) (w 0x6a3b0c7f90035 0x20c400d47659082 0x1da641a801a8ecf 0x6a3b6c8550035)))) (q (q (q (w 0x213400d477590b2 0x1e2e41c801a8f0b 0x6a3c6c8450035 0x205400d478f907a) (w 0x1e6e3cd801a8f23 0xe2a00dc7bb0035 0x1f6c1c540198032 0x3e007838a8f77)) (q (w 0x1eea00ac0150715 0x55428d438b8fd6 0x2d60a980b48a37 0xb1a3a5c7e90e95) (w 0x55416b42c78fb2 0x1d863ea876085af 0x1d9a3b2c7e50ec9 0x1f7c3b447678fba))) (q (q (w 0x1db63f8876c8ed3 0x1e123bac7f30ee9 0x1f843c547858fda 0x1e363f3878c8f17) (w 0x1e423c7c7e30f1d 0x1e4c3cd47918fae 0x6e3d9801a8f27 0xb523cdc37d1205)) (q (w 0x18543ddc015001e 0x14f23edc4251202 0x205636687f98b8a 0x1eea418c9650475) (w 0x16f42f187db09ce 0x110422384250846 0xbdc16a47bb8d06 0x1a0c220843f084a)))))) (q (q (q (q (q (w 0x5400c88508fb7 0x5241ac8c7001e 0x1b4a41cc4e109ce 0x21062f9883d839a) (w 0x110421f83a10cde 0x243a422c4470d06 0x168c1b548498562 0xc4c410484d880a)) (q (w 0x183c3224855902e 0xc5438048598b16 0x240e2278453083a 0x259641385fb1041) (w 0x29864138575103d 0x2a9643785791165 0x2a9e2ba857b10c1 0x2aa643a857910b5))) (q (q (w 0x2aae2b585751171 0x1422420c8410d9d 0x2abe2738aad87ea 0x2ac640b8579103d) (w 0x93a54ac57b1529 0x19343624ab38442 0x105c4c54ab58a4e 0x32421d498b8832)) (q (w 0x2ae61f28350956f 0x8f255dc4a7156d 0x7144b4497792ee 0x1bca4b4c6d50da6) (w 0x82c0da4abd8d62 0xf841bb4abf842a 0x19bc2314ac187b2 0x2b1626184fc9587)))) (q (q (q (w 0x18ca563c2b11215 0x1eb2564c5b50b6e 0x2b2e3f788c7157e 0x2b363af877d0bb5) (w 0x1b5a567c3970875 0x8ac12749f593ea 0x2b4e05c843895a3 0x10d256ac12f01e5)) (q (w 0x1a5c55e4ad7892e 0x2b6e014843a95b3 0x3ca56ec4971589 0x13a441a4adf817e) (w 0x2b8e32b824e95c3 0x1c6a572c6b50da5 0xe8c041471b800e 0x2b9e235845c8107))) (q (q (w 0x1b9e15884cf0dcd 0x14fa574c32311ed 0x17ec2a64aeb8176 0x543ba4aed8a2e) (w 0x18c2577c8cf001e 0x1dc04b4af18b8a 0x2bd61f0850095e7 0x196257bc2ab0dc9)) (q (w 0x171c2924af9885e 0xb3c41f885315f7 0x12942804afd8592 0x1d0e3a1828095ff) (w 0x2c062e384a51569 0xb12581c72f0e85 0xcc1824b05854a 0x4942228b078746))))) (q (q (q (q (w 0x1b12584c68b01c2 0x11ac2204b0b8b76 0x1962587c0e1161b 0x1aa43644b118452) (w 0x2c5634b86f89627 0x1b8a48dc68b1235 0x10d258bc1d703b2 0x176258cc2cd0592)) (q (w 0x2c6e2da872f0ef2 0xfb43b5c72f0ed5 0x1a64194845c87db 0xbac1518752963b) (w 0x118258fc2c9004e 0xdda590c42108d6 0x7541294b238e82 0x16d45854b2583ae))) (q (q (w 0x174c172870a9617 0x1c6e38d80d4964f 0x1532594c5170a4d 0x2cb61d88b2b876e) (w 0x1922597c38f05d5 0x145c2924b318c1e 0xe541cc852a9667 0x2fc05d84ba966b)) (q (w 0x1d8c39a87010ee2 0x2c362108b0c966f 0x19c612586710da5 0x1b8259cc685052a) (w 0x233259dc5bb0b6e 0x149259ec8c91256 0x10cc58f4b3f8caa 0x2d0e1cc85249683)))) (q (q (q (w 0x1bd2338c6850ce1 0xca42ad4b458c1e 0x2d262108444968f 0x1b1a5a5c40906cd) (w 0x2c3a5a6c5d50376 0x1962587c68b0842 0x1b1a28fc6bf0a3e 0xf541a746bf93d6)) (q (w 0x2d4601c82d0969f 0x2d325a9c3e706a1 0x1d925a6c5d5132a 0x2d560078019002a) (w 0x24da5abc38f0869 0x29625acc42108d6 0x2d4252cc2950fe2 0xe4c3854b51829e))) (q (q (w 0x16e42924b5b871e 0x1ab43714b5d8b6a 0x2d8630a898896bf 0xa7c5b1c5e51289) (w 0x641694b658d0a 0xe3c1c988e896cf 0x1d7c3be85d696d3 0x1bc25b6c1c316d7)) (q (w 0x543c54b6f91d6 0x2dc64468019001e 0xfec5b9c2f106c9 0x118c2748045106a) (w 0x108434b8ae908ba 0x105c21a4b758656 0x2de64758aa096ef 0x85c10688eb1535)))))))) (q (q (q (q (q (q (q (w 0x2dee171834c9537 0x2a6c2c4860f0ab1 0x108458e4b7d8c1e 0xca41b54b1d88d6) (w 0x1b425c0c58916ff 0x17943684b838d6a 0x13f25c2c1b5131e 0x545a84b87899e)) (q (w 0x2e2e00783049713 0x2e3626584c10ebd 0x2bba56bc41715ad 0x1102577c8cf0032) (w 0x3ca5c7c42108da 0x129427e4b918192 0x2e561f185009727 0x6d25cbc4ad09f9))) (q (q (w 0x23aa5ccc217041a 0x171c3854b6596ca 0x38c00d4b9b894a 0xcac5b34b9d81c2) (w 0x543c24b678646 0x14025cfc8c30032 0x36c1694ba19582 0x2e96210891a9747)) (q (w 0xda25d3c6a70d89 0x2e725d4c96f0612 0x269c1c54b9d81b6 0x2eae16b82d302a6) (w 0x15842ad81f30301 0x146e2e0851a975b 0x2ebe1b5802f06c5 0x110a5d8c30906c5)))) (q (q (q (w 0x7dc3124bb381b6 0x2ede56c8989176b 0x23fa5dcc04506c9 0x10a416a4bbb8d4a) (w 0x2efe03c8124977b 0x24425e0c6170de1 0x19dc1254bc38bc6 0x1a3c35041f183e2)) (q (w 0x2d4e02f8b528cef 0x3da5e2c72302b9 0x3245264bc780b6 0x2cae1878b2a9793) (w 0x2f2e16e85d30a49 0xc125e6c71f02b9 0x16c1904bcf8742 0xc3c1a44bd18692))) (q (q (w 0x2f465e8835097a7 0xc72596cb2d09fd 0x1d443be431d8082 0x9c2ebc5d705da) (w 0x1b223a8c4370386 0x15c0cc477d8d4e 0x60e0c1819897ab 0x14fc5ebc17704a1)) (q (w 0xeac2a64bd98e6e 0x2cb65968bdb875e 0xb2c1648349105d 0x2f7e26684fe97bb) (w 0x10ea5f0c4e908b9 0x15725f1c2e9019a 0x1a3c36d855b08aa 0x2f961e3833688ab))))) (q (q (q (q (w 0x2c408445558aaa 0x2fa61f284fa97cf 0x2fae09f83e709fd 0x14425f6c64f11b9) (w 0x17ec49c4bef87e2 0x2fce2ee86ce97e3 0x2a6e34a860f1535 0x14e25fac2df0699)) (q (w 0x11c53e4bf78b8a 0x2fe62ef864a94fb 0x202a5fdc5c50a49 0x13f25fec8030aea) (w 0xfac2804bff8992 0x17f4187854c9803 0x3016471880e9807 0x301e3fd85731009))) (q (q (w 0xbb637d874d05d9 0x2014604c56f1015 0x303626789829817 0x303e2f081690a6d) (w 0x13fa608c57b1015 0x146429b4c138992 0x305e2108462982b 0x306607180db0ec1)) (q (w 0x306e2e283d30c8d 0x1e5255bc2df156d 0xa6c4924c1d8282 0x30860fe8632983f) (w 0x1d8a611c6010dc1 0xee41dd49039206 0xeee300830d0773 0x80a612c71f0ec5)))) (q (q (q (w 0x108421e4b239646 0x30a62678810984f 0x30ae23a82f50879 0x2a0a616c46912c5) (w 0x10143254a8380be 0x30c63848438985f 0x30ce28b85690a4d 0x30d624c84bf09f9)) (q (w 0x138c61bc3f10a11 0x11bc20285109873 0x121c24684369877 0x30fe02f8798987b) (w 0xb2c1e9840b0696 0x30fc07b4c418592 0xb341658450987f 0x20fc2ba8afc9887))) (q (q (w 0xb340678438988b 0x9543fb4c478592 0x311c625c8131893 0x313e28c8678989b) (w 0x1102628c0eb08c1 0x19fc629c43d006e 0x315e12d87f698ab 0x2c6262cc0b101d5)) (q (w 0x31c0794c5b894a 0x20da62fc13d18bb 0x88c32c4c619886 0x319616782cd18c7) (w 0x271a633c6170de9 0x15ac2a649c78272 0x1bbc2fc860f1086 0x212c32c86a510ae)))))) (q (q (q (q (q (w 0xb3c16682cb188a 0x3ca634c83f0d7a 0x11a46304c6b8262 0x31be237850898db) (w 0xbdc21f4c71880a 0x196c2204c7381be 0x15ec4f24c7588c2 0x1ee24f2c2c90596)) (q (w 0x9c414d823d018e 0x2a8a63bc8530da6 0x31e635288570d2e 0x20bc2358451106d) (w 0x31ee16682cb13ca 0x15e42924c7d8882 0xb242e285dd107e 0x15d42924c7f859e))) (q (q (w 0x143a640c2cf0592 0x10144174c838816 0x20cc6238812990b 0x3202643c6830d0a) (w 0x311c4194c898b8e 0x3236192855a9917 0x1bba647c6950c36 0x2c42648c6950c1e)) (q (w 0x2c4616782cd04c6 0x1bd2649c699168d 0x325e30a8c9589ce 0x326600c800f058d) (w 0x5b264dc69908c5 0xa6c36a4c9d8396 0x24de34c8936993f 0x1112650c29b0da5)))) (q (q (q (w 0xbd42214ca38a66 0x2eb2653c82f194b 0x4f40794ca98b06 0x11ac62c89369957) (w 0x15e42b5882f1086 0x1a0c3684cad8842 0x9c413e8853195f 0x311c41980c712f6)) (q (w 0xb3411186590d46 0xb2416785250b8a 0x26a441d4cb1907e 0x215c63c84bd09ca) (w 0x32bc42986a50a3e 0x17143518c43106e 0x20fc16485250a52 0x147e16682cf0cb2))) (q (q (w 0x215c30b869716dd 0x214c57e86a51096 0x147c14d829714b6 0x19643518cb10f72) (w 0x311c41b8833195a 0xb3442387d91886 0x31244098223059e 0x2ebc5d84afd907e)) (q (w 0x101423785e316df 0xa643684bb1985e 0x32c634086b1195b 0x32c2659c2a5049d) (w 0x1a8c32c4cb18bd6 0x57a65ac2cf059a 0x37c163471f8e3e 0x1a8c63b4cb78156))))) (q (q (q (q (w 0xb3c16686bd0cb2 0x311c41986870446 0x86c0a0809e9973 0x15c1e987f70f32) (w 0x3dc27f80850122 0x31e425e8137025a 0x31ec4f28ca6810b 0x1a1c21080851096)) (q (w 0x20ec2728c788123 0x196435288570122 0x3ec16782cd196e 0x1ee2048cc43106e) (w 0x32e44298091146e 0x88c57e8c471066 0x2472048cc491026 0x3104642412d8446))) (q (q (w 0x24462b884e95fb 0x31061fb85108123 0x3216349846d08c1 0x1a82653c59f0ced) (w 0x32e62c68cb78d22 0x32ee33d84770881 0x1bca65ec5f90a99 0x1a82136c26d04d2)) (q (w 0x32da65fc6910b0e 0x5142874cc18b02 0x117402984609987 0x3316248810880a7) (w 0x14a663c3a10be5 0x3326349842108da 0x332e02b821d0331 0x117c1df84270029)))) (q (q (q (w 0x11cc1b5896f08c6 0x11e02380510d26 0x25be34984710d41 0x118a666c5dd0a6d) (w 0x29f45d44ccf80a2 0x1a8432f867f0cfa 0x1a44004858d065a 0x334612285369753)) (q (w 0x10fc334852d0d41 0x178c1824447888e 0x2ed43794cd38bba 0xbd429a4bb58dde) (w 0x335e10e864899ab 0x215a652c6871949 0x1a0c49f4cd9899e 0x3376210846b19b7))) (q (q (w 0x41e35a8493020d 0xdb266fc4910205 0xf4c27d4ce187e6 0x214c1b58ce38d82) (w 0x45c28f86d30ace 0x88c05c80e5047a 0x10f417a8c650d46 0x310c41b842108d6)) (q (w 0xcac0328b0d1026 0x312462188370fee 0x28208bc0110012 0x4540898c7719c6) (w 0x204c05c80e5047a 0x1e4482451f8d46 0x40c00a8ce38282 0x31e442b849109d6))))))) (q (q (q (q (q (q (w 0x211c28f8c770d4a 0x204c11180090022 0x1e6410d80630d46 0x20bc4f28beb1096) (w 0x310c41b87f7022e 0x45e624881318ca 0x124441b80850205 0x31a46328c431096)) (q (w 0x20fc42982231912 0x1a2c34386831026 0x21607d865b0cba 0x1a5c60f826d0201) (w 0x319463c885319b2 0x312c25e8011010a 0x44042811718c2 0x45e6268832810b))) (q (q (w 0x315c4278091010a 0x1ad42498108810b 0x1a045f9426d8022 0x204c3418c8a8927) (w 0xa6c13689670da6 0x99c64386d284db 0x9b400881070202 0x19943378052820f)) (q (w 0x41e083809084db 0x212a28fca870da9 0xf4c57e8bdd0af6 0xffc2854799905e) (w 0x14341fc8838950f 0x3246354afd8a26 0x3224494884a97bb 0x14c32d8c2b107e)))) (q (q (q (w 0x20cc076842119be 0x41c429801117ba 0x213c04880851076 0x3182494c7b918ae) (w 0x444948103128e 0x24a604880851076 0x215c4a3c4bd11c9 0x20dc195894908be)) (q (w 0x212442b49499886 0x2c3c57e881318c3 0x30ea57ec145108e 0x2bf408b4c6989ca) (w 0x214c494894901da 0x244042883b020e 0x12443cc850a81db 0x41c0a38c3e820f))) (q (q (w 0x20bc3dc81030262 0x5143cc85128207 0x20ec00880ed0206 0x315c4278091010a) (w 0x3b663681168123 0x216042883b0122 0x10fa048c21b0c95 0x1094220410385ea)) (q (w 0x1e6600a8c98820f 0x1e62494c5dd1705 0x73c2fa4799908e 0x2bf62128ca49293) (w 0x25d25c1c5190a75 0x1a0453c497589be 0x30fe3418c1e94f3 0x318641b84e518c1))))) (q (q (q (q (w 0xb2c28684bd089a 0x312440980ed059a 0x1adc24a4c6d828a 0xf0437a4c7789c2) (w 0x108c2204c89877e 0x8f464480b90f32 0x7341ce827111d6 0x1f643418911124a)) (q (w 0x28dc4294c8b908e 0x2472645c2231916 0x1a0c369891d84e2 0x322c42b86a510a6) (w 0x322e63286a30446 0x322c2848c4318c1 0x31b43dc811701da 0x1b5a076cc491026))) (q (q (w 0x88c4bd8271196a 0x318633786ce9893 0xe6c1ce8c6d887a 0x109c0294c8b8d06) (w 0x2eb402385609933 0x11e2c683290d26 0x2e1a65ac0790141 0xfcc3244cd9827a)) (q (w 0x20bc30c856719bf 0x1e645cc81b50a4a 0x17142f285e318fe 0x1b5441f86b30d6a) (w 0x211c3ec89550da6 0x20cc34182cf0592 0x31fe62b884f189a 0x3396409812d0f71)))) (q (q (q (w 0x31fc13882950536 0x306c27f4c7f90a6 0x12f435181370d8e 0xadc30b8b790de2) (w 0x211c3ec81a3041a 0x339260dc8570d2e 0x9c460d828514b6 0x310c41b88470fb2)) (q (w 0x306e63f80ed1076 0x1b2427e84bd18f1 0x310c41b84ad027a 0x9ba63cc0ed1076) (w 0x26ec0da88eb0cc6 0x48c47e807f1692 0x4dc3cc80f30172 0x211c3ec84e909d6))) (q (q (w 0x215c076883b010a 0x2a8c6328c4a91fb 0x20cc63c87b911fa 0x20dc42b8697189a) (w 0x31e660d8c7f1886 0x35414087190e89 0x4dc0798aa318ca 0x1ee447e8b79036e)) (q (w 0x1400088470fb2 0x215c34b8c4d1066 0x2c4460d8c43106e 0x6076883b18f2) (w 0x463c827d1895 0xe94091400198fe 0x3cc3dc86470172 0x13fc3cc84ad07a6)))))) (q (q (q (q (q (w 0x13a4275812f09fa 0x185c5bc82c5097a 0x40d1820d056e 0x1f6442b86971836) (w 0x310c41b8085108e 0x23ec63f80ed1076 0x6076883b18fe 0x1a1c002c2f5184d)) (q (w 0x20cc41b8c7b010b 0x27944178c5b1886 0x3b441d80011096 0x1206acc57109e) (w 0x310c41b811718f6 0x214c64389e5105e 0x20ec000884b01aa 0x1662b884f01da))) (q (q (w 0x204c5878cab0f71 0x2e421c8c491066 0x17144f2882f059a 0x321c62188371902) (w 0xb24076883b188a 0x1441f80011096 0x31f206acc57109e 0x321c62188370842)) (q (w 0x44258005188a 0x315c42780ed1076 0xa844fa411781aa 0x311c55d88130f72) (w 0x171406a81171066 0x55c6228c871902 0xb3c076883b0a52 0x442585750592)))) (q (q (q (w 0x315c4278005107e 0x160ab85388003 0x117206ac6190c89 0x109c23040ed866e) (w 0x14ec64e8534822f 0x2fca167c6610ce6 0x182a38cc6810d62 0x1a0c21e474583be)) (q (w 0x1ee60998b968f33 0x2d8241fc4e50ddd 0x7240b648fd89ce 0x2c3e2b9854c93eb) (w 0xc22588c2a10495 0x2d861b18baf0742 0x1da25cbc90d04a1 0x21ec00a800f0032))) (q (q (w 0x11841998bbc97e7 0x47260dc69908be 0x7b43134c2780f2 0x2536103894c83db) (w 0xa3c30982090c89 0x1a542ad4c458daa 0xe6424383769893 0x2d6634c8b589897)) (q (w 0x313630786950ac5 0x315e15482af12b5 0x5b2497c477125d 0x1c0c0e38c5b8072) (w 0x2554367866d0a6e 0xe541a447038bba 0x31962e683df0d8a 0xa8a601c5711805))))) (q (q (q (q (w 0x27ba63cc0c301a6 0x109c4ba4c7b894a 0xfc41fc801492eb 0x15cc2bd88b898fb) (w 0x3206486824e98ff 0x1b3c0e682650369 0x3c5cf42658da6 0x90c1194b9f9186)) (q (w 0x4c462e4243815a 0x1a5c2138be0990f 0x327613d86c897c3 0x1cca672c13909fd) (w 0x704366471f8e3e 0x7e41e7862499cf 0x9ec673823a99d3 0x944020845099cf))) (q (q (w 0x2e962358ba499d7 0x113a676c4bd089d 0x5a44dc493b9276 0x10842358ca499df) (w 0x5340a58250994b 0x53634a8a1e8297 0x14645a34cf18c1e 0x33ce1cb8348968f)) (q (w 0x119a67ac4bd0de9 0x1b8267bc6f90cde 0x244a67cc6a5098e 0x1a543794cfb894a) (w 0x33fe30789d099fb 0x18c2680c13b01f1 0xbd42224d038bf2 0x4dc5ff4d058d0e)))) (q (q (q (w 0x337e30a8cde9a0f 0x342633f84790ced 0x1152653c479194d 0x11ec35044558c1e) (w 0xe940e785f29a17 0x1b5409286811a1b 0x34462518af49a1f 0x9c4689c0b90481)) (q (w 0x345e33784449a2b 0x144a68cc61701dd 0x11d42894d1b877e 0x13fa68fc4051a3b) (w 0x1152690c4bd07a6 0xffc32544558b0e 0x102c2884d238bc6 0x349e14d89709a4b))) (q (q (w 0x49421f8687160d 0x1d543a64b078882 0x34a634384408eab 0x2522695c4bd1305) (w 0x19fc5c74949874a 0x32162108c84971f 0x2a62042c46b0109 0x15ac52e4a998ad6)) (q (w 0x30ae3438c2a94bb 0x312a494c6811251 0x11d43ed4c4b8b6a 0x2bb62b48aec8fb7) (w 0x30e2594c56b1651 0x16d45664d2d88de 0x2df634a8b7c959b 0x2eda5bac46b16e9))))))))) (q (q (q (q (q (q (q (q (w 0x15d457d4bb78d2e 0x1c0e33e870295f7 0x2d325c2c6851709 0x135c1dd4b4d8372) (w 0x31162c58c448777 0x157e2af86670ac5 0x2c9a2b1c37f16f9 0xe445ad4b27895e)) (q (w 0x1c0e2c9870296b7 0xeea5b4c4af16d1 0x1ac3d643bb87ae 0x1944284b7d901a) (w 0x128c1bb4d2f901a 0x3145754497892e 0x19bc6514aeb8296 0x328e36986d50ce2))) (q (q (w 0x2e22698c0e10542 0x192430c8b898032 0xc140c8818f06b2 0xe41d0816f0be6) (w 0x72c2208445036a 0x19bc35a86b3029e 0x259c33886d50b86 0x5be34180e10542)) (q (w 0x343636a8d0d0249 0xbb2699c15b047d 0x2c08442ed8296 0xe8436a4d358246) (w 0x34e620e84509a6f 0x97c5ec4d3b8626 0x52c128824f02ea 0x143c202847e9a7b)))) (q (q (q (w 0x9342a74d3f8a1a 0xc120ebc1d903ae 0xc4c2a6424d8a62 0x2d526a0c5170a63) (w 0xa7c36a4b559156 0x11d4284429f8bca 0x194c21b4d43880a 0x12fc20d844e9a8b)) (q (w 0xbac3a6872f1a8f 0x11d40a285129a93 0xc4c2284d4b880a 0xb742e485249a9b) (w 0x38c5d142dd8ca6 0x11141a9844081c7 0x109c23340e381c6 0x127421a43538d2e))) (q (q (w 0x52c15182ed06ee 0x12bc4ec84349747 0x35460ef860c9a9f 0x354e26784c91129) (w 0x2a9c456857910d1 0x30ce2e38c32954f 0x136c215c2b10855 0x26564ca8a709aab)) (q (w 0x1a542b285bf149d 0x219c55f879c949f 0x21a23cec3e507d6 0xd426abc3eb07ce) (w 0x240c02e80f5004e 0x35660a58453061a 0x14a429281c10bb1 0x643c94d5b8ca6))))) (q (q (q (q (w 0x35763d48015001e 0x262a68dcd1b0a19 0x173421b843b05c2 0x119a6afc14b0d86) (w 0x143a6b0c69709ca 0x77c31a4d6387fe 0x193c61141d583aa 0x359623487989847)) (q (w 0x359e1f884e70a1d 0x18c431a81bd1599 0x107e246841e959b 0x1236028805508bd) (w 0x35a6022804908bd 0x35ae34c832914a5 0x113a6b6c4db1275 0x24243714d6f89a6))) (q (q (w 0x35ce3ae831e9ae3 0x3cc01f80cd0546 0x35d60a58adf01ee 0x1bfc06682e70871) (w 0x10418f87570e62 0x35d4094825315a2 0x105447384d308a2 0x135c4ad42e78296)) (q (w 0x11126bac14b09a2 0x13f26bbc65f0ce6 0x24b26bcc4ff0722 0x52c52f492d8d26) (w 0x1bee0a586fa94bf 0x1bfa003c14b000d 0x52c4c546ff8296 0xa8e0a582a29317)))) (q (q (q (w 0x14fa380c14b0e01 0x52c39b453f8296 0x1ce60a587388e6f 0x1c12399c14b0e65) (w 0x52c38347058296 0x6860a581a08e0f 0x2d024adc14b12b5 0x52c59b4b418296)) (q (w 0x1c6e0a5871a966f 0x2f6258fc14b163d 0x52c4814bd98296 0x315e0a58c569207) (w 0x1c7a63cc14b18f1 0x1cac0bc414b8296 0x1cd43b8471f8a7e 0x2d1e2c18b469af7))) (q (q (w 0x57a6bec53f0e6d 0x1bec3864d7f8e3a 0xf9431a470d80c2 0x3c00a878e9b03) (w 0x190a6c1c89d0032 0xdda6c2c5e307f6 0xc341a44d878546 0x5041624d8987aa)) (q (w 0x94432a854e9b17 0x346668c8a1e9b1b 0x1efa6c7c13111c1 0x4926c8c0cf018e) (w 0x276a6c9c1cf039a 0x1dbc25b49db82a2 0xcdc22f4d958e5e 0x940a44c1b9836)))))) (q (q (q (q (q (w 0xb120a4c23b047a 0x261a6cbc1cd038a 0x315c4ad894303be 0x9ec13a84af093a) (w 0x1b841d686309b33 0x8e42954d9b8c02 0x5f419985609b3b 0x12fc3b14d9f8d32)) (q (w 0x3445194da1898a 0xb6c6c34da38966 0x10fc01583649b4b 0x163c4044da785ee) (w 0x36ae10d88089b53 0x8644044dad9186 0x170c34086d09b5f 0x5cc2b24db18b7a))) (q (q (w 0x36d62bd8dac9b67 0x16f4343858319a9 0x87c4614cd58b82 0x170c6574db78f52) (w 0xa944874caf8b7a 0x36ee02483349b73 0x15726dec0b9129d 0x1542ad4dbf8afe)) (q (w 0x37062e085bf0aba 0x15940c5c18b1011 0x37162c888089b87 0x371e3b18759063d) (w 0x16f42e186850da1 0x36b62b78dac9b93 0x14d26e5c13501f1 0x17042de82f50d0e)))) (q (q (q (w 0x373e6d787a89b9b 0x3d26e8c13501ed 0x10840764dd3819e 0x256a6eac6931992) (w 0x33c4a04dd78b9e 0x11bc16c887b111a 0x232c1b58367195e 0x32be57685c70616)) (q (w 0x23d40678d990875 0x36c416c887b1196 0x32bc45585391302 0xfac1f4889d10ce) (w 0x2a4c49883d307b6 0x17042de85b30bf6 0x152c31943db908e 0x2d542e38b9708a6))) (q (q (w 0x1b4429b888d1196 0x1bd432d8697097a 0x36b41ed88cf0de2 0x64c12d8825118e) (w 0x6540c782550582 0x16f42df85c303fa 0x8646ae82bd0b82 0x230c1bf8389070a)) (q (w 0x1f2a0c9c8090436 0x37221edc23d018e 0x1b460d788cb14b2 0x219c657c59d1b99) (w 0x36b64738a7710f6 0x3ca6d8c27512f5 0x51c2894dc9826a 0x64c6d488b69b9b))))) (q (q (q (q (w 0x15746e081889b53 0x1a442e085bf1b52 0x1bc20c4c193116e 0x35544464da98d2a) (w 0x233c2e08c931b83 0xaf40c988b71b52 0x157a6ecc5c30b7e 0x8643d44ddb8616)) (q (w 0x36d41a7880900be 0x1bf26dac189118e 0x233c2af8ddd82e6 0xaf40c988b71b52) (w 0x373a6efc5c30b7e 0x190c6f0c8c307d2 0x16fc2de8db507a6 0x37646ef830b10ce))) (q (q (w 0x196c160824a9bb3 0xabc38f466b8cd6 0x211c48780bd0196 0x20242c888669bbf) (w 0x22dc6ef80f500be 0x19ac00e824c9bbf 0x377c412871b088a 0x3d407b80b90276)) (q (w 0x64c423837f00be 0x2e5c02086690cb6 0x11d4433844f083a 0x373c22988e710f6) (w 0x64c45b8da9119e 0x136c2e185bf057a 0x233c2e08ddd0aca 0xaf40c988b71b52)))) (q (q (q (w 0x9366ec85c30b7e 0x9345b886991b85 0x16fc0c988b70b82 0xdfc1c283891bb2) (w 0x19ae1518d72849b 0x159434c8dc50901 0x22dc2e0824d0316 0x6246ec85bf0326)) (q (w 0x1e741f38db68313 0x93643381b30fd6 0x219c6da8dab1bc1 0x62418583570f3b) (w 0xca46e041899bb2 0x36a4467830b0f3a 0x16fc15e8193116e 0x37742b243578b86))) (q (q (w 0x1e762e085bf0d32 0x35ce0c98dc5116d 0x11241c4838509e1 0x3dc02f8d5c9b57) (w 0xe141bf812f028e 0x36ac2884d5d8712 0x36bc2084d5d9aba 0xe141bf8d5d0c82)) (q (w 0xaf40c988b71b52 0x35cc43385c30b7e 0x19043ce8b708c83 0x22dc6d488cf06ae) (w 0x170c2df82bd0326 0xdfc1c283891bb2 0x9346da41898312 0x1594185832910ce))))))) (q (q (q (q (q (q (w 0x22dc2e085bf0d32 0x1b3c46543578326 0x93427d8d590952 0x211c2de85b310ce) (w 0x233c263844f0836 0xaf40c988b71b52 0x196c6e285c30b7e 0x131c229830b0aca)) (q (w 0x360c0c58357111a 0x36a446785c10312 0x16fc15e8193116e 0xdfc1c283890b86) (w 0x156a0c4cdd90ace 0x22340c5c55d1456 0x64e2df85c11926 0x93629b8c5b0a69))) (q (q (w 0xb4a15ec6dd0cb1 0x1b3a01bc0370156 0x2ae2de85c30d06 0x6bc45581610a6d) (w 0x5862e085bd0366 0x35920d7cae308a1 0x108462943578842 0x33c4bb43898d06)) (q (w 0x1b7611c843a8c83 0x16fc2e184e50df1 0x22ac34481608f3b 0x28ae012815c82c3) (w 0x35660df81c30a4d 0x16fc2e18697107d 0x35763438536907f 0x1b12531c31b14c5)))) (q (q (q (w 0x20226b2c6a7093a 0x1546674d738b2e 0x1e2639c8788999f 0x256a426c4751099) (w 0x96c4044dab8bfe 0x36d635286c69b5f 0x36de06782df1281 0x256a6a4c0291a91)) (q (w 0x18da6e0c5cb0b92 0x33c5194dc387be 0x373e02783369b8b 0x6242de88591011) (w 0x9c414d83da9bb3 0x377616f843887b7 0xf6c36a4ddf819e 0xd3c189888c9bc3))) (q (q (w 0x1ea4207805f107e 0x219c1e9838506fe 0xa9467a84fe9bc7 0x102c44e824f026e) (w 0x95441282231bc6 0xf4c32285670b46 0x6242de85bf0c8e 0x33d64048dd9116e)) (q (w 0x16fc322858b1011 0x37660c485bd1186 0x2f626f0c5bd1bc1 0x37960658de3817a) (w 0x88c6f088fb1195 0x33d44678255104a 0x37864618809113a 0x1b826f3c2551011))))) (q (q (q (q (w 0x152c32c8007083e 0x3d412886a5017a 0xb8c43d83571196 0xc5c423851705be) (w 0x88c189888d05b2 0xb8c6b988aa85c7 0xd3c1a88de7104a 0x19142b38cf5119e)) (q (w 0x1ea402f88b707a6 0x191c20288670816 0xb8e0c485bd0b7e 0x8f23d4c03502d9) (w 0xb8c6f04cf584e2 0x8ea171c8c31bb2 0x181437048c3844a 0xb7c4bb4d738996))) (q (q (w 0x12745bb4dd9819e 0x13442264de185be 0xfba6f4c3130836 0x1a0c58643ef8ed6) (w 0x2c3659b80f28ed7 0x1b5a6f5cb331155 0x16f42e186850542 0x1e726f6c7cb104a)) (q (w 0x121c362479d8d2e 0x4dc5c94def8d4e 0x13fc24c8ac09be3 0x1a2c33c4df389fa) (w 0x93c4878221104a 0x37c443d8df58842 0x37de34b85c10b86 0x37e635482750d8d)))) (q (q (q (w 0x232c05588e710f5 0x37f615888ce9bf7 0x9c436a4dff907e 0x21ec0678a0d047a) (w 0x1b4405588cf104a 0x37ec4468dff107e 0x37fe465889d0b7a 0x1c6a700c1bb12b5)) (q (w 0xb744334e03803e 0x16142c887311156 0x5e42af87270ace 0x16fc5258c23116e) (w 0x202417188470b66 0x34f2611c64f02e6 0x149c31981bb0052 0x22ac2e38a7115f6))) (q (q (w 0x22dc2b78dad0a96 0x107461188cf149e 0xc2c32786530836 0x24340b981db0082) (w 0x6a45cb8453089e 0x17042d981b30fd6 0xb8c6ff8809108e 0x34f66408daf118e)) (q (w 0x1274702c5cf18ad 0x16cc48a86c7095e 0xdda703c6a5108e 0x1b1439c84170b9a) (w 0x33c6cc827b086e 0x16cc7038255104a 0x1a941718809108e 0x37fa6ccc2a9055e)))))) (q (q (q (q (q (w 0xa943ce88cf11ca 0x1e7669e888d113a 0x37d20c9c5910325 0x233a6fac5c10b86) (w 0x2274471883f907e 0x1e7469e888d1bfe 0x15bc64988b68f3b 0x231c2e085bf0ace)) (q (w 0x6f43184c939b5e 0x35242924d3d8c6a 0x211c2d98b290a2e 0x1bc26a4cdaf118e) (w 0x37f42df85c30d2e 0x37ee1528dfb111a 0x37ec368890f1049 0x1b142548d489bf7))) (q (q (w 0x36b418c88ab0b8e 0x233c52788b714ee 0x104327841b1846 0x113c0b981db0616) (w 0x32044738b9708a6 0x17040d987eb0352 0xb8c3ce8dfb1012 0x315c13889c08353)) (q (w 0x4bc24c84a9058a 0x219c1f2898309f6 0x22dc30086990326 0x16cc3528bf10dc2) (w 0x37ec4048189108e 0x223415282e30f3a 0x37ac45b41b38352 0x173c0c98085165e)))) (q (q (q (w 0x256c433801f0e9e 0x3dc24c83d90ec6 0x13fc6bc898301e6 0x4dc15682a709fa) (w 0x233c34b8df110f6 0x202442385b30366 0x2234171879d1bf6 0x37dc46741b38352)) (q (w 0x6a444681b311c6 0x22320d4cdfb0f3a 0x3354649887b11ce 0x15ec45b88ab10ce) (w 0x36bc463856f0aea 0x37b20d4c1a905c6 0x18c20d9c0cf0192 0x1c023cec3910732))) (q (q (w 0x2ac43d47eb862a 0x27066dc82c48157 0x1b44412822307b6 0x3cc4658189025e) (w 0x232c05588cb0366 0x62625185008157 0x6ce01f803d1449 0x11fa1edc4c90351)) (q (w 0x1b46287850d080e 0x1c9a465cde71049 0xe443184a4f8e0e 0x315a597c5cd0d8a) (w 0x134436f8b2f146a 0x211c2d986a509ae 0x243c17180ab0352 0xa9437a88ce908f))))) (q (q (q (q (w 0x2234465890f108e 0x211e0d484bd0b7e 0x22da465c3b10691 0x308e5dd8df50d32) (w 0x57a465c3ad1195 0x1c742e386c315b6 0xabc6cc87051b36 0x2ac35282e30b66)) (q (w 0x293e527817895b7 0x9ec13a8adb049d 0x2ac47a89dd019e 0x2e46944adb8446) (w 0x2ac538823d1156 0x2b6c4124d2985c6 0x32bc2084adb9bce 0x171c10188ab011e))) (q (q (w 0x1c1431886350e76 0xe141bf82af0dbe 0x6a4404862b0b66 0x308c1e982e30156) (w 0x9f43e581450a16 0x28d41118d2904ea 0x2b6c43d84690842 0x2ac0d484bd0d4a)) (q (w 0x2094423889d05c6 0x2274423883f1bce 0x2ac26781a88157 0x2ae1ed80aa86ff) (w 0x2ac44686970ddd 0x16fc2e1837f119e 0x268a055c1a9097a 0x33c0c989410cb6)))) (q (q (q (w 0x324c66a888d10f6 0x22ac0b08867104a 0x15bc2ba857b116e 0x17042de80ab0ace) (w 0x36bc46382e31012 0x58620a8d4e8157 0x28f20c9c6ad11fd 0x5cc12941a981be)) (q (w 0xdfe205864685c7 0x17ec525864d0a9d 0xf6e2548b94870b 0x298a2d9c1e30c69) (w 0x78c2a745bd82ee 0xf4c1b245bf83b6 0x170e0e186368b83 0x6623e5c2df1265))) (q (q (w 0x34c380480982e2 0x20fe0ab894e904b 0x211e1db83ad0c69 0xa8c433c31b08a1) (w 0xb945a1843490f7 0x122e2458658911b 0x113444ec3b31271 0x1dc425c48ab89ae)) (q (w 0x101423e44b98e6a 0x1df223ec36906ce 0x35bc1bb477d893a 0xddc6f0831e916f) (w 0xb9a463c2a30eba 0x1ac44b348cf862a 0x10dc27b80f291ff 0x4d40304933882a)))))))) (q (q (q (q (q (q (q (w 0xba40d983770e2a 0x3d461e839505be 0xec421b843901e6 0x1c56473841508a2) (w 0x145c43d888d116d 0x11441d888070fee 0x3432446c8e7082a 0x20024a0c1451a7e)) (q (w 0x11244a089a38992 0x233c4634a3d897a 0x203c20a84510762 0x33405f888d147a) (w 0x1c5405c80c90f6a 0x147447387f7100e 0x203c593869d085a 0x3243da8293147a))) (q (q (w 0x201c47387150172 0x10b434e851d0fee 0x151e2a38658911b 0x18da463c6311181) (w 0x165423e4a3d8376 0x8c19f899288fb 0x30f422880f50762 0x10dc21c839511ce)) (q (w 0x201c3fb833f882a 0x2d5c2804a63911a 0x146434a8ca895b7 0xc6c26888051022) (w 0x1fec17689930076 0xc2c40188070fee 0x125c56d4b278762 0xa8c45b4adb86ee)))) (q (q (q (w 0x201c3fb8b27062a 0x11441d880bf019a 0x298c44688e7082a 0xa8c43d88ce916f) (w 0x22dc21a848706ee 0x2fc06688070fee 0x239c20a84510762 0x269440748b794c6)) (q (w 0x199434a89671022 0x201428c8583175a 0x233e185803b0636 0x93c593c6511a9d) (w 0xa025abc4150252 0x1b3431b86a90376 0x15c23e880b02c2 0x23fc4078b5701ee))) (q (q (w 0x14fc3a484db1022 0xe3c1cb87fb119e 0x1a7416c843305b6 0x1fdc11a8449085a) (w 0x114418580bf019a 0x223440188e7082a 0x22dc53180c90f6a 0x11fc20380808503)) (q (w 0x364c286850f02d6 0x4944078c9f1672 0xe341408435095e 0x1a744008145116e) (w 0x200c20a8449085a 0x239c25e80b9111a 0x298c06487b50526 0x902140c8e70992))))) (q (q (q (q (w 0x6843a3447d8d86 0xa6c4a041a18506 0x101c00780808507 0x17a4359847f07e2) (w 0x143c092850d039e 0x327c14d86810da6 0x1c52040c0ab028a 0x1fd406788070fee)) (q (w 0x201c3fb833f0502 0xa0614087f5019e 0x1d1e2c4840506c5 0x192a3a4c3f9173d) (w 0x361a446c5dd0b2a 0x196245bc2e1061a 0x22a2467c5bb0b72 0xecc31848ff96ba))) (q (q (w 0x1ab457b49418756 0x183c28c8c488d5b 0x12743b14a638afe 0x165429c4af7895e) (w 0x9d44614b578bba 0x2e5614d82c49187 0x209a59ecb3d1045 0x20b440f882b0e32)) (q (w 0x324e3598aee9847 0x27d2654c7010ef5 0x171461040318062 0x14643078dbe93eb) (w 0x19b429a4c218d2a 0x33563338534995f 0x5b2694c57f0a69 0x14646944d498bd6)))) (q (q (q (w 0x247c41386811a53 0x23aa48fc81f1042 0x2ac0da48eb8156 0x274605589d0836b) (w 0xa2a147c0ab051d 0x2ac4c6428b8156 0xa160558284931b 0x3ba52dc0ab14b5)) (q (w 0x2ac4c740ef8156 0x3e055800e931f 0x2afa4b4c0ab12d1 0x2ac00a4abf8156) (w 0x660558018802b 0x2e1241cc0ab1071 0x2ac5bc4b858156 0x2e2e0558b8a96f3))) (q (q (w 0x2d925ccc0ab1731 0x2ac54d4b658156 0x2d9e0558b669537 0x11a132c0ab04c9) (w 0x2ac4a640478156 0x31160558c44929b 0x2e2263ec0ab18f9 0x2ac67f4b898156)) (q (w 0x276e05589da99ff 0x1832055c0ab1a31 0x1836318863703b2 0x1fcc3f68c210fcd) (w 0x1e4268cc1510fca 0x1c143a14d4f801e 0x3666153895a8e87 0x1e326d6c0190ed9)))))) (q (q (q (q (q (w 0x36be0078019002a 0x2fc172887b06ed 0x2f8c21b84351632 0x1ac1b24b19882a) (w 0x36fe12a828097c7 0x310c4cb8b1905cd 0x162c62642e7882a 0x134c26c82e69633)) (q (w 0x3136185845085cf 0x378641680cf086d 0x31e4675c22319d5 0x1aa41cb8dd698f3) (w 0x296c36486cd03a6 0x546a74de784e2 0x10b469f4deb8032 0x34fe0a284bd0892))) (q (q (w 0x6540c78bf70c65 0x1df46f3418f83fa 0x17e40c7419584e2 0xbb20c7c6f5058a) (w 0x1040b084d3116e 0x63c15282531212 0xec469f8827032a 0x51421a845105b2)) (q (w 0x20ac40e881f0fae 0x33405f80cf1026 0x12f434e84c91392 0x36fc6f0828105ce) (w 0x178429b418f882a 0x63c489419582c6 0xb9e16c8814831f 0x165c0b185e10a71)))) (q (q (q (w 0x2056673895a89a7 0x10b440e82831391 0x112412a88b78172 0x147414084bd0d3a) (w 0x63c2648913019e 0x32414187d29227 0x272269fc42d0172 0x10b440f881d0102)) (q (w 0x10dc12a80cf0172 0x1a7420a84490992 0x244c140818f097a 0x3c00c8760831f) (w 0x262431c8d0c8503 0x1b4c36a865b0d02 0x31e2489c50f0d62 0x194411d4c79882a))) (q (q (w 0x2e0e2c28b829bc3 0x36b600780151b59 0x20aa6f3c54902f1 0x33c40e4ded819e) (w 0x37de18a84509beb 0x209a6fdc5170a51 0x17e437a4dfd819e 0x30be2d18c2e9bff)) (q (w 0x33407b81b3166d 0x3340d982a29c0f 0x382607980f715be 0x33438ac715067d) (w 0x2b4412980410e02 0x38264ea8e090252 0x2e0a705c51515f5 0xdda706c68902ca))))) (q (q (q (q (w 0x121c2578af71c12 0x38264ea83b1031e 0x13dc2518e071265 0x24ce4ea83b1090e) (w 0x4bc07981451391 0x204c7048933103a 0xe545694e07831e 0x42c14d84b91226)) (q (w 0x2b4c4e4871495a7 0x20ac499881d1c0e 0x10544ea83b11c12 0x204c0c78487097a) (w 0xfc0304ad39b7e 0x3d409a82df05d2 0x1c44079833f08a2 0x136420a843915ee))) (q (q (w 0x20ec56982351bea 0x6d2174c18f094a 0x12e2388c2090426 0x10e41ca848709b2) (w 0x321c41d8dbf882a 0x8d40c784c91bea 0x3822174c2e915a6 0x379c32c4e078002)) (q (w 0x31e437f86af0e4e 0xe5421c80d30186 0x94422882ad054e 0x381c26c890f0972) (w 0xba4279818f090e 0x4111841519d6 0x14840af40d395a6 0x1bec357871d0cb2)))) (q (q (q (w 0x43413c80a70546 0x8f421c802904e6 0x34c06884b3129e 0x2b4c67582230002) (w 0x34e0c78487082a 0x2e421680811a7d 0x229438a80c90fa6 0x12f434e84491266)) (q (w 0x381c46d8857031e 0xf1c37740d381a6 0x63e19d83c5021b 0x3c00c80150035) (w 0xba61ce836684f3 0xcee20285a30c91 0x1912069c0d311cd 0x19662c5860f0426))) (q (q (w 0x5e2140c0150501 0x2a43c846af83b6 0x272404088b69267 0x22de40e842d0172) (w 0x3692069c91901a5 0x33415142e185c2 0xb7c19f4ad3817e 0xa2c125433f8872)) (q (w 0x34fe30186e298f3 0x143a6d2c1c10475 0x180c3194de787ea 0x17743408cae9c0f) (w 0x1d8a704c4930b2e 0xfcc3144e0f8e52 0x384e0df815e9c23 0xa0a70ac3910691))))))) (q (q (q (q (q (q (w 0x95441140818102 0x385e06988070507 0x16e42dd841518c5 0x1572069ce1701a6) (w 0xb641b34e1784d6 0x386e26488a09c33 0x26e270ec0c90fa5 0x184c2ae49b982c6)) (q (w 0xfdc20088349c3f 0x388e30c86469c43 0x14da534c5fb14d1 0x6d2712c5dd0b2e) (w 0x27ac4e94e278bd6 0x38ae27885089c53 0x93a716c5f90ab9 0x2c5c7034b3f967e))) (q (q (w 0x38be0dc86329c0f 0x38c6262831908a5 0x153a719c4a5086d 0x17fe2ff8e3582ea) (w 0x1eda6ebc5cd1bad 0x77c3714e378536 0x38ee0ea871e9c73 0x236271ec4150869)) (q (w 0xf438f4e3f9232 0x390e02b80f69c83 0x239a722c1670605 0x96c4144e47897a) (w 0x2a22724c0d304aa 0x14e2725c6170412 0x20d2726c5df05e6 0x2742727c4e109ce)))) (q (q (q (w 0x394652d82970c2e 0x1e5a729c05f069d 0x395e07b8e5580be 0x387a72cc12f0286) (w 0x1ad470fc1b513b6 0x27ac5384e5b8cda 0x3d24f5c5c705be 0x17e42af4e5d80b6)) (q (w 0x39861898aec9cbf 0x1be2731c61b0669 0x246446d4ce999d2 0x196c333853a9ccb) (w 0x39a60b982509ccf 0x39ae257849d12b5 0x3002290c5210871 0xffc2894c01827e))) (q (q (w 0x39be52687ce9cdb 0x192a719ce331141 0x10043d64e7187f6 0x13840798835026a) (w 0x39ce289850d1a36 0x143c03c84e11069 0x2df410c84070142 0x359c07981350f5a)) (q (w 0x11242168e7308fe 0x33c20a8e6f019e 0x1f3a6b3c8d71c7e 0x10546b38145153a) (w 0x38cc72480d311ae 0x235c7248415019e 0x361a6b3c25b01a6 0x35f2719c31b0632))))) (q (q (q (q (w 0xc2c72f4e3f82ee 0x39be1e983489cbf 0x492739c28f1249 0x81c4b44e7584e2) (w 0xbcc65786ce9cef 0x26ca657c6810bd2 0x42c6df49b3854a 0x321c3e74dbf909e)) (q (w 0x33c35e8a151b7e 0x39e60df81a09b7f 0x39246b38dbf11cd 0x13244734d6781a6) (w 0xf7c25c4d679ace 0x53c71287ec8973 0x39f635a894c9cf7 0x12f473fcdb90de5))) (q (q (w 0x3a06358868f11ce 0x143a626cc4d0ab5 0x23aa741c3c5077a 0x3a163798cb19962) (w 0x3bc475861d0de1 0xa6414d87c70f66 0xf2c55e4e878d62 0x3ca744c6b10de2)) (q (w 0x2b4c24b4e8b826e 0x3a3e12b87f49d1b 0xb82685c58d1a15 0x3a0440842e18592) (w 0x96c747891904b6 0x3a3e1ec8b369d03 0x157a748c25b100d 0x17944754e938c22)))) (q (q (q (w 0x1edc4e48a0e9d2b 0x5b60e3816c941f 0x3a5e6788e951289 0x316c18182991a6d) (w 0x15fc29a85370072 0x316e28c86810bba 0x1a0429a8d490a75 0x33c474a86449a93)) (q (w 0x234274aca9b0c1e 0x14ea74cc8af0aee 0x158274dc2f902d6 0x34dc1814e9d80a2) (w 0x954406416b82d6 0x2e241f9864a9d3f 0x14d43598b9905e6 0x1a046664ea18a6e))) (q (q (w 0x24a43368ea0999b 0x3a862ee868114f2 0x532751ce951021 0x18742ae414d8c3a) (w 0x3a8e2b38ea29d4b 0x14dc29a829502d5 0x1a0428c85dd18b6 0x159c603880b1006)) (q (w 0xbe40b38b8282d7 0x202c750880285f3 0x36fa62dc7fb0faa 0x3a0446288e70992) (w 0x3a7e74f88289b7f 0x5326dfce811b7e 0x536077829911d6 0x3a82753c681115d)))))) (q (q (q (q (q (w 0x10144464ea18b2a 0x3c00a8766911b 0x39dc1624ea98032 0x3aae12a880a9cef) (w 0x3a8c756c56b1009 0x3a8e2b387d518b6 0x23d2582c12f1609 0x22da709c9dd1c26)) (q (w 0x318c41148b7819e 0x310c38a85bb0b72 0x22dc757c4150b77 0x3ac60678eae916f) (w 0x12f422484c9116d 0x2ff245bce8111ce 0x9542ba851d1d46 0x33f44024e8181a6))) (q (q (w 0x200c358856f1962 0x9542b3881118b6 0x316e25e80d31d02 0x316c67ec2550fa9) (w 0x36fc4738919116e 0xa6c4e48eae98b7 0x229a62dcc5b052a 0x20b2740c8ad0ade)) (q (w 0x2e62751c2551d62 0x9c447a49299252 0x5ac12a88b69d5f 0x36fc069857b0af2) (w 0x5ae2168c5b067a 0x324245bc3251d25 0x276c7524c5b9c8e 0x266a6dfc695036a)))) (q (q (q (w 0x178c325499b85e6 0x3a962f281b49d27 0x198432e80ff0929 0x32363088c8c9d63) (w 0xa0272fc1731cbd 0x15fc60a4eb38d66 0x342e3488d0a982b 0x1b3a713c6b51c4d)) (q (w 0x19b41264eb58bd2 0xe744204eb78d9e 0x1b4c71386d49d73 0x3ae43674e27851e) (w 0x35261818d489d73 0x20a6d5c5fd1b55 0x19ec49240838066 0x35ae2378d6a9d77))) (q (q (w 0x2d1a1a9c4e906a5 0x11a41c44b478d32 0x39362ca8e4c8713 0x330245bc589116d) (w 0xe545a04cc18cfa 0xb762bb82dc9683 0x3892698c6891a61 0x55473d4e258d02)) (q (w 0x3a6e3448e9a9cf7 0x3ad2646c5891919 0xb344c54eb58d02 0x262e20d8d6e859b) (w 0xbb2549c56f1525 0x11b46ea42ed8592 0x247e35e891e9adf 0x389a335c2cb0cd5))))) (q (q (q (q (w 0x1a2c0714dd58d02 0xb26164899281c7 0x375a4c9c2cb1b8d 0x16d46e04dc78b6a) (w 0xb2e1658e329b83 0x2ec26d5c5b71b55 0x5d40eb488d911a 0x2ec61548b5e83af)) (q (w 0x5ba5d1c2cd1745 0x1a0473d416f9a62 0x35062b68d409a63 0x39426d1c27d1b45) (w 0x16d46af4dd78536 0xa9425e8c809abf 0x389e3588cf11922 0x3a92297c52f0da9))) (q (q (w 0x38ce36986d50d6a 0x18643244e51851e 0x70c3194e7b87e6 0xfe41f8800e9d7b) (w 0x3b0606487b49d7f 0x3b0e07b805706cd 0x3082762c0c90f65 0x83c04f4ec783de)) (q (w 0x3b261fb850e841f 0x7a613281e90c91 0x138441c80191a9d 0x3ab4401483989ce) (w 0x1fec2bc88029a9f 0x304660887fa9d5b 0x146460a81c70499 0x1c444da8dbe9d97)))) (q (q (q (w 0x22cc2b588be9d9b 0x207c2b588209d9f 0x252e4a588989da3 0x18ac69885dd1889) (w 0x150e2a1844c988b 0x3b4e26281b30cd5 0x1a144c78ae50369 0x1f942b587e6931f)) (q (w 0x15e42b5886295cb 0x21842b988a69dab 0x183c5454ed59daa 0x2a2e0a881550fe6) (w 0x1b4a555caab1d01 0x1f92740c66d0cbe 0x208276bc7ed0aea 0x2e7a76cc8270ade))) (q (q (w 0x15bc4314edb89c2 0x11e43504edd90d2 0x89e113823e9dbf 0x1b3a770c6b31081) (w 0x10944b64ee38d66 0x4dc6094ee581b2 0x3b9e0a689249827 0x10fa774c6130c91)) (q (w 0x3bae1808a0b006a 0x82e162820b12d1 0x1a0c358883d1221 0x25a60a68978907b) (w 0x2602776c1e30e09 0x14f2777c5190b06 0x3bc634185e905f6 0x3bce0e081b90c6d)))))))))) (q (q (q (q (q (q (w 0x282e28c81671415 0x260a77ac39b0609 0x8c2944ef7826e 0x178c6308cda9df3) (w 0x17e46ed81ae98c3 0x1c7a171c2e31ae2 0x233c3834cdb883a 0x5e438f8727083a)) (q (w 0x840d981bf04be 0x94407a897b03b6 0x4111894f121e 0x2e5c72f893a9bb7) (w 0x32840724e5f937a 0x30ac21f866f084a 0x1e4277dc2f508ea 0x3b9c4164efd81b2))) (q (q (w 0x376c3eb89591aaa 0x214277fc54102d6 0xabc66d4f0181b2 0x46408b97089e) (w 0x397e2638e5e99b7 0x3c0e3ea8ee71021 0x3c16348858d1dbd 0x944783c04108a5)) (q (w 0x4c3888d229e13 0x111430883351716 0x1ad4359855d0ac2 0x1a0c332866d0cde) (w 0x5419a4f0b8b16 0x3c3e2bd86309e1b 0x15842ae83c71e19 0x1acc22289db05f6)))) (q (q (q (w 0x1a0c332866f0d6a 0x40a786c5850a32 0x17c1a8410388ea 0x3c4e209844e9e23) (w 0x3c363378c2b1e19 0x19bc785847512d9 0x25b421184f09e17 0x22de23a8d43116e)) (q (w 0x19bc3598b8b0889 0x50c6414f158d06 0x5400c82d09e2f 0x3c6618082fb0716) (w 0x2e2c00c82d50889 0x3c6e1c58015001e 0x1b4c68685eb1e19 0x3432786cc9f028a))) (q (q (w 0x11fc2ad8c8d0b06 0x2fcc68d83c50796 0x47c0928491074a 0x51464f80811d02) (w 0xd4208fc7bf0536 0x1d341774c8d81e2 0xe3e1c7834c8e9b 0x3c3278ec1371039)) (q (w 0x3c1c66d4f0d8536 0x5ec7854cdb972e 0xa6c7288c450da6 0x11dc6608844988b) (w 0x3c2e12d88009e0f 0x19ec23b8cbf1e0d 0x1f4c3d98ee69e0f 0x3c3412e4f1f8d06))))) (q (q (q (q (w 0x1a0c78f8c3f114a 0x31c6aa80b90892 0x1a5408f4f0d9dfe 0x1124786888310e6) (w 0x31c6aa80b902d6 0x40c422411f9dfe 0x1f0c3de8f0d88ea 0x3c8e07e80189e43)) (q (w 0x23f42f184e104f1 0x1ac434a89111922 0x972792c7d30f86 0x2e422487f3188a) (w 0x31c08f8f250d06 0x3c6a622cd551dfe 0x23f438c85e309c2 0x1ac434a89111922))) (q (q (w 0x47c34180b9188a 0x2292622c33d1dfe 0x5fc45b4f27987e 0x1fcc43787db1ca2) (w 0xe2c3ed48b78d06 0x178c27080151e36 0x244464888fd0e32 0x311445b86b10d2a)) (q (w 0x11243418f251e4e 0x47c77f80c70172 0x389c44148b79aaa 0x35540b5811f116e) (w 0x1e04625860c823f 0x1bfc151844f135a 0x2ae46c48df701e2 0x25b421f841305b2)))) (q (q (q (w 0xcf42bd83e50902 0x2f406580b90892 0xf644c9460d89e6 0x13fc6bc80f7007e) (w 0x4dc6a9898b0db2 0x235446685410892 0x236442b88d50c1a 0x47c77f8d550a82)) (q (w 0x31c3d989688c1b 0x113c7698450916f 0x3bfc61f88b6988b 0xfc747460d8c1a) (w 0x341c07b84ff1af2 0x4dc26486d91316 0x1834419887910fa 0x3bfc065816b0d7a))) (q (q (w 0xeac59b460d823e 0x13fc6bc803f116f 0x1b644c58d0701ee 0x233442b8d53026e) (w 0x36e46784e278892 0x355435e8e2719e3 0x183408f8eff0196 0x1af471388a4823f)) (q (w 0x47c78380cb1aaa 0x1f32306ceff0172 0x132409b87bd1306 0x3c1461f87c319e2) (w 0x31c05c8f070c1a 0x183608f867b1dfe 0x220c0b587df1dcd 0x19ec6aa816b0c1a)))))) (q (q (q (q (w 0x2564773411f823e 0x355441687d702d6 0x6342ad460d823e 0x636332866d0aca) (w 0x5220ec41d089d 0x10fa678c39b0782 0xc143cc4e278172 0x3b4e3408c149d1f)) (q (w 0x3a5a77fc4230879 0x8e40794e97829a 0x25143e285c51652 0x2516358827114f2) (w 0xa9c783c15917b1 0x145c640823b0b7e 0x2f438c87c50ad6 0x4dc4a280f30196))) (q (q (w 0x1a0c62f87c90992 0x251661f80010446 0x1f1a792c2ad149d 0x251661f8945190e) (w 0x3c9e3ea8d3115c9 0x3ca62e282d91665 0x1624795c3c50669 0x5440aa8a8b0aca)) (q (w 0x1ac46488e970026 0x3a5e36d86950c1e 0x3b2e2ee857f1d95 0x30fc62f89450f99) (w 0x114c18987fa928b 0x3a5c3f68ee69e5b 0x25163418449128a 0x11141acc3590c91)))) (q (w 0x3cc3fa80b90b46 0x185c3348a77102e 0x6d426481330156 0x1edc41088eb1732) (w 0xa5414c82890fae 0x11243418e97187e 0x797c683124a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(2,1062977070777794597),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,98967322140813),(27,7342691439533838475398),(35,9187519004480523280552),(38,13825794191),(41,9076798002144061571207),(64,626472621581253276056335655060),(65,108313439338637),(66,125908511531209),(72,1085497268139327657),(85,77078356160951919157158050),(90,12081062043),(105,66527433515093),(106,8892393620597305114799),(113,64383048432322900221247622),(118,4990042282019735149658621567631494),(119,139100905914530),(126,1126021967331434643),(129,1031448024021803156),(131,1098997070629601427),(134,9408965512753544028359),(139,9076798003793396162710),(143,1139537711398051893),(150,4026966045),(164,247607957346947703477347958790),(165,32040223829836485148057604),(166,1148557008704086178),(174,1315079681447600132),(175,1315106069726666756),(176,563017029469773901),(181,16979255381),(182,851279296895164548),(183,139102516584605),(184,1026919682631049348),(188,1324114368627269638),(192,95668787273862),(193,574473697957081921931403395206),(196,436895898468458528),(197,9076870068535266394199),(198,1130534363857469609),(199,77078245480481431196590214),(201,572019281995743291),(202,73753367372096930460311721),(208,37480611392548597035008028),(212,1031443076219117701),(215,5839044670),(217,5838544903),(218,102266259734690),(234,508963937866604583),(235,57181517258799),(240,3355828239),(244,5132068673496882706516280421638306),(246,1144046262788145329),(248,604183655728356383366185123981),(261,76473560957520559727706257),(263,72845455265533976401526920),(275,29139474219027),(280,77078097897519442973646995),(281,102266662445202),(289,12483715221),(294,604186074354943536044875022504),(306,9335178535357113548962),(309,1144046262788087982),(310,1130525566757953671),(316,981897982155915292),(320,119860593524904),(321,11342274612),(322,103915996954786),(325,851279847053607069),(327,1139514621251829917),(328,1121515617717125216),(334,68725651431484),(335,139104395632813),(337,1842008532686258180),(350,4685914399718014181426),(355,80273342496835),(356,262473514794756239832910438404),(357,262474421489161483201370275844),(358,32039670540121858879045636),(359,70126147096801536703266948),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(366,508962288800735305),(368,262470492295739760873408970758),(369,1044962115666501694),(371,604183958513105492052281958460),(372,71637415024765417651994760),(373,11953868503918762827780),(374,30225949719762040749342724),(375,11953940565911115702276),(380,9003051565391755419781),(385,954875284611965060),(386,1026932878649892996),(387,1026937276696404100),(388,1026937276964839556),(398,12027664488512367419431),(399,12027736546106405347334),(400,12027736550504854511622),(410,963883583378350214),(411,1035941177416278150),(412,1035945575462789254),(413,8892402623947866505385),(415,32039744336107551794413588),(425,1148538315932745878),(427,1139534415213011140),(428,72846562326914917574680752),(443,15053020595190753755202),(445,923326993851793540),(447,8892402629996791070865),(448,932334193106534532),(450,4685981958661636603942),(451,986377388634980484),(452,1139534415213011077),(453,119860593524899),(455,3837287601237500936200),(476,38387453479846891496267846),(477,572019280922140745),(493,563003284902903825),(502,2271892346101135253292025345753104),(503,2271892347914856037619194541916176),(526,6308945939),(527,14757823148216879308818),(533,8523595863),(543,118761551593620),(547,626472924513715980811563065492),(554,1148554810352263394),(559,999917878962077846),(562,1013428127551529110),(574,4612176961917619044372),(581,441403896880578610),(582,999917878961823879),(585,139105000104165),(587,123314344747336099095494722),(604,168798831488399070400004514319924462108700),(617,1085493417432424617),(630,9003056068993060806820),(653,15436906723),(655,9335065929974206136480),(656,3726688205987186515988),(663,1139538814198841509),(664,4058752127208774099017),(668,1062977070777794724),(671,1823994134176776196),(673,4095650118955552137298),(675,4501505510174120886311),(682,1076488417469587590),(683,68725315903517),(684,1085498367650930864),(687,1071984270166769830),(689,9408924972109419585698),(729,4169432579004298559535),(733,810695767387422740),(734,57181517570055),(735,468430992672546863),(736,7969898772232433369169),(737,4169432579004164341805),(747,277331515718200808123054522372),(748,13429788193594314162220),(749,13429788191944442740780),(758,73753035317191154129543332),(760,1135039063399366828),(761,1080994217999302828),(762,1135039063399170220),(763,1135037413527748780),(767,508963939410526255),(772,13503521126143398363182),(773,13503584177088541343790),(774,139103724535895),(785,1144046262788341966),(786,1080995317645164718),(787,1144046262788145326),(788,1144045712428351662),(800,46733808074805),(812,9408924974859943256233),(821,30830486416546749686530052),(824,1139514071965794452),(827,1148554810553598168),(854,8523595835),(855,1324114369768120326),(861,1144052860663316666),(863,4612172464368527114300),(872,74961702850856957378822289),(874,16980476092),(876,6510272582),(878,3394583752918373408805),(883,8523726945),(890,140203706269886),(891,1103494072113733764),(893,1751936540138848260),(894,1040422),(895,1769950938648330244),(896,1787965337157812228),(897,9335174030110768922792),(898,1751958533056086060),(899,1769972931565568044),(900,486445941139333188),(901,3984965149814021595204),(902,21763099804354644795244548),(904,1085469776657326242),(905,3318025),(906,477429394961874964),(908,140204713058533),(909,207993875794555023565875363844),(911,30830043577577798159613956),(913,3350821),(914,3186983),(916,3252519),(918,3350823),(919,14352044320389790793794),(920,14499618272979467206722),(921,1783483730447679532),(922,14794766178158820032578),(923,1819512527466643500),(924,1842030525603495980),(928,3350833),(929,32038784983802034472189980),(930,13503584177088541343783),(931,72846304040972138493558980),(932,72543851193610551338541168),(933,80273342496875),(934,14315123807345938309124),(935,3252549),(936,18611402971251436539972530031500501053),(938,2679109),(940,3252551),(941,3318087),(943,14942340130748496445506),(944,92368775725188),(945,14610298737421724516418),(946,1026900988382969956),(947,900800198816596040),(948,954843394345042004),(949,1139528917520556180),(950,1134987379439861884),(954,1143994578694602878),(958,68725584339004),(962,1080944183911415920),(964,1652879341253935148),(965,963850593599782998),(966,1035908187637710950),(967,1008886589873487968),(968,810728206269186100),(969,657604719426961424),(972,1139529467276443844),(973,9335137989218249908424),(974,508967238012477517),(980,810742502202318997),(988,68725987065885),(989,631425893485978637699567075476),(997,3837377677628765970468),(1005,76472860084835697019748486),(1013,119989097659022580941733892),(1020,9003042556542897651821),(1028,4706083583113257583045430704406660),(1034,170158797597617918186886011465999340421166),(1042,119989023840511190087385094),(1048,3837377668281373466660),(1050,1117012568181407864),(1052,9408852910117267865652),(1054,140204712829101),(1055,11073396756),(1056,9335178535360402325708),(1058,9335133490566424862868),(1059,508963938873499696),(1060,1040437),(1062,72846082625991811911721096),(1064,1116972980930379896),(1066,8486403092793753395252),(1068,9408924974859943280809),(1075,56630687973383),(1085,123616465476733269268643844),(1094,5132046386948807711423298992128176),(1102,572025878461669447),(1109,572025877991931983),(1115,168797668150216574843378570693585435410436),(1121,68723436593188),(1123,8854932610720404930640),(1125,468426593351049284),(1127,7181320242),(1134,463922444504809545),(1135,463924093772251215),(1136,5704687648),(1137,69827377741886),(1138,8523849822),(1139,6308946005),(1140,563009333223923780),(1141,140200551743650),(1142,6198808639035943952437),(1143,69823140833611887920095368),(1144,108313439240333),(1145,136904768676053),(1146,5704745013),(1147,9408812373322977894598),(1148,57181517430822),(1149,8523849825),(1150,9408979023553701355727),(1151,125351507066948),(1152,140203706269907),(1153,2150168177918503742550628840783876),(1154,8043501078399339872396),(1155,4899209233),(1156,1007678),(1157,8523595838),(1158,6308945971),(1159,507957),(1160,140204713017557),(1161,631425892895669301145259712660),(1162,69827377725500),(1163,8523538514),(1164,8523538517),(1165,7969952822025367494789),(1166,103907406004253),(1167,76471790025011701868167220),(1168,139104798802156),(1169,495453140528439366),(1170,140204713083068),(1171,2271904730338006202848682145497134),(1172,9335137994713928704162),(1173,17114833077),(1174,1139547610493419735),(1175,1121531562716569813),(1176,4464621033075656753200),(1177,6641507992001781465140),(1178,74357498236005668642955430),(1179,8523368657784919367830),(1180,69827377872990),(1181,69826371108951),(1182,7933005284632488460420),(1183,9002984002601856114889),(1184,508966138500735047),(1185,69827377872958),(1186,631425892452492538028195766325),(1187,14966317181),(1188,138554573168781),(1189,8486529217774857560160),(1190,102266461036706),(1191,3557064724),(1192,972894631259349140),(1193,1139548161054310509),(1194,139104396026044),(1195,139104663568468),(1196,139104663273524),(1197,262470492037476332793191841836),(1198,139104999874748),(1199,16980590773),(1200,9076901584935490994326),(1201,1098997070764351636),(1202,8855473082259450224692),(1203,139104999612573),(1204,1148557008704282786),(1205,572019281996005438),(1206,1139529467276443796),(1207,1121530463204942039),(1208,139104395829436),(1209,7969952819276588228755),(1210,1139534415481462938),(1211,382843355748802580),(1212,140204712829116),(1213,4026966036),(1214,68723033743380),(1215,563012082607030332),(1216,8560320698775009566884),(1217,508960090515644448),(1218,887266306565939270),(1219,4161183782),(1220,1148557009711120606),(1221,745559),(1222,623995533130310267332200071364),(1223,1139510223205400738),(1224,4026966052),(1225,262474119257666047147497807878),(1226,37783101313563761207377956),(1227,454914145604223049),(1228,108308070047826),(1229,76473561146694288360972489),(1230,9335097462319832735908),(1231,76473634987712128721838227),(1232,62871706505693199774892168),(1233,123156577378391),(1234,69827377856604),(1235,76473634987712128990462130),(1236,6510329948),(1237,1085498367650955437),(1238,508960090381426720),(1239,454914145604149268),(1240,16711860310),(1241,96767761178685),(1242,72846562326915467196104877),(1243,434214),(1244,9335097462319832473769),(1245,1148555905367113890),(1246,69825498636358),(1247,4868332964281059952614886513688712),(1248,103365905481781),(1249,846763051944345621),(1250,16711843924),(1251,62128917299217),(1252,98966516178965),(1253,17047691390),(1254,414377898519330836),(1255,103365838430368),(1256,76171219038349435975631020),(1257,563017031214735452),(1258,5839167558),(1259,8412616116498780954676),(1260,563017029805252677),(1261,1040433780048076967),(1262,5704687652),(1263,7674606730970861240456),(1264,16711745608),(1265,16711581748),(1266,544997683828957251),(1267,563009333223923732),(1268,68726725247027),(1269,37783101295547712356819004),(1270,10804690952),(1271,563000536661000252),(1272,50583239688245),(1273,4169419070955336572998),(1274,1067450426050068584),(1275,9194176532),(1276,16913473660),(1277,382843355278901268),(1278,7379454296350136172576),(1279,46732801359908),(1280,71333560125763489279221905),(1281,6510256181),(1282,900799097895395409),(1283,92368641007625),(1284,16710901845),(1285,8560329707623531487365),(1286,69825297104947),(1287,6641530481409327251508),(1288,436900846605959197),(1289,53332622934045),(1290,50583374045237),(1291,563003285574426677),(1292,572025879736918108),(1293,13355376725),(1294,1220640),(1295,1148557009711120574),(1296,1564710),(1297,562996686222671901),(1298,5839044646),(1299,1139540463466348708),(1300,29139205685253),(1301,1315079681447600149),(1302,9076811516241478590614),(1303,62870636653085369849487502),(1304,68725651243059),(1305,563000534983155732),(1306,563017031214342189),(1307,68723033915421),(1308,8389042205),(1309,3557031955),(1310,4169450606598088532013),(1311,1098995421161226261),(1312,1144031964371361887),(1313,69825901289545),(1314,495453140528291910),(1315,495453140528324678),(1316,4169432575156477370376),(1317,572024230469492830),(1318,562996688168656916),(1319,32040297616812779986280454),(1320,74357239914028594649227462),(1321,9076811514592278274246),(1322,1013413280788676748),(1323,9408965512753745420478),(1324,103915996954748),(1325,103915527094429),(1326,544996034964398118),(1327,314470321470415540720478142508),(1328,8855464075059792781364),(1329,1148550411634647238),(1330,8523849815),(1331,123709957996689),(1332,4686026999605779816518),(1333,1013428677173125280),(1334,8892344072205848141984),(1335,1013430327178879136),(1336,563017031214735420),(1337,4612194982366663966756),(1338,9076843046387409543207),(1339,56631157776457),(1340,1139548160853319868),(1341,69827377684542),(1342,9076843046387410083975),(1343,9408911461310067622054),(1344,9408879917970197176486),(1345,508963937397014545),(1346,8781690634858913120422),(1347,8892344075504450117792),(1348,8892402626148500578480),(1349,1085495069048594558),(1350,8302021240249378193558),(1351,9408852906269715513494),(1352,70126220906302428157116551),(1353,4686017992406793510960),(1354,4464621031974131597329),(1355,72846082459336082153635976),(1356,544992186539229222),(1357,1148550411634221218),(1358,562996688168853533),(1359,9076870068535266418886),(1360,77078097884006443725979810),(1361,140204243140731),(1362,9371972920119112179817),(1363,1080989268317249641),(1364,8412670170691841892436),(1365,1080990369707925609),(1366,1085491220154351823),(1367,1148550411231887567),(1368,8412616116501197168692),(1369,1466430),(1370,4612172464368527310884),(1371,454914145604149277),(1372,4169432588350818648072),(1373,53332018757661),(1374,1148557009710989502),(1375,102266460979345),(1376,123314603042287727034376258),(1377,9261373529272213880982),(1378,53332488708128),(1379,1040478),(1380,62129588469808),(1381,1116994974048518160),(1382,20605326119329653072614739004164243522),(1383,490942942623146004),(1384,507923),(1385,1842018981268070406),(1386,1318932),(1387,53332421550148),(1388,1148557008100319422),(1389,8275485590897981956027835883208736),(1390,53332421550112),(1391,5704515603),(1392,77078171589914098054824056),(1393,679998),(1394,1035953269560516713),(1395,74357129229059453252870342),(1396,9408812373322977894601),(1397,1823994134915096582),(1398,572019281996062790),(1399,1144034165945630846),(1400,1067415241476603984),(1401,53199119357155448965939336),(1402,508960090381459488),(1403,119688268305299409180672066),(1404,4501446957881608413234),(1405,4612231016111485501508),(1406,8449581680389965119635),(1407,563003285440167968),(1408,37783101295547713162223652),(1409,17614096554156082120650568836170743836),(1410,103365904687137),(1411,534854480019712092008292262036),(1412,564565040962561218607280554141),(1413,8389484636),(1414,20605184100368234123130393487051112452),(1415,4464607518428148342854),(1416,76473560916982665657426068),(1417,68725651243067),(1418,9408965508355497582782),(1419,69827176046639),(1420,9408924972108949561510),(1421,307042983687519092713074475052),(1422,1040453574143418569),(1423,25390246441303524251942918),(1424,9076798001594171465878),(1425,2150158270771006118236879765995536),(1426,401455),(1427,562996688169050163),(1428,544994935452770340),(1429,3837386691975651647561),(1430,3837386691975785865248),(1431,4612235519711716900941),(1432,9408924972660920287408),(1433,486445941273698372),(1434,468429892825489444),(1435,20605184100368234123130393486312914948),(1436,139100368961684),(1437,8523702366),(1438,69277554925620),(1439,486445941139210302),(1440,3431418694817707868166),(1441,3837377684776262672452),(1442,1148550411634589886),(1443,1071983720276877513),(1444,1098996520874180756),(1445,72846340826363998915141768),(1446,563007134804353069),(1447,3837359659931050491912),(1448,108312969494662),(1449,468427692459982865),(1450,1026940575633997924),(1451,9335137994714801275044),(1452,1040449725718405270),(1453,468429892288651341),(1454,58830852235332),(1455,69826370846779),(1456,586853704731496090487578239174),(1457,9408979022454189424813),(1458,9408979020801566482594),(1459,65894390187793823386845316),(1460,68725181653069),(1461,2271899778577775274351287710793772),(1462,2271899778577775274351287710793789),(1463,574473094970082798742581878982),(1464,981902380337037398),(1465,65289853509026811628535944),(1466,631424382328659081766752018552),(1467,50583642480708),(1468,9408947495606255190178),(1469,3837377671030823256069),(1470,1117003217701371920),(1471,70126220906306276918108296),(1472,72846304000439192561197192),(1473,9003051565391419875492),(1474,76473782548131927001776290),(1475,69825498677280),(1476,981897982156251301),(1477,8412697195593711812805),(1478,122408425186410819356295234),(1479,136903627808916),(1480,5704515613),(1481,563003286044188704),(1482,1139515171141845149),(1483,6308945958),(1484,132503634845858),(1485,37783101295547713162223684),(1486,959366236432547868),(1487,1080983771162443888),(1488,1010193228122421060965725913120),(1489,170158797759864815615706548080821821030404),(1490,968391031363379333),(1491,68726725247067),(1492,1121523315305422983),(1493,42041825443638678169279933591151755396),(1494,74357498236005667501834374),(1495,8560262142083443769477),(1496,8523726907),(1497,73752444949314404689027219),(1498,77078245480486929828659406),(1499,77078356133924276226678990),(1500,65289669010057028514799751),(1501,572025879736934462),(1502,968389929234120836),(1503,7564011834922329342097),(1504,9408965512754818957487),(1505,1148557009375371469),(1506,1842000837849948164),(1507,4899209223),(1508,68725181661213),(1509,4612154448320548937801),(1510,1787957642321502212),(1511,1067478469435760772),(1512,807168341448901064183173947460),(1513,3837386682078973206596),(1514,8560081976655523119113),(1515,6912622599),(1516,2150190453584585924434242635448324),(1517,468430992672694351),(1518,696349),(1519,53331683303456),(1520,1148538315999994054),(1521,65289669010057028514947217),(1522,1076486768202145926),(1523,119859250946199),(1524,508960090515800137),(1525,53332622778385),(1526,553999385324347465),(1527,8302034751047723458720),(1528,572025879736934494),(1529,981901280825409620),(1530,3837377677628094857224),(1531,1044961020786016365),(1532,8892375604549595537584),(1533,1067410293070250052),(1534,1080989266169765993),(1535,53332488675360),(1536,62128917282833),(1537,508963389319012425),(1538,1134999473597694014),(1539,1035937876733272169),(1540,1080956277666685031),(1541,1080990365681393769),(1542,572019281593180192),(1543,73753367372096930460377261),(1544,1080973873006977129),(1545,6510272592),(1546,9003096605238333579428),(1547,9076770979996407218326),(1548,959366237707739270),(1549,4503229787095005882048728666259588),(1550,92369782546448),(1551,140204713083037),(1552,1148550411634647206),(1553,6641395388265725198388),(1554,10810269458237556883522),(1555,7563885732483294199953),(1556,139649251811423),(1557,1031448024021876937),(1558,1099002018566676628),(1559,8892393616748611764393),(1560,3984965149813551693844),(1561,563012082741321764),(1562,563003285842878496),(1563,1013431976446255305),(1564,1013428677844263113),(1565,8892344075504382976160),(1566,52232909922324),(1567,140204712829085),(1568,8302034751047723122833),(1569,712771),(1570,252569087675446034415440961540),(1571,5704802357),(1572,9408911461862038323398),(1573,15053034108739421585474),(1574,74357719601440902301278290),(1575,75566940623003906559590578),(1576,74357129233564152391417990),(1577,1098997070630109317),(1578,1121515068766961797),(1579,314468809833471633322033012780),(1580,10403111046),(1581,9408965510005367955541),(1582,3557031965),(1583,6509994013),(1584,76473561187219537309311177),(1585,67076786634805),(1586,37783433377475084505653318),(1587,1148550411030347951),(1588,9408924968811555791008),(1589,237588),(1590,9335151509362980856004),(1591,1013431976379154633),(1592,1085491220154343625),(1593,972894630990553221),(1594,67103352950442793689596052),(1595,1148541614736162970),(1596,604169449632427742867517317268),(1597,563003285440069692),(1598,1013429776953188487),(1599,1080990362527146057),(1600,6308945982),(1601,1085491220153893009),(1602,1121518367436087446),(1603,434205),(1604,140201759989950),(1605,1139529467276435661),(1606,3837283095438514462741),(1607,9408884439714182586569),(1608,1148555360108077278),(1609,9372085538152712339582),(1610,1148548761964372158),(1611,1148550411231813822),(1612,9076798003793396162695),(1613,8523368657784919343254),(1614,563017029805056045),(1615,16980476061),(1616,139105000128669),(1617,76473561133174690835505300),(1618,1031442526463664276),(1619,9408961008055680147657),(1620,1643850149081956356),(1621,6509797396),(1622,1139548161054703789),(1623,1139538264443166921),(1624,1148557008569884834),(1625,1564722),(1626,62871706577752443885592712),(1627,1121530463204991192),(1628,1121530463137759433),(1629,9335174021313602404500),(1630,1076417492459208774),(1631,1121530463808970968),(1632,136904701681880),(1633,123709957996701),(1634,122608030015634),(1635,1080994217999245484),(1636,1121518367436087431),(1637,72846340682231216505757705),(1638,9335137996365948010660),(1639,9076770979996205637767),(1640,73753182904656193364926645),(1641,9335137999112780685444),(1642,9113790580479540109508),(1643,8892402627796626907281),(1644,69825498677277),(1645,572013234078015492),(1646,1139528917520589001),(1647,9408924972659309617328),(1648,72846340893922941463986312),(1649,8043703740382571544721),(1650,53332622835729),(1651,563000534513369133),(1652,631424986976148929156377723023),(1653,47834259169287),(1654,14965989458),(1655,9335097462319832539309),(1656,1076480171736342663),(1657,4021858626415561875526),(1658,103907406004244),(1659,631423777755100336306609701014),(1660,572025879535558743),(1661,563003285574426644),(1662,1482915),(1663,631425591254555267487008948396),(1664,15944260919304),(1665,1076422440597127248),(1666,1031441426750709908),(1667,6510313559),(1668,1148554809748136137),(1669,1121530463137833161),(1670,76473413554704755757129876),(1671,76473598076188688381091988),(1672,508960089911697440),(1673,81917643235364),(1674,103913848479780),(1675,1130537661184376980),(1676,734156016010969188),(1677,123709555335328),(1678,1013427028107010208),(1679,1085491219550249120),(1680,122609573044256),(1681,9335137996365679403184),(1682,8892344075504449749137),(1683,139104395829405),(1684,9003096605238333579460),(1685,1004364845820747808),(1686,123709488226505),(1687,9150490364358582894712),(1688,1139536611148849264),(1689,454892702778163205),(1690,65893393982524857099845765),(1691,139101979844796),(1692,5839044627),(1693,56630687899667),(1694,508967238012370989),(1695,572024230469156911),(1696,495452590638293065),(1697,1085491220154327241),(1698,54432000286740),(1699,6510305367),(1700,42041541452770861791971978035911262340),(1701,1085491219550249117),(1702,56630687973449),(1703,1035953269896061033),(1704,13503584176538181550119),(1705,139652338819167),(1706,1040471),(1707,1080973868241920017),(1708,468429893160902701),(1709,901257829432703996034072281156),(1710,8707908163813708046500),(1711,20771479616321144268780476713712910342),(1712,9408852905719624155286),(1713,1085491220154261664),(1714,68726725238869),(1715,9150346227178059522133),(1716,999917878961578119),(1717,1040455223679312073),(1718,8523726935),(1719,75264118773201901591314632),(1720,8523726910),(1721,572024229798355023),(1722,2576128491667288936085707345477676),(1723,124808865546388),(1724,53332622811168),(1725,12876304794493026664514),(1726,262463237744553761983627837444),(1727,1747451633954234372),(1728,4169459613798484222000),(1729,1008926177124515936),(1730,9335137999664684048585),(1731,262470492037476332790507159556),(1732,3837359664329499680836),(1733,855787295105851537),(1734,60480119693350),(1735,5704687645),(1736,116558701961237),(1737,1067448230181314708),(1738,2150173130585465956269840052797468),(1739,130304879992992),(1740,262470492037476332793527386156),(1741,4686022496006420889679),(1742,32644834507263269157642261),(1743,8560329705974398263431),(1744,119687567288493311217205314),(1745,68725181423645),(1746,490925348289396781),(1747,7969952820925856006277),(1748,1148555359906750654),(1749,279808000370424893023302664236),(1750,1135026966690889852),(1751,1035947774888738918),(1752,68723436593172),(1753,9076870067985174806567),(1754,69827377856572),(1755,454911396825079861),(1756,1564725),(1757,963883583378350217),(1758,9999654948),(1759,631419546256495266526410383522),(1760,279807395833728110513388732462),(1761,4169450606597887303728),(1762,563000536660934709),(1763,309519165997544756919495245870),(1764,163857),(1765,1342316552),(1766,123709555343505),(1767,1035941177416278159),(1768,139272),(1769,5704687624),(1770,1139536611484385437),(1771,631422266376491896438263136413),(1772,454910296508039221),(1773,56080931921940),(1774,454910297112125460),(1775,454910297112125493),(1776,67623992074276),(1777,17614360195764928003663795611616059396),(1778,2150190453584585937947240675246101),(1779,1085491220154278048),(1780,572013783632502857),(1781,981897982156111924),(1782,1135006070466060309),(1783,68726725271643),(1784,68725987065941),(1785,1010196855158174857030877593632),(1786,1008905279020638229),(1787,47834259333127),(1788,68726724976693),(1789,468430992873914404),(1790,1080962874132307989),(1791,140202632265839),(1792,2150158270771006118243477641109550),(1793,207993875794555023565875388422),(1794,21104030014093391959346481739516624959),(1795,4686022496006420889647),(1796,1139543212245418153),(1797,8375384825945595355204),(1798,1040457421158785193),(1799,10884056434532395089986),(1800,76775681952659249403863214),(1801,1315106072478261252),(1802,3837341644433029382212),(1803,5152341178370962201361576002699430),(1804,8560226109437932273733),(1805,1117015860944035927),(1806,1144000075715485717),(1807,4990069519723467428909853051265186),(1808,9150598490336890331256),(1809,8892393607403165581487),(1810,9335137994716478775460),(1811,118761551593493),(1812,37783101313563761207640132),(1813,76775091562265602277638350),(1814,9076843046387410321519),(1815,4169459615997977010213),(1816,56631359103055),(1817,9335151512109880557730),(1818,495453140528414767),(1819,1139514621653581852),(1820,572024227046481959),(1821,2292169807571370293487072987627524),(1822,50583374045252),(1823,2150190453584585906418744278794244),(1824,30830043577577798159638532),(1825,1122336),(1826,69218825511269061470003365),(1827,14965989461),(1828,761165517469425716),(1829,77077913362524161107681449),(1830,1085493418036633764),(1831,9408956494009484279928),(1832,9335151512108940935325),(1833,468418346611163153),(1834,810727102663262217),(1835,810727102663262240),(1836,8301845569623447642164),(1837,5132071149981424160061994871103650),(1838,4899110919),(1839,1044962115666583639),(1840,4685981958111746515017),(1841,77077839584549018143350918),(1842,1144052852139417685),(1843,1112516666678870180),(1844,1368114),(1845,2535563671855448907461402672087084),(1846,1085491219751608480),(1847,941309501624598596),(1848,8892393620597171101872),(1849,9408979022449692917917),(1850,720662261975318589),(1851,76473560957520560197484704),(1852,37480611392548597034950684),(1853,8892375592454497632431),(1854,1139548706313674914),(1855,1148555360443547701),(1856,16980402364),(1857,123708951290016),(1858,77078356178969069063225506),(1859,9408979023550210687004),(1860,1148557009710866622),(1861,794644),(1862,262472608211103519599786893318),(1863,626466576620073274987484086404),(1864,2039915),(1865,9335137996364538552496),(1866,9408979020804318355618),(1867,9408979022454189777110),(1868,9150666049822886010953),(1869,8560320698774204096645),(1870,74357498236005667501695111),(1871,16643981364),(1872,9335137994714801209506),(1873,1144007222541082709),(1874,9335137999111840972962),(1875,1139547061609234532),(1876,981897982156275784),(1877,16107610224),(1878,1026930677478531177),(1879,12684271669),(1880,1103503969194827933),(1881,1139548708260118696),(1882,139105000005837),(1883,626471413061307075289234636968),(1884,9335178535360402325713),(1885,140204713124028),(1886,4169459613796068098093),(1887,1013429776953188485),(1888,92369446412309),(1889,8560226109437932765216),(1890,89620667342869),(1891,9408924972111030116527),(1892,1013431975841890449),(1893,626471413245770012427306827944),(1894,347128062080518212994444297075377734754466),(1895,9371981942711529709673),(1896,8486529193585601749044),(1897,9335137998565105508516),(1898,1035953272043544681),(1899,1080989265834221673),(1900,8855473082259047522356),(1901,77077876451020516003250288),(1902,8855473093254163800136),(1903,9187586568371679437001),(1904,9335151511562809467084),(1905,139104597410011),(1906,1139529467276009619),(1907,1148557009576845474),(1908,8892375605649106927791),(1909,8560320698775210991749),(1910,14352066847183013888044),(1911,1040457422299799716),(1912,9335083949870810767524),(1913,508963937866588197),(1914,1026935627428962436),(1915,62128917299273),(1916,3837377684772436910085),(1917,626471412803021124265225650308),(1918,64381941429492603098791988),(1919,1098998720098902212),(1920,74961259836229473207877752),(1921,1139544861646848126),(1922,1121530463137734857),(1923,144296839433610434885718817571138760228868),(1924,51682885386247),(1925,16711942240),(1926,9335133488916955996308),(1927,4464621033075992297545),(1928,468418346611146769),(1929,14160740439),(1930,626473528386257914675244630164),(1931,1085491220153868433),(1932,1031444175731146949),(1933,604183655986723404135114801300),(1934,123157382332449),(1935,9335092949919414075420),(1936,626470203286594915161881509916),(1937,9224371949235441213587),(1938,32040297639337375192899590),(1939,9335088418829647085673),(1940,1067461420562309221),(1941,1004420378071195782),(1942,900812291363815511),(1943,631425893485942607245495427124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244421e8ed11e51 0x2ac33487191846 0xa643eb882111d6 0x1a0c74b86bd052a) (w 0x308e09b8a1c8e33 0x1a0c22487191249 0x168c1ac47199e5e 0xd6622284410902)) (q (w 0x3a5e3d6805f10d5 0x2aa794c41b06ed 0x19e2055c29911d6 0x54c0aa838b0846) (w 0x3cc65e784449e5f 0x8cc222800b179d 0x39422242438486 0x64007801505aa))) (q (q (w 0x1a0c2f48f190716 0x111405682329e67 0x21244084f358cf2 0x3b7e2cf8ede9e6f) (w 0x3c6279cc6831941 0x3cee2498e090d66 0x2e7a79ec6b30925 0x132453b4f3f8d66)) (q (w 0x21041d0843e9e83 0x3d0e35886831222 0x3d16007801901c9 0x346c3cd83ff1e36) (w 0xa6c1618d1f0a26 0x19bc21e4f1b8d06 0x14f43d484449e8f 0x3bc5cc8e228f53)))) (q (q (q (w 0x13846484b998512 0x1bd42d681e89c47 0x139c30a84750d2a 0xfd43418aaf11fa) (w 0x23f60978a1c83d3 0x3d2623a8d1f12da 0x40400580db1e61 0x108c2708c771a86)) (q (w 0x2f0c48881e90502 0x1a0c3ea88110d62 0x1a0c492828d02de 0x3bc71941e99022) (w 0x7cc17b8808851b 0xd64240835d06b6 0xd660d18441088a 0x3ce41adcc870f85))) (q (q (w 0x86c22483590cde 0x207434187e3051a 0xd76138897a86b3 0x35544524809924a) (w 0x20741ac80b91012 0x3ca1acc2550d06 0x6d2404c90f160a 0x1ad44dc871101aa)) (q (w 0x3562cb85dd0cda 0x3ce4369891d0fa5 0xadc64a491d8d06 0x2b43ed8242960b) (w 0x1b3c33c82330022 0x90e34186b30846 0x90a3edc13b120d 0x9c409642438d36))))) (q (q (q (q (w 0x30fc49287d70f66 0x1f5a34dc68304aa 0x1a6e34d87f31092 0x1eec27081191e89) (w 0x4663418bc3124a 0x145c3ddc71f04a1 0x111416c85250caa 0x2e406280bb0366)) (q (w 0x3a3a63bc0f301ee 0x3cea719c68318a6 0x321c3da40d581aa 0x24ac3fa8c3f1d1f) (w 0x3cfe79f88409e63 0x2c12649cc931081 0xcc42b24b058c42 0x209a0bfc61f02fe))) (q (q (w 0x3532198c7cd025a 0x3c8478f87c70826 0x25ec05c80c7088a 0x106c6c34f458d06) (w 0x3d2e6a68d3b1806 0x11d453588fd1e85 0x14940148f4b102e 0x208428b8b290b7a)) (q (w 0x207c59e87d71dce 0x1af400083311e8a 0x9c42e28c3f0db6 0xe841c6892b124a) (w 0x244434186b11082 0x3b5c7738aaa8663 0xd32198c6830662 0xc4c4a6817317aa)))) (q (q (q (w 0x94416c852d0a66 0x3c843d98f1f0f8e 0x8f405c80c7088a 0x291a299c6830446) (w 0x215459ec6f50bf2 0x1f5c77388eb1042 0x20f436d86830a66 0x3b72299c92b187e)) (q (w 0x3cbc7734bd598fe 0x30ac2998bd50d2a 0x17a4799842309c2 0x24ac13882890662) (w 0x1ac44888925187e 0x31c3e945338d06 0x31fe138829b047a 0x1eca76ec2551059))) (q (q (w 0x9c407787d7025a 0x249461f892b160a 0x5143e94f1f8d06 0x20264048e77018e) (w 0x19a42098ced1579 0x25ec15280b9088a 0x37fa790c683121e 0x37fe0d78a47054a)) (q (w 0x39261bc475186d 0xfe42844f438152 0x19b46684f4588ea 0x177424989550e06) (w 0x19bc71947038b26 0x1b5436985e319a3 0x144a78dc6831e36 0x1b4c75c8f4b8586)))))) (q (q (q (q (q (w 0x322c7a58d369e9b 0x3d343378e33087a 0x191a78dc6831e36 0x322c6684f4d8c52) (w 0x32ea668c6831d72 0x111e23b8683088e 0x1a0c78c8f3318d9 0x32ee1c582d498db)) (q (w 0x6a43378eb5002a 0x3c6463687991dca 0x1fec2b8880498db 0xa7c4c74eb59016) (w 0x3cce25e84529dcb 0x35544084dff9bfe 0x12ae25585009e9f 0x251438c4f5187ba))) (q (q (w 0x20046aa862b1022 0x251616c8f208e33 0x1fec5cc83131cdd 0xb6417a8f190ace) (w 0x3b2c3d48eb7100a 0x19bc3598299052a 0x1a0c24989550cda 0x9323d4c7d50bba)) (q (w 0x25543368299052a 0x1ed2126c5dd0926 0x3a3a5ccc29b0266 0x39be14a87f50536) (w 0x31da509c4bd1425 0x18340b787b5027a 0x1b8452581e3100a 0x171433786a30dca)))) (q (q (q (w 0x1fdc34186d50da6 0x20445fe880b1006 0x5be22489791482 0x5ba520cd970be5) (w 0x25ea0b7c7191cde 0x1a0c50f8669147e 0x6e46898444947f 0x18cc14082030846)) (q (w 0x1d0451f85f90c42 0xfac3fd8ac105ea 0x13f427f89830936 0x32c440387f70d06) (w 0x17a42e281d30faa 0x38bc0a446219222 0x16f42fc823b0182 0x12f437a822312f6))) (q (q (w 0x302448885c50c42 0x5343da87f5100a 0x3bc14d82951962 0x1fdc3ea880b1022) (w 0x1f1a060c2710a3a 0x16f614d8e870d2a 0x302310c2951c6d 0x3065cc816f0e32)) (q (w 0x30434189251021 0x5be5f68a4a8183 0x30606084c70855 0x10ae3418f470da5) (w 0xa0251fc6831945 0x19943598c1902fe 0x1a0c3698a3f131e 0x20020bfc5190faa))))) (q (q (q (q (w 0x28fe27980c18182 0x12aa5ccc5fb1275 0x7c40924bed87c2 0x35ec25d41f19612) (w 0x2c2659d88cc8977 0x182637081e30c11 0x288263bc2cb0cd5 0x126c5604a2182e6)) (q (w 0x231a651c4ff09fa 0xbba463c5b50b6e 0xbbe1a783490046 0x37fa689c66d0ac9) (w 0x30fc3e44d7b8626 0xeac20d84ba9c5f 0x13fc27e8d79089e 0x38bc00084c908a6))) (q (q (w 0x38be0b586bd190e 0x38de06580bd0545 0x114a717c1371c5d 0x3d446d084ff0682) (w 0xeac24d8b369cdf 0x13fc27e8d7908a6 0x36841f184aa8937 0x1c3c73780610936)) (q (w 0x7c05d87010dfe 0x95461f87b687c7 0x3dc0d9828307c6 0x4dc00086bd01e6) (w 0x22da141ca3f1c5e 0x13fc27e8d790836 0x354c5848453089e 0x3cc07b81b3003e)))) (q (q (q (w 0xa0c00084490d7a 0xf8e3ad872a8507 0xd9a141c1370505 0x153224dc59d05ea) (w 0x3be2255c6530896 0x2602387ca2902b6 0x8c295475b8b3a 0x15ec43748b78042)) (q (w 0xe741cd8534947f 0x2e5c2a284529613 0x28fe51f88d4966f 0x38be3de857b0f99) (w 0x3ba2737c2550c19 0xb52104cee50412 0x15cc4374e87801e 0x15cc40b4e8f917e))) (q (q (w 0x345436b4eb79042 0x55c33686831aee 0x3ba634e825c9a2b 0x192405c86191e29) (w 0x38cc097850701e6 0x18661068d230cde 0x7dc32483f50501 0x1acc6918619058a)) (q (w 0x3b9414a895f041a 0x3d2230cc7191dd2 0x1c666a184bd1e26 0x8343598e7b09e1) (w 0x2002719c95f1256 0x186438cc2830e32 0x1c642d646198faa 0x18663d4869d0c32))))))) (q (q (q (q (q (q (w 0x1c6623a868318c1 0x3cc440885fb1ad9 0xd8a30cc6191016 0x20123d4c36d0092) (w 0x1a741ac46198c32 0x2cca1acc2830c32 0x24942e28271128a 0x20224a2c6831222)) (q (w 0xa944a287f318fe 0x20263418223121e 0x35ec45949458436 0x25166aa894510c2) (w 0x95442ac8551bfd 0x3ba612a87d698c3 0x25146aa8c611db9 0x25161ac8ed50c32))) (q (q (w 0x4640d6824309e1 0x1a0c224869b051a 0xf2c30c851b0d3a 0x350c68f833b04aa) (w 0x186410d894508ea 0x37fc452411986b2 0x227c42f831315da 0x2472121c283112e)) (q (w 0xd6611188091cfa 0x1a6e6a086df14ed 0x17ec5cc84ab0579 0x12ae28b869b10d2) (w 0x243c25587f306b1 0x398441343598446 0xcc476e8255102e 0x90c19883590506)))) (q (q (q (w 0x136c0b743598506 0x22b443088b302df 0xa0c121833106b2 0xa0c61f835a8487) (w 0xaf622582bc86b3 0xd644528b9915da 0x145c1418223121e 0x12ae12a881c8897)) (q (w 0x227c30c82830896 0x112e08c8283112e 0x3cfc25e8b991925 0x2b54535850d1a36) (w 0x2e414183310d06 0x112c1218475108a 0x46608c8aab0c32 0x2a4a121cae31a99))) (q (q (w 0x1745bd43318372 0x1a6e18d84528897 0x18ac69880d50925 0x14ce78f853281ab) (w 0x202661586730eb5 0x291c49d85490579 0x9441ac88a50bf6 0x227c141890f0446)) (q (w 0xa0c255828301aa 0x15bc06a889e857b 0x1f4a15ec283057a 0x39dc097814518ba) (w 0x37fc15287f318fe 0xaf43418223121e 0x29dc36f8a4686b3 0xc4c1ac8313121e))))) (q (q (q (q (w 0x354141853286b3 0x3bec0b388088957 0x1a0c255886f1013 0xaf41ac8d55046a) (w 0xa0c2998edc86b3 0x4641ac82bd01aa 0x1b7c22942838c32 0x209a255c1af148e)) (q (w 0xd6406a825502de 0x954404881682df 0x1a0c1ac828302de 0x5be30c8119057a) (w 0x5bc5ea82551011 0x46415e80d50d06 0x139c76d41198c32 0xa0e25e88dc82df))) (q (q (w 0x2084138812d0b79 0x464341892b124a 0x212412a8820825b 0x46430c812d117e) (w 0xaf609880f6825b 0x3060968e6f0181 0x7a21acc60d0259 0xd646aa80c10d3a)) (q (w 0x17cc69b844483d3 0x257c36a81cb0cde 0xd6434182951672 0x5cc5cb41cb83d2) (w 0x18cc0f686df0aba 0xb1452081fd06f2 0xb8c07982a5025e 0x3a0433285c51e06)))) (q (q (q (w 0x24ac4af880b0daa 0x16c40968683052a 0x72c1ac80b90d3a 0x1ac464941cb83d2) (w 0x2b545358d1b1082 0x11d434188450172 0x72c0f48d550182 0x6c40d68ee48397)) (q (w 0xd6412a81ca83d3 0xb8e12a83588397 0x157c6dd82450331 0x824388861307ea) (w 0x7a44ed858b1dca 0x19942ae4209853e 0x82430986d31d02 0x15e43ee42099dca))) (q (q (w 0x276c10482458fca 0x3ab4306829f03d2 0x4b43418449154e 0x7a60e585670182) (w 0x2ff46a18e331dc9 0xd6412a85670faa 0x3040f484490396 0x17a42f5817e8183)) (q (w 0x3041ac82950daa 0x1ed2060c2e3025a 0x1892096cc3f18be 0xb7c5cd417f878e) (w 0x11bc22e41cb8aee 0x16442b041e989ca 0xf9446342098652 0x11c433b429f9182)))))) (q (q (q (q (q (w 0xd6625286c885c7 0x5400780190e95 0x1084234845c8a67 0x183616f8b5c8b7b) (w 0x1172308c611153d 0x4a407946198cc2 0x16e42db8b0e8cef 0x156c02a81808e23)) (q (w 0x105419f41818aba 0x196c333898c867f 0xe0c3cd84109013 0x30ac75c479b86fa) (w 0x108c359879b080a 0x6c4080479b8d06 0x206c64387c091bb 0x25164e480f2923b))) (q (q (w 0x514286812f12be 0xcda520c50d0d66 0x1a042f94a9380a6 0x2c3e16186d295c7) (w 0x1e7c5bdc90710b5 0x142409781470f36 0x20625ccca410a1a 0x2e6e3df895f190e)) (q (w 0x1e6c359850d028a 0x29042848b99080e 0x290664387be8f37 0x11bc07980b90101) (w 0x1a741be83830822 0x2063cd879f026a 0x4d4040840516f5 0x25a040ccc30f3e)))) (q (q (q (w 0x3a4004802b011a 0x34340d181c5039e 0x1b4c36a86810be6 0x2040a18f170536) (w 0x259c07e837d0706 0x2063598f390d66 0x290440c41c5923a 0x257c04081c50182)) (q (w 0x11a45cd41c58d66 0x1e6c3598081038a 0x275c618881e8103 0x54c0aa8678838b) (w 0x237600b88dc923b 0x259e2f282990da9 0x290640c816b1035 0x255e448816b12ad))) (q (q (w 0x1da25bdc0c10ff9 0x1f845ccc0c102d6 0x2e6e00b800d0026 0x25b2618c32308b9) (w 0x1084234838901ca 0x31fe2f486d498c3 0x1ffa649c2df1665 0x11bc6184d3182d6)) (q (w 0x281c3fd4c3189c6 0x35361598d3e9a83 0x2fbe23784e317dd 0x36bc1688b670e8d) (w 0x5400c800f173e 0x34c43fe4dbb88de 0x2dc40b58bf29c67 0x117433985649cc3))))) (q (q (q (q (w 0x1a5c4c44e778d32 0x31062718c409cfb 0x1e6a490c65b1241 0x196c30c4eb989be) (w 0x3b6e34b81e88c33 0x1e4475c82550501 0x1dd41c0846f1092 0x3b9461c80149dcb)) (q (w 0x1192772c46f1d72 0x3b94009838b01d6 0x34da772c46f1d72 0xfe402283650586) (w 0x3be6195846f14d6 0x1b3a561c6651585 0x2486561892112c2 0x4bc3fe89c901f1))) (q (q (w 0x2b0c4af8a6b028a 0xd94032805719ba 0xfe423789210742 0x1e424b0cef90656) (w 0x53c59c8ac39092 0x39c4b0837b0eea 0x3b9466e8a6b028a 0x6400780e788de)) (q (w 0x2ce656a8bee92c3 0x2d9c772c0eb08bd 0x5400c800f09ca 0x11bc75c89610716) (w 0x3bee00480ea9df3 0x14e277ccd2d1df1 0xcbc6244f038b3a 0x171c0a44f138c36)))) (q (q (q (w 0x7c0794f158b9e 0xc6c5124f1f81ee 0x2b24460431b82ee 0x1a5c2728abc944b) (w 0x3c860a3809e9593 0x3cc653180551841 0x1a1c79fcf190879 0x396e2c58e5a9e8f)) (q (w 0x78c6e38489089d 0x24e447186ad0c02 0x1cdc114824e9e93 0x121c62b875f1a7e) (w 0xe643528f4909ae 0xfc2a84c578b9e 0x30b22a8c0f7007a 0x1172616c68b01c2))) (q (q (w 0x1d827a4c2d305aa 0x1dfc2ed4f5384b6 0x1a9c6e345db8e72 0x36ac318477f8d52) (w 0x5ac06088729eab 0x5440aa85609eaf 0x1f8434c83291eb3 0x13ac2748dea9eb7)) (q (w 0x206c0608a409ebb 0x5540a88a849483 0x166e2cd8760950b 0x1d82769c5dd1da5) (w 0x3d7e009800d002e 0x3d8621086831239 0x38527b1c5850ec1 0x1ac47b04e15872a)))))))) (q (q (q (q (q (q (q (w 0x3d962728e7c9ec3 0x1d82797c6b71e5d 0xca45424f678412 0x5540a78d5c950b) (w 0x3da616c843e9abb 0x3d825e9cbdb17a5 0x26043ee4f618d2e 0x5540a785670ae6)) (q (w 0x3db63ad87609ed7 0x29e27b7c4270715 0x39343c24a798d62 0x15cc2b78ae50fba) (w 0x53c009800d002e 0xec44ad4f718a82 0xf241e78cf69ee7 0x30c4124cf78d2e))) (q (q (w 0x3dd618b8700904b 0x30c7bbc419086d 0x15047b58ae48187 0x53c2ca89809ed7) (w 0xef419b4f7982aa 0x1384535838a9ef7 0x2eea7bec50d09ce 0x9c414e4f7f8562)) (q (w 0x5540a784ec853b 0x3e0629b85f509db 0x15941978f6f1755 0x544009800d002e) (w 0x2bc429e4bab82aa 0x3dbe186845295e3 0x1fbc7c1c25b0fa9 0x53c0d28f809f0b)))) (q (q (q (w 0x261429e4f8182aa 0x3e1e2f489858616 0x3e26383873d0405 0x9d431b863103b2) (w 0x13243f04f8b8b8e 0x3e3e2648ef69f1b 0xddc02f87410405 0x1f6427b84a901ee)) (q (w 0x4dc2804f918fd2 0x2d346f78f911f27 0x18c40ec8ef7076e 0x171c1f285770c6e) (w 0x4c00680170eca 0x2e741254f918fe2 0x12a44ad8df90fae 0x1b1c3628271095a))) (q (q (w 0x1f640a7801302a6 0x3ac2334f958fd2 0xb641a4830b1f2f 0x5540a785c50a7a) (w 0x1e2c2108687097a 0x3e660098017001a 0x3e643638a3d1f29 0x3e042b38ef707ca)) (q (w 0x108448e86a30c56 0x4c00b800d0f16 0x28f63f88f910d0e 0xea41db8f1915e1) (w 0x2bc63438155029e 0x1adc57884c31479 0x1e2c34b8421123a 0x159c0098017001a))))) (q (q (q (q (w 0x3e4431586871f02 0x18c251ec3e51dee 0x28f47cc863703b2 0x3e042b38ef707ca) (w 0x343c586970c56 0x3e443438013002e 0x171478c853c947b 0x3cba578c6310c36)) (q (w 0x2bc2797c38306fa 0x1a1c0aa814f0bf2 0x3bdc2648a3c95e3 0x24741c186ba947b) (w 0x10840d886931ade 0xabc6e38f0e9adf 0x35bc42889430552 0x3400b878d0bf6))) (q (q (w 0x1fc419e87d90026 0x26142b24d6f8fe6 0xe0c1be86270bea 0x35bc34c891d0d76) (w 0x131c265878b0842 0x159c51e87f30982 0x18ac7c886871f02 0x4c0068017034a)) (q (w 0x6ac0aa8151029e 0x3bdc25e83e50362 0x9ac7b18f588d77 0x6ac31586991756) (w 0x5540a78ef10d06 0x1fcc263878b0d76 0x4c00b800d1dee 0x1cf412f870684d7)))) (q (q (q (w 0x80c774897b1ae2 0x35741a885af01e2 0x17141cb89ad1802 0x3c3c0eb83990ba2) (w 0x18ac34e8931159a 0xf9419e87e90fb2 0x130428e86bb0d7a 0x17ec2b88ef70996)) (q (w 0x3400b826b0f1a 0x23ca135c7f30026 0x1e2c13587ef0b36 0x3400b87f3098e) (w 0x3e32135cef70026 0x96c2d543999ec2 0x2ec46e0459b91e6 0x166c42885ff1e1e))) (q (q (w 0x1f643c685170bf6 0x1e2c26584c107ca 0x1d942bb87f3098e 0x3bdc35d839904d6) (w 0x3400b862b067a 0xabc6e0459b8026 0x16be3718f0f0552 0x1cac4c3803d02f1)) (q (w 0x16c45c6834f1dd2 0x15942ae838d0616 0x17e430186df1756 0x5540a8869d0b5e) (w 0x13041f287e90fb2 0x9ac3b285770996 0x1a6448e86a30a82 0x131c3c584210b36)))))) (q (q (q (q (q (w 0x18ac19e83990fe6 0x4c00b800d1dee 0x9ae7c286bb0d06 0x106416e801f1b0d) (w 0x1fa43ec8997135e 0xfc77b88cb15ae 0xb7c2bb835113e6 0x4c00680170eca)) (q (w 0xb761f2826b0fbe 0x13dc251805d1619 0x232c1a8803f05ba 0xb7c0e58ad713e6) (w 0x3400b87650aee 0xf943f487d90026 0x72e13587df1dee 0x1a642b28f871755))) (q (q (w 0x2b342fc85fb0fce 0x132c7c188510af6 0x1a043c589250fe6 0x1ecc3f8829b02d6) (w 0x121c25184a7094a 0x53c009800d002e 0xf943ec815502a2 0x147413587df1dee)) (q (w 0x173447441cb8396 0xf947c9426b85b6 0xf2c58e41cb8396 0x1aac6e042dd950a) (w 0x1b844b586ad03b6 0xb6428b83850a4a 0x12f4042843d0eca 0xea4210846b0fb2)))) (q (q (q (w 0xb743c685fb0ade 0x3400b81cb0fba 0x11ac1918ee50026 0x1fcc34181cb0fba) (w 0x345cc878b1ec2 0x1e4216ec013002e 0x1b5c1388a5912f6 0x1dac04280b90be6)) (q (w 0x1a0c16e838b0d66 0x6ac0d2862b19ba 0x1e2c35e81cb0fba 0x5c00688511732) (w 0x2c443eb42dd8026 0x54c05c80cf1d8a 0x16743b04385829e 0x153c18e854c8733))) (q (q (w 0xe1434287d6863b 0xe1609b80f3019e 0x1f5a16ec2dd0fbe 0x3684227454f99fa) (w 0xbac235874f0fc2 0xb64329843f0b37 0x2ad429585270952 0x1da43ee87e90fb2)) (q (w 0x16be0098017001a 0x3da432784a90b35 0x8e435f8a710d9a 0x33c06587690b5e) (w 0x1f642ba85c70a9e 0x1fc40e587dd0fd2 0x5c006885105ba 0x2e9a2cdc0b90026))))) (q (q (q (q (w 0x21ec1bb85af8932 0xe34682841311be 0x1e3429e85c50bea 0x3bbc34382f50fc2) (w 0x32c05e8769194a 0x3400b81a5019e 0x1f640aa814f0026 0x16c605c87f10fd2)) (q (w 0x1b3425682930f65 0x55417a853d0b8a 0x1a2412582710fe2 0x27ba2e8c14f02a6) (w 0x17443ef84a505ce 0x1f5c344824b04e2 0x2e42cd87e50b62 0x5540a781530c56))) (q (q (w 0xb743f881cb0fba 0x1944360823c85cf 0x5540a78f6c8b37 0x5c00681cb0fba) (w 0xe6429c45b18026 0x1f740a7843b05b2 0x12944f385c50396 0xb9c3f285b10fbe)) (q (w 0x1fc40098017001a 0x17fc39b439985ba 0x25ec28b815904ea 0x16443c8878d129e) (w 0x864389819904aa 0x5440a7879300c2 0x1fc40e587dd0fd2 0xe642ba82e705ba)))) (q (q (q (w 0x4c00b800d10a2 0x3ca030c0571ebe 0xb9c0018061027e 0x1f9a001c2e701ea) (w 0xfc0cc8a990b22 0x1e4c3868219007a 0x3cc07a813f00ae 0x53c009800d002e)) (q (w 0xc3ee87d902a2 0x214417383991ebe 0x72c0098017001a 0x22dc09b80f88007) (w 0xe642ba85c70006 0x214416e87f105ce 0x96c009800d002e 0x4c00680170ec2))) (q (q (w 0x1862728a2c8007 0x72e2b38f811dad 0xa941588a570fe5 0x1a6410442dd849e) (w 0x15ec3f387dd0faa 0x21440aa81510ade 0x4c00b800d1f06 0x196c70b8f5885cf)) (q (w 0x159c2b781cb0fce 0x6ac0aa81510c56 0x5c0068f8310a2 0x315c36341cb8026) (w 0x1a943f487d90d92 0x21445cc87f10fe6 0x4c00b800d1f06 0x35d436f8b2e8733))))))) (q (q (q (q (q (q (w 0x376c15780cb19b6 0x1a943f487d9121e 0xe6413a827b0fe6 0x1fc467e87910396) (w 0x4c7c188511732 0x1f722d8c00d002e 0xf4c189850b08ea 0x2c5c0ed89310aa6)) (q (w 0x2fc459784bd1aea 0x5142d885fb1776 0x9ec13e82750f66 0x72c06987690732) (w 0x1fa43ec87f30d4a 0x33f43c880030fc6 0x3e0c4288b990fe2 0x72e0098017001a))) (q (q (w 0x35ea1ccc4751ef9 0x4c7c188510ade 0x16c60e5800d002e 0x2bc22e8ce830669) (w 0x171c3f286871e5e 0x2e643f8857b0c62 0x15942fc8f8310a2 0x1f9c34a84490ba2)) (q (w 0x5141cc87670b62 0x4c00680030fc6 0x5440aa81cb002e 0x365414e81208be7) (w 0xe2c4c58079089e 0x1e4c25e84e1198a 0xf7c1eb83e90a1e 0x159430d85f307a6)))) (q (q (q (w 0x16c43f386950ba2 0x42c0a283990ece 0x1f640d8815502a2 0x2e643f884490fd2) (w 0x5c0068f8310a2 0xc3f181cb0026 0x321c00d41b1885a 0x33f43c881b10397)) (q (w 0x6c60098017001a 0x15bc14ec0cf1bb5 0x21440d887df01a6 0x4c67e87911f06) (w 0x3d9a0d8c017001a 0x1e2c34b815502a2 0x4c00b800d0362 0x377411c8a7282ab))) (q (q (w 0xb7c57d89eb0ca6 0x1e2c1738cfd0f22 0x347c188510362 0xb72173c013002e) (w 0x16141118f810cba 0xb9c3f287610d2e 0x18ac3f881550ece 0x6c43c58cfd0f22)) (q (w 0x1f8c0098017001a 0x36e456441558006 0x1bd40bf846685cf 0x93c16e82a50cde) (w 0x139434b81ab01d6 0x18ac1118013002e 0x33f43c880030fc6 0x5c00681b10f16))))) (q (q (q (q (w 0x1e2c17381550026 0x1f8c67e87910362 0x5c00680130006 0x1a5c62841558fbe) (w 0x1084234817f89ca 0x340d8878b02aa 0xc3f18013002e 0xc42487f28007)) (q (w 0x5c0068cfd0f22 0x39d436340038026 0x11720aac5c51292 0x1b220d8c69308e2) (w 0x173c3bf895b093a 0x1174690836485bb 0xe6656e8ba085cf 0x1e322d8ca1d087d))) (q (q (w 0xb5c2b3856f0ac2 0x3e5a2f9c00305a6 0x101c5f145f5897a 0x1aee2fd8d708d57) (w 0x14fa135c4af04d5 0xc72360c0bf019a 0x2d5236fc7630eb2 0x16c17047138ff2)) (q (w 0x1cf6234843c8e57 0x2d523bfc68b0879 0x18ac2b38575131a 0x1ecc3448b548f67) (w 0x1a647cb47d98aea 0x238c25e8bbb0f1a 0xc16a82d30eda 0x17d437247e58562)))) (q (q (q (w 0xb5416986650d46 0x1f944af82b10006 0x129427d45f59586 0x6c627281b08fcb) (w 0xb9e07b805705cd 0xb5416982d108d6 0x4dc4c18ea90d2e 0x1dd42728d83097a)) (q (w 0xdec1c083870bea 0x343c49247e98006 0x1e4c14d80e90282 0xfac13c86b112be) (w 0x2e4c27f8a110eda 0x360c09b87e90ed2 0xe0431584bd09ca 0x1dd4001837b070e))) (q (q (w 0xb541698f970bea 0x17d43ba86970006 0x166433e898c84f3 0x1fa633f843c8beb) (w 0x263423c8b9910a1 0xb5c343859d087a 0xe047458d828ff3 0x22de001838706f6)) (q (w 0x804465c4c512b5 0x18dc27f849903fe 0x4fc1f58c0107b6 0x12a424c88ca8403) (w 0x18dc28084ff03b2 0x28ec38643db8c62 0x145c2a8870f01ee 0xb441e988ef0f1a)))))) (q (q (q (q (q (w 0x8043c9806b05a6 0x2e643b685c71bf2 0xb1c13c8b710aea 0xe041c38ea90e96) (w 0x1c3e3b0800306f6 0x1c3c31b8b4d07b5 0x15d46fc82c70e96 0x2dc45cc876d0b8e)) (q (w 0xe1c1bd838104f2 0x5646f043db8006 0x8ea387ca3504f6 0x149c27c86551f16) (w 0x232e38785c7156a 0x1b3432784f7089d 0x22da46fc5c714e2 0xf6c46588df0472))) (q (q (w 0x1db42e38df90402 0x21446c18b990aea 0xb1c3a5847908ea 0xe1c754827916e2) (w 0x806001837b0702 0xb4c35581350f25 0x22dc079800305a2 0xdec1c087611d52)) (q (w 0x10fc05c8003070e 0x18ac3fc87650402 0x9e45b882d505a2 0xdec1c083871d52) (w 0x26da100c7610006 0x21446b385f302e6 0x18ac5aa85f51012 0x3aa4168874b05ae)))) (q (q (q (w 0x39845b887690ec2 0xdec1c382790402 0x1eca1edc0030702 0xb5c4288d670d1a) (w 0x1da45b882d10e96 0xdec1c382791cc2 0x147412d80030702 0x8043b0823507b6)) (q (w 0x159c2d28d6687b7 0x9e45b8874b07b6 0xdec1c083871d52 0x8043b487610006) (w 0x80412c87908403 0x12b45ce844484b3 0x3bb438e43db8d16 0xf4c0ae824f0c62))) (q (q (w 0x193457d83670052 0x274c4f48263037e 0x1d942e38ab50d9a 0x1a2c169862b131a) (w 0xf6c600879300d6 0x1da423a8d8305aa 0x1e443ec874b1c92 0x1db416b82d10402)) (q (w 0x214413c8b711732 0xe041c38ea904b2 0x1c12131c00306f6 0x35640ae871d0bfe) (w 0x145c36686a90052 0x171c55a89d31666 0x16742c887650f1a 0x11d46c183db04c6))))) (q (q (q (q (w 0x1da43b68ea905aa 0x21445cc87d91c92 0x2dc416b82d104b2 0xe1c1bd838104f2) (w 0x8043c8874b0006 0x39243b4868b087a 0x9644288b990fb2 0x2dc416a82d105ae)) (q (w 0xdec1c0838704f2 0x80610087910006 0x1d8212cc4790879 0x8e435f42018402) (w 0x98e16f8ddd0a56 0x1c4a1edcd7b1bb5 0x90453886c702ae 0x17ce2fd85308b4b))) (q (q (w 0xe0413c8ddb16e1 0x17d6001838706f6 0x2eec59781db1ae9 0xc4c2fd8a4b0aa6) (w 0x28d42d282750bea 0x2e41ed87750d4a 0xb1c3a582d7088a 0x34c3b482d505a2)) (q (w 0x2dc45cc876d0af6 0xe1c1bd838104f2 0x8047a988510006 0x15ec18984aa87b7) (w 0x2dc47a988510402 0xe1c1bd838104f2 0x381c4ad45a58006 0x12d4250827704fe)))) (q (q (q (w 0x29c42228b9d0943 0x38343b289d30b8e 0x1a941dd85a50f1a 0xb5416882c70e96) (w 0x1db42bd80d30ed2 0xe0413c8b711732 0x2144001838706f6 0x3ca1ddc2011ea6)) (q (w 0x111405c8b9d021e 0x1da416a89d314e2 0x2e643b6857b01a6 0xdec1c0827916e2) (w 0x8047a98851070e 0xc1688e0d0eca 0xc3470781788b4b 0x114412881db0beb))) (q (q (w 0x1a9c5e589091bee 0x1694328864d0c9e 0x1d2c3c68e0d0eca 0x1db42bd82d1058e) (w 0xe0413c8b711732 0x2144001838706f6 0x35ec3b082011ea6 0xf6c3c883bb0eea)) (q (w 0x9e45b8857b0ec2 0xc1c3837b0702 0xeee1008f5310a2 0xf7c1eb8f2919d5) (w 0x15942fc863102f2 0xb1c3a582d70f1a 0x1a2c3c8865b05a6 0x1da434387650b8e))))))))) (q (q (q (q (q (q (q (q (w 0x1db4100857b01a6 0x2dc47a988511732 0xe1c1bd838104f2 0x2f620bcc1730006) (w 0x5e41898d3b0896 0x76c39987390e52 0x1d2c111890f04a2 0x171c6fc870f058e)) (q (w 0x1a2c3c886870eca 0x15ec06987690776 0x2dc45cc876d0402 0xe1c1bd838104f2) (w 0x5e67a988510006 0x14a100c4e300a5 0x3b34624427989be 0x162c33686b70d72))) (q (q (w 0x11421ddcc910c1e 0x355446c43db8c9e 0x371c13f86c68897 0x102c6e645a58e72) (w 0x146473385608d1b 0x128453846ab8afe 0x171c35289a51b36 0x1c4e05e86fe8943)) (q (w 0x31f400c800f1ea5 0x346c28984e107f2 0x236a394c47b0a1a 0x111c42247b3894a) (w 0x1f2c21a444788ee 0x1f6625485008f97 0xcbc30847f987ba 0x2841e180968c23)))) (q (q (q (w 0x114a404c1410787 0x2f438f48b7898a 0x204412d88d89197 0x23be063894e91bf) (w 0x220a48ec1651021 0x253c4164985810a 0x247605c8157123a 0x1a642ad83cb08b9)) (q (w 0x1a1c48e89628ab7 0x8646c5491d9106 0x243c4c882a504e2 0x3dc3e9805f0f62) (w 0x20440b2882d18ba 0x26144378157026e 0x220c48e8469114a 0x258e74e8bac923b))) (q (q (w 0x261634c832f14a1 0x27a621084df18e9 0x1dd405b8a550209 0xccc6fd88be816f) (w 0x2e241788aa5016e 0xf140d381c70392 0x1a2c231846102e2 0x22cc0ab865b0cc6)) (q (w 0x27a4210803905b2 0x37ea05bc4210882 0x55c49b88bf1d9e 0x41616c88b30842) (w 0xde41be84ef08c1 0x41422083050cb6 0x2de01c8421016e 0x41609188ef0fa5))))) (q (q (q (q (w 0x1dd2331c15717ce 0x414058849100a6 0x69c0e381c90cc6 0x196c345882d02e2) (w 0x1104210803902ae 0x189a05bc421016e 0x8642c5809b03f2 0x22fc0b985650ac2)) (q (w 0x195428a851704a2 0x15c02f85290f62 0x116422b813701ee 0x28c3ba410585b2) (w 0x2f1c0ed83330e3e 0x94412784671e3e 0x229442b84ef026e 0x195428b88bf0d32))) (q (q (w 0xb6421081570a52 0xe8c1cd81050072 0xc14452837906fa 0x11ac234886f154a) (w 0xe44598157016e 0x20fc123882c8073 0x220c01c80b78172 0xe6408891d11be)) (q (w 0x1dd410480a91aed 0xda40168045030e 0x11ac34c8b590652 0x4162b38aa51d9e) (w 0x2eca0b8c13f01ed 0x2dc21f41878d16 0x264205bc8830072 0x1a0c41688db0d86)))) (q (q (q (w 0xd142808b490d16 0x1c1a0e3c5270a52 0x76c3578727054e 0x71c32a851704a2) (w 0x233407980f70172 0x22cc082886f178e 0x11ac23488a502ae 0x220c4088039016e)) (q (w 0x71a0e4c8df123a 0x3cc07b86550172 0x21bc0ab81c9049e 0x2dc23488a508d6) (w 0x204401c81051166 0x72644188df123a 0x94438f80bd1db9 0x2e40e386550a2e))) (q (q (w 0x215c78f80f301ee 0x55c0e4819b178e 0x11a4452846b10de 0xe408288b3016e) (w 0x220c46f891d1022 0x2dc23488a5026e 0x9f412040399106 0x10940c340b7818e)) (q (w 0x61e0948452820b 0x66e0d9804101ee 0x9d45ec81c78e3e 0x76c05e80cb04f6) (w 0x243c128894f1322 0x233412a882d0446 0x30446d815710ae 0x237c01c88951106)))))) (q (q (q (q (q (w 0x391469440399022 0x12e20e4c6811da6 0x137c08b424787ae 0x12e6194874688b3) (w 0x1102107c087041d 0x198e345842501b6 0x1c1e239859f1259 0x1d1e0dd81b90481)) (q (w 0x140248ec67b1d4d 0x39c2496c4a516d2 0x165c32549378bce 0xc8c00749e98bbe) (w 0x267c4ed49ef96ce 0x1a644dc82090f22 0x1a0428c82f91b3e 0x159c53087f51db2))) (q (q (w 0x3b6458e88168413 0x114a17cc62b0af6 0x10fa4cfcb9714ea 0xfdc6f549b985f6) (w 0x7e404649db8802 0x27ce33f8efe83f3 0x207251ecaed1041 0x32c47444a519a0e)) (q (w 0x344459686de94af 0x29662018e928dbf 0x39253ac4cf09fd 0xffc6f54a858012) (w 0x4d43cb4ac387ea 0x3ae4097851313b6 0x9b42aa81b0959b 0xafc28841b18cde)))) (q (q (q (w 0x371c25b86c495db 0x1dc415982ab0b4a 0x1cd635283770e6a 0x37aa3b8c3170699) (w 0x15a45994af19872 0xca451e4b0d8b8e 0x278c4144a3d8616 0x2d9e52d82c49623)) (q (w 0x3c125b4c67f1dbd 0x184c4e84b898cfe 0x238a4e8ca5b052e 0x17e449c4b99898e) (w 0x2e9e1fd8bf8973b 0x24a610680ef1251 0x12e46b582f11bd5 0x3b425d5c421130a))) (q (q (w 0x2eae2348bab010a 0x3d1c22c80a90881 0x1fd46cf8a0b0f22 0x1a6428c89850d0e) (w 0x11a45d58eb71562 0x19e25d5c5670842 0x2a40568461091e 0x1a6434384210882)) (q (w 0x1a6430840ad8a32 0x2ece2ef8d288c23 0x18446f58be39e32 0x367c5058791015a) (w 0x15ec28c87f5104e 0x1a1c2b388171d6e 0x5c43cb4c49810a 0x2e065c0805700d6))))) (q (q (q (q (w 0xf4c2048ce50f2d 0x1fd458e84bd1702 0x31245588a611da2 0x3dc1a384fe9703) (w 0x31265c0846b102e 0x12b422280d90f6d 0x20ac2e286a50d8a 0x247e343891f0a6a)) (q (w 0x312626781371891 0x20b2118c2311b7d 0x1e440ca82311892 0x1fd44138d9f1416) (w 0x15ec34c85190d0e 0x11ac40b8eb71562 0x159c21087d71702 0x261426f8f469703))) (q (q (w 0x209c76c8a6105f2 0x2e0440e84691756 0x314c49942f98842 0x3d1c22c82790882) (w 0x1a643438421130a 0x189c0d682329267 0x123c7ae85650cf2 0x108466780530666)) (q (w 0x1fd20d6c37d0d32 0xc0422180351706 0x108405681ad0f22 0x1fd20d6c5190d0e) (w 0x2e0629a848f8b0a 0x1a1c21081ad1e7d 0xcbc247855a835b 0x6b628c8421035a)))) (q (q (q (w 0x123e41384bd1ded 0x1adc33c80b50929 0x8c40b1853b1e32 0x156e2c285190d0e) (w 0x4dc4138c0d1059 0x1084789855a9707 0x2e0c2c285190d32 0x11a440e87d7091e)) (q (w 0x282c3c8846b102e 0x161428c81ad1b3e 0x133c48541ad8fea 0x156e40e848f8562) (w 0x8c4416890b88d2 0x282c3c884210d32 0x1a1c2bf81951b3e 0x2e0e3eb8519035a))) (q (q (w 0x2b440e8f19123d 0x150428e8b831266 0x8c441686110c56 0x282c3c884210d32) (w 0x1a1c2bf81951b3e 0x1fd43eb8519035a 0x2f8464c8336815b 0x6b61e781f8832b)) (q (w 0x1740fcc05b0e01 0x3adc2028ed88463 0x205c2bd8826879f 0x24ce0b3875a923f) (w 0x37aa5c1c4cf09f5 0x1aba5d5c3f11ad6 0x3126128824f0e4e 0x1e5c628c05f1ba1))))))) (q (q (q (q (q (q (w 0x31d64e48c6a98af 0x2594658c2b11285 0xef448088f6998b 0x108422e4ccf8782) (w 0x2bea66dc69308da 0x3d746484ceb8a2e 0x343e0778ea099fb 0x1ac43078d8519f9)) (q (w 0x20a452082090ace 0x4e453a4cfd93c6 0x4e61e984090f2e 0x207432485f90dcd) (w 0x159c3fa821b111a 0x290419482f90412 0x20a47688cfd105a 0x223440e813913c6))) (q (q (w 0xbe410485670436 0x20b452083290fea 0x278c4148ed119fa 0x39ec79e8dea8273) (w 0x1f5c4948d0f174e 0x290410481390ace 0x3ae209cc9e31052 0x20a4520881d08de)) (q (w 0x1f5c494420993c6 0xb2601382c8911b 0x2e9c73d8ee31bd5 0x17742ca888d1a1e) (w 0x2592446c6810fae 0x2bc253ac5f9168e 0x29042378eb9195e 0x295a67ec9e31052)))) (q (q (q (w 0x133c3704a578d2e 0x3362687c6d30d46 0x29d46878621094e 0x22343eb8a57105a) (w 0x21440c8cfd103a 0x1a044f188291482 0x20b453a86e699b3 0x336666c8dea9a1f)) (q (w 0x133c4168ee7176d 0x18840998a11097a 0x21440c888d0fae 0x1a044f188291482) (w 0x34844928d0e9a43 0x29041c18681111a 0x32bc66c89e31052 0x3a12446ccfd103a))) (q (q (w 0x4cc5084caf8d2e 0x336609789449423 0x2236446859d0fe9 0x133c67ec13709fd) (w 0x348670c84349a1f 0x14642c181f30ac1 0x188c31386990652 0x188e2728bb683e7)) (q (w 0x108440c8413141d 0x283e4f188291482 0x283a6b3c4cf1059 0x283e330866f1942) (w 0x3cc06486210da5 0x283c40e846f159a 0x19bc33084211032 0x283e4f188291482))))) (q (q (q (q (w 0x51461c8a6b1bd5 0x20a4520846f1d72 0x251440c4c3993c6 0x11bc5668cdd1943) (w 0x30e44f188291482 0x20a45208ef9159b 0x123c4164c3993c6 0x283c6f58ae91adf)) (q (w 0x20a45208c39103a 0x2edc4164d7593c6 0x1a5c7ae8bb49b0b 0x18ac1948a3d105a) (w 0x29045f08d6e9b7f 0x20a461c881d1aea 0xe0c3598dbf13c6 0x278c4148a411aea))) (q (q (w 0x1b526bac88d103e 0x23ac6dfc2990bde 0x20b42fc8697143e 0xca44108a3d1246) (w 0x207c09c87d70616 0x278c4148a41111a 0x12f42678d84947b 0x36164f188291482)) (q (w 0x16a403589c70f2d 0x1b541ce836306ca 0x361450886211a6e 0x223451e83790c56) (w 0x29046ba8cdd1032 0x278c4148c39103a 0x7f46c58796938f 0x17e4318863307d6)))) (q (q (q (w 0x17142f788eb143e 0x28440a687b70daa 0x1a6422e84bd09de 0x283c09c87d7138e) (w 0x337440c837d06f2 0x20a461c881d1482 0x13be6ba8a3d13c6 0x26244758dbf1eb9)) (q (w 0x25944168697143e 0x4dc56e86df0bf2 0x208c40988210a2e 0x4e419e84490fae) (w 0x2074315888d103e 0x13bc23588191872 0x4e64f188291482 0x1e5c0a08a1d1a19))) (q (q (w 0x284427f87b707d6 0x1f5c09c814d0c56 0x30e440e8137111a 0x2904277846b1032) (w 0x2b4a2f7c9e31052 0x3dc0798253007a 0x133455e8377054a 0x344456e85ef097a)) (q (w 0x11ac40c88231026 0x13bc09b81390d32 0x20744f188291482 0x2074247882d1872) (w 0x168c04841399872 0x168c66b40918fea 0x2b3440e44ef8812 0x2074237820915e2)))))) (q (q (q (q (q (w 0x8264f188291482 0x4cc132894512b1 0x7dc10487d70f6e 0x1ac45208e7d15b2) (w 0x4ce4f18829105a 0x394436a8eb11d49 0x1f5c14789711bd6 0x2b6473e81f70266)) (q (w 0x20b44f188291482 0x209a099c139104e 0xfec2f181390122 0x290441681331eba) (w 0x4e441389e31052 0x4ce6ad84388123 0x2422f7c21f1b15 0x82404884cf158e))) (q (q (w 0x35bc30a8e7c8123 0x290409c88270122 0x4e610489e31052 0x290409c84eb1add) (w 0x24410489e31052 0x18542758e7c8123 0x8262bf86108273 0xd22304c6090dc9)) (q (w 0x132c1ea86e10766 0x132c1ea84fa8767 0x14642c28d9e8c23 0x33416684348dbf) (w 0xeb41b380f305b2 0x24b45c98aff07a6 0xeac63b46e1894a 0x13fc20e84531af2)))) (q (q (q (w 0xcf461a8f1f0992 0x206c52084811056 0xec588869d1046 0x1b8440c448189e6) (w 0x208c235832b0b46 0x1a5c6b746e18076 0x1b96027804b08ce 0x2ec446c4c31b0d)) (q (w 0x1b9404f81410f6e 0xf9c1ee83d50f2e 0xec411881307a6 0x1a5c5bc4945897a) (w 0x25c03b8d6f12e3 0x17c3cb86e50282 0x140425687b701ee 0x3c7c25e87d7128a))) (q (q (w 0x3d746b7494581e6 0x27c05086e500f2 0xf4c25687b70282 0x2fac27f84fd0f2e) (w 0x205c2418421128a 0x86c279869d0dc2 0x2d22372cb110902 0x26c0a080e50106)) (q (w 0xa340d18087041e 0x2400884ff07a6 0x2ac5b140838d06 0x359c043c69712e2) (w 0x24424186830137 0x13cc588869d0fae 0x1b94415420f897a 0x83e0318481041e))))) (q (q (q (q (w 0x205a372c0630dc9 0x1b824a2c46b120e 0x120a370c48100ca 0x1b943cb86e1128a) (w 0x12042798b110d3a 0x2fac25e809a8dc3 0x1a0c04888170fae 0x18c10780828137)) (q (w 0x86c3eb809b0f2e 0x20ac04884830902 0x2c4434e84f30dc2 0xe847ae8ad88107) (w 0x20f44888b4911d6 0x1a0c5888a410fae 0x209a04dcc3f01ca 0x83e0488817181a))) (q (q (w 0x44107809b1059 0x7ec4dd409b8012 0x23ac1e086f303f7 0x25c1cf8077081a) (w 0x119a107c141013e 0x18c107804f0096 0x25143db87970432 0x260c28084bd095a)) (q (w 0x11ac415881707ca 0x1a5c3eb809b0842 0x13e041882709e6 0xe6404dcad301e5) (w 0x129401d88231026 0x206424180911056 0x1a740418827009e 0x326a027cb1109e6)))) (q (q (q (w 0xc9c24d40838666 0x364222420f80ca 0xe6634382f5084a 0x20b21bfc21f06fd) (w 0x117c34b84bd11ca 0xcac048882b08c6 0x1fd2240c42108d6 0x250c40e8965109a)) (q (w 0x1a6441682b1091e 0xcac048882b0d2e 0x20aa240c481008a 0x12f424dc09111ca) (w 0x205c235848100a6 0x4dc2d846e18842 0x3d740f482f1103a 0x120402986e1105a))) (q (q (w 0x108440b846b0656 0x1206272850c83d3 0xb4a370c0df1df9 0x336c6648c850152) (w 0x213625e89a88dcb 0x110434189471055 0x6fc29549458842 0x125405883869353)) (q (w 0x271e21089ef05ee 0xf4c3cb81470a15 0x205c1a6834900be 0x1184029830b138e) (w 0x196c32e861905b2 0x1f5c2ad8441087e 0x278c41482f90842 0x2f1c1514a0f928a)))))))) (q (q (q (q (q (q (w 0x4bc508c3771e3e 0x238c28584dd09aa 0x28c24782b1103a 0xbf41788f49102e) (w 0x208c409843f0736 0x196c029838d0fae 0x1104341882b128a 0x277a17ec421141e)) (q (w 0x1fd402f8797028e 0xe8c09880f900ae 0x11824a2c0b90736 0x1186415865b128e) (w 0xbf44a28357087a 0x24fa4a2c4210ab6 0x1186210809108c2 0x11862308945102d))) (q (q (w 0x156c1ab83a1193d 0x25924a2c4610f6e 0x238c4a184bd150e 0x300c243873493bf) (w 0x39b44138bf113a6 0x208c409814513be 0x145c279838d085a 0x1a9440f80831042)) (q (w 0x156c7a389451056 0x7a41be842106f2 0xbf423087b70dc2 0x1e5c4ed89a088c3) (w 0x12c079812f026a 0xdf405c86e1008a 0x128473688268ab7 0x207c17c88231026)))) (q (q (q (w 0x156c630882b0f6e 0xdf421083791e8e 0x20a417e84610152 0xbf405c8ad513c6) (w 0x1184745881c88c3 0x2a12230c2fd0172 0xdc24a455b8022 0x138c6f54037887a)) (q (w 0x2e4635473589be 0x2b54285494585fa 0x209c15886ba9343 0xd4402f87970816) (w 0x208416c89a107a6 0x14c32d8699087a 0x25143db86e103d2 0x1184247881d0e6a))) (q (q (w 0x20a417c82fd0172 0x1d8a17ec42113c6 0x4fc48341f983f2 0xbf648582fc88c3) (w 0xbf441684690901 0x2b62240c12f1e3a 0xa6441388eb1a56 0x1a0c49288170156)) (q (w 0x1f5c256882b0122 0x120417e882d0d2e 0x394c40b42998f6e 0x1aee3cb83d30616) (w 0x37ac485c6b71769 0xfe45d58405128b 0x14241de81470d76 0x11a427285bd0a1a))))) (q (q (q (q (w 0xbe417e882d0d2e 0xbc44e346bb9622 0x1b84220843f0cba 0x11ac59081e908ba) (w 0x1a5c21087d7067a 0x1be24d0c2fd105a 0x380c07b49c79a06 0x3ac0518bc701e6)) (q (w 0xc045a449df9026 0x10b44ef4a0f8d0e 0x268440b810b0902 0x2d2432e86ee947b) (w 0x1d8c118834d05b2 0x208c40983a9078e 0xbe417e882d0d2e 0x3f2542c30b1622))) (q (q (w 0x28c5428deb0d6e 0x119c37089a1102e 0xbf44168697147a 0x50472a4a858842) (w 0xa5c03e8125069e 0xf942e389c711d6 0x1adc19b8c91104e 0xbe434b87d70706)) (q (w 0xbf44168c3f1056 0x205c35d881d1622 0x283c40f830b1342 0x6e40ae407d8dc2) (w 0xf942e385270c6e 0x248c54c81df0c16 0x208438e87870a2e 0xea4197872f0ebe)))) (q (q (q (w 0x283c40f807d1bd6 0xc2c5428791003a 0x204c3708a3d08ce 0xbe434b84211046) (w 0xbf44168c3f1056 0x205c35d881d1622 0x13c3fa407d9342 0xbf44168051009f)) (q (w 0x119c02a804e8373 0x1f4027c0530372 0x20b424086970842 0x1f635d881d05fa) (w 0x20b434b8421009d 0x179c32c404f85fa 0xedc59141b996f2 0x18c402f81d9169a))) (q (q (w 0x171c4c1834f0c6e 0x1fd40dc882707ca 0x1a5c3eb88231026 0x120417c82fd105a) (w 0x2b440f86bb103a 0x205c18583371622 0x42c4ef40ad86f2 0x1f402780ad08ce)) (q (w 0x108421689a1102e 0x30fc41584810d2e 0x1aec40e82fd105a 0xbc4370843e809f) (w 0x1f640b81e908d6 0x1c6c3cb80a319c5 0x3dc05c801f00be 0x13a403e8bc701e6)))))) (q (q (q (w 0x12a424c804f1eba 0xa640858c3f1056 0x204c24086bb103a 0x13e17e882d085a) (w 0x262203ec67f04b1 0x1ac4379826503ee 0x31543728b8e815b 0x142a0dcc42108da)) (q (w 0xf545ef41d98286 0x99634180ac84b3 0x1d8a0fac1f50119 0x189a14cc0bb0462) (w 0xe8c181462783ee 0x171c0e246598066 0x1c246ee41c5903e 0x1c4a384c2df0b8e))) (w 0x7138196 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1335409),(2,1062977070777794597),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,98967322140813),(27,340322912878047118435229522254512094617734),(28,139649050722388),(35,9187519004480523280552),(38,13825794191),(39,968391029953372212),(41,9076798002144061571207),(48,9408947486809692741782),(62,1121513419298119876),(64,9335065933273679994964),(65,8523368657784918950023),(66,125908511531209),(67,77078356151944722050113698),(72,139101711269940),(77,1842018981268160518),(85,9408979023553701060770),(86,9408979023553902657698),(90,12081062043),(91,68723033800733),(96,139102516093015),(97,50583239565331),(105,66527433515093),(106,1139543212245557417),(113,64383048432322900221247622),(115,76776124611458376775385220),(118,4990042282019735149658621567631494),(119,139100905914530),(126,1126021967331434643),(129,1031448024021803156),(130,972894630655205523),(131,1098997070629601427),(134,9408965512753544028359),(139,9076798003793396162710),(140,9335088446317437706327),(143,1139537711398051893),(150,9408979005406859501621),(153,7383104138712711135512219638857748),(156,1148557009375387855),(164,247607957346947703477347958790),(165,32040223829836485148057604),(166,1148557008704086178),(170,623994324093485889499943641210),(174,1315079681447600132),(175,1315106069726666756),(176,563017029469773901),(181,16979255381),(182,851279296895164548),(183,9408920465212465315952),(184,6509699080),(188,80273342496881),(191,77077323008161510291816582),(192,74357719601440902301991080),(193,574473697957081921931403395206),(195,47833453944865),(196,436895898468458528),(197,9076870068535266394199),(198,1130534363857469609),(199,77078245480481431196590214),(201,572019281995743291),(202,5172623584951930333818784113606856),(205,47832983986183),(208,37480611392548597035008028),(212,1031443076219117701),(214,16040190086),(215,5839044670),(216,42374233867021091497122782124558704840),(217,5838544903),(218,102266259734690),(220,1121518367436087458),(226,4624884620054569086410611394773012),(227,252566064586048164061541187588),(228,5132046388157954955017207665983657),(229,702641815212294197),(234,508963937866604583),(235,57181517258799),(236,8302034751047790207121),(240,3355828239),(244,7933059317380843896884),(246,1144046262788145329),(248,40546078788252476667766519494666854548),(249,76775645059170552631640265),(250,113262516625542),(252,2150158270771006149771421127090180),(253,5172635966768994041551097521520782),(256,74357239914028594649227399),(260,1085494519158989007),(261,76473560957520559727706257),(263,69218862422775455957721223),(275,29139474219027),(280,1787969188669833225),(281,102266662445202),(289,56630687899710),(290,1026930677142986857),(291,20605326109423714648438051064108302364),(294,9335151512112833798312),(300,53331616145440),(305,309517654655852341341196984373),(306,9408979023552426188962),(309,563012081533165641),(310,1130525566757953671),(316,74357239927539943622721671),(320,119860593524904),(321,1004359347591594057),(322,103915996954786),(325,851279847053607069),(326,1139544862317985954),(327,1139514621251829917),(328,1121515617717125216),(332,2150158270771006149771421865385993),(334,56080932184117),(335,1080922741421121609),(337,1842008532686258180),(350,237576),(355,80273342496835),(356,262473514794756239832910438421),(357,262474421489161483201370275844),(358,32039670540121858879045636),(359,70126147096801536703266948),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(366,170159961016954809447304348015367813546030),(368,262470492295739760873408970758),(369,9408961008055076266199),(371,4990007617582793550699446296911904),(372,71637415024765417651994760),(373,11953868503918762827780),(374,30225949719762040749342724),(375,802216581217963559589350285382),(380,7933059317379904643124),(382,968391029953650740),(385,954875284611965060),(386,1026932878649892996),(387,1026937276696404100),(388,1026937276964839556),(397,6912925703),(398,807170154911494033511581073480),(399,12027736546106405347334),(400,12027736550504854511622),(408,38387859393796452441759781),(410,963883583378350214),(411,1035941177416278150),(412,1035945575462789254),(413,8892402623947866505385),(415,3911101603528149843988),(425,1148538315932745878),(427,1139534415213011140),(428,563017030140862524),(429,123155772080181),(430,12684009492),(443,15053020595190753755202),(445,923326993851793540),(447,1085498367919530129),(448,932334193106534532),(450,139099160453205),(451,986377388634980484),(452,1139534415213011077),(453,119860593524899),(455,3837287601237500936200),(460,1031441426146369683),(473,38387896246746154290192452),(476,38387453479846891496267846),(477,9408924972110560174242),(481,7637744768020833730696),(487,69521536604025633131798580),(493,8255103046),(497,2679079),(502,2271892346101135253292025345753104),(503,2271892347914856037619194541916176),(526,6308945939),(527,14757823148216879308818),(533,1139529467276329148),(543,118761551593620),(547,9335174029560744943764),(549,139654620708951),(554,1148554810352263394),(556,9076811514592278274198),(559,999917878962077846),(560,6510157841),(562,1013428127551529110),(574,4612176961917619044372),(576,968391029953036321),(581,441403896880578610),(582,999917878961823879),(583,1040481),(585,139105000104165),(587,123314344747336099095494722),(589,905322489671565364),(592,314474553079791146386330239005),(597,572014334193623110),(604,72846304040972139433107652),(605,2515281262251981731506388558430236),(617,1085493417432424617),(630,1099005867796832419),(631,1085498365570261137),(653,15436906723),(655,9335065929974206136480),(656,3726688205987186515988),(663,1139538814198841509),(664,4058752127208774099017),(665,119860593524843),(668,1062977070777794724),(671,1823994134176776196),(673,4095650118955552137298),(675,4501505510174120886311),(679,1335348),(680,468430992672292871),(682,1076488417469587590),(683,68725315903517),(684,1085498367650930864),(685,98966516703367),(687,1071984270166769830),(689,9408924972109419585698),(717,563017579627978772),(722,556722723944823243670832252445381093605405),(727,68726725288027),(728,118761551593504),(729,4169432579004298559535),(733,810695767387422740),(734,9076811516241478590662),(735,468430992672546863),(736,7969898772232433369169),(737,4169432579004164341805),(744,8301998713454074265734),(747,277331515718200808123054522372),(748,13429788193594314162220),(749,307042076882518952194490089516),(758,73753035317191154129543332),(759,1085471976418680977),(760,1135039063399366828),(761,38387564205356127328329801),(762,144296673057056455053620468518749787709446),(763,1135037413527748780),(767,508963939410526255),(772,110621398517234025747955790),(773,13503584177088541343790),(774,481942341511979081),(776,572010485164662857),(780,1103503968993730758),(784,139100904914972),(785,77078356133924276428005582),(786,1080995317645164718),(787,1144046262788145343),(788,1144045712428351662),(800,46733808074805),(812,116561655931021),(817,118761551470739),(821,30830486416546749686530052),(824,1139514071965794452),(827,6375858196),(838,132506252411025),(845,56631157776391),(853,72846304058976641062584484),(854,8523595835),(855,1324114369768120326),(861,1013428127954010164),(863,4612172464368527114300),(864,1824004582758588422),(872,74961702850856957378822289),(874,16980476092),(876,6510272582),(878,3394583752918373408805),(879,1040457422433755271),(880,7859123709654858776628),(882,75263823593770421912248452),(883,8523726945),(890,140203706269886),(891,1103494072113733764),(893,1751936540138848260),(894,1040422),(895,1769950938648330244),(896,1787965337157812228),(897,9335174031760842072232),(898,1751958533056086060),(899,1139547611097391305),(900,37783101295547712356818964),(901,3984965149814021595204),(902,21763099804354644795244548),(903,563012082606710829),(904,544994385696727110),(905,1769950940997263366),(906,477429394961874964),(908,9335137992516583399625),(909,207993875794555023565875363844),(911,30830043577577798159613956),(913,3350821),(914,3186983),(916,1148554809278275744),(917,262470492295739760873408970761),(918,3350823),(919,14352044320389790793794),(920,14499618272979467206722),(921,1783483730447679532),(922,8302039254097393516596),(923,1819512527466643500),(924,1842030525603495980),(926,9003024536098215444676),(928,3350833),(929,32038784983802034472189980),(930,13503584177088541343783),(931,29140346839060),(932,72543851193610551338541168),(933,80273342496875),(934,14315123807345938309124),(935,3252549),(936,18611402971251436539972530031500501053),(938,2679109),(940,3252551),(941,8449626716386238996644),(943,14942340130748496445506),(944,92368775725188),(945,14610298737421724516418),(946,1026900988382969956),(947,900800198816596040),(948,954843394345042004),(949,1139528917520556180),(950,1134987379439861884),(952,3837386678229943779335),(954,1143994578694602878),(958,68725584339004),(959,972894631594852533),(962,1080944183911415920),(964,1652879341253935148),(965,963850593599782998),(966,1035908187637710950),(967,1008886589873487968),(968,810728206269186100),(969,657604719426961424),(972,1139529467276443844),(973,1139534415682822360),(974,508967238012477517),(980,8560262142083443753095),(985,9372080965826292457557),(988,68725987065885),(989,30830043595596044959793156),(997,31435797966661147733557284),(1004,563003285104599072),(1005,4899184657),(1010,563003286044188752),(1012,1121515068766961860),(1013,119989097659022580941733892),(1020,563003284903239712),(1028,7637744766371566289032),(1034,170158797597617918186886011465999340421166),(1042,14647097636781151133702),(1048,3837377668281373466660),(1050,1117012568181407864),(1052,9408852910117267865652),(1054,140204712829101),(1055,11073396756),(1056,9335178535360402325708),(1058,9335133490566424862868),(1059,508963938873499696),(1060,1040437),(1062,14966071388),(1064,1116972980930379896),(1066,631418940649680115974363865140),(1068,9408924974859943280809),(1075,56630687973383),(1085,123616465476733269268643844),(1094,2150175607069564678944537427623940),(1102,572025878461669447),(1109,572025877991931983),(1115,53332153065542),(1121,68723436593188),(1123,131948576833616),(1125,252559717245803276298761584644),(1127,7181320242),(1134,10940022939),(1135,17046683768),(1136,5704687648),(1137,69827377741886),(1138,8523849822),(1139,6308946005),(1140,563009333223923780),(1141,140200551743650),(1142,6198808639035943952437),(1143,3557064733),(1144,108313439240333),(1145,136904768676053),(1146,5704745013),(1147,9408812373322977894598),(1148,57181517430822),(1149,8523849825),(1150,1319061),(1151,125351507066948),(1152,140203706269907),(1153,2150168177918503742550628840783876),(1154,8043501078399339872396),(1155,4899209233),(1156,1007678),(1157,77078097879507244292989134),(1158,6308945971),(1159,507957),(1160,140204713017557),(1161,631425892895669301145259712660),(1162,69827377725500),(1163,8523538514),(1164,8523538517),(1165,7969952822025367494789),(1166,139104663568484),(1167,8855337974270226407476),(1168,9335115469570778382486),(1169,495453140528439366),(1170,140204713083068),(1171,2271904730338006202848682145497134),(1172,1139543212245262498),(1173,17114833077),(1174,563003285440143392),(1175,1121531562716569813),(1176,4464621033075656753200),(1177,8449626716386238996613),(1178,74357498236005668642955430),(1179,8892375591354986004653),(1180,69827377872990),(1181,69826371108951),(1182,7933005284632488460420),(1183,9002984002601856114889),(1184,508966138500735047),(1185,69827377872958),(1186,5172623587974540044265836988760116),(1187,14966317181),(1188,138554573168781),(1189,8486529217774857560160),(1190,102266461036706),(1191,3557064724),(1192,972894631259349140),(1193,1139548161054310509),(1194,139104396026044),(1195,1139547061610004600),(1196,139104663273524),(1197,262470492037476332793191841836),(1198,139104999874748),(1199,16980590773),(1200,628950012817080541043446350025),(1201,74357498236005667501834391),(1202,8855473082259450224692),(1203,16980517037),(1204,1148557008704282786),(1205,572019281996005438),(1206,1139529467276443796),(1207,1121530463204942039),(1208,9408924967162288111778),(1209,7969952819276588228755),(1210,1139534415481462938),(1211,382843355748802580),(1212,140204712829116),(1213,4026966036),(1214,68723033743380),(1215,563012082607030332),(1216,8560320698775009566884),(1217,508960090515644448),(1218,8523409190731657134287),(1219,4161183782),(1220,1148557009711120606),(1221,745559),(1222,623995533130310267332200071364),(1223,1139510223205400738),(1224,4026966052),(1225,262474119257666047147497807878),(1226,37783101313563761207377956),(1227,454914145604223049),(1228,108308070047826),(1229,76473561146694288360972489),(1230,9335097462319832735908),(1231,9076843046387409731671),(1233,123156577378391),(1234,69827377856604),(1235,76473634987712128990462130),(1236,3984965149812410785837),(1237,1085498367650955437),(1238,508960090381426720),(1239,454914145604149268),(1240,16711860310),(1241,96767761178685),(1242,72846562326915467196104877),(1243,434214),(1244,1031443076219510932),(1245,1148555905367113890),(1246,69825498636358),(1247,4868332964281059952614886513688712),(1248,103365905481781),(1249,846763051944345621),(1250,16711843924),(1252,98966516178965),(1253,17047691390),(1254,414377898519330836),(1255,103365838430368),(1256,5111763977345377460462385349542045),(1257,563017031214735452),(1258,5839167558),(1259,8412616116498780954676),(1260,563017029805252677),(1261,8302016732799110881332),(1262,5704687652),(1264,16711745608),(1265,16711581748),(1266,544997683828957251),(1267,563009333223923732),(1268,8892362082205639770281),(1269,37783101295547712356819004),(1270,10804690952),(1271,8043748802220925706402),(1272,50583239688245),(1273,1121516718235754692),(1274,1067450426050068584),(1275,9194176532),(1276,16913473660),(1277,382843355278901268),(1278,7379454296350136172576),(1279,46732801359908),(1280,71333560125763489279221905),(1281,6510256181),(1282,900799097895395409),(1283,92368641007625),(1284,16710901845),(1285,8560329707623531487365),(1286,69825297104947),(1288,262470492037476336642019295250),(1289,122602056810525),(1290,50583374045237),(1291,563003285574426677),(1292,572025879736918108),(1293,13355376725),(1294,1220640),(1295,1148557009711120574),(1296,1564839),(1297,562996686222671901),(1298,131948576833584),(1299,1139540463466348708),(1300,29139205685253),(1301,1315079681447600149),(1302,9076811516241478590614),(1303,62870636653085369849487502),(1304,68725651243059),(1305,563000534983155732),(1306,563017031214342189),(1307,68723033915421),(1308,8389042205),(1309,3557031955),(1311,9372026963314640625769),(1312,1139528365549494324),(1313,69825901289545),(1314,495453140528291910),(1315,495453140528324678),(1316,4169432575156477370376),(1317,572024230469492830),(1318,562996688168656916),(1319,32040297616812779986280454),(1320,1008905278752219188),(1321,9076811514592278274246),(1322,1013413280788676748),(1323,9408979014206107541666),(1324,9335137996364336988305),(1325,103915527094429),(1326,544996034964398118),(1327,314470321470415540720478142508),(1328,8855464075059792781364),(1329,1148550411634647238),(1330,8523849815),(1331,123709957996689),(1332,4686026999605779816518),(1333,1013428677173125280),(1334,8892344072205848141984),(1335,1013430327178879136),(1336,563017031214735420),(1337,4612194982366663966756),(1338,594280437793160743656610455604),(1339,56631157776457),(1340,1148557009375502524),(1341,69827377684542),(1342,9076843046387410083975),(1343,9408911461310067622054),(1344,9408879917970197176486),(1345,508963937397014545),(1348,8892402626148500578480),(1349,1085495069048594558),(1350,8302021240249378193558),(1351,9408852906269715513494),(1352,70126220906302428157116551),(1353,4990042282019735149658621567631559),(1354,4464621031974131597329),(1355,72846082459336082153635976),(1356,544992186539229222),(1357,1148550411634221218),(1358,562996688168853533),(1359,9076870068535266418886),(1360,77078097884006443725979810),(1361,140204243140731),(1362,9371972920119112179817),(1363,1080989268317249641),(1364,8412670170691841892436),(1365,1080990369707925609),(1366,1085491220154351823),(1367,1148550411231887567),(1368,8412616116501197168692),(1369,1466430),(1370,4612172464368527310884),(1371,454914145604149277),(1372,4169432588350818648072),(1373,53332018757661),(1374,1148557009710989502),(1375,102266460979345),(1376,123314603042287727034376258),(1377,8892344073304956895284),(1378,53332488708128),(1379,1040478),(1380,1148557008301646014),(1381,1116994974048518160),(1383,490942942623146004),(1384,507923),(1385,1842018981268070406),(1386,1318932),(1387,53332421550148),(1388,1148557008100319422),(1389,8275485590897981956027835883208736),(1390,53332421550112),(1391,5704515603),(1392,77078171589914098054824056),(1393,9335156015163040694444),(1394,1035953269560516713),(1395,74357129229059453252870342),(1396,9408812373322977894601),(1397,1823994134915096582),(1398,1013431976446263487),(1399,1144034165945630846),(1401,53199119357155448965939336),(1402,508960090381459488),(1403,119688268305299409180672066),(1404,4501446957881608413234),(1405,4612231016111485501508),(1406,8449581680389965119635),(1407,563003285440167968),(1408,37783101295547713162223652),(1409,17614096554156082120650568836170743836),(1410,140202833731759),(1411,534854480019712092008292262036),(1412,9003056068993060839629),(1413,8389484636),(1414,563012082741321796),(1415,139105000128673),(1416,12080578612),(1417,68725651243067),(1418,9408965508355497582782),(1419,69827176046639),(1420,9408924972108949561510),(1421,307042983687519092713074475052),(1422,1040453574143418569),(1423,25390246441303524251942918),(1424,9076798001594171465878),(1426,401455),(1427,562996688169050163),(1428,544994935452770340),(1429,3837386691975651647561),(1430,3837386691975785865248),(1431,4612235519711716900941),(1432,9408924972660920287408),(1433,486445941273698372),(1434,468429892825489444),(1435,57731273441367),(1436,1013428127551528980),(1437,8523702366),(1438,77077212210542447646400582),(1439,486445941139210302),(1440,3431418694817707868166),(1441,3837377684776262672452),(1442,1148550411634589886),(1443,1071983720276877513),(1444,1098996520874180756),(1445,72846340826363998915141768),(1447,3837359659931050491912),(1448,108312969494662),(1449,468427692459982865),(1450,1026940575633997924),(1451,9335137994714801275044),(1452,1040449725718405270),(1453,468429892288651341),(1454,58830852235332),(1455,69826370846779),(1456,586853704731496090487578239174),(1458,9408979020801566482594),(1459,7010555477212431384733),(1460,1121531563320451273),(1461,2271899778577775274351287710793772),(1462,2271899778577775274351287710793789),(1463,574473094970082798742581878982),(1464,981902380337037398),(1465,65289853509026811628535944),(1466,631424382328659081766752018552),(1467,50583642480708),(1468,9408947495606255190178),(1469,1139503072822354004),(1470,1117003217701371920),(1471,70126220906306276918108296),(1472,604186074318050047898529726516),(1473,69825498677328),(1474,76473782548131927001776290),(1475,69825498677280),(1476,136904701550793),(1477,8412697195593711812805),(1478,122408425186410819356295234),(1479,136903627808916),(1480,5704515613),(1481,563003286044188704),(1482,1139515171141845149),(1483,6308945958),(1484,572025878663061566),(1485,139102583545977),(1486,131400163369054),(1487,1080983771162443888),(1488,1010193228122421060965725913120),(1489,170158797759864815615706548080821821030404),(1490,968391031363379333),(1491,8892375604549394178224),(1492,1121523315305422983),(1493,571996308160240326075376631860),(1494,74357498236005667501834374),(1495,8560262142083443769477),(1496,8523726907),(1497,9003096602489420095684),(1498,77078245480486929828659406),(1499,77078356133924276226678990),(1500,65289669010057028514799751),(1501,572025879736934462),(1502,968389929234120836),(1503,7564011834922329342097),(1504,9408965512754818957487),(1505,1148557009375371469),(1506,1842000837849948164),(1507,4899209223),(1508,68725181661213),(1509,4612154448320548937801),(1510,1787957642321502212),(1511,1067478469435760772),(1512,807168341448901064183173947460),(1513,3837386691974577856580),(1514,1080990367828877417),(1515,6912622599),(1516,2150190453584585924434242635448324),(1517,468430992672694351),(1518,696349),(1519,53331683303456),(1520,1148538315999994054),(1521,604187585475324561788092661965),(1522,1076486768202145926),(1523,119859250946199),(1524,508960090515800137),(1525,53332622778385),(1526,508960089374457885),(1527,1013428127551529120),(1528,572025879736934494),(1529,981901280825409620),(1530,3837377677628094857224),(1531,1044961020786016365),(1532,8892375604549595537584),(1533,1067410293070250052),(1534,1080989266169765993),(1535,53332488675360),(1536,62128917282833),(1537,508963389319012425),(1538,1134999473597694014),(1539,1035937876733272169),(1540,1080956277666685031),(1541,1080990365681393769),(1543,73753367372096930460377261),(1544,1080973873006977129),(1545,6510272592),(1546,9003096605238333579428),(1547,9076770979996407218326),(1548,959366237707739270),(1549,4503229787095005882048728666259588),(1550,92369782546448),(1551,140204713083037),(1552,1148550411634647206),(1553,1220705),(1554,10810269458237556883522),(1555,7563885732483294199953),(1556,139649251811423),(1557,1031448024021876937),(1558,1013428127954018461),(1559,8892393616748611764393),(1560,9076811512392852299977),(1561,563012082741321764),(1562,563003285842878496),(1563,1013431976244928713),(1565,8892344075504382976160),(1566,52232909922324),(1567,140204712829085),(1568,8302007728900203085969),(1569,712771),(1570,252569087675446034415440961540),(1571,5704802357),(1572,215511124557830),(1573,15053034108739421585474),(1574,74357719601440902301278290),(1575,75566940623003906559590578),(1576,598033),(1577,1098997070630109317),(1578,1121515068766961797),(1579,98965710774324),(1580,10403111046),(1581,9408965510005367955541),(1582,3557031965),(1583,6509994013),(1585,67076786634805),(1586,37783433377475084505653318),(1587,1148550411030347951),(1588,9408924968811555791008),(1589,237588),(1590,76473007681314534593249460),(1591,1013431976379154633),(1592,1085491220154343625),(1593,972894630990553221),(1594,98966516178973),(1596,604169449632427742867517317268),(1597,563003285440069692),(1598,1013429776953188487),(1599,139103590523068),(1600,6308945982),(1601,1085491220153893009),(1603,434205),(1604,140201759989950),(1605,1139529467276435661),(1606,3837283095438514462741),(1607,9408884439714182586569),(1608,1148555360108077278),(1609,3984965150914137202761),(1610,1148548761964372158),(1611,1148550411231813822),(1612,9076798003793396162695),(1614,563017029805056045),(1615,16980476061),(1616,954862087518453792),(1617,1010193228122421062063626649629),(1618,1031442526463664276),(1619,9408961008055680147657),(1620,1643850149081956356),(1621,6509797396),(1622,1139548161054703789),(1623,77078356178959722744570018),(1624,8523849838),(1625,1564722),(1626,62871706577752443885592712),(1627,1121530463204991192),(1628,1121530463137759433),(1629,65894242622850078675615876),(1630,1076417492459208774),(1631,1121530463808970968),(1632,136904701681880),(1633,123709957996701),(1634,8855473082259450339380),(1635,1080994217999245484),(1637,72846340682231216505757705),(1638,9335137996365948010660),(1639,9408839395470833492175),(1640,76473413554720152477114568),(1641,9335137999112780685444),(1642,9113790580479540109508),(1644,98966852304981),(1646,1139528917520589001),(1647,9408924972659309617328),(1648,72846340893922941463986312),(1650,53332622835729),(1651,563000534513369133),(1652,631424986976148929156377723023),(1653,4612231016111619743812),(1654,14965989458),(1655,9335097462319832539309),(1656,1076480171736342663),(1657,4021858626415561875526),(1658,103907406004244),(1659,77077212323189069018480783),(1660,572025879535558743),(1661,563003285574426644),(1662,6510329936),(1663,631425591254555267487008948396),(1664,15944260919304),(1665,1076422440597127248),(1666,1031441426750709908),(1667,6510313559),(1668,1148554809748136137),(1669,1121530463137833161),(1671,8523620432),(1673,9261373541367915528358),(1674,76473265976262312764678197),(1675,1130537661184376980),(1676,734156016010969188),(1677,123709555335328),(1678,1013427028107010208),(1679,1085491219550249120),(1680,574467049787519313400702869586),(1681,9335137996365679403184),(1682,8892344075504449749137),(1683,139104395829405),(1684,9003096605238333579460),(1686,123709488226505),(1687,9150490364358582894712),(1688,139102583586901),(1689,454892702778163205),(1690,65893393982524857099845765),(1691,139101979844796),(1692,5839044627),(1693,56630687899667),(1694,508967238012370989),(1695,572024230469156911),(1696,109962438246409),(1697,1085491220154327241),(1698,54432000286740),(1699,6510305367),(1700,42041541452770861791971978035911262340),(1701,1085491219550249117),(1702,69827176570927),(1703,1035953269896061033),(1704,13503584176538181550119),(1705,139652338819167),(1706,1040471),(1707,1080973868241920017),(1708,468429893160902701),(1709,901257829432703996034072281156),(1710,1062977070777933987),(1711,20771479616321144268780476713712910342),(1712,9408852905719624155286),(1713,1085491220154261664),(1714,68726725238869),(1716,999917878961578119),(1717,1040455223679312073),(1718,8523726935),(1720,8523726910),(1721,572024229798355023),(1723,124808865546388),(1724,53332622811168),(1725,1148475086497046601),(1726,262463237744553761983627837444),(1727,1747451633954234372),(1728,4169459613798484222000),(1729,1008926177124515936),(1731,262470492037476332790507159556),(1732,3837359664329499680836),(1734,60480119693350),(1735,5704687645),(1736,116558701961237),(1737,1067448230181314708),(1738,2150173130585465956269840052797468),(1739,130304879992992),(1740,262470492037476332793527386156),(1741,4686022496006420889679),(1742,32644834507263269157642261),(1744,119687567288493311217205314),(1745,68725181423645),(1746,490925348289396781),(1747,7969952820925856006277),(1748,1148555359906750654),(1749,279808000370424893023302664236),(1750,1135026966690889852),(1751,1035947774888738918),(1752,68723436593172),(1753,9076870067985174806567),(1754,69827377856572),(1755,454911396825079861),(1756,1564725),(1757,4564081967666118052877509807964262),(1758,9999654948),(1759,16980222125),(1760,279807395833728110513388732462),(1761,4169450606597887303728),(1762,563000536660934709),(1763,309519165997544756919495245870),(1764,163857),(1765,1342316552),(1767,1035941177416278159),(1769,5704687624),(1770,1139536611484385437),(1771,631422266376491896438263136413),(1772,454910296508039221),(1773,56080931921940),(1774,454910297112125460),(1775,454910297112125493),(1777,17614360195764928003663795611616059396),(1778,2150190453584585937947240675246101),(1779,1085491220154278048),(1780,572013783632502857),(1781,981897982156111924),(1782,1135006070466060309),(1783,68726725271643),(1784,68725987065941),(1785,1010196855158174857030877593632),(1786,1008905279020638229),(1788,68726724976693),(1789,468430992873914404),(1790,1080962874132307989),(1791,1148475086497046598),(1792,2150158270771006118243477641109550),(1794,21104030014093391959346481739516624959),(1796,1139543212245418153),(1797,8375384825945595355204),(1798,1040457421158785193),(1800,76775681952659249403863214),(1801,1315106072478261252),(1802,468425493705203782),(1805,1117015860944035927),(1806,1144000075715485717),(1807,4990069519723467428909853051265186),(1808,9150598490336890331256),(1809,9408965510005369086171),(1810,9335137994716478775460),(1811,118761551593493),(1812,37783101313563761207640132),(1813,76775091562265602277638350),(1814,9076843046387410321519),(1815,8855337961076086874140),(1816,56631359103055),(1817,139102583947432),(1818,495453140528414767),(1819,1842008535035191302),(1820,572024227046481959),(1821,2292169807571370293487072987627524),(1822,50583374045252),(1823,2150190453584585906418744278794244),(1824,30830043577577798159638532),(1825,1122336),(1827,14965989461),(1829,77077913362524161107681449),(1830,1085493418036633764),(1831,9408956494009484279928),(1835,810727102663262240),(1836,8301845569623447642164),(1837,626473529050466815860102471842),(1838,4899110919),(1839,1044962115666583639),(1840,9335034403677772824780),(1841,77077839584549018143350918),(1842,1144052852139417685),(1843,1112516666678870180),(1844,1368114),(1845,2535563671855448907461402672087084),(1846,1085491219751608480),(1847,139103724445783),(1849,9408979022449692917917),(1851,71939609662750368669941926),(1852,37480611392548597034950684),(1855,1148555360443547701),(1856,16980402364),(1859,65894242622850079749456006),(1861,794644),(1862,262472608211103519599786893318),(1863,9371981927318366920809),(1864,2039915),(1866,9408979020804318355618),(1867,1117002668415320073),(1868,9150666049822886010953),(1869,8560320698774204096645),(1871,16643981364),(1873,1144007222541082709),(1876,981897982156275784),(1877,16107610224),(1878,1026930677478531177),(1879,12684271669),(1880,1103503969194827933),(1881,1139548708260118696),(1882,1080990367829262441),(1883,8486403092796035375156),(1884,1139534415481471191),(1885,140204713124028),(1886,4169459613796068098093),(1887,1013429776953188485),(1888,92369446412309),(1889,8560226109437932765216),(1891,9408924972111030116527),(1892,1013431975841890449),(1893,626471413245770012427306827944),(1895,9371981942711529709673),(1898,1035953272043544681),(1900,8855473082259047522356),(1901,9408852905719624179910),(1902,139649319157812),(1904,9335151511562809467084),(1907,1148557009576845474),(1909,8560320698775210991749),(1911,1040457422299799716),(1913,508963937866588197),(1914,1026935627428962436),(1915,62128917299273),(1917,10134634629),(1920,74961259836229473207877752),(1921,8707894637619649519780),(1923,144296839433610434885718817571138760228868),(1924,51682885386247),(1925,16711942240),(1926,9335133488916955996308),(1928,468418346611146769),(1929,9408884439714182652111),(1930,2535581007851001123897026340339718),(1931,1085491220153868433),(1932,1031444175731146949),(1933,76472970819351584565690548),(1934,123157382332449),(1935,262149),(1936,8301971678658546483336),(1937,9224371949235441213587),(1938,32040297639337375192899590),(1939,9335088418829647085673),(1941,1004420378071195782),(1942,900812291363815511),(1944,1148550411634647175),(1945,14965989446),(1946,5071211541165059897277942070722740),(1947,17047027765),(1948,139104999874717),(1949,9335137994715606663337),(1950,139104396026075),(1952,56631359103049),(1953,810733704968315012),(1954,1013431976244912329),(1955,8449590689239293116622),(1956,609133602681357510002217107588),(1957,123709555343549),(1958,628946386445504106124769886382),(1959,17047027799),(1960,436891499951816733),(1962,18777536198221792417160497933645725740),(1963,1139533859148005463),(1965,1044962120633180246),(1968,1148557007630540963),(1970,1148557009174143191),(1972,118761551200325),(1973,959356338948612199),(1975,51682885623881),(1976,923327541929648231),(1977,2150170653798176453410861072367660),(1978,119989687954832939647385604),(1979,50583239294995),(1980,1085493418573504675),(1981,1035942826683719814),(1983,69827377897575),(1986,1335416),(1988,3910970979345934680080),(1991,62128917241929),(1995,74357129229057803179671686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3c4d0c42901d5 0x271e34b84e508ba 0x277e0658021129d 0x5cc7164a0f9452) (w 0x28f66a080f49453 0x206c542c0c70f81 0x2b363ed8796950f 0xbaa578c0c7102e)) (q (w 0x30441940238046 0x18e42844b2390a6 0x2d8e3448c0e969b 0x1fb23c2c1790f09) (w 0x109c4d34c0d8006 0x1ed425986c4934f 0x3743c24c0f901e 0x13243dc40d781ae))) (q (q (w 0x318678c85349873 0x203263bca230f69 0x34c3fe4c859822 0x34c40d4c9b8ffe) (w 0x3182664c8191052 0x5ac4484c618d0e 0xc41d34cd790fe 0x336e16f870a8063)) (q (w 0xc7e18f83e30d5d 0x207c4138afb1055 0x11441d8831e87c7 0x1954329824f04a2) (w 0x338e6aa8882863f 0x3402620c1471881 0x243c2a74d0d818e 0x1624545454f854a)))) (q (q (q (w 0x23aa688c0030fda 0x1394637454f8a9e 0x1fb600187ed080a 0x3462637c0031e4d) (w 0x34ae00185790ae6 0x1d1654c87451245 0x18254cc687189d 0x1abc12840618d2e)) (q (w 0x10646ee4c4f849e 0x1c7439086fb0d82 0x93a6b3c05b00ba 0x32f437c4d6f84be) (w 0x33ca65ec6a30c9a 0x33ce70a89a50726 0x3032001c0031a31 0x3de46064a8b9516))) (q (q (w 0x255e33d89569a33 0x282a6bac67b197d 0x150408c4a0b8b0a 0x1e6e270879a8233) (w 0x266a370c0e10dc1 0x11d449f499b8d02 0xf361e68cf6927f 0x1fa213cc42704f1)) (q (w 0x16545d347e988ee 0x12e623784b8974f 0x3b2a667c4eb199d 0x19f43814cf78d02) (w 0x2fd62bc8bf48e07 0x396a2edc5b50bb5 0x15c42f94d858cca 0x2eae1fc8baa8be7))))) (q (q (q (q (w 0x27aa6c5c38b1b75 0x17740e449eb8aea 0x22de18688b68393 0x89a3e5c2df0f95) (w 0x3840f84227817a 0x12862ba84a083e3 0x15420bfc17f0671 0x7ac04643398ad6)) (q (w 0x22f204cc0a10132 0x22c20f5c86d0ae6 0x37aa2a8c8bd0ad6 0xf3c10d8cdf13d2) (w 0xf3e2b38eb71db2 0x367e3af8d3f0e6d 0x16ea6ddc0010e29 0x3da2ddc41504aa))) (q (q (w 0x10401f82530252 0x11441d88dcd8cd6 0x105406680bf11ce 0x16ec0698dfd0ade) (w 0x37322ddc255067a 0x1c541d880cd017e 0x302400089d511ce 0xcf42dd80d3100e)) (q (w 0x236c725828a8b77 0x135c398428b8fa2 0x373614e882c9813 0x239c0b084d11811) (w 0x5ac41588230d4a 0xc2c79944d18002 0x34446e68a630776 0x30262dd82550a82)))) (q (q (q (w 0x15f43bb829d09a1 0x34c28e85bb0c56 0x302412a8541067a 0x177c0188e4c853b) (w 0x1346016806c8063 0x10d421b8b0b0591 0x15f61798bb28593 0x1df46b2875116ed)) (q (w 0xdc620a8371093a 0x5400782d314c5 0x20423a8caef0032 0x34c2b38751191e) (w 0x344414e85190b76 0x1a2401847779232 0x10143bb82f30afa 0x388a018c29d0b76))) (q (q (w 0xc4408857d8d6e 0xc62dd829d1232 0x101414ece471985 0x387452647778b76) (w 0x236c20a87770fa6 0x27223bbc91902d6 0x1f2438a87b504aa 0x16ec20285571986)) (q (w 0x1df63bb84e10002 0x19d41168b630369 0xa2c34481650496 0x1fc405c80c91bda) (w 0xa2c56a850e8517 0x5ac3be880f1c96 0x1b6c20280d30ace 0x1df63bb84e10b76)))))) (q (q (q (q (q (w 0x36ea2a1c5431271 0x3260b588c90192 0x236c725828b1b75 0x5ac464880f1232) (w 0xa2e2dd80d30ace 0x1c5412a80cf079d 0xc47518cdf0a66 0x159c5d380010efa)) (q (w 0x16ec10d85bb01a6 0x94459382ca879f 0x1c542a280cd017e 0x1054069837113aa) (w 0xf3c299c805100e 0x14742dd862b067a 0xf3e000828b0062 0xcea299c0010a65))) (q (q (w 0x14cc10d84db173a 0x16ec315851d0062 0xc61e7828b067a 0x10142ab829d0f8d) (w 0x34c2dd816b0aa2 0x155c2a8428b8062 0xa76069803102d6 0x88c47a89b3049d)) (q (w 0x1f140a28255103e 0x86c145856b053a 0xc40698d4f0b76 0xa7654d8b308517) (w 0x69c0a282b91b2d 0xf3e6d18edc8573 0x236c2fb82b90fa6 0x184c10d864b1662)))) (q (q (q (w 0x5ac1e788da8573 0x48413482c4879f 0xf3c3e9814513a2 0xae42f383a5036a) (w 0x2cc4325833b0c26 0x34c2b3816b0436 0x344401885bb080a 0x155c06440318516)) (q (w 0x26ec0f3855c8193 0x2cc462d86950cda 0x101406985670c1e 0xa2c48c8d110b76) (w 0x183c4d541e78eee 0x101414581e70eee 0x79e06985670b76 0x3aa43a8857916a9))) (q (q (w 0x15f44d583f507fe 0x69436d85670c1e 0x24017818284d3 0x58c32583ff0606) (w 0x3b5410985e109a6 0x159c0d18269180e 0xa2e69587dc84d3 0x1bd47568ec71375)) (q (w 0xa2c30783bb1922 0x153c37a42b98db6 0x79c21682691c8e 0x15cc3e343cf81a6) (w 0x9a42a745338f7a 0x155e06981e7085a 0x112434e847f0a11 0x18e40f3842d0b77))))) (q (q (q (q (w 0x159c0b383030a6a 0xae41e78ed5180e 0x155c55086670cb6 0xa2c723842d04d2) (w 0x184e06981e70db6 0xbc31d80090305 0x184c73385370606 0x155c550865b0cce)) (q (w 0x301c36d828b0ace 0x9a472382b91daa 0x185c0f380d3085a 0xffc2dd4183879e) (w 0x79c2168e470306 0x21b42bd88d28307 0x247c4cc8e0c8573 0x2a9c34e8c851b46))) (q (q (w 0x15721e7c4b317aa 0x155e34a86f51442 0x31e22ddc00f0f09 0x247c344816501ae) (w 0x1a7464282210446 0x5f40bd8251154e 0x38bc50d856102e6 0x146434a82b9079e)) (q (w 0x60c6428aa717aa 0x1a740b586db0516 0x79c0698567082a 0x5ac53282b881af) (w 0x5ee0698a3f01a6 0x34c06b89171549 0x27520bec41503ce 0x245c4374183862a)))) (q (q (q (w 0x79c06b84150306 0x5844c984508307 0x21bc1b886a51156 0x5ec315841510ca) (w 0x5f428e854101ae 0x14320b0c1e70306 0x12f407b817b825e 0x105422888e70686)) (q (w 0x79c216847f01a6 0x5840bec69d0892 0x58406b8e6482c3 0x136c2a1416182d6) (w 0x3a3c0f5817d10c6 0x10540f380d702c2 0x264206bc0d302d6 0x58613d8db50382))) (q (q (w 0x371c2d284b71349 0x1cbc3b783770d4a 0x2a9c10d8eac82fb 0x35ac1798d8a8307) (w 0x18ac2a084b90412 0x1a9c24386c883cf 0x139430c80ac8517 0xdc60b588748573)) (q (w 0x26a0c4c3dd0311 0x1c204dc0f700b6 0x35ba1e7c00b0022 0x160c49a426184c2) (w 0x14a2a1c6990a32 0x41a2d2c69709ca 0x164c4b7410781b2 0x5ac06088768c27))))))) (q (q (q (q (q (q (w 0x1c561d8889c8c77 0xebe1d783ad1271 0x59c1808d770a75 0x107438d43018d0e) (w 0x3dc0d98f1f01e6 0x129425684c9026e 0x70c2e68b028e37 0x1d4636486c504c2)) (q (w 0x4663df81190fa1 0x154a3bbcb7b101d 0x23822a9c1db03c6 0x333c576477d825e) (w 0x22ae5498618913b 0x245e1bb831b0545 0x36ca49ac5a112dd 0x108c61549998cda))) (q (q (w 0x26ce09f87ae9357 0x286e4fc80d711ad 0x3dc4ea83431889 0x2b6c069841510f6) (w 0x2fc47384c5097e 0x214c46480f3019a 0x235c50d88a3082a 0x96c50d88a3026e)) (q (w 0xba429a4343901e 0x106417042e985e6 0x286e21d8437082e 0x93a510c56b1665) (w 0x2b043ec4a3f8562 0x37cc26284bf06ee 0x73c1d285f6897f 0x7a43708ca48fb3)))) (q (q (q (w 0x17415141e9902e 0x93c5e380f70456 0x16b2370c813054a 0x2dac0e8851d0322) (w 0x192c36486c504e2 0x18546f585e700f6 0x1bcc37a86a30d6e 0x130c1bb86e1168a)) (q (w 0x2c4434e88131046 0x2de40db821f067a 0xf9c3cb87d7104e 0x213434b89ad07ba) (w 0x13f41d682fd105a 0x13c240850107a6 0x1e1c3a28b6a87cf 0xd429e46e18ebe))) (q (q (w 0x329417a85151e86 0x207c18e868703d2 0x1d6437089d30c5a 0x70c2e283930ec6) (w 0x204c41186c90d8a 0x205c17c82fd0892 0x19446598cbc806b 0x208418584c3006a)) (q (w 0x11ac58e8b2108ba 0x14041d683e7102e 0x1084027884d09fa 0xbf4416869705f2) (w 0x21a01acb110902 0x14041f28827109a 0xbf4416804f0fae 0x205c21689590902))))) (q (q (q (q (w 0xd601a882b0122 0x1cc4118838f069d 0x13e30587810f06 0x21e6f5833714a5) (w 0x7a62e385af1581 0x184a141c2830a1d 0x198445542f98cfa 0xf9e62c8494871f)) (q (w 0x21a240c4b3156d 0x276c20083f704f2 0x16be1ce8538810f 0x182e21086e50881) (w 0x13fa309c2a51901 0x1be2370c4c507aa 0x3052312c6251376 0x6fc5e646e58d0e))) (q (q (w 0x29cc0668d9b15ee 0x1c242e38a1914e2 0xb7c40988230d4a 0xfbe1d783ee8e8b) (w 0x3da3acc0590e01 0x2b7c508475f8462 0x1e0e56e818904b2 0x1b123c3cf1f0595)) (q (w 0xe4e25484fb0726 0x4dc36c841d0f0d 0x4dc3c147878992 0x1b1432782c88f07) (w 0x1c6c52842c99aca 0x1124520882b1026 0x1c6e40e89e31052 0x208c0488783102d)))) (q (q (q (w 0x206c01a88191026 0x20aa426c81d0e36 0xd440c884d1be2 0x22ae38d881b103a) (w 0x208432b83291a41 0x3dc01e8d8d04a2 0x18bc40f8ba30b3a 0xf4c40985c70c5a)) (q (w 0x1e5c4d6881700d6 0x2fc06687f51802 0x22ac57f83ad01e6 0x20ac4968823094a) (w 0x207401a8819109a 0x2f12316c71b1036 0x15d458081e91ab2 0x1b1436682c90c9a))) (q (q (w 0xeb407980cd0c5a 0x208c4968aff135a 0x20ac25288ab1026 0x206c01a8819109a) (w 0x278c414881d0e36 0x2b4a0f4c81d026e 0xddc1f680f700b2 0xeb407984c30f06)) (q (w 0x7a478e892d15fe 0xd442688191056 0x206c40e88131046 0x2cc201ac8ab0e36) (w 0x206a0f4c21b0b16 0x320440d42c99aaa 0x18b601a84bd09ca 0x278c4148f651481)))))) (q (q (q (q (q (w 0x3adc42a462f806a 0x1c6e41089e31052 0x207601a840b18ad 0x395a35dc6bb0069) (w 0x143c40b812f028e 0xfd42738c37109b 0xeec3fa4855806a 0xd43eb8d430e36)) (q (w 0x1c9c16586ae9157 0x37ac37f841b071a 0x10745cb8453089e 0x22ac25e84e10c5a) (w 0x208c07b8f1f0366 0x206c42a80351026 0x972357c82d0d76 0x1c6c2be8ac303d2))) (q (q (w 0xd4357812f1a3e 0x20b435d881b13c6 0x330c66c850e8d5f 0x31c440b881d0dff) (w 0x206406b881b09ca 0x20a401a882d0d5e 0x1bfc01a46af93c6 0xdfc56687b68dff)) (q (w 0x1ba42f18d270bf2 0x93c47186511056 0x1bfc25e87350562 0x1abc01a82fd1032) (w 0x2904532882a8dd3 0x1abc37486ff9036 0x1bfa374c9e31052 0xd44f1882909be)))) (q (q (q (w 0x1acc24989d68dff 0xd44f188290102 0xddc09a809a8e4f 0x2076409882305b6) (w 0x207440c82fd0591 0xd3c393882b0e2a 0x121402f86ff06a2 0xf4c2058ac30f2e)) (q (w 0x1abc01a88170dd2 0x31c46a18cc88dd3 0x20ac4a3803513c6 0x1ba635786e90122) (w 0x1aba37fcd550d5d 0x27a224dc4bd0936 0x1cd4164472787fe 0x2ac43fa821b0e4e))) (q (q (w 0x278c41480350936 0x1aba24dc6e90d5e 0x28a44a142c98592 0x72441582b10dfa) (w 0x1c9c16482fd0d32 0x2ac428c87f50436 0x278c41480351d6e 0xb2637485670d5e)) (q (w 0xb2437f8c711035 0x367a164c0350936 0x9fc26e84d504d6 0x205c48a88e304ee) (w 0xb2441388131046 0x9de15884b30d4a 0x143224dc8390069 0xd40a389db09c2))))) (q (q (q (q (w 0x194c18f844e8d5f 0x207c1f185c71442 0x205c21f810305b2 0x3cc0d9805f0172) (w 0x1abc3cb813501ee 0x206c01a80d71032 0x290441582c9104e 0x1c7a18fc9e31052)) (q (w 0x107415681b30596 0x3c7c5cb84531316 0x126c1c6862d01ee 0x144c284812f097a) (w 0xc7c40d88131046 0x51c578431f806a 0x4bc72c80f30f6e 0x18ca1f1c817006a))) (q (q (w 0x256c2fc86c70376 0x193c20d8a7f1b8e 0xa9c0b9830b061a 0x113c1c682a5055a) (w 0x126c3168b9708a6 0x208c38d850f097a 0x209c48f88171026 0x206423a83e30592)) (q (w 0xc7c01a881b01ae 0x20a4520882b105a 0x1cb4627449b93c6 0x1bd42fc8b2f06ee) (w 0xa9418a830d0836 0x3204229890d089e 0x209c55188131046 0x7fc6cc462d8592)))) (q (q (q (w 0x2cbc31a81b70f2e 0x17e430e81b513b6 0x1bcc37a86b90d6e 0x204c41187d7054a) (w 0xf4c1648827006a 0x6ec3c441ff8d2a 0x1b1c31886371aa2 0x93c0ea82291b8e)) (q (w 0x204c41181ff04a6 0x150434a8aa307a6 0x126c28188270e36 0x206423a82c9123e) (w 0x20ac18f803501ae 0x206c4f188291482 0x1743dd41ff905a 0xd3c59286570366))) (q (q (w 0xc3442384511a72 0x146416c8b808367 0x1e5c40f8a830d0e 0x37bc4ed89d30b8a) (w 0x6cc0ff8485090e 0x150434a8aa30c5a 0x126c1e985030e36 0xc7c23a8817123e)) (q (w 0x290406b882b1032 0x278c41488131036 0x20b41648827006a 0x58c47586f28367) (w 0x1f5c29a85390cba 0x6cc34b803509ca 0x3ac1a941ff905a 0xd246f5800b0616)))))))) (q (q (q (q (q (q (q (w 0x7fc16c839b0606 0x3c4c2fc86310b8a 0x146436f85850aae 0xf8c28684690fea) (w 0x247c413882d09ca 0x205c16489e31052 0xf4c01a81b31756 0x6ec6b3815c83ff)) (q (w 0x29cc06683510c6e 0x7144eb85c713d6 0x11a440c81ff103e 0xf4c40983e30a1a) (w 0x247c41684e5102e 0x209c01a81b31756 0x3364f188290592 0x1a5c01a8407010d))) (q (q (w 0x2512043c82d0366 0x314440b83f907e2 0xd427280870f2e 0xb2406681b30d2e) (w 0x314440b4087905a 0x6cc01a808708de 0x276c1fb890a810f 0xb2406680870f2e)) (q (w 0x6cc34b803509ca 0xe0c4854087905a 0x1424237884c819b 0xd441681b309ca) (w 0x4c46504087810e 0x7163db81b30d76 0x25642e282df167d 0x39cc14786d5103e)))) (q (q (q (w 0xa940fb81c51baa 0x2b243178817123e 0x1f5c043882b0122 0xb2401a89e31052) (w 0x3e22043c1b3105a 0x6ce3188635037a 0xbf440c810b18e9 0x20a441580871482)) (q (w 0x27d45ca41c593c6 0x209c6b882a5193e 0x20a4048891f010e 0x14920fbc2c913c6) (w 0x375432a881f13ae 0x15940b989cf04a2 0x188464f8e810b8a 0x259434c85f90fae))) (q (q (w 0xd448f8e5903ee 0x24440b82fd1032 0x21c16481c50f6e 0x278c414882b1482) (w 0x16143a2881e838b 0x7de04382c9104e 0x1d140fb8a9f103d 0x71416488270fea)) (q (w 0xbf440c86990bf2 0x268422f41f7810e 0x11bc73b845d091a 0x17e401a81f7102e) (w 0x29d453041f78d32 0xb244f18829123e 0x251c0fb41ff810e 0x7de0e2808703fe))))) (q (q (q (q (w 0x206c0438a650389 0x32c404341f783ee 0x33140fb81c5051f 0x71604381c50592) (w 0x7de0438a7b1035 0x3d218fc3d30a15 0x8c41a687510866 0x9dc26a876315a2)) (q (w 0xca440c881719e6 0x208c47181f705fa 0x1a940e2830b1026 0xb2441380870c02) (w 0x1e420fbc0870562 0x282c4d58f47084a 0x206c06b881908ea 0x7fc13bc325065a))) (q (q (w 0x7dc3fa891f14c2 0xb2401a89e31052 0xca413b41f7838a 0x20a43fa891f14c2) (w 0x714164803513c6 0x7de0fb828e83ff 0xd2213bc2b1010d 0x143c1e9834f0e56)) (q (w 0x1e5c25e84d5028e 0x35c46288a0d0c02 0x7141858823049e 0x206413b8ad1006a) (w 0x21c0ff8a4105fa 0x24440b82c9104e 0x278c41481f71056 0x24615886e2806b)))) (q (q (q (w 0x714185854d0c9a 0x3b6404389651042 0x278c41482c9006a 0x21e1e48dce806b) (w 0x37220e2c38b13dd 0xa9c6f141f7819e 0x2d145448f2a83ff 0x183c54d8a631e62)) (q (w 0x14642bf818084ef 0x25ea0c0c6950c1e 0x9c414d828f950a 0x1a0c68b8f388593) (w 0xf26628885c85fb 0x20212ac2550069 0xa5401a408189c2 0x2762164c2c907c7))) (q (q (w 0x2a1c4bd4395872a 0x1f841428a5b006a 0x139c5b8440784e2 0x80400a448d89c2) (w 0x11a4537420184f2 0x1a5435b86f28937 0xdc606083708a17 0x39022a6c4eb15c1)) (q (w 0x29a45254557855a 0x18b612d880a8c43 0x18be44983431101 0x2eb2357c2570069) (w 0x2ea468583290cbe 0x1a4c23d825b0b1a 0x144c26f87488d77 0x33236fcbef0a1a)))))) (q (q (q (q (q (w 0x3643c246e989d2 0x285c3ff46ff81be 0x38cc317471b84b6 0x96c3fe825b0e36) (w 0x167c6848f4e8e37 0x1abc316825b0e36 0x1ff238dc25b0ffe 0x1c6c479872b9406)) (q (w 0x18b4357859f04b6 0xb0616089d08e37 0x1c6e12d871b0ff5 0x1cd63fe88f30ffd) (w 0x96c40084050a25 0x1c6c4f0825b0522 0x212435742918c5a 0x1c1e3838d308e37))) (q (q (w 0x199479c8c5d0f69 0x4bc38387fd16d2 0x1ffc50b87fc8e0f 0x51463b47459002) (w 0x203c3fe872b1002 0x5143da472b8446 0x1ffc20a8745153a 0x1c1c39547498ffa)) (q (w 0x1ffa148c29113c2 0x342440887079aaa 0x2784148859f11e6 0x192c70886448523) (w 0x1abc12d82908e57 0x36f2316c62d0523 0x212446a478982ae 0x5d40eb81e48f23)))) (q (q (q (w 0x78615781e10c0e 0x796060816b10f9 0x227a303cb390c45 0x79444786071d16) (w 0x33c3b5887c8c0f 0x223c30387978172 0x3d144f7460783ca 0x227c2728edb0dd2)) (q (w 0x1ede2108697181a 0x1e14195813705cd 0x31cc34b82f112e6 0x24f2173c46b0842) (w 0x2f8435b84e901fa 0x31cc1738b9f0f77 0x2ba43db8a370f9a 0x234c606846b0842))) (q (q (w 0x148c78188ac8f6f 0x55c2e2843b05b2 0x234c252894f13ce 0x11bc0a286de8faf) (w 0x1b7c51c87cc8dbf 0x21f406787d7113e 0x181c46982230f6e 0x14341fc816e8f6f)) (q (w 0x28e43e681450a26 0xc40b7c87d08ea 0x1e1a018c6db113e 0x113c327841b0726) (w 0x204e13a8b128feb 0x223c01884c90fe9 0x1e4430388d30f6e 0x230443488b91016))))) (q (q (q (q (w 0x3c22018c62d11a2 0x2f4065871f0992 0x88c12881db1bb6 0x181e2a0884b121e) (w 0x2c7417384e9173d 0x21f406787d685cf 0x16442af861b05ce 0x1f3412881731016)) (q (w 0xca44698223146e 0xb9e303888f10d2 0x47c44787971d15 0xc411a886905ce) (w 0xca423782b885cf 0x303408f888f0573 0x1f32303c695046a 0x143236fc6df190e))) (q (q (w 0x35c0b74797828a 0x181c46986df111e 0x18b446882e7113e 0x39e2018c03110d2) (w 0x944127826103b6 0xc6018879082df 0x175a130cd130df1 0x279c21d80290a46)) (q (w 0x76c71f42e7929e 0x175e111890f04a2 0xc60188eab0069 0xd8a303c2f10b61) (w 0x4f45c84327864e 0x153c4dd826e8dbf 0x9ba3dbc113036a 0x12b451841138226)))) (q (q (q (w 0x19aa137ca3704fa 0x35e41d5803f0f0e 0x132461a86d909fe 0xeae09b8f1f01ee) (w 0xf422d4c5a906d9 0x24da335c32309c6 0x33c4e647d7842e 0x1f0406b87be902f)) (q (w 0x16262c48f5a9033 0x21da40dc47512a1 0x3c8240ec88901ae 0x2e1401a481f843e) (w 0x2f3c0198d349043 0xbf435a86b30bba 0x208e3438b488d6b 0x9ec6da81c10481))) (q (q (w 0x20a64f78466904f 0x221231dc63b1111 0xdc4443482b9eae 0x37ec1cb802286e3) (w 0xe5c58f40239652 0xccc4b18082872f 0x8f405e81488107 0x20b62388eb88293)) (q (w 0x142a17fc2ff001d 0x41c0bc483989c2 0x1004289484798e6 0x12fe15184be909b) (w 0x36a242ac5c71329 0x1154455c60f0cda 0x22b62528e3c88ab 0x238e0b58a170685))))))) (q (q (q (q (q (q (w 0x242e0b58cfb0685 0x10f248fc5c71c51 0x251633f842108da 0x114a4accf6f1205) (w 0x33c41b54965862a 0x3bea4cac3690abe 0x10c4131400b8016 0x15dc2e3891f0e12)) (q (w 0x10c630d8c9484c7 0x32da4d0ccd10a25 0x163423980470cbe 0x171c7b486be808f) (w 0x273653e8a909377 0x1ff24e7c1571321 0x12ea4e8c7fb05be 0x2eba25dc4ff090e))) (q (q (w 0x31f474349d39d7e 0xda24ebc3f907e2 0x32ea4ecc32d14fa 0x1444ca49db801e) (w 0x542dd4051808a 0x50c42645bb8032 0x26566288794909b 0x1eaa4f1cd551395)) (q (w 0x544ed49e99aae 0x18bc239886c93b7 0x27ac23c886c93d7 0x8d408f89b093d7) (w 0x96c71949f58d5e 0x284675786d29417 0x280c4fa846d1389 0x11c412d88010d5e)))) (q (q (q (w 0x53475d49f593ea 0x27d64fa8d75181a 0x272a50ccc411479 0x27d64fa8a298e36) (w 0x2eb2518c9cd1759 0x1634348825b1752 0x1d1612d87449483 0x19fc52083290c5e)) (q (w 0x29064fa86af1972 0x27d431787450d5d 0x294642489ca949b 0x1abc6c18a6197c2) (w 0x1abc5308bf294c7 0x2dbc1df8a631406 0x1a44526832908ba 0x19cc660858d0d5e))) (q (q (w 0x23b435743bf9482 0x2e241df48ed8d4a 0x29064fa89f8877f 0x10f4423867313b1) (w 0x23b44e5484785e2 0x293433f8d09108e 0x96c1df858d0d22 0x2904785833d0c5a)) (q (w 0xb12023c25b008e 0x313413881ed0c4e 0x16ea0f6c41511ea 0x7b43fe43bf87f2) (w 0x27e435787490ffe 0x18ac5c486bb13ea 0x2eb4192833d0c5a 0x197c348825b1752))))) (q (q (q (q (w 0x7b62c680471972 0x1ff2192c1450e51 0x27e4357827d11ea 0x1ed412d8b8913ea) (w 0x11c12d81ed064a 0x11e423d8744808f 0x27d402389eb08e6 0x27e2023c6af067a)) (q (w 0x1abc11189f5146e 0x32fc60681b883db 0x11b462a44738cfe 0x32fc405458d8842) (w 0x189e33f846d04b6 0x182c25e8ef70ff5 0x3034236867f008e 0x96c65f86270b1a))) (q (q (w 0x2712305c67f08da 0x2bfa305c60b1412 0x11c4f04627826e 0x1ca642689948d77) (w 0x29bc3948a190501 0x1abc0678047028a 0x1aec40087b508e2 0x11c4660472984b6)) (q (w 0x20c083878e8e8b 0x11b4210858d04b6 0x16043a288730f86 0x1ca4348867d0a32) (w 0x163477a85128107 0x11c402384210fd2 0x29422c6c145138a 0x16343df847309ca)))) (q (q (q (w 0x1ca40418f0b08e2 0x26c40f6860b0d5e 0x7b63898c488107 0x407b80f300b6) (w 0x1abc2a084738446 0x24ba023c04713c2 0x1d322c0c5810d22 0x4dc023458d8e5e)) (q (w 0x19f66aa80828c17 0x21d419fc0cf067d 0x200c44b858f125e 0x3a4435780010d22) (w 0xcfa389c60b0106 0x160440047298002 0x1abc394825b0ffa 0x3a4430587130106))) (q (q (w 0x36dc49787fc8b03 0x160404186af0d22 0x4dc400458184b6 0x11c12d85810e27) (w 0x1ca613e86c68b03 0x346c3a2c4e10b75 0x1e543a4c84d0a1a 0x163c34f862b026a)) (q (w 0x1a7e023812f0b02 0x11c34f81310f69 0x20c4f185810b1e 0x11c2c0858f0e26) (w 0x10043a240478d76 0x16060a385130a1a 0x11c2c3858f1015 0x9ec6d286c68b0f)))))) (q (q (q (q (q (w 0x19f633e89ca8b1f 0x19f43578db908a9 0x24bc19f887c88ab 0x182c22a88c1113e) (w 0x20c00086910b0e 0x11c31686af008e 0x1bcc0d886f4808f 0x20e27284710d1e)) (q (w 0x197430c810d071d 0x2504491410d89ca 0x18dc1c88daa8363 0x8dc57c43918c66) (w 0xdb421289d6846f 0x115617a89ab1856 0xa022c3c69314a5 0x14341fc860b89be))) (q (q (w 0x18665f7846f0a26 0x110233ec6970199 0x1a463598683006e 0x1a7e36a8ae30da5) (w 0x144409a840b0f29 0x20c01a82bf11c2 0x2824400847104ae 0x6e43fe459f8b3e)) (q (w 0x11022cfc7d50b3e 0x11b427288011846 0x1ffa35dc67f0842 0x18ac14886bb14ee) (w 0x1aee25e8047100a 0x1cd23a2c2930069 0xb8a39ac4491412 0x1a3c0238471021a)))) (q (q (q (w 0xb8e2748280821b 0x200435d8a090ff9 0x1cd4400474d89ca 0x18ac148833d021a) (w 0xc4c4ea87fc8e6b 0x3d0440247e98ffe 0x1ffc3158291008e 0x28dc40748479002)) (q (w 0x24bc23b85931e36 0x201411a82230fd2 0xa44347833d008e 0x164e35788470c56) (w 0x1fa423b86bb0f2d 0x201442385930f6a 0x164e3158291008e 0x164c3a6859f0e69))) (q (q (w 0x1b0c36a880e8b27 0x10ec64982710b8a 0x167e067856d1bb2 0x28a2357c8490069) (w 0x1c0c78d45938b26 0x18ac148833d08ee 0x281c1a8429184ae 0x63e0c78da68d77)) (q (w 0x51412b80e50ab6 0x19bc21080af09e2 0x3d14535881b0cd2 0x11c14083f9127e) (w 0x25aa057c4770cfe 0x139c40887038562 0x202c0238805097a 0xfc423b85090b26))))) (q (q (q (q (w 0x1d361be8ee08e6b 0x11c34784e10199 0x1d34586880e819b 0x27cc4d582d91006) (w 0x11c4028735015e 0x11dc33f85931016 0x5143a48994815f 0x95c01a8c870f6a)) (q (w 0x11dc05787fb1452 0xafc28640af8b26 0x11c4272810d0106 0x2bc02388050fd2) (w 0x13945da40838ff6 0x436330865d15d2 0x88c51183250f69 0x1ff40418257006a))) (q (q (w 0x227456c4083815e 0x38cc238862309ca 0x164c0238083101e 0x95c01a8f37015e) (w 0x11b47c787fe8107 0x20043fe84790ff6 0x2be2c9880b0106 0x2bc0418a031001)) (q (w 0x1c4a057c257006a 0x282440043258106 0x16644fe446d8106 0x202c36285c71006) (w 0x1a3c3fe867f0d42 0x17fc39c8ba08cc3 0x198432686a70e27 0x201c3fb827b04ea)))) (q (q (q (w 0x164c40580831002 0xd434786a10ace 0x1ff433f80af04ae 0x1986023880508da) (w 0x1a9c3548ce70e25 0x201440387f70c9a 0x202c0418801008e 0x1a3c35085670b26)) (q (w 0x19fc12b80350446 0x1b24057846d0ffa 0x38c448b46618cc2 0x2e405e8b8f0ffe) (w 0x1fdc11d823d004a 0x88c0238805100e 0x256c1ec86308e27 0x9ec13a8dab1c6a))) (q (q (w 0x201c3fb87130d86 0x12642b38047100a 0x9d47aa47358952 0x20143fb86c304f6) (w 0xf942548499008e 0x200c2cc87fb0e26 0x159c02388050a2e 0x198439a84a90932)) (q (w 0x164c40580831002 0x95c01a868f0d42 0x2bc23687fd0cfe 0x16660418801026e) (w 0x17ec5c78cf90ffd 0x19864058047100a 0x20043da84ad170d 0x384357468f9022))))))))) (q (q (q (q (q (q (q (q (w 0x2044192868f0cc2 0x200423687fd0b32 0x1b9a192c5930106 0x2ba42ccc8110bf6) (w 0x108466e874d0502 0x20142d5846d0ffa 0x20042c9880b008e 0x2bc34986a10106)) (q (w 0x2be192880f0cf6 0x295c3fe8f191289 0x11c3ea86e908da 0x1a4c192880f0b26) (w 0x11c4028599015e 0x20c40085931016 0x1c6c0968810815f 0x95c01a80af1c66))) (q (q (w 0x20c4008325101e 0x23dc1e389888107 0x331a057c69709d6 0x10f405584e91e32) (w 0x257448880ad107a 0x1ffc34b8421015e 0x1f5435880c10d06 0x284a056c083101a)) (q (w 0xd2057c80f095a 0x197434586f31b72 0x95e137880e825b 0x95c01a8c190881) (w 0x1a5c02980ad025a 0x204405680af0842 0x2bc61c87fe815f 0x2be40880ad101e)))) (q (q (q (w 0x2be05786df0ff9 0x1dda096cec101e5 0x20c40687ff1872 0xa6407b42578dbe) (w 0x14041d684c301e6 0x201c3fb84ad0f72 0xd214cc13d1ea2 0x203c64383259256)) (q (w 0x95c23587fb0532 0x204405786df0ffa 0x1a5c6dc8abc815f 0xfac60e82c484af) (w 0x17e4319863103fa 0xa046df854f143e 0x15d412b84eb09d2 0x24ac01a8e330d2e))) (q (q (w 0x1714041880d187e 0x1a04401829b0daa 0xb8c5bc4257983e 0x202c09c85e50bc6) (w 0xa6c3ea86d504ae 0x95e61f8e330d2e 0x243c36382290e85 0x29740ba8aa3049e)) (q (w 0x201c2e285e11006 0x25c40db8083101a 0x201437982a50faa 0x1adc37785f91922) (w 0x7746be42998d2e 0x3c7c6c682290672 0x4dc1278ad10256 0x201c3fb856b0a2e))))) (q (q (q (q (w 0x92a095c083101a 0x5a40e881151566 0x6dc09588030d12 0xd407d8217052e) (w 0x109c24a87d512e2 0x324440286f3054a 0x1a5c35b86ef0bf2 0x1ed412b880f0532)) (q (w 0x1adc37982a5121e 0x1d643b140fb8d2e 0x2b7456f84cd07da 0x4dc5c98aff0f06) (w 0x5045908d40822b 0x48c09287fd17ce 0x3cc78f80b9022a 0x4dc40387f701ee))) (q (q (w 0x69c34b8257101e 0x25c414b807f071a 0x22a095c80b0faa 0x191c3ec88090096) (w 0xfcc2ca836107a2 0x337c57489ef1052 0x25c410b81a30d2e 0x482045c6151202)) (q (w 0x4865f3812311fa 0x26d432385e10b59 0x1e520b4c3bd065e 0x119c090807708c2) (w 0x240404587fb02d2 0x3ec09582810c2a 0x69c34b808304ae 0x25c410b87b5052e)))) (q (q (q (w 0x452045c80b0faa 0x4dc07b892d1e3e 0x50410f8cb481f7 0x1fec2358950822b) (w 0x2e41e98115140e 0x1ff402b80f309fe 0xa0409b80fb01ee 0x22c25e84eb09d2)) (q (w 0x203c40387f71016 0xe9a045c7b504ae 0x48617880850be2 0x2b7c78f803b1b0d) (w 0xde409b809915ba 0x85409087fd071a 0x1e540a080790142 0x1fdc1e983eb07b2))) (q (q (w 0x95c045862b100e 0x4ae40880af0f6a 0x85409086270ff9 0x203c0a080790142) (w 0x2c742d441218c56 0x12f4178846b010a 0x4fc25284ff0ffa 0x203c09087951802)) (q (w 0x1d82090c0830c56 0x11ac639897300a6 0x13fc3fe84bd0842 0x1e54600813f094a) (w 0x1a5c095812107fa 0x1ed412b880f0116 0x3da090c811015e 0x48402b812b826e)))))) (q (q (q (q (q (w 0x3c7c24c8d868243 0x4dc4d68bc704b2 0xa4c47a803482d3 0xa4c09241dd84e2) (w 0x281c01a814100f2 0x3a2c07b80bd0172 0x201c3fb813702d2 0x4843fd838d101e)) (q (w 0x2bc04587b504ae 0x194412841219022 0x30043868751007a 0x12945018adf15ba) (w 0x85609b8f1f01ee 0x8543fe842115cd 0x201c3fb87fb13de 0xa6614083a90faa))) (q (q (w 0x1474318854b05dd 0xa4c34581f11b8e 0x94401a82a7055a 0x29405e8ad1189e) (w 0x1d8c0b4872d0e9e 0x1264254814106ee 0x26b45e38a070ffa 0xcf41f2857b0f06)) (q (w 0x4dc07b80f30532 0x1fdc14083a909d6 0x203c0458697100e 0x20c40687b504ae) (w 0x1504674809e83e3 0x2b446278abf054a 0x5a439680ff014a 0x12a40a08377092a)))) (q (q (q (w 0x2f1c5038259081a 0x201c3fb833d135a 0xe0c31584f30faa 0x15c07986b7090a) (w 0x95c407813701ee 0x3f464c80ea814b 0x8520b4c46b1642 0x1ff45c98aff075a)) (q (w 0x4dc05287fb02d2 0x22c34b88070fee 0x109c3da8257101e 0x4840f884e90d6e) (w 0x17d2045c811015e 0x201c3fb87fb1e5a 0x29419e83aa814b 0x93c32782ad0726))) (q (q (w 0x113c6a38453172e 0x132420e890d1e12 0x48612b880f100e 0x1ffa0b4cb250b65) (w 0x2bc3da808b0242 0x10741d5408b9022 0x19743378442815f 0x17406580f48243)) (q (w 0x22c661880080bb 0x114c4b280a483e3 0x32045cb82ad1316 0x35c3fe84750ff6) (w 0xa043ff8513071a 0x12f427084e709ca 0x20040a2881103e2 0x296041880d0116))))) (q (q (q (q (w 0x1e540f8cc510ff5 0x140c140874907f2 0x51440884e109ce 0x97210ac08b1002) (w 0x293a12bc2c50526 0x6dc114831503aa 0x93c0d782530486 0x2afc12b82a511d6)) (q (w 0x1adc211849501fe 0x1e5420083f70502 0x1ffc3fd8c1118a2 0x201c3cb846908ea) (w 0x20040a288110faa 0xf4c041880d0116 0x3fe31580a5042a 0x377433c85191005))) (q (q (w 0x88432b80b90492 0x93c03b812504ba 0x187415288eb14b6 0x1adc37486f30dde) (w 0x10041fb8281084e 0x11bc3fd8c510f2a 0x1a5c10a81450faa 0x22c40080d70ffe)) (q (w 0x14344088083101a 0x29410a80ff0ffa 0x22c40081450c56 0x2004272850e814b) (w 0x1fea07fc8110116 0x144c78f847512b2 0xa04098898b071a 0x1fdc25e84e109ce)))) (q (q (q (w 0x35c3fe8811100e 0x20c406808b1002 0x1ffc05287b50a1e 0x3fe045880101fe) (w 0x3b040528c6b0f69 0x2012124c0a5042b 0xa1430e82579af6 0xb1412e88110faa)) (q (w 0x1bd42fc863503fa 0x3fc28183d31022 0x11a43ff862b1822 0x11d43fd8083101a) (w 0x9243fe808b1002 0x2b445e38e3a83fb 0x4c478f82530486 0x1fec60881fd054a))) (q (q (w 0x1fdc23484750ffe 0x22c4008083101a 0xf4c05287b50c56 0x7f612487fd01fe) (w 0x75401e8aeb0e6d 0x3cc07b82530452 0x23ac0db8131049e 0x1f5440387f7054a)) (q (w 0xa041fc81f083ab 0x14342c084e10f2a 0x22c40081d51912 0xf4c05287b50c56) (w 0x7f640881fd01fe 0xfe41f889ab0501 0x90e4068c8517fa 0x3fc12487fd03fa))))))) (q (q (q (q (q (q (w 0x20c04588010c56 0x1ed40ea8c8881ff 0x18ac12183d3014a 0x20c408808b1002) (w 0xe6c71380f883ab 0x7f63fd8411140e 0x198c37a82b50201 0x28e431880350bf2)) (q (w 0x12544d588030b8e 0xfe414086b70846 0x2b440781d503fa 0x18ac40880830486) (w 0x51c09780a50f6a 0x3fc282850707a6 0x1ff20eac08b1002 0x75605281d5042a))) (q (q (w 0x14641b689d909a1 0xbd4777869503fb 0x8562b38bfd1816 0x7f617a81fd1ddd) (w 0xcb4036802b087d 0x2732121c36d06c6 0xb6417b806d1c16 0x1a540fe88030486)) (q (w 0x200407f814703aa 0x203c041880d0116 0x204412487fd015a 0xcb43318760850b) (w 0x9f401a828506d6 0x90c16c82f70d7e 0x1ed40fe88030b8e 0x854056880f014a)))) (q (q (q (w 0x51c0ea82490ffa 0x18ac045880101fe 0x204434a8083101a 0x1c840ae8ab483fb) (w 0x26ec29f827f0222 0x2e405d80c500b2 0x171c64380f301ee 0x1fdc0fe85831006)) (q (w 0x1e5409780a50f6a 0x1ff410a80ad101e 0x3fc0a381d50492 0x2044315808b1002) (w 0x572062c083101a 0x200c4dd802304fe 0x14fc3a987210206 0x2e405d80590546))) (q (q (w 0x321c07982bd1e3e 0x1ff43ca812f0fee 0x8540628805067a 0x1ed43158083101a) (w 0x200407f8147014a 0x2b440781d50116 0x8e40882490ffa 0x1ed401187db0ff5)) (q (w 0x3fc0a38795014a 0x7c2011c08b1002 0x9243fe802308ea 0x200407f81470f2a) (w 0x7bc13b40238116 0x301c7568c210302 0x46c15e87b480b3 0x23ac15a81cd0212))))) (q (q (q (q (w 0x197468b40a58faa 0xac01780a51b52 0x15c1e7804300e2 0x15fc3ec80a1013a) (w 0x15f4307829d06fe 0x87c0a3840b0182 0x8c40587fb132a 0x11a43ff87d51022)) (q (w 0x20c406808b1002 0x11a43ff805904ae 0x2004041880d0faa 0x8c40588110116) (w 0x1a34400402f8ff6 0x2654011880b0116 0x320a017c7fb005e 0x13940f88795028e))) (q (q (w 0x20343fe80d70ffe 0x8c40588110106 0xbe0458801005e 0x1ff406b8c690ffd) (w 0x4b202cc4051a3a 0xbc02c8145025e 0x203440880231016 0x1c604588010106)) (q (w 0xa02052c2bf192d 0x2946a184e10c0e 0x4bc03887fd08ea 0x8c405802f00b2) (w 0x2034408808b1002 0xbe38380238106 0x144a02cc4bd1809 0xbc202807188de)))) (q (q (q (w 0x1c6402c8f448117 0x4b43fe80230562 0x166045812f028a 0x1ff402c860b1a85) (w 0x22c0978145025a 0xbe0178d2d005e 0x8c017848f1001 0x166291843a805f)) (q (w 0x200a045c48f0045 0x194c1ca8afb1856 0x1ab4227817d0826 0x136c4c586030c02) (w 0x202c40387f71ada 0x2004352842d005e 0x8c041880d0116 0x8c33186ae814b))) (q (q (w 0x22c40084750ec2 0xd451c87b4815b 0x11d40568ba518e6 0x2012056c08b1002) (w 0x2ee40580231776 0x31f4140804516e5 0x2ec6b5898516b2 0xbc011832b0562)) (q (w 0x1084045880108ea 0x2943ff40ad815a 0x3ae414040a5815a 0x1ffc66e846b1a5a) (w 0x10b4041880d0eee 0x2002052c0a5101e 0x29605280ad8116 0xb6421a8e8d0871)))))) (q (q (q (q (q (w 0x29f4400841306ce 0x2eb423288290076 0x1f5440387f712c6 0xca42b380a50ffa) (w 0xf041e585190d32 0x7cc1d4838306f2 0x20345fe8c0b168e 0x8c36d802f0106)) (q (w 0x194c29089fe8177 0x3ab2062c0cf0caa 0x3dea07fcc070412 0x1dc51780970092) (w 0x2db44d24111810e 0x1a942528cf306b2 0x182208dc4cb0982 0xf5427a87310f02))) (q (q (w 0x2be26480ae825b 0x60640280471019 0xd20e6cc2d0069 0x25ec01a40e181c2) (w 0x3b0436a8271052a 0x26a0eacd270bc6 0x127c6f38377025e 0x3b0472e8a1b0962)) (q (w 0xea440387f70f6a 0x1fec27183f51986 0xe0c27481948137 0x7be1178034832b) (w 0x2f8a0f8c49909f9 0x30443c41f38d0e 0x15cc25541fd9192 0x167440642098626)))) (q (q (q (w 0x8be11a8232842b 0x392119c24b0069 0x8d407440e5846a 0x90e37b803481d3) (w 0xd206ec0dd0069 0x1a1401a40db81b6 0x92e34580348493 0xd212bc6890069)) (q (w 0x59401a422d845a 0x97611a825c82cb 0x2d213bc2a10069 0x246c01a40b5846a) (w 0xa16338803484ff 0xd2149cb650069 0x8d4167429592be 0xa765d280348533))) (q (q (w 0x37d2071c0e30069 0x8d44e442a1846a 0xb3e6778034857b 0x47a171ce9b0069) (w 0x8d479a411f846a 0xdfe11a8cf685df 0x3c6a1cac98f0069 0x8d463643ab846a)) (q (w 0xf3e11a8f42877b 0xd21e8c6630069 0x8d40b643ed8efe 0xd6082803482db) (w 0x3522082c2350ab5 0x11c43b4235846a 0x2f74438440d90fe 0xc72221c1451032))))) (q (q (q (q (w 0x1e82236c5170bf6 0x32cc16282191b92 0x88c47a80cf04e2 0x1ffc12a88710886) (w 0x127e1558e6a8887 0x952255cdb904a9 0x2222268c7ff121e 0x7a444382a71e0e)) (q (w 0x319c24683ff0e4e 0x88c10d88371116 0x1b94160448d83a6 0x17145ec88890b16) (w 0x22540b08db50552 0x101c0e984d1091a 0x55c0128a85017a 0xb244c8897b1126))) (q (q (w 0x222c25582c504e2 0x86c22188370fc2 0x1ffc12a8223111e 0x51454280f282c3) (w 0x1ffc12a8161025e 0x97c58b8e0082c3 0x36d46cd86331bde 0x1a9459789391286)) (q (w 0x27e42238a0a8553 0x188c15f8bee8583 0x11c4fc82c11592 0xae634b82b88583) (w 0x35a41b28a570611 0xde427289c70012 0x11bc31183c707e2 0x335c15c8f65181a)))) (q (q (q (w 0xb0446b8f0d181a 0x1f3c51c8e9e8573 0x206c72784750f2e 0x139c61b42b98572) (w 0x33640d80cd0b76 0x8b635c822d0cf1 0xefa066c0cd0571 0xb9448f42b987e2)) (q (w 0x171c6b28e6b12b6 0xb262378b7e8583 0x19f2172c1450f9d 0x144461d82b91ad6) (w 0x56461943bf89ca 0x5d4010814a888f 0x12361118251047e 0x3c5a255cc731e01))) (q (q (w 0x11ac57444d189c2 0xac16944f58842 0x10944eb8363020a 0x30ac17a84550206) (w 0x13946a145039356 0x31cc06c837a8a0b 0x369c52982b88a0f 0x18ac2dd451188de)) (q (w 0x137c6a145219b16 0xac433e88be8ab7 0x294c071855b121e 0x1f9c210846f0402) (w 0x3702071cd6b09be 0x283469f852509ba 0x93c32886550452 0xac44538aab1172)))))))) (q (q (q (q (q (q (w 0x10f445f82d91a86 0x22ec071865b0d2e 0x35ac26f87e70372 0x214210846f090a) (w 0x39c45e40e38002 0x19ac15885f91286 0x1104054878d0096 0xc8c45f8da70cb6)) (q (w 0x11941f889851862 0x156e210846f09ea 0x11bc178884907d9 0x141408645758842) (w 0x24fc32d8575117e 0x1482086c42108de 0x434071c55b01c6 0xd940228784821b))) (q (q (w 0x2d6419485110152 0x24fc32d810d0972 0x38c1fc82f11036 0x305a071c42108de) (w 0x3aa086c32b1772 0x43440d84b98152 0xbc4210893f0cb6 0x1f4a288c46f07f2)) (q (w 0x148631088db12fa 0x156e46b8bf111b1 0x15042ad8aab0a41 0x235447288d28a43) (w 0x118c25e830b0a42 0x141c2888061145a 0x33740718085181a 0x206c05c83ed00fa)))) (q (q (q (w 0x108449f865b021a 0x1f623783f905e2 0x212446d8a390fa5 0x1dd44a3876c8a0f) (w 0x206c66e8c7301b2 0x108449f865b021a 0x141423783f905e2 0x3374283451180fa)) (q (w 0x108403e850507da 0x28b203ec46f05e2 0x1f406c851101d6 0x108449f865b021a) (w 0x206c23783f905e2 0x43651c87ce80fb 0x6225cc4b91459 0x119422f8017006e))) (q (q (w 0x199462983cf01ca 0x1f4210846f0cb6 0x117e25e8d42806f 0x11b2282cc6b0f9d) (w 0x16d42e487310eae 0x11b626e84d51442 0x11b4283cceb11b5 0x22cc7bf88b088db)) (q (w 0x1124073803108da 0x42a08aab067a 0x1e140dc85a50a0a 0xf4416c845f181a) (w 0x1084237829d07da 0x12f405c80e3010a 0x41401b84b88373 0x118a0dcc4bd0372))))) (q (q (q (q (w 0x8040758459038a 0x12520e2c46f1862 0x119446e838b09be 0x71433280eb05a2) (w 0x1194546801488bf 0x141a231c32b08de 0x2394458446d8e06 0xcf4018846d1166)) (q (w 0xcf401882d90ab6 0x69c1338cc70dae 0x34b42dd41018202 0x116c6a18101092a) (w 0x314c21e845f08c6 0x196c33286930d2e 0x214210846f038a 0x4060dc807d01c6))) (q (q (w 0x6426f8037022d 0x441e880a908ca 0xde080807d08de 0x235428389531441) (w 0x25ec42482711166 0x6e642488d88203 0xb6433280b90202 0x1a5c210865b087a)) (q (w 0x38c01b81cd0d26 0x116c6a1846f010a 0x1e12071c07d08c6 0x11bc63980e31a96) (w 0x3640e2803701b2 0xde03e8421006e 0x71479184df0031 0x110432d865d1862)))) (q (q (q (w 0x11bc01b807d0842 0x1db451c801a81c7 0x92c21f82f70ed6 0xdc220865b0402) (w 0x38c237807d0842 0x45c058849481c7 0x30c4071801909be 0xdc220865b0cba)) (q (w 0xde210846f00fa 0x22ca03ec84911b5 0x86c61740e39092 0x21dc73787fc8203) (w 0x1bba0e2c871022f 0x73634b86b709d2 0x1b541c48cd306ad 0x5ac1a14201806e))) (q (q (w 0x279c56782e684cf 0x1eb45658af285cf 0xa5c09242f7834e 0x177c2ca85348687) (w 0x59429c43d185e6 0x110c442445b8b3a 0x261a22fc42d094a 0x52a0efc1df03c6)) (q (w 0x339c36686a90b8e 0xb346ef41e38d92 0x50423087a0859b 0xb12231cad5150a) (w 0x88c6598463080e 0x21740b0888504aa 0xe5a231c88f0436 0x149c4a78dfb017a)))))) (q (q (q (q (w 0x88c28b856b13fe 0x24c09d8072872f 0xdbc5ed83b5012a 0x1c5c3ae8205063a) (w 0x14fc38082a30e7e 0x1943d0878b0146 0x66402b806900d6 0xe5c0ab815902b6)) (q (w 0x118c19e85a304aa 0x248c0b9817502ee 0x20dc2b5851714ba 0x222430b85f90436) (w 0x3412034c88f0c1e 0x2e9c05c8b710846 0x3ec1e480f310e2 0x5040a287a1110a))) (q (q (w 0x4bc4498a370f82 0x32cc20382c514f2 0x88c44788371116 0x185c034888704aa) (w 0x1a6447821b0c2a 0x19243d083d319c9 0x33f2039c5a309de 0x12f4324809387a6)) (q (w 0x12f404940958dea 0x28841a280f68127 0x223c04986470b8a 0x24e37a84bd09fe) (w 0x4dc0498597110d 0x217404a858b1112 0x32cc37a84bd00e6 0x58444282550446)))) (w 0x1ffc447821b00d2 0xd3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,89618654216292),(2,1062977070777794597),(3,1805979735667294212),(5,1237125),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1376382),(23,16174882984),(24,16107044936),(26,972894630654926900),(27,123709488275657),(28,139649050722388),(35,2040039),(38,13825794191),(39,1405099412452998472800808536927540671334957074),(40,574474001738252496559116836999),(41,9076798002144061571207),(44,4021845122214286106644),(46,4899381253),(48,1148541614467752086),(52,1148535560844738646),(56,1013428127618637984),(57,4888650038623700146408881289674838),(62,139654889177141),(64,9408979012007352016980),(65,2039976),(66,125908511531209),(67,126457260597391),(69,1376353),(72,8523825262),(76,62871743399174749788635270),(77,72846082635002309835554901),(82,14295834792),(85,9408979023553701060770),(86,1835176),(87,563008234047856712),(90,12013756469),(91,68723033800733),(93,118210990243945),(96,139102516093015),(97,50583239565331),(98,55531981676597),(100,5839167517),(102,77077876451015018109108344),(105,66527433515093),(106,1139543212245557417),(107,123703179010133),(109,117107988783156),(110,86321663090740),(112,117108525670452),(113,139653278367797),(114,702643465285042229),(115,76776124611458376775385220),(116,954845044417790005),(118,4990042282019735149658621567631494),(119,139100905914530),(125,4612190479866279927874),(126,1126021967331434643),(127,72845713664088188186992745),(128,1085497267669508265),(129,1031448024021803156),(130,85771907293237),(131,1098997070629675155),(134,1116978477884440629),(136,569512871704852527901645709457),(137,619027450555939875047811031189),(138,8892267504960976068744),(139,1139527260803096660),(140,47152682302493003382161436),(141,1416267479901497172647813991280825999079030850),(143,139103723774005),(144,1130522268021588116),(149,794632),(150,1416263396513094116433585431682831959747797058),(153,7383104138712711135512219638857748),(156,1148557009375387855),(164,30225580730828577084637190),(165,32040223829836485148057604),(166,1148557008704086178),(170,623994324093485889499943641210),(174,1315079681447600132),(175,1315106069726666756),(176,1013427572023623766),(178,125905424130100),(180,508963937866735663),(181,16979255381),(182,851272699623800885),(183,4575269945378930466844),(184,6509699080),(188,80273342496881),(189,123709958062113),(190,1416267480067650652310865052586768851905495086),(191,5172583969359294525661622545039494),(192,11275272294),(193,1026930678082510953),(195,47833453944865),(196,436895898267099168),(197,9076870068535266394199),(198,1130534363857469609),(199,347129557624267791559942967803121201365125),(201,572019281995743291),(202,77078097834465200302645448),(205,47832983986183),(208,37480611392548597035008028),(212,1031443076219117701),(214,16040190086),(215,5839044670),(216,34156213174255431560503375),(217,279807698249713506401535770640),(218,102266259734690),(220,139654620708917),(226,1139528367696822356),(227,252566064586048164061541187588),(228,626470506182461403437137985705),(229,702641815212294197),(230,140203706245335),(234,1139543210634575957),(235,57181517258799),(236,8302034751047790207121),(238,12684861525),(239,7449518127),(240,572014334193319983),(241,20771479608895618989079653222183116804),(242,1139542655241158743),(243,8892371100951109099721),(244,1148550411634475177),(245,9298194951023394496617),(246,3763433057752568733702),(247,12013690932),(248,563003286044237856),(249,72846304058987637320040653),(250,113262516625542),(251,5704687633),(252,2150158270771006149771421127090180),(253,5172635966768994041551097521520782),(254,558512881428783188),(255,17614360195766439160938313898084442116),(256,9335137992516717682876),(260,572023680042459209),(261,76473560957520559727706257),(263,69218862422775455957721223),(266,1117020816062095480),(275,3557064723),(278,77078097897519442973646900),(279,102266595065909),(280,1787969188669833225),(281,9002857882567748780084),(282,42041541452770861791971978035105660981),(283,302086991699690587105714937893),(289,1103494072113332276),(290,1026930677142986857),(291,20605326109423714648438051064108302364),(292,16980549684),(293,16443416628),(294,9335151512112833798312),(298,1384500),(299,16443547700),(300,53331616145440),(302,16644374581),(304,631423777755140872551546732710),(305,37783101282028116576337973),(306,9408979023552426188962),(307,8322211925),(308,631422266118165427859403776105),(309,563012081533165641),(310,1130525566757953671),(311,68725986730013),(315,139100905775156),(316,9076811514592278274183),(319,7969952822025367101492),(320,119860593524904),(321,68009751919490125317947465),(322,1139514070824812596),(325,68725852823612),(326,1139544862317985954),(327,963856087936106549),(328,9335174030110500757672),(329,9408979020801566326836),(330,16980590644),(332,70126147096801535897665589),(334,968391031362986036),(335,1080922741421121609),(336,1008859098793811989),(337,1842008532686258180),(340,314474553079809162984198832194),(348,1080987620258488521),(350,85767611654165),(352,170159960956102633712153737105174216163372),(355,80273342496835),(356,70126220946838673564442760),(357,262474421489161483201370275844),(358,2150185507567564412954014323359748),(359,9335097462319832473652),(360,887298196832829572),(361,896305396087570564),(362,950348591616016516),(363,124804368744580),(366,170159961016954809447304348015367813546030),(368,262470492295739760873408970758),(369,8560320698774203703348),(370,1117016413451517980),(371,309518863138878033458532548628),(372,604184865318429934631098302600),(373,11953868503918762827780),(374,30225949719762040749342724),(375,5071211541165059897277942070722613),(379,614070551430912195864778702864),(380,1121528813736173783),(382,1139527816867717268),(383,1031444175261311109),(384,8560320691625230762117),(385,954875284611965060),(386,1026932878649892996),(387,1026937276696404100),(388,1026937276964839556),(397,6912925703),(398,807170154911494033511581073480),(399,1013431976445870161),(400,12027736550504854511622),(402,17114832948),(403,70125667467950870096281735),(408,38387859393796452441759781),(410,963883583378350214),(411,1035941177416278150),(412,4464575992131244785671),(413,8892402623947866505385),(415,3911101603528149844021),(417,779210707002622092),(425,1148538315932745878),(427,1139534415213011140),(428,563017030140862524),(429,123155772080181),(430,12684009492),(440,1139536064412590180),(443,15053020595190753755202),(445,923326993851793540),(447,76473450461726243992961077),(448,932334193106534532),(450,139099160453205),(451,986377388634980484),(452,1139534415213011077),(453,119860593524899),(455,609140554521360683072675758280),(456,18777536198221792527885992874081648684),(457,563017030140936269),(458,1139506374780403764),(459,36573806527524865042579462),(460,1031441426146369683),(469,76472970819351584565690421),(471,69827377635407),(473,38387896246746154290192452),(476,38387453479846891496267846),(477,9408924972110560174242),(478,76473007681314534593249333),(479,9408852906269715538080),(481,7637744768020833730696),(486,9408807865323961368719),(487,702644564997996597),(488,9003096601389707141321),(493,8255103046),(497,16980090932),(499,9224371956382669398150),(502,972894631594852404),(503,21104030011616604817476130392913756176),(518,116556286443604),(526,6308945939),(527,14757823148216879308818),(533,1139529467276329148),(536,1148544913673674942),(543,118761551593620),(545,1013427578130604118),(547,4612194981816908029997),(549,139654620708951),(554,574473397533597112873734389896),(556,9076811514592278274198),(557,8707894637619649519668),(559,7895769480027804713045),(560,6510157841),(562,1013428127551529110),(569,56079992397856),(574,4612176961917619044372),(576,563005484463366173),(581,441403896880578610),(582,262474421857965747640171921417),(583,1040481),(585,139105000104165),(587,123314344747336099095494722),(589,1013430327111753888),(591,21104029996757394931255398484958101548),(592,314474553374970577862586286109),(597,614083549339026091572433305720),(605,168797668231353641805062934865283362586652),(607,20771479608897131142536888386639151108),(616,9408924968811823866001),(617,1085493417432424617),(630,1099005867796832419),(634,1148536116775346377),(641,4706086072595227548661632122191925),(642,136349911810068),(645,1148544913472446654),(653,15436906723),(655,9335065929974206136480),(663,1139538814198841509),(664,4058752127208774099017),(665,8486403079601895841820),(668,1062977070777794724),(673,1040457422434017446),(675,4501505510174120886311),(678,9408956492909435781240),(679,17114325164),(680,9298194966416557285481),(681,468430990793498671),(682,1076488417469587590),(683,30830043654138991824936964),(684,1085498367650930864),(687,1071984270166769830),(689,9408924972109419585698),(702,1148550411634614491),(707,9187491979034535583942),(708,1085494517279514710),(710,2150183033198864486649485104529412),(711,563017027187785773),(717,563017579627978772),(719,50778684908003906013397045),(722,9408852906269715611783),(727,8560320689428623818916),(728,118761551593504),(733,131956026753228),(734,9076811516241478590662),(735,468430992672546863),(736,7969898772232433369169),(737,4169432579004164341805),(744,8301998713454074265734),(747,262474420603587150627922395140),(748,13429788193594314162220),(749,37480722248663321169739820),(758,73753035317191154129543332),(759,1085471976418680977),(761,4685981958111545188425),(763,1135037413527748780),(767,508963939410526255),(771,972894631259349024),(774,481942341511979081),(776,572010485164662857),(777,12818563159),(780,1013428127148605600),(785,77078356133924276428005582),(786,42374132432687432042625728914939805858),(788,1144045712428351662),(790,16711024712),(791,138552828133500),(797,1139537163924217958),(800,46733808074805),(812,116561655931021),(827,6375858196),(838,132506252411025),(840,5131999341297973902823682334802054),(845,56631157776391),(847,9335178533158962823340),(853,72846304058976641062584484),(858,5132071148470119226005684449681556),(861,6198754584292724645956),(864,1824004582758588422),(872,74961702850856957378822289),(874,16980476092),(876,6510272582),(878,3394583752918373408805),(880,436896997912944672),(882,8892393620049025999012),(884,9408947495057036632279),(890,140203706269886),(893,1751936540138848260),(894,1040422),(895,1080981019094589574),(896,1787965337157812228),(898,1751958533056086060),(900,37783101295547712356818964),(901,3984965149814021595204),(902,21763099804354644795244548),(903,563012082606710829),(904,544994385696727110),(906,69827377619015),(911,30830043577577798159613956),(913,3350821),(914,3186983),(916,563017030878797853),(917,628946386445513125418316988590),(919,14352044320389790793794),(920,14499618272979467206722),(921,1783483730447679532),(923,1819512527466643500),(924,1842030525603495980),(926,9003024536098215444676),(928,3350833),(929,32038784983802034472189980),(930,12684861492),(931,29140346839060),(932,77077876451016664625160337),(933,80273342496875),(934,1139544862251319515),(938,2679109),(941,8449626716386238996644),(943,1787969188669947922),(945,14610298737421724516418),(946,1026900988382969956),(947,900800198816596040),(948,954843394345042004),(949,1139528917520556180),(950,1134987379439861884),(952,3837386678229943779335),(954,1143994578694602878),(955,756672915240050772),(958,10805223477),(961,477434892520071234),(962,131951194325124),(963,3911173667720398561356),(964,11074183221),(965,963850593599782998),(966,1035908187637710950),(967,1008886589873487968),(968,139654083772469),(969,657604719426961424),(971,123709958062237),(972,1139529467276443844),(973,1148557008301678808),(974,508967238012477517),(980,8560262142083443753095),(985,9372080965826292457557),(987,5172479968189566475586767502418069),(989,631415616694129665420070985860),(997,3837377681477190885412),(1003,1085495067304075437),(1005,4899184657),(1010,563003286044188752),(1013,119989097659022580941733892),(1014,1148541614467653795),(1018,4612163456619248336983),(1020,563003284903239712),(1028,7637744766371566289032),(1033,68725651234869),(1034,170158797597617918186886011465999340421166),(1035,50583239565348),(1037,1013427027905683604),(1038,8486515701484524347494),(1039,8892344067803103477896),(1040,76473782548131926531915828),(1041,1031442526463623316),(1042,14647097636781151133702),(1043,572025875709927444),(1045,1139533865389334624),(1046,1139547610023682263),(1048,3837377668281373466660),(1050,1117012568181407864),(1052,1148544913673773246),(1055,11073396756),(1056,9335178535360402325708),(1058,9335133490566424862868),(1060,1040437),(1064,1116972980930379896),(1066,4612194982366663901220),(1068,9408924974859943280809),(1075,56630687973383),(1085,123616465476733269268643844),(1094,2150175607069564678944537427623940),(1109,1148550411634630846),(1110,563003285574426692),(1115,53332153065545),(1121,68723436593188),(1123,131948576833616),(1125,252559717245803276298761584644),(1127,7181320242),(1135,17046683768),(1136,5704687648),(1137,53332153114677),(1138,8523849822),(1139,6308946005),(1140,563009333223923780),(1141,140200551743650),(1143,3557064733),(1144,108313439240333),(1145,136904768676053),(1146,5704745013),(1148,57181517430822),(1149,8523849825),(1150,1319061),(1151,125351507066948),(1153,2150168177918503742550628840783876),(1154,8043501078399339872396),(1155,4899209233),(1156,1007678),(1157,53332153114644),(1159,507957),(1160,140204713017557),(1161,631425892895669301145259712660),(1162,69827377725500),(1164,8523538517),(1166,139104663568484),(1168,9335115469570778382486),(1169,495453140528439366),(1170,140204713083068),(1171,2271904730338006202848682145497134),(1172,1139543212245262498),(1176,4464621033075656753200),(1177,8449626716386238996613),(1178,9187577559522687508649),(1179,8892375591354986004653),(1180,69827377872990),(1181,69826371108951),(1182,7933005284632488460420),(1183,9003024534998502449353),(1184,508966138500735047),(1185,69827377872958),(1188,138554573168781),(1189,8486529217774857560160),(1190,102266461036706),(1191,3557064724),(1192,972894631259349140),(1194,139104396026044),(1195,139104664338552),(1197,262470492037476332793191841836),(1200,628950012817080541043446350025),(1201,74357498236005667501834391),(1202,51682885574663),(1203,16980517037),(1204,1148557008704282786),(1206,1139529467276443796),(1207,1121530463204942039),(1208,9408924967162288111778),(1209,7969952819276588228755),(1210,1139534415481462938),(1211,382843355748802580),(1212,140204712829116),(1213,4026966036),(1214,68723033743380),(1215,563012082607030332),(1216,8560320698775009566884),(1217,508960090515644448),(1218,8523409190731657134287),(1219,4161183782),(1220,1148557009711120606),(1221,745559),(1222,623995533130310267332200071364),(1224,4026966052),(1225,262474119257666047147497807878),(1226,11275468873),(1227,454914145604223049),(1228,9261373541367915528231),(1229,9335097462319832735945),(1230,9335097462319832735908),(1231,9076843046387409731671),(1232,626470203840308023138704752800),(1233,123156577378391),(1234,69827377856604),(1235,76473634987712128990503090),(1236,3984965149812410785837),(1237,1031448024424554697),(1238,508960090381426720),(1239,454914145604149268),(1240,16711860310),(1241,1134986279256858657),(1243,434214),(1244,1031443076219510932),(1245,534854477731978015660810477628),(1246,69825498636358),(1247,4868332964281059952614886513688712),(1248,103365905481781),(1249,846763051944345621),(1255,11073454133),(1256,954873083440439365),(1257,70125999554385140944257157),(1261,981900731069595794),(1262,5704687652),(1263,3556843525),(1266,544997683828957251),(1267,563009333223923732),(1268,8855337954478413062225),(1270,10804690952),(1271,8043748802220925706402),(1272,50583239688245),(1275,9194176532),(1277,382843355278901268),(1280,71333560125763489279221905),(1281,6510256181),(1282,900799097895395409),(1283,92368641007625),(1287,3557031941),(1288,1139548161053466677),(1290,50583374045237),(1291,563003285574426677),(1293,32039928803546089866297350),(1294,1220640),(1296,544994935452770372),(1298,131948576833584),(1299,1139540463466348708),(1301,1315079681447600149),(1302,9076811516241478590614),(1304,4990047236500344324696610778431656),(1305,563000534983155732),(1306,563017031214342189),(1307,68723033915421),(1308,8389042205),(1309,3557031955),(1310,109962438246420),(1311,1040434),(1313,69825901289545),(1314,495453140528291910),(1315,495453140528324678),(1316,4169432575156477370376),(1317,572024230469492830),(1319,32040297616812779986280454),(1321,9076811514592278274246),(1322,1013413280788676748),(1323,9408979014206107541666),(1324,9335137996364336988305),(1325,103915527094429),(1327,314470321470415540720478142508),(1330,8523849815),(1331,123709957996689),(1333,1013428677173125280),(1334,8892344072205848141984),(1336,563017031214735420),(1339,56631157776457),(1340,1148557009375502524),(1341,69827377684542),(1344,9408879917970197176486),(1345,508963937397014545),(1346,963856087936049173),(1349,127558852305022),(1351,9408852906269715513494),(1354,4464621031974131597329),(1355,72846082459336082153635976),(1356,75566940564456010818404530),(1357,1148550411634221218),(1358,562996688168853533),(1361,140204243140731),(1363,1080989268317249641),(1364,8412670170691841892436),(1365,1080990369707925609),(1366,1085491220154351823),(1367,1148550411231887567),(1371,454914145604149277),(1372,4169432588350818648072),(1373,53332018757661),(1374,1148557009710989502),(1376,123314603042287727034376258),(1378,53332488708128),(1379,1040478),(1384,507923),(1386,1318932),(1387,53332421550148),(1388,1148557008100319422),(1394,1035953269560516713),(1396,9408812373322977894601),(1399,1144034165945630846),(1402,508960090381459488),(1405,4612231016111485501508),(1406,8449581680389965119635),(1410,140202833731759),(1411,534854480019712092008292262036),(1412,9003056068993060839629),(1413,8389484636),(1414,563012082741321796),(1415,139105000128673),(1418,9408965508355497582782),(1420,9408924972108949561510),(1421,307042983687519092713074475052),(1422,1040453574143418569),(1423,25390246441303524251942918),(1424,9076798001594171465878),(1425,558512880086581315),(1428,544994935452770340),(1429,3837386691975651647561),(1430,3837386691975785865248),(1431,4612235519711716900941),(1432,9408924972660920287408),(1433,486445941273698372),(1434,468429892825489444),(1435,57731273441367),(1436,1013428127551528980),(1437,8523702366),(1438,77077212210542447646400582),(1440,3431418694817707868166),(1441,3837377684776262672452),(1443,1071983720276877513),(1445,72846340826363998915141768),(1446,8892407134146174632152),(1447,3837359659931050491912),(1448,108312969494662),(1449,468427692459982865),(1450,1026940575633997924),(1451,9335137994714801275044),(1453,468429892288651341),(1454,58830852235332),(1455,69826370846779),(1456,586853704731496090487578239174),(1459,7010555477212431384733),(1461,2271899778577775274351287710793772),(1466,631424382328659081766752018552),(1468,9408947495606255190178),(1470,1117003217701371920),(1473,69825498677328),(1477,8412697195593711812805),(1478,122408425186410819356295234),(1483,6308945958),(1484,572025878663061566),(1485,139102583545977),(1491,1085493418036633776),(1496,8523726907),(1498,77078245480486929828659406),(1499,77078356133924276226678990),(1501,572025879736934462),(1502,968389929234120836),(1503,7564011834922329342097),(1504,9408965512754818957487),(1505,1148557009375371469),(1506,1842000837849948164),(1507,4899209223),(1508,68725181661213),(1509,4612154448320548937801),(1511,1067478469435760772),(1512,807168341448901064183173947460),(1513,3837386691974577856580),(1514,1080990367828877417),(1515,6912622599),(1516,2150190453584585924434242635448324),(1518,696349),(1519,53331683303456),(1522,1076486768202145926),(1523,119859250946199),(1524,508960090515800137),(1525,53332622778385),(1526,508960089374457885),(1527,1013428127551529120),(1529,981901280825409620),(1530,4464566976134219612168),(1531,1044961020786016365),(1532,8892375604549595537584),(1533,1067410293070250052),(1534,1080989266169765993),(1535,53332488675360),(1537,508963389319012425),(1539,1035937876733272169),(1542,1966243),(1543,9297915703657107390549),(1544,1080973873006977129),(1545,6510272592),(1549,4503229787095005882048728666259588),(1551,140204713083037),(1552,1148550411634647206),(1553,1220705),(1554,10810269458237556883522),(1555,7563885732483294199953),(1556,139649251811423),(1562,563003285842878496),(1563,1013431976244928713),(1566,52232909922324),(1567,140204712829085),(1568,1013428677844263057),(1569,712771),(1571,5704802357),(1573,15053034108739421585474),(1575,161635054796806),(1576,598033),(1577,1098997070630109317),(1582,3557031965),(1583,6509994013),(1584,71335183677961896652873934),(1585,67076786634805),(1586,37783433377475084505653318),(1587,1148550411030347951),(1589,237588),(1591,1139537160501665897),(1592,1085491220154343625),(1593,972894630990553221),(1597,563003285440069692),(1599,139103590523068),(1600,6308945982),(1602,1117024662406365289),(1603,434205),(1604,140201759989950),(1605,1139529467276435661),(1606,3837283095438514462741),(1608,1148555360108077278),(1609,3984965150914137202761),(1611,1148550411231813822),(1613,963886879765110888),(1614,563017029805056045),(1615,16980476061),(1617,1010193228122421062063626649629),(1618,1031442526463664276),(1619,9408961008055680147657),(1620,1643850149081956356),(1621,6509797396),(1622,1139548161054703789),(1623,77078356178959722744570018),(1624,8523849838),(1625,1564722),(1630,631423777164660360175984369734),(1633,123709957996701),(1637,72846340682231216505757705),(1638,9335137996365948010660),(1642,9113790580479540109508),(1643,1139547059529613432),(1645,3984965149814021595209),(1646,1139528917520589001),(1647,9408924972659309617328),(1648,72846340893922941463986312),(1649,139652204519508),(1651,563000534513369133),(1654,14965989458),(1657,4686036001855420047430),(1658,103907406004244),(1660,572025879535558743),(1663,631425591254555267487008948396),(1664,15944260919304),(1665,1076422440597127248),(1666,1031441426750709908),(1667,6510313559),(1670,29139004432392),(1671,8523620432),(1674,76473265976262312764678197),(1676,125908377215139),(1677,123709555335328),(1679,1085491219550249120),(1681,9335137996365679403184),(1682,8892344075504449749137),(1683,139104395829405),(1684,9003096605238333579460),(1687,9150490364358582894712),(1689,454892702778163205),(1691,139101979844796),(1693,56630687899667),(1694,508967238012370989),(1695,572024230469156911),(1697,1085491220154327241),(1698,54432000286740),(1699,6510305367),(1701,1085491219550249117),(1702,69827176570927),(1705,139652338819167),(1706,1040471),(1708,468429893160902701),(1709,901257829432703996034072281156),(1710,1062977070777933987),(1711,20771479616321144268780476713712910342),(1712,9408852905719624155286),(1713,1085491220154261664),(1714,68726725238869),(1715,10810246937490305335305),(1717,1040455223679312073),(1718,8523726935),(1720,8523726910),(1721,572024229798355023),(1723,124808865546388),(1724,53332622811168),(1725,1148475086497046601),(1727,1747451633954234372),(1728,4169459613798484222000),(1729,1008926177124515936),(1730,76473819441644812828483746),(1731,262470492037476332790507159556),(1732,3837359664329499680836),(1735,5704687645),(1736,116558701961237),(1737,1067448230181314708),(1738,2150173130585465956269840052797468),(1740,262470492037476332793527386156),(1742,32644834507263269157642261),(1744,119687567288493311217205314),(1745,68725181423645),(1749,279808000370424893023302664236),(1750,1135026966690889852),(1751,1035947774888738918),(1752,68723436593172),(1754,69827377856572),(1756,1564725),(1758,9999654948),(1759,16980222125),(1761,4169450606597887303728),(1762,563000536660934709),(1763,309519165997544756919495245870),(1764,163857),(1765,1342316552),(1769,5704687624),(1771,631422266376491896438263136413),(1772,454910296508039221),(1773,56080931921940),(1774,454910297112125460),(1778,2150190453584585937947240675246101),(1780,572013783632502857),(1788,68726724976693),(1789,468430992873914404),(1791,1148475086497046598),(1794,21104030014093391959346481739516624959),(1796,1139543212245418153),(1801,1315106072478261252),(1802,468425493705203782),(1805,1117015860944035927),(1806,1144000075715485717),(1807,4990069519723467428909853051265186),(1808,9150598490336890331256),(1810,9335137994716478775460),(1813,76775091562265602277638350),(1815,8855337961076086874140),(1816,56631359103055),(1818,495453140528414767),(1819,1842008535035191302),(1820,572024227046481959),(1821,2292169807571370293487072987627524),(1825,1122336),(1831,9408956494009484279928),(1838,4899110919),(1839,1044962115666583639),(1840,9335034403677772824780),(1841,77077839584549018143350918),(1843,1112516666678870180),(1844,1368114),(1845,2535563671855448907461402672087084),(1846,1085491219751608480),(1855,1148555360443547701),(1861,794644),(1866,9408979020804318355618),(1867,1117002668415320073),(1868,9150666049822886010953),(1871,16643981364),(1876,981897982156275784),(1878,1026930677478531177),(1879,12684271669),(1880,1103503969194827933),(1881,1139548708260118696),(1882,1080990367829262441),(1884,1139534415481471191),(1886,4169459613796068098093),(1888,92369446412309),(1889,8560226109437932765216),(1892,1013431975841890449),(1895,9371981942711529709673),(1898,1035953272043544681),(1901,9408852905719624179910),(1907,1148557009576845474),(1909,8560320698775210991749),(1911,1040457422299799716),(1913,508963937866588197),(1914,1026935627428962436),(1923,144296839433610434885718817571138760228868),(1928,468418346611146769),(1929,9408884439714182652111),(1930,2535581007851001123897026340339718),(1931,1085491220153868433),(1932,1031444175731146949),(1935,262149),(1937,9224371949235441213587),(1938,32040297639337375192899590),(1948,139104999874717),(1949,9335137994715606663337),(1950,139104396026075),(1952,56631359103049),(1954,1013431976244912329),(1955,8449590689239293116622),(1956,609133602681357510002217107588),(1957,123709555343549),(1958,628946386445504106124769886382),(1962,18777536198221792417160497933645725740),(1965,1044962120633180246),(1968,1148557007630540963),(1970,1148557009174143191),(1973,959356338948612199),(1975,51682885623881),(1976,923327541929648231),(1977,2150170653798176453410861072367660),(1978,119989687954832939647385604),(1979,50583239294995),(1986,1335416),(1995,74357129229057803179671686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4049c9b11121 0x109477580e480d3 0x1a1c21e843f0ce6 0x5204ac59505ea) (w 0xb541e8806519c2 0x41c33984230532 0x1a1c68c843d0352 0x25604a859505ea)) (q (w 0xa6416a83f3041d 0xbd468c842513b6 0xfcc193413b8b2a 0xb541f64205802a) (w 0xbd404a80351a32 0x8141fd87a8841f 0xb8c339827e840b 0xbd4102820e84ff))) (q (q (w 0x8162ca809504fe 0x108c17a809507d9 0x6142af4095840a 0x1a1c7778d290c72) (w 0x2541aa859505ea 0xf4c6874185814a 0x2de431c8cd4840b 0x1fd43d2420f8dea)) (q (w 0x12f427f813f0f4e 0x134c1e9854f041e 0x3464315868700d2 0x61417a84090b2a) (w 0xe4052809508d6 0x1bc20c2c42d040a 0x4fc3d842058a9e 0x1ca107c9a50a02)))) (q (q (q (w 0x354c27f84f7172e 0x6640b98205041e 0x19b42e2863f0c72 0x61473389810a72) (w 0xd7c20483d30b2a 0x11ac17a80a509a6 0x4fc3d04073812a 0x14d20c2c9b30182)) (q (w 0x17745ab845b1a2a 0x8162ca82f50d0e 0x13fc10284c91125 0x1cc0c280a507a6) (w 0x1ce04a846b0812 0x296212842313b5 0x12320c2c0b91a09 0x253c07a81bf04ea))) (q (q (w 0x14740c28ddb12f6 0x221441588a31136 0xfec1f980a500e6 0x95404a847508d6) (w 0x11d40398800814b 0x3646824073812a 0x1ce0528072840b 0xd9c02a883f0331)) (q (w 0x341406f878f00ca 0x61410d8073040a 0x25423a82f50b2a 0x55c5fb86c680ab) (w 0x9f451b80b70ca2 0x165417a80550f86 0x11d4235882b1146 0x59202ac255012a))))) (q (q (q (q (w 0x26041e889330276 0x1a1c02a86730846 0x25423a88010b2a 0x1960f7867880ab) (w 0x24ec38a854b124d 0x12645cb89bd1676 0x2e644d282af0952 0x2ba039c4c70002)) (q (w 0x1544078807067a 0x25423587ff0182 0x7be0348894814b 0x81607980b91aed) (w 0x15602a82f5026e 0x253a09dc4230275 0x59409d8157030a 0x29449985951302))) (q (q (w 0x156343805507a2 0x15404a84791d3d 0x61662f87ce814b 0x932107c4c91121) (w 0x308c682427f9c12 0x11d44508ba70276 0x29404a847900aa 0x154406821b02ce)) (q (w 0x2282052c09508f2 0x11d423c8055026e 0x23ac3784055812a 0x2941028980812b) (w 0x15602a82f50b2a 0x41c42882150f51 0x11d417a868718e6 0x15445089ab0572)))) (q (q (q (w 0x29409887ce814b 0x41e06c8afc814b 0x34ba052c1370149 0xfac609413b81be) (w 0xe6409d8d7682cf 0x6a4697413b85ea 0xe646974107820e 0x41c1b08981005a)) (q (w 0x59c5be402d8276 0x2242083c05511a2 0x34ba083c107010a 0x11d417a843f0056) (w 0x3432015c1071142 0xd401687cf00ae 0x228423a82f50056 0x1e12015cb7d020e))) (q (q (w 0x154652829d01b6 0x38465587ce805b 0x5943ad40358172 0xbd401a8d77101a) (w 0x11d410a8454806b 0xac68c80351142 0xae410a836c806b 0xbd445084751356)) (q (w 0x1e1a06dc02b00aa 0xc0440640e19316 0x1f3c1cc878501be 0xba41968bff095a) (w 0x1a1c28c8583131a 0x15401580a505ea 0x36c042889111ae 0xc64522844c8057)))))) (q (q (q (q (q (w 0x12fa06fc4c50bfa 0x2314427869b1e3e 0x234446b80a50992 0x36c042889100aa) (w 0x29451d802b1176 0x13246bc402b806a 0xd40528a0e820f 0xb2c1f08c12814b)) (q (w 0x351c26486d9083a 0x234406d80a5118a 0xac08f88bb00aa 0xd601a80851122) (w 0x1dda052c0831019 0x7cc14040db84ce 0x3fe6038ead01fe 0x314c22080a91e91))) (q (q (w 0x1a1c22c827909be 0x304475680ff0d32 0x108401b87d5180e 0x4bc69240a988d2) (w 0xfba07fc0f3147a 0xb641a6834900be 0x33cc07f80b9087e 0x2044348830b101e)) (q (w 0x15f413c84df14a6 0x1fdc3ea8807090a 0xdc3fd80a909e6 0x108423486990c56) (w 0xffc23485088277 0x6a6563881082cf 0x59c102c4bd09ca 0x10844c2813b0502)))) (q (q (q (w 0x31043ca413b88d2 0x11a401b87fb0fb6 0x1ed40ec8994842b 0xdc3fd83f5042a) (w 0x59c14041d988d2 0xe3a0b3c20503b2 0x3fc05c84410cb6 0x4ec0b3838309be)) (q (w 0x3fe01b84690842 0x3ca09dc8e5101d 0x11a456384bd02f6 0x1ed20b3c0230172) (w 0x9c413e8147160e 0x200c54189bb0f2a 0x203c125868705b2 0x59c4b68441087e))) (q (q (w 0x1fec05484690842 0x2a607f880b006e 0x2a43ff8a6501b5 0x5f449340a98046) (w 0xacc1558453061a 0x262c5218d6d09b6 0xfc15140db94f6 0x29405480ac81ff)) (q (w 0x2b615c85088153 0x2a43fe8a110529 0x75404d8eb282cf 0x2a43fe802f0926) (w 0x1ff4017809a82f7 0x2a4041880d1936 0x143c76089ec82fb 0x76605487fd1986))))) (q (q (q (q (w 0x143c0ec8147140d 0xa020ecc02f0ff6 0x1b6c01142058bd2 0x18dc0dd8e6a842b) (w 0x59c4074299934a 0x36d2171c6a30d4a 0x8540d442dd85ba 0x1d406e81248353)) (q (w 0xba61f287e481bb 0x11bc0f382b91461 0x1a642c185191ad6 0x258c23341e78652) (w 0x1a6428c84bd084e 0x30a217ac3290b06 0x14644cd82811e26 0xbd40f388010b06))) (q (q (w 0x2cbc70242f58352 0x250c26084cb134a 0x8c05d880b0d4a 0x12943fb8807005e) (w 0xbd440780a90ffa 0x2d1c0f385f91002 0xec5de41e78352 0x1124185832108ce)) (q (w 0x8a17ac6990a82 0x18c2180c1730dfa 0xc042ae432187ae 0x205a180c6990a32) (w 0x32c2193c0cf08fa 0xcb640783010bf2 0xd164a180cf0ced 0x17e405487fd0352)))) (q (q (q (w 0x1a0440782570602 0xd1401143558046 0x17e405487fd0352 0xdfc4aa43458602) (w 0x1cbc6bf881686bf 0xf7c1238747003a 0x18c43198235075a 0x1fdc40385c50bd2)) (q (w 0x33c61e880f0a3a 0x7605487fd0ff6 0x14dc16c815713f5 0x7211ac0cf0a6a) (w 0x2a43fe8235190e 0x203c1af880b190a 0x79c28c81a9068a 0xc042fc808b008e))) (q (q (w 0x187c102401d86aa 0x59c1ca86d50d66 0x14643ea82cf07c6 0xcb400e83550602) (w 0x51418f401d8046 0x371c6da8299181e 0x1ff43fb88070d7a 0x81436a41678152)) (q (w 0x59c40783e3134e 0x5cc2b2832f08ae 0x35342fc82210452 0x35c4127825304ae) (w 0xac4400890f1212 0x12f426784d509ba 0x202c34c85190352 0x8c00e85670afe))))))) (q (q (q (q (q (q (w 0x3d4219834c82cf 0x8c40a080dd05ea 0x1cc43b187950eae 0x6ec6b289a5152a) (w 0x1f5440387430b9e 0x1a9469f826b0fee 0x11c40680a90ffa 0x1d1408582290456)) (q (w 0x8a416e8167097a 0x34fc0d48943076e 0x159c011826b0d4a 0x1fec00e857f1016) (w 0x1fdc05487fd03ce 0x2f243da40dd900e 0x2a43fe865701ba 0x8ca06ec24f0446))) (q (q (w 0x30f405c81678a5e 0x1a040d480a90ffa 0x1a040b3420587c6 0x3974170416787c6) (w 0x8140b380b90872 0x195c11586e3076e 0x6a440382210ca2 0x1ff40f387fb003a)) (q (w 0x37440780230152 0x8c158890f049e 0x3763ab8bd0803b 0xf4c1f48a670f29) (w 0x17ec0de893102cf 0x7c20c8f74837b 0x10ec21a83510692 0x176c62582db07be)))) (q (q (q (w 0x371c0de87330e72 0x15c425e87f7100e 0x18c20dec0a90ffa 0x15c425e81bd02ce) (w 0x133c26a88010bf6 0x2014406851d0352 0x59e0d484dd003a 0x11c42c38279066d)) (q (w 0x20c0b341bd8d26 0xaac0c9880482cf 0x1a0417186e28327 0x20142fd8943101e) (w 0x740c981670566 0xb6c1ee834882cf 0x123c0bd88008327 0x37220bdc1671016))) (q (q (w 0xec418b82e1017e 0x281c242834f06a2 0xffc20582810f2a 0x201c0be81d907a6) (w 0x20342b981a9097a 0x20140b3880b0106 0x2fe05487fd003a 0xb6c1ee8c8d0311)) (q (w 0xc5c0e18a1b16d6 0x12941ac811b134a 0x1a942b984c10996 0x46c05f88008237) (w 0x20c406817b101e 0x1ff43fb880702ce 0x20140d4851d0152 0x13740d440bf803a))))) (q (q (q (q (w 0x46c6a6849e8237 0x17ec1548bbb0b9e 0x1fdc403802f1016 0x2a43fe80bf0ff6) (w 0x46e352801d100a 0x1ce426a84dd06ed 0x2cbc5dd825f0566 0x70c3fb88070bf6)) (q (w 0x59e4d286a50d92 0x46c0b3802f1015 0x201405f87fb0352 0xb8c048411b803a) (w 0x2004638880b0bf6 0x46c4078681099e 0x7440281a9097a 0x1fec05d80bf0ff6))) (q (q (w 0x268a00ec023017e 0x743ff81a901ae 0x7605280a90ffa 0x24602383830379) (w 0x57c20b82db1849 0x205c21b843b0052 0x194467340bb819e 0x46e05c8232817f)) (q (w 0x22c40081450c31 0x37639880dc8117 0x1d1405c8285101d 0x6fc0ac8ddd1b6a) (w 0x1494295865302ae 0x2a43fe89d10b96 0x7440187fb0aee 0x2fd4020825082bf)))) (q (q (q (w 0x5743908d670d82 0x1ff400e88030fee 0x377406780250152 0x149429586550ca6) (w 0x15dc05487fd13a2 0x57c00e88030ff6 0x327c407415f8116 0x200c0af85c50b8e)) (q (w 0x2960528023003a 0xddc01282391789 0x17543e58ad70876 0x24543088ead0ba6) (w 0x20c252880d134a 0x27443fb8807101e 0x1ff43fd801d1006 0xfc37d415f8152))) (q (q (w 0x2d6c0c9871d06a2 0x9420c8b1b02ba 0x1f2c4cb81c302bb 0x59e56b870b0c22) (w 0x2c6c3918a2b0a55 0x1b5a0bdc4a3092e 0x626351864d17f6 0x4ca0c9c1c31351)) (q (w 0xecc397817b0ef2 0x2b5c35e84a30312 0x4ce124819304e2 0x1af409981670875) (w 0x59e36e87ca8267 0x14a458d864d0765 0x2c6c292417b8a56 0x10e432786530766)))))) (q (q (q (q (q (w 0x59c251817b0472 0x2b5c35e81930266 0x19340968bd08267 0x1cc464985250eae) (w 0x1dea0bdc4a31636 0x149418885d9104a 0xecc1ea864d0692 0x2e0a0c9c4a302f6)) (q (w 0x1c2c3088b1b16b6 0x25dc41881590326 0x2b5c22487f7100e 0x2a43fe801d1006) (w 0x10ec0ae89968327 0x57656b870b0c22 0x5740bd81890765 0x5ee1248ad70d7a))) (q (q (w 0x3761d9812d01b9 0x149466d864d0946 0x5ea0c4cad71926 0x193406e417b8382) (w 0x14a46fd87cb166a 0x64c13b818902f6 0x201c7568ad70266 0x200c4e884490fee)) (q (w 0x1ff43fd80a5003a 0x20440af86bd0152 0x1b5206ec08b042a 0x1ff413b8c930b8a) (w 0x200c2b6815f0152 0x201404587fb003a 0x204406e880d008e 0x167c3fe4133842a)))) (q (q (q (w 0x201400e88030152 0x2a44e88133008e 0x22c3fd801d1006 0x60206ec0dd101a) (w 0x744018ead0ada 0x1b0c21d41338ff6 0x75425e813a82f7 0x202c05487fd1ac6)) (q (w 0x20040118145014a 0xf4c35d413b81ba 0xa0426f8cc31e2e 0x2a44e887fb02fa) (w 0x294405801d1006 0x374400808b0266 0xbc5fe408b8276 0x20c4068c9b1d5a))) (q (q (w 0x22e054801d0116 0x1ed405480c90ff9 0x34cc65440a58116 0x195c20c8d5b052a) (w 0x39746ee86b30962 0x3b0404d8281156e 0x2943ff87f703aa 0x120440789d10c56)) (q (w 0x1ed401787fb0266 0x1ff400e88030116 0x3440ae409b8152 0x1af43e589af0382) (w 0x2744099815f0312 0x129c01780230ff6 0x1fdc403809b1002 0x7440180a90ffa))))) (q (q (q (q (w 0x18ac052808b0f6a 0x13943cd80ac805f 0x195c51f409b88de 0x2a43fe8ec10872) (w 0x29aa056c08b0046 0x2ce475c828115aa 0x3b04655880108de 0x128440780ad13a2)) (q (w 0x2034017880b0046 0x1ed405287ff0106 0x1ff400e88030116 0x7640387f70152) (w 0x3cc11e813102dd 0x2bba011c223129e 0x11bc75c8bef14d6 0x51470e80f2805f))) (q (q (w 0xbe441802f025e 0x1394284408b806e 0x22e23784050116 0xba041c25b0105) (w 0xbe01b808b0136 0x5ac44180c111bd 0x25e2045c02f112a 0x1e6c15c87fd1e96)) (q (w 0x96c316847b0c56 0x63c16a409b867a 0x24fc0828669084a 0x2c1441a8c8b1036) (w 0xc9477380ef0f36 0x1fbc4bc8475187e 0x2964ab86b119ae 0x29404d816b1361)))) (q (q (q (w 0x10b40b584428137 0x2a6138828e814b 0x110c4bc8c3f064a 0x9c46c8897a815b) (w 0x24941928c1f0193 0x32c783839681a3 0xc6c15382ad017a 0x1a041b8890f0046)) (q (w 0x45c19280d10446 0x29405681fd0182 0x4017808b0136 0x2b1c017c33d0d7a) (w 0xfe42378509097a 0x11bc75c89608117 0xd940cb806c8137 0x310407383090022))) (q (q (w 0x26c1f8832316c2 0xdaa068c03708de 0x9542ce8d9113ee 0xd94296836a81bb) (w 0x34400880dd00da 0x4bc0a2800b01ce 0xfc42328bef1882 0x1b6c045809b0646)) (q (w 0x462378037005e 0x2fbc036c2c30da9 0x1b4535408b8022 0x11bc008808b0136) (w 0x110a008c02f0db6 0x1b6008802f1aaa 0x1b4045c08319ad 0x95400e406d8022)))))))) (q (q (q (q (q (q (q (w 0x34610d833a8137 0x3761b88a210c75 0x63406e8a4b1175 0x96c01786d50b8a) (w 0xc400883c5097a 0x1e6416c86a3067a 0xf2c06888410cde 0x11d43418379186e)) (q (w 0x211405c8cf500da 0x34423a809b0446 0x3760368c370796 0x303406e859d0a05) (w 0x346c1e5814501a2 0x26c0368475186e 0x11d44d583bc81a3 0x1d3415c8e2a81bb))) (q (q (w 0x2c3a073c4750d06 0x350c68f84f10d66 0x1b6c06880dd01ce 0x1b43418011005e) (w 0x72008c01d0136 0x2b5468d402f840e 0x3043e7406d8172 0x2c3a068c0c7150a)) (q (w 0x346c03684410cde 0x344079406d8d06 0x11a423b812f028a 0x322428740dd80da) (w 0x243c46c82a509ce 0x37403684771092 0x304445802281cf 0x1b423486bd01ce)))) (q (q (q (w 0x3be225889081cf 0x45e4358a771121 0x17746068db90415 0x4944788033060a) (w 0xbf464f829b1b26 0x37407380b901a2 0x44036846908ee 0x22c019c68306f2)) (q (w 0x4d476487ac80db 0xcc43f88e1025e 0x1b603684e30106 0x51414d84e71225) (w 0x212405c8d911106 0xcc43c86bd0046 0x37642488828117 0x59c5ae8b430599))) (q (q (w 0x39e16f80c502b6 0x3cc3d3812f1d91 0x33c271802318a2 0x1b435e808b014a) (w 0x22e432802280db 0x1af4019885b019e 0x2a9a019c01100da 0x2b6465788eb04d2)) (q (w 0x212443786b109ca 0x5ac42e842d0fba 0x96c75a406d8022 0x159c33d896e8267) (w 0x4ec036886a8277 0x1b6008816b10ba 0x4ee55381831a45 0x11a475c8f471d52))))) (q (q (q (q (w 0x159c060885d0842 0x96c1488eb482bb 0x5760ae886b008e 0x440ae806d10b5) (w 0x2d44d3406d8066 0x23bc717415d92ea 0x17a44ce8c9f02ae 0x146434c815d0b76)) (q (w 0x445538bd50d02 0x1b4a0afc5670066 0x15e45aa86b306ba 0x1b400e821b1a46) (w 0x1f120b3c0330ace 0x197c70f8eb11b1e 0x2d5426f896702ce 0x4434c81c9048a))) (q (q (w 0x348c06785790066 0x57c2b3801d0436 0x3cf46d7416780da 0x86c69181671daa) (w 0x159c019801102be 0x59e036801d0ae6 0x2aa443b8d230391 0x440af81670436)) (q (w 0x1b400e85730ace 0x57c05281c482bf 0x223a0afc06d0ae6 0x356060837101aa) (w 0x3ae41de813b1715 0x57c06a835708d2 0x442bc857b003a 0x35603685670066)))) (q (q (q (w 0x234445d8d850039 0x36fc2bb856d0d9e 0xef441a88af179e 0x11a44798eb90fde) (w 0x159c34183570712 0x20d40238dae8277 0x1b4c1388dd882bf 0x5f66c787ce82cf)) (q (w 0x59c32f8e1f1d62 0x259c3f788bb0d32 0x57c26f80910d66 0x35409d856d081a) (w 0x348c008803300da 0x22ba0b3c5670436 0x720c0c91d12de 0x3542b3818102ce))) (q (q (w 0x348c17f830282cf 0x1b3c494827f0d66 0x1a0417c85dd0fde 0x35409d856702ce) (w 0x59e008803300da 0x20d42f48c9f02f9 0x22ec34c851902ba 0x4ec43f88d10ae2)) (q (w 0x44019806d01aa 0x4ca09dc68102ce 0x15dc4574133808e 0x59c09988d10276) (w 0x4ee06a806d0022 0x22ea099c0110265 0x22442b8815d823e 0x4ec036813311a2)))))) (q (q (q (q (q (w 0x3cec126413381aa 0x159c041895719ae 0x22bc2b6815c82cf 0x4cc0b3825b1122) (w 0xcc03680d50276 0x393c633406d803a 0x112c3f788eb1786 0x96c66b87ef051a)) (q (w 0x24c4b3801d12ae 0x3c5c26f883481ab 0x4d43e787ad1a4e 0x21fc01988e10262) (w 0x23ac56c413381aa 0x1554490413b89ca 0x322c2f18d230c8e 0x83441a8105079e))) (q (q (w 0xa3475c896d0536 0xe2421084690402 0x443f781330d06 0x72099c0d50066) (w 0x354099867b126a 0x349c06486d481ab 0x20406e40c98bc6 0x1834454408197e6)) (q (w 0x1af44aa802310ca 0x23d413880cf0022 0xcc064808100da 0x6407240c981aa) (w 0x126c4b68e6d0536 0xe2421084690402 0x3040b082010586 0xcc31580d50192)))) (q (q (q (w 0x16ec1ae8d368193 0x11a44b68eb90172 0x32401983570842 0x396424889481ab) (w 0x2b606080d5015a 0x34dc215847701dd 0x268206ac0ad12f2 0x3be23b82c3077a)) (q (w 0xa6c3e780d118d5 0x3241be80d501de 0x34605680110066 0x143c37a83d31a05) (w 0xb0c15d81b91c9e 0x1714056806d11a2 0x16ec35986d30d9e 0x324341803301a2))) (q (q (w 0xef41d540ad8106 0x4405684691d72 0x238443f40ad8066 0xb0c63f85aa81a3) (w 0x19ec349825b0d42 0x4bc06840d5808e 0x34423880d481a3 0x34206ac0c90022)) (q (w 0x4406a85bb0122 0xbda048c0c90066 0x3a40048067035a 0x4c43e7891301fa) (w 0x104412e808f01e6 0x15040a68dbf02be 0x3d94311813b0a1e 0x32460686b109ca))))) (q (q (q (q (w 0x33c00880330122 0x23e0dc80ad10fe 0x2400583371241 0x144c1cd8a2702da) (w 0x16ec2d5851f0bd2 0x11c4416825b0d42 0x23c023867b0d26 0x24406480330022)) (q (w 0x22a4011408f815a 0x24634f85eb0047 0x149435e85bb0d66 0x23d413886d50b8a) (w 0x34606784390ca6 0x1af406885e90045 0x171429280c90066 0x194c47a82710daa))) (q (q (w 0x8e03680cf0872 0x16ec35980910da9 0x33c06480330d7a 0x38a048c8f504e2) (w 0x36fc36a813b0bd2 0x9c40648c0d0122 0xb7c045409191ea 0x22e06280cf0a4a)) (q (w 0x24404585230045 0x1b400886bd13ba 0x36fc09d80dc8047 0xcc04780230102) (w 0x8e05680c9181a 0x8c0b580a50125 0xc4c6ff8ce28067 0xcc438885b038a)))) (q (q (q (w 0x1b400880ad0046 0x17a42dd40118136 0x27745e980e68047 0x145c5eb82df1bb2) (w 0xa9c48740338446 0xabc71c898680db 0x181426b83b88103 0x58c00e408b875e)) (q (w 0x2462cb801c811f 0x24e27283bb0039 0xd441a4801f01fd 0x2b625289e6814b) (w 0x26dc6e9803d189d 0xf6709871d0e4a 0x11c46b84a50819 0x214c3c140d18a82))) (q (q (w 0x225206ac86d1192 0x1582071c88302d6 0x3b6a073c55d1cc6 0x88c01e40ef8652) (w 0x4ce020834c81ff 0x7209dc58b0039 0x5dc6c3415d8b46 0x5860b2801c82bf)) (q (w 0x99a0b1ca0513d1 0x13244394165915a 0x5ae4a6801c82cf 0x34a01ac035115d) (w 0x19b4648416d8ade 0x360c0bec4eb1e26 0x21640f4858b073a 0x183c0e687e31536))))))) (q (q (q (q (q (q (w 0x26641294181803a 0x6bc25e830b1922 0xa9434a860f1902 0x360a0c0c181110a) (w 0x2a6c2ac8b311912 0x60437886b70fc6 0x60609d860f0d2a 0x27ba0c1c25f16bd)) (q (w 0xcac2108cdd0d22 0x63610b81d08313 0x32b20c7c8eb0589 0x15ec45d41938bca) (w 0x2c3445f41a98ae2 0x6be46d88d51166 0x6f627484eb0b75 0xb6c3b1823101e9))) (q (q (w 0x10ec61e8c030832 0xe2a0dfcd45086e 0x4020e1c4df09c6 0x1e1401b83090742) (w 0x90c29b41c5803a 0xbcc0e185088393 0x1e142378405038a 0xf4c78841c585a2)) (q (w 0x11a434685090f26 0xb4416c81c30606 0x7563c281c50ece 0x177c1cd86290c85) (w 0xb440d581d506f2 0xbe4428878d0ae6 0x7560e287670f0a 0x143c3b4877d04ad)))) (q (q (q (w 0xb441cd82fb09da 0x5fc2de41d989ca 0x764181842108d2 0x5fe0e2869709ca) (w 0x75434c8b4d0ab9 0xb5c29b878502a2 0xc0c23481c316a2 0x7560e282d109da)) (q (w 0x5443c28c2102fd 0x295400d417f85a2 0x3a44bb827d04e2 0x95c3b48659019e) (w 0xb640bf81d50d0e 0x2d44666876d038a 0x1e14048878505ae 0x4bc483879282ff))) (q (q (w 0x11a43c28e6d0d1a 0x5fc18383050ece 0x13cc06d417f838a 0xe34163874b085a) (w 0xbc43b380110eda 0x35ea06dc17f0f16 0x7458c878d0ada 0x1d9c1bc833502a2)) (q (w 0x1d940bf878b05e2 0xb4406d87f305f6 0x134400d40db8f0a 0x18540378f19146e) (w 0x95432481990446 0x2d4419e83050b2e 0x54400e821b01b6 0x1e14008876d05a2))))) (q (q (q (q (w 0x1542fb8100838b 0x1e1400e81c50fba 0x4406d82d1034a 0x86c2cb81988203) (w 0x102c182801d00de 0x5445a88101080a 0x36e3c280db05a2 0x1e12080c1990039)) (q (w 0x29943b641c58122 0x1dd40bf878b0022 0x35c7c240db81b6 0x5fc3c580db0ed2) (w 0x5e431640db85a2 0x2c6a0bfc307067a 0x494252812f165a 0x3a406782710876))) (q (q (w 0x6c0e0809b0c82 0x2aec56b8dfb1666 0x16243c68ae50a2e 0xb6416381790f0a) (w 0xe343b2830705a2 0x5fc42883090746 0x5fe3b480db0f1e 0x36c3c782d902c9)) (q (w 0x1e120b2c17f0ed2 0x168c395417f8436 0x3bd41bc8f4c83ab 0x1e140bf81d5060a) (w 0x1e3451085c50356 0x743b282d905a2 0x1fc43c581651ec2 0x4ec52c417f85a2)))) (q (q (q (w 0xc145a98793043e 0x1e140bf85890ece 0x1fc406d878f05b2 0x3d6c122417f85a2) (w 0x1fc40bf856718de 0x3d6c572417f85a2 0xd320eac567048a 0xc2c3c9801d1996)) (q (w 0xb5c3c2856116a6 0xb440a88b5105b2 0x2720ecc0db0f1e 0x9bc00d8141011a) (w 0x1e3c16881ab04aa 0x8741bc83a301b6 0xa2c0f841ab8f0a 0xc1477a81aa83cf))) (q (q (w 0xb643b38b530f26 0x6ae00e80db0f1e 0x15c03581710f25 0x2d4410d81718332) (w 0x168c06d878f02a2 0x740d582d10f0a 0x5fe168817f03aa 0x743c285a111e5)) (q (w 0x1e2c0bf87ef02ca 0x168400e417f85a2 0x262c78f89028357 0x1d2c0f4c1370992) (w 0x1d9c1c68d89058e 0xc1406d878f05b2 0x168c0b841f182fe 0x2d443c2821b03e2)))))) (q (q (q (q (q (w 0x1e3c00e82d102a2 0x19fc653417181b6 0x2b942b687ef0fba 0x1e143f98a8b0f1a) (w 0x18b20f8c5670eca 0x5e4023878d0ada 0x2b92023c1710eca 0x7c402388511cbe)) (q (w 0x5940bf81710ace 0x11e06d878f05a2 0x2041a5871512b5 0x37e413d819900ae) (w 0x36d4096809b0436 0x744d284a90932 0xb1c3a581791ed6 0x36c3c7815105b2))) (q (q (w 0x2d44666876d0d4a 0x34643b3878505ae 0x11c1688d5d0b8a 0x2061688f850ace) (w 0x4b621d80cf04ad 0x12944d285c50a6e 0x1e3c16c80810ed2 0x159c666876d01b6)) (q (w 0x1e1416b8b51008e 0x171406781c88103 0x1da425288e90876 0x1e3c16c8f6b1ee2) (w 0x2d44666876d01b6 0x1474001878505ae 0xb442b38081008e 0x46a001c2d11f0a)))) (q (q (q (w 0x129463d843b04e2 0x2060a984a513e2 0x46e3f88e250039 0x11c5a882d70f0a) (w 0x4b4040416585a2 0xb643b48165094a 0x11c06d878f16a2 0x1cc3c5408185a2)) (q (w 0x2a2c0ec85c50d32 0x5e43c2857f0dca 0x34643b3800316a2 0x1e3c02382d10102) (w 0x1dc4151407381b6 0x8cc05e80cb0462 0x126413883770ec6 0x35cc4d28db50952))) (q (q (w 0x17ba096c0b90d4a 0x6943c282710a9e 0x13e407b416585a2 0xddc3b180a50462) (w 0x1b345e984a90932 0x6c0b286c70c9a 0x2d4c3c980bd018e 0x1e342e2812d0fe6)) (q (w 0x1a1c68c876700e6 0x1e3c00180470102 0xb645a8815301b6 0x1ce168874b058e) (w 0x1b3425687450035 0x1714039823304e2 0x20405c868702a6 0xb4406d878f008e))))) (q (q (q (q (w 0x2446ae407396a2 0x2043c28073014b 0x292039c2d1008e 0x5943ba89a50b8a) (w 0x2d4c3c987851466 0xb440408d190ece 0x6c16c8003008e 0x29606d878f04de)) (q (w 0x15c07c84f906a1 0x742cb821d0332 0x5445a88785014a 0x34643b38b530f26) (w 0xc02382d10102 0x26c06d878f05b2 0xb5c3c2811b00e6 0xe02382d116a2))) (q (q (w 0x11e008848f0f1d 0xe143c740738eda 0x3e12040c76d0022 0x2043ef8f611736) (w 0x1ce3b680730fe6 0x2f040da8c5d0459 0x2144060878b0d2e 0x6c475813d0106)) (q (w 0xb5c3588c3f0326 0x1e14341807305aa 0x2063b680110f1e 0x1db404080470ee9) (w 0x3b6c745878e808f 0x21243ba82d305aa 0xe1c7308ea9019e 0x1db4039838106f6)))) (q (q (q (w 0x1e0a040c0470ed2 0x11c3b4874b058e 0x443c740818102 0x2063b68081014b) (w 0x7d206dc2671645 0x101415c40f98096 0x1ce00b80728237 0x1ba208cc2670231)) (q (w 0x102c40f412d8d2e 0x5961bc81f282a7 0x6520b8c47514d5 0x100c08a41798d2e) (w 0x5fe23783be822b 0x32ba0c9c2b71781 0x50c3a441958d62 0x39e34a80e68333))) (q (q (w 0x22a083c137020d 0x145c19c408b8632 0x55635e8154834b 0x720e4c2110039) (w 0x86400e41d98426 0x7ce10d801c83e3 0x720fac5850039 0x164400e41fd8b3a)) (q (w 0x81610e801c8403 0x72035c06b0039 0x18c00e406780ce 0x65e0cb801c80c7) (w 0x13a00ec1910039 0x64c410404f8b6e 0x1dd434b86b1045a 0x9243c282d7091e))))))))) (q (q (q (q (q (q (q (q (w 0xe1c73082d50102 0x1cc1bd80470702 0x11e3b680a50eda 0xd8a040c4991589) (w 0x14ea052c46f0236 0x35820c8c25702c2 0x21240c8420781d6 0x82e16b8003038a)) (q (w 0x1da407980b91045 0x81c6c18783026e 0xb5400182c70e96 0xb4c1c0838706f6) (w 0x642103c20b0eea 0x2943b48d831406 0xb5c103876700aa 0xdec16987850006))) (q (q (w 0x7160e28381070e 0x360c28083d31d85 0xdec1c08387014a 0xb4c3b3878502ba) (w 0x1ac5a542078006 0x390c1b4420b82ba 0x81c252876908d6 0x360c1058793027e)) (q (w 0xc3b3815d014a 0xdec16980470f0a 0x14ea052c381070e 0x38d2103c0910d0e) (w 0x8e44d7420b83be 0xb7c25287cb18f6 0x70c78b806e8423 0x12940f9878f0202)))) (q (q (q (w 0x177c0a880cf13ce 0x14e42e28da30036 0x24400181c5029e 0x70c63880470f0a) (w 0x17144f384a50f1e 0x14e42ef8047019e 0x24400181c5029e 0x754052406f8f0a)) (q (w 0x70e3b284490af2 0xc9c291817b0c81 0x8dc6da417b819e 0x1fb43ba86a5134a) (w 0xb7c3c78767014a 0x5ec2938525015a 0x33c02381c3018a 0x2142037c06f0eca))) (q (q (w 0x1be03781c38106 0x1bc3b481ab11e5 0x390c08041ab8f0a 0x2940ae814f02a2) (w 0x2963c281f30ece 0x79c0eac2590ec5 0xb1c05e82390462 0x3cc05280470e96)) (q (w 0x1b0c29341e781ee 0x84e11f82410caa 0x2f407b823103a9 0xb1c28084990426) (w 0x15e43fc81e70e96 0x11c0d58851014a 0x1d8c05e875e83ab 0xb1c24c8213042b))))) (q (q (q (q (w 0x15e43fc81e70e96 0xf5402381ab10a2 0x8520d5c0a503aa 0x130c079874b058e) (w 0x7541ea81ab09fa 0x29605280470ff2 0x1d94103814f0389 0xb5c0018785014a)) (q (w 0x29609b806f0ed2 0x1d9c3468c510f25 0x2943c7803708d2 0x1be3c2806f0ed2) (w 0x1e4c05c805f1b95 0x352c346843f0ece 0x2960e587850006 0x192432380910bed))) (q (q (w 0x54c05081ad00ee 0x1e4c08a81f30816 0x6c097813500ae 0x1e1464380f301ea) (w 0x240a0a9c0470d7a 0x114c329830d1796 0x1e4c78b84bd089e 0x1d2c163898b18a2)) (q (w 0x1bc3c580470f0a 0x32c3b387650af2 0x21440a980c70036 0x6ae052847508ee) (w 0x1aac31e82830f19 0x53c0a8853b0a7a 0x1a1c222841305aa 0x1e140a285d10356)))) (q (q (q (w 0x1bc3c582d70006 0x2e405284750ece 0xe0a980c70036 0x1e2a00dc6870a79) (w 0xc3c7806f1a0e 0x7a409b8258814b 0xb1c05284a9015e 0x1bc3c580470e96)) (q (w 0x1e3a001c0030f1e 0x1bc3c580d711c6 0xe0e180030ed2 0x47c31d40478136) (w 0x50c54b406f8892 0x17438f40a5840a 0x8fa020c0410626 0x8606580f50042))) (q (q (w 0x3cc0b7810f1eed 0x14e2087ce5d0df6 0x1cf20a7c5df05f6 0x12f44cf41518842) (w 0x2f542b386951986 0x1a946de815482a7 0x1ef40a281530072 0x2c240c88157016e)) (q (w 0x2f5428c85350a76 0x3044368567085a 0xbec343815110ba 0x36f46bb403988ea) (w 0x177c0ab8c6102c2 0xdf41bc8039029e 0x192a01cc56705f6 0x54e1ff85df03e6)))))) (q (q (q (q (q (w 0x109408441558ace 0x4740928445050e 0x1f340a2894f0172 0x6444a48157016e) (w 0x146446985350a76 0x55444788b90182 0xdf401c85730af6 0x1a1c2b382fb02a2)) (q (w 0x10940a289048073 0x2e406384450f9e 0x14d42f48949016f 0x1a1c28c853b02c2) (w 0xdf40b2856705f6 0x282084c4770072 0x4244a7411d83e2 0x146429d816102ae))) (q (q (w 0x42617d86870ace 0x4240d4815311a1 0x11d42b3803910d6 0x244325403988ee) (w 0x17e404a410983e6 0x1fbc2f9853111b2 0x145433686671122 0x1eb474b8a48812b)) (q (w 0x14e4047809482a7 0xe41be837918c2 0xbec34381511176 0x424468847510d6) (w 0x55623b83a5073e 0x1f3c3d68e971a01 0x2e404a807f00f6 0x1a1c0a880391aee)))) (q (q (q (w 0x234423a886b05f6 0x11dc1d2839f0212 0x1ec00e801a80f7 0x11dc1d282fb1176) (w 0x54c435401b82aa 0x2e406c8504803b 0x18c0238425088a 0x7c420080a100ce)) (q (w 0x11dc17d8687028e 0x22ec189801c80f7 0x177c084401d90d6 0x6c1d3409587fe) (w 0x388400e401b85f6 0x224401c837d0036 0x11d417d868702a2 0x6e23b809511a2))) (q (q (w 0x17a44a4807b0039 0x11d404a88d10036 0x1a1c0a888910072 0xc8200dc47705f6) (w 0x10c04e401d8bfa 0x2dc4a740398142 0x14ec2f4894902ae 0xde40fa8c610322)) (q (w 0x59423b82fb0d0e 0x6e00d851906fa 0x194c2288549136d 0x80c2e68dc28087) (w 0x1c143b9873b096e 0x31cc3dd407b8e72 0x25ec05c89ba812b 0x2160428896813b))))) (q (q (q (q (w 0x253a05bcc53079d 0x3662013c029004e 0xf7c6ca402998ca 0x51e69d82308213) (w 0x248c49c85bf1ee5 0x1a9428b8a5f0dc6 0x17540ac852682a3 0x149c11c86ca82a7)) (q (w 0x217a0aac6530c9e 0x15bc2b9889f00aa 0xb120b0c8991296 0xa943e1814103e2) (w 0x31444878c870f46 0x2aa0a6c7e3029a 0x56444b40ab8d2e 0x1564153809117b2))) (q (q (w 0x1adc2758d83121e 0xadc0c9861718ce 0x1f0c52d81d3041a 0x28e44c880bd0196) (w 0x9c404d897b0446 0x228c3f1889b1076 0x59634b81811132 0x57413d89cf0201)) (q (w 0x217c05e805717b2 0x314407980f7054e 0x17bc16287a3025e 0xa940f9817303b6) (w 0x20ec48789b70042 0x88c51b87c31136 0x64604d81811132 0x1b3a0b2c8a302ca)))) (q (q (q (w 0x64e12486b10bc6 0x1ce006801300e5 0x13a456c8db90525 0x71615285ee8357) (w 0x183c2b181cd1b59 0x1540f5407380e6 0x1ad464f41cb8aa2 0x31c3e98f390536)) (q (w 0x8c48841d38172 0x8e52b819509d2 0x1b4c1d0828905dd 0x1ac419288411222) (w 0x6402341958d06 0x2ab20eac00f002a 0x76432541e789c6 0x3b20ecc0910bc2))) (q (q (w 0x3b634b84e50b4a 0x6d20f5cef5087d 0xb1435c861d0392 0x17b2102c6f30dea) (w 0x16ec30e81b5011e 0x142c37a865d0d72 0x81e28c8c0d0de6 0x83621888390b75)) (q (w 0x3c00c80150005 0x139464b86f30d6e 0x28e43e3400f8d2e 0x5145b34015917a) (w 0x218c62887a48033 0x15641fa81d48427 0x15f409d81f31662 0x4c00142158c1e))))))) (q (q (q (q (q (q (w 0x752001c017001a 0x31443d742179cda 0x29b424d82168433 0x11d4286421788d2) (w 0x139c27081d48437 0x3a0b8c1710436 0x13944b887d7057e 0x21da007c15d0006)) (q (w 0x86e42188630f06 0x40210ec29f10c9 0x170a10fc51d0b4e 0x43c38e42218376) (w 0x2f9422e410f9c26 0x1bcc37a866f04da 0x64c0ea42298d2e 0x122a09cc13902f2))) (q (q (w 0x1b0c6a241938912 0x16ea115cc03003a 0xe404f80790112 0x10041fb85ba8113) (w 0x3c8c7cb409f8112 0xdf435b8427066e 0xe42116c6970706 0x8ac6af8a1b1aca)) (q (w 0x11a119c0011cba 0x3600b800d0026 0x4e18b817711f1 0x5e000821d0f05) (w 0x23d44ee8bdd02dd 0x26c11180171136 0x4dc470809a802f 0x5e5ea801710be)))) (q (q (q (w 0x13ea0dfc1bf05d1 0x2ec6a283d51656 0x12941088ce7019e 0x2ee1118001043a) (w 0x286c11981d71cd5 0x36c472e822b04f6 0x226c44f82a111ea 0xbb205dc0010176)) (q (w 0x8462e6802717ae 0x279c7bb843b02f6 0x217c01884a5019e 0x2ee04d82230176) (w 0x2ec44c88b50435 0x35200bcbd5002e 0x3ea05dca030272 0x4252862b1616))) (q (q (w 0x5c34e84830176 0x29e401988968177 0x15cc0b280ab0272 0x2ec3f1889910be) (w 0x5e34e80170906 0x23d41118001021d 0x1ae40b540ab93ba 0x36e405dc6f3058a)) (q (w 0x23d4067827115aa 0x139434b809b01ab 0x2ae200bc017001a 0x2af207dc02713be) (w 0x260c152810f897a 0x4e634b8137049e 0x9643fc80bd1119 0x4dc74580131306))))) (q (q (q (q (w 0x3d520b5c57301f6 0x5ee24c84a90d86 0x88c09c816b1101 0x21cc419887910fa) (w 0x4e600b887710b6 0x8a408a84eb03a9 0x3dc1528d9100ae 0x31441278e8b0f3e)) (q (w 0x88c2418179026e 0x21cc42d869d0272 0x52209cc09b002e 0x2ec51a827114e2) (w 0x243c00982a51546 0x28e43df81450446 0x20cc3ef869710fa 0x442b9888109ca))) (q (q (w 0x1efc6dc801882f3 0x25c40d1821b9472 0x21dc3ef817903e6 0x4444084e510b6) (w 0x5e04d80170272 0x2ac445845f037d 0x222c07d80cf0066 0x2214447888910ba)) (q (w 0x5c6238bd501a6 0x22642b9885e8067 0x1a406980cf1216 0xce00b80330c56) (w 0x21dc4388f4110e5 0xce00b803310b6 0x216c034c5731af5 0xcc40e844301ae)))) (q (q (q (w 0x34f200bc09b002e 0x339c17340338bf2 0xf645ef40ab8446 0x29e20c80a681a7) (w 0x5cc3d181f10201 0x7f40798251026a 0x253c0ab8223002e 0x3d209cca030542)) (q (w 0x280c150813900ae 0x5e634089248273 0x6c20b7c89b02dd 0x9d42e382c10bfa) (w 0x3146ac85ff02de 0xa8444b897b129e 0x42c501889b1132 0x88c555833d0062))) (q (q (w 0xd6c15e8e8a8363 0x5c09c81b1037f 0xaf407941398002 0x110c0bf812f028a) (w 0x4e600b813901ae 0x26a0d8c0d70885 0x144c841398272 0x16ec13882f30bd2)) (q (w 0x303452b8179025a 0x944069815e800b 0x36ac0eb863282bf 0x32c13d86c317b2) (w 0x253c11388c30476 0x3ca0bcc56f0446 0x36c413d817b09f2 0x57a0bdc56f12f6)))))) (q (q (q (q (q (w 0x40209fc223027e 0x1e7c0f8806b1cd2 0x5ec06580bd027e 0x1264254817902ae) (w 0x2204111883310f2 0xcf401881fd000a 0x4fe09c8877002e 0x88c6738bd70291)) (q (w 0x52413a85d68293 0x339c74580cb017a 0x21e40028881027e 0x21cc0fe851d1066) (w 0x5c09c88770446 0x4fe3408c1e800b 0x21e409f80af1101 0x4fe00b833d0272))) (q (q (w 0x21c409f8c5f0f7d 0x1609c8873000a 0x253c6d8827b0295 0x1e746ca413f92f6) (w 0x9d45ec414b8326 0x2f40a5814919ce 0x76c18c854b027e 0x37fc02182510042)) (q (w 0x5140bf8871121e 0x21e41118a370f7e 0xc443b856f1066 0x13cc28e8017067a) (w 0x4e400280111102 0x93c0ff8e8a800b 0x5640ad81498446 0x88c2ff8bd7072e)))) (q (q (q (w 0x21d428b883310f2 0xc42b78873000a 0x4e443b8017067a 0x21c433b841c82f3) (w 0x51405e8ad102fe 0x37e42ff87bf17b2 0x111c5108a39004e 0x15bc41988790446)) (q (w 0x22042e388770a2e 0x1443a81790022 0x5c19e80310272 0x4dc6bc80e0800b) (w 0x21cc43c81670273 0x5e609e8bec82cf 0x39fa002c0050135 0x754274817b8d6e))) (q (q (w 0x5740f98cdf174e 0x6ac0ea41938d2e 0x5ba0d5c0031a4e 0x88c0858a030322) (w 0x23d413880cf129e 0x5fa085c005037e 0x5c08581b1001e 0x54c5ec400f800a)) (q (w 0xa9c440856b0a2e 0x9440d5887503b6 0x364405e8193121e 0x4dc07b80f3003e) (w 0x5c0ae81f319be 0x21dc4198879000a 0x7e00788730446 0x21dc00f816710e1))))) (q (q (q (q (w 0x185c10d401f801e 0x101400886491102 0x7cc00b815d003e 0x26c0078003000a) (w 0x158419981ac8007 0xb52002c04d0aba 0x2a3c4e9842900a2 0x11bc6b5832901de)) (q (w 0x3ec1f28e3a801f 0xb7c13140178002 0x7c01080fe803f 0x227c42f814d1146) (w 0xc2a082231406 0x1467348542809b 0x10ec2e380270079 0x88c25280cf015a))) (q (q (w 0x88c643816e804f 0x1461118050807b 0x2bec2cd842f18c5 0x225c2e380c513ce) (w 0x23d44a7803d00a2 0xcf40188a030542 0x1e8201ec003009a 0x280c442404d83e2)) (q (w 0x223a028c03d04ce 0x2212013ca17004e 0x14401382a11bb6 0x9e0018541007a) (w 0x183c0e6817d03a9 0x14606780ac807b 0x13ec35184bd1921 0xf431784a50d8a)))) (q (q (q (w 0x156474a83d30b8a 0x4ec0c08b310c8a 0x3401381f30c1e 0x3f407440278006) (w 0x16ec09280670d6e 0x3162008077012e 0x352007c201001d 0x6c4006869509ca)) (q (w 0xf2013c003004e 0x7cc307813b0ab2 0x9e013809a807b 0x3c7c07b80bd0aad) (w 0x4dc745890f04a2 0x3a62a080d58446 0x9c43988330006 0x6207ec01101df))) (q (q (w 0xa940f886f50c3a 0x34628890f0f3e 0x216c07780270006 0xc00684e5001e) (w 0x220451c87bf01de 0x71a007c02701fa 0x32c05e89b703b6 0x21c4077c90f1bb6)) (q (w 0x20cc0018541001e 0x11a001c09b004e 0x16ec79183530666 0x2bd2007c5bb0d6e) (w 0x16405640278952 0x36e41144047894a 0x52401986f880b3 0xce4878169054a)))))))) (q (q (q (q (q (w 0x19e03180670f09 0x33740de818908b9 0x11ac60684210d2e 0x2ed450e8120815b) (w 0x16ec178846b0d2e 0xfb207ec4f5025a 0x16ec178846b0842 0x48634b82648217)) (q (w 0x724017854f0c49 0x107c2a3402f801a 0x2f469e86a3000e 0x3a2c0a480331306) (w 0x2324001842d026e 0x5dc07d822307ca 0x243c4db8169000f 0x112445188bd07ca))) (q (q (w 0x1a5c5db800117aa 0x4960a089be8067 0x84c3d187a702d5 0x124092800118a2) (w 0x5aa024c087066e 0x28e400a87c30f92 0x1265db80490002 0x3dc01380bd03f1)) (q (w 0x4dc745808101a6 0x49610e808780ba 0x1144df414d97aa 0x2c461341678096) (w 0x8b407585bb01b2 0x31443d1814102ce 0x1242338001029a 0xc210802f0066)))) (q (q (q (w 0x5343e1402f8d2e 0x4019802f1472 0x204013815e805f 0x3a2c09b8021017a) (w 0x218c432886d0446 0x4017802790be 0x1fe46c3402f976e 0x17405e808104b2)) (q (w 0xce0098e8b026e 0x22e4434804991a6 0x2edc01788c1113e 0x8ba017c00117aa) (w 0xf1c33c84670166 0x2af44c4851b056a 0x1a5c3588a570d06 0x1a058c00d0842))) (q (q (w 0x44878251055a 0x11244518223117a 0xbc0588bd50d2e 0x40a640078006) (w 0x5360fd8b148167 0x119c1e683c70222 0x5320afc00d0d2e 0x22404b83c100ee)) (q (w 0x341c1804b008a 0x12e2a5814a808b 0x339c2c7864d197a 0x11407580a30bae) (w 0x5cc0f8814102be 0x17415282a70f46 0x1f0c4878c5104a2 0x1a5c059889b1132))))) (q (q (q (q (w 0xea40008421085a 0xbc0018a390446 0x22e2003c00717aa 0x1c460889f0092) (w 0xbc058800117aa 0x9c43440078006 0xc01780b1000e 0x11a402c40078002)) (q (w 0x1e04d8003000e 0xc003813701f9 0x3ac4b985ba804f 0xc27a846b012a) (w 0x274042402f801a 0x58445187c304fa 0x2c84056802f004e 0x108434b846b00a6))) (q (q (w 0xcf400180370062 0x317c3e84027800e 0x1adc28d8064805f 0xa74085802d127a) (w 0x14c22e80270496 0x1a5c003846b09ea 0x1e00680030842 0x14ea013c00d12d1)) (q (w 0x7d478c88230f12 0xa940b98260805b 0x186c197890f136e 0x407440458d2e) (w 0x365440a4049800e 0x19605c8e5c80b3 0x16ec51a8bbf149e 0xf7c02c84850d4e)))) (q (w 0x18740d98a5b07ae 0xa940a086f90bf2 0xab415382510f46 0xc2168c51121e) (w 0x88c44d889f0a82 0x1a5c0068a390f86 0x9c4518b1d10be 0x16600380450006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,17114497145),(2,74357498236005668642996367),(3,9408920467961177366649),(5,1237125),(6,163),(7,42374010715944471315572701688405082244),(8,2072801),(9,57181517455367),(10,1135033560404377653),(11,2292169807571997514318474494754822),(12,8301890613867200135325),(13,8449622214986440482936),(14,4169450606599632183369),(15,4612194980716322824245),(16,3557179397),(17,77078356133923726001086626),(19,140204712976597),(20,11419342040930033645279708618764005592110289240108),(21,9298276031765579112568),(22,4949479940808499512291900241068085),(23,1134992876326625333),(24,16107044936),(25,309517050192951547822330101813),(26,1117009819066105956),(27,123709488275657),(28,7674638256168252833927),(30,140203907670231),(32,215423632351599059997194248210),(33,56631493320757),(34,9408879931166014693429),(35,4612140935321770827796),(36,77077876437505313369497653),(37,84566322337542999411179609069861907013036668510068764),(38,117659623145488),(39,171520924371698959144977193805694269505554),(40,563009333559468085),(41,9076798002144061571207),(42,132506520821961),(44,347129557502558480470986729217882715602997),(46,4899381253),(48,1148541614467752086),(49,9731907719),(50,9999818759),(51,131951194415241),(52,1148484432345882697),(53,13490069641),(54,483381),(55,1139477233024032821),(56,1013428127618637984),(57,631425591254550755089812365436),(61,93546427826572505206280216086894291555198122114383888),(62,139654889177141),(64,68725987041312),(65,249),(67,37783101304552711782940725),(69,572025879065714767),(71,15369347237),(72,16175145189),(73,9408924972110761877666),(74,631415616694129672019758039197),(76,62871743399174749788635270),(77,52),(79,4868335443787030466444542472159367),(82,8892344039765556953224),(83,382833457862180883),(84,963874234575798325),(85,37783064348007572443668500),(87,563008234047856712),(90,12013756469),(91,604180029024783581220265173045),(93,77078097798420458485596320),(95,563017579560869933),(96,139102516093015),(97,50583239565331),(98,1563325061559244303153139431881182919205609691190939205685),(100,139104395993141),(102,77077876451015018109108344),(104,9298199461219823001693),(105,62128917176352),(106,56081603117109),(107,123703179010133),(109,68177841807427),(110,139652204494901),(111,4169432591650964299855),(112,477438191860375628),(113,1144053407936053374),(114,139652338729013),(115,631419546256495281921452195974),(118,631418941572179510276503748808),(119,56080932028469),(124,113262516691087),(125,4169432588350818525189),(127,459422143277867012),(128,1044931881714614408),(129,1031448024021803156),(130,85771907293237),(131,6510272589),(132,153825244066549941622559098600770612248604),(134,1116978477884440629),(135,1148557009710727263),(136,569512871704852527901645709457),(137,619027450555939875047811031189),(138,1085480220675416200),(139,9150548940839411572830),(140,5755942663878540451868),(141,123709689569481),(142,936836693155217544),(143,139103723774005),(144,9408979010357816893602),(146,4868273518675216349402812486533173),(149,794632),(150,1148549861811642583),(153,3837251567490397437959),(156,477438191860432983),(157,16175145191),(159,37782843023089891016867844),(163,14647178713120658440201),(164,262474421747321311995067990020),(165,1260141845572805977834872408009464410429341724),(167,8892375604549931081892),(168,172884213733463819398723349341585698930732),(169,4612154448320548741165),(170,309517654655852345189554626581),(174,16175145161),(176,8486511197329034125408),(177,1080973871396167761),(178,9408974517204153983072),(180,508963937866735663),(182,544997684231725141),(184,1148541614333436064),(188,62128917159965),(189,1148553159809654837),(191,1148541614467653792),(193,69826370838587),(194,1116978477548707893),(195,47833453944865),(197,9076870068535266394199),(198,8892393596405767504012),(199,9408686251090384273568),(202,631425893670513639029015748818),(203,1908873),(204,9408920465211995168913),(205,47832983986183),(208,37480611392548597035008028),(210,544992186538917895),(212,1117019159009239113),(215,76776087785532471915823172),(216,1013427578130604117),(218,102266259734690),(220,139654620708917),(225,80273342496888),(226,1085470874826580031),(228,1450157),(229,76171219002310186616430697),(233,628950013407353825152307994645),(234,14631420108),(235,57181517258799),(236,132506520780973),(238,12684861525),(239,7449518127),(240,572014334193319983),(241,20771479608895618989079653222183116804),(242,1139542655241158743),(243,1085491219751690447),(244,32040113279994026418315330),(245,68916741670855338502553732),(246,3763433057752568733702),(247,117656200806486),(248,1450129),(249,1974449),(250,15638257893),(251,5704687633),(256,15638257865),(258,631423777496845905530109313184),(259,5172623587974613871787174065193150),(260,572023680042459209),(261,468430992672464943),(262,9408920468511134417086),(263,1117010363385913439),(264,20771479616326585246620979837322805266),(266,140203907670241),(267,1085491219684565152),(268,138548129792073),(270,1080973868913197153),(271,5030631862445085365866336154091621),(272,508963937866719277),(280,1787969188669833225),(306,9408979023552426188962),(311,68725986730013),(337,1842008532686258180),(356,70126220946838673564442760),(357,262474421489161483201370275844),(370,1117016413451517980),(373,11953868503918762827780),(379,614070551430912195864778702864),(397,6912925703),(398,807170154911494033511581073480),(408,38387859393796452441759781),(410,963883583378350214),(415,3911101603528149844021),(417,779210707002622092),(425,1148538315932745878),(443,15053020595190753755202),(457,563017030140936269),(459,36573806527524865042579462),(481,7637744768020833730696),(487,702644564997996597),(493,8255103046),(499,9224371956382669398150),(526,6308945939),(536,1148544913673674942),(543,118761551593620),(547,4612194981816908029997),(560,6510157841),(569,56079992397856),(583,1040481),(597,614083549339026091572433305720),(605,168797668231353641805062934865283362586652),(634,1148536116775346377),(653,15436906723),(665,8486403079601895841820),(678,9408956492909435781240),(681,468430990793498671),(684,1085498367650930864),(689,9408924972109419585698),(710,2150183033198864486649485104529412),(711,563017027187785773),(727,8560320689428623818916),(728,118761551593504),(733,131956026753228),(735,468430992672546863),(736,7969898772232433369169),(747,262474420603587150627922395140),(759,1085471976418680977),(771,972894631259349024),(777,12818563159),(797,1139537163924217958),(827,6375858196),(872,74961702850856957378822289),(876,6510272582),(880,436896997912944672),(890,140203706269886),(895,1080981019094589574),(896,1787965337157812228),(898,1751958533056086060),(900,37783101295547712356818964),(902,21763099804354644795244548),(903,563012082606710829),(904,544994385696727110),(911,30830043577577798159613956),(916,563017030878797853),(921,1783483730447679532),(923,1819512527466643500),(924,1842030525603495980),(928,3350833),(938,2679109),(945,14610298737421724516418),(949,1139528917520556180),(964,11074183221),(968,139654083772469),(971,123709958062237),(985,9372080965826292457557),(987,5172479968189566475586767502418069),(1003,1085495067304075437),(1013,119989097659022580941733892),(1020,563003284903239712),(1028,7637744766371566289032),(1033,68725651234869),(1041,1031442526463623316),(1043,572025875709927444),(1045,1139533865389334624),(1050,1117012568181407864),(1052,1148544913673773246),(1056,9335178535360402325708),(1060,1040437),(1066,4612194982366663901220),(1075,56630687973383),(1085,123616465476733269268643844),(1109,1148550411634630846),(1115,53332153065545),(1123,131948576833616),(1125,252559717245803276298761584644),(1127,7181320242),(1136,5704687648),(1137,53332153114677),(1139,6308946005),(1141,140200551743650),(1149,8523849825),(1150,1319061),(1151,125351507066948),(1159,507957),(1164,8523538517),(1170,140204713083068),(1179,8892375591354986004653),(1182,7933005284632488460420),(1184,508966138500735047),(1185,69827377872958),(1191,3557064724),(1192,972894631259349140),(1197,262470492037476332793191841836),(1202,51682885574663),(1208,9408924967162288111778),(1209,7969952819276588228755),(1213,4026966036),(1214,68723033743380),(1215,563012082607030332),(1217,508960090515644448),(1224,4026966052),(1225,262474119257666047147497807878),(1238,508960090381426720),(1243,434214),(1244,1031443076219510932),(1245,534854477731978015660810477628),(1246,69825498636358),(1248,103365905481781),(1249,846763051944345621),(1262,5704687652),(1266,544997683828957251),(1271,8043748802220925706402),(1280,71333560125763489279221905),(1281,6510256181),(1287,3557031941),(1290,50583374045237),(1296,544994935452770372),(1298,131948576833584),(1302,9076811516241478590614),(1305,563000534983155732),(1306,563017031214342189),(1307,68723033915421),(1308,8389042205),(1315,495453140528324678),(1319,32040297616812779986280454),(1325,103915527094429),(1327,314470321470415540720478142508),(1336,563017031214735420),(1339,56631157776457),(1344,9408879917970197176486),(1346,963856087936049173),(1356,75566940564456010818404530),(1358,562996688168853533),(1361,140204243140731),(1363,1080989268317249641),(1367,1148550411231887567),(1376,123314603042287727034376258),(1396,9408812373322977894601),(1422,1040453574143418569),(1423,25390246441303524251942918),(1428,544994935452770340),(1429,3837386691975651647561),(1435,57731273441367),(1438,77077212210542447646400582),(1440,3431418694817707868166),(1447,3837359659931050491912),(1466,631424382328659081766752018552),(1468,9408947495606255190178),(1470,1117003217701371920),(1478,122408425186410819356295234),(1496,8523726907),(1503,7564011834922329342097),(1505,1148557009375371469),(1507,4899209223),(1515,6912622599),(1516,2150190453584585924434242635448324),(1523,119859250946199),(1524,508960090515800137),(1525,53332622778385),(1532,8892375604549595537584),(1537,508963389319012425),(1549,4503229787095005882048728666259588),(1553,1220705),(1562,563003285842878496),(1567,140204712829085),(1569,712771),(1576,598033),(1577,1098997070630109317),(1583,6509994013),(1584,71335183677961896652873934),(1587,1148550411030347951),(1593,972894630990553221),(1603,434205),(1608,1148555360108077278),(1614,563017029805056045),(1617,1010193228122421062063626649629),(1625,1564722),(1633,123709957996701),(1643,1139547059529613432),(1647,9408924972659309617328),(1651,563000534513369133),(1654,14965989458),(1657,4686036001855420047430),(1660,572025879535558743),(1663,631425591254555267487008948396),(1666,1031441426750709908),(1679,1085491219550249120),(1687,9150490364358582894712),(1693,56630687899667),(1699,6510305367),(1701,1085491219550249117),(1706,1040471),(1717,1040455223679312073),(1723,124808865546388),(1725,1148475086497046601),(1728,4169459613798484222000),(1738,2150173130585465956269840052797468),(1742,32644834507263269157642261),(1744,119687567288493311217205314),(1745,68725181423645),(1749,279808000370424893023302664236),(1752,68723436593172),(1756,1564725),(1762,563000536660934709),(1765,1342316552),(1769,5704687624),(1771,631422266376491896438263136413),(1773,56080931921940),(1778,2150190453584585937947240675246101),(1780,572013783632502857),(1788,68726724976693),(1791,1148475086497046598),(1802,468425493705203782),(1805,1117015860944035927),(1808,9150598490336890331256),(1815,8855337961076086874140),(1816,56631359103055),(1819,1842008535035191302),(1825,1122336),(1831,9408956494009484279928),(1838,4899110919),(1861,794644),(1867,1117002668415320073),(1868,9150666049822886010953),(1879,12684271669),(1886,4169459613796068098093),(1895,9371981942711529709673),(1898,1035953272043544681),(1913,508963937866588197),(1929,9408884439714182652111),(1930,2535581007851001123897026340339718),(1931,1085491220153868433),(1932,1031444175731146949),(1938,32040297639337375192899590),(1952,56631359103049),(1954,1013431976244912329),(1955,8449590689239293116622),(1975,51682885623881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2508504 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x293c0a08065177d 0x243c15682510f46 0x196111889b18a2 0x171c5388df904e2) (w 0xb451a85bb112e 0x197433686a30d6e 0x11451c87c300b2 0x12444f885f1146)) (q (w 0x9c0008b1d0a82 0x2a62022c003000e 0xb435b8495016a 0xc34384210d2e) (w 0x159c28c8f130a32 0x1c58e8045154e 0xe6c284402d8006 0x1bcc106865d087a))) (q (q (w 0x11a434b890f054a 0xc01680070842 0xb625d8500800f 0x27ba003c0070135) (w 0x31cc04a893d12e6 0x243a022c00d08d6 0x1264368219038a 0x16606a87110065)) (q (w 0xab40a440858616 0x219409b890f141e 0x1e24091408990c6 0x2f9c2f3807f031a) (w 0x1bd435b861503aa 0x119c48782a50de6 0xa5c0248089010a 0x400181210842)))) (q (q (q (w 0x1a5c5bc81b7034e 0x522024c00d000e 0x76c137805d0f92 0x22400a890f136e) (w 0xc0908049005e 0x1a5c5bc81b70002 0x27ba00ac00d000e 0x24dc017c45d02f6)) (q (w 0x59400a815d08d6 0x108434b81f316f2 0x3400180070242 0x12601e8006802b) (w 0x280200ac09b002a 0x103c137853314b6 0x764322814f0c2a 0x159c76a85e1011e))) (q (q (w 0xc0b081210396 0x1a5c5bc81a303e6 0xba03fc00d000e 0x2de403f846b0fae) (w 0xc2b384210d2e 0x26c0068015000e 0x2abc07640158092 0xbe23480370842)) (q (w 0xbe017800d0125 0x1e0018007002a 0x9c011851b0329 0x3421086971786) (w 0x1f4402b8114802b 0x1ebc64380f711a6 0x228c09b8beb1306 0x139425e8003002a))))) (q (q (q (q (w 0x1c27584e903aa 0x12678c8822804f 0x282013c0270135 0x7c403c81411c86) (w 0x260c27f87ab07a6 0x13a40ea813717d6 0x1fe00384bd09d6 0x1f24717803301a9)) (q (w 0x28dc000833d00fe 0x169a019c0270446 0x147403281010a82 0x18c138827b02ae) (w 0x1bfc4bd894f027e 0x226c19e869d0172 0xab402e8a370f86 0x9440b9824f054e))) (q (q (w 0x31443d181f10446 0x78c353807a80c7 0x9c43878a7110aa 0x18c0248bbf112e) (w 0xab415387a30282 0x93c2bd805d18a2 0xcc44d889f0f86 0xc2168223146e)) (q (w 0x13ac27481d509ca 0x592019c027000e 0x162031c00709ca 0x3dc27f83470682) (w 0xcc0318059826e 0x1af400384bd0002 0x72a013c09b004e 0x13ac001886d00e6)))) (q (q (q (w 0xd92019c027000e 0x18e03583fd008a 0x1e402b80390131 0x9bc3de812b0282) (w 0x58c0f8801510da 0x9c27584e903aa 0x12f400184ff07a6 0x2445fc4039800e)) (q (w 0x145c0a9808880cb 0x21b4431806510c2 0xe45e181f3007a 0x75425e84ff07a6) (w 0x1c00184eb09d2 0x35da032c027105e 0x23c0c786750f6e 0x53c3de8a5b18c2))) (q (q (w 0x9bc30b8f190bbe 0xf401985591daa 0x159c01c8bc303e6 0x13a40ea800300ca) (w 0x34013800709d6 0xbc423585b08067 0x13a40ea80330073 0x26c001800709d6)) (q (w 0xe442f4033826e 0x13a40ea8003004e 0x1c272803309d6 0x1f0c03187a28073) (w 0xbc42358131026a 0x13a40ea80030072 0x9c019885f09d6 0x472003c00709ca)))))) (q (q (q (q (q (w 0x238406e402780f2 0x682019c137000e 0x2f0c2a640398306 0x18e006869704ca) (w 0x6a42b4803510d5 0x254441a40359176 0x2dd457480950956 0x196006842108d6)) (q (w 0xf0c04f80750385 0x752039c0670286 0x388403980a100f2 0x1102033c0670286) (w 0x1ecc4414073816e 0x8c00a884080eb 0x212446c86b100c6 0x5600680830d06))) (q (q (w 0x54011ca0310fd 0x3ca00ac0831142 0x1e602d80639c6e 0x3da03dc4610f59) (w 0x228409b884f00f2 0x213c46284cd06ee 0xf9409b84ff1142 0x20d203cc8a111a2)) (q (w 0x11ac27a80950c0e 0x1264254807910d6 0x1f3c42488d9026e 0x235c252887f095a) (w 0x3404188a1002a 0xf0403b840e80f3 0x76432281d1029e 0x7cc14b85e1011e)))) (q (q (q (w 0x44c0c7407f8122 0x1bac33a8a5b036a 0x15640248c610c2e 0x153427484eb0bbe) (w 0x24403f897111d6 0x12600681f300ca 0xd4a031c06306ed 0x17bc17b883501f2)) (q (w 0x3a5c0a081150222 0xc3c1a7805700be 0x2f1c03183a907aa 0x7cc42788c5052e) (w 0x4dc01e88bb10d6 0x15c08a8e9680bf 0x18c1878b4e80ff 0x153403f8137178e))) (q (q (w 0x213c462805f12e2 0x22bc2b684990952 0x1f3c032886b0092 0x235c252887f095a) (w 0xf445d88a1002a 0x20c42488d900f2 0xf3c0f54015801a 0x1424039800b0d0e)) (q (w 0x108401b846900c2 0x235c3e784b310fe 0x2e00a84e50022 0x2f1c1a7830f00c5) (w 0x38843d68e97026a 0x231445d812d0352 0x21ac1e988d1109e 0xe6c2d7403d82fe))))) (q (q (q (q (w 0x23c00280c50822 0x81c47581c9052e 0xf428c81f51e26 0x1a5c0a2817f09ca) (w 0x3a643844005801a 0x12742578005115e 0x21ac234887f019e 0x514661817f0a1a)) (q (w 0x235c0dc84e50016 0x1646880150022 0x110403981051835 0x2e006842118a6) (w 0x1974516805307cd 0xffc41a800b0cb6 0x1084234850903ce 0x235c3e784b310fe))) (q (q (w 0x2e00280150022 0x3c5c01ec1f70f59 0x1394017800b10fe 0x1400a833d0372) (w 0x144c25982e48017 0xdc237840510fe 0x21aa017c01111ae 0x54002802f0016)) (q (w 0x61445040058106 0x564d6886a8017 0x25cc69785c10a01 0x254639883505e2) (w 0x542358ae9008a 0x3421088d1000a 0x22840058023026e 0x156200ac84911b2)))) (q (q (q (w 0x1cca011c115032e 0x21aa017c27504f6 0x8c2a6404580f6 0x17bc52d8c670c2e) (w 0xd0a011c00d03e6 0x50401188eb00ee 0x33c43f8065008a 0x212446c8e8b0172)) (q (w 0x2c00a88a1001a 0x4451c88d68017 0x22ba00ac7cf0016 0x13943cb402392fe) (w 0x2c234884911b2 0x3a5c6e54045802a 0x2400740498f5a 0x100407c808d025a))) (q (q (w 0x28417b88091c42 0x1eb403b80f500ae 0xadc0e480f3026a 0x28cc13880bb11d6) (w 0x33c0dc869709ca 0x235c002804510fe 0x2c00a81450022 0x3452d4009801a)) (q (w 0x1160068562801f 0x63a029c00d1bad 0x34102405f801a 0x36006801880c3) (w 0x1dc07a80570149 0x212446c805f0092 0x21fc0678a3304e2 0x1400a8145042e))))))) (q (q (q (q (q (q (w 0x7cc005801111ae 0x368c46b40058012 0x1f3c01b887f0022 0x142028071028a) (w 0x16041800b0012 0x267a3801b1069 0x1466b8c3f0309 0x2e46b80111142)) (q (w 0xc541a740158372 0xddc05e8e370462 0x13dc45b8da101e6 0x1874007401987ca) (w 0x1a540a280610dea 0x146401d80e6801f 0xddc2b38e991c6e 0x13dc45b801901e6))) (q (q (w 0x21ac46888c5109e 0x1f3a00cc0051122 0x22bc2e38729001e 0x1bcc551866f0012) (w 0x6445084311072 0x9444878173054a 0x88c45d869511a2 0x36e40074009897a)) (q (w 0x228400cc7cf001f 0x12f400484a9096a 0x22dc1bb40099176 0x213c4bd89651c6e) (w 0x14448886b118a 0x321c7b78d9480bf 0x1444888c5109e 0x17e216886b00be)))) (q (q (q (w 0x2284032c6130419 0x2402f838d0952 0x224445d80150372 0x36e40304009800a) (w 0x1f3c45081450d2a 0x6e444884c9097a 0x9f413880051176 0x293a02fc0150012)) (q (w 0x243c1568137178e 0x9ec13a822304a2 0x243c156870480c3 0x192038c4b70ede) (w 0x1844508071071a 0x9f413a827b00be 0x6e444888c50012 0x22ec00a800510d6))) (q (q (w 0x141074009885a 0x14227889080bf 0x2600484870912 0x22843e781990091) (w 0x11fc06880cf0966 0x1af4002800910fe 0x260dc88bb002a 0x26e200cca390031)) (q (w 0x17c27d401b8036 0x21ac46888a107ca 0x6c01140498012 0x647278a330172) (w 0x540dc88d10092 0x21fa00cc0091176 0x2400a80191b8a 0x1470d88908033))))) (q (q (q (q (w 0x8e6dc820c8037 0x6e425e800f0035 0x6e00a827d0f9e 0x1264358c510f59) (w 0x2efc06c81f100cd 0x6e42708e4f0092 0x2fa4450800f028a 0x21ac0dc88d10036)) (q (w 0x1f3c13880091176 0x2600a801904fa 0x213c004833f10fd 0x144358891118a) (w 0xc4c6dc8b3c8013 0x21ac2b880051122 0x6e44688009097a 0x260048005022e))) (q (q (w 0x34c4c9803f01ed 0x41c61a8453026e 0x2344462805f026e 0x1444888d7067a) (w 0x247a28022801f 0x1b4401e40198372 0x235c54e87cf028a 0x6443f8415023e)) (q (w 0x43200cc0051122 0x9a00dc171028a 0x4bc09a87ad16fa 0x105454e80f30f9e) (w 0x46c00d887f019e 0x228400c84e11c9e 0x235c00481b9001e 0x1444888bb023e)))) (q (q (q (w 0x131427b8062801f 0x6618d84a90932 0x18c436382751b55 0x3cc22784f90c9e) (w 0x6425484990b8e 0x38c40314019888e 0x2d042924023826e 0x171c18d8019017a)) (q (w 0x6c45040198a2e 0xac01a88af0032 0xcf446888c5109e 0x3c00586bd0a82) (w 0x6e400480051122 0x136409480628033 0x2314427890f11ce 0x14448841510ce))) (q (q (w 0x6443f84af093a 0x660dc800f0016 0x4dc0838c350045 0xc6c00588c5109e) (w 0x332005c0051122 0x2c450817111fa 0x260dc8009001e 0x640048a1510fd)) (q (w 0xb12004c0051122 0x347c43f81f31d5e 0x45c45d400b8012 0x3e00288910992) (w 0x88c5e381ed1d15 0x15044358137109e 0x174c0aa400f801e 0x2cdc070844f0952)))))) (q (q (q (q (q (w 0x5409b80f30992 0x238c43f8055115e 0x22ec0078009118a 0x3ca00ac0051122) (w 0x1adc64884911386 0x14c41a8645039e 0x1143078cdf19fe 0x21fc46c87cf00aa)) (q (w 0x4dc471884918be 0x240f9800f02ba 0x144488015023e 0x3c5c74b80f6801f) (w 0x228464387cf0012 0x1fc07b4015801e 0x236400480151c9e 0x228464387cf1092))) (q (q (w 0x12f408b4015801e 0x321c3e781450a1e 0x4d43d6840b000a 0x2400788a1002a) (w 0x8540dc40159176 0x3c4508009002a 0x19243768cc2802b 0x10140ae81f30016)) (q (w 0x3c45081450012 0x352c43f891911b2 0x22440048c870f9e 0x5400788a1000a) (w 0x351c16540058106 0x107411189bd0042 0x1544594009898e 0x406a400b90de)))) (q (q (q (w 0x5642488a4801f 0x293c4db4019801e 0x3ec00081488037 0x3602011c0050ae6) (w 0x142b981df03ae 0x26447798022804f 0x9c1f280050ae6 0x8c11081488047)) (q (w 0x23541f280fb004e 0x15cc10e8001091e 0xcc2011c005067a 0x9405e8bd90382) (w 0x141118991047a 0x6ec75e40258002 0x640118014804f 0x80c3a0875c802b))) (q (q (w 0x8e02d834e8033 0x18ec34a810f1305 0x1448782a5000e 0x4f461f87c08057) (w 0x1400380c10056 0x5c02080228057 0x376c05e825102d2 0xac4498223121e)) (q (w 0xf944f2857b000e 0x1400a8003000a 0x8744f28086802f 0x1400b857b067a) (w 0x1fe437081e8802f 0x1c44788c11096 0x4dc00288d3002a 0x1c00b888f00de))))) (q (q (q (q (w 0x22f200bc005002a 0x2a449240238c76 0x1a0c0028007187e 0xae00280071126) (w 0x37c62f8e150059 0xf944f285730626 0x10b40158005135a 0xcf410e80150006)) (q (w 0xae00280170ae6 0xaa016cc3f1125 0x304469402b826e 0x1c001802b111e) (w 0x492015c005002a 0x20dc0028573067a 0x1c0158f41111e 0x5e0028017002a))) (q (q (w 0x88c6ed8bc703d9 0x1c442883b0057 0x1040c34035800a 0x243c05e89b703b6) (w 0x20ec01a803d9bb6 0x1400a8007110a 0x28d40144035802e 0xf6c2df8c030836)) (q (w 0x15ec487804308a2 0x228c014c313000a 0x20ec00388851056 0xd4002889f1136) (w 0x1f200ac017002a 0x224a00bc0150022 0x9ec00d40358022 0x4ca00dc97b1cba)))) (q (q (q (w 0x3c421f871f05b2 0xa9c00d80b9017a 0x243c128805d055a 0x11a4002857b0446) (w 0x6e072800108e6 0x220c00f805d01fd 0x5400b801b1092 0x7e42488cc8037)) (q (w 0x44440401b8036 0xb6434381ae807f 0x11a4210843f0882 0x11605c80cf1106) (w 0x1af4424889501e6 0x87c09f40498a82 0x55c156817300ae 0x243c128805d01ea))) (q (q (w 0xcf434e8223129e 0x7c4029c0050a82 0x11402481350f62 0x5c35e8849112a) (w 0x7c00d8541002a 0x140038034802f 0x397413d8f248037 0x88c4bd890f04a2)) (q (w 0x146d880071116 0x3419a8a80803f 0x1c7c21881f10076 0x32cc3d082ad02e6) (w 0x88c628890f04a2 0x1c4448837067a 0x32c05e8a85000a 0x1c00a801b003e)))))))) (q (q (q (q (q (q (w 0x14a00fc005002e 0x1c4458c51009a 0x5c00a80050036 0x1a9c084403b803e) (w 0x28d46738ef3003a 0xbc39989911e2a 0x243c38082ad054e 0x142bd82230026)) (q (w 0x20dc445842d09e6 0x14001801b000e 0xec06580c7017a 0x4e00a8017003e) (w 0x14009806f00f9 0x4410488da802f 0x140098015002e 0x1c446218028802f))) (q (q (w 0xd3200dc0050626 0x762c687630fd6 0x310c00fc03d0055 0x6c015c0130053) (w 0x7a00bc013002e 0x35ec009800501b6 0x1400980170af6 0x4e009802b0036)) (q (w 0x5e00280070f21 0x4a45e3401b8026 0x76c020871f08a6 0x32c425890f136e) (w 0x6c4478ddb017a 0x5c447401b8026 0x154c4a140178026 0x33cc4138a5f12b6)))) (q (q (q (w 0xc4c2b9808b1bd2 0x1200fc0051b62 0x339c0a8402b80d2 0x365400e86571026) (w 0x32c063814710f6 0x33cc00f876306ee 0xc4c2b9808b1bd2 0x235200ec0051a76)) (q (w 0x35c469801d0056 0x54279801703ca 0x6c00988c11096 0x3544524013800a) (w 0x221200ac005000e 0x225200ac01501aa 0x1400188a50066 0x560008014802f))) (q (q (w 0xd400380c911b5 0x4c4248015000a 0x22fc0038888802b 0x236c00388928037) (w 0x7e6aa8014803b 0x243c0c582a51155 0x8c30786950276 0x7c46d80050892)) (q (w 0x14009801500de 0x16dc67c889a802b 0x1fe45e38062803f 0x16409b84c3099a) (w 0x18ac0f78007119a 0x2702011c0050002 0x51410b888303ba 0x28e43e98023114a))))) (q (q (q (q (w 0x8e0f7800703e6 0x5400980050c56 0x1c45240159092 0xa400a402b910a) (w 0x22940e98e8a802b 0x7bc0038011002e 0x18ac19e8849003a 0x379200bc0050026)) (q (w 0x212401140298446 0x14009862b002e 0x222c00388cc802f 0x20dc00388568047) (w 0xee1048004805f 0x154c20d8b2b009d 0x10c2288a77148e 0x34ec1898573121e))) (q (q (w 0x310c315803b000a 0x4e00a8013002e 0x5611282730479 0x1ce439b8b8d1945) (w 0x31c09e8179002a 0x5e01a8884802b 0x2254437876b1105 0x1c00888a4806b)) (q (w 0x354008c01d002e 0x221a01dc849000a 0xea01ec8b3000e 0x36c077403b8002) (w 0x21ba01dc0050076 0xe2020c0071092 0x2ec40128027002a 0x5611181e10bf6)))) (q (q (q (w 0x96002804110b9 0x1c00a8c230069 0x142b78001085a 0xc741f58018802b) (w 0x16dc2dc88c7144a 0x541ba819d033e 0x56002862b0ade 0xe5c0ac820b0291)) (q (w 0x2c50781a50a2e 0x15044248ecf026e 0xc72005c001000a 0x15ac0ad82eb0eaa) (w 0x16e44548b291442 0x16d41ba83730b6e 0x5401880550016 0x10b40028007004a))) (q (q (w 0x1401980130076 0xb462f87c08017 0x56005848f112a 0x2c00a8a0310e1) (w 0xc6aa80e28017 0x1400584490182 0x35c060803e8017 0x4200ac82b002e)) (q (w 0x1400a84491092 0x560b088728023 0x220a005c00b0021 0x1c43788a5006e) (w 0x132446481388023 0xec0058849003a 0x321c08c4017800a 0x140018171028a)))))) (q (q (q (q (q (w 0x4c43680171146 0x2c424801d11b6 0x21ba005c0050076 0x220a003c85d000e) (w 0x2f5c15140178006 0x41118ef31582 0xc200cc0050ade 0x56400c803d00aa)) (q (w 0xa405e827b1322 0x20450780f302ea 0x4dc128824f054e 0x1c01180010446) (w 0x10ea000c00511f6 0x11c05580c30422 0x1d4067805113ba 0x23ec00080031106))) (q (q (w 0x4c00286bd0446 0x22000c00f0016 0x1a9400f84c70726 0x341447f400989e6) (w 0x107420980b9163e 0x219446780f30a8a 0x4dc36c84c906e6 0x88c4db8177015e)) (q (w 0x144718009002e 0x6605f8c9c8013 0x2c00780090001 0x2a144be40018026) (w 0x22540b881450f82 0x4c0038011002e 0xb22004c0050056 0x4d408d87b100d6)))) (q (q (q (w 0xc0d880f31ad6 0x2c004842d019e 0x1c10080010056 0x1c32001c0050026) (w 0x49c0108135014e 0x33c0798dd302ee 0x88c0048251049e 0xbc000800b0026)) (q (w 0x2124001801b000a 0xb646ce4003800a 0x171c05c843f1376 0x2e423a81031166) (w 0x310c4658dda800f 0x52c00c85d68013 0x5142a583190f92 0x8462181711bfe))) (q (q (w 0x5b4021856f0446 0x15bc05e8007000a 0x1e002816d002e 0x19dc09a841d0e19) (w 0x52a007c0f301ea 0x37fc673854b0632 0x1c432886f0bae 0x15bc11180211886)) (q (w 0x2f4002816d0086 0xf6c4a0804a800f 0x175c51a85cf19ce 0x3c05e80071136) (w 0x242b7804302da 0x94401082ad0336 0x88c621890f00da 0x1e6aa8005190e))))) (q (q (w 0x1f14014856b02a5 0x1546a580050f92 0x193c6768c668023 0xa40f9858f001a) (w 0x44432886f0f7a 0x243c1528c430446 0x1406780170086 0x1540a98896801b)) (q (w 0x226c42f80150052 0x10c0678017001a 0x66c004800f0a82 0x1b41288021055a) (w 0xc41118c43121e 0xc6438d55000e 0x400580050026 0x136))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h27 h28 h44 h58 h59 h64 h79 h92 h96 h110 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4025 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1198,Z2052,Z2814⟩,⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1521 u32 32),(R Z2274 u76 76),(R u121 Z2977 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1758,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3321⟩,⟨(R Z983 u91 91),(R u101 Z1894 101),Z2675,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1235,(R u121 Z2093 121),Z2852⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,Z1545,Z2339,(R Z3099 u128 128)⟩,⟨(R Z721 u110 110),Z1791,Z2551,Z3495⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z2691,Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2166 u110 110),Z2904⟩,⟨⟨Z465,Z4154,Z465,Z465⟩,(R u96 (R u92 Z1643 92) 96),Z2385,Z3168⟩,⟨(R u96 Z817 96),Z1825,Z2594,Z3551⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101),Z3951⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4106,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1452 21),Z2219,(R u121 Z2933 121)⟩,⟨Z504,Z1727,Z2411,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z920,Z1864,Z2644,Z3663⟩,⟨(R u21 Z1143 21),Z2025,Z2792,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4029 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1215,Z2056,Z2829⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R u96 Z1530 96),(R u37 Z2281 37),(R u121 Z2981 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1763,(R (R Z2482 u110 110) u128 128),Z3327⟩,⟨(R u92 Z1020 92),(R u101 Z1901 101),Z2679,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2106 121),Z2858⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1566 27),Z2343,(R u57 Z3112 57)⟩,⟨(R u15 Z734 15),Z1799,(R (R Z2565 u58 58) u178 178),Z3501⟩,⟨(R u85 Z1064 85),Z1958,Z2695,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1330 92),Z2170,(R Z2910 u128 128)⟩,⟨⟨(R u12 Z472 12),Z4158,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u37 (R u1 Z1666 1) 37),(R u15 Z2389 15),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u164 164),Z2610,Z3603⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),Z2765,Z3955⟩⟩,⟨⟨⟨Z183,Z4110,Z183,Z183⟩,(R u85 Z1487 85),Z2250,(R u121 Z2937 121)⟩,⟨(R Z509 u76 76),Z1732,Z2420,(R (R Z3237 u59 59) u191 191)⟩,⟨Z927,Z1868,Z2648,Z3670⟩,⟨(R u85 Z1157 85),Z2030,Z2796,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1219 96),Z2060,Z2838⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,(R u96 Z1537 96),(R u101 Z2317 101),(R u121 Z3027 121)⟩,⟨Z690,Z1772,(R Z2486 u128 128),Z3353⟩,⟨(R u92 Z1030 92),(R u37 Z1907 37),Z2683,Z3872⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),Z2124,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 (R u15 Z1572 15) 27),Z2347,(R u121 Z3132 121)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1810,Z2583,Z3519⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),Z2699,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4098,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,(R u101 (R u65 Z1692 65) 101),Z2394,(R Z3206 u128 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1844 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3639⟩,⟨Z1128,Z2009,Z2769,Z3959⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4114,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1500,Z2255,(R u121 Z2941 121)⟩,⟨(R u12 Z576 12),Z1749,(R Z2434 u79 79),(R Z3259 u128 128)⟩,⟨Z934,(R u37 Z1875 37),Z2653,Z3746⟩,⟨(R u85 Z1167 85),Z2042,Z2801,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1225 96),(R u57 Z2074 57),Z2842⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u96 Z1541 96),Z2332,(R u121 Z3039 121)⟩,⟨Z709,Z1782,(R u121 Z2516 121),Z3415⟩,⟨Z1038,(R u37 Z1913 37),Z2687,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2888⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,(R (R Z1605 u79 79) u91 91),Z2353,(R u121 Z3144 121)⟩,⟨(R u15 Z786 15),Z1815,Z2590,Z3525⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37),Z3947⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4102,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u92 Z1435 92),Z2206,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z492,Z4166,Z492,Z492⟩,Z1712,(R u15 Z2400 15),(R (R Z3210 u110 110) u128 128)⟩,⟨Z901,Z1855,Z2639,Z3645⟩,⟨(R u21 Z1133 21),Z2019,Z2777,Z3991⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1517,Z2263,(R u121 Z2945 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1754,Z2450,Z3263⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),Z2661,Z3810⟩,⟨(R u85 Z1171 85),Z2048,Z2806,(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1203 u20 20) u32 32),Z2053,Z2815⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1524 u32 32),(R Z2275 u76 76),(R u121 Z2978 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1760,Z2466,Z3322⟩,⟨(R Z988 u91 91),(R u101 Z1895 101),Z2676,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2096 121),Z2853⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1546,Z2340,Z3105⟩,⟨(R Z722 u110 110),Z1796,Z2560,Z3496⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),Z2692,Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1317 92),Z2167,(R Z2906 u128 128)⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,(R u96 (R u92 Z1644 92) 96),(R u15 Z2386 15),Z3178⟩,⟨Z818,Z1828,Z2600,Z3598⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101),Z3952⟩⟩,⟨⟨⟨Z173,Z4107,Z173,Z173⟩,(R u21 Z1456 21),Z2220,(R u121 Z2934 121)⟩,⟨Z505,Z1728,Z2413,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z922,Z1865,Z2645,Z3665⟩,⟨(R u21 Z1144 21),Z2026,Z2793,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1216 96),Z2057,Z2830⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4127,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1532,(R u37 Z2284 37),(R u121 Z2982 121)⟩,⟨Z671,Z1765,(R Z2483 u110 110),Z3328⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),Z2680,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2109 121),Z2859⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u15 Z1569 15),Z2344,(R u57 Z3117 57)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1800,(R (R Z2567 u58 58) u178 178),Z3505⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),Z2696,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1339,Z2181,(R Z2911 u128 128)⟩,⟨⟨(R u12 Z473 12),Z4159,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2390,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1840 u44 44) u164 164),Z2613,Z3613⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2766,Z3956⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,(R u85 Z1490 85),Z2251,(R u121 Z2938 121)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1734,Z2425,Z3251⟩,⟨Z929,Z1869,Z2649,Z3689⟩,⟨(R u85 Z1158 85),Z2031,Z2797,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1221,Z2064,Z2839⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1538 96),(R u101 Z2322 101),(R u121 Z3028 121)⟩,⟨Z698,Z1773,(R (R Z2487 u110 110) u128 128),Z3357⟩,⟨(R u92 Z1032 92),(R u37 Z1908 37),Z2684,Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u91 91),Z2135,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u15 Z1573 15),Z2348,(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),Z1811,Z2586,Z3521⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),Z2700,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨Z479,Z4163,Z479,Z479⟩,(R u101 (R u65 Z1698 65) 101),(R u15 Z2395 15),(R (R Z3207 u110 110) u128 128)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1846,(R (R Z2619 u59 59) u179 179),Z3641⟩,⟨Z1129,Z2011,Z2770,Z3960⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4115,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1506,Z2257,(R u121 Z2942 121)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1750,Z2435,(R Z3260 u128 128)⟩,⟨Z936,(R u37 Z1876 37),Z2655,Z3749⟩,⟨(R u85 Z1168 85),Z2043,Z2802,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1226 96),(R u57 Z2076 57),Z2849⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R u96 Z1542 96),Z2333,(R Z3050 u91 91)⟩,⟨Z718,Z1785,Z2537,Z3417⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),Z2688,Z3905⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2889⟩,⟨⟨(R u12 Z460 12),Z4151,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u96 (R u92 Z1633 92) 96),Z2354,Z3155⟩,⟨(R u12 Z788 12),Z1817,Z2591,Z3545⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),(R u37 (R u21 Z2720 21) 37),Z3948⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4103,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u96 (R u92 Z1438 92) 96),Z2215,(R u121 Z2930 121)⟩,⟨⟨Z495,Z4167,Z495,Z495⟩,Z1723,(R u15 Z2401 15),Z3211⟩,⟨Z903,Z1858,Z2641,Z3649⟩,⟨(R u21 Z1140 21),Z2021,Z2778,Z3992⟩⟩,⟨⟨⟨Z289,Z4119,Z289,Z289⟩,Z1518,Z2266,(R u121 Z2973 121)⟩,⟨Z618,Z1755,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3317⟩,⟨Z969,(R u101 Z1890 101),Z2664,Z3813⟩,⟨Z1180,Z2049,Z2811,(R Z4022 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1204 u20 20) u32 32),Z2054,Z2823⟩,⟨⟨Z300,Z4124,Z300,Z300⟩,(R u96 Z1527 96),Z2276,(R u121 Z2979 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1761,Z2470,Z3323⟩,⟨(R u92 Z1017 92),(R u101 Z1896 101),Z2677,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1242 57),(R u121 Z2100 121),Z2855⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1553,Z2341,(R u57 Z3106 57)⟩,⟨(R Z723 u110 110),Z1797,(R (R Z2562 u58 58) u178 178),Z3498⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),Z2693,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1325 92),(R Z2168 u110 110),(R Z2907 u128 128)⟩,⟨⟨(R u12 Z470 12),Z4156,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R u96 Z1656 96) u128 128),Z2387,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z819 96),Z1831,Z2604,Z3601⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),Z2753,Z3953⟩⟩,⟨⟨⟨Z177,Z4108,Z177,Z177⟩,(R u85 Z1475 85),Z2221,(R u121 Z2935 121)⟩,⟨(R Z506 u76 76),Z1729,Z2414,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z924,Z1866,Z2646,Z3666⟩,⟨(R Z1154 u151 151),Z2028,Z2794,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1217 96),Z2058,Z2832⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4128,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1533,(R u37 Z2287 37),Z2998⟩,⟨Z681,Z1770,(R (R Z2484 u110 110) u128 128),Z3351⟩,⟨(R u92 Z1024 92),Z1905,Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),Z2117,Z2862⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 (R u15 Z1570 15) 27),Z2345,(R u57 Z3118 57)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u143 143),Z1801,Z2579,Z3506⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),Z2697,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z474 12),Z4160,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u37 (R u1 Z1677 1) 37),(R u15 Z2391 15),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1842 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3632⟩,⟨(R u85 Z1111 85),(R u101 Z1999 101),Z2767,Z3957⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4112,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1493 85),Z2252,(R u121 Z2939 121)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1735,(R Z2430 u79 79),Z3257⟩,⟨Z930,Z1870,Z2650,Z3703⟩,⟨(R u85 Z1159 85),Z2034,Z2798,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1222 96),(R u57 Z2067 57),Z2840⟩,⟨⟨(R Z378 u136 136),Z4132,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1539 96),(R Z2325 u110 110),(R u121 Z3036 121)⟩,⟨Z702,Z1774,Z2488,Z3359⟩,⟨(R u92 Z1033 92),(R u37 Z1910 37),Z2685,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1583 96),Z2349,(R u121 Z3138 121)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1813,Z2588,Z3522⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 (R u92 Z1431 92) 96),Z2201,(R u57 Z2927 57)⟩,⟨⟨Z484,Z4164,Z484,Z484⟩,(R u101 (R u65 Z1703 65) 101),(R u15 Z2398 15),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1849,Z2626,Z3642⟩,⟨(R u21 Z1130 21),Z2016,Z2771,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1507,Z2260,(R u121 Z2943 121)⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1752,Z2437,(R Z3261 u128 128)⟩,⟨(R u27 Z954 27),(R u37 Z1880 37),Z2658,Z3756⟩,⟨(R u85 Z1169 85),Z2045,Z2803,(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1227,(R u57 Z2080 57),Z2850⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1543,Z2335,Z3052⟩,⟨(R Z719 u110 110),Z1787,Z2541,Z3488⟩,⟨(R u21 Z1048 21),(R u101 Z1934 101),Z2689,Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2164 u110 110),Z2897⟩,⟨⟨(R u12 Z462 12),Z4152,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u96 (R u92 Z1637 92) 96),Z2382,Z3158⟩,⟨(R u12 Z790 12),Z1818,Z2592,Z3546⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101),Z3949⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4104,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2217,(R u121 Z2931 121)⟩,⟨Z502,Z1724,(R u15 Z2402 15),Z3227⟩,⟨(R Z904 u20 20),Z1859,Z2642,Z3651⟩,⟨(R u21 Z1141 21),Z2022,Z2790,Z3994⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,Z1519,(R Z2272 u76 76),(R u121 Z2974 121)⟩,⟨Z651,Z1756,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3318⟩,⟨Z972,(R u101 Z1891 101),(R Z2670 u20 20),Z3816⟩,⟨Z1182,Z2050,Z2812,(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4028 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1213 96),Z2055,Z2824⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,(R u96 Z1529 96),(R u37 Z2278 37),(R u121 Z2980 121)⟩,⟨(R Z669 u69 69),Z1762,Z2479,Z3325⟩,⟨Z1018,(R u101 Z1898 101),Z2678,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z2856⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4141,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,(R u27 (R u15 Z1565 15) 27),Z2342,(R u57 Z3111 57)⟩,⟨(R u15 Z727 15),Z1798,(R (R Z2563 u58 58) u178 178),Z3500⟩,⟨(R u85 Z1062 85),(R Z1957 u110 110),Z2694,Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1328 92),(R Z2169 u110 110),(R Z2909 u128 128)⟩,⟨⟨(R u12 Z471 12),Z4157,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1659,Z2388,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z823 96),Z1837,Z2607,Z3602⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),Z2764,Z3954⟩⟩,⟨⟨⟨Z179,Z4109,Z179,Z179⟩,(R u85 Z1481 85),Z2222,(R u121 Z2936 121)⟩,⟨(R Z507 u76 76),Z1730,Z2416,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z925,Z1867,Z2647,Z3668⟩,⟨(R u85 Z1156 85),Z2029,Z2795,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1218,Z2059,Z2837⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1536,(R u101 Z2316 101),(R u121 Z3026 121)⟩,⟨Z687,Z1771,(R (R Z2485 u110 110) u128 128),Z3352⟩,⟨(R u92 Z1026 92),(R u37 Z1906 37),Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),Z2122,Z2871⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1571 27),Z2346,Z3129⟩,⟨Z777,Z1808,Z2580,Z3517⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z2698,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4097,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z475 12),Z4161,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u37 (R u1 Z1678 1) 37),(R u15 Z2392 15),(R (R Z3205 u110 110) u128 128)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1843 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3635⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),Z2768,Z3958⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4113,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1496,Z2254,(R u121 Z2940 121)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1737,(R Z2432 u79 79),(R Z3258 u128 128)⟩,⟨Z932,(R u37 Z1873 37),Z2652,Z3742⟩,⟨(R u85 Z1166 85),Z2035,Z2799,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1223 96),(R u57 Z2070 57),Z2841⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u96 Z1540 96),Z2330,(R u121 Z3037 121)⟩,⟨Z703,Z1775,(R u57 Z2490 57),Z3375⟩,⟨(R u92 Z1035 92),(R u37 Z1911 37),Z2686,Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u96 Z1588 96),Z2351,(R u121 Z3143 121)⟩,⟨(R u15 (R u12 Z784 12) 15),Z1814,Z2589,Z3524⟩,⟨Z1076,(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37),Z3944⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,(R u96 (R u92 Z1433 92) 96),Z2205,(R u57 Z2928 57)⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,(R u101 (R u65 Z1704 65) 101),Z2399,(R Z3209 u110 110)⟩,⟨Z883,Z1852,Z2630,Z3644⟩,⟨(R u21 Z1131 21),Z2017,Z2776,Z3984⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,Z1510,Z2261,(R u121 Z2944 121)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1753,Z2439,(R Z3262 u128 128)⟩,⟨(R u27 Z956 27),(R u37 (R Z1888 u5 5) 37),Z2659,Z3794⟩,⟨(R u85 Z1170 85),Z2046,Z2804,(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1228 96),Z2086,Z2851⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,Z1544,Z2336,(R u92 Z3098 92)⟩,⟨(R Z720 u110 110),Z1788,Z2548,Z3491⟩,⟨(R u21 Z1052 21),(R u101 Z1935 101),Z2690,Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2165 u110 110),Z2901⟩,⟨⟨(R u12 Z463 12),Z4153,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u96 (R u92 Z1638 92) 96),Z2383,Z3166⟩,⟨(R u12 Z795 12),Z1822,Z2593,Z3550⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101),Z3950⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4105,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1449 21),Z2218,(R u121 Z2932 121)⟩,⟨Z503,Z1726,Z2409,Z3231⟩,⟨(R Z906 u20 20),Z1862,Z2643,Z3661⟩,⟨(R u21 Z1142 21),Z2023,Z2791,Z3996⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,Z1520,(R Z2273 u76 76),(R u121 Z2975 121)⟩,⟨Z654,Z1757,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3319⟩,⟨Z981,(R u101 Z1892 101),Z2674,Z3817⟩,⟨Z1192,Z2051,Z2813,(R Z4024 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
