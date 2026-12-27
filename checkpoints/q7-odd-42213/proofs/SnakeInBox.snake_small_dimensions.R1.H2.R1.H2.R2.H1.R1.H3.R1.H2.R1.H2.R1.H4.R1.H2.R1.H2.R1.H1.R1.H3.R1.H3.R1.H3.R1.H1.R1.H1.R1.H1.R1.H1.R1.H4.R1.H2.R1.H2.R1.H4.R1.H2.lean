import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2719986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 1433763) (lf 14027432133) (lf 139104127590573)) (node (node (lf 11342520453) (lf 876611) (lf 11342520453) (lf 11342520453)) (lf 434227) (lf 14295916691) (lf 16577781975)) (node (lf 5838659591) (lf 12685107381) (lf 12839492374438441812044) (lf 3260675)) (node (lf 15100813457) (lf 13758931077) (lf 6913040483) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 5302181903) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 6936804533563976614036) (lf 9003002018649834406036) (lf 68727732019261)) (node (lf 155037179789339) (lf 69823350956091) (lf 16980353229) (lf 3326235)) (node (lf 10773132750418740527108) (lf 13893165191) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 1712209) (lf 140753327751344)) (node (node (lf 5570207763) (lf 138553766936676) (lf 5570207763) (lf 5570207763)) (lf 12416614568) (lf 9076770979996205891734) (lf 2089087)) (node (lf 14832607381) (lf 35738356260897) (lf 123710025162959) (lf 3326251)) (node (lf 6912598055) (lf 118761216065732) (lf 468430992672604198) (lf 3342703))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 123709085556881) (lf 2023603)) (node (lf 5704425477) (lf 12550824091) (lf 14832853147) (lf 17249067261)) (node (lf 14966841487) (lf 1597507) (lf 53332690051105) (lf 3195205)) (node (lf 101716705222793) (lf 1679555) (lf 1958123) (lf 125353990062096)))) (node (node (node (node (lf 286727) (lf 15033172003) (lf 286727) (lf 286727)) (lf 1925307) (lf 15906480325) (lf 69826438291503)) (node (node (lf 11611021453) (lf 16912449603) (lf 11611021453) (lf 11611021453)) (lf 417811) (lf 1744981) (lf 8389615675)) (node (lf 14429642899) (lf 12953559221) (lf 139103053766869) (lf 3178761)) (node (lf 1335331) (lf 125908377247941) (lf 1876069) (lf 3277139))) (node (node (node (lf 4630585349) (lf 1376323) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 4058707078566841466894) (lf 16040960209)) (node (node (lf 2951623176328392572936) (lf 15772336214) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 9002857884217955877012) (lf 1761367) (lf 68727664902204)) (node (lf 14698111123) (lf 8523341883) (lf 69825498701915) (lf 3227941)) (node (lf 99517145063557) (lf 127008023109831) (lf 1099004218327990436) (lf 3342691))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 1513254010252525584) (lf 811091)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 4094124083) (lf 14564384981) (lf 69826438225983)) (node (lf 990895282853200020) (lf 35738289045536) (lf 15101321423) (lf 3309873)) (node (lf 127005338443943) (lf 118761216065672) (lf 1108016365720846502) (lf 3277179))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 1712273) (lf 1859795)) (node (lf 12147925139) (lf 68723839311931) (lf 1810525) (lf 17249067201)) (node (lf 999903581619568782) (lf 811075) (lf 53332622835744) (lf 3162439)) (node (lf 828759099802173576) (lf 1794255) (lf 68726792429645) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 15906480269) (lf 17114718439)) (node (node (lf 13758734477) (lf 117661971955796) (lf 13758734477) (lf 13758734477)) (lf 1482805) (lf 50583239802948) (lf 17114833147)) (node (lf 1543675913) (lf 16980123837) (lf 139103322218709) (lf 3326217)) (node (lf 811043) (lf 1630279) (lf 59930430971941) (lf 3244381))) (node (node (node (lf 4630683653) (lf 15033761888) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 14027448463) (lf 17248919729)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3422871575) (lf 51682885648406) (lf 141304224719069)) (node (lf 12684845205) (lf 140200686117051) (lf 69825364451415) (lf 3260711)) (node (lf 125906229502117) (lf 14027382981) (lf 61029942616135) (lf 3342697))) (node (node (node (lf 1543626759) (lf 15772057652) (lf 1543626759) (lf 1543626759)) (lf 12819226767) (lf 14027448465) (lf 2023669)) (node (node (lf 10403111059) (lf 17046683755) (lf 10403111059) (lf 10403111059)) (lf 4501284810151336230938) (lf 1794139) (lf 69826371108926)) (node (lf 14966595739) (lf 106115557171377) (lf 17114587355) (lf 3326269)) (node (lf 97318121824421) (lf 876621) (lf 7047274597) (lf 11275468816))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 106114751766673) (lf 6107603027) (lf 16980549861)) (node (lf 14295408773) (lf 68723839311917) (lf 53332555767885) (lf 141304224555201)) (node (lf 6509830161) (lf 1859779) (lf 123709890961617) (lf 3342663)) (node (lf 483375) (lf 1679437) (lf 13429788191944845393964) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 4094009357) (lf 6376005711) (lf 17114718383)) (node (node (lf 11745239183) (lf 14227955796) (lf 11745239183) (lf 11745239183)) (lf 32988906012692) (lf 119311307415701) (lf 17114816699)) (node (lf 2147663880) (lf 16980091053) (lf 16980386013) (lf 3277077)) (node (lf 1859747) (lf 12027664488512300269574) (lf 486445941139456036) (lf 3211615))) (node (node (node (lf 11074084997) (lf 1925288) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 16040845519) (lf 140753462198448)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 3355754518) (lf 119311441748167) (lf 9445872513900345000124)) (node (lf 12684894357) (lf 17114325179) (lf 12913288357382577635406) (lf 3195179)) (node (lf 8412526037914533249156) (lf 14564335813) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 15101206733) (lf 2007219)) (node (lf 3556941843) (lf 16845873339) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 12819062927) (lf 9445602264933595545760) (lf 17114587343) (lf 3309887)) (node (lf 101716168335497) (lf 745539) (lf 909419) (lf 13087408144))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 12953460905) (lf 6107586579) (lf 16443547829)) (node (lf 1237015) (lf 11658900734477227950124) (lf 12839366271999406669900) (lf 3187075)) (node (lf 1319057) (lf 11953868503918561476612) (lf 9445746397716005126304) (lf 3260747)) (node (lf 1433773) (lf 6241755205) (lf 16980484301) (lf 548899))))) (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 1532079) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 11342585993) (lf 1925187) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 14698602707) (lf 2056315)) (node (lf 712727) (lf 139100906021045) (lf 123709890978005) (lf 3293443)) (node (lf 15101075617) (lf 15369674949) (lf 106993846205060452603936802) (lf 3293521))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 7449862223) (lf 140203773255855)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 9002857885867424759972) (lf 9002984002601856041108) (lf 68727731888189)) (node (lf 1269907) (lf 4362592303) (lf 9298167940976811344076) (lf 3293473)) (node (lf 10773348923200854310916) (lf 15503909063) (lf 1099008066820260036) (lf 3342687))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 53331750412305) (lf 1007715)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 12886417576) (lf 9076798002144061472918) (lf 69827243663455)) (node (lf 14832607373) (lf 35738289143856) (lf 140202833862871) (lf 3178801)) (node (lf 6912532487) (lf 972891882010476680) (lf 495452590436827174) (lf 3252619))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 14027432081) (lf 2056419)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 14967070875) (lf 141304359002337)) (node (lf 855771900466610318) (lf 565315) (lf 53332689952801) (lf 3227973)) (node (lf 828759099802173604) (lf 1794253) (lf 1925347) (lf 126453501706256)))) (node (node (node (node (lf 548883) (lf 15033720928) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 13758931085) (lf 69826438094895)) (node (node (lf 13758505101) (lf 16913031292) (lf 13758505101) (lf 13758505101)) (lf 12550840499) (lf 51132995625029) (lf 8523833435)) (node (lf 14429642887) (lf 139101174472885) (lf 14832853205) (lf 3227913)) (node (lf 303139) (lf 117111747289221) (lf 59930162520133) (lf 3293523))) (node (node (node (lf 1409392645) (lf 1597608) (lf 1409392645) (lf 1409392645)) (lf 15906218125) (lf 14027448519) (lf 17248936145)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002857885867424645268) (lf 52232641470535) (lf 68727664771132)) (node (lf 14698373275) (lf 8523341871) (lf 53332690001999) (lf 3309861)) (node (lf 125906229469349) (lf 118211393151111) (lf 9003074083391570215076) (lf 3178857))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 1513262256791076880) (lf 811059)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 8254890043) (lf 15101272279) (lf 69827176546398)) (node (lf 990895282853200012) (lf 35738154827808) (lf 17114603743) (lf 3178813)) (node (lf 127004935774343) (lf 118761216049288) (lf 1071983720075411622) (lf 3309947))) (node (node (node (lf 13356032135) (lf 139650862661696) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 15101206673) (lf 1859763)) (node (lf 14295408787) (lf 68723570860085) (lf 53332555817045) (lf 141304358772929)) (node (lf 999903581619536014) (lf 1614019) (lf 53332488618016) (lf 3211591)) (node (lf 828759099802157192) (lf 1925327) (lf 68726792429613) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 8707854109071898083468) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661834789) (lf 50583239802900) (lf 16980599003)) (node (lf 2214780937) (lf 12685058221) (lf 15101305045) (lf 3260685)) (node (lf 1351843) (lf 56630687948871) (lf 57731139018789) (lf 3277149))) (node (node (node (lf 4630814725) (lf 15302197348) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 14966972615) (lf 15906513073)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228177943) (lf 47834259308566) (lf 139104127525053)) (node (lf 14832328853) (lf 12953575599) (lf 69825364418639) (lf 3309863)) (node (lf 125906229436549) (lf 14564253893) (lf 61029942616103) (lf 3178861))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (lf 16040583343) (lf 15101206735) (lf 2056437)) (node (node (lf 12013756563) (lf 17047576702) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 6376104027) (lf 141304358985967)) (node (lf 10805764239) (lf 141300197728441) (lf 140202699579599) (lf 3211583)) (node (lf 101716168335525) (lf 647235) (lf 197919140266084) (lf 98965710602256))) (node (node (node (lf 1140924421) (lf 14362894422) (lf 1140924421) (lf 1140924421)) (lf 12953460909) (lf 5704933395) (lf 16980549845)) (node (lf 14295670933) (lf 68723570810925) (lf 68725987057749) (lf 17248821441)) (node (lf 6510092321) (lf 1613893) (lf 9445746397716005191888) (lf 3162443)) (node (lf 876591) (lf 5436448837) (lf 16980484325) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 7449747535) (lf 16040714415)) (node (node (lf 13892722831) (lf 15772319828) (lf 13892722831) (lf 13892722831)) (lf 29140413874196) (lf 121510330671253) (lf 16846119099)) (node (lf 2147647496) (lf 9298023808194401697964) (lf 139103053717709) (lf 3293461)) (node (lf 1351717) (lf 12027736546106338197510) (lf 468429893160960036) (lf 3244383))) (node (node (node (lf 13221568645) (lf 16912810108) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 14966972559) (lf 130857723101360)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 4161060886) (lf 9076798002144061571270) (lf 9445872513899808129212)) (node (lf 14832607393) (lf 17114325167) (lf 123710025195735) (lf 3244331)) (node (lf 8412526040113556504708) (lf 14027366537) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 4765048839) (lf 116561118134336) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 1712333) (lf 2056439)) (node (lf 5704425491) (lf 12819325107) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 12819030159) (lf 9445602264933595480224) (lf 9371954918371161194702) (lf 3326271)) (node (lf 101716705222821) (lf 876635) (lf 876643) (lf 116557896908816))) (node (node (node (lf 11342520455) (lf 15302418532) (lf 11342520455) (lf 11342520455)) (lf 11879653521) (lf 102157552558725185994768402) (lf 16443416757)) (node (lf 188435) (lf 106115557187765) (lf 12839492374438441861204) (lf 3195139)) (node (lf 1581217) (lf 11953940561512599404548) (lf 9445746397715736690848) (lf 3293515)) (node (lf 1417379) (lf 7315497029) (lf 16980484269) (lf 1597475))))) (node (node (node (node (node (lf 286725) (lf 14362001443) (lf 286725) (lf 286725)) (lf 1925295) (lf 15906513101) (lf 1957999)) (node (node (lf 1207006484530044932) (lf 1597547) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 3557187603) (lf 14430134419) (lf 8523849851)) (node (lf 5838659603) (lf 16980091067) (lf 139103322218715) (lf 3326211)) (node (lf 15100813457) (lf 14295801989) (lf 15504023779) (lf 3162451))) (node (node (node (lf 1409359877) (lf 12080971828) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 6375989263) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424759956) (lf 9003002017000365523092) (lf 68726792364093)) (node (lf 1532059) (lf 8523358271) (lf 1826911) (lf 3326241)) (node (lf 99517413531813) (lf 14430036103) (lf 1099008066820260004) (lf 3195235))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 53331750395921) (lf 1007699)) (node (node (lf 5570224147) (lf 15435915366) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 9076798001593970114710) (lf 69827243663423)) (node (lf 846764701211852940) (lf 35738289143840) (lf 15101321431) (lf 3211569)) (node (lf 10847144907794593103878) (lf 114362498449544) (lf 135805189808295) (lf 3187075))) (node (node (node (lf 13355835527) (lf 12885778496) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 1843409) (lf 2056403)) (node (lf 46732801122309) (lf 1548349) (lf 14698569883) (lf 141304359002305)) (node (lf 999887088542466190) (lf 581699) (lf 53332622934096) (lf 3293509)) (node (lf 792726454291169416) (lf 1925325) (lf 2056427) (lf 9664552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 11610988677) (lf 17046683715) (lf 11610988677) (lf 11610988677)) (lf 12148170899) (lf 46734814781461) (lf 8523833403)) (node (lf 117657878806662) (lf 12953559213) (lf 16980353243) (lf 3260681)) (node (lf 319523) (lf 125908377182341) (lf 55531981545509) (lf 3342675))) (node (node (node (lf 2483134469) (lf 14228455508) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 14966989007) (lf 17248936113)) (node (node (lf 114908697043081) (lf 139652339056726) (lf 114908697043081) (lf 114908697043081)) (lf 4228276263) (lf 52232641372183) (lf 563017030879117372)) (node (lf 12550627475) (lf 11732696719620923932718) (lf 69825498701911) (lf 3211559)) (node (lf 125905424130181) (lf 127008023044231) (lf 1099008066820014244) (lf 3211625))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 15101206735) (lf 679987)) (node (node (lf 12013707411) (lf 16912449643) (lf 12013707411) (lf 12013707411)) (lf 4228341787) (lf 15101272277) (lf 69827176546366)) (node (lf 990895282450497676) (lf 106115691421881) (lf 140202699612375) (lf 3277117)) (node (lf 783718705347707014) (lf 647245) (lf 1108012517094375590) (lf 3342715))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 1728595) (lf 1728691)) (node (lf 117110136283283) (lf 35738221977645) (lf 68725987057755) (lf 17249050849)) (node (lf 1318945) (lf 1630403) (lf 123710025212065) (lf 3227975)) (node (lf 385069) (lf 1794243) (lf 13429788191944845590572) (lf 1376291)))) (node (node (node (node (lf 1597573) (lf 876579) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1695823) (lf 16040911023)) (node (node (lf 1216014783430647814) (lf 125358553464916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 33538661720085) (lf 46734747664404) (lf 16980598971)) (node (lf 2147663892) (lf 139100905971885) (lf 139103322218701) (lf 3211535)) (node (lf 1368227) (lf 47834057990151) (lf 59930162274341) (lf 3293533))) (node (node (node (lf 9463472261) (lf 15436415078) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 16040714439) (lf 17248690353)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4161159206) (lf 51682885550102) (lf 9445872513900345131228)) (node (lf 12684845197) (lf 140200686117039) (lf 12913153249393756520526) (lf 3326247)) (node (lf 6641602578041397330052) (lf 14564335815) (lf 57731273252903) (lf 3309933))) (node (node (node (lf 4764852231) (lf 139650057355316) (lf 4764852231) (lf 4764852231)) (lf 8781505959783715618958) (lf 123709085573265) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107379) (lf 6241869907) (lf 9445881521099734106334)) (node (lf 12819062935) (lf 7121298999747529801888) (lf 14967038159) (lf 3244351)) (node (lf 92919941079177) (lf 745551) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 1188959098322862084) (lf 15033172035) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879686289) (lf 6107619411) (lf 16980549813)) (node (lf 117110136283269) (lf 11658630518499585720364) (lf 68725987057741) (lf 1157564759124213952)) (node (lf 53330676293649) (lf 55531042086981) (lf 8302034753247350751392) (lf 3195211)) (node (lf 876603) (lf 6241787981) (lf 15906676941) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 6375989319) (lf 140203773452495)) (node (node (lf 13892706439) (lf 138552693194836) (lf 13892706439) (lf 13892706439)) (lf 32988905898004) (lf 9003002018649834406084) (lf 2072701)) (node (lf 155035032051730) (lf 1564735) (lf 14832804045) (lf 3244315)) (node (lf 55528894341157) (lf 14430101703) (lf 486444291670442020) (lf 3277151))) (node (node (node (lf 11074117765) (lf 17047027838) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 16040714383) (lf 1153052362329948336)) (node (node (lf 1812111379) (lf 15301697636) (lf 1812111379) (lf 1812111379)) (lf 106115288703145) (lf 8191327264458147414166) (lf 9335178535360133824700)) (node (lf 12684796045) (lf 1144019871287689390) (lf 140202833862875) (lf 3260715)) (node (lf 1368103) (lf 14564237449) (lf 495453140528414790) (lf 3285391))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 1369129474381430828) (lf 14027432081) (lf 2023651)) (node (lf 46732801122323) (lf 12819325083) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 14966513807) (lf 9445602264933327044768) (lf 1843297) (lf 3350935)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 1007723) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 12953460881) (lf 14430150867) (lf 17114783975)) (node (lf 5838659603) (lf 12953559227) (lf 12839492374438441861196) (lf 3227907)) (node (lf 1843361) (lf 14295867589) (lf 9445746396616225063072) (lf 3342667)) (node (lf 1532077) (lf 7315628109) (lf 15906480301) (lf 1335363))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 1532067) (lf 14832738501) (lf 69826438291535)) (node (node (lf 9731940485) (lf 1925315) (lf 9731940485) (lf 9731940485)) (lf 483379) (lf 14698569875) (lf 8389615707)) (node (lf 5838659591) (lf 106115557138605) (lf 15101305051) (lf 3350935)) (node (lf 15101075617) (lf 15369543813) (lf 8634112179769926238370) (lf 3227987))) (node (node (node (lf 2483101701) (lf 12886278208) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 7449731087) (lf 17248936173)) (node (node (lf 1771031555610981269512) (lf 14362173526) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 9002839869819446395028) (lf 9003002018649834291348) (lf 68727664902236)) (node (lf 1794203) (lf 69823350956079) (lf 53332690034775) (lf 3178789)) (node (lf 125905692598437) (lf 15503777927) (lf 1062975421309026468) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 1513262256791076940) (lf 1007667)) (node (node (lf 3025491222364862709779) (lf 15772467302) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228358203) (lf 123709622509781) (lf 69827243532351)) (node (lf 990879889287708812) (lf 292768064666468384) (lf 140202833862863) (lf 3260721)) (node (lf 96218610196615) (lf 118760544960648) (lf 1108016365720846534) (lf 3219847))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 15101206673) (lf 2056371)) (node (lf 10182981059645083369476) (lf 35738222026805) (lf 9224371956933029675162) (lf 17249067233)) (node (lf 999903581619568790) (lf 680003) (lf 53332622934048) (lf 3342661)) (node (lf 828755251310133384) (lf 1695939) (lf 1941613) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 13758472325) (lf 17047249022) (lf 13758472325) (lf 13758472325)) (lf 12550824083) (lf 51132995510293) (lf 114248139091603012690067514)) (node (lf 2214780949) (lf 139101174472877) (lf 123709890928845) (lf 3293449)) (node (lf 417827) (lf 8412670172895966150788) (lf 59930430971973) (lf 3178845))) (node (node (node (lf 2483200005) (lf 14362673238) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 16040730831) (lf 17248919761)) (node (node (lf 114910844559501) (lf 125359358771296) (lf 114910844559501) (lf 114910844559501)) (lf 4228276247) (lf 51682885648454) (lf 68726725247036)) (node (lf 10403094669) (lf 12953575611) (lf 69825498701903) (lf 3227943)) (node (lf 99517413499013) (lf 8486466157489704943750) (lf 1892455) (lf 3228009))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 1712335) (lf 67076786634802)) (node (node (lf 14161191059) (lf 16913358972) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 123159866687700) (lf 69827176415294)) (node (lf 990895282853150860) (lf 106115691389089) (lf 14967070935) (lf 3309885)) (node (lf 1035923583015338118) (lf 745549) (lf 1108016365720617126) (lf 10939924496))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 12147925125) (lf 68723839311925) (lf 68725718605909) (lf 17249050817)) (node (lf 4362346513) (lf 1728707) (lf 123710025113761) (lf 3293511)) (node (lf 483373) (lf 1053962173398220994) (lf 13429720636300764741676) (lf 1376419)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 5436465223) (lf 17114718415)) (node (node (lf 9731956871) (lf 126458065109076) (lf 9731956871) (lf 9731956871)) (lf 32988906012708) (lf 50583239688212) (lf 17114816731)) (node (lf 1476558856) (lf 16980091061) (lf 15101305037) (lf 3326223)) (node (lf 1466531) (lf 56630687883271) (lf 486445941139456068) (lf 3342685))) (node (node (node (lf 10000343173) (lf 1376363) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 13893165199) (lf 140753462198480)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4161159190) (lf 122610110882003) (lf 9445872513900345131196)) (node (lf 14832328845) (lf 17114341567) (lf 12913288357932669026382) (lf 3162411)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 61029808365607) (lf 3342701))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14027448465) (lf 2007251)) (node (lf 1220629) (lf 12685107355) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 14966546583) (lf 9445602264933595545776) (lf 17114587351) (lf 3277119)) (node (lf 101716705222823) (lf 876623) (lf 893035) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 5839151123) (lf 16443547861)) (node (lf 954862087049461892) (lf 11658900736126696767532) (lf 68725718556749) (lf 3162371)) (node (lf 1297089473536073744) (lf 55531042021381) (lf 9445746397716005191840) (lf 3244363)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 15906676909) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 7449731143) (lf 140203773452463)) (node (node (lf 13892968591) (lf 139652204838996) (lf 13892968591) (lf 13892968591)) (lf 103915996881045) (lf 8117540287063797563540) (lf 68727732019293)) (node (lf 155037179535378) (lf 4362592315) (lf 16980353237) (lf 3293467)) (node (lf 55528894275589) (lf 15503843527) (lf 486445941139210276) (lf 3293535))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 8781650092566125265038) (lf 140753461969072)) (node (node (lf 3422724115) (lf 15772450916) (lf 3422724115) (lf 3422724115)) (lf 12886417588) (lf 9076798002144061571222) (lf 9445872510601273245884)) (node (lf 14832279693) (lf 1581121) (lf 15101321435) (lf 3309867)) (node (lf 3154436103) (lf 14564335753) (lf 495453140528414758) (lf 3309935))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 1369121227842879504) (lf 15101206733) (lf 2023635)) (node (lf 3556941829) (lf 16845889723) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 14966841495) (lf 9445602263833815416992) (lf 53332690051153) (lf 3178821)) (node (lf 101716168319113) (lf 1695949) (lf 1941739) (lf 123154966773776))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 14698586323) (lf 17114783959)) (node (lf 188423) (lf 139101174472891) (lf 12839492372788973043788) (lf 3252619)) (node (lf 12953329809) (lf 15369609413) (lf 1859683) (lf 3178833)) (node (lf 1925293) (lf 3984911095072614285324) (lf 139104127590605) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba347c5dd0d1d 0x1af246bc3930a56 0x196415548d98a3e 0x6bc18982a18542) (w 0x6a415041af81de 0x1a1436748db81de 0x237e23784b091bb 0x238635386450921)) (q (w 0xcc619883350415 0x10fa19ac6450d9d 0x9242a4816b00d2 0x102c04948e3848a) (w 0x19e433d838e91cb 0x1afc32986ba91cf 0x1afe07182988d77 0x154c25d48e98502))) (q (q (w 0x19542d648eb8cfe 0x1c9c0d145a78b4e 0x16b600686f70df2 0x23b6330866b0b91) (w 0x1b52477c1030229 0xada478c65f0cca 0x14fc1f748f38c8e 0x193425848f58a92)) (q (w 0x129c32b849e91ef 0x129e33284a0893f 0x1ad247cc281056d 0x124a47dc6730d22) (w 0x19fc25f48fd88de 0xaa40ef82a491ff 0x48c07481449203 0x12f432f84c29207)))) (q (q (q (w 0x24162a0839d097b 0x3d4483c3850945 0x1cc63de87309213 0x242e42985f31095) (w 0x243644e85f31129 0x243e45b818310d1 0x244619783330415 0x1ae2489c5810b79)) (q (w 0x23ea48ac6910dca 0x21a443588610be6 0x1f1c3ba491790b6 0x246e266885e9233) (w 0x245248ec6910d71 0x15da48fc30b0cea 0x24860c1854b0dd6 0x23fa491c7c70e71))) (q (q (w 0xcdc36c49258aae 0x24a62f985a2924f 0x1302495c3a30b99 0x1a14365492d8746) (w 0x24c632286ca925f 0xdf424e4933895e 0x24de2378494926b 0x24e613681a503d5)) (q (w 0x1ada49dc6850d99 0xe94261493d8d22 0x82a261c67f0aae 0x64c0d281ab117e) (w 0x25061d284bc927f 0x1a144a1c3250d9d 0x251e0e3820a928b 0x22ba4a4c6e31239))))) (q (q (q (q (w 0x1984152494b8ba2 0x253e136820a929b 0xad24a8c2810535 0x127a11cc23d0472) (w 0x9e41af423d86fa 0x255618e834892a7 0x21124abc5f30d75 0x1dea4acc6750ce6)) (q (w 0x7dc1ee873f0f42 0x257630c820a92b7 0x257e17f830f0bc2 0x3b44b0c28d0549) (w 0x1084213893292c7 0x24ce13c83568843 0xa824b2c3a50041 0x1c1c3a04967834a))) (q (q (w 0xcd4257474183ee 0x694198835692d3 0x19d435c496b8616 0x19cc250496d862e) (w 0x10041e4496f8a3e 0x8741054971878e 0x25d62fc86ba92e7 0x3ac24f49778a42)) (q (w 0x12924bcc37d0a3a 0x6ac1c182a90cda 0xdb44b2497b8cf6 0x25f6192834892cb) (w 0x18da4bfc68b0d9d 0x1a4c27349818be6 0x261628a85729307 0x7da4c3c64d0929)))) (q (q (q (w 0x152c2bd473f8e7e 0x262e28c896c9313 0x139a4c6c4350c49 0x1b42094c4870252) (w 0x9bc320498f8c0a 0x9e40f449918bf6 0x265619282ba9327 0xf2a4cbc51d0479)) (q (w 0x1aaa4ccc44100de 0x14944a1499b8d0a 0x267e19282b4933b 0x58c21984e30ab5) (w 0xe0c2d4443382d6 0x268634d866e8ab7 0x1ee24d1c64d0531 0x18344d2c3dd1232))) (q (q (w 0x26a634886d4934f 0x1cec4d5c7c30df9 0xc5410549ad801a 0x26ac3bb49af8606) (w 0x1aa24d5c3dd001a 0xa0414b49b18bce 0x26d63e187769367 0x15aa4dbc52d095d)) (q (w 0x143427349b982ea 0x17fc2d149bb824e 0xa3c34a866e937b 0x270632582b4937f) (w 0x82a4e1c2810569 0x16924e2c3050632 0xb7419e49c78356 0x1c124e4c16b02ca)))))) (q (q (q (q (q (w 0x19242cb47058e0e 0xdcc2d147078922 0x3a44b049cb8922 0x273634186ce92c3) (w 0x1a9a05ec0bd0239 0xc944e1411d8d0a 0x2746349866e939f 0x1b524e9c17b06b5)) (q (w 0x5cc2b349d58aae 0x2766172835a93af 0xfba4edc46f095d 0x18fc31c842b0bfa) (w 0x88431b49dd86da 0x18dc30189df8c7e 0x278e34c820a93c3 0x24424f2c1030969))) (q (q (w 0x5ec1af835d061a 0x27a6220856a93cf 0x1bf637f86fd0019 0x1bfe125824306ad) (w 0x27ae14d864d0925 0x27b6125824306b5 0x18e431f84050c05 0x27c617786aa93df)) (q (w 0x4524f9c7410f81 0xfec35349f581f2 0x27e606b849693ef 0x52a4fdc1c90415) (w 0x38c4a849fd824a 0x26b64d681f693ff 0xbbc07186470531 0x209c41289f193e2)))) (q (q (q (w 0x1cee39d81f69403 0x280e24986450d4d 0xf72502c6430b2d 0xbec10547778eee) (w 0xc4c180820a940f 0x1aaa504c8670627 0x139a505c4910c8a 0x1a5c2a88a0d824e)) (q (w 0x28460bc80b6941f 0x1b32509c0e30535 0x250a50ac4950c8a 0x28664cf8a178c8e) (w 0x82c171c12505c5 0x287630085a49437 0x1b3a50fc3730929 0x1bdc0064a218c8e))) (q (q (w 0x48c0b346f78df2 0x278e2f289e29447 0x28960c5818f1425 0x1242513c5510dbd) (w 0x1c2403a4a2986e6 0x35c08a46f98df2 0x1dca516c0f91457 0x1b5a37cc3dd0df2)) (q (w 0x11bc4db4a2f8d22 0x28ce18e82ba9463 0x8fc306832113e5 0xae24f9c6cb0d9e) (w 0x193415c4a358502 0xe342d44a378966 0x28ee06f811a9473 0x248e0fb89230f31))))) (q (q (q (q (w 0x2ca51ec1230291 0x191c3554a3f8112 0x3e44924a418532 0x290e1c6849e924b) (w 0x2916417852d1079 0x1282523c3390dbd 0x49c0a44a498a3e 0x293606581649497)) (q (w 0x1e62527c0d70925 0x14e448cc3dd1232 0x291e34c8a4694a3 0x281a529c24d0141) (w 0x15142ba4a07860e 0x295e23e84a294ab 0x296631f84050c71 0x296e25986490b79))) (q (q (w 0xd741ac8267140d 0x199c10e82a294bb 0x5a252fc2210d6e 0x26405a4a61813e) (w 0x29962a084ba94c7 0x299e241853b0975 0x82a534c0d70549 0x1b62535c2fd061a)) (q (w 0xdcc2d54a6d8a96 0x1d863e3876094df 0x7f414581b70545 0x181c304895a94e3) (w 0x29d632485c094e7 0x15f253bc26906b9 0x29ee28a8a7988b2 0x23d6421885111e9)))) (q (q (q (w 0xd641af82731221 0x29fe2a2857a94fb 0x2a0622985410af5 0x281c488824306b9) (w 0x9c44884a83860e 0x952542c35906be 0x24441338a878132 0x2a141838a071506)) (q (w 0x1ae433382a49507 0x124424a84e901ae 0x29d653a84b29513 0xa82545c5190d71) (w 0x171a546c0370072 0x19c0e64a8f8c0a 0x17cc35b4a918496 0x2a56378898a9527))) (q (q (w 0x17324b9c24512e5 0xa2c4b94a9780c2 0xaae1af82a50556 0xa8a54cc03b0b51) (w 0x169454dc6550cd6 0x195433582a6953b 0x2a86232863e953f 0x1722382c7050019)) (q (w 0x1a042e64aa38cfa 0x2a9e04b80b4954b 0xa9a554c4650c81 0x16fa555c6790366) (w 0x16042e04aad8b02 0x2ac604d843e955f 0xf22559c9e30dad 0x24441ae4ab588ca))))))) (q (q (q (q (q (q (w 0x14442504ab78306 0x17d41bf85a29573 0x2af612489e29577 0x2afe18782ff0415) (w 0x171a547c391151d 0xe9c55a4ac18b0a 0x1b6430c89e29587 0xc7436c4ac58dba)) (q (w 0x2b1e3238683056e 0xdec1ee89b50ec5 0xc1c139835e936b 0x1ad433185aa9593) (w 0x82c19c86d89597 0x177c35b4acd93c6 0xd6415282ab0cce 0x196c36e42ab8616))) (q (q (w 0x8940db46db8db6 0xfc47246dd807a 0x294e0318a5291cb 0x1b72548c1951521) (w 0x178431246dd8326 0xebe1b683ae8c4b 0xe3a2c3c3710b0d 0xdac473438f86d6)) (q (w 0x2416265890491cf 0x73a0e6c1950399 0x177c30141cf832a 0x6de0c981b68c07) (w 0x6e20dac1930369 0x64c0dd41b98326 0x26362f0898c8377 0x17c24b9c19312e5)))) (q (q (q (w 0x175c2f745f18bae 0x17b62eb85ec8bdf 0x11ea0e2c18d0389 0xd8c1bd447b86ce) (w 0xe661b2839886f7 0x6821cdc3650735 0x176430741a18316 0xde61b183788c1f)) (q (w 0x160a306c5d90c19 0x62c0d145838bb6 0x130e08584c28347 0x282249cc2bd1271) (w 0x19dc2ad4a098fee 0x28763388a1c8ab7 0x2b2a51cc6771471 0xc5452f4acb8ce2))) (q (q (w 0x27760ff89dc94bf 0x2a12103c20714e1 0x14cc2104a7182fe 0x29ce2ec8a728843) (w 0x238a541c17f1505 0x64c4b54247848e 0x25ae33a8a8891c7 0x322d6c18b0b59)) (q (w 0x1bec00647038e06 0x36380800c8df7 0x7da380c73703ed 0x1cf40fb47378e72) (w 0x1ce63b983dc83ef 0xf7239ec77507b9 0x1dec1ee47738ef2 0xf763be83dc8eeb))))) (q (q (q (q (w 0x11ea3bcc78b08f5 0x1e2423d477b8f0e 0x1e1e3c6847a8efb 0x160a23dc78508f5) (w 0x1ea42c147858f4e 0x160e3d285828f13 0x1a3a3c5c7c90d1d 0x1f2c347478d8f9a)) (q (w 0x1da63e287688d1f 0x1ce2380c7c50e01 0x1f1423d47398f8a 0x1bee3e386fa88f7) (w 0x1cf239bc7c70e6d 0x1f1c2c1473d8f8e 0x1c2e3e1870a8b07 0x1cba394c7c30e51))) (q (q (w 0x1f0c3b1472f8f86 0x1db63e1876c8ec7 0x1dea3d2c7c30f5d 0x1f0c3c2477b8f86) (w 0x1c363de870c8f0b 0x1d1a389c7bd0e25 0x1ef400647478f7a 0x7de3de81f6801b)) (q (w 0x1c3a3b9c7bd0ee5 0x1e8438d470f8f42 0x1c7e3d0871e8e37 0x1d92391c7a10e45) (w 0x1e843b747658f42 0x1e0e3d087828edf 0x1e7a3cac7a10f29 0x1e84381479f8f42)))) (q (q (q (w 0x1dd63d087748e07 0x1d6a3bcc7a10ef1 0x1d7438b475b8eba 0x1c863ae87208e2f) (w 0x1c4239ac75d0e69 0x1d743a847118eba 0x1c963ae87248ea3 0x823aec8870041)) (q (w 0xdbc01043e787ce 0xdae1b5802086df 0x823d0c7fb0041 0xd8401047a7910a) (w 0xdb61b6802086c3 0x821b8c3710041 0xfb401043e187c2 0x1ea6415802087db))) (q (q (w 0x823d7c87b0041 0x216401047bd90de 0x1f1644580208f87 0x823e3c88f0041) (w 0x21fc01047c990e6 0x1f3643b80208f97 0x823fdc8430041 0x7c1f740218fb2)) (q (w 0x1f663ff83ee803f 0xfba00ac01507dd 0x206c3ec401b8036 0x1d7640d875c87df) (w 0x1e822c3c1990b0d 0x20643d347a18312 0xd863fe83608f4f 0x1e221b8c19906e1)))))) (q (q (q (q (q (w 0x6442c147898322 0x1e160c887848b07 0x1eba3d4c7ef0f51 0x200c3de47af901e) (w 0x1f0e3fb87c28f7b 0x1f1a3e2c81f0f89 0x201c3e447c79046 0x1f2e40987ca8f93)) (q (w 0x1fea3e6c80b0f99 0x1f3c01047d98fe6 0x1f3e33a8a5e8043 0x26b23fdc2bd11c5) (w 0xf2a3ffc2850506 0x6a415c465070e 0xa62421c53d0a8e 0xa3415348598502))) (q (q (w 0xfec4ad486f8356 0x16642cd85d70426 0x21de308863890e7 0x15ca43dc1a9054d) (w 0x22162a3887f88a6 0x1b6436d821f1579 0x155c19b835d06b2 0x147c35d48878cfe)) (q (w 0x223e26484a29117 0x81c14580410545 0x238e3af8378840f 0x1a9a52fc6dd029d) (w 0x26aa542c5990c86 0xa624d5c47308e2 0x1a4436c4a89930e 0xa2c10382a4957b)))) (q (q (q (w 0x9c4133820a840f 0x2b4607d86fc959f 0x25fa569c5210295 0x3a43de497f8a52) (w 0x30e061811e95ab 0x26b256bc28b05c5 0x120c4dd4ad9850e 0x3524ddc6930a9e)) (q (w 0x2b762428adb8212 0x2b7e0748123051a 0x1c12570c3fb092d 0x46407080db01fe) (w 0x36c08a4ae38236 0xa2415b4ae581f6 0x27d2574c0fb15cf 0x13ac24849f582da))) (q (q (w 0x13ac294856695d7 0x19fc2ab8abc95db 0x2bc633f8abc95df 0x1ae2579c64d056d) (w 0x7dc3a64af58d2a 0x25c0b54af785f2 0x2bee19b8af095f3 0x1c6257ec6e50aae)) (q (w 0x13242504719801a 0xd82580c0f315ff 0x1282581c0ed01ea 0x103435c4b0581e6) (w 0x2c261ce88ea960f 0x1f0a585c51b1269 0x2c3600a801b003e 0xad2587c087016d))))) (q (q (q (q (w 0x3e425f4b118c8e 0x5400d87c69627 0x1fc05b4b1591a6 0x1e4553407f810e) (w 0x2c5e19b835a954f 0x193a58cc5991185 0x16644064b1b8916 0x2b4258ec18b0322)) (q (w 0x13245894ad181fe 0x11f40c6818f0572 0x250608589409627 0x233258fc4f30ad5) (w 0x2c862eb85dd0d52 0x1d5a591c74b05e9 0x2c96163832d03ee 0x2c02593c5dd0d4d))) (q (q (w 0x2942594c47d0cf6 0x2cae4cd86ab0d0e 0x1aaa596c2870c9d 0x19fc36f4b2f8d12) (w 0x242633d89089663 0x2cce11982350d99 0x2cd61b383630921 0x2cde11982350da1)) (q (w 0xa8259cc0891221 0x1ecc2f84b3b8586 0x84c59ec5d70e72 0x8c45888b32967f) (w 0x1ba458b4b118466 0x160430686ca9683 0x1c043a14b438c86 0x112439c877e968b)))) (q (q (q (w 0x1a041d184ba8eff 0x2d2610985f0968f 0xc41bc87050ecd 0x132425f476786c6) (w 0x1b844d44b4b88fa 0x2d3e2ed8598969b 0x26ba5a8c6e115e1 0x2d4e0ca85e1049e)) (q (w 0x2d5611982310575 0x2c9a5abc2c90c9d 0x8443574b278bae 0x17a41ba870696b3) (w 0x2d761748b2e96b7 0x17a41f98a050d4d 0x1c6638c80e6940b 0x21aa5afc17b1681))) (q (q (w 0x1642e04b618aae 0x8d41188aac96c7 0x2d9e2c0859896cb 0x124c24b83751355) (w 0x108c2de4b69966a 0x15c5b14b6b883a 0x2db62ab88d496c7 0x18fa552c3a31549)) (q (w 0x16042cb4b6f8c22 0xf541e7844896e3 0xfe41fe859e96e7 0x1e4c06d84fe96eb) (w 0x2dde3bb87730dfa 0x2de644486ef10ad 0x244257fc47d15fd 0x199c35c4b7b8bf6)))))))) (q (q (q (q (q (q (q (w 0x19d41858b7d8552 0x2cfe1fe8b3e96ff 0x175c5a487410f6d 0x17742ec86ca9693) (w 0xc8434686ce9703 0x219448f88d09707 0x1bbc4354b85919a 0x123c3b34b878dc2)) (q (w 0x21a437488d49713 0x2ca442d4b87970e 0x2e361fe85969717 0x171a5bec67516f9) (w 0x2e463088b8f8746 0xf125c9c58116c5 0x106c3654b9588d2 0x2d3a5cbc52f0ad2))) (q (q (w 0x8443544b4f8bae 0xc841a24b998bd6 0x2c0623e8b009737 0x2c125cec04506d5) (w 0x35c1544b9f88fa 0x7c00d87ae9743 0x84c5ac4ba3802a 0x2e961f9849096b3)) (q (w 0x24b25d3c6110dbd 0x173a5d4c47d0992 0x12925d5c67f0c22 0x2ebe23e8bad81e6) (w 0x2e7252fca5f1675 0x219c5864b9d8326 0x2ec60cd859e961b 0x2ece1f983f70e0d)))) (q (q (q (w 0x165a5dac52f0d9d 0x1b325dbc5d70bb6 0x2d2c4364bb98d1a 0x2ef65848b0c9777) (w 0x24f25dfc6171351 0x2f0633a83150bf6 0x2ef25e1c27f0549 0x11f4264850b0a3a)) (q (w 0x184c1d4843e977b 0x2f162aa809b08ae 0x24725e3c10b0f5d 0x2f2633a891d8dc2) (w 0x23825e5c01f06d9 0xd6a5e6c3f307ee 0xcdc0bd8ac504e6 0x1ed42f74bcf8dd2))) (q (q (w 0x1f043064bd18eea 0x2242fd822c97a7 0x2f5e17889ac97ab 0x19025ecc3310dad) (w 0x17225bdc35b16f6 0xba45cd4bdb8c22 0x2f7619383489737 0x1f225efc6e11781)) (q (w 0x22a400f80150036 0x131433485c697c3 0x14e25f1c3a30c22 0x198c36f4be58f46) (w 0x2f8c2e38a9117cf 0xe8c34086111756 0x2fa65c1895a9523 0x1af25f5c4710921))))) (q (q (q (q (w 0x1440534bed8d2a 0x285c15b40518432 0x1ba41988ac4814f 0x166432186ac942f) (w 0x2fbe109820f0422 0x9cc13483311565 0x1efc3064ab38dd2 0x9f40bf835a97e3)) (q (w 0x11a40bf8b7a97e7 0x2d1a5bdc6ef04fa 0x1b2a5a3c4c908fa 0x1dc41cc4bf58c0a) (w 0x2fe61d183c897ef 0x1a9a5fdc6950d6d 0x2ffe2488bfd8b1e 0x2b32600c4190acd))) (q (q (w 0x2f0457889a904a6 0x300e30a85ce95e3 0x82c4d785fb0d6d 0x301e00d8b9c980b) (w 0x1dd2604c33b1589 0x1dda605c52f0a52 0x2baa606c52f0a52 0xc5c5be4aeb88e2)) (q (w 0x234c00f8b14981f 0x30462ab889e962b 0x281a609c5571119 0x29c45418a5d04a6) (w 0x13cc2b34a5d82fe 0x3056222856a9507 0x9a41054c1789e2 0x64c1514c1984e6)))) (q (q (q (w 0x2f041984c1b832e 0x307660c83569783 0x173260fc3910989 0x306a610c4c50cd2) (w 0xe945e54c238612 0x2ef45944bcb873a 0x3096076836c977b 0x1a9a484c47d1211)) (q (w 0xe8c25e4c278d0e 0xe3c1e34c2981f2 0x142c1f74c2b92e2 0xc940534c2d86da) (w 0x171c12781cc814f 0x142c00f4c2f8b9a 0x178c2c34c31918e 0xf2401d83c08b0f))) (q (q (w 0x30ce1c783c08077 0x1aba61ac0ed0945 0x12141b74c3785ca 0x82c19c86d69873) (w 0x30ee13a826b13c6 0x53a4f0c61713c1 0x146c47d4c3d8116 0x2640594c3f8bf2)) (q (w 0xcec36b4c4184d6 0xc4c1524c438c32 0x30ec31f4c4581e6 0x30761038c1c9877) (w 0xd2a5cfcb9f1059 0x18ea5f7cbef05e2 0xe8c3088bab03ae 0x8a402182a8988f)))))) (q (q (q (q (q (w 0x18ec2048603071e 0xb945d04c49878a 0x3e418e8345022a 0x184433f8be30dbe) (w 0x2e7c264882c9743 0xc8c5b28348973f 0x313659a886c9897 0x313e01787290341)) (q (w 0x82a628c4d90c9d 0x18ec523826f04ca 0x31562ab86de98a7 0x314a5b5cb6b0ad1) (w 0x1a46164c578c22 0x147458484bb1862 0x13244848b471696 0xf12616c67f08fa))) (q (q (w 0x240433783cb0972 0x35c369864f04fe 0x124c62984b98b16 0x161c409889717d6) (w 0x103420382e5188e 0x148c59586a707ca 0x2944268868709b2 0x1b042ae8c2d189a)) (q (w 0x14942208b270cfe 0xf962b58a050ace 0x124c62983730971 0x231c409889717d6) (w 0xb942f38c470b0e 0x1a1c26c8b2b0d4e 0xf945808c4d14a2 0x1104593867f0d82)))) (q (q (q (w 0x15ac50285670a4a 0x1f0430785bc87cb 0x2c4c25d87410722 0xe6225cc47d0992) (w 0x183c2de8aad00b6 0x1d043b887c10b0f 0x1a1c26c864f031e 0x312c25c8c4d14a2)) (q (w 0x14945ae8b270b02 0x19ac5d044b997de 0x2eac2e381d30cc6 0x1b4e33f83a30c22) (w 0x149436983e51175 0x281425c43e58ace 0x14742858bca8973 0x13244848b010976))) (q (q (w 0x1d943da4b1388fa 0xc45d0c5ef06f6 0x1a9c24982f1185b 0x1a1c26c8beb1656) (w 0x2c4c44a8bcd14a2 0x30c640788bf10f2 0x19fc36083e50972 0x159c292856b164e)) (q (w 0x1a1c5fe8bea87cb 0x2c4c44b8bcd14a2 0x22ec43e88c71026 0x30b25fec525164e) (w 0x1aac616c4930436 0x1a1c26c8beb0d4e 0x2c4c44a8bcd14a2 0x174440788bf10f2))))) (q (q (q (q (w 0x2ff62928b2717fa 0x159c29286d307ca 0xf9633f86c10ad6 0xaa41e281a912c9) (w 0x124c13f80d71202 0x316e1728c598c9e 0x23862f4837511c1 0x2b8c03880730df9)) (q (w 0x2b941ee87770efe 0x7643358c4895c7 0x2eac2e3863103a6 0xe8c3088b47188e) (w 0x2b7c62d41d98cfe 0x1a1c26c83731656 0x2c4c42d8ae317d6 0x1fdc43288570fea))) (q (q (w 0x14942b5844110ce 0x160450286318ace 0x14940ec88630ba2 0x21842b585670882) (w 0x157437a867f07ca 0x30042b541d98586 0x2b8e5a2825e87cb 0x1312572c06f03c9)) (q (w 0x70415a4b45874a 0x70c15c4c018646 0x1cec3818ad1188f 0xf940ec4c498e7e) (w 0x16f40e1839883b3 0x1efc3b5858698b7 0x16042e887750e7a 0x106c20b85bc8b0f)))) (q (q (q (w 0x161c5b5cb6b18bb 0x225c2e885811896 0x226460886d30b0f 0x1b4e360889510da) (w 0x132425089251455 0x13b45c586d308fa 0x76427484f309ea 0x7662ae86f50586)) (q (w 0x2dc04b80870f85 0x1f43e146d3816a 0x11a4369492580ee 0x1f5456f827b124a) (w 0x5b40b98171104e 0x13cc5cf41d983b2 0x2ff425c4b8b89d2 0x159c2928a91106a))) (q (q (w 0x19fc36083e50ad6 0x157437a8b8b1066 0x14e462589229717 0xf663fc83d910fa) (w 0x2ca29cc7b90c1d 0x18ea01ac0b5006a 0xc4c53449238c22 0x72433585e3022a)) (q (w 0x2eac2e380f9032a 0x19fc1d1861117c6 0x317e12d834a973f 0x12442c5837318b1) (w 0x136417288970d4e 0x2cac5898adf0d0e 0xf64463881314a2 0x2c9c5f78a050972))))))) (q (q (q (q (q (q (w 0x14942b5844116ba 0x2e7c5fe8c310ace 0x2c9c2b585670a4a 0xf6633f86c107ca) (w 0xc4c15288db15a9 0x171c0e481cb0cd6 0x19fc1d186111756 0x22642c3889b1006)) (q (w 0x13b4580889510da 0xf6427484f309ea 0x3a41b843d98d82 0x19ac18988db054a) (w 0x2eac2e381c90396 0x12e633f83a30c22 0x12ea2c3c5e70d5d 0x4243d74a058a9a))) (q (q (w 0x7641ec8b8a9603 0x6821ecc55d0dea 0xf943184b13842e 0x17442c084f316b6) (w 0x12e45de886310b6 0x219c3fb88610cfe 0x157437a83d9104e 0x251c1f643d983b2)) (q (w 0x291c58681a50352 0x118c22b81e903d6 0x9ec49286d30c56 0x219c5b087d515be) (w 0x5cc0b888270fee 0x1b040ec83d902da 0x7662ae86f50cfe 0x125a1ecc67f1721)))) (q (q (q (w 0x1aa225cc37701c2 0x11342bd462b85de 0x94405046318a92 0xaaa050c16702ca) (w 0x1bb435a42518cea 0x24962f986b48557 0x251e33e86111565 0x190254bc05f152d)) (q (w 0x543d44ab38bea 0x16042f385969657 0x2e463728a2e9717 0x2caa5cfc5251281) (w 0xd62595c01f0036 0xa925d5cac90662 0x1a145ff4bbd8cf2 0x2ff654f85a897df))) (q (q (w 0x2ffe37b875f06f5 0x1292618c089016d 0x6c42d24c5988fe 0x16142d24c618bee) (w 0x319607487a898c7 0x319e188851f1229 0x1272210c4210851 0x924535442988fa)) (q (w 0x5ec19b83590db6 0x144435d4c6993ce 0x2aae0778aaa98d7 0x159a632c0ef18c9) (w 0xd2a636c4ed0a4e 0x2b625acc2f116b2 0xaec15b8ae90382 0x132c232857a95b3))))) (q (q (q (q (w 0x134c26c849298df 0x6340c782b498e3 0x31d608184b298e7 0x125263bc36706ca) (w 0x31e61b1836701c6 0x179c2f9859d10f1 0x1bbc5be86bb0336 0x254a63dc36906c6)) (q (w 0xb744b94953857a 0x20a24b9c35f06b2 0x1bcc0c38c7d92a6 0x31ec44484f310ea) (w 0x125427480d70612 0xd8c1b38489189a 0x223263dcc791082 0x10c2504c7f864a))) (q (q (w 0x13cc59a4c81893a 0x32160b981149907 0x21b2643c6190db5 0x17442de4c899906) (w 0x1b54302861110fa 0xd943278685111a 0x322e43c836906ce 0x15ca646cc7710e1)) (q (w 0x127a647c4650996 0x249a648c0f1070a 0x249e342888d0cfe 0x21c2649c2bd1051) (w 0xd9c1b284c918ea 0xd8264bc4a1192b 0x325c64cc0cb01e2 0x1b8463f83449937)))) (q (q (q (w 0x31fe35e86b505ca 0x15d264ec1ab0551 0x11ac2bc4c9f88ce 0x2e9a650c6ed08d7) (w 0x170c43e8ba78cfa 0xda41e983650c1e 0x96c3a087c1111a 0x326a1e9c8810ff2)) (q (w 0xe7c2e34c9b8ce6 0x329633e861d1947 0x329e33e86110da9 0xd9c654c2cb1659) (w 0x1a045c74cab86d2 0x32be0918360995b 0x1b6a62bc67d18ad 0xd82658c6170a8e))) (q (q (w 0x20a2659c01f002a 0x13a459a4cb58352 0x128a65cc86d196f 0x144c4364cbb8706) (w 0x89c0da4cb7996e 0x32fe18886ba997b 0xa82496c6811259 0x98455b497392e6)) (q (w 0x1ff44b98307140e 0xaf415049739106 0x16842524ab78356 0x330664982a08b43) (w 0x32d41b04cc38616 0x34c64982a4996b 0x330c1858675196a 0x25ce0c189729987)))))) (q (q (q (q (q (w 0x331615e83090549 0x320c43a86f312e5 0xaf4662867b10da 0x222465a80d31052) (w 0xc2466040d39986 0x9e415e81e292e7 0x13246448874996b 0x34e06989729913)) (q (w 0x21b24b9c54b0db5 0x34c06b8b03092a 0x1b6a069c36306ce 0x24b2660c6170ab2) (w 0x21f42648b4702ae 0x23620abc47d0ba2 0x9e45af48d98ce6 0x23644448685111a))) (q (q (w 0xd8c2cb85e70d06 0xd9c1b4864f10f2 0x1ba433f8bd89987 0x2224342888d0c32) (w 0x330c188830d14d6 0x55c32786831052 0x31dc63c887110da 0xda41b388830ffa)) (q (w 0x21e406988410502 0x2f6601d8c3282af 0x2aa423284cb0bf2 0x330e39481a29867) (w 0x19dc23e8c951975 0x21b463b88711932 0x34c420815718f2 0x55e264887081a7)))) (q (q (q (w 0x1b7c0de862d03c5 0x3e40aa82b9158e 0x304c33f815711fe 0x1a14414819b111a) (w 0x11f432782970d06 0xa041778c7910da 0xda41b38841057e 0x34c42b8c7710e2)) (q (w 0x31dc484887082af 0x15d20abc88902ae 0x21d42a2817d08ca 0x21b46268c8309d2) (w 0x222463b887102ae 0x31dc265887082af 0x21c40ab8c890c5b 0x55e657888918ee))) (q (q (w 0x156a563c6911315 0x19cc55c4c898b0a 0x32be2668c809933 0x32bc662c47d1919) (w 0x32be1b086730a22 0x331e27485f90d69 0x20a40d486ed16f9 0x210418b851901de)) (q (w 0x55c657886d18f2 0x16a2657c12306c2 0x2f22664c2a90cd6 0xc5c2448c4d09d2) (w 0x2bda665cc791082 0x2c44655ccab0422 0xc94666c349068a 0x31e46658ccf911a))))) (q (q (q (q (w 0x5cc34e88810ff2 0x331464d4ccb90ae 0x21d4665886d0a3e 0x34e0698157195e) (w 0x128a0abc6911885 0x16f264dc4a1080e 0x61c2bc4caf8c0a 0x12ec03484be998b)) (q (w 0x334617788e89997 0x334e29289451825 0x15da66ac5f30b49 0x15242b94cd782fa) (w 0x336e1c185a299b3 0x251266ec27b0c7d 0x1b844444cdf8a5a 0x11f44474ce19906))) (q (q (w 0x32ee33b8cba99c7 0x12842748b9f0acd 0x2222672c4c908fa 0x19443398ccb19a6) (w 0x5cc23e84c919ca 0xd145aa8caa99cf 0x32ae44087f90692 0x32ac19286e11119)) (q (w 0x21b46418c791112 0x31dc43880d319ce 0x32ae64280d702e6 0x1324585c6731615) (w 0xdf41e04ce988fa 0x138c2aa801b08b6 0x31ec43684c91282 0x33ae42b8883074a)))) (q (q (q (w 0x33aa5cfcb9f11b9 0x31dc43880d31956 0x2e7c157864e9957 0x6c67488890d0a) (w 0x13244a084e30aaa 0x2e7e1b483671106 0x215c5cf8c7b10d9 0x22246418bba99d7)) (q (w 0x223460986e50cfe 0x33ae07c885719d6 0x320c63c8ce1199d 0x33ac0b988810ff2) (w 0x34c63b88711956 0x333c5cf886c999f 0x34c63b88711956 0x223433f8bba99c3))) (q (q (w 0x32ac07c8ccf19c2 0x31fa5ddcc7710e2 0x210433a8521139a 0x17e45cf886d18f2) (w 0x155c00d83250dea 0x14942718c130aaa 0x33ac19f81731776 0x157406988831956)) (q (w 0x193a271cc7710e2 0xda41b389cd8502 0x32ae22783ca9777 0x139627284e10941) (w 0x82c24c82e10549 0x1ff452e42e1940e 0xf1224cc2bd1106 0x1ac0e383c905c2))))))))) (q (q (q (q (q (q (q (q (w 0x15a422089931272 0x1ec24c87d702e2 0xb8644187fd057a 0x1e40588b3906b5) (w 0x1f5c04b8125159e 0x1ff40b681710612 0xb8441440799106 0x127409984a285c3)) (q (w 0x1a8c22085648267 0x4c435c88890792 0xa0406b849b0532 0x13240998bbb0d06) (w 0x210463b887108fa 0x126e2aa89408933 0xdf424c84e50036 0xe94264807b0266))) (q (q (w 0x21c4414847d1106 0x21c2099c2e118ee 0x2eec63b86851826 0x210444482811916) (w 0x194c33d86770ce6 0x2e7c15b42e18ca2 0x222457d888d0d8e 0xa045dd8683124e)) (q (w 0x1e467244998a4a 0xb8424c884101e6 0x1e61708133191a 0x31e44208c9312d5) (w 0x22241b183670622 0x2102099c86d1906 0x1e409942e198f2 0x19d4170886c80f3)))) (q (q (q (w 0x334c64541338ce6 0x19ec33b88410502 0x4cc4448c8310da 0x19443298c7710e2) (w 0xc7433f86d88267 0x1a0c3428345111a 0x21c46698bbb05de 0x3cc67342e198ee)) (q (w 0x31dc4388c8310da 0x215c0b982e11082 0x222427180d300f2 0x199432d8b4485c3) (w 0x1a44446899d0216 0x126603c88570d06 0x31e44208cb912d9 0x4c464b44e590da))) (q (q (w 0x139423e851f0d72 0x1e442b81330932 0x323417084e301a6 0x4c6338892480f3) (w 0x3332099c2470169 0x91e19288810ff2 0xb8632d86651995 0x12662a284cb1281)) (q (w 0x1e443a8c7710e2 0x11642ba407981a6 0x138e1848ab681a7 0x13960c383090291) (w 0xa9a3ebc2790c81 0x249e33c89258356 0x223249cc2490c6d 0x1b9c42b8889128a))))) (q (q (q (q (w 0x15f429286f30dda 0x18b40be84650aea 0x25ae2a185728c5b 0x21f252ec4810941) (w 0x32dc316487d968e 0x2bee34a8c188c5b 0x2fea59cc01b1965 0x220c59c4b458be6)) (q (w 0x2e7e122863c9673 0x15d25fdc5850b51 0x19c45494c8b8a92 0x324e19283429527) (w 0x1b6a633c67318cd 0x173a64bc42d085e 0x15d2659c6810746 0x32e628b8cb782fa))) (q (q (w 0xa04666c325056d 0x139a670c103199f 0xbbc14b4ce58a0e 0x33ae242892c99cf) (w 0x33b6231808b016d 0x2a4a677c31712ad 0x2232678c691062e 0x91c27483171792)) (q (w 0x22242448173189a 0x210431688751906 0x31ec42b424798f2 0x147c4364247848e) (w 0x113c31f4c4d848e 0x82c63dc61b18f3 0x17ec2fc8b391832 0x1ae435d86930d2a)))) (q (q (q (w 0x19cc44187fd189a 0x18e2626c24710da 0x3132679c641085e 0x215c4448b790622) (w 0x7e46098a1696f3 0x223433f88830ffa 0x215c44187fd14d6 0x2f3a626cc7710e2)) (q (w 0x19fc42b87fd1826 0x313463b8871111a 0xc240bd81489827 0x159c08a84e901ae) (w 0xabc5dd884100f2 0xd9c342864f11ba 0xabe316887506d2 0xc24079851d0291))) (q (q (w 0x153c59c82af02da 0x21c403c85250aaa 0x1a145dd884118ee 0xc240bd8c7c855f) (w 0x1a145dd884110ae 0x2502609cb791826 0x32544844c4d992a 0x20a415e887a98fb)) (q (w 0x31345818adb06c2 0x193c420827f0cf6 0x223434282af1776 0x21c423e8c130dd2) (w 0xd9c42b8b7918ee 0x91c436807906d2 0x55e3708156855f 0x1fe4571487b8cfe)))))) (q (q (q (q (q (w 0x1b845784ae39102 0x91c63e886c95e3 0x304e172834496f3 0x2de41b0828d15b5) (w 0x21b423e80791606 0xb842734adb848e 0x15a459c84e90a4a 0xf24220844f0ad6)) (q (w 0x32541d2807b12e2 0x11f4316887500f2 0xabc0b9824710da 0x20a456d862d10ea) (w 0x147c63f4079991a 0xb8633b86830be6 0x78c57181bd07a5 0x95c0cd820f07a7))) (q (q (w 0xd2c14b831d0646 0x1a143448cd3068a 0x21b4170888905de 0xcfc15f8173048e) (w 0x31dc4388bbb0d06 0xa04157862d10ea 0xf4a170c0791082 0xc8c12b819b033a)) (q (w 0xd141a58297063a 0xbbc342868919a6 0x21f21e9c6830502 0x165c59c85d10aaa) (w 0x26ec63f85e70bf2 0xf4c44486730a3e 0xda41b182e110f2 0xafc0b9824710da)))) (q (q (q (w 0x21c45dd8683067e 0xabc316887518ee 0x1e641480791082 0x91e08d89990ad5) (w 0x15a2157c51f0939 0xe0c1e042e18a4a 0x169a1e9c39d089e 0x186c31c462d8336)) (q (w 0x25c6279849090fb 0x168a214c3830851 0x195c33485a9197a 0x2b6e23283ca9333) (w 0x1ad2571c6ed12ad 0x19c434885f30dc2 0x2ce611d860e9607 0xa9a5bcc4e90d79))) (q (q (w 0x151c5df4bbb8cf2 0x89611281b4977f 0xd12626c3170551 0x114c4f04c7785de) (w 0xae24f0c6e707be 0x7c3de4c7d91ee 0x31fe44d801b002a 0xc4c56bc33915ad)) (q (w 0x9d4135820b13c6 0x12fc1d68c38991b 0x26b261cc681097a 0x300415c831f0176) (w 0xa2c15149ad856a 0x9844a74c958356 0x18541328638929f 0x12ca65ec6bb138a))))) (q (q (q (q (w 0x1841d74cd388de 0x10d61e083cb086a 0xf7267ac67d0b8d 0x2ea267bc3fd09a6) (w 0x19f42e74ba98d02 0xcac4ad4cf98c22 0x1140da4cfb8652 0x2ac62288ab099fb)) (q (w 0x221a67fc1831681 0x1aea443c6eb0306 0x2fb2680c3110dde 0x1c125f6c20b138a) (w 0x282a681c0dd01ca 0x3245264d0589e6 0x113422c801a949b 0x40c47b82b69a0f))) (q (q (w 0x8a4169820a9a13 0x33da685c6b90d6a 0xa64354802f0e0a 0xa62686c2970d56) (w 0x19dc21447ff8ffe 0x19fc2418a048853 0x24d62878934940b 0x1e32661ccc30e75)) (q (w 0x85c3574d0f89b6 0x12ca688c2f3052e 0x344e08382b900b6 0x339a68ac4170735) (w 0x242268bc18b031e 0x5c42b449098992 0x12c268dc52d1a33 0x347e36f8d1d8a4a)))) (q (q (q (w 0x11bc690cb790921 0x24c649884b09a47 0x34960c7818d133d 0x349e0c7818d0571) (w 0x5400d801f0f41 0x34ae0c189529a53 0x1fb2696c1030571 0x31cc19287f5057a)) (q (w 0x11f42648cba9a5f 0x31cc18e8aee9a63 0x34b44028d2f1042 0x28ba696c18f031a) (w 0x2012697c6110cfa 0xc744108aef0206 0x2bbe0c7818d0572 0xd5c54982791839))) (q (q (w 0x19d440b81890616 0x2bbc6394c1d9a5a 0x34ce18e8c7295df 0x62460e8afb06ad) (w 0x34cc1858d2d102e 0x307669287f495f7 0x2a72577caef15f6 0x40c6934a9d8356)) (q (w 0x2e3e2c28b8e95f7 0x2082693c17b06a9 0x1bbc5774d2d9a4a 0x1fd43708d2c9a6b) (w 0x1b2a577caef1a6a 0x23f2696c6850a5a 0x19f436c4d3589e6 0x199460f85c29a6f))))))) (q (q (q (q (q (q (w 0x1b6c5368c1f8c0a 0x155c33f8191031a 0x132c25e4d398dce 0x20442ab83a31a77) (w 0x34e657d88051a72 0x7242d285f713c5 0x1fb433186530356 0x194c33181d90b92)) (q (w 0x62430886df0db6 0x19fc577881d067e 0x202457d88050aae 0x3e4639831d1a72) (w 0x20840c7818d0572 0x307c36c4d3d9a4a 0x19fc0c8818d0db6 0x195c33489c6983f))) (q (q (w 0x174426287ed101a 0x189c2e185bf0722 0x170e0c8818d0c0a 0x1fb40d583b30b51) (w 0x19940ec84bf098a 0x170c36f86530cc6 0xcfc577881d183e 0x2bec40285570cfe)) (q (w 0x31cc18e8d391012 0x63c0c682b901f2 0x20420eccd251042 0x300a0ecc1d91a7a) (w 0xc7469345c38392 0x20260ec87f518e6 0x20224e3c0e90f41 0x62413c85c3140e)))) (q (q (q (w 0xaf41d18681102e 0x20263f681d90fea 0x20264048afb1009 0xaf433c82fb1929) (w 0x2a7c54c87a085f7 0x7ac02f867910de 0x62417d894f03c6 0x7643fa82bd102e)) (q (w 0xdc4e347a18356 0x7ac0f1805f0f42 0xaf40d582fb129e 0x7643fa88170312) (w 0x11c41bc47a18fda 0xe643b587610e7a 0x16fc2e085e9083e 0x1a143278b1d0b36))) (q (q (w 0x24002818f031a 0x20543fc81910316 0x174457d8aef103a 0x202440887a1101a) (w 0x3e42ab8c1e8ec3 0x63463982b9063a 0x204457d8805031e 0x1d8441086e91012)) (q (w 0x29da0ecc1d90fea 0x2eac5648a070662 0x16642f483788ec3 0x6440c580050b36) (w 0x76468b87f0800b 0x19dc1c184a48f43 0x202630b8c788ff3 0x20560e583a70b99))))) (q (q (q (q (w 0x21be0ec8a250fe1 0x7643f8818b12a1 0x29de1318a62938f 0x275a54cc3f509fd) (w 0x13342be4ac98a5a 0x19144db4aef88ca 0xd2a58ecb97082e 0x3e45194bab82e6)) (q (w 0x292606b8a489467 0x34a2601c391078d 0x10bc3124c1f902e 0x2002639c6390c82) (w 0x1fc428f8a25944a 0x100460f4c7983b2 0x99431c86410c36 0x16942d18045036a))) (q (q (w 0x198c3498319138a 0x6242f9813112ae 0x62633881d9102e 0x62c0c782e5052d) (w 0x62240bc1d90fe2 0xdcc2ce418998f2 0x200423e8673094a 0x62c4e380d701c6)) (q (w 0x1fc457d88050322 0x205c35d85e703b2 0x62663c8189101a 0x6462fc845f0c81) (w 0x2ae240bc3111525 0x2ae623e8673098e 0x25da0c4c1891039 0x95c31c4c1f8622)))) (q (q (q (w 0x6263d0818898f3 0x1fd413c8d3306b5 0x1fd43f6817b0312 0x62c14b82e50312) (w 0x6260c781d90fe2 0x2bec40284c91449 0x1d7a3f6c1d90fe2 0x107c1cc87698ed2)) (q (w 0x17445568aaf000a 0x1657d8009031a 0x2042004c6731491 0x32ec5d4880d000a) (w 0x2014400847d0fda 0x21bc377881d15f6 0x63c0c682b901f2 0x30744e380d70312))) (q (q (w 0x63c004829a800b 0x7643f887ed0316 0x2014437880108fa 0x1ba43fa400995f6) (w 0x624004881d0f42 0x1e12002c0051042 0xda43c4400986d2 0x62e1b485828313)) (q (w 0x10a20c6c6e11a5d 0x1bbc60f418f8992 0xda6373888483b3 0x2aba214c67b175d) (w 0x174455645838ba2 0x1e262e88b928f0b 0x33c23d0c6711689 0x13241e947ed8dc2)))))) (q (q (q (q (q (w 0x1fc62eb8cf687a7 0x2d9a3fac67f17c5 0x13dc47048018ba2 0xfae1f589e0900b) (w 0x245a406c6791539 0x1b943fd4811970e 0x207633d8c448ff7 0x2f023b0c6e90ec1)) (q (w 0x19d460248218dd2 0x1b4e0bc86d290df 0x173a442c6ed1865 0x2d6a2e5c5cb0cba) (w 0xfd45d945cf89ee 0x245e27b8bcc91c3 0x1f8a4e3c67f15e1 0xf724f0c7e10ba2))) (q (q (w 0x33ba512c4eb09e2 0x19942d04a498a32 0x147c35c86bb16fa 0x301a2d0c0f3062e) (w 0x18fc30d8a9d803e 0x10240db81db0772 0x1294152820b008a 0x1a4c0c982270942)) (q (w 0x179433286670d2a 0xc5c4b68b7d0d76 0x2abe339851f01e6 0x2ffa578c19f0535) (w 0x1b8c4d44afb800a 0x11ae373846a968b 0x2d6e2fd82750c81 0x2d9e349850d12d9)))) (q (q (q (w 0x1aea5c9c7830f69 0x3f42594baf8812 0x11942bc4bb388ee 0xb1c16482b49783) (w 0x8cc4e085be979b 0x40c08b49c1846a 0x1a443728d3697c7 0x2e8e45f8ba297ff)) (q (w 0xc562fd83150d75 0x301623284cd0ae5 0x46c08c80bb0ecd 0x3f42584c07800a) (w 0x144c0c3857c983b 0x307e3798465099a 0x30ce39e87990a6d 0x3092622c88d11a2))) (q (q (w 0xecc25040f581ea 0x131207ac0f5094a 0x1242612c67f0906 0x1c1457d83dd09de) (w 0xa2415c4c95800a 0x27dc2484cef820a 0xc45eb4cf189ee 0x1424984910d56)) (q (w 0x33de30f86de97af 0x166c2cb82170be1 0x7c0104d178c92 0x34963f3801b002a) (w 0x15e2693c5190d79 0x29b2694c45f0a2e 0x13643be4a6d866e 0x34be17886aa89b3))))) (q (q (q (q (w 0x2982699c16f18bd 0x18425e4a618676 0xe8c5334d3780ba 0x14c43654a678d02) (w 0x23cc3664d398d16 0x34fe3b8839a9a7b 0x14298853312b5 0x350e14186be9a83)) (q (w 0x351632a86690949 0xfd62b483f50acd 0x27ca383c5d10e0d 0x1453949f3800a) (w 0x21ce002887294e7 0x3237bc0050ded 0x1437d400d800a 0x26ae00289aa8df7))) (q (q (w 0x1bf2382c0050e09 0x1438146fd800a 0x1cfe002873e8e07 0x1cea3a0c0050e81) (w 0x14380473b800a 0x1cde00287368e03 0x2da20fbc00503ed 0x145f44b69800a)) (q (w 0x256e002895a97d3 0x2e2257bc00515ed 0x145bb4b89800a 0x1c66002871896ef) (w 0x2d223b3c0050ecd 0x145924b49800a 0x2b460028ad0964b 0x2b62624c0051891)))) (q (q (q (w 0x144d64ad9800a 0x33ee0028cfa935b 0x34323ffc0050ffd 0x146814d0d800a) (w 0x160028cc29a07 0x330e12b84410c81 0x7126a3c0eb0f51 0x1e4a6a4c7030e66)) (q (w 0x353654c8d4b8ee6 0x353e4518c891149 0x68a6a8c7030e7d 0x96c4ad4d538e4e) (w 0x189431d4d558efe 0x89c10e863a9aaf 0x1d437b8708843b 0x5400d87cc9ab3))) (q (q (w 0x18da6adc8b5003e 0xf726aec5f908b6 0xcac4e14d5f8e0a 0x17cc3204d618382) (w 0x5440a74d6388ca 0x101c5d7414d829a 0x1a1c2f4895a82a3 0x2ebe35586af0d12)) (q (w 0x35961158229029d 0x172c4fdc19513f5 0x1ce43c784f89acf 0xa6401785ac9ad3) (w 0x8841ad4d6b852e 0x8ec4e142218452 0x13bc67d895b1276 0x35b617982eb09ee)))))))) (q (q (q (q (q (q (q (w 0x35be29585270eed 0xada11ac2350c19 0x35ce1408d718206 0x336a6bac2791071) (w 0x336e2f185df0cee 0x35c4a84d77917e 0x35ee1c885ca9af3 0x35f63bb876d0735)) (q (w 0xaea6bfc0e3022d 0x19f436b4d818d92 0x36160818c7c9b07 0x6f434088a90a5a) (w 0x178c2f085cb0b8e 0x34fe3828d3e9b0f 0x28da6c4c8d9119d 0x6f41c88d8b8206))) (q (q (w 0x22a46c6c5c90b8e 0x363e2f085e3195a 0x33f62d28cfd0b45 0x193a6c8c4770c9d) (w 0x19f45c84d938012 0x3656274856a9723 0x11bc337867b1135 0x365e2f185e508da)) (q (w 0x366603480651391 0x10e02180cb06d9 0x366e2968103014d 0x25f26cec5130af1) (w 0x367e6ba886704ae 0x234c33e89550dbd 0x178412b85e51b3e 0x219c0b98d7510ce)))) (q (q (q (w 0x16926cfc8b51aea 0x82410288bf127e 0xad249fc5e30bbe 0x3a43ae4da19442) (w 0xd0c17282a101de 0x179433e86df063a 0x35d443382570bc2 0x20e40e881d70396)) (q (w 0x32c077836c9b47 0xa8c32881670b8e 0x9fc0b680f90542 0x267c1a482bb05ca) (w 0x234c19e83251926 0x72c0eb81d11b46 0x81440d85e1037a 0x20e412b85e30412))) (q (q (w 0x31d2102cd7510ce 0x2bce081881b95e6 0xe4446988a9064a 0x17242e5867d0d02) (w 0x219c2f185e1040a 0x194469342059aea 0xbbc0de88cf0b92 0x17941a189c305ca)) (q (w 0x95c2f185df0bc2 0x1b7a6d1cd7510ce 0xc7419288d30cfa 0x21426d2c5e10bca) (w 0x36946cf82051b46 0x25a2102cd7510ce 0x25a633e88d3064a 0x367e39682150e6d))))) (q (q (q (q (w 0x234a6d1c5e10b95 0x368c0de8cf51432 0x35d443385e30bc2 0x363a6d1c2050a4a) (w 0x17222e2cda30b8a 0xe8c45485c512d2 0x8142928da30722 0x35d443385e30bc2)) (q (w 0x9ec0b787e6840b 0xc944b4c3490b8b 0x368e6ba886704ae 0x35c15281db0551) (w 0xb941a08103022a 0x219a6d2cd7510ce 0x17161a58d750b8a 0x22a433082571b4a))) (q (q (w 0x219c6d188d30cfe 0x95c4b486511aea 0x36226d3cd7510ce 0x177c2f282e505de) (w 0x14dc2b08bae9b13 0x193c1c984db0f16 0x1bf423b84b30962 0x160444182b90386)) (q (w 0x1cdc3cc81f70e76 0xacc4d64baf8baa 0x6740cf8baf020e 0xd2c14b8299063e) (w 0x95c44185d50686 0x81446382811802 0x1bf24d6cd7510ce 0x23f4248803101ba)))) (q (q (q (w 0x1af423784e91a26 0x362439d88cf1136 0xb9417682ef05ce 0x177c2ea85e5135a) (w 0x231c1408c011106 0x2ebe6ba8867040a 0x36244678d231135 0xdcc14b82e505de)) (q (w 0x22fc2d285a30336 0x369c4288281175e 0x368c469867f1152 0x178c2ef85e50ca2) (w 0x26ca5d7cd7510ce 0x9ec4724d238336 0x2a2427480d7029e 0x226c467831b1416))) (q (q (w 0x169c33b867106e6 0xd2c0b68d230b4a 0x178c2ef820903fe 0xa446ba886704ae) (w 0x826071849683ff 0x168c35e837309d2 0x3624467889b0ce2 0x17940ff82e505de)) (q (w 0x35d443385e30bbe 0x3624071889a83ff 0x26aa18dcd7510ce 0x5cc08a8b6b0f12) (w 0xdd418d849311cb 0x174444185d506ee 0x226c10288c70b02 0x22d435e84e91b12)))))) (q (q (q (q (q (w 0x177c17788cf1a4e 0x35d443385e505ca 0x166c14a84968637 0x179435e84e90636) (w 0x22fc2c085d10bbe 0x233c1728205118e 0x219c6c4889b05de 0x239445a431b9aea)) (q (w 0x219c44185d50996 0x231c2c085d11aea 0x5cc5b548e5840a 0x8144638d7510ce) (w 0x11c44418b3c9a47 0x348c37688b49a4f 0x13a41fe86bb1a4e 0x165c14a8495092e))) (q (q (w 0x16042e885df0b36 0xbb41728205118e 0x362444d82ef119e 0x1aea691cd7510ce) (w 0x349e2ef85190dda 0x2bb41c88a730b79 0x1f9c46983c102ea 0x1aec13d86e10c6a)) (q (w 0x35d443388830bbe 0x81446385810ba2 0x26e231ac37506e6 0x9ec31b87e70882) (w 0x35d443385df0bc2 0x18d631a84e90d62 0x124c275832312b5 0x5cc472834916d6)))) (q (q (q (w 0x349c45a863501c6 0xc6c691837706ea 0xb9c6c488cf1136 0x175417282ed05de) (w 0x35d443382571106 0x7fc45f85810ba2 0x234a18dc205118e 0x17842f2832518aa)) (q (w 0xc6c1a18635863a 0x35d44338baf04ae 0x35d419288668637 0x1bf40728af08d63) (w 0xa04600873b11cb 0x179468f8789020a 0x219c44185d50bc2 0x11bc10288c71aea))) (q (q (w 0x1cec08288e49373 0xa0460082b71a26 0xb9c6c4889b08de 0x220c2ea834305da) (w 0x219c10288c704ae 0x26e444d48e59aea 0x219c17682e71b12 0xc7435888d31aea)) (q (w 0x7fc45f88a911ca 0x1ac44d6831b175e 0x22fc18d88a911ca 0x95c2e241ff83fe) (w 0x24fa18dcd7510ce 0x35022e2c8bf0cf2 0xc944a1893b0c12 0x219c44185d50d0a))))) (q (q (q (q (w 0x1ac610288c71aea 0x23962c184ad0575 0xe4c27984ef0a6d 0xa2415884b317ae) (w 0x219c44185d50c9e 0x231c0e181c11aea 0xddc0d042b1840a 0x1a8435187070b32)) (q (w 0x1cdc39487990562 0x175447281c10e76 0x81446385d10b02 0x35d443382e905e2) (w 0x2a0c45a42b19a12 0xd0436f85250a96 0x17842f282b1063a 0x1ac44698d7510ce))) (q (q (w 0x226c17882e90b9e 0x19d433d8d97119e 0x21446ba88670cb2 0xac610288c70ba2) (w 0x219c12b8da512d1 0xbc0d046b19aea 0x1cec62781148e0f 0x40c15b831f0682)) (q (w 0x22d2472c5d5042a 0x1b7c292854b0ad2 0xc74192834111a6 0x35c249fc5e10bca) (w 0xc6c15886b104fe 0x7fc42888a90b8a 0x11d425749ad975e 0xf143ba85250722)))) (q (q (q (w 0x234c2208c5d0dbe 0xc7c192893f0e7e 0xfec10d89ad063a 0x23942cd859906e6) (w 0x220c2ea85e10bca 0x1ac413f8c010b02 0x17142e8831b0562 0x7fc4288205118e)) (q (w 0x22a46ba8867175e 0x2a3403d875c840b 0x1ac4146820503c2 0x171418d82b105ca) (w 0x7fc4288baf1152 0x85410d859883c3 0x95c31a896883ff 0x7845d78d7510ce))) (q (q (w 0x8162e88d7683c3 0xac617382ed0e81 0x303218dc4f313e1 0x41c53a46358dfa) (w 0x78441c46b1872e 0x1d760b9834883c3 0x23960d087290e75 0x24fe34384ef0d4d)) (q (w 0x1f024b4c31d12e5 0x133455a49738e82 0x26e634286a8935b 0x177c2f081e10c71) (w 0x2ad619286d094eb 0xa725d7c4ed14e5 0x14b42b24c4f8336 0x31763748a7498ab))))))) (q (q (q (q (q (q (w 0x312268fc31d1ae5 0x1cea691c0df01b2 0x346c3f34d2795a2 0x11041d184691152) (w 0x35c629689e49a37 0x78431d8d1b1b0d 0x317446985df0bc2 0x226c59488a89a37)) (q (w 0x15a427484f30a5a 0x11a43f381710ad6 0x17840f0863b0882 0x35d662e88d30bbe) (w 0x3046bbc0fb0229 0x22fc2c0864f0ef6 0x14b4606889b19b6 0x15a427684f309ea))) (q (q (w 0x11a43f381710ad6 0x110434288830baa 0x177c2f081e10c76 0x234c6ba88510502) (w 0x22d468d88c718ba 0x219c37788cf0de6 0x3176382878690cf 0x346e2cd8b130b2d)) (q (w 0xa5a6bac0d91abd 0x181c3654d878506 0x219c53a4d898a5e 0x1514263857490cf) (w 0x365e3c4870294eb 0x68253ac51314e9 0x13bc5f54da38e56 0x369e38087b29b4b)))) (q (q (q (w 0x1b7c428831d18ed 0x17842f2867f1652 0x165c06c8b128bcb 0x1c41bc87050b36) (w 0x40c08c8115004a 0x1cac3b185e51152 0x2dac3ba83dd0eee 0x81466d88bf0b02)) (q (w 0x13cc27a85251136 0x15ac2b484e909da 0x17960b988830baa 0x1794463867d1b1d) (w 0x11a445a86f50fce 0x178431d844108ca 0x1a7419f81e10bbe 0x177c2f0863910ce))) (q (q (w 0x1e242e245e583c2 0x38c070885116ee 0x2bfa589c8830baa 0x13c45894aff8ce6) (w 0x46c06b8aff1136 0x231c27488cf0232 0x2c4e2f085e3195a 0x35de5bb8d770df9)) (q (w 0x134c44185d5181a 0x2dc445f4d8f8a5e 0xfe41fe889b19b6 0x1cc0388d8f09e2) (w 0x22a465688c71626 0x1f9c269852f0a5a 0x1104234856b0ad2 0x178c2ef85e10c76))))) (q (q (q (q (w 0x5cc37088d303c2 0x22fe46786ed116a 0x26ac68189b50929 0x226c42884f1144a) (w 0x231c2e882050b8a 0x32b43f3807300e2 0x178c2ea84691626 0x17840f0863b1106)) (q (w 0x14bc29688a90bbe 0x11042b5856909a6 0x22d40b988bf0c76 0x178437086ed11a6) (w 0x18e446781e10bbe 0x178443385e51072 0x2a220f0c1e10bbe 0xc845dc420581c6))) (q (q (w 0x175611d87408b8b 0x327a2efc4cb14a9 0x40c46f45e1899a 0x1a1c26986a68bc7) (w 0x3f408087048bcb 0x1a2417586a88fcf 0x21461b989369073 0x15d2433c17318ed)) (q (w 0x13451b4883899a 0x1d244dc103009e 0x482454cd6f0e16 0x1cdc3964121859a) (w 0xc8439f42cd838a 0x11bc67848b5864e 0x1bc428c8cbe917f 0x233e0788a42918f)))) (q (q (q (w 0xa5a469c1bd0575 0x290e6b58a37841e 0x305252ac52712b5 0x70c3584b1389ea) (w 0x8dc11f85be8d63 0xc740de89c2982b 0x327e0dd81e498ef 0x254266dc0e50df9)) (q (w 0xe5c2594d8f8336 0x2a2a6d4c7e70e0a 0x1242545c6ed062e 0x303a5c6c375171a) (w 0x193a607c6ed0a32 0x107c4974dab89ae 0x36be29984af1b5b 0x2f044bb85491655))) (q (q (w 0x5f4376831716ce 0x25c1d74b2b83c2 0xebe1e280b5086e 0x12ba21bc3d509f9) (w 0x1c4403a44fd9a2a 0x11ae2a5846a9b63 0x36ce27786870d55 0x297a6dac8e10ad5)) (q (w 0x30ea52fc3170a32 0x78423286110dce 0xcfc0be8a5e9877 0x36de2f586a894bf) (w 0x36e61ee83750921 0xddc0b7889b0df1 0x23bc5f18c7107f2 0x107403c8493092a)))))) (q (q (q (q (q (w 0x40c46f846f18ea 0x36ee1918ad88df3 0xa1c41d8bd71a5e 0x136c418864f14be) (w 0x1bf41ee8d6f09a6 0x16041cb8da9171a 0x31d420e80790b12 0x35c08188df08de)) (q (w 0x20dc37c80db01c2 0x36f603c8d3e94bf 0x237c2378c75083a 0x1be406d80e10206) (w 0x30ea37cca5f106e 0x20c43e8883d0cfa 0xaec0b9816f064a 0x1be444d805b0232))) (q (q (w 0x31d43f78a5f106a 0x289237cc46f0206 0x158429581150fce 0xcb252fc46f0926) (w 0x4840634c3b8ea6 0x1c843828ae90512 0xfe41bb889b07ba 0x124c24a8be318e2)) (q (w 0x237c2378c75083a 0x278c50d4dbf8206 0x2ab40e0873f041a 0xd6c36d82490c0a) (w 0x9fc14383370dd6 0x20c4327883d030e 0x1c0c29384db0a62 0x36a41cb8b8d07ba)))) (q (q (q (w 0x1fbc41b88290b02 0x14942378c75083a 0x286e0f0810311be 0x61c37885191781) (w 0x2ffe19b8bfe9b83 0x12a46e08831148a 0x19f45e74dc38a4a 0x33ec0ff8db69b8b)) (q (w 0x371441e4dc78a62 0x191c32582bb1b8e 0x1fbc69f8d1300b6 0x14942378c75083a) (w 0x286c41a8dc31076 0x20dc6df80e101b6 0x173c08188df1052 0x286c41a8dc31076))) (q (q (w 0x36fc07080db0612 0x20dc413810311be 0x1b2a37cc6f91052 0x292250dc6bd0d06) (w 0x292646188b90dda 0x193a6e1c6890d51 0xc943664dc58b72 0x372e1fc8afa9b93)) (q (w 0x26d26e6c02915f5 0x12cc08b841d0052 0x3746014811a9b9f 0x12542498a5f0ac2) (w 0x40c6e74a5f88de 0x20a437c85e318e2 0x124c24a83f9106e 0x31c46e74dd388de))))) (q (q (q (q (w 0x124c24a83f911be 0x37560818dcf88de 0x47441d85191655 0x2e965d2856a9baf) (w 0x20f42c2867d185d 0x1241cb8531106a 0x20dc4148afb136a 0x376620e83911066)) (q (w 0x34f46edc5bb0575 0x1e6429b83251bbb 0x377e20e86fb1a7e 0x30bc192867d1079) (w 0x16c41a82bb0b0a 0xf3c6ef8049072e 0x237c41988291bb2 0x209c23784b30722))) (q (q (w 0x374c06d80e10df2 0x265429b4de18206 0xf743ce870500b6 0x107441b88290ee6) (w 0x1e7626988270966 0x1e7427b8b2b1075 0x20c46f0849109d2 0x237c6e980db01c2)) (q (w 0x2e923cec46f0206 0x1c144cac3dd144a 0x5cc2938119009e 0x20dc41488270f3a) (w 0x10746e980db01c2 0x40c46f846f0966 0x36c0708dd88f3b 0x40c46f846f0966)))) (q (q (q (w 0x1ea2595cdd30df2 0x9fc15481230366 0xf7438280491a26 0x124427484d309ca) (w 0x38441b88291656 0x11bc259841d01b6 0x35c184810311be 0x1be441986791ba6)) (q (w 0x14da272c8310f3a 0x20a437d87991bae 0x20ea595c831083a 0x19f454a883d023a) (w 0x20d42c28c2f0cb6 0x2a561c88049072e 0x2caa5d2c64719e1 0x38424783fb152a))) (q (q (w 0x237c23784b301b6 0x20c437c88330206 0x13941e78dd30f3a 0x6cc2338092952b) (w 0x1bc45bf8d650af2 0x13dc0a7883b118e 0xfc454a849109d2 0x11bc418818709ca)) (q (w 0x149406b86f91066 0x1e74184810311be 0x158424844e59ba6 0x1bf4027811906f6) (w 0x1d8e2378d6f0ec6 0x1d3c17a81ed0659 0x344c37d87030ea6 0x1abc323868911e6)))))))))) (q (q (q (w 0xfec3f6883b117e 0x14b43b184f10922 0x1e7419f84e5148a 0x36c08188df0966) (w 0x20dc4198dd301c2 0x12a414886f91052 0x1a9414e44e588de 0xbdc0fb874c8df3)) (q (w 0x2f3c1868ac48ec7 0x1a1445f83dc8f3b 0x15aa463c5310a66 0x67414e4a9582e6) (w 0x20a46df4b2b85da 0x139441280e3106e 0x38c41b88291baa 0x36da272c4e5104a))) (w 0x1b8c5634b7f85e2 0x35963738bc0979f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,218259904036963),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(26,7674638256168252850309),(29,118761216065669),(33,7342691439533838475398),(40,151043193563002863555249766407),(60,67),(63,936845490254913669),(80,67102983767830900373586054),(83,69825297129494),(94,155035032051733),(97,155037179535383),(105,8302034753247350726816),(122,604181237950603219490953248902),(142,69827377856604),(144,155037179830299),(148,1126021967399051411),(152,1153060609606852828),(153,4564057206446336809721012212007047),(166,1004423675800354956),(168,1153060606586691772),(171,140204713099439),(196,224307217989731),(197,216060880781411),(198,140204712976574),(199,125908847091925),(200,1153060607928934576),(208,1315079681447600132),(209,1315106069726666756),(215,101167217877125),(218,810742502202318980),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(226,1324114368627269638),(230,95668787273862),(231,126455515504774),(236,16980222145),(240,235),(251,1806001728584532012),(255,468429893160902701),(258,46733808074805),(259,73752887558569537844977832),(260,50583239688245),(270,130855843766437),(272,9445800424966601416864),(274,810740302977540228),(282,1648378493358686257),(284,3355828239),(286,990910679573176468),(291,7969876198701979140116),(296,633901771793477300343650123924),(336,846777897163456660),(341,9335178535360133865692),(343,9335151498367663227076),(344,15089914069593136472110),(358,32040297616812779986280454),(368,122602056712224),(369,1126004373065261234),(381,1031430430090764457),(393,1053946228801650850),(394,1153060607593193645),(397,563003285440045109),(408,9408893426020367302818),(410,69825297276990),(432,80273342496835),(436,1148541614803321039),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(444,1459212463857246212),(445,1459221259950268420),(455,1026937276964839556),(460,1468220762757849094),(461,1468229558850871302),(471,569517103277352646072343863432),(489,125908511531215),(492,140203236540631),(494,15053020595190753755202),(496,923326993851793540),(498,53332488609824),(499,932334193106534532),(501,1148556458747240655),(502,986377388634980484),(503,119860593524899),(506,53332622811168),(528,38387453479846891496267846),(532,990910129817288885),(537,628941247698974383220416757902),(538,8818579613909079687364),(539,12839492374438441771084),(565,1148541614802862225),(573,14351972260597132320786),(588,15101255815),(589,118761685901447),(591,990910679573102740),(595,9261364524272049627284),(604,55531511914501),(606,999917878962077846),(609,140202229817479),(620,14757823148216879308818),(625,1031430429688012948),(626,92365956767829),(638,98531217857769513719308294),(668,1765480330611507246),(685,125909249728676),(705,56631627399206),(707,130300517253180),(720,9445872510600803426485),(723,129757741613220),(726,30225580658762184805892100),(737,1108012515215138985),(738,69826370871355),(741,130857387475110),(743,563007134804648013),(746,15089936610131060293671),(751,1013430876867526816),(752,8302034753247149031569),(753,6308946005),(754,68726725271643),(758,1639378441399468076),(759,1639370194458083372),(760,1639378441399271468),(769,1135037413527748780),(774,1648378493358686254),(775,1648386740299874350),(786,1144045712428351662),(789,563017030878896181),(790,129757741613093),(792,1153045214162182304),(794,2576128492272046993798198600974340),(839,14905536733288342437946),(856,57181517570055),(861,1153060608667254972),(863,46733271146546),(873,62871226962398830050476096),(877,1153061708313116862),(878,125355601207437),(891,1751936540138848260),(892,4612176961917619044372),(893,1769950938648330244),(894,1787965337157812228),(895,9445602263833815408807),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,1315079681447600149),(901,3252489),(902,3285257),(903,3318025),(904,3350793),(905,3285261),(907,3350799),(908,25389877416323669033009156),(909,3318037),(911,3318043),(912,3350811),(913,3318049),(914,3350817),(916,3252517),(919,3252519),(920,3285287),(922,3350823),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(931,3285297),(936,3350845),(941,3350847),(942,53330676531248),(944,77077654945955001257967776),(945,37480611406061045989883948),(946,3318085),(947,3099395315889445421062),(948,2679109),(950,3252551),(951,3318087),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,14942268070955837972498),(957,14647120165776485146642),(958,14757800630218742456338),(959,32039854998555396720312336),(961,3318097),(962,60480052568102),(963,15052948535398095282194),(964,56631627014151),(965,14757962780698666025018),(966,15053110685878018850874),(970,3318109),(974,77380661402821426129911970),(975,3318111),(976,1153060608197230779),(978,3252585),(979,80273342496875),(980,92368775725188),(983,1026900988382969956),(990,954843394345042004),(993,864771401797632064),(994,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(999,9445872477612233072813),(1003,1153051260939149481),(1004,810728206269186100),(1011,1842020080779714564),(1014,140204712960181),(1016,15053034108739421585474),(1018,1148544913472413846),(1020,1031445275242807444),(1021,631425893227580086235621040293),(1023,2150098844208105591415719610859524),(1024,59380540940324),(1026,68726255427661),(1028,140754602811568),(1030,8707894630472018731177),(1032,66498004196050638557839424),(1034,1108012517094137991),(1035,1153060609606852801),(1037,47833453936662),(1038,70730019589193056174588066),(1040,77078356106882335416688802),(1045,1031448024222597253),(1052,68726724976693),(1057,9408893443614701092999),(1064,108307734503444),(1068,4026966036),(1075,563003284097843253),(1079,633901773896631307477961785506),(1081,17282012711237326575327518455906025508),(1083,1153061708178972848),(1085,140204712845487),(1086,1153051260871901359),(1087,9445746397716005191887),(1089,8302034753247149424800),(1090,76472970819351034742751408),(1091,9408852905718483189922),(1093,1153060608667197628),(1095,9002979499002228670612),(1101,5838544903),(1108,17614238573116593933007782423428120580),(1114,14905541226988472623148),(1119,563017029469773901),(1123,1010197460063806521014512951362),(1127,1031445275444158597),(1129,11207688214),(1131,463924093772251215),(1132,1139548160517644476),(1133,846777897163497605),(1134,69827377741886),(1135,51682885672982),(1136,468429892288651341),(1137,1747442840008957956),(1138,32038674276312695781498884),(1139,1103494072113733764),(1140,5704745013),(1141,9408812373322977894598),(1142,130857387319462),(1143,5838733332),(1144,1153061708313116883),(1145,8254898198),(1146,1013432525396541492),(1147,51682885394454),(1148,4161183766),(1149,9445881522748330311893),(1150,50583374045204),(1151,9408839395470833500310),(1152,73751411787513494880026761),(1153,846776246486589580),(1154,123709488226454),(1155,9002984002601855647877),(1156,118211795656837),(1157,1067452076055625780),(1158,1067469668241670228),(1159,1134995625105686592),(1160,1053948428495978658),(1161,495453140528439366),(1162,9408979022452780179644),(1163,68725181653069),(1164,12950091770787864870978),(1165,977398230013444160),(1166,1148557009576755388),(1167,1148557007965921461),(1168,1148541614803321025),(1169,1148547662855405744),(1170,73752924434039987816964244),(1171,8449437547608159887508),(1172,1139544861513105604),(1173,1108012517094514854),(1174,1040450275608510614),(1175,69827377872990),(1176,572017632124526614),(1177,9445602264933595545769),(1178,9003024536647971258573),(1179,47834460618772),(1180,1153051260939018415),(1181,69827377872958),(1182,9445881522748867313852),(1183,68726725238869),(1184,122060287959175),(1185,69827176415297),(1186,69827377741889),(1187,9408893446911222489250),(1188,9408979022453115945148),(1189,1026943867390058592),(1190,9113790554088039424148),(1191,8633945523490613698722),(1192,3557064724),(1193,9445602263833614033056),(1194,105007722922016),(1195,1153060608197492924),(1196,139104663273524),(1197,262470492037476332793191841836),(1198,9408915966558156980386),(1199,9408979019702189138082),(1200,1098981675520925843),(1201,9002970478057333629075),(1202,968383332164452484),(1203,6936804533563641110676),(1204,1153061708313141311),(1205,77380661308244735987212496),(1206,1153060609606779061),(1207,1139529467276443796),(1208,563003285440184388),(1209,1652879341253935148),(1210,1153060607593390268),(1211,140754468577468),(1212,118761551667347),(1213,69219120699700039325655188),(1214,69823350833184),(1215,69825498669118),(1216,1153060608801546448),(1217,9335052421375286984858),(1218,77380587521269540660576461),(1219,46733808001044),(1220,9445881507353825247392),(1221,1153060609606820021),(1222,1144045712428294318),(1223,131400163115070),(1224,1153060606787821737),(1225,869295894495019144),(1226,8275485590897981956027835883208736),(1227,118761551667348),(1228,8449559153044570308740),(1229,69827377725500),(1230,122604070322241),(1231,69823350849574),(1232,74357940935341590908985522),(1233,45633759518740),(1234,13540387581146570522690),(1235,274854729019115366590001463342),(1236,9445881522749001547998),(1237,262468981064678267941168398340),(1238,123709353934984),(1239,9335106447525834768546),(1240,130300517498940),(1241,4026966052),(1242,262473514794756239832709087236),(1243,572010484829143110),(1244,69827377856572),(1245,16980336855),(1246,9335151505515361181892),(1247,76473634987712128386293907),(1248,468430989384081446),(1249,4161183782),(1250,1139539361270186146),(1251,77078356106898279945904290),(1252,76774980764684476340158606),(1253,73753182891143736221933650),(1254,67076786634805),(1255,69823350874150),(1256,76473634987712128990462130),(1257,1153027620231151792),(1258,9445881521099734106327),(1259,53332622934081),(1260,9445602264932790042685),(1261,51682885673030),(1262,9445804942310728138925),(1263,140753461969069),(1264,1035953268285317136),(1265,1148555905367113890),(1266,6308945990),(1267,9445786914167316676770),(1268,114905475416096),(1269,414377898519330836),(1270,9445602263833211363488),(1271,77380550686334786272100524),(1272,563000536660975669),(1273,314473646127153998484904353836),(1274,10805764116),(1275,563017029805252677),(1276,81919790981188),(1277,8634116660276118233255),(1278,990895284665188492),(1279,5704687652),(1280,7084360464604760604757),(1281,563009333223923732),(1282,1148538315999994054),(1283,8633945525140149616802),(1284,864795044452089920),(1285,563000536661000252),(1286,1126021967399051474),(1287,140202498285778),(1288,936845489248239752),(1289,46732801359908),(1290,4685968437415044956180),(1291,77078097852481246535712930),(1292,69825297129510),(1293,626471413061253009550160543838),(1294,1139536614974136484),(1295,108307600261140),(1296,69825297104947),(1297,999903581619536019),(1298,123314344747336099095494722),(1299,9408965512754617868478),(1300,108308070047826),(1301,9999482902),(1302,10134659104),(1303,9445881522749001547966),(1304,572010484829167686),(1305,12819030054),(1306,3557081110),(1307,270245118056210477),(1308,1031448573777313925),(1309,29139205685253),(1310,990895282853150867),(1311,7674638263316085088398),(1312,563000534983155732),(1313,247607957346947703477683503110),(1314,1144031964371361887),(1315,1148553160883421371),(1316,9372085499664435806304),(1317,990912327162527892),(1318,999887088206897294),(1319,81919790981202),(1320,311992929939422362203222278210),(1321,113260906021007),(1322,17614238573116594006839822205619388460),(1323,9002984003701568995476),(1324,140753461944496),(1325,4058752127208035762198),(1326,9003002018649833898131),(1327,32040113316027771843526676),(1328,9408839390520346411162),(1329,7674638264415596716168),(1330,74357239914028594649227462),(1331,1040455223679320279),(1332,9002857885867424759829),(1333,1053948428361777314),(1334,9445881521099733999809),(1335,9003074083391569952837),(1336,77379886400860857776226449),(1337,314470321470415540720478142508),(1338,1013428127954239648),(1339,7674633757517434462344),(1340,9445746396616225038496),(1341,9445872500154570481824),(1342,77379886400860857776226464),(1343,9445746394417134698656),(1344,9445746394417134690464),(1345,563003286044188704),(1346,4612172464368527310884),(1347,8781505959783715618961),(1348,382843355748802580),(1349,1139548161054613685),(1350,846777897163235461),(1351,1108012517093662791),(1352,1148544913472413864),(1353,1153060609606852796),(1354,53332488618049),(1355,1108012517093875847),(1356,12839492372788973043793),(1357,1022420481855627428),(1358,8634058124478226407589),(1359,1022418282630906004),(1360,140753462108336),(1361,1148548762367180966),(1362,127008761372838),(1363,936845490254913671),(1364,140753327890608),(1365,1031425481885761669),(1366,495453140528439334),(1367,1153060608130326709),(1368,1071978770998018193),(1369,1153047412648550576),(1370,69826371108929),(1371,8449478083853298245780),(1372,1139534415213011092),(1373,134155788370125),(1374,9445881522749001416894),(1375,9335106449725394895010),(1376,1108016365720871110),(1377,1040455223477338247),(1378,77380661402821425928437922),(1379,1153061709319774389),(1380,572010485164728385),(1381,77380587570812985120686244),(1382,633902378211967181993612247202),(1383,8633945523490613641361),(1384,218257487486980),(1385,9334975842585475760268),(1386,7822234720708013883476),(1387,1148555356550946997),(1388,262474420603605160077153058820),(1389,123709555245192),(1390,968371786755506323),(1391,14429888659),(1392,490942942623146004),(1393,1139536614907412668),(1394,792726454291169289),(1395,4160929811),(1396,507923),(1397,53332421550148),(1398,572010485097603104),(1399,1153045214430666912),(1400,454892702778163205),(1401,5839044670),(1402,9445872510600199241915),(1403,37480611392548597437677612),(1404,8191210140627239051399),(1405,30225949706249592599789572),(1406,140204712845505),(1407,1139531666433941652),(1408,8412683654553561759844),(1409,140204712960220),(1410,9003002018649834406069),(1411,77380587633871627382005948),(1412,1148536666665402575),(1413,1139529467276443853),(1414,981897982156210240),(1415,7674638256168252801157),(1416,8523227183),(1417,563003284902903825),(1418,1144034165945630846),(1419,9445881489759759892640),(1420,76775201828339497806086180),(1421,4501446957881608413234),(1422,4685909891720273322016),(1423,563003285440167968),(1424,16912310332),(1425,14314961665113761153068),(1426,38085074315869460290191404),(1427,8389484636),(1428,120960709206197),(1429,454899300049461268),(1430,67076786634811),(1431,68725651243067),(1432,9408965508355497582782),(1433,69827176046639),(1434,6174711875),(1435,69825296998447),(1436,1648386740299874343),(1437,7084396500551491420308),(1438,37480722203628425615786028),(1439,37480722217145821701881905),(1440,1148524020469465248),(1441,110621398422651286210592814),(1442,9408979023553500029150),(1443,127008492937429),(1444,37480722140567033904218156),(1445,1108007568553975958),(1446,1148557009711120606),(1447,58830852235300),(1448,1148557008100319422),(1449,1139542110049312935),(1450,3288719382),(1451,549493036112388155),(1452,563000535318634528),(1453,1153060606787821713),(1454,68725651284027),(1455,140200686092464),(1456,1004420927289540672),(1457,468430992672219143),(1458,468430992873758767),(1459,140754468692149),(1460,262473817100029646078455365636),(1461,3837386691975785865248),(1462,1135029716073300092),(1463,1153061707843240112),(1464,486445941273698372),(1465,184724061036560),(1466,468429892825489444),(1467,20605184100368234123130393486312914948),(1468,9335178535360133562461),(1469,9335106449725327687825),(1470,77380587498732848476881044),(1471,563017030409134125),(1472,8523702366),(1473,69825297129531),(1474,8117382613242311696448),(1475,141295700901952),(1476,3431436709216217350150),(1477,1067410293204492356),(1478,3837377684775725842509),(1479,1108016365720871127),(1480,9408979019154983493822),(1481,2990417),(1482,108864805675144),(1483,572024229395554336),(1484,563017030409003053),(1485,572025876515348512),(1486,108312969494662),(1487,9445804952206936891567),(1488,4021840609817492029444),(1489,1026940575633997924),(1490,562996688169050163),(1491,1148555359436914878),(1492,127008023158934),(1493,53330676514864),(1494,9003002017000365523125),(1495,21104030009139818081447655068085469228),(1496,743153319124181060),(1497,5839044627),(1498,572024229395554366),(1499,58830852235332),(1500,69826370846779),(1501,8449437547608159846548),(1502,8449455563656138211476),(1503,9445881522749001441487),(1504,1153045214564941984),(1505,9002857885867424514099),(1506,127008023109777),(1507,8412683654554367066212),(1508,1148557007965880501),(1509,70730204196258027511496836),(1510,4094124070),(1511,140204712927413),(1512,269902968788186869195566759980),(1513,1837529677708247086),(1514,9334899274795613192337),(1515,1393962650317358500624415881583126218140696582),(1516,8412688191693260423366),(1517,1148553160413692070),(1518,571992890025566240),(1519,140204712566957),(1520,981902380337037398),(1521,5838635016),(1522,15053110669932885622862),(1523,9408947493957323702462),(1524,21103644601263457654040081686669410348),(1525,50583642480708),(1526,626471413061316077540284399778),(1527,38388006931716396070641746),(1528,1819515279198765102),(1529,1153027620231151761),(1530,131400163344478),(1531,1837515932202229766),(1532,1040450275608494216),(1533,1099005318040944804),(1534,73752924488084832814137492),(1535,1148557008704356545),(1536,56629211316271),(1537,118760410251335),(1538,1153045214564942037),(1539,3099395315890183536646),(1540,77380661402821424921804962),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1543,1139534412930908308),(1544,1004420928631717972),(1545,103908211408928),(1546,468430992672546863),(1547,436895898266763281),(1548,1053948428160475298),(1549,1098981675520925859),(1550,51682885648403),(1551,15101239489),(1552,74357461301979076122427542),(1553,1098984424299995299),(1554,9408839397120100843670),(1555,68726725247067),(1556,1040453574210543639),(1557,8412688191692588777604),(1558,269901155104287026273338302525),(1559,9076838540037124849798),(1560,7674638263316085088392),(1561,311992929976338370547801489474),(1562,73752444949314404689027219),(1563,103912238317660),(1564,69823657410009289765077124),(1565,14462814842529937571886),(1566,8117490733720645304465),(1567,1153061709319676109),(1568,936844940499099788),(1569,1153061709118619823),(1570,76771438557433324471173196),(1571,56628204453895),(1572,2150190453584585924434242635448324),(1573,3837386693622905561120),(1574,9335151479123860553876),(1575,90713736257556),(1576,549493036985049138),(1577,5172623587370298549439398805840034),(1578,572010485164728400),(1579,631420755293017883389604470946),(1580,9003002020299101733012),(1581,807170154911494033511581073447),(1582,222855202075917003446466691076),(1583,292766964148076561),(1584,1099004218327867565),(1585,1099008066954502308),(1586,99517077823622),(1587,140204712829121),(1588,77380661348778230601416866),(1589,9445872506202488479932),(1590,563003285842878496),(1591,1153045214564901024),(1592,52232909922324),(1593,9445877009802451091630),(1594,5839142982),(1595,12819161141),(1596,140753462198321),(1597,140751381332143),(1598,51682885287958),(1599,981901280825409620),(1600,9003002018649834406021),(1601,68725986992195),(1602,53330676203540),(1603,1153061707239112879),(1604,127008962683044),(1605,8302025743848535875744),(1606,9408893419422357930129),(1607,1153045214564942039),(1608,120960776315013),(1609,69823350931504),(1610,170158797759864816824706172686144343425028),(1611,1153061706366836926),(1612,9335065929974743187604),(1613,9002984002601856114836),(1614,73752924452054386326446228),(1615,564555066070044689668406050948),(1616,9335065933273747423377),(1617,1108016365720846543),(1618,140203236540623),(1619,1153061709118496990),(1620,53881573187643),(1621,118761148940424),(1622,130857387704535),(1623,1076417492459208774),(1624,1153061707440578750),(1625,130857387614374),(1626,869294245227577508),(1627,1013431976714764496),(1628,1013431976446263501),(1629,1031443076219551892),(1630,633901773380122498155723169954),(1631,1153060608667254977),(1632,140754602811582),(1633,140753326710833),(1634,9445746397716005126337),(1635,9445872513900344877149),(1636,73752924488087031837393044),(1637,9076798002144061571207),(1638,69823350849558),(1639,69823350874134),(1640,68725181521973),(1641,47834460635158),(1642,1139544861513105572),(1643,1153045214564942040),(1644,9445746396616225063119),(1645,119989023840511190087385094),(1646,1153052360450580625),(1647,572025878663061569),(1648,69824827367477),(1649,1098996520874180756),(1650,9224385468831423414426),(1651,562985691106394148),(1652,139102651064525),(1653,1040450275608019091),(1654,923334691372802184),(1655,5838782483),(1656,563017029335531597),(1657,140753327743152),(1658,1148548762367180998),(1659,77078245480481981489201327),(1660,140203236311206),(1661,314468809833471633322033012780),(1662,73753182891143742128226472),(1663,1148541612991152304),(1664,139104060408001),(1665,15089819494550180372486),(1666,563003285440069692),(1667,1053966022494265479),(1668,6308945982),(1669,5192923331761572821935160869372066),(1670,170161456337575601869779096912309474443270),(1671,15053110685878018891834),(1672,563000534513369133),(1673,47834259144711),(1674,1468229559052197894),(1675,110016824845891427021455428),(1676,53332622835729),(1677,88255422209552704338296836),(1678,122601385639958),(1679,12818505781),(1680,626473226745202394264494555204),(1681,2150190453584585937947240675246101),(1682,981897982155816976),(1683,32038969451239472898433028),(1684,1153045214564819104),(1685,9445746381770938818729),(1686,572025879535558743),(1687,563017029805154349),(1688,125908511531156),(1689,35738154803217),(1690,563003285574426644),(1691,999917878961578119),(1692,69826371084375),(1693,1013431976379072662),(1694,69826370846742),(1695,30830486412040401280090116),(1696,2576128491667288936085707345477676),(1697,46733271195701),(1698,1022438075987951764),(1699,959359089606967428),(1700,30830043577577798159613956),(1701,12876304794493026664514),(1702,2515281262251981731508037960171586),(1703,7896165820435117408342),(1704,262463237744553761983627837444),(1705,1747451633954234372),(1706,17614096561584327188230061121174118446),(1707,76775497444674020832575662),(1708,2435051291319650533380),(1709,1008926177124515936),(1710,140754468847821),(1711,262470492037476332790507159556),(1712,69825901010991),(1713,1153060608197533872),(1714,1148541614937571488),(1715,71939720383737310022566057),(1716,262472305979671137239970709570),(1717,247607957346947703477347958790),(1718,2576175536713549185944262510354485),(1719,119687567288493311217205314),(1720,69825498636358),(1721,5838979125),(1722,2150158270771006118239077111218180),(1723,540389003854550648213962006995134970904580),(1724,9999654948),(1725,130857387212871),(1726,262474119257666047147430658054),(1727,46732801130504),(1728,572018181947047958),(1729,9445881521099197178046),(1730,6308945958),(1731,32989308690468),(1732,572024229798355023),(1733,5839044646),(1734,1108016365720846423),(1735,11073396756),(1736,549493036447842323),(1737,14647264289761727758386),(1738,121502545084448),(1739,122407539720160235898421252),(1740,76774980796219570276008071),(1741,69825498636353),(1742,9445746397715535364256),(1743,10884056418588134064165),(1744,69825297104934),(1745,1819482839713095684),(1746,68725584339012),(1747,1643872141999194156),(1748,123616465476733269268643844),(1749,441403896880578610),(1750,572025878461669447),(1751,572025877991931983),(1752,1841981044291584004),(1753,68725584339004),(1754,31435797989182994966487072),(1756,8275485592106981585138407568949314),(1757,2150190453584844165339374698938372),(1758,3763487110841554223108),(1759,3911164655023249965076),(1760,139103322226881),(1761,68726724984891),(1762,4501469469831491633191),(1763,11602063208964359515170906937417545555881677570111),(1764,69827176546369),(1765,30226576895548098724544516),(1766,30225949706249592599814150),(1767,32040223960462316294815764),(1768,37935298805765),(1770,3911160151423622594580),(1773,499956188252192790),(1774,572013782290120726),(1775,15952663001182005323465532663205511172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719986,get4 s2719986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a26dbc4650781 0x374e33e86110a96 0x172a6ebc23f1559 0xba46e1498f931e) (w 0xc2c378835e9b87 0x25b6370896c9bb3 0x179c5d84de18d22 0x262a5bec6bb16fa)) (q (w 0x1bb45be4bb18dc6 0x292645c8a49062e 0x2df62ee85db0c9d 0x1b3a6f1c09700d9) (w 0x33d26f2c68d058e 0x1dda6f3c6110b0a 0x22ba6f4c4f709de 0x17cc2d34deb8a32))) (q (q (w 0x37be28c885e9bdb 0x10da6c3c2eb1b0d 0x372c24a4437879a 0xb2c3c64dcb8926) (w 0xc441ad478d89ae 0x19c435985aa9be3 0x2e165c2884e9be7 0x214a6fac6470d4d)) (q (w 0x37de42a884b1606 0x255c1728c4f1595 0xb4c4ae4c4f8be6 0x88c32e8ac51352) (w 0x19c46f685a30326 0x7843488a930be6 0x1bb4377885e92bb 0xf601e8224958b)))) (q (q (q (w 0x217a112c6f11171 0x21aa6fcc6e50dc6 0x31a112cdf9044a 0x18446c140c7820a) (w 0x19f42c28bda9b07 0x37e6376884897b7 0x168a6fdc8b51771 0x19742d14dfd8cc6)) (q (w 0x19f430f8b449bff 0x2b9e0828ae69c03 0x168a701c0311a7d 0x7841984e058b0a) (w 0x82e0f0820a8663 0x1fea488c1e11221 0x7844f347fb83c2 0x27be0f089ee93cf))) (q (q (w 0xc4a4e2c1e11389 0x784503431383c2 0x29ae0f08a6a940f 0x29c253ec1e114f9) (w 0x78455f4a7183c2 0x26be0f089ae957f 0x52566c1e11599 0x784567401583c2)) (q (w 0x6e0f0801a959f 0x210a00fc1e1003d 0x7845bd484383c2 0x271e0f089c696f7) (w 0x285a437c1e110dd 0x78440e4a1783c2 0x315e0f08c56903b 0x1d8260cc1e11831))))) (q (q (q (q (w 0x784629476183c2 0x20860f0882098a7 0x2f2a4a3c1e1128d 0x7846344bcb83c2) (w 0x342e0f08d0a98d3 0x32f24a7c1e1129d 0x7846464cbd83c2 0x341e0f08d06991b)) (q (w 0x2a725f6c1e117d9 0x7846b34a9d83c2 0x7860f089fa9acf 0x20fc42a8bff1099) (w 0x2ffe59388cc93f7 0x26d2596c6891659 0x381e01889b580f2 0x1cfa704c0150fb1))) (q (q (w 0x7fc17a4e0b8646 0x2c8e3808b229c1b 0x214a707c30906b1 0x18444264e1193f6) (w 0x385600f87c49c27 0x11642268d07002a 0x11642268b149a0f 0x7c00d87ca9c2f)) (q (w 0x36a41ee4e19802a 0x124459a80db06ea 0x386e23784b90926 0x1aac0d08b3d0b31) (w 0xa1c1968e0d03da 0x1d6c3a886470c96 0xf7468982bb0e52 0xdd46be805b0eee)))) (q (q (q (w 0x3842488e1b18ea 0x149c03c810314be 0x1d6e148846f0a56 0xaf437583371c1d) (w 0x375a707c8b702fa 0x17ac56c873f055a 0xa1c3a58e0d0d5a 0xe5c32786f70e06)) (q (w 0xab608180790b02 0xc74374827906b9 0x16c08c82bb02da 0x383c1568d3f1136) (w 0x40c03c8291057a 0x124c06d8c750972 0x34a458646ad88de 0x217c373817d07d6))) (q (q (w 0x29f2356c5890d5a 0xaf46ebc3090de6 0x21ac4118e0f8306 0x134426d86ad1172) (w 0x31d41ba841d1866 0x11bc3ad80790922 0x34aa356c4e50a4a 0x2824150475b8612)) (q (w 0x222452f4a0981ae 0x38343554d2b9a6a 0x344c323864b050e 0xf7470d8d7d0ea2) (w 0x38c42985cf19a6 0x11bc03c8d2b0206 0x173e35685270a56 0x136c36d82ad1c25)))))) (q (q (q (q (q (w 0x212461983370dd6 0x36c1ba841d10a6 0x124c2488c7501c6 0x149423780790972) (w 0x124a156c5cf0d5a 0x34ae41f85cf81c6 0xab42e7c5cf10a9 0xab623786ad1a56)) (q (w 0x340c356c2811a25 0xd7c18383309c1b 0xcc41ac430786ba 0xc1c130826d140e) (w 0x6ac33c8bfc860f 0x203c0bd830697fb 0x25c41b986e917fa 0x35c27282bd08de))) (q (q (w 0x384c27188c09c27 0x11bc24984e501ae 0xdcc06b8bfc9c27 0x235446189711a6a) (w 0xaf4156846f1c26 0x138c4574e1389ca 0x203c33c8c229c3b 0x5ec70e86eb060e)) (q (w 0x387627280d7057a 0x138e06b84e31185 0x384c27282ad1c3a 0x18645354e1391fa) (w 0x1ba413c86db16be 0x38c3f98e1d866e 0x11bc2e784e50a4a 0x6c7044e139c26)))) (q (q (q (w 0x384c47e4e1f803e 0x64c5dd880e9c27 0x17dc2d34bbb832e 0xccc1ae4e21834e) (w 0xbec55b8a07129e 0x179c61b82a8940f 0xdcc2d485a70cd6 0x6ac43480d70922)) (q (w 0x11bc6958679104e 0x23f41568e1310c2 0x19d41858bc2855b 0x386c70189fb1a26) (w 0x11bc08184910966 0x2f0e06d80d700f2 0x2f0c15e8e1b13f5 0x340c6dc4bc389ca))) (q (q (w 0x1e42378bc30d5a 0xab4295852711fa 0x308c1284bc38a4a 0x1fcc63442518cea) (w 0x35c372817b04a2 0x30de6e0884884a3 0x149461b82bd04a1 0x2f0c47e80e309ca)) (q (w 0x253c1aa4251855a 0x5ec6dcc9111787 0xa8415281a50516 0x23f415e882301ae) (w 0x9442e786750616 0x94627282ad08de 0x1b9415e8bbb18d1 0x31a440b884a98d3))))) (q (q (q (q (w 0x139429280d701c6 0x94447e86e50d22 0x138c2494817855a 0x139412888170b9e) (w 0xa2c4a7425188de 0x306c15082a50ff6 0x24ca271c6750616 0x7c3d447fb9042)) (q (w 0x1b943fd4817802a 0x1fee33a830b1836 0xf1a410c30b12a5 0x31d41c8837300de) (w 0xf1a499c46f0922 0x4640b887d50106 0x31d41b983911266 0x157426781030922))) (q (q (w 0x11bc41384a90912 0x8944c5885e9267 0x1a442378d2b1266 0x896156825110d6) (w 0x321a128cc431599 0x24ce4d782ad8676 0x2532634c33b0415 0x36c6d4494d8ca2)) (q (w 0x3832695c46f109a 0x226c37e4e0d88de 0x384e06d8ad10232 0xd2437e810716a9) (w 0x1cfa70dc32315ce 0x35ba711cb5d16b2 0x2cd41f985631c26 0x2a5423784910062)))) (q (q (q (w 0x386c7114b3591fa 0x386e17786ae9c27 0x22fc357834111e5 0x389659a82249c47) (w 0x11bc24883fb1c45 0x389e32382969c47 0x34fa714c0791865 0x2d7444d8bd71b76)) (q (w 0x2f5e23784b31a5e 0xaec02d8ad91a7d 0x2b665eb81190682 0x4640378d070789) (w 0x31d41c8810306e6 0x341c04183c497af 0x36ee20e8c749a0f 0x162c2dc87410311))) (q (q (w 0x2b9c677864f0646 0x1e7c7094e2b817e 0x40c29b8e230f36 0x12441e783cd0062) (w 0x11bc6dd4e1388de 0x12cc7158ad89c47 0x17946d98d2f0206 0x38947118c3309b6)) (q (w 0x11bc248803100f2 0x384c1128b5d11fa 0x23f403c8e25044a 0x5bc68387e895b3) (w 0x89471484d117ae 0x389445b849106e6 0x20ec63a841d0722 0x377a5ebc46f15b2))))))) (q (q (q (q (q (q (w 0x16a42c288c9072e 0xdd446081ab0cf2 0x31d40818bd7079e 0xc456c883b01b6) (w 0x11bc47e849106e6 0x2f5e03c8e25044a 0x341e00a801b1c29 0xa5c6b5820f0685)) (q (w 0x38562dc81c49c27 0x389617382ed0e7d 0x2b64714c0e310a5 0x2b662378bd70926) (w 0x1aaa5ebc0e31091 0x24041e34e2b9c4e 0x16043278e2d84fe 0x344a717c67508de))) (q (q (w 0x38bc1c88d3f1c5a 0x12a424484cf062e 0xe44272867508de 0x107461984db1762) (w 0x1e456c869118ea 0x124c06d80d70972 0x11bc248837506e6 0x15e2716c225166a)) (q (w 0x134470b817d0dda 0x31d428c841d1866 0x2b642928e2d1172 0x11bc248837500f2) (w 0x332270bc225166a 0x22bc664c1ab062e 0x124c06b8bb10cea 0x1a44237849106e6)))) (q (q (q (w 0x2ec61128b3515b2 0x2ec433a8cc91185 0x124c24880d706e6 0x139456c846f1c2e) (w 0x33262c0859a9763 0x15e24aec6e112b9 0x5f45e04e1782fa 0x146437185251c5b)) (q (w 0x38c4254bd797ae 0x173c59a8bd69c5f 0x11bc1128bb10926 0xcec67b422595b2) (w 0x226c5bb45cf8cfa 0x40c56cc0e10232 0x158427984d300f2 0x2cd6112852b09e2))) (q (q (w 0x2f225d8c07914bd 0x2ec2499c6e11266 0x11bc63a4b35966a 0x1e47118c329763) (w 0x2f2611284f709a6 0xc1e3758187060d 0x13a4292817d1ac9 0x2f261128bc9116e)) (q (w 0x1a4411284e912d9 0xd124b6cb351792 0x6ac5fd4b3585d2 0x13dc6194bc98cf2) (w 0x107411284d309e6 0x2b6452f4bd79762 0x40c269856109e2 0x212252fcbb1083a))))) (q (q (q (q (w 0x21045eb8a5f02fa 0x297c4248d65044a 0x894274852517ae 0x4624b6c96d1082) (w 0x21d45eb4ad980e2 0x82a5fdc22509e6 0x79467bc26504de 0x2b9c09080c69acb)) (q (w 0xa6c24a80330dfa 0x11bc35682811c1a 0x35bc51280c78e42 0x134c29584f100f2) (w 0x3752090c96d044a 0x4941054dbf9b7e 0x53c0a480891bab 0x340c24a4e23938a))) (q (q (w 0x30cc29b83f90f46 0x31c3c84e3189a6 0x134c71884370f2e 0x1e4063c46f0d5a) (w 0x25b41128bfb0242 0x10de03c8bd68243 0x31a3c8ce150c9d 0x4842ae8225086e)) (q (w 0x2f0a063c96d00f2 0x292442a4121824a 0x36fc06b848f01c6 0x223411284e914be) (w 0x31e063843711aa 0x178a112c6671515 0x156458640c7818e 0x11a43e944378aa2)))) (q (q (q (w 0x53c13189c492db 0x98e22e808b016e 0x292667c8c770319 0x297e03f838f075d) (w 0xd1a545c19b0b31 0x1a1c26e434796ca 0x255612b895489bb 0xa5a5e1c0331b95)) (q (w 0x205a5ebc2ed033a 0xbb42d648178036 0x8dc0e245ad8066 0x31de6778ae717f7) (w 0xfd43f3841707b9 0x43c070856915da 0x166270ac3650a5a 0x178a718c19b0bce))) (q (q (w 0x38d60638e338a5a 0x17ac2c58b5705e9 0x124408e899b06f6 0x1f9c463458b8d0a) (w 0xc24090814896af 0x13a418e8dc71776 0x16c325858b0576 0x3840bd87051a26)) (q (w 0x11bc0818c7501b6 0x1d3c46380d709ca 0x1e439c875f0eea 0x14c434288bf0a66) (w 0x249c4304121818e 0x9fc32582bb1b8e 0x3843828d1300b6 0x4840818c7501b6)))))) (q (q (q (q (q (w 0x11bc06b8079118e 0x1a1445f853309ca 0x4946dc4121818e 0x12541b18dbe924f) (w 0x522090c46f0242 0x18546b34bbb924e 0x8345dd8a6b05fa 0x162c27482bb19f6)) (q (w 0x1c14259805b0722 0x36c0708d2b16ae 0x1fcc272846f01ae 0x38d44248183118e) (w 0x1d7c3ba874f107e 0x22fc29988410e72 0x48406385310d0a 0x48609088411b7e))) (q (q (w 0xaa42d282e51361 0x218433c81ab0b0a 0xaec13f864b1b8e 0x36a402d8d1310c6) (w 0x35c06d80e10e0a 0xaf46df810318ea 0x1a1445f853308de 0x26c60638079118e)) (q (w 0x1f64310808f0029 0x49c091820b1ace 0x1fcc0a78149024a 0x18841a98bc08c43) (w 0xaec2748cfb041a 0x34ac024805b0b16 0x36c07083910e0a 0x36fc0818c7501ae)))) (q (q (q (w 0x26c4424883f0306 0x1ce4463874f0ebe 0x22fc09080790eea 0x38d4272846f0d0a) (w 0x31c29985310a4a 0x103c13b80928243 0x24445dd814506aa 0x6940d48353924e)) (q (w 0xc240bd82a10326 0x894152440f81ae 0x217c4348675062e 0x2082112c0d7081e) (w 0x1e46df440f8de2 0x38d409082250b17 0x30dc429422589ca 0x38d41128621907e))) (q (q (w 0x2d2112c1210a4a 0x6940ed809308aa 0x1b1c19587909043 0x20823c8c2b70572) (w 0x1e4413f82a91202 0x1cb41f8801b013a 0x12438286fb07ba 0x208615e80790f86)) (q (w 0x27c15b831d02d5 0xaa400a820b04fe 0x6a4047808d021a 0x49c0918821001e) (w 0x5f40a78149024a 0x38433a83171bde 0x1fdc43480d701b6 0x40c5d88dbf10be))))) (q (q (q (q (w 0x149423784a9057a 0x1e406385330a62 0x149409082250c42 0x264a086ce3509ca) (w 0x4342f1412180f6 0x896379875a821b 0x6ac17d894f03d5 0x1886136891089cb)) (q (w 0xe6a3adc90b0c71 0x714410c7330ede 0x16ec11d805b118f 0x11bc2598d3d0576) (w 0x242e06383250a66 0x107c2dd823b118d 0x16419286d11b42 0x31c46f846f095e))) (q (q (w 0x36c0708704918f 0x434081890a924f 0x26c62c08b8c9217 0x436086890b118d) (w 0xd0a463c217052d 0x15e2485c6cd046a 0x21a25abc6ed08a6 0xd0a5c6c6f30dda)) (q (w 0x170c6854bbb9666 0x17cc3388dfc9a57 0x300c2574db98262 0x371e10a81a29807) (w 0x16e41cd4def8532 0x1ccc363876f0c9e 0x12b43c882b9056e 0xa040638bb10a66)))) (q (q (q (w 0x178c086846f0d5a 0x86410880aa818f 0x86660c835a821b 0xc944598e0f10c9) (w 0x206436586cd0a5a 0x31c41b85d90bba 0x2ef23c8c0c7109e 0x2edc24a88bd01ae)) (q (w 0x377c0148be2977b 0x193c144888107b6 0x11bc25985db0bba 0x13cc1728bbd091e) (w 0x213c2eb86a70d52 0x11bc2ee864f04fe 0x24925dec0c70bb6 0x2edc24a88bd01ae))) (q (q (w 0xa9c5458afa924b 0x24ca545c0d70062 0x13a429288d11032 0x2a2c71bc8fd1c6b) (w 0x2ef44668675124a 0x20dc44083d10bae 0xa2413f8791109e 0x31c2ed85dd0c9e)) (q (w 0x19e445e4a8b88de 0x2a2a492cbb7124a 0x123c5f14a8b8206 0x31c2ee85d70d4e) (w 0x124c4d78a68977b 0x1a4433a8e350b9e 0x13c4628bbd119a 0x2a2c08384b3072e)))))))) (q (q (q (q (q (q (q (w 0x14943c888d11032 0x1774327827f124a 0x213c23788370bb6 0xc1c45945cf818e) (w 0x20642eb86a709e6 0x293c27143078bba 0xc1c5c288cd09d2 0x20dc23785cf10ca)) (q (w 0x31c3c888d1109e 0x22f433c8c9c860f 0x138e06b848f176e 0x45c44d80291bbd) (w 0xb9427984e3092a 0xf6c2eb86a90d4e 0x40c15e88651102 0x9fc41b884f1762))) (q (q (w 0x1774183864f0512 0xc1e06385db08de 0x66c0d58b4f1179 0x19d406b8c4c89c7) (w 0x1e4418388cd1c6e 0x11bc2ee864f04fe 0x20dc42784e30bb6 0x2732183c5e3018e)) (q (w 0x31c2ed85dd08de 0xa045be40c7860e 0x237c70a84ae860f 0x86c59144e388de) (w 0x1fda3c8c23f0b9f 0x69c50e48819846 0x236c4b38352924b 0x18542e443538612)))) (q (q (q (w 0x259e6dd8c3291b7 0x287610589e315ad 0x18f2527c54916ad 0x26bc35982650c36) (w 0x29a629688de8d67 0x82a545c6ed0261 0xc4c50e4ad78c02 0x1bc0de81e6943b)) (q (w 0x2d5e49383dc969f 0xf125c2c05b1a7d 0x6941054bb7871e 0x2ef615282a10516) (w 0x31d2611c3930969 0x48c0b44c9d8722 0x141c28b801e9a7f 0x32de2748cb69b77))) (q (q (w 0x1b3270ac311107d 0x1346ac4e358476 0x23604680469c6f 0x378271cc6230dbd) (w 0x1346a44e3b89d2 0x38fe28c8cd69c7b 0x1aca604cc091599 0x19f45a24e4188a6)) (q (w 0x9945504b458c3a 0xdfc2d34e438c32 0x17ec4884e458bea 0xc3430c89ee9c8f) (w 0x18643ad4e4994d6 0x1fcc18289c519ee 0x145470f43058d3a 0xc9c5dd475b8a0a))))) (q (q (q (q (w 0x392e30285ca9777 0x39360d683870b4d 0x393e328865d0b51 0x341414b85951c35) (w 0x394614084f305de 0x237c15c841d1709 0x15925c2c46f0966 0x276e6b789db1a2a)) (q (w 0x256a729c1bd0571 0x125272ac4f709de 0x8dc592458d8b1a 0x35cc72cc2b91caf) (w 0x369e6d385ee9cb7 0x190227ec4fd0ac9 0x49c0a34e5d88b6 0x39861798e569cbf))) (q (q (w 0x2c92731c72f1add 0x399615c8237042a 0x399e1cb83931abd 0x392a734c1c31aa1) (w 0x26c05a4e4b8722 0xa6c17681a29cd7 0x16b450941a38532 0x250a2d6c0e30532)) (q (w 0x14841314e6d8d16 0x382e18f8e0a84c7 0x19f430f833b145d 0x2a2c3318cd4945f) (w 0x1cc51d4e6f8ce2 0x2a245e1829c9ce3 0xdfc6fe86b49513 0x27625e1c6710bfe)))) (q (q (q (w 0x8543b14e73863a 0xeba73bc2c71ceb 0x198406a43af8106 0x39ee4e286b89cf3) (w 0x39f608180e31909 0xd6273fc19319a9 0x208c0bd89e70c42 0x367e6cf81c48c43)) (q (w 0x2af2740c3111229 0x3a0e34886d70872 0x37641ac87cf1221 0x3766488835a8f9f) (w 0x205a742c2e50539 0x184c2e54e878c62 0x3a2e02f8bb69d13 0x82a746c5fb0661))) (q (q (w 0x20c53b4e8f85c6 0x1adc723835694ef 0x3a460b688ee8d6f 0x35cc172831d06b2) (w 0x3a4e07182810532 0x18e274ac6130c7d 0x251c308818d1d1a 0xe1c0d985a89d1b)) (q (w 0x3a6618789109d2f 0x124c27e8d030ee1 0x146441844fd88de 0xdfc6798a9c9a07) (w 0x16942d186931832 0x33563388cd4953b 0x2a4c3d086631539 0x20f254ec5f30ce2)))))) (q (q (q (q (q (w 0x187c5c84cf39d1a 0x3a6e30f85c89723 0x213a701c41f1c05 0x287a74ec64f0502) (w 0x2a744194a1f81ae 0x198c4e54e9f8fde 0x17cc4ab8a9309d2 0xcc45c849cb8ce2)) (q (w 0x1fea198cabf061e 0xa146e54b91857a 0x2a744574dcb80f2 0x86648882189d43) (w 0xd6c23289911221 0x236c55088b09d47 0xa2c10586ff04a6 0xa8415281a50cd6))) (q (q (w 0xd5c33a80d7129a 0x2bea37fc2bd04f2 0x20d24a6c9371ba2 0x3a7c6798ea58ba2) (w 0x2a744614cf38fde 0x27fc6e388e89d4f 0x20c40c18a7c9b8f 0x38c61b4ea98582)) (q (w 0x25442c98936986f 0x184c3ad4eab818e 0x21240c18aa11782 0x3aa413c8eab109a) (w 0x178c292852d186e 0x3a8a754c0c70ba2 0x3a7c75082790306 0x60c68185789d3f)))) (q (q (q (w 0x254a681c83108ca 0x149468186ff1d22 0x3aa406385d10a5a 0x1bfe2f1852d1d3e) (w 0x254e2ee85db1d39 0x340e23780791b7e 0x203c33888510b51 0x14943f98c371d56)) (q (w 0x21460cc81930a5a 0x214433a82bd1835 0x1bfe2f186ff0fde 0x214641282c11d25) (w 0x384461bc0e31a05 0x1bfc2f1869d0a4a 0x3a9a708c0c70ba2 0x1bfc2f185251c3a))) (q (q (w 0x35ca428ce1110a2 0x40c47489ff1cca 0x214440c87f30502 0xaf431048518dfe) (w 0x31c67982bd0ff6 0x2a82310c6ff10a2 0xc4431046ff8c2a 0x185455f46218dde)) (q (w 0x1e8460c47fb8c72 0x21461cf8e888f43 0x30de3108c37107d 0x19f410581e11d35) (w 0x26f61bf89bc99e7 0x75c0e481d11411 0x113c30988510c7e 0x75e5b38977161a))))) (q (q (q (q (w 0x1902504c44f1d29 0x2c3422d8e118bf2 0x1a4c34a8cf71412 0x13a447e4e658fee) (w 0x399433a81d70d72 0x30dc41385d110c6 0x30dc18b8621018e 0x2d4c1dd8d6483af)) (q (w 0xc0c13286390c82 0x16943318a93135e 0x17cc41381ab1bda 0x18843fb81d710c2) (w 0x2b120ebcc370cea 0x1a740eb8b871c66 0x18443098b1483af 0x30de2fd820a8c43))) (q (q (w 0x298a6b2c3390415 0x4ac273426b84d6 0x328a095c6570ca6 0x113c70f4a638c26) (w 0x24f462189c49947 0x39962f986710d22 0x3a26349850d0d79 0x29ca748c1bd1c95)) (q (w 0xc8636786cb0642 0x172a634c33918d1 0x113466c4e93837a 0x3a56221856899b3) (w 0x2b5a74dc7031c49 0x154440b4ad78d2a 0x15dc53d88f49d3b 0x256a47ac6310eb6)))) (q (q (q (w 0x2b5c35d4e9f8506 0x146456bc9c50d72 0x117404584129d43 0x17fe2ff837f0a42) (w 0x3092533c4cb14cd 0x1a045c74c258a9a 0x1a8e351878c971f 0x2efa3c6c3f91711)) (q (w 0x15645304b898dc6 0x168633c85a094c3 0x642536c6eb14d9 0x60423541918dda) (w 0x11ae0be8a748303 0x3a5a53ac1991cfd 0x1bb46b14bbf8cf2 0x26ae1b389aa9ac7))) (q (q (w 0x2d224e3c557138d 0xd8c57d4b498426 0x30863408c2095f7 0x13926e6c3651b99) (w 0x1b9c72144e5857a 0x39fe3748e8c9c87 0x2b5a5decc1b1779 0x19c47504ad78ce2)) (q (w 0x3d633d80f49d1b 0xd4a6bec3651af9 0xd947334353857a 0x39963708e649ccf) (w 0x2702442cd631109 0xcdc3ce49c18382 0x281e15e8a068f3b 0x98a003c00718ed))))))) (q (q (q (q (q (q (w 0x1b8418242638106 0x31de3768e40860b 0x27ca720c6e91c91 0x26ac64a49f39702) (w 0x2e1603c8b84992b 0x2aba6efc3651bbd 0x19c453a45a18b42 0x2abe0278dcc94eb)) (q (w 0x1e721a9c17b06a5 0xc5c182479d8dd2 0x37361888e40860b 0x380655e8e011a15) (w 0xcec720c33910dd 0x15ca724c691101e 0x30da74bc53f0a0a 0x3a8635c86bb0d2a))) (q (q (w 0xe841e24ea3938a 0x3aa60d58cd49d4f 0x13a41b98dfd0d79 0x3ab604c81689bfb) (w 0x3abe22c844d0029 0x1a445178e410319 0x2c1c49e4eb18dc2 0x282412181cc960f)) (q (w 0xfc1c74eb390a2 0x3c7598014807f 0x3ade03783c49d6b 0xc0c1034eb98232) (w 0xcec71c42078cea 0x16c6de43038ab2 0x3840818c750576 0x29da19dcae708de)))) (q (q (q (w 0x98c52f4a7788d2 0x98e23481790106 0x14f4421801f1c11 0x297e6a489ce9087) (w 0x124a704cea51065 0x37f623789371bfa 0x38e60eb833f0585 0x13f427884eb1af9)) (q (w 0x13f623784b100b2 0x1b42752c53d102d 0x14b44db8da11d22 0x17cc3388d209d77) (w 0x34847018dfc9a43 0x41418b86d10d06 0x17cc33883251286 0x14b425889b700b2))) (q (q (w 0x2ad2701c46f03ae 0x322a701ce030b62 0x43c2b34c8b889a 0x342c2748ebd8926) (w 0x33e467a824b0caa 0x11bc25884af0722 0x1494308818d0fde 0x382434886e1194e)) (q (w 0x2e247524ebf818e 0x19f46ae8ebf1062 0x1a443708611194e 0x3aea752c0c71c12) (w 0x11bc4188ebb864a 0x3afe0eb80c71c12 0x3a9441e8ce103ad 0xe4430a8e929d83))))) (q (q (q (q (w 0x40c579820b0576 0x38243f78519062a 0x75c1928ebf0dda 0x20941038ea5107a) (w 0x81e71c80c71d82 0x2ec02c83f315f5 0x149425884af0aca 0x1244018837312ba)) (q (w 0x20f458184e90926 0x81c2c4846f1062 0x11bc75d81d68177 0x213271cc0bb1062) (w 0x31c20f85b109fa 0x2e044db8ab506ca 0x2ec71c88310a5a 0x348227ec46f03ae))) (q (q (w 0x13f255ac373062e 0x14b44db83651c06 0x31c23780bb1062 0x205a05dc20703ae) (w 0x18dc28285150c2e 0x17cc41e84651606 0x13f605d82070dda 0x1614631822319f9)) (q (w 0x5b416b81688447 0xd2c1058439063a 0x924312843d0686 0x358c31b8257043e) (w 0x19c43f7822308ca 0xb9436086ed0be6 0x119449c8d628447 0x13f44e58223135e)))) (q (q (q (w 0x81c2f980bb0dda 0x2ee3f781d708de 0xcea103c46f1d75 0x40c6e782238a66) (w 0x39f442a42d78bc6 0x33dc4ee8cf28677 0xce467a8551087b 0x1b840c68611194e)) (q (w 0xcec45c44fd8d22 0x13f40ca85c88677 0x75c19d86110cfa 0x17ec43b49398176) (w 0x55c19c8cf70416 0x75c19d86e1031a 0x24e40cc865d0176 0x3aac07188548677))) (q (q (w 0x1bb46e988c310aa 0x1744465433b8676 0x174442648779186 0x9ec13149399096) (w 0x8c41a4817513c2 0x1c0c70589c31a92 0x35c06e80e517ae 0x22c475586ad0502)) (q (w 0x12a42e88813118a 0x1e405d846f0912 0x98e0eb80c71272 0x24e41318e7d115d) (w 0x272e0eb80c70676 0x3aaa4a5c94b1161 0x37ac70b49dd81c6 0x1b842a589dd08ca)))))) (q (q (q (q (q (w 0x24e44e5855d10ee 0x212219dc0c70676 0x88c68149cb9d76 0x75c19d83251a12) (w 0x98e1318cf38b5e 0x22bc4db85b5139d 0x98c063846f1176 0xcec0638cf31272)) (q (w 0x277449c426383ae 0x28824eec0c719e6 0x5b41a08bc10a4a 0x3f44a685ad1512) (w 0x373c1fc84e90202 0x22f471789370926 0x24e403c846f13ba 0x75c19d80c719e6))) (q (q (w 0x2732131c2630dda 0x124414b81890d46 0x223449b82811c1a 0x297a19dc5af08de) (w 0x13a45f686ad045e 0x1e406e80e50922 0x75c237833b126e 0x66c49285af0b12)) (q (w 0x17cc2d1837318c6 0x161453a84fd0ce2 0x272c42a433b8176 0x75c23784fd0676) (w 0x98c05d858514ea 0x17cc28c8cbc8677 0x2ec19d86ed14ea 0x3834512433b84c6)))) (q (q (q (w 0x2c0c46888cb11ae 0x11bc49b849109d2 0x13f603c833b04c6 0xa5c06e80e51d35) (w 0xa044a886ad1802 0x1e423788d11196 0x24f417289b28d47 0x37b40cd86a30dc2)) (q (w 0x17cc33884fd06e6 0x13f60eb833b04c6 0x1a8e66a819b052d 0xb94351865d1cc9) (w 0x1b8449e86a38502 0x17cc33884fd1172 0x24f227ec26314ea 0x13f442a86e1060a))) (q (q (w 0x98c2f986710b12 0x66c6f643058176 0x12541728373053a 0x17cc338846f1bfa) (w 0x16d411d8d4889fb 0x16419289cf0da2 0x11bc29689b7014e 0x29e0eb8079018e)) (q (w 0x1ab40e08e9b1c25 0x22cc19289cf0502 0x37407280a71162 0x1624237807909fa) (w 0x75c182833b04c6 0x36842da89b6814f 0x2134424852d064a 0x31c2378305014e))))) (q (q (q (q (w 0x3a32053c33b03ae 0x1bb453a8d6304ca 0x29e05d8263014e 0x98e03c88d11b7d) (w 0x12bc27483911a55 0x19d405d846f0926 0x149433e818d014e 0xc1634886e1194e)) (q (w 0xcee0ca81990b91 0x98c308867d060a 0x14ac44d8dbc84c7 0x40c63a8119060b) (w 0x36c07081730bc6 0x75c45c84fd88de 0x29a131c2630b5e 0x184433e833b1d62))) (q (q (w 0x174457d426384c6 0x15ac02784fd07e6 0x5cc0818c750232 0x124401880c701b6) (w 0x38ec19dc46f0926 0x31c13188771296 0x36fa131c0a703ae 0x75c13182071166)) (q (w 0x88c2f1420780f2 0x16bc10383250447 0x252a103c1d704c6 0x31c13182071c66) (w 0x37b43318ab4840f 0x11bc10381ab19aa 0x82a103c0a70176 0x98e33a89af15ea)))) (q (q (q (w 0x13f640785d11025 0x1bfe13182650dfd 0x66441186111545 0x32746b348d7832a) (w 0x36fa49ec2030c2a 0x2ec49e82631032 0x124c274831500f2 0x81c37680a708de)) (q (w 0x35c0c98c0e84c7 0x264428c86fe862b 0x2ec131831508ca 0x98e10386ed014e) (w 0x1bb40538ac710ed 0xc560638263040e 0xc946df85d91a79 0x40c0eb8079062a))) (q (q (w 0x1bfe5e78876862b 0x88c29883971bbd 0x1bfc19288df19a6 0x40c18a80db01c2) (w 0x29c0eb80c704c6 0xdc20ebc2070aba 0x98e00d801f002a 0x14543318a9318ee)) (q (w 0x29d47378cd50a0a 0x81c37681d70356 0x1ae2053c0bb014e 0x35aa05dc6630caa) (w 0x1ffa0ebc1ef05ce 0x81e595829d033e 0x1dd468a84d5095d 0x1a4c35a43158ede))))))))) (q (q (q (q (q (q (q (q (w 0x142428d88168dff 0x3ac240896e8fff 0x149429689fa927b 0x264628f8cbe929b) (w 0x18fa198c3311229 0x2dec13e8abf0c2a 0x106020849e9397 0x1fac41184691395)) (q (w 0x2736134835a9397 0x15a24eec3111d46 0x1b8445c49fb963a 0x5f42f04a5f8dda) (w 0x21c078814e8bc3 0x141428a8c7e9513 0x23d626688f49547 0x24c255ac2450415))) (q (q (w 0x6b451c4ac78c0a 0x166a57ac5851473 0x19941554bcf8052 0x3802155c5f91616) (w 0x1a4433e86e30a96 0x303e18e82e297db 0xa6263bc2590eb9 0x226c6cf4c9d8506)) (q (w 0x2164195832910ca 0xadc15c8ccf17c6 0x32f6081828112a2 0x34f43028d7b15e5) (w 0x234e08188d30206 0x3214424851917d9 0x29c4ac87f30206 0x234a5f6c83f10aa)))) (q (q (q (w 0x33f641f8cf3864a 0x2f8a65ec5af197a 0x25440cd82b9169e 0x32f45f681030502) (w 0x11dc6a44b4f857e 0x11dc5be873697db 0xb1c0e28d490e5a 0x8dc013889b042a)) (q (w 0x35cc15c8be310b2 0x40c03c828112a2 0x23d637888f4997b 0x31f4681ce911261) (w 0x21244a68d159ae2 0x16bc08a816d11ea 0x29c422833f0206 0x348607587d8929b))) (q (q (w 0x16bc65e894d169d 0x387c19b8e82929b 0x19f419885090a36 0x25644a688550dca) (w 0x2d3c65e88450fe6 0x2092198c5af014e 0xcc62d78331197a 0x2fb2372c0eb1479)) (q (w 0x342463e84b10656 0xd2a4a6c10300f2 0x28f6176829d041e 0x2d3e29681031a29) (w 0x10b412a8dd502d1 0x20c7354bed885e 0x34ae02d84b49a2b 0x39ea083c1070572))))) (q (q (q (q (w 0x2bba6b3c6730a3e 0x32826bdc51102fa 0x7c1b54185830a 0xe341c483ef0036) (w 0xe360b983448713 0xd9e1b28367095d 0x25ba650c46d0961 0x16c2368d711236)) (q (w 0xcac42d8d491a26 0x29c6b98ccf0572 0x246e14080790206 0x147c349847f1419) (w 0x37c06b891a92df 0xcc467e85af01b2 0x1b941c287cc9237 0xc4428f8673094a))) (q (q (w 0x5b42928dc11126 0x11b408c8d71096a 0x124356804d00b6 0xae403c80a71a92) (w 0x35cc19582810206 0x36406f80d70b5e 0x25326cfc91b0662 0x25360818c7d1a56)) (q (w 0x29c422818311e9 0x23d45a7884891eb 0xdb247ac91b1b3e 0x28bc6b3491b87de) (w 0x4a400f4a2f8d22 0x46444d8d489a57 0x202c51788b89b3f 0x35ee47a8a5f1af6)))) (q (q (q (w 0x329c18e85251a11 0x35ec44f8691031a 0x35ee47a80a714be 0xc1625883050965) (w 0x1ab46d0c2371a91 0x373e1408e529b83 0x272a6e9c41716ed 0x5cc0b8886b170e)) (q (w 0x40c34e889b0232 0x35cc15c82371a92 0x23d42d781030502 0x35ec19880d901be) (w 0x347c0c6433180f2 0x146c70f43318662 0x342c2a885591397 0x1b840c68ca71886))) (q (q (w 0x211433e86910fe6 0x23d442a80a712b2 0x14244e549598662 0x310e23a84b09397) (w 0x277268fc17d1915 0x30724eecea30666 0x5e47114c1d88ee 0x1004217801a9af7)) (q (w 0x2f4e3a08bd29bab 0x1aec34a85fb0431 0x179c53742198d72 0x37ae3388c6294df) (w 0x22f26feca7509f9 0x257c36d4e018ba2 0x205c3ff8551122a 0xcdc6608c3f0ce6)))))) (q (q (q (q (q (w 0x380e1568d6692bf 0x1fdc3488c3f086e 0x5ec10c4e1398ce 0x86618886730a3e) (w 0xee431f4e239046 0x9e415e83569c5f 0x82c2a882ac9c73 0xc3c17f87f31c3e)) (q (w 0x38ee19b8cc10616 0x387c1f78b9112bd 0x330471d89150a12 0x245619b8673187e) (w 0x199c15e81a50545 0xaf471c86b71222 0x3302333c30b04f2 0xce64378b0d0672))) (q (q (w 0x1ade2528e2f0941 0xe22437c6631525 0x257e0988db90d26 0x12725c8c6930261) (w 0x35c6274db98cca 0x329a627c673094a 0x15641564e2f8a7a 0x38ee0b68a2a9c73)) (q (w 0x14442668aef1932 0x394e55f8ea09933 0xef41278385193d 0x7e425084a50d6e) (w 0x327e40582188d6f 0x1ada732c3371981 0x3a8c13281570cbe 0xb94405829901ae)))) (q (q (q (w 0xa0433986910d72 0x82a0abc5a11092 0x1a544928cf710fa 0x1c0a35bc5f30cc6) (w 0x21f606c80df1136 0x1cfa492c72f0f75 0x464191831f10fa 0x40c6b98bd7022a)) (q (w 0x1adc4af487d8502 0x11b468e8abc9cdf 0xc7406b84a50cbe 0x40c3398d7310b2) (w 0x34761f7836e957b 0x10fa5a2c5471689 0x9a455f4e7b813a 0x3a46194873e9d07))) (q (q (w 0x35966608e391ac9 0x329c749c5591d39 0x3a7661f8691106a 0x1424750c5511265) (w 0x39267248cc11746 0x862752c23b12b5 0x24ca755c8270fde 0x30fc48f87f7086e)) (q (w 0x10dc1568338923f 0x30fc348891f0a12 0xce614889150fee 0xb942cb83731579) (w 0x147c47d86b90bce 0x1a4474e85d10b02 0x390221bc673107a 0x23ee3488cc11c72))))) (q (q (q (q (w 0x23ec40b87ff1d41 0x1fbc41e8825187e 0x24562c08b6a91f7 0x3aac6cd843711f5) (w 0x313a21bc8311066 0x23ee09886650706 0x19cc565829f0949 0x19942f988250706)) (q (w 0x147c47d89570262 0xc5c70a429f886e 0x7c1b88df2886f 0x142400d80150712) (w 0x168442a43898a36 0x19cc6dc86b8894b 0x247e60d87f291f7 0xa7c4abc6ef104d))) (q (q (w 0x39c45b94abd8aba 0x5cc71287830e06 0x12c407e897f064e 0x8c6de4acb88ea) (w 0x85410d81b71002 0x2bdc0798b3b041a 0x20a41728acb104a 0x2c745c1833f106e)) (q (w 0x25fc19381730ad2 0x12c407e89b700b2 0x2dc20dbc83308ea 0x23d40888835180e) (w 0x20a40538291040e 0x36f2088c173106e 0x167c4008c070052 0xc5c0798b3b0336)))) (q (q (q (w 0xd2c5a48111104a 0xc9c5c1833f036e 0x3f44db805912fe 0x2c746a684750962) (w 0x20dc0b983f50ad2 0x20a441e8abd1592 0x1b84522869d014e 0x20cc254855d053e)) (q (w 0x174418a8bf08223 0x12c419380590222 0x11d44bf8d39136e 0xfd42b48b1d1a9a) (w 0x20f452281731592 0x29c254869d0dc2 0x20dc414855d053e 0x1ea2088cabd1066))) (q (q (w 0x6de0bc807f154e 0x11d414fc1030961 0x167e28f8de0862b 0x234227fcd4b09fd) (w 0x181431d48f59702 0x1b2c11f860c957b 0x2b2e32283350c1b 0x12bc25880591af9)) (q (w 0x11742288816963b 0x11742288b149693 0xe442568eb888bb 0x3cc18c81b4895b) (w 0x198c6a288d901e2 0x147c1c18ded0b46 0x44608886730be6 0x23663778c671c45))))))) (q (q (q (q (q (q (w 0x1f5a5f8ce1310d5 0x147c40847d78dde 0x162429680a70d3a 0x15ac661834a9023) (w 0x1b8454984e905ca 0x301e2f986911606 0x236637088d917e1 0x23625f8c51f1605)) (q (w 0x36438248d98d82 0x11447354c1b81be 0x12c423a8a9888a3 0x371254cc5690ace) (w 0x1a3c3078a5b0956 0x1e3c54c852b0a4e 0x1bec37b87030f72 0xc8c18f889b1a92))) (q (q (w 0x46415c80df01b2 0x1a740818c851ae6 0xa043608079014e 0x12ae46c817311b2) (w 0x1e4347cc1d0e31 0x1fcc6b3478f804a 0x1a4437082ad0b42 0x46444d878f0a4a)) (q (w 0x23642558103190a 0xc5c4bd44ab814e 0x12aa2d0c51f01e6 0x199a255c8d902e6) (w 0x11d46e946678dde 0x12c42b4856707ea 0xd6a3c7c8f5096a 0x35cc4a7831d170e)))) (q (q (q (w 0x5ec0a48855024a 0x21ac28f831106a6 0x943c7852d1046 0x45408c80d71136) (w 0x1e4088869d0206 0x1bbc10c4a998956 0x21ac5c38e228433 0x32f2660c69d189f)) (q (w 0x107c2dd8dbd01be 0x24c46274cc380b6 0x12d460e869d1986 0x2e1c2524c4f8206) (w 0x24940e244a58d3a 0x24c420f85bb1596 0x16c2588c4f094a 0xd4a252c103096a))) (q (q (w 0x208c435885501e6 0x24963b7873286a7 0x342463e82370949 0x2d2252c1030956) (w 0x1f1c03b809708ba 0x1b944b782771512 0x21ac3f583110a3e 0x5c425285250a5a)) (q (w 0x12ac0888a9902da 0x389451b834a88bb 0xc8c3818d491892 0x35cc06c82b903ae) (w 0x5cc03c828110fa 0x7fc69941d78206 0x1c340fb8075094b 0x25ec461864f0f16))))) (q (q (q (q (w 0x1c3623b88d10b72 0x172c39e83f10c41 0x1c3446580070e5a 0x6f411b831f0722) (w 0x33bc1448ae918ea 0x215438c831708ee 0x14ac293896f03ae 0x943c7851f0a4a)) (q (w 0x46406b88d11136 0x5cc0818c851b36 0x1a7403c84ab08ba 0xf120ebc111014e) (w 0x11dc38c445d8706 0x12c425a8025009e 0xd9e1b38119022a 0x12ae51d819f179d))) (q (q (w 0x1c3630d809f04a9 0x31f23c5c0f30551 0x34e23c7c103189e 0x110427f863f0c0a) (w 0x23d42b4856707ea 0x1bbc660852d13f6 0x444053869d04f2 0x1e3a43ecc6700f2)) (q (w 0x1744430881111b2 0x256443e883f10c6 0x290c1a5481183ae 0xb941408c1d020e) (w 0x1e42b384e9123a 0x10042d1487d8ba2 0x366c43b4405880a 0x203c70148d98b5e)))) (q (q (q (w 0x19cc43e8c070a4a 0x1a440eb85d11022 0x147c6fb487d8dc2 0x174434e86c110fa) (w 0x35142d1487d83ae 0x321428f838301ae 0x23642f986730206 0x21f643e81d71022)) (q (w 0x3641918d9f0571 0xa0465e88f901be 0x21f403c884d0206 0xce2408c81112b2) (w 0x203c33343398dc2 0x44433985a110c2 0x392243ec1d70ba2 0x25be3708c3f101e))) (q (q (w 0x1acc30b842d1351 0x2c0c54983890cba 0x1a440d58ea914ea 0x1744088896f0dc2) (w 0x168446c438983ae 0xe2443e81d70222 0x204c33343899022 0x208463a45a190c6)) (q (w 0x14ac38c8477000e 0x4641b380251136 0xa440538103022a 0xd9e40880790712) (w 0xe2663e85b50969 0x199e43185d110c1 0x319c43b852d0f1d 0x75e0eb89390cce)))))) (q (q (q (q (q (w 0xeba359c6ef1321 0x1acc3ea827b08d2 0x75c2f981710706 0x75e0b681110952) (w 0x19cc0eb887d0b41 0xd4a0ebc3670222 0x25641488339169e 0xd9c0b9811103ae)) (q (w 0x159c1fa84fe8223 0x1af406b8e8483af 0xce633186731a8a 0x6642ad43678a3e) (w 0x44441843af8326 0x14946508c9889ff 0x1bb40818511180a 0x1ace19283448b43))) (q (q (w 0xaaa3c7c183104d 0xaae26685110ce6 0x1bb466c8e97102d 0x144426684650556) (w 0x11fc50744ff89fe 0x20860c18aee9023 0x4445628c9f10bd 0x444562882090fb)) (q (w 0x2c3246cc87d0a22 0x11942668e9719b2 0x44456285110556 0x55a46cc87d11b2) (w 0x44452f88b90a3e 0xc946ee8af282af 0x116c00a496f8206 0x25bc0ab4991889e)))) (q (q (q (w 0x55e46c84ff0b42 0x236608083970969 0x29d42888e6f1515 0xd9c424496f8dda) (w 0x168c6f6819b0356 0x44433985f30706 0x296c36484b486cf 0xd9a51bc10315e6)) (q (w 0x55e27f815712de 0x38621b3c2571925 0x30141558cd90a7e 0x22c428886ed099a) (w 0x2bda0abc1570222 0x25640ab44ff83fe 0x25bc2cf88b892df 0x21f40ab8cf30222))) (q (q (w 0x19a432f88148223 0x167e0b6857482af 0x792088c5a10221 0x82c54b88ed0492) (w 0xa34145836b03c2 0x1c043a141e18cc2 0x20f22d0c25f0493 0xca43674815864a)) (q (w 0x132c25d487d8d1a 0xb9459048ed8a86 0x290e27986aa92df 0x6c00a801f0f4d) (w 0x11f426384ba9513 0x213c3158864952f 0x2b063098ac09533 0x12ea5e7c6f31989))))) (q (q (q (q (w 0x268c2494c4f8cae 0x326607181149347 0x15d264fc5e70c55 0x2ab2650c53f0a06) (w 0x19841714cc18382 0x141466b4cc38cb6 0x216c088885c998b 0x336633f8a6c99af)) (q (w 0x19ba19ec2530679 0x1aea337c1970332 0x211a6a5c5fb061e 0x20b26a6c845014e) (w 0x29c3de4d678222 0x644038d9f8222 0x21fa6dcc01d0026 0x29c417487f8a82))) (q (q (w 0x2a062658a809b8b 0x541b58bcb1b6d 0x374e265801b003e 0x31fa6e2cdc51059) (w 0x33126eecbe1014e 0x19446274cc58a76 0x23b633f88ec989f 0x1bc426585451c7d)) (q (w 0x2a044fa89049bc3 0x2046285881093eb 0x187630e83a919e9 0x37ce4978e4b095d) (w 0x37de08c80250229 0x362e0e183971b15 0x380e5ac8b5d0e75 0x9d62348275016d)))) (q (q (q (w 0x45408d804b16d1 0x13b41ee4e138972 0x12c01489aa9c2b 0x45408d84970926) (w 0x13402785c09c47 0x1dfa71cc7890232 0x2d541a44e3f84b2 0xa1c0268d5096ab)) (q (w 0xadc15d8df70232 0x12ea720cae916aa 0x12ea724c6610cda 0x1ef2725c36d06de) (w 0x10a627484f30852 0x39ae49186f50c81 0x169a737c0c710b9 0xa640cd8647193e))) (q (q (w 0x355a64fc2ef053a 0x224a200c3df0802 0x17326abc0a70222 0x1a041d181950332) (w 0x153470f4e71900e 0x4446a64e858aa6 0x141c1f74d4d908e 0x37ae2f98dea9d2f)) (q (w 0x3a7623e86730cdd 0x35a274bc5171d2d 0x1a4474e4ea187fa 0x246648c85349d3b) (w 0x3a72754c3251a79 0x154c1f74e9d8cfe 0x1b845494eab8a9a 0x17cc2d54eb98d22)))))))) (q (q (q (q (q (q (q (w 0x16ae0cc81930ce2 0xfba069c51701a5 0x37466d4ebb9376 0x336e239849281bb) (w 0x1fca53cc50f14f1 0xca45dc478b8f16 0x38c62687f29d7f 0x31360c9819701ae)) (q (w 0x1fca62dcc5b0b7d 0x31360718c4d0cea 0x29fa613c4ed184d 0xbbc3c54a7f8306) (w 0x1e2e0c9819705ca 0x472760c5030aed 0x5f42ef4ec38bce 0x143c28183ee9d8b))) (q (q (w 0x3b260718cbc9d8f 0x3b2e06d80e10e05 0x3b361b6836b078d 0x3b3e26984f71231) (w 0x2eb633d84e91759 0x1a5c34c843d19e9 0x1b9c65386110cc6 0x33d632284b2887b)) (q (w 0xf1262cc67b18b1 0x36437d4ed18072 0x160460a83469da7 0x2b9c6b98718868f) (w 0x83c4724ed580f2 0xd2c1a282cf10e6 0x1604001800b068e 0xb2c00188e48017)))) (q (q (q (w 0xd1c3508598868f 0xb2c0ff8c4b15ee 0x193c5be84db0016 0x160408a80d9017e) (w 0x2fe33b8c628017 0xd1e0038e631839 0xd4a26dc4f311a9 0xea4560435382e6)) (q (w 0x18c60c186308d43 0x1f1a020c0450081 0x2152439c1090216 0x34c40cd8d7901e6) (w 0x142c00a48e5913e 0xea45324ac18a3a 0x3543e34a658d02 0x12f425f83a50cc2))) (q (q (w 0x3322631c4df09c2 0x24b4731c8cb10ee 0xdcc461847d0336 0x2394264804510e6) (w 0x398c4614045913e 0x137c0648d449cc7 0x75458a87c71256 0x113c22d803900ba)) (q (w 0xe8c5a383c1078e 0x21dc26486811752 0x35c631849e9daf 0x5c408c811b01f2) (w 0x119422d8b151172 0x318e23e83c1089e 0x8760fc898d0439 0x6ec61ac67b1869))))) (q (q (q (q (w 0x318c1d183b7043a 0x20c03d87eb0f8e 0x87623e806f0072 0x25440e1878d0ad5) (w 0x2e461a885502e2 0x22e4465819b0f8e 0xedc2858040876f 0x2c542c0859b0b82)) (q (w 0x11a422d88cb0fd6 0xe741d183a50882 0xf1c1e58adb0722 0x230c23e819b043a) (w 0x239441e80451dae 0x10644f84c9113e 0x11610d82130695 0x87606480d10289))) (q (q (w 0x71c1aa8e3b1779 0x40c09082bd03a2 0x258c3e38041115a 0x6a444f82bd0cf6) (w 0x4860d288231222 0x4820e8c3fb0ecd 0x120461a41218612 0xae473089b2876f)) (q (w 0x40c19f88d11ae6 0x66c08888d50502 0x22b444f812110aa 0x10746be41218082) (w 0x486090883c8f1b 0x92612f831f0491 0x215432181ab1631 0x23960cd89b30d52)))) (q (q (q (w 0x1e324b1c28119cd 0x135c67a84b11a26 0x1abc35483f90c8a 0x190c2ce44d78b1e) (w 0x1c073478d8d52 0x2fec000889b17c6 0x382c39b871b0e5a 0xadc191831f0572)) (q (w 0x135c3c640018206 0x40c00082f10bd6 0x2d52073c5d112c6 0x256c70584d786a6) (w 0xfe417887751ad2 0x37d4354859d0bca 0x6ac461888d11a2 0x20f40cd896310aa))) (q (q (w 0x1074143864b0c8e 0x40c47b864d0966 0x22b444f811111aa 0x1796090886b0082) (w 0x22e4735835313d1 0x240415281db135a 0x235417286a501e6 0x76e2f388550cf6)) (q (w 0x1d04619832309ad 0x76c35587f109a6 0x10742f285eb0bd2 0xa1c47b84b30722) (w 0x39c13f86470c9a 0x40c44688d110ee 0x258c42a81ab1186 0x44446a812110d6)))))) (q (q (q (q (q (w 0x66c02088ad113e 0x17a43b340e7907a 0x192c14485e50b36 0x321442a81ab1186) (w 0x20f41a981191136 0x39c081819b12c6 0x22b444f811111aa 0x76e090886b0082)) (q (w 0x20045ba83471a91 0x24544ad4347950a 0xd1c2f585e90002 0xadc15c831f0646) (w 0x4646fb889b03b6 0x2234468835318da 0x21540d588c30206 0x2354090886b12c6))) (q (q (w 0x104456889f0222 0x76e073883d0336 0x2b6c21a81dd0c75 0x11942d78e6306e6) (w 0x23442f385eb0002 0x258c42a81ab1186 0x44446a812110d6 0x20f40cd8041115a)) (q (w 0x227c0ed88b9099a 0x2004178800083bb 0x230c46881dd11ca 0x21ac4b188550356) (w 0x227c08888d50242 0x20f40cd8041115a 0xe446db400181ce 0x19342cd84b306e6)))) (q (q (q (w 0x22e426680010c96 0x6ac46180e703b6 0x40c41e896310aa 0x227c08888d50336) (w 0x4844358041115a 0x40456c825e8003 0x1cfc39b87030e8a 0x1061a583450466)) (q (w 0x36da073ce59056d 0x142c25041218746 0x776289888283b7 0x15aa1a3c6e716dd) (w 0x39721a9c4f3122e 0xe7400a44d78bfa 0x140c70f459b9796 0x1c6e2a288468bcb))) (q (q (w 0x18fc52c84571c3d 0x22c2318c408ecf 0x1e360bc861b1c3e 0x118c70847678ece) (w 0x42c0848e4a8fe3 0x8441a248839872 0x24060bf835c91cb 0x1e7248aca6b06b5)) (q (w 0xcac59149ad8aae 0x18544f74a858652 0x5a24f7ca6b061a 0x29ac3b38099024e) (w 0x1fcc13e817f17e6 0x2c660b887d28ecf 0x49c70f47678ece 0x118e2318e1e96eb))))) (q (q (q (q (w 0x2ef653e826914d5 0x23725e5c9e702f6 0x18144974c338a5a 0x24bc54784ae986b) (w 0x30e622d8ab2951f 0x1e861348abf0f41 0x484533837d1c3d 0x1792532c47d14ca)) (q (w 0x19dc0c783d3126a 0x131c23e8a651272 0x1a8634086a08bcb 0x387a49ac5f51c09) (w 0x63c1e9845b0a16 0x318e0b8811a94cb 0xf2c03780830fa6 0xe0c69880d714ca))) (q (q (w 0x5c408c4a65904a 0x1bc04187d319cf 0x11f449680f917f2 0x10b42a78e1e9ad3) (w 0x20945a38d6908b6 0x29962648a651272 0x179653285e51091 0x27a2532c3bb093d)) (q (w 0x25b24f4c84909d2 0x25b642489e902e2 0x100c22685071c3d 0x2a5441f496d92da) (w 0x35a63748ca693d3 0x2a12475c8f111d5 0x10ac47548f1864a 0xac08d442f885e)))) (q (q (q (w 0x311a015c0730152 0x1d6c5e140a996c6 0x331449c839d1c3e 0x132c37681210782) (w 0x3532542cd4d08ca 0x14945064b639376 0x3a146534bc38ad2 0x1bbc55f8a9c988f)) (q (w 0x18446ae8c469c23 0x311e6a686910dc2 0x1a042e187f31389 0x24e46a683a3104a) (w 0x120c3498bc29c77 0x25b422d844f1c3e 0x1d725e1cd4d0882 0x3e47548325046a))) (q (q (w 0x1ae2725cd4d098a 0x199472cc6bd0c4e 0x392c32b8669195a 0x14942978c0b0f7e) (w 0x15ac2b484e909e2 0x212c2e8884f1082 0x179442283a30d02 0x311c42a81731a9a)) (q (w 0x101c1e24e5d9272 0x1f6470f8e590102 0x120c0ab8a63195a 0x199432b8669090a) (w 0x24e41d18681104a 0x13415d4e619a9a 0x4643dd86fd064a 0x384c07c8e4b01b6))))))) (q (q (q (q (q (w 0x12e4292852f098a 0x353442788410ace 0x6f450c47bb82e6 0x172a735c5cd1cc7) (w 0x195473186631cb2 0x1eec274855f1cd6 0x5cc5e18e5d1cc2 0xe8c340884b0ba2)) (q (w 0x35342f288451c76 0x1eee49c8c4710aa 0x132c542815117b1 0x1eec4248df908ca) (w 0x24e41d185e51c76 0x26ec70f41519a9a 0x28243eb85f90f77 0x54441f82790dde))) (q (q (w 0x2a1649c8d4d104a 0x2a142348b191785 0x20fc13c88851092 0xe8c41285e502a2) (w 0x387a0a8c9391a9a 0x31ec4b68a859722 0x1e847088c390c82 0x5442f987f30dde)) (q (w 0x25b42278a849723 0x5442f98c390c82 0x2d8e5b18e1e950b 0x37225e1c45b089e) (w 0x84457b4c478c8a 0x3afc3ae83451622 0x213c0b9869d064a 0x17cc5e1863b0c0a)))) (q (q (q (w 0x212454286e110aa 0x2e4441f81511ac6 0x153c2aa8e1e950b 0x17cc72688249787) (w 0x5d41a44e3b82a2 0x37e42658cc49cbb 0x2152730cd4d1092 0x5d472e8325180e)) (q (w 0x39ae08487d89cc7 0xf2421c89051a6e 0x11943f9859b1c3e 0x34de31b85150996) (w 0x37e473084651516 0x33dc34a8e3b1092 0x1fcc0a885f3104a 0x1f4c7318a851a9a))) (q (q (w 0x2a1412b882504f6 0x5460a88b91107e 0x272a3d0c6ef0f41 0x272e6a6818f07a6) (w 0x19c435e82e50695 0x95c7314a858be6 0x1f4c3f987a1107e 0x398469b4a8b84f6)) (q (w 0x25b46a688491bf2 0x1a540b78a851516 0x393413d8cf70fa6 0x95c3d0883f104a) (w 0x2152542c5f30fe6 0x21246038349064a 0x2122545ca851ac6 0x2e465428d6302e6))))) (q (q (w 0x110c3e985ff0f75 0x15a459b8d55082a 0x213c4208b8307ea 0x21545768a8b1a9a) (w 0x358c4248b91180e 0x2cde4e58845150a 0x124424983f31c0d 0x18ec3028c471a6f)) (w 0x14bc42784410abe 0x1c77 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(2,32040223829836485148057604),(3,161635055099923),(4,218259904036963),(5,17282053283485685419283165918626234387),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,360305563516649477),(26,7674638256168252850309),(29,118761216065669),(30,98967322140813),(31,1026937276964839565),(32,17614035677213385455411782785286946820),(33,7342691439533838475398),(34,59927746158624),(40,151043193563002863555249766407),(60,67),(63,936845490254913669),(70,7231902889799566033029),(80,67102983767830900373586054),(83,16979255381),(84,468430992672440327),(93,1153060608063275196),(94,155035032051733),(95,1062976521022120100),(97,155037179535383),(99,6980034645),(105,1013431976446238880),(110,14647097636781151133702),(115,38085074315868360040349718),(122,66498779337645340180627590),(131,51682885386247),(134,2951753796110950449160),(136,16980287575),(142,69827377856604),(144,1040455223477985476),(148,1126021967399051411),(149,1103503969262198971),(152,1153060609606852828),(153,4564057206446336809721012212007047),(166,1004423675800354956),(168,139100301369396),(171,127007754363015),(192,140202833838225),(194,1139534415682830481),(196,224307217989731),(197,216060880781411),(198,140204712976574),(199,125908847091925),(200,139103322087600),(208,1315079681447600132),(209,88255274473445787856699396),(215,101167217877125),(218,810742502202318980),(219,936845490791792785),(220,1026919682362613892),(221,1026919682631049348),(226,1324114368627269638),(230,95668787273862),(231,126455515504774),(232,4021768548371941965830),(235,2515281263461055152098503842873376),(236,16980222145),(237,9002997515050207035540),(238,1013431976244936864),(240,38386042690662957084099721668462919812),(251,1806001728584532012),(255,468429893160902701),(258,46733808074805),(259,2150185501824687082370019671310342),(260,50583239688245),(261,102266259734690),(268,139102516682914),(270,846764701010518156),(272,9445800424966601416864),(273,4685932409718678470677),(274,123708011618473),(282,1648378493358686257),(284,3355828239),(286,990910679573176468),(291,7969876198701979140116),(292,32038932580270973018013712),(296,77380661420849020724936866),(305,124809201172684),(309,936844940499099784),(314,779210706197250184),(335,6308946002),(336,846777897163456660),(341,139103322153165),(342,140754602934447),(343,9335151498367663227076),(344,15089914069593136472110),(358,32040297616812779986280454),(363,314468810276292576331453448254),(368,122602056712224),(369,1126004373065261234),(381,1031430430090764457),(385,1148555360443424943),(386,252569087675446006927650267140),(387,7181320245),(393,103915996954786),(394,6308978775),(397,563003285440045109),(400,2576168108166656024956687278940204),(408,1139537711398051893),(410,69825297276990),(412,626468994877572400713564594212),(413,436899747228983361),(414,1144045709878091962),(419,1148544913673683120),(425,563003285440143392),(432,80273342496835),(435,97315302416444),(436,1148541614803321039),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(444,1459212463857246212),(445,1459221259950268420),(452,472934592031678486),(454,53330676531260),(455,1026937276964839556),(460,1468220762757849094),(461,1468229558850871302),(471,15369674915),(475,972894630655205523),(489,125908511531215),(492,140203236540631),(494,15053020595190753755202),(496,923326993851793540),(498,53332488609824),(499,932334193106534532),(501,1148556458747240655),(502,986377388634980484),(503,119860593524899),(506,53332622811168),(512,76775497444672370961154222),(514,1099004218328096973),(519,9335065917328211648672),(528,38387453479846891496267846),(532,4361203391989789400602839052197981),(535,77380661294731738014687439),(537,628941247698974383220416757902),(538,8818579613909079687364),(539,139100905013300),(542,9408879932815751585954),(552,932341890627543176),(558,1031441426616467592),(561,8043721781721263382580),(565,123709488275664),(573,14351972260597132320786),(588,15101255815),(589,118761685901447),(591,990910679573102740),(594,3837377684774383362065),(595,9261364524272049627284),(597,3837377684773577949189),(598,7674728292422779461664),(604,55531511914501),(606,999917878962077846),(609,140202229817479),(619,140751247114413),(620,14757823148216879308818),(621,9372080965826292457557),(622,4612109407376003186714),(625,38387305919408949462474773),(626,8449478080004202184840),(638,126459139350633),(639,2515281265576933626857288125284398),(668,1765480330611507246),(685,125909249728676),(705,56631627399206),(707,130300517253180),(709,58279955439636),(710,3726688205987186515988),(717,981902929958592674),(719,8302034753247350751265),(720,3910970979345934680080),(723,129757741613220),(725,139103590449315),(726,2028451431028251208374657097023494),(737,1108012515215138985),(738,69826370871355),(741,130857387475110),(743,32947139582506186584784942),(746,15089936610131060293671),(751,1013430876867526816),(752,1013431976714739857),(753,6308946005),(754,968391029953470516),(758,1639378441399468076),(759,1639370194458083372),(760,1639378441399271468),(767,139103590523025),(769,1135037413527748780),(774,110621398517228527652814911),(775,1648386740299874350),(782,1148544913740849359),(784,1076487319165960318),(786,1144045712428351662),(789,563017030878896181),(790,129757741613093),(792,1153045214162182337),(794,2576128492272046993798198600974340),(819,1035953271506542656),(823,1126035163149123747),(839,232759024621578380412907995140),(848,127008962699471),(849,9408979014204362342453),(854,47834259169287),(856,57181517570055),(857,69823350931488),(859,77380587638366978658607266),(861,1153060608667254972),(863,46733271146546),(873,62871226962398830050476096),(877,1153061708313116862),(878,125355601207437),(882,990909028627644563),(891,1751936540138848260),(892,4612176961917619044372),(893,1769950938648330244),(894,1787965337157812228),(895,9445872510601273245915),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,1315079681447600149),(901,3252489),(902,932349588282925222),(903,3318025),(904,3350793),(905,3285261),(907,3350799),(908,25389877416323669033009156),(909,1013432523785158708),(911,3318043),(912,3350811),(913,3318049),(914,3350817),(916,3252517),(919,3252519),(920,3285287),(922,3350823),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(931,3285297),(936,3350845),(941,9335065932723052249140),(942,53330676531248),(944,9408708773487171616928),(945,37480611406061045989883948),(946,3318085),(947,633892402618402308011191599137),(948,2679109),(950,3252551),(951,3318087),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,14942268070955837972498),(957,14647120165776485146642),(958,14757800630218742456338),(959,32039854998555396720312336),(961,3318097),(962,60480052568102),(963,15052948535398095282194),(964,56631627014151),(965,9002970464309477908541),(966,8818525550919724179508),(967,123706333732928),(968,274855635860936928313903366196),(970,3318109),(974,1148553159809441954),(975,3318111),(976,1139536612759576738),(978,3252585),(979,80273342496875),(980,92368775725188),(983,1026900988382969956),(989,9335020888480307118132),(990,954843394345042004),(993,864771401797632064),(994,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(999,5192923324203904674262835413663904),(1003,1139540462057037993),(1004,810728206269186100),(1011,1842020080779714564),(1014,140204712960181),(1016,1153060606586519697),(1018,1148544913472413846),(1020,1031445275242807444),(1021,633901773380108966464039813282),(1023,1139532216055480488),(1024,59380540940324),(1026,68726255427661),(1028,140754602811568),(1030,8707894630472018731177),(1032,17114554581),(1034,139649251549247),(1035,119860593524904),(1037,47833453936662),(1038,7859141737249454276770),(1040,1153045214430666945),(1045,1031448024222597253),(1052,68726724976693),(1057,77077323039681759478710324),(1064,15503843494),(1068,4026966036),(1075,563003284097843253),(1079,1153060608197550268),(1081,1144032512986611838),(1083,1144040764491153513),(1085,140204712845487),(1086,8523595835),(1087,9445746396616225120463),(1088,1098979476296196160),(1089,74357461301979627019059332),(1090,9335065929424920166576),(1091,9408852905718483189922),(1093,1153060608667197628),(1095,9002979499002228670612),(1101,5838544903),(1108,17614238573116593933007782423428120580),(1114,14905541226988472623148),(1119,563017029469773901),(1123,490925348289396781),(1127,1031445275444158597),(1129,127002116546622),(1131,15503483006),(1132,56631157776391),(1133,1108012517094187174),(1134,69827377741886),(1135,51682885672982),(1136,468429892288651341),(1137,1747442840008957956),(1138,292768063928246304),(1139,1103494072113733764),(1140,5704745013),(1141,633902377916765230322947842246),(1142,1148541614467727558),(1143,5838733332),(1144,4685950410921437724716),(1145,8254898198),(1146,17046528094),(1147,51682885394454),(1148,4161183766),(1149,77380587498748243787415740),(1150,50583374045204),(1151,9408839395470833500310),(1152,9445602264933327044753),(1153,846776246486589580),(1154,123709488226454),(1155,9002984002601855647877),(1156,118211795656837),(1157,906210496653136089734894305340),(1158,1067469668241670228),(1159,1134995625105686592),(1160,106115691282594),(1161,495453140528439366),(1162,77378373754329416970027168),(1163,68725181653069),(1164,262472306053458114634320543810),(1165,65894058146399393546289284),(1166,1148557009576755388),(1167,1098981675520778292),(1168,1148541614803321025),(1169,1148547662855405744),(1170,2679079),(1171,1842018981268070406),(1172,1139544861513105604),(1173,1108012517094514854),(1174,1040450275608510614),(1175,69827377872990),(1176,572017632124526614),(1177,9408979010358152175778),(1178,1099005318041018564),(1179,47834460618772),(1180,1035953270701236276),(1181,69827377872958),(1182,139102718173331),(1183,68726725238869),(1184,122060287959175),(1185,69827176415297),(1186,69827377741889),(1187,1148544911525945506),(1188,9408979022453115945148),(1189,1035953273654026336),(1190,572013234078015492),(1191,869296994543542434),(1192,3557064724),(1193,12080472146),(1194,105015239254048),(1195,141304224088128),(1196,139103724535895),(1197,262470492037476332793191841836),(1198,1148557008570138820),(1199,9445872502353862238414),(1200,1098981675520925843),(1201,68723839246372),(1202,968383332164452484),(1203,2555846082366163931532538006831170),(1204,1153061708313141311),(1205,77380661308244735987212496),(1206,121510062096436),(1207,16912982123),(1208,563003285440184388),(1209,1652879341253935148),(1210,1153060607593390268),(1211,140754468577468),(1212,118761551667347),(1213,69219120699700039325655188),(1214,69823350833184),(1215,69825498669118),(1216,1153060608801546448),(1217,9335052421375286984858),(1218,77380587521269540660576461),(1219,46733808001044),(1220,9445881507353825247392),(1221,1153060609606820021),(1222,1144045712428294318),(1223,8523287566048020906046),(1224,14631444613),(1225,869295894495019144),(1226,8275485590897981956027835883208736),(1227,118761551667348),(1228,8449559153044570308740),(1229,69827377725500),(1230,122604070322241),(1231,69823350849574),(1232,74357940935341590908985522),(1233,414377898989232148),(1234,13540387581146570522690),(1235,274854729019115366590001463342),(1236,9445881522749001547998),(1237,32039670540121858879045636),(1238,1148553159339679906),(1239,1139514621721690274),(1240,3837386693624248025165),(1241,4026966052),(1242,32040223973969267557703684),(1243,572010484829143110),(1244,69827377856572),(1245,16980336855),(1246,1139544861513105613),(1247,76473634987712128386293907),(1248,57181517258799),(1249,4161183782),(1250,139100905914530),(1251,1148557007630278818),(1252,76774980764684476340158606),(1253,1139536614101778484),(1254,9445602264933595472032),(1255,69823350874150),(1256,76473634987712128990462130),(1257,1153027620231151792),(1258,9445881521099734106327),(1259,53332622934081),(1260,9445602264932790042685),(1261,539061437393782748522743209248337298997254),(1262,77380587606836832525107360),(1263,140753461969069),(1264,1035953268285317136),(1265,1148555905367113890),(1266,6308945990),(1267,1153027619828400290),(1268,7084360425569883127860),(1269,414377898519330836),(1270,9445602263833211363488),(1271,633901470964173111270768509090),(1272,563000536660975669),(1273,38387896237737305700835372),(1274,1153045214095073300),(1275,563017029805252677),(1276,81919790981188),(1277,4685909895568966672416),(1278,990895284665188492),(1279,5704687652),(1280,7084360464604760604757),(1281,563009333223923732),(1282,1148538315999994054),(1283,633894518238546095172650008724),(1284,140752992198832),(1285,563000536661000252),(1286,1126021967399051474),(1287,140202498285778),(1288,936845489248239752),(1289,46732801359908),(1290,4685968437415044956180),(1291,9408947485158948569250),(1292,69825297129510),(1293,626471413061253009550160543838),(1294,1148517422460141730),(1295,108311895253074),(1296,69825297104947),(1297,999903581619536019),(1298,123314344747336099095494722),(1299,9408965512754617868478),(1300,108308070047826),(1301,9999482902),(1302,10134659104),(1303,9445881522747994710178),(1304,572010484829167686),(1305,12819030054),(1306,3557081110),(1307,572014334193623110),(1308,1031448573777354885),(1309,29139205685253),(1310,292763115857379348),(1311,7674638263316085088398),(1312,563000534983155732),(1313,563017030140862524),(1314,1144031964371361887),(1315,1148553160883421371),(1316,1148557008704159797),(1317,990912327162527892),(1318,999887088206897294),(1319,1139534415548506272),(1320,311992929939422362203222278210),(1321,113260906021007),(1322,17614238573116594006839822205619388460),(1323,9002984003701568995476),(1324,140753461944496),(1325,4058752127208035762198),(1326,9003002018649833898131),(1327,141304223744096),(1328,1148531716178313370),(1329,135255434215631),(1330,8117540287063730061449),(1331,127008694296791),(1332,572010484829167638),(1333,106115557081250),(1334,1148555360443572417),(1335,9003042556540749717573),(1336,9445602263833815302289),(1337,314470321470415540720478142508),(1338,16980418723),(1339,96218610139281),(1340,9445746394417000456352),(1341,9445872500154570481824),(1342,9445602263833815302304),(1343,9445746394417134698689),(1344,1153045214095073440),(1345,563003286044188704),(1346,1139536611887161396),(1347,8781505959783715618961),(1348,119860593524843),(1349,76473007510094724819451936),(1350,846777897163235461),(1351,609136323132990187280387465298),(1352,1148544913472413864),(1353,1153060609606852796),(1354,53332488618049),(1355,9076811516241478590662),(1356,7084360440965059412075),(1357,1022420481855627428),(1358,9445872502352050094242),(1359,1022418282630906004),(1360,140753462108336),(1361,9335065932723455115348),(1362,127008761372838),(1363,936845490254913671),(1364,140753327890608),(1365,1031425481885761669),(1366,495453140528439334),(1367,3689691127350883926025),(1368,1071978770998018193),(1369,1153047412648550576),(1370,860289795288826018),(1371,8449478083853298245780),(1372,1139534415213011092),(1373,134155788370125),(1374,129756332163183),(1375,1139516821281816738),(1376,121510330744965),(1377,1040455223477338247),(1378,141304223498304),(1379,1076430136238858262),(1380,572010485164728385),(1381,13503588675189469765710),(1382,77380661402821424854696098),(1383,869296994543485073),(1384,218257487486980),(1385,9334975842585475760268),(1386,7822234720708013883476),(1387,9445872502353861918882),(1388,17593662578695),(1389,123709555245192),(1390,968371786755506323),(1391,14429888659),(1392,490942942623146004),(1393,1139536614907412668),(1394,792726454291169289),(1395,5838979091),(1396,507923),(1397,53332421550148),(1398,572010485097603104),(1399,1153045214430666912),(1400,454892702778163205),(1401,5839044670),(1402,1040457422299537541),(1403,37480611392548597437677612),(1404,8191210140627239051399),(1405,3689691126247949647876),(1406,140204712845505),(1407,1139531666433941652),(1408,8412683654553561759844),(1409,140204712960220),(1410,9003002018649834406069),(1411,77380661434362020106969276),(1412,1148536666665402575),(1413,1139529467276443853),(1414,981897982156210240),(1415,7674638256168252801157),(1416,8523227183),(1417,563003284902903825),(1418,1144034165945630846),(1419,9445881489759759892640),(1420,810727104273874977),(1421,4501446957881608413234),(1422,262474119405294048980687765580),(1423,563003285440167968),(1424,16912310332),(1425,32038895677780574549164076),(1426,38085074315869460290191404),(1427,8389484636),(1428,120960709206197),(1429,454899300049461268),(1430,68726054076475),(1431,68725651243067),(1432,9408965508355497582782),(1433,69827176046639),(1434,562985691710447648),(1435,9335083924574056226868),(1436,1648386740299874343),(1437,7084396500551491420308),(1438,37480722203628425615786028),(1439,37480722217145821701881905),(1440,1148524020469465248),(1441,110621398422651286210592814),(1442,1148557008704381135),(1443,127008492937429),(1444,119860794556561),(1445,1108007568553975958),(1446,1148557009711120606),(1447,127002116628567),(1448,1148557008100319422),(1449,1139542110049312935),(1450,292768063793922070),(1451,262470492295739762522475110406),(1452,563000535318634528),(1453,1153060606787821713),(1454,68725651284027),(1455,140200686092464),(1456,1004420927289540672),(1457,1139523969114079284),(1458,468430992873758767),(1459,140754468692149),(1460,262473817100029646078455365636),(1461,3837386691975785865248),(1462,1135029716073300092),(1463,1153061707843240112),(1464,486445941273698372),(1465,184724061036560),(1466,927853685505220660),(1467,20605184100368234123130393486312914948),(1468,9335178535360133562461),(1469,1139516821214609553),(1470,7181320242),(1471,563017030409134125),(1472,8523702366),(1473,69825297129531),(1474,30830818516475327010717700),(1475,141295700901952),(1476,1148557009711014095),(1477,1067410293204492356),(1478,141302344679488),(1479,130857387729111),(1480,9335083924572109963297),(1481,2990417),(1482,108864805675144),(1483,572024229395554336),(1484,563017030409003053),(1485,572025876515348512),(1486,108312969494662),(1487,9445804952206936891567),(1488,4021840609817492029444),(1489,1026940575633997924),(1490,562996688169050163),(1491,1148555359436914878),(1492,127008023158934),(1493,53330676514864),(1494,959382182505652317),(1495,21104030009139818081447655068085469228),(1496,5839167558),(1497,5839044627),(1498,572024229395554366),(1499,68916594074382001775902852),(1500,69826370846779),(1501,572024227247915055),(1502,9445602261634322284704),(1503,125909249466501),(1504,1153045214564941984),(1505,1004420928095289396),(1506,127008023109777),(1507,8412683654554367066212),(1508,1040457421158785193),(1509,140750441873570),(1510,4094124070),(1511,1013431976714698945),(1512,269902968788186869195566759980),(1513,33551602663459632861003820),(1514,9334899274795613192337),(1515,454899300049502253),(1516,8412688191693260423366),(1517,140203236565158),(1518,571992890025566240),(1519,140204712566957),(1520,981902380337037398),(1521,5838635016),(1522,15053110669932885622862),(1523,9408947493957323702462),(1524,21103644601263457654040081686669410348),(1525,50583642480708),(1526,4239536171769933726358021562695822),(1527,38388006931716396070641746),(1528,140204712960213),(1529,1153027620231151761),(1530,131400163344478),(1531,1837515932202229766),(1532,1040450275608494216),(1533,1324114369768120326),(1534,8449491592453157101716),(1535,16912310364),(1536,56629211316271),(1537,7969876220142590550098),(1538,1153045214564942037),(1539,9408979014198187532320),(1540,9445881518899099697314),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1543,1126003273486450751),(1544,1004420928631717972),(1545,103908211408928),(1546,468430992672546863),(1547,436895898266763281),(1548,106115355779234),(1549,1842008535035191302),(1550,6308945939),(1551,15101239489),(1552,8523395679381877997718),(1553,463922444504784918),(1554,1148538315932745878),(1555,68726725288027),(1556,1040453574210543639),(1557,8412688191692588777604),(1558,269901155104287026273338302525),(1559,9076838540037124849798),(1560,7674638263316085088392),(1561,572025878663061566),(1562,131400163369054),(1563,1139541010336301218),(1564,140752857964720),(1565,14462814842529937571886),(1566,8117490733720645304465),(1567,1153061709319676109),(1568,936844940499099788),(1569,51683154124822),(1570,76771438557433324471173196),(1571,69826371018817),(1572,2150190453584585924434242635448324),(1573,3837386693622905561120),(1574,139099160354837),(1575,1103503968993730758),(1576,549493036985049138),(1577,631423777755163390550354501794),(1578,572010485164728400),(1579,77077728904088974469177506),(1580,8117553797861740028052),(1581,98531513050719486512644174),(1582,222855202075917003446466691076),(1583,292766964148076561),(1584,1099004218327867565),(1585,53327656263688),(1586,99517077823622),(1587,140204712829121),(1588,140200551743650),(1589,9445872506202488479932),(1590,563003285842878496),(1591,1153045214564901024),(1592,52232909922324),(1593,9445877009802451091630),(1594,5839142982),(1595,436884902143975441),(1596,140753462198321),(1597,140751381332143),(1598,51682885287958),(1599,981901280825409620),(1600,9003002018649834406021),(1601,68725986992195),(1602,53330676203540),(1603,1153061707239112879),(1604,127008962683044),(1605,1013430876934627488),(1606,1148517422661386385),(1607,1153045214564942039),(1608,120960776315013),(1609,69823350931504),(1610,20771337617170997999964174930765987844),(1611,1153061706366836926),(1612,46732801212438),(1613,9002984002601856114836),(1614,32989308690452),(1615,8449491560009778503700),(1616,8302021240249244057760),(1617,981899631423553588),(1618,140203236540623),(1619,1153061709118496990),(1620,53881573187643),(1621,118761148940424),(1622,130857387704535),(1623,1076417492459208774),(1624,1153061707440578750),(1625,130857387614374),(1626,869294245227577508),(1627,1013431976446263389),(1628,1013431976446263501),(1629,1031443076219551892),(1630,56080931921940),(1631,1153060608667254977),(1632,495453140528439343),(1633,135802438254779),(1634,9445872500154771898583),(1635,9445872513900344877149),(1636,468430992873914404),(1637,9076798002144061571207),(1638,69823350849558),(1639,69823350874134),(1640,68725181521973),(1641,47834460635158),(1642,139103590695076),(1643,1139528366354497600),(1644,1148555359034204353),(1645,50583239294995),(1646,1153052360450580625),(1647,572025878663061569),(1648,69824827367477),(1649,1098996520874180756),(1650,9224385468831423414426),(1651,53327790481416),(1652,139102651064525),(1653,1040450275608019091),(1654,923334691372802184),(1655,5838782483),(1656,563017029335531597),(1657,127002116546625),(1658,67625804152854),(1659,102266461036706),(1660,140203236311206),(1661,314468809833471633322033012780),(1662,8523260552146838020148),(1663,1148541612991152304),(1664,139104060408001),(1665,69820151979125755559075862),(1666,563003285440069692),(1667,1135026966690889852),(1668,6308945982),(1669,633901773896676362166604251298),(1670,170161456337575601869779096912309474443270),(1671,15053110685878018891834),(1672,563000534513369133),(1673,47834259144711),(1674,7674777876554405118097),(1675,110016824845891427021455428),(1676,53332622835729),(1677,88255422209552704338296836),(1678,65894242622850078675615876),(1679,123709823844559),(1680,7859123705255805616180),(1681,2150190453584585937947240675246101),(1682,981897982155816976),(1683,32038969451239472898433028),(1684,1153045214564819104),(1685,9224371956932157210771),(1686,572025879535558743),(1687,563017029805154349),(1688,125908511531156),(1689,35738154803217),(1690,563003285574426644),(1691,262473514868597264271750602830),(1692,69826371084375),(1693,1013431976379072662),(1694,69826370846742),(1695,999903581619511438),(1696,2576128491667288936085707345477676),(1697,46733271195701),(1698,1022438075987951764),(1699,959359089606967428),(1700,30830043577577798159613956),(1701,1153060607593291949),(1702,139102583685172),(1703,7896165820435117408342),(1704,262463237744553761983627837444),(1705,1747451633954234372),(1706,17614096561584327188230061121174118446),(1707,139103254085719),(1708,2435051291319650533380),(1709,1008926177124515936),(1710,140754468847821),(1711,262470492037476332790507159556),(1712,69825901010991),(1713,139103590686896),(1714,1153061706232332450),(1715,139099495915604),(1716,1148555359436914881),(1717,247607957346947703477347958790),(1718,2576175536713549185944262510354485),(1719,119687567288493311217205314),(1720,69825498636358),(1721,5838979125),(1722,2150158270771006118239077111218180),(1723,540389003854550648213962006995134970904580),(1724,9999654948),(1725,9335043388883439091857),(1726,32040297760945562395926534),(1727,46732801130504),(1728,572018181947047958),(1729,1153061709118496958),(1730,6308945958),(1731,68723436593188),(1732,572024229798355023),(1733,6912925703),(1734,1108016365720846423),(1735,11073396756),(1736,549493036447842323),(1737,14647264289761727758386),(1738,121502545084448),(1739,122407539720160235898421252),(1740,76774980796219570276008071),(1741,69825498636353),(1742,9445746397715535364256),(1743,1139490979067232343),(1744,30830043654138991824912388),(1745,1819482839713095684),(1746,68725584339012),(1747,32947139744644019507281964),(1748,123616465476733269268643844),(1749,441403896880578610),(1750,572025878461669447),(1751,572025877991931983),(1752,1841981044291584004),(1753,68725584339004),(1754,31435797989182994966487072),(1755,123709555261636),(1756,16980295843),(1757,123709890871443),(1758,3763487110841554223108),(1759,477429394961874964),(1760,2069021205924720595483996020948996),(1761,68726725025851),(1762,139102583947432),(1763,1315106072478261252),(1764,69827176546369),(1765,247613700556247612757293187076),(1766,9408866404422468894882),(1767,11207614486),(1768,37935298805765),(1769,8302016736099391078562),(1770,1076480171736342663),(1771,8301904129064598519968),(1772,77378373745322217581068448),(1773,499956188252192790),(1774,9335034403677772824780),(1775,1947346557761475254684861759275012),(1776,139103322169537),(1777,7305658333200229924999),(1778,69825297096763),(1779,140203236565190),(1780,119688268305299409180672066),(1781,139103724937380),(1782,139103590449316),(1783,88255274419400942188396548),(1784,9445872482560639369376),(1785,69821590973803184872153170),(1786,68726725247027),(1787,2147663877),(1788,1157564204535513140),(1789,122106193749526506361020460),(1790,139103657287785),(1791,1112523264218669252),(1792,125351507075175),(1793,119688268305298858082418720),(1794,1099008066954502340),(1795,32040223973969267557703701),(1796,126459139391593),(1797,1819512527936544812),(1798,15089828512195668254741),(1799,1013416031178530978),(1800,1139536612759552162),(1801,32040260876468462656159764),(1802,1010196854899879905402200621122),(1803,1153045214564942032),(1804,1035947774888738918),(1805,563009333223759925),(1806,1148539963723554978),(1807,981897982156111924),(1808,125907236135081),(1809,32039928803546090067722260),(1810,14905446628856040955950),(1811,67623992074276),(1812,1135006070466060309),(1813,563000534983155748),(1814,140752589668572),(1815,9445881521098727366875),(1816,1067443828376248418),(1817,69825498636373),(1818,572024227046481959),(1819,2435145868011806728196),(1820,3837386693625120030727),(1821,2631732965976388627300049165405908601168994356),(1822,30830043577577798159638532),(1823,2150158271677774314969489882882095),(1824,32038969482773466383122454),(1825,140202833469609),(1826,15369609380),(1827,1139541010806202530),(1828,999917878962077875),(1829,33434671333086757764619469708935773142454114983988),(1831,135805055565988),(1832,4612140935321771057205),(1833,77380587606836832525205666),(1834,2535563671855448907461402672087084),(1835,38085074315869460290175015),(1836,9335178535360335151292),(1837,2555846079644937008643969332379670),(1838,436884902143983633),(1839,990912325283381388),(1840,1139531114328358964),(1842,140754602811585),(1843,262474421489161483201370275844),(1844,2150190453584585906418744278794244),(1845,7932910682650155450420),(1846,69825297342529),(1847,963875880353570880),(1848,15503482966),(1849,9445602257235134111805),(1850,37480611406061045989883941),(1851,37480611406062145702838309),(1852,9113637413006729183379),(1853,8781650092566125265031),(1854,436896998315532341),(1855,1148557008704118946),(1856,1148557009576755393),(1857,1139516821281841314),(1859,77379554472072916193575072),(1860,1139544861982810300),(1861,564564738657337358550276563076),(1862,9445872502354197463202),(1863,75564874335436931207626914),(1864,14905541226988338266156),(1865,140202699489448),(1866,436900846203306001),(1867,123709890871459),(1868,1139516821416157346),(1869,2150098845719558045365482201071620),(1870,1148557007630540963),(1871,2150158270771006118239079124811820),(1872,269902968640626434002379194434),(1873,9445872510600199127202),(1874,2251609936497372893390938084573223),(1875,936862535100989575),(1876,69826370871318),(1877,1148540514956050595),(1878,8191210148874247422097),(1879,123709689569413),(1880,1148557008704020642),(1881,1153048512092766342),(1882,9445773417113672024197),(1883,114362498449417),(1884,140204712960188),(1885,1139528917050818723),(1886,3579091739247865643031),(1887,8523726907),(1888,77379554490088964776173728),(1889,130300651741276),(1890,123709823836368),(1891,1013431426489106595),(1892,56080932184117),(1893,1824004582758588422),(1894,7969723103255637049476),(1895,2535563672762512274618840083185730),(1896,936857587298902149),(1897,14499438108649581494276),(1898,3210111805280430899204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d62478dd11369 0x26ec3f9878d1af5 0x37ec4ad478d9a9a 0x18ea6bdc25b04b2) (w 0x35ec3e984690f1a 0x2104623849501ae 0x116c651478d909e 0x26d43c686050c76)) (q (w 0x15ac2788c0b1376 0x213c4208e3b1b2a 0x2cdc2978aed1a9a 0x2e445458c0710aa) (w 0x21145428d631092 0x1e362c485f31396 0x31ec70f896d0dfd 0x1bbc7088c390c82))) (q (q (w 0x17cc542878d107e 0x2e7237fc6710fe6 0x168c2d281090216 0x26d657e88548f1b) (w 0x272e041808b1421 0x28461c0808f0825 0x2fa46aa81ff0695 0x15a442a84eb1706)) (q (w 0x28429285570ace 0x244c5b585c10476 0x21042ef884902ea 0xe741c88151109e) (w 0x212c1d1884d0b02 0x21141f887d30dfe 0x4240ec883f19d2 0x148450887d90246)))) (q (q (q (w 0x26ec2cd845b0bf2 0x2866a683a50fe6 0x13ac39e8be90a71 0x19fc5a645398ace) (w 0x1bf41bb8b70950b 0x21545768c0d167a 0x129429c8525150a 0x244c5b58c4b0c0a)) (q (w 0x5b40be88491c72 0x28443ec80b90142 0x7642908845107e 0xfc422d85f919d2) (w 0x213c42089bb0b36 0xe941c881510fe6 0x35341d1884d0b02 0x1f4c37f884b0d3a))) (q (q (w 0x132c3ad85728143 0x35344248df908ca 0x1d6e2348cdc8a73 0x20c31d8e3103c9) (w 0x18140de882504f6 0xe440a889130b82 0x35341d1884d0b02 0x28423486ff1096)) (q (w 0xf7c2a285388143 0x2f6229ccd4d1092 0x14e470f887f0a22 0x119473080a10dfe) (w 0x353442484cb1bf2 0x1aec0958c368a73 0x25dc70f850d1d46 0x2a1412987f3138a))))) (q (q (q (q (w 0x21543708d4d16a2 0x4ae6a688550aae 0x170625e89411cd5 0xf141b98d170929) (w 0x2a2e024807b124e 0x1af459bc3251825 0x42426286510cb6 0x5cc54587d9090a)) (q (w 0x14a429787b507ba 0x213c42085251816 0x14e4050884b1a9a 0x1ed634e86ff02a2) (w 0xbe40f68b4303fd 0xd2c12c8d549517 0x1dfc3a587b91516 0x15a45c187390e7a))) (q (q (w 0x1f4c13d89ca9517 0x2bb42b48a8b0886 0xfc4427884102e6 0x148450887b508b6) (w 0x17e46748845104a 0x5446a683f108b6 0x14e434e86ff1096 0x14942e0412b8256)) (q (w 0x4ae0958b628f6b 0x1eec09581d9107d 0xec3da412b9a9a 0x1bf45688ad88f6b) (w 0x238406d8c0d0efe 0x12e4294856b1c26 0x10dc5bd87d28f77 0x1fcc0b98171107e)))) (q (q (q (w 0x160462d44378a72 0x2ac45e28605109a 0x1bf24e5c4150952 0x182457480950056) (w 0x160462d8e390d92 0x1bbc4ee4a118eda 0x10fc32a8153107e 0x184c53184c51c96)) (q (w 0x1f4c508884d0d02 0x30343df876d1396 0x289427887171816 0x10dc3dd84e90abe) (w 0x21043da84c9108a 0x353425487f3109e 0x113c20a80a11096 0x1bfc29c81510256))) (q (q (w 0x195630b8a8482a7 0x4ac32a815310a9 0x244474741539a9a 0x394c2fd86530cb2) (w 0x1ed64e286ef1a02 0x1ed441f8e6d1515 0x212c3f9884f1082 0x13a41fa812b082a)) (q (w 0x1a7437f81510ace 0x1f4c04f81710a72 0x113c0508ab1087e 0x3534095865510aa) (w 0x1d9c1fa47bf8a72 0x316c377876b0e7a 0xc94321868b107e 0x1b44365884d063a)))))) (q (q (q (q (q (w 0x21043df86050c26 0x10540a884a9109e 0x3534095865510aa 0x15540a987678a72) (w 0x1f4a0a9c12b1a9a 0x157c4e587151422 0x14a43dd876d0e7a 0x21543b38437181a)) (q (w 0x26c45ec84b70caa 0x544254884f1082 0xf7c05086ff1096 0x2114236844f082a) (w 0x213429c8d4d08fa 0x197c095866914c6 0x154c54240a182a6 0x1834367412b8c2e))) (q (q (w 0x1a9c3c8892e82a3 0x1a1446e899b058e 0x10de03e8b0e82a7 0x12de2bd896d0aed) (w 0x14e607089ab0921 0x18ec32086e90c49 0x195633f8a168c1b 0x155c085833715f1)) (q (w 0x197e0b681710fa6 0x1172359c1730d65 0x127237fc07b0742 0x19445e1837d0a3a) (w 0x13241d284c1097a 0x12da38ac10b08fa 0x214a25bc5430dd6 0x3c469047678142)))) (q (q (q (w 0x2f0a3ddc7150f23 0x143c70f47bf8a3a 0x272e0858e6a9363 0x2f0a096c12d15b9) (w 0x39e23dfc7bf047a 0x272c2cd84bf09c2 0x1c541c287d90b82 0x13863df847d0fe6)) (q (w 0x194425f83851395 0x1efc23e84e10942 0x17064a2815289c3 0xadc15d82871d49) (w 0x17042948cfb1276 0x17a42e0852f13bb 0x266c08e80f90436 0x13a425f88531096))) (q (q (w 0x127c32886730cee 0x210442484e10946 0x128e3df847d109e 0x128a270cc150d99) (w 0x3441f644a38a26 0x11f42cd838509ce 0x313c25f8ccb01a3 0x128424f86510ca6)) (q (w 0x1efc23e87f30946 0x127c1c589ca8947 0x326c3df8651097e 0x128c28e847d0946) (w 0x159c0b981528717 0x128e3798a7882a7 0x139a2e0c50b1419 0xe2a021c49d0086))))) (q (q (q (q (w 0x142c72f438b8f76 0x1efe10883488f77 0x5cc1928e410d66 0x59c04d8b74941b) (w 0x25b40594a1182d6 0xc340a2814f02b2 0xcbc4888acf0112 0x5b40b9883f1422)) (q (w 0x31045354a858fe6 0x1fcc3c8808b029a 0x25c059414d82fe 0x9f40bf808b029a) (w 0x29ac4fe414d89d2 0xe2a4fec267159e 0x1f4412438b8992 0x48c04c87d90162))) (q (q (w 0x1fcc0a7814714d6 0x131c25b4a8b8f22 0x2a2a25bc38b10aa 0x215432f87f313fa) (w 0x5b425b88490716 0x21c4e58a8493fb 0x1e442ab89fd0116 0x5b425b88490cbe)) (q (w 0x5c43e9838b10aa 0x12de0b684b71092 0x127c329837d01a1 0x1c5425d87910942) (w 0x11f43f984c91696 0x155c1c588550cfe 0x346274838b10aa 0x30fa38ac2111c81)))) (q (q (q (w 0x94c4d449fd8dc2 0x2a1634886d91a16 0x35424d8c5031361 0x2a2e2c08b651c72) (w 0x27ea57cc0df1da5 0x87c55a49fb8a5a 0x3e408c421f85a6 0x37c0138950956b)) (q (w 0x8fc4b94a3b9476 0x34e446e81511bca 0xde2587c6850a62 0x1ecc2f64b438052) (w 0xf3c27d45ed8e02 0x44443644fb8a02 0x121c4d045019112 0x2d3633c8c609343))) (q (q (w 0x11a4e8c48313a1 0xf4209404781de 0x11c427784dc807b 0x140c287881689bb) (w 0x8cc1fb895a96a3 0x2d741a583450d5e 0xb1c2e74b6396b2 0x191435386ab0b9f)) (q (w 0x34246c284b1046e 0x24945fd4b658206 0xe7c745439b8736 0x3acc54e8eb510a2) (w 0xc2c37887ce924b 0xff44d247cf8306 0x1a144cd86a91216 0x108c34286ab09a6))))))) (q (q (q (q (q (q (w 0x15ca485c93b11ba 0x150c23286e71d8e 0x2dd6264847d1612 0x1e2c5c8c67b0fe5) (w 0x202c5e1c38d10ce 0x2dd674e881f16ea 0xc741a2816d1311 0x2e424c4c6e70fee)) (q (w 0x26243c5c78b05de 0x2f0c4058465099a 0x2dd44038d9f103e 0x64009801d063a) (w 0xe7447549898fee 0x132c2b98e970c2e 0x2dd637384650a86 0x19e41548a1f0b51))) (q (q (w 0x65c063846f09fa 0x2a2a50fc1990326 0xaa433c880f09fa 0x388c06b80db01c2) (w 0x2a0c58f83530832 0x202c3ae817309e6 0x1fcc50f87c916ea 0xb9417482ef05e2)) (q (w 0x640098197003a 0x204c40c87fd0326 0x3a5a3fec6c111ae 0x8437381811012) (w 0x95c0b9816f1016 0xc743fe8343068a 0x1fdc00c8013003a 0x124a0c0c9891006)))) (q (q (q (w 0x274423683ef198e 0x1f240cc81970cde 0x740098019014e 0xb944bb8eba8333) (w 0x66433a87f310b2 0x1b843e4867f0256 0x207c0538691189a 0x744c488030302)) (q (w 0x244a0c0c0190026 0x3b520ccc5831672 0x23bc15d8df700b6 0xaea337c10315e6) (w 0x1ff60818af30b6a 0xae240cc10f0689 0x125a4c4c2b717f6 0x32bc36f45398a72))) (q (q (w 0x25ca4e8c6830c86 0x1aa250fc2351622 0xd0e17883430426 0x2ce646e823f125d) (w 0x10fc031824d0399 0x4940b440638b96 0x9363748e64839b 0x1e42551c5111545)) (q (w 0xa3c096479181e6 0x26f633889bc825b 0x4820c2c5190309 0x154c21741218996) (w 0x170623f85c0885f 0x1ada54ec6ef1539 0x1bbc72946b794ea 0x220e34088829723))))) (q (q (q (q (w 0x17b2475c55311d5 0x175c2e745ed8bae 0xe6e02d839a8b9f 0x374a5e1c5d917a5) (w 0x10242004bc587de 0x2d561918b548803 0x2fb25e9c1f31c7d 0x65c0f044318862)) (q (w 0x16b61b185ac83c3 0x380a5e9cbd31aa9 0x174471c4be9964e 0x2d8e5938b6297db) (w 0x8f2545c5d11515 0x17444604bfb81d6 0x2acc70f4c379192 0x1bac23282791012))) (q (q (w 0x45c5578cd29567 0x24dc237849307f2 0x38ac2f3862c955f 0xbbc1b9848f1c36) (w 0x35c4b782a8891f 0x23524b7c0a7126e 0x12446f4886919e6 0x334c1c883951bce)) (q (w 0xe5603c846f014e 0x30fe46a8e430625 0xa9c3f382bd0729 0x1ec406b80e1124e) (w 0x16bc2c485d30f4a 0x2d340f0896f00f2 0xdcc0638585177e 0x24dc33c81ab1792)))) (q (q (q (w 0x26e20f0cbc906e6 0x14cc39e439585ca 0x3106764885492df 0x178c45f853112dd) (w 0x29c429884f0d0a 0x27924b7cec900f2 0x379c21e83910a4a 0x7842d788d71882)) (q (w 0x174c3d681e112de 0x7862d780c70b12 0xf62fa803d1c89 0x1eb605381e11075) (w 0x12442498b271c0d 0x1ce43d585d292df 0x2a662eb8a988f57 0x24327828119f9))) (q (q (w 0x1e42d785891bd2 0x11bc24889530d0a 0x24fc2f38e048013 0x16bc5478b1d0ca2) (w 0x2a3e2378daf0b0a 0xdcc54785310f55 0x16bc2c480c70012 0x254c34288bf00f2)) (q (w 0x2f3a004c46f1b5e 0x1494298896f09d2 0x13bc51447ab88de 0x243d58b1d151e) (w 0x1a1445f89531b5e 0x16bc2c4846508de 0x260f080a71076 0x24d2031c39f00c5)))))) (q (q (q (q (q (w 0x196c094493586fe 0x35f402483ed185e 0x149443287f70722 0x11bc2f18cf318ea) (w 0x1a1445f84d10b5e 0x25bc274846f1b5e 0x1a1445f8daf09a2 0x23d458e495388de)) (q (w 0x23d43d5895291eb 0x1b042d7846509a2 0x11bc6d78685117e 0x18e309806292a7) (w 0x2c341928a8905ad 0x23d429287ab00c6 0x1e436085af08ca 0x11bc6d78685117e))) (q (q (w 0x24fc10d8b0e80c7 0x254c03183db1b66 0x2efc49a87ad1b5e 0x162423780090cf2) (w 0x260f085850b5e 0x36cc49f8c2d17d5 0x18e23783cf09de 0x6c00a836d1bcd)) (q (w 0x20f21edcb15003e 0x7842c283db194a 0xf21edc00911ae 0xdfc49a86790a2e) (w 0xf60f0846507b6 0xf6e37386971c5d 0x124c3238d13124d 0x14dc27b8cf10f46)))) (q (q (q (w 0x178c669841d188a 0x2354446846f0aba 0x385a3d6c103014e 0x20f24a9c5070a7e) (w 0x784004803d07b6 0xf626887ac8013 0x21a45c6890f140d 0x36fc19280d71c52)) (q (w 0x2334464883b0ffa 0x29c063855d103e 0xe5c49341e18012 0x219443183dd1b7e) (w 0x1ff42ec82d6940f 0xb5e06383251b92 0x22fc29987ab140e 0x78434285e319a6))) (q (q (w 0x1624232803d0206 0xf603c84d10012 0x16d45038ba50571 0x107423780c710c6) (w 0x7862f1810319a6 0x33bc6ef80e1155d 0x178c06385b5072e 0x254a503c10319a6)) (q (w 0xf601e86e708ca 0x19ac1458b4d0415 0x30fc33c81ab0552 0x28a640f80d71c52) (w 0x2a3e05388cd0b15 0x89443483250ff9 0x29c063883b1c52 0x29c00488c9151e))))) (q (q (q (q (w 0x390c514858a8ffb 0x233441d87fd11aa 0x18c3d6458b814e 0x1ff62c585890dce) (w 0x38c435822510a9 0x232c4688dbf140e 0x18c03c80090aba 0x2aca514c58b0b12)) (q (w 0x36fc3e182fb01c6 0x5400d8a070416 0x38641f7801f1512 0x15745148e431012) (w 0x30e403c803d0012 0x18c23286410bee 0xf63fe85890b16 0x2fa20f0c07903c1))) (q (q (w 0x5bc3d28b551bd2 0x107446287e30ba6 0x40c2f18c75140e 0x784031846f018e) (w 0x18c03c80090aba 0x9e413d85890b16 0x2e94733403d807a 0x16d407080db0572)) (q (w 0x31c0318cd31b7e 0x2f3a3d2c10308de 0x20dc3d247fd8a4a 0x162401e87a5906a) (w 0xf603c858b0012 0x34523d2c0790f49 0xbc46994a0784f6 0x1eac61a8aa09453)))) (q (q (q (w 0x2a2623286f304f2 0x1e9454482d703c1 0x162403180790012 0x162c6d78685117e) (w 0x882004c03d08de 0x232c49d831d02f6 0x30dc1ef83eb0c06 0x18142328641014e)) (q (w 0x31c70482791542 0x178a01ec6f30012 0x11945e781e18a4a 0x382413c8641081a) (w 0x119406386f30012 0x8a467f86248b17 0xf42c5860303f2 0x2a842328641014e))) (q (q (w 0x240638e0904f2 0x39cc15b403d8de6 0x212c081828111d2 0xf42e88187044a) (w 0x31c70486f304f2 0xdcc75b403d8012 0x334c1c88937022e 0x5bc04189e083f3)) (q (w 0xe4470484ad078a 0xef42cf8118844b 0x100401f458b80de 0x1b9c13d8a77016e) (w 0x5b40b7857913c2 0xf7201fce0908ca 0x13c4938dbd1c02 0x13dc2c5803f0232)))))))) (q (q (q (q (q (q (q (w 0xdcc24884e909de 0x7e407080db044a 0x237c1b2841d0a4a 0x1194237848919a6) (w 0x2461b803d0cce 0x2faa01ec0c7014e 0x13bc49f80630b1e 0x40c01e403f818e)) (q (w 0x18e2a5843c807b 0xd1a112cbef12dd 0x27bc6ec4365928e 0x100632085fd030e) (w 0x886110831d11a5 0x29c11084010c05 0xf423286410012 0x886379827902f6))) (q (q (w 0x207c6f98e970ff9 0x9e45048221032a 0xf4232846f014e 0x13a45f742218de6) (w 0x23d429287ab179e 0xfc3428daf117e 0x29c06382211076 0xf42d7846508de)) (q (w 0xb5c43042218d82 0xddc49b42d78d0a 0x100608087e7124e 0x33ec2f5810d1371) (w 0x15408c81770446 0x334c0fc8d7d009e 0x1c943c084470802 0x33cc43283dd0e7a)))) (q (q (q (w 0xfc6d7880500f2 0x16bc232846f0aba 0x21a202ac221007a 0xf4053805519e6) (w 0x21e416b40558442 0x29c11080551182 0x90c2e440558012 0x43633e866313c6)) (q (w 0x277c08681e1194d 0x230c30886e7068e 0x15446b800908ca 0x152c6534009807a) (w 0x18443738347021a 0xf402a88d708ca 0x88e0b7834883f3 0x7e446a803f0f59))) (q (q (w 0x178a0fcc0a700aa 0x2344237855d12ce 0x2354402803f111a 0x2600480a700aa) (w 0x2430886e713bd 0x26232803d03f2 0xbcc4dc82171365 0x299c1bf8bc4807b)) (q (w 0x1aaa02ac1210d42 0x2252090c68709a6 0x3fc49341f9814e 0xb5e08d81190487) (w 0x24604885fd0825 0x2172200c20f0b31 0x16a2223c85b0012 0xb1c15b4579870e))))) (q (q (q (q (w 0x1614495458b8592 0x1bc46f8459f8d02 0x29ac044814a8bfb 0x31aa3d2c3331222) (w 0x3ac52e47ab8dda 0x1ff62da8b848f5b 0x22360538111112d 0x386247acc711231)) (q (w 0x2234452444d889a 0x15d2495c545111b 0x14640be89bb089a 0x14ec70c444d911a) (w 0x1136446844d0a82 0x1134495817d01a5 0x1134265888c889b 0x24ae20e8dac889b))) (q (q (w 0x259e20d8419125d 0x5a24f0c2ef0695 0x29340918145043e 0x29de6b3883a94bb) (w 0x3b02544cd8f03c9 0x101c5ec4a8f8a7e 0x144c6484aaf8782 0x2ba4167864e9567)) (q (w 0x1c0437b82870182 0xbc10b8d1b0e4e 0x2c3e2c08cc916e2 0x3392069c0d30b35) (w 0x253c0f14b1d824e 0xbee15e81ab05f6 0x24c24a7c1710fd1 0x28dc2968b858b76)))) (q (q (q (w 0xb3c6874ba58206 0x7bc18f8e40979f 0x137c2914bef83ea 0x9d2291c14b02ca) (w 0x35bc60142758112 0x1bc01484f10dfa 0x46c24980fd0202 0x233449b8373022a)) (q (w 0x1224267846f1112 0x3f600488b70952 0x16420b84eb16ed 0xfd42b488df0ace) (w 0x11bc44488cd095e 0x1660708009116e 0x1f9c6d483050231 0x14ac293899508de))) (q (q (w 0x3f407080db00b2 0x22dc2378889119a 0x154468340598012 0x29ac30c82ad14b2) (w 0x207c5f9827d049a 0x21a40b887e9066e 0x2445b805902e6 0x1640b988690dd2)) (q (w 0x235202cc009116e 0x2445b80591c66 0x334c2da839a80b3 0x31c0828cef15ce) (w 0x1a5c2a886d881fb 0x4163748b6e8203 0x3a6a182c50b0ff1 0x8d21cdc0791476)))))) (q (q (q (q (q (w 0x8d60e287350f82 0xb2c5e685c5176a 0x2ed450f44af95ee 0x1a1449d82e9099f) (w 0x8442578211064a 0x1e450680ff0736 0xc94574897d1622 0x2dc21cdc1730d66)) (q (w 0x312c4b944af8ba2 0x35c698884b0332 0x213407c8391022a 0x10645a388ff0976) (w 0x2d645ae85670a4a 0x215433f85e513d2 0x34423e838b0992 0x21140b9833f109e))) (q (q (w 0x1f4c0bc8a068b6b 0x17161f88b131c3e 0x2f4c3ba8e0b0eb9 0x149c22088110b8a) (w 0x2d742b3856b0832 0x5cc420884f16b2 0x16d44238825108a 0x281c0458e1e8b6b)) (q (w 0x20c2348179016e 0xd2c12b825b0fa6 0x213c3378e0b05e2 0x387441f80a110a6) (w 0x158429587751022 0x210442787f30a4a 0x214c27a84ed104a 0x211406888470142)))) (q (q (q (w 0x8ac208860284b7 0x17ac0ff89b88457 0x17162968b388823 0x1ace2c08a7309c1) (w 0x1cd65a58a2d1a61 0x272c0e68acf0069 0xcdc70f8a110136 0x147428587d30aae)) (q (w 0x5b425b817112da 0xd61c588550fe6 0x162c25bc5d50f81 0x66448985830436) (w 0x274442586ab0d4e 0x34442783370e6a 0x12ec1c88b4b01f2 0x215433f847d0992))) (q (q (w 0x17945a3884d0716 0x155c2b3856b0832 0xd41c5885501a2 0x1b9c60240358ece) (w 0x179639c88e28bab 0x1cfa39ac173163d 0xe42ad47e79d96 0x1c62471c6691332)) (q (w 0x34bc5e849379766 0xf742f7893e92e7 0x1144dc47b78f6e 0x4742e786aa932b) (w 0x1bcc41045cf8d0a 0x27462fb8aa89043 0x27a62b384f30ecd 0x772503c4e91d85))))) (q (q (q (q (w 0x13345594a0d82fa 0x287e5b1856a9423 0x1a9a516cdf71ccd 0x2ace27a856507ee) (w 0x1176234808308b9 0x2a9e13e8469154d 0x211a573c3230e01 0x2ce6424838b169e)) (q (w 0x2d8e1c48ba518f9 0x14b459c884d0206 0x2ce6424838b108e 0x13cc192832b0b9d) (w 0x11a458c856a8b9f 0x20fc13c863b0882 0x1f4a58cc8251092 0x18e43ad82571cba))) (q (q (w 0x179c58c833f0dea 0x173c49d8605023a 0x214c59c884509e6 0x212436088250142) (w 0x118e22b84628b9f 0xe441c98cf91099 0x40c6c284b5037a 0x21242e788550a56)) (q (w 0x226c6fb8db09633 0x20fa59cc1030232 0x300e2da8b6f9c3a 0x1fcc59c83dd122e) (w 0x21544128841109e 0x14946368b190b9e 0x353442988490ace 0x249c6014b398952)))) (q (q (q (w 0x226c59c844507ba 0x31b408c81150a4a 0x210442787f30ace 0x2c642e78855104a) (w 0x353442988490206 0x5cc5b24b198952 0x21244278b190ac6 0x2c662548d4d10a6)) (q (w 0x15ac292817316dd 0x20943f98b190aca 0x2c6642485cf10aa 0x3874231814d1c3d) (w 0x5c441f87d3049a 0x209442487f302e6 0x5362e788551022 0x226c38c825b1839))) (q (q (w 0x53408c81151bee 0x40c58c84f3108a 0x214c2e788551082 0x53642484a91a9a) (w 0x26d2126ca230fb1 0x96e0a688470b9e 0x9dc21b89cb0499 0x197c22087d3066e)) (q (w 0x155c2b2816d02e2 0x96c42984f31506 0x20944248035108a 0x53442385cf10aa) (w 0x9360b989e8806b 0x93442280d10acd 0x212401a883f02e6 0x214a01ac14d108e))))))) (q (q (q (q (q (q (w 0x211406880a10b6a 0x53442385cf10aa 0x2fb2068c849107e 0x312437e87b70c96) (w 0x2d645ae8be90e82 0x93671180db01c2 0x314c30287851929 0x211c33f8841109e)) (q (w 0x1fcc62b884d029a 0x14942e78855104a 0x7045aa80ff006a 0x179c62b884d049a) (w 0x294407080db127e 0x1cd422084191c46 0x213c3f984f306a6 0x173c42a88251082))) (q (q (w 0x5cc01a8525029a 0x1d9c424883f01a2 0x19fc3f9879c81a3 0x173c42a814d108e) (w 0xd606880350a4a 0x1fcc56640d192d2 0x19fc01a85430dce 0x7ac02f81ce829b)) (q (w 0x93613781a703c6 0x132c54b8aaf0ae5 0x24e4489839108ca 0xafc0a6824d1096) (w 0x186430286e7104a 0x213433f80350a86 0x30141be8842829b 0x26c423284cd086a)))) (q (q (q (w 0x5344238009108a 0x53601a86e70c2e 0x1d6c12b82230fa5 0x1b9c06888251542) (w 0x34641f814d006a 0x181c08e8dc31ca9 0x24ec2f383430c12 0x5bc3e9414d8d0a)) (q (w 0x209412b827b12fa 0x53431d4223907e 0x88c050846510a6 0x2104427838b108a) (w 0x2154192884d006a 0x2bca0a6c83f01a2 0x214c49d82239bb6 0x9364238d4d0206))) (q (q (w 0x534302893b0ecd 0x34442a8325049a 0x269a068c83f109a 0x7c45ae84f709de) (w 0xaec2658c28829b 0x108c0a68bc30476 0x24ec1a1854511ba 0x234c423838b108a)) (q (w 0xc9405088530d0a 0x20fc01a8841109e 0x2152050c0d10b5e 0x209406880a100c6) (w 0x3362031c0350fe6 0x208442240a18d2e 0x34603180350012 0x211a0a6c0350e36))))) (q (q (q (q (w 0x1bcc0a680d1191e 0x26c2068c03500c6 0x2442284cd0c62 0x34401a80630de6) (w 0x9362658a7e829b 0x18c379814d108e 0xd6068896d006a 0x15ea031c54b1419)) (q (w 0x132c06940d18306 0x40c6c08d84829b 0xe2e376898084b7 0x18f221ac7a11ac5) (w 0x10de2fc86bb043e 0xd6c4038e470d75 0x118e417831104f2 0x67c47c80ff16d1))) (q (q (w 0x105407188a713d6 0x228c35b8a928b6b 0x141428a8ddd0b6a 0xc74448846309d2) (w 0x20bc188827906b6 0x14441998b9088c7 0x9e41ad84630ce6 0x118e4038311105e)) (q (w 0x103e01a840f105d 0xd922dac41d0b79 0x15b421b436588ca 0x2d146538be10ade) (w 0x201c0c683db0c22 0x14545f044378d22 0xfe44fb456d8a0a 0x173e4038a6a8adf)))) (q (q (q (w 0x18c629e854717c1 0x179231ec0fb1891 0x16145a6465f8062 0x185630a8a868e37) (w 0x1a34143832905a1 0x1b1c3a08bce8ecf 0x1bb44c242cf859e 0x7e608881f88d8f)) (q (w 0x3523c2ccdf1185 0x82c3d7847f05aa 0x26c04c80971746 0x82a16ac80f02c6) (w 0x2645d185c105b2 0x224407809b02ba 0x6f46c2415d8116 0x29ac17e8acf04aa))) (q (q (w 0xb664078d9b10c2 0x34b45d188111185 0x2e8a21cc6050872 0x1f6640887d38ab2) (w 0x7e4460843905b1 0x5a43ec88c30a4a 0x21c09e82d502ba 0x22c09a81790112)) (q (w 0x14fc2a48ba285b3 0x1fce0858b008873 0x10e445782d91146 0x5e416a815d02d2) (w 0x4f4043808b0112 0x153c5d14135826a 0x337c460413d8aaa 0x4f4451815d83f2)))))) (q (q (q (q (q (w 0x77216ac439115e 0xb941c688af08ce 0x218446182d510c2 0x4d418e891118d2) (w 0x22c0448179101e 0x2b6056843e826b 0xeac125825300da 0x49c085801b02d6)) (q (w 0x5e437281490f5e 0x4f404c8135010e 0x1fcc0b242d98116 0x5e409e82d9026e) (w 0xb6604c80870116 0x2e8c4578a610f09 0x142c28981371182 0x115409941378a3e))) (q (q (w 0x954057843e8267 0x366c057c8c30c46 0x1a40338133115e 0x1ebc00d815500ba) (w 0x5e404c81370dca 0x49c0458087026a 0x18603080ac82ab 0x184036842b0169)) (q (w 0x5ac1258253048a 0x1ebc093801b02aa 0x5e409b86e50292 0x26409a80870116) (w 0x292a056c2d91146 0x57445741378a16 0x2b43ec84391186 0x2b604582d91146)))) (q (q (q (w 0x556634855902d1 0x337c451812d178d 0x228a0aec12502ca 0x230c0ae813d19be) (w 0x144c46088af02aa 0x82c09281490a3e 0x21c044880f015a 0x4d409b8ba30136)) (q (w 0x20ca056c08b02f2 0x20c419412584ee 0x10b40bc8125016a 0x4d409b8ba30136) (w 0x2b4430808b02f2 0x19c21880b48293 0x48c0aac7af00ba 0x7340b4816b159e))) (q (q (w 0x2b443089110292 0x203c09b8ba30136 0x21c045808902f2 0x79416040ad826a) (w 0x2240dd813506aa 0x333c430806700ba 0x3cc01a87d91186 0x25c0b4816301f2)) (q (w 0x5e404380eb0f5e 0x49404580ad025e 0x3e44618ccf10c2 0x5e40b481630fb2) (w 0x3cc01a812f0116 0x2b407587af012e 0x3e447c4125810e 0x22c0bc82d502ca))))) (q (q (q (q (w 0x25c0798035025e 0x21c05680eb0f5e 0x230c4888861063a 0x224407812518d2) (w 0x4f40f088a2815b 0x49605688950116 0x48c56781551745 0x5a40e6816b024e)) (q (w 0x494043808b02f2 0x4be40780891222 0x1ebc34d828f05c5 0x25c5d1820b14d6) (w 0x2444097809b0132 0x21c0458089101e 0xa3c0a182e2825f 0x82c3d7869b0252))) (q (q (w 0x26c04c80971746 0x21c0458089101e 0x29a40574135824a 0x19c4518133115e) (w 0x1ebc085805d00d2 0x48c10580f91746 0x5a40e6816b024e 0x2240bc880f026a)) (q (w 0x2b444a80870116 0x38cc4514069824a 0x115403688af0216 0x91403080b50856) (w 0x230c105833d0496 0x1b32030c80f18d2 0x1a1422a843f0c0a 0x29c71988c1115e)))) (q (q (q (w 0x36644e4810b1146 0x230c18e80610406 0x22ba030c80f18d2 0x230c057ce330012) (w 0x1a463480ad112a 0x42c451880f0112 0x1845d1812702ca 0x2b444a808b02f2)) (q (w 0x224034812f024a 0x42405788a280c3 0x1843d7812302ca 0x21c056889502f2) (w 0x1a463488c3024a 0x139a030c80f0112 0xb7c16d80d5027e 0x2e8c10587af090e))) (q (q (w 0x26c04c809702b2 0x494034806102b6 0x203c044808b010e 0x22bc18d88c080c3) (w 0xb7c0a58b1d0a1a 0x2444105886105a6 0x2640308179101e 0x179c353406982c2)) (q (w 0x1a144ff819b045a 0x218413883371186 0x50446088af0636 0x184274850d1b76) (w 0x3ac44a80e9006a 0x1b342118bd0810f 0x21e445e862b11ba 0x1a0c43089f109ee))))))))) (q (q (q (q (q (q (q (q (w 0x34ac3d288c31182 0x8340438a0f1306 0x203c5d184d100d2 0x26c18e812302f2) (w 0x3ac44a80cf02c2 0x104a034c0e9006a 0x2dc1058229077a 0x52c2ba821f05a6)) (q (w 0x6e2043cdbb08c2 0x103405b822d0106 0x1e945358acf0806 0xc6c4308911065e) (w 0xd40308179101e 0x23044e28ad28113 0x1a404388af0112 0x203c07580e9112a))) (q (q (w 0x26c091806102f2 0x2252034c1610132 0x22bc28e80878636 0x21a04bcdbb0117) (w 0x230c04b8ba31022 0x218446088af1336 0x27142748dbb006a 0x51c172831314d6)) (q (w 0x26c04c8069028a 0x48c0308179101e 0x100c2168ba280d3 0x51c10f84df0166) (w 0x228a043c80f028a 0x10e409e8523014e 0x22540bc816500c2 0x23041228088812f)))) (q (q (q (w 0x100c29088af0166 0x21c0a080970a2e 0x22540bc806102ca 0x25e0b9811a8113) (w 0x25c45784610871 0x218405880b300de 0x2240a587a5043e 0x21c06b80eb01d2)) (q (w 0x5e4407806902ca 0x36ea034c12300c2 0xccc535408788aa 0x21840b981188113) (w 0x1bc04388af0112 0x29740a380b10166 0x56c0af80c9043a 0x5e4407806901f2))) (q (q (w 0x1f4a034c12300c2 0x39f444a408789be 0x2e8c1898811006a 0x21c0b4809b0132) (w 0x304a043c179101e 0x3ab4189408982e6 0x39f44eb80350a4a 0x230c043851d112a)) (q (w 0x5e44078089064a 0x15240b4408789d2 0x21c4578dbb0136 0x32408481471146) (w 0x1a4091806102f2 0x36ec0458ba2810f 0xd404d816709be 0x2644e288c10626))))) (q (q (q (q (w 0x203c0bc812302c6 0x152c4a288c28117 0x3ac44a831b115e 0xd4460808b028e) (w 0x149404c8313138a 0x203c043816702c6 0x1a4091806102f2 0x137c2018ba2810f)) (q (w 0x2cc064842d028e 0x264133816902c6 0x203c043886114d6 0x1a4091806102f2) (w 0x22e47e88a2810f 0x280c5e889670ac9 0x155c461849308e2 0x22f452082f30116))) (q (q (w 0x2e8c1f8852510f2 0x36ec29088c1115e 0x3ac04d8ba3112a 0x13a426f803501ae) (w 0x240c0a2816702c6 0x1a4043821d0296 0x18603081790246 0x279a034cacf1201)) (q (w 0x1dbc1cc4087977a 0x22ac02c889c8117 0x13cc25c8b68812f 0x2b627984928133) (w 0x27ba057c0f1120d 0x14fc58e40b186a2 0x23745598cfa8167 0x2b7205bc685007a)))) (q (q (q (w 0x3ac0918b4b0cc2 0x2e946c240c98212 0x270412040cf8a5a 0xcac11c86090382) (w 0x4be51d8ad0824b 0x18240e08b110481 0x2592099c32b0472 0x4a634b854d0252)) (q (w 0xcb409ac2eb10b1 0x1dd4733875901be 0x191423a83931566 0x35cc2588c1d096a) (w 0xa0408182b90382 0x4fe1758b2e827b 0x39d20a0c5130aed 0xae415b858b046e))) (q (q (w 0x5161fd8ba08287 0x344471586af0b2a 0x290432280e50922 0x51e14084f31486) (w 0x2e820a4c04915f5 0x280c24b80330b2a 0x8dc734415592a2 0x56614088f90572)) (q (w 0x56e0998d8912b5 0xf020aec50f0479 0xf94709415f8742 0xf746b78e9482c3) (w 0x59c21d816282cb 0x5a61428d9082c7 0x29fa0dcc40d0c05 0x6ee26584650de6)))))) (q (q (q (q (q (w 0x20b20e6c27309ad 0x38c4f541e18012 0x22b4004889e8407 0x179c1b9862c843b) (w 0x200c0048806843f 0x2f840048c7e8453 0x576266815c845b 0x8e64528009112d)) (q (w 0x24ba11ec31117e5 0xa72120c52f0c16 0xbcc4dc8245842e 0x11245c985ee8497) (w 0x13a43fc425387ee 0x21445d48be084ab 0x9c62cd84c484cf 0x228a139cd571141))) (q (q (w 0xfec5a1428583f2 0x2eba16ac8011992 0x37c6ba42d989ea 0xb7e1738d4285b7) (w 0x35aa197c9a1003d 0x34d219ec29901b2 0x191c315435181c6 0xef605388a08757)) (q (w 0x1d021f2c5190d75 0xeac14c43fb85e2 0xea42aa84c48757 0x145c2838014881b) (w 0x14342908c7e8827 0x184c1d485ca8857 0x10b60778ad48753 0x10c60538d3500b1)))) (q (q (q (w 0x216221cc5271885 0xc7c59a443b85de 0x172c6ea83c88893 0x6f46104455878e) (w 0x333c4e780f908c3 0xef61de889288cf 0xdb20edc47f03b5 0xea243c4131b76)) (q (w 0x5468e44939d5e 0x174033845489af 0x216c053885c80cf 0x135e00d84d688ab) (w 0xcba291c31116f5 0x153c25d428f851e 0x17be2a78d5a865f 0x320427380cb06d5))) (q (q (w 0x2b4447c40cb893a 0x33e2305ccfb09cf 0x36408a4613837a 0xbcc46386a88c47) (w 0x19862a288a28c5b 0x2c6a34dc5130f59 0x50c14d46af8526 0x11bc4b847598532)) (q (w 0x1e9618f8ae68f0b 0x205a3e9c51f1921 0x15f42bb84590a76 0x128222cca810996) (w 0x1a4c28486730086 0x12864e380348087 0x3a1a2bbc3090069 0xcfc3c78a8f0946))))) (q (q (q (q (w 0x1fce2748cbe8fb3 0x203e381872b1b8d 0x20966338afd1b89 0x155c33f87ef0f39) (w 0x21066888e56907f 0x20f2421cbad0069 0xc24160483f907e 0x1ba40438c1916be)) (q (w 0xb14043c17b0fde 0x1cc41c98988908b 0xcb43a987570e7a 0x8dc3228ab3108a) (w 0x31f447b84b100b6 0x20dc4148439096a 0x20ec41f882f067e 0x23dc15b883d104a))) (q (q (w 0x1cc641f882f0206 0x22fc353858f12dd 0x1ff415c475788de 0x334c01887570c8e) (w 0x31c3c2843101fa 0xbf466140fd89e6 0xcdc3f780870f3a 0x21e398883d0a4a)) (q (w 0x15ea17ecc1916bd 0x20c437585430996 0x20f2398c83d010e 0x367404388310a96) (w 0x24416883d0dd6 0x21c4188731105e 0x10bc05088168e63 0x1cc437585710806)))) (q (q (q (w 0x21c4188009105e 0x244178459107a 0x20f404388310dd6 0x21c26688308143) (w 0x2482217c0a1105a 0x1bac19b8c9716a2 0x10bc39880871062 0x1e3c41e80a1105a)) (q (w 0x21e0438831067e 0x2860e081c30fcd 0x88441684cd0fb1 0x8863798087105e) (w 0x882126c4650499 0x148c3e842218376 0x1fbc1a984451076 0xb5a217c2211062))) (q (q (w 0x1dfc493845980e2 0x15ac2178e2307ba 0x21c57688371052 0x3822217c2211062) (w 0x20ec1888a9d124a 0xf7c3f7842f09e6 0x20b4227841507d2 0x82a291c2211062)) (q (w 0x28fc096ca4d025a 0x9f404d81b718f6 0x20c43f781710fa2 0x38222b8c44f0442) (w 0x148a1e9c3d3168e 0x148e1e9817b0ae2 0x6dc51f861b0259 0x1f4413e809b1562))))))) (q (q (q (q (q (q (w 0x88441887ef02e2 0x10bc096c39d089e 0x148c377883b09e6 0x10540bd83d3105a) (w 0x10c21e9c2211062 0x16c46b8443189c6 0x159c1fa84ed134e 0x6da271c5c51a5a)) (q (w 0x1f4413e809b1a7e 0xc74271816d02e2 0x29142188a7711ba 0x20dc41483d3105e) (w 0x21c11088310d82 0x269a1e9c44f082a 0x148e25a84390b62 0x1a1445f803f0449))) (q (q (w 0x15541e9422589e6 0x9f409181b68ae3 0x5c407c87d102c6 0x138c291831d02da) (w 0x34b42e28ab311ba 0x20a42188a770d0a 0x14942278415106e 0x21c2b8882f07a6)) (q (w 0x269a0b1c2211062 0x2acc41b8829019e 0x1714696852d0d0a 0xf4e04380c714ee) (w 0xf4e1e981030871 0x20d45a3842f1059 0x14a45e8895b0d66 0x4b42b5856707ee)))) (q (q (q (w 0x20dc41482eb02f6 0x10541e9882f0aaa 0x266c08e821b0d0a 0x884418808702c6) (w 0x12f408487a8885f 0x10c626489091282 0x388c4ee824307b9 0x20b40bd812d06a6)) (q (w 0xd40a985290862 0x4744cd821b085e 0xe7404388371052 0x58c1e9882f0aaa) (w 0x54e1108831082a 0x2fb447080db0c69 0x4b42b585671c26 0x20d425c858102f6))) (q (q (w 0x2a7441689251066 0x20dc414830b0862 0x113c1f483df0fde 0xf4c4178555073a) (w 0x884418841502c6 0x54c41d833f12ae 0xb045e5412d810e 0x20ec4ab812d0487)) (q (w 0x4b619f87ef02a6 0x32440a9c9410f51 0x90a064c4c90192 0x20b4279883b12ae) (w 0x155419f87ef0192 0x10540b183d3105e 0x4b427482211062 0xccc134870c8193))))) (q (q (q (q (w 0x5ec4ab87b513da 0x20b427983091076 0x4b427480c90862 0xf4c417839d0aaa) (w 0x884418833f0fde 0x205a064c163082a 0x1fcc2fc812d9376 0x23cc75e833f12ae)) (q (w 0x237436783351076 0x21c11088310192 0xd74741835882c7 0x4b60ec812c8487) (w 0x11c426e80bd0159 0x86c39f895b0e3e 0x4745218ab31bca 0x1b14096883b09e6))) (q (q (w 0x32441b882902c6 0x182430382211062 0xb2453940ad810e 0x125a05eccf10c9e) (w 0x20c4279856f021e 0x12e44d541638442 0x58c1a942c197a2 0x20dc0e182b70582)) (q (w 0x2f432686c90c0e 0x290c279811d0436 0x2b429486c30b6e 0x20a404382211062) (w 0x2f4096883a817b 0x2f3459140bd8192 0x474521821b1386 0x2f4096883b09e6)))) (q (q (q (w 0x182405686c90d86 0x20c4064833f106e 0x1d3a056c0870442 0x23c417a88dd1816) (w 0x2f40718154817b 0xcfc41b8829179a 0x1a145218cb3037a 0x13cc08e85eb100a)) (q (w 0x20ec04382211062 0x2e3c41980c9025a 0x2b630280ad106a 0xbd205ec595092d) (w 0x1dcc2ca874d0406 0x58e10d856f17a2 0xb06043883711e1 0xb1c16081630411))) (q (q (w 0x24ec29785290436 0x1a1408e892f1486 0x2b4096883b09e6 0x32419f88371052) (w 0x2b604382211062 0x11bc41d892b0449 0x20bc6e280c71462 0x8844188489015a)) (q (w 0x37944ad40ad810e 0x20bc52285c51566 0x86c36088371052 0x21c34286a70d56) (w 0x58e67d88dc825b 0x4dc33d8c9b102d 0xbac01a879102f6 0x38242c08c5b14e6)))))) (q (q (q (q (q (w 0x14945a38941106a 0x1cf42c4876b02c6 0x21c41b882917a2 0x12a410d82e50192) (w 0x2b441684c908fa 0x20cc285818e844b 0x8941f885e9102e 0x2b441680c9025a)) (q (w 0x88441886a70d56 0x2dca096c0870d0a 0x8fc39b878102e2 0x24bc2b385651bca) (w 0x86c41b852912fe 0x88441886a70d56 0x15920c7c0870d0a 0x63c09689670a5e))) (q (q (w 0x4b604382211062 0x5c43e8827d036d 0x63e110883108b6 0x1ea40b88aa70fa1) (w 0x63c40b813701e2 0x32411088310dca 0x8960bd80ad105a 0x18ec23481710fa1)) (q (w 0x29ac35482690bce 0x24bc302822505ca 0x1a143f7852f172e 0x20c409684e9010e) (w 0x196406a42258442 0x24a06ac0eb0f5a 0x5ec09b87bb061a 0x1cc568409387c6)))) (q (q (q (w 0x35c08d811504d3 0x2a9c3e881710126 0x11fc09380d50f52 0x20a427682250eee) (w 0x20c40bd883709ea 0x20b409684e90442 0xe942194093815a 0x46c03783c300ca)) (q (w 0x63c3d480d71222 0xdf45fd89970122 0x1fbc049881708b6 0x8840bd80870d82) (w 0x2b4416812d09d2 0x63c51540658192 0x4b42748bfb132e 0x58a048c0ad105a))) (q (q (w 0x45401a85610496 0x13d427680d701e6 0xd429280b68127 0x76c329867b0b82) (w 0x3e404888170126 0x21c41b882900ca 0x884418822509da 0x324056882d025a)) (q (w 0x5442d98d8480cb 0x20bc5228d2d07a6 0x24604386850d82 0x2442648c9100c9) (w 0x13d4112873d0f72 0x20a409684e909da 0x20b41108831106e 0x25040654065815a))))) (q (q (q (q (w 0x2bfc40b86930a9e 0x20bc23e84c919d2 0x20ec53b87ff0ce6 0x2b4032882d0fde) (w 0x163450940658192 0x246071864b0c92 0x388a049c9951169 0x3c46a340b781c6)) (q (w 0x32e0638a768193 0x3560328173104d 0xe441d88abd1225 0x3ce0798034824f) (w 0x1b5a096c45f0d8d 0x30220a8c619173e 0x2d240db418f8aae 0x20a437e80730fa2))) (q (q (w 0x8961778a408443 0xd2160c555102d 0x3a7c14c428d851a 0xd141a58233147a) (w 0xc2627685668593 0xc2e46681111131 0x200c4ac82bd0f9d 0xc3608884a904e6)) (q (w 0x17f21acc6ef1a95 0xd6406582791222 0x29c401869d0a32 0x12a406782730306) (w 0x96a065c0a7112e 0x115475480cf8b76 0x40c2548a370196 0x3aa2065c0a7112e)))) (q (q (q (w 0x1bb423286370c0a 0x40c2548d9b04e6 0xef4296838884b7 0x243412d8455086a) (w 0x225c06585d1050a 0x29c40184a90d3a 0xc3441640cb8206 0x96e06580a7169e)) (q (w 0x12a412d8cf308a9 0x96e08880cb8196 0xd2c315820f1c4d 0xd2022c2ed008a) (w 0xa8c01a41a5834a 0xa9e15380348547 0xd20d7c1af0069 0xaa401a42a5854a))) (q (q (w 0xa8615080348553 0xd207bc29101ed 0x3bc01a430d91ce 0x3a6074803481df) (w 0xd2076c0ed0069 0x19ec01a43898cea 0xf4e33c80348763 0xd215ec2bd0069)) (q (w 0xa2c01a41a98352 0xc0618080348517 0xd20d5c1ab0069 0x6cc01a41b18362) (w 0xafe14882be8367 0xd20dac2910369 0x25ec01a4317862e 0x10be1488a0087c7)))))))) (q (q (q (q (q (q (w 0xd2189c3130069 0x26bc01a4433951a 0x137654d8034886b 0xd2271ca9f0069) (w 0x2f7c01a452395be 0x163659d80348ae3 0xd22fecb530069 0x262c01a4635903a)) (q (w 0x19d63b080348cb3 0xd233ccb290069 0x2adc01a467b98ca 0x1b0e55580348d67) (w 0xd2362c7ed0069 0xa444cc46c9901a 0x1c7e48480348e1b 0xd2398cc8d0069))) (q (q (w 0x2d9c01a40f581ea 0x1d5e49980348e9b 0xd2272c4e50069 0x2ff401a47619792) (w 0x1e3e50e80348f03 0xd23c8ce0f0069 0x258401a47bb9102 0x1f9e75880348f9f)) (q (w 0xcc23f6cbbf0069 0x375c01a43318522 0x10a621480348fe7 0xd23feccb50069) (w 0x316401a43b7876e 0x20361488a988fff 0xd2023c0470069 0xbec01a481d969a)))) (q (q (q (w 0xa4614888e285f7 0xd2216c42d0069 0x2c1401a471b8e36 0xd62188034904b) (w 0xdde1bb898715e1 0x10c624a864d1425 0xdba41fc029004e 0x15e20abc48102ae)) (q (w 0x1bc423145798b0a 0x211613c8b168de3 0x103e0c186f1081d 0x31c4451880512b5) (w 0x23744e8823b0846 0xc7448889c30d9a 0x229c379827906b6 0x1a144488871100e))) (q (q (w 0xbac17280e30306 0x103c04b88e905e6 0x1bac422440f9122 0x23a4172840f043a) (w 0x2462207c8910306 0x1a1436688dd0846 0x103c15e87f28de3 0x45a207c183100e)) (q (w 0x103c417484595a2 0xd7c19985ce881f 0x9e4379818306ba 0x13443cf853486bb) (w 0x114c1758be10e7e 0x108c6948d9d1a1a 0x24ec46e823b0a4a 0x2444455820d0d0a))))) (q (q (q (q (w 0xad445680ff08c6 0xc7419b8ae911f2 0x21c440388a70aba 0xaf414086f3081e) (w 0x181c686420d86ba 0xd7e342893b11ba 0xd7c456854b1c39 0x23e415a80ff1a92)) (q (w 0xa044388807114e 0x216406c89b3005e 0x22ac2e7822f05ca 0xd6c1ae82bd0622) (w 0x20bc13c86f3041a 0x1bcc2a58c8686bf 0x229405f80b088c7 0x26e419485e71892))) (q (q (w 0xd7c23188ad007a 0xbc06c85cf045e 0x26cc42c88ab0336 0x8341ad82e50622) (w 0x103c4388807114e 0xaf414082790de6 0x2c60c1882f06ba 0xaa205fc4cb17f1)) (q (w 0x31ba106c28b0602 0xaf436443018a86 0xd7e27185a886bb 0x121fdc2e907f5) (w 0xae414d81c1004e 0xe7462740058502 0x132464880af1582 0x132458440af88fa)))) (q (q (q (w 0x3ac1f0446388fa 0x119423544e39922 0x1bcc13c8aa888d7 0x141428a859a8d93) (w 0xc943c8885a908f 0x34c01d47919006 0x148c2ef87bd0a0e 0x5f440184cb0932)) (q (w 0x22440678af29093 0x119446e85251092 0x1ef2067c7911276 0x34c25e81090076) (w 0x200c0be85750a0e 0x126426584650a8a 0x1e460be8d2881a7 0x12d449885bb112d))) (q (q (w 0x14b40818c7d169e 0x340c25a48499122 0x282463f484b98fa 0x60c13c8d2912a6) (w 0x212c42d85250de6 0x1194448810319e6 0x2f02426c8491126 0x213e37986c9140e)) (q (w 0x2b1a429cce1019d 0x9e44278aa10a4a 0x214c42d86f30306 0x2124449884d112e) (w 0x2244065889d0206 0x84c2004849905a 0x1a5c2a686d48803 0x31e43ae484d8cfe)))))) (q (q (q (q (w 0x372444986f50c0a 0xd7442d8325019e 0xd76342869d0d82 0x370c17882d91125) (w 0x1aa443680cf1b92 0x1ef2067c11d0d0a 0x17c01b82a3019a 0xbec27282bd0d66)) (q (w 0xd742f380cf10b6 0x3360d583d31006 0xa8e5c786051275 0x1d745cc8b9b099d) (w 0x132c49d889302e6 0xc9442486851132 0x1ef40848cea85f7 0x225417d8c2b00f6))) (q (q (w 0xa8c44b88490746 0xd764248325112e 0xf244c88483065d 0x1a041ae808105f6) (w 0x20b444b88490746 0x212444b82a3112a 0xb9406642a3864a 0x20b40b98867068a)) (q (w 0xc9442480d31126 0x17a406740cd8546 0x14a417882ef14e6 0x24ec46e8345166a) (w 0x20b4449889502e6 0xc9415180d3019a 0x162066c84910da 0x15bc0aa4059814e)))) (q (q (w 0x33e34284f3092e 0x34e5018ae102a9 0x97c04a84450055 0x25611381b48057) (w 0x556177851f1155 0xc820dacb9712b5 0x6ac2d342a39232 0xf3c5d0893e85f7)) (w 0xcbe4c883ca8643 0x1bbc1218e9914f9 0x487 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(2,2150190463860455404668288514555913),(3,161635055099923),(4,15100207189),(5,17282053283485685419283165918626234387),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,413828221588305785956144592261691656421381),(26,8191322759758202863668),(29,118761216065669),(30,69827377405997),(31,68725584355413),(32,17614035677213385455411782785286946820),(33,5131999341297973902823682334802054),(34,562985691106353184),(35,7231862344207974834228),(40,151043193563002863555249766407),(42,127008962781399),(44,8322211925),(48,1026901538876981348),(49,140202833780944),(50,1581224),(51,8523377665533124206727),(52,77378373754334915199254673),(60,67),(63,936845490254913669),(67,12953387134),(68,103910358917182),(69,1824005133320118278),(70,7231902889799566033029),(72,55531981676597),(73,1000293939749523462321034723360),(74,1067445481737584693),(75,138552828133500),(76,309517050082244055185573969926),(80,262474421304599456974683562005),(83,16979255381),(84,468430992672440327),(86,12953387093),(87,122060220833925),(88,123709421002838),(89,137454054760658),(91,32039928803546090067894304),(93,1153060608063275196),(94,4021845122214286106644),(95,1040455223410819208),(97,155037179535383),(99,6980034645),(100,117109263868038),(101,139102449033303),(102,954832948380205121),(103,38388006895678800341073940),(104,9445746397715736690881),(105,4612100396325907300372),(106,11275083809),(110,14647097636781151133702),(115,38085074315868360040349718),(116,10000425012),(118,117107988783156),(119,10000310324),(121,14295408692),(122,66498779337645338905329716),(123,954845044417790005),(126,37782510936679262286626838),(128,1153061708849963198),(130,1148544912532709552),(131,51682885386247),(134,77078282337941328869294242),(136,16980287575),(142,69827377856604),(144,68725852823612),(146,572014334193319983),(147,71333966048710348304605285),(148,77077138554231571340345476),(149,140204712845519),(150,1139534415682797773),(151,1787965339506835479),(152,1153060609606852828),(153,69825900986415),(154,68723436593172),(155,986405429000274068),(158,20937876497287303204485386083500556341),(159,68725651234869),(160,9445746397715736731808),(161,37480611406061045452939286),(162,490947339595644932),(163,563003285440004149),(164,4981071301650388500484),(166,68010268689594547740885152),(168,77380661420849021664755887),(169,8191327264455328415876),(170,66801047699485813583093813),(171,8523355144784262217860),(172,2150190453584585937943940529537028),(173,172883715272962922361397818805930045095980),(174,123709353992340),(175,972891882614456455),(176,32040260898990309553471508),(177,2576175536713586101950408737439788),(178,67798659881706363680014104443079622673),(180,549493036447866899),(192,140200619008163),(194,139103322226833),(196,224307217989731),(197,216060880781411),(198,140204712976574),(199,9445881518898629935266),(200,139103322087600),(204,110621361542676137166618694),(208,1315079681447600132),(209,88255274473445787856699396),(210,95119098552372),(212,92919806599220),(213,125905424130100),(215,101166680678452),(216,125905692565556),(217,125905155432500),(218,172883715272948064964789656042571206852640),(219,936845490791792785),(220,1135037413527888044),(221,15101255873),(226,1324114368627269638),(230,140751247253677),(231,126455515504774),(232,4021768548371941965830),(235,2515281263461055152098503842873376),(236,16980222145),(237,1098998720098902164),(238,1013431976244936864),(240,123709286580311),(251,1806001728584532012),(252,139103522553943),(255,468429893160902701),(257,50583239565348),(258,46733808074805),(259,2150185501824687082370019671310342),(260,50583239688245),(261,102266259734690),(262,1098981124422664244),(268,139102516682914),(270,1144038014773264510),(271,125901396811813),(272,982990284143771534508643393542),(273,499956189325934614),(274,563000535318700052),(276,123709421158563),(277,138554371768461),(278,8302016735550037934284),(282,33551454981404708403732486),(284,1035951623716372582),(286,1153060605781328017),(288,572025878662996015),(289,1139516820946174112),(290,490925348289355796),(291,7969876198701979140116),(292,32038932580270973018013712),(293,572025875709927444),(294,140752589611201),(296,77380661420849020724936866),(297,4021840612566875078672),(298,1031441426750275677),(301,16979583063),(305,124809201172684),(307,69823509822539854161035350),(308,1787965337493446665),(309,936844940499099784),(312,609133602755144512689226924182),(313,139103255052384),(314,95118494408840),(322,139103523487844),(325,12550823988),(326,12013690932),(327,74357940935334443680751763),(328,69218862436280205311025205),(335,6308946002),(336,846777896022474804),(337,1416263395516112257508691222076352946026061868),(338,9002857885867223187508),(339,9002839868169239298100),(340,9002857882567748780084),(341,139103322153165),(342,140754602934447),(343,9335151498367663227076),(344,15089914069593136472110),(350,106115288604724),(351,12886417461),(352,1004422578101125288),(356,17614096554156082120668584334258864148),(358,32040297616812779986280454),(359,37481238784529428497416236),(362,97926828775478587331739657),(363,1842018981268160520),(364,2576175538225075449395465035399212),(365,262470492037476332792856092678),(367,46733606740021),(368,122602056712224),(369,1126004373065261234),(381,1062975419295539252),(382,1148524020469547170),(384,1153061707440644256),(385,1148555360443424943),(386,1031444725486993556),(387,7181320245),(388,563003286044237856),(389,68176902283348),(390,1103494072113332276),(393,103915527094324),(394,6308978775),(395,16980090932),(397,563003285440045109),(400,37782621621646203585658884),(407,981903479177019525),(408,139103723774005),(410,69825297276990),(412,626468994877572400713564594212),(413,436899747228983361),(414,30225580730828577084637190),(417,563017027993190445),(419,1148544913673683120),(424,563003285574426677),(425,563003285440143392),(428,139102986444973),(431,73752924488084831673155636),(432,80273342496835),(434,1148544913673560226),(435,97315302416444),(436,1148541614803321039),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(443,454910295165534213),(444,1459212463857246212),(445,1459221259950268420),(452,16980549684),(453,1139541562978214096),(454,53330676531260),(455,1026937276964839556),(458,103912372674668),(460,1468220762757849094),(461,572015433638223937),(468,127008023109798),(469,4612172442925298786324),(471,15369674915),(472,16443416628),(475,972894630654926900),(478,1139533865390080096),(489,16443547700),(492,140203236540631),(493,140203236532443),(494,15053020595190753755202),(496,923326993851793540),(497,69219120699700038520176692),(498,1153060608667295932),(499,932334193106534532),(501,1148556458747240655),(502,986377388634980484),(503,119860593524899),(506,53332622811168),(509,15089999660526313381934),(512,468429893160804397),(514,1099004218328096973),(518,9076838533990616522902),(519,1013427578131193942),(520,4686036001857030864941),(521,123709890871429),(528,38387453479846891496267846),(532,4361203381411245748106015319760948),(533,1139532215988371540),(534,954845043612090420),(535,7084306397767517511733),(536,382843355278901268),(537,846777894210412596),(538,1139514621251829812),(539,633902378470208089878615564374),(540,53332421566486),(541,68723839246356),(542,9408879932815751585954),(547,1013427578131185728),(548,68723839295520),(550,139103657795686),(552,932341890627543176),(554,1139528367697559616),(556,15089819494548771053575),(558,1031441425945141393),(560,8523395679381877866535),(561,140202162692303),(563,69823657405496341939363893),(565,15101255893),(573,14351972260597132320786),(579,8302030241950000758918),(583,69215615241799853479993365),(585,1013429777422925957),(588,15101255815),(589,118761685901447),(591,990910679573102740),(592,1148557007630123060),(593,8302007727800557510816),(594,3837377684774383362065),(595,9261364524272049627284),(597,3837377684773577949189),(598,7674728292422779461664),(599,59380540940356),(603,13540410107939457957927),(604,55531511914501),(606,999917878962077846),(609,140202229817479),(619,981900731069595794),(620,14757823148216879308818),(621,9372080965826292457557),(622,1022420481855488052),(624,38387896273771601955930159),(625,66498890031623878579757190),(626,8449478073406662443060),(627,1787965340110987268),(637,1567320846489067604),(638,126459139350633),(639,2515281265576933626857288125284398),(640,68175560081475),(657,14429610036),(668,32039928803546090068017158),(685,125909249728676),(694,9335065932723589333078),(695,68727664648261),(696,140204712501300),(699,12953559092),(700,1099005318040682629),(705,56631627399206),(707,130300517253180),(709,4094124054),(710,7084396493404397273140),(717,981902929958592674),(719,127008962699430),(720,3910970979345934680080),(723,129757741613220),(725,139103590449315),(726,247613700076686311137898283014),(730,4058752127208774164559),(736,137453853434069),(737,1108012515215138985),(738,572025878663061551),(741,130857387475110),(743,963876435814367318),(746,1148541614937571541),(751,1013430876867526816),(752,1013431976714739857),(753,6308946005),(754,262470492258846274375257702404),(758,4575283477618826264620),(759,8265145765950108827744),(760,1639378441399271468),(766,1139542110049198132),(767,139103590523025),(769,1135037413527748780),(773,65965515419316605992471599460181704708),(774,71335109796399012845584558),(775,1648386740299874350),(777,140203236311079),(778,8523251542751781896337),(782,1148544913740849359),(784,1076487319165960318),(785,29139205799955),(786,1144045712428351662),(789,563017030878896181),(790,563017027187785773),(792,9408852910117939150934),(794,7859141735599918301236),(798,2150190453584585924434242635489284),(810,9408839394919600980130),(812,1153060609606819892),(815,262470492258846274375257702421),(816,1026944425064693846),(819,1035953271506542656),(823,47834393460768),(826,9408708773485896532020),(828,120960709206068),(829,92368977051700),(839,232759024621578380412907995140),(845,1099002018633785491),(848,127008962699471),(849,9408979014204362342453),(854,47834259169287),(855,302086991699690587105714937893),(856,57181517570055),(859,9445872514449094074537),(861,1153060608667254972),(863,46733271146546),(865,1031425481684066356),(866,140204712960052),(867,9335065933273479381197),(868,129757473153193),(873,62871226962398830050476096),(877,1153061708313116862),(878,125355601207437),(882,990909028627644563),(888,2576175536713659888931101622157374),(891,1751936540138848260),(892,4612176961917619044372),(893,1769950938648330244),(894,1787965337157812228),(895,8449568166842706763911),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,1315079681447600149),(901,3252489),(902,8449559153043764707381),(903,3318025),(904,3350793),(905,3285261),(906,262463238002880245957528911894),(907,3350799),(908,25389877416323669033009156),(909,127008962355252),(911,118211795263540),(912,3350811),(913,3318049),(914,3350817),(916,3252517),(919,3252519),(920,1148515222631358516),(922,563003285440168001),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(931,3285297),(934,140754468692020),(936,3350845),(939,9408979010358152020020),(940,37480611406056647406305300),(941,140753461649553),(942,53330676531248),(944,1040457421158686772),(945,37480611406061045989883948),(946,3318085),(947,69823015378970),(948,2679109),(950,3252551),(951,3318087),(953,14794766178158820032578),(954,14942340130748496445506),(955,14610298737421724516418),(956,14942268070955837972498),(957,14647120165776485146642),(958,14757800630218742456338),(959,32039854998555396720312336),(960,8449491592452351623220),(961,3318097),(962,563003285574426692),(963,15052948535398095282194),(964,56631627014151),(965,959356339216719933),(966,9003074083391570370711),(967,1148513574035144756),(968,140752589668557),(970,3318109),(974,1148553159809441954),(975,3318111),(976,1139536612759576738),(978,1751958533525987372),(979,80273342496875),(980,92368775725188),(981,1139540463198052540),(982,1098999269854716051),(983,1026900988382969956),(986,1139531664957227170),(987,8275532635339926829490472726577196),(989,1098979475087425588),(990,954843394345042004),(991,292768064733552672),(993,864771401797632064),(994,1134987379439861884),(995,1143994578694602878),(996,963850593599782998),(997,1035908187637710950),(998,1008886589873487968),(999,1098981675520647220),(1001,139102718173317),(1003,1139540462057037993),(1004,9445746394417000358056),(1011,1148557008703864884),(1014,125909249073204),(1016,1153060606586519697),(1017,8301904129063323435060),(1018,1148544913472413846),(1020,1031445275242807444),(1021,633901773380108966464039813282),(1022,869287647956467764),(1023,8117553797861739757620),(1024,59380540940324),(1026,68726255427661),(1028,140754602811568),(1030,864759856120029237),(1031,30226281734124973664026628),(1032,17114554581),(1034,139649251549247),(1035,119860593524904),(1036,292768064666263573),(1037,47833453936662),(1038,125909249400884),(1040,123709823819969),(1042,9003002018649834405940),(1045,1031448024222597253),(1052,68726724976693),(1055,382835106726879237),(1056,20937876497283977440856711105467531303),(1057,959382182504931380),(1058,1787965337292046340),(1059,9335065932723656384674),(1060,117661972291668),(1061,1040401339219894294),(1062,1153061708313092311),(1064,15503843494),(1068,4026966036),(1075,563003284097843253),(1079,1153060608197550268),(1081,1144032512986611838),(1083,1144040764491153513),(1085,140204712845487),(1086,8523595835),(1087,9445746396616225120463),(1089,8523395679932774629508),(1090,9335065929424920166576),(1091,9408852905718483189922),(1093,1153060608667197628),(1094,139103657705574),(1095,9002979499002228670612),(1101,5838544903),(1108,17614238573116593933007782423428120580),(1114,14905541226988472623148),(1127,1031445275444158597),(1131,15503483006),(1132,56631157776391),(1133,1108012517094187174),(1134,69827377741886),(1135,51682885672982),(1138,292768063928246304),(1140,5704745013),(1141,77380661366789332052598982),(1142,1148541614467727558),(1143,5838733332),(1144,4685950410921437724716),(1145,8254898198),(1146,2150173131189781296628164591108116),(1148,4161183766),(1149,77380587498748243787415740),(1151,9408839395470833500310),(1154,123709488226454),(1157,314474552821518694062750154812),(1158,1067469668241670228),(1159,1134995625105686592),(1160,106115691282594),(1161,495453140528439366),(1162,77378373754329416970027168),(1163,68725181653069),(1164,262472306053458114634320543810),(1165,65894058146399393546289284),(1166,1148557009576755388),(1167,1098981675520778292),(1169,1148547662855405744),(1171,1842018981268070406),(1172,1139544861513105604),(1173,69827377619015),(1174,1040450275608510614),(1175,69827377872990),(1176,572017632124526614),(1178,134155922612429),(1179,215426956860709511528571781124),(1181,69827377872958),(1182,139102718173331),(1183,68726725238869),(1184,122060287959175),(1185,69827176415297),(1186,69827377741889),(1187,1148544911525945506),(1188,9408979022453115945148),(1189,1035953273654026336),(1190,572013234078015492),(1191,1134986279256858657),(1192,3557064724),(1193,140752589643984),(1194,105015239254048),(1197,262470492037476332793191841836),(1198,1148557008570138820),(1199,9445872502353862238414),(1201,68723839246372),(1202,968383332164452484),(1203,69827377635407),(1205,77380661308244735987212496),(1207,309515236361441714717917298764),(1209,170161456398450072011649760244226828288065),(1210,1153060607593390268),(1211,140754468577468),(1212,118761551667347),(1214,69823350833184),(1215,69825498669118),(1222,1144045712428294318),(1223,8523287566048020906046),(1224,14631444613),(1225,869295894495019144),(1227,118761551667348),(1229,69827377725500),(1230,122604070322241),(1231,69823350849574),(1233,414377898989232148),(1234,13540387581146570522690),(1235,274854729019115366590001463342),(1236,9445881522749001547998),(1237,32039670540121858879045636),(1238,1148553159339679906),(1241,4026966052),(1243,572010484829143110),(1244,69827377856572),(1245,16980336855),(1246,139103590695117),(1247,76473634987712128386293907),(1249,4161183782),(1250,139100905914530),(1254,9445602264933595472032),(1255,69823350874150),(1257,1153027620231151792),(1258,9445881521099734106327),(1259,53332622934081),(1260,9445602264932790042685),(1261,539061437393782748522743209248337298997254),(1263,140753461969069),(1264,562985691106377760),(1265,1148555905367113890),(1266,6308945990),(1272,563000536660975669),(1273,38387896237737305700835372),(1274,1153045214095073300),(1276,81919790981188),(1277,572010484829118496),(1278,140204712829133),(1279,5704687652),(1281,563009333223923732),(1282,1148538315999994054),(1284,140752992198832),(1285,563000536661000252),(1288,15101239429),(1289,46732801359908),(1290,4685968437415044956180),(1291,9408947485158948569250),(1292,69825297129510),(1293,626471413061253009550160543838),(1295,2535541388632694783153534759567392),(1296,69825297104947),(1298,123314344747336099095494722),(1299,9408965512754617868478),(1300,68723839180817),(1302,2150190460839210870385626239385618),(1303,9445881522747994710178),(1305,12819030054),(1306,3557081110),(1308,1031448573777354885),(1309,3557031941),(1310,292763115857379348),(1313,563017030140862524),(1314,1144031964371361887),(1315,1148553160883421371),(1316,1148557008704159797),(1319,1139534415548506272),(1320,311992929939422362203222278210),(1321,113260906021007),(1322,17614238573116594006839822205619388460),(1323,9002984003701568995476),(1324,140753461944496),(1325,4058752127208035762198),(1327,141304223744096),(1329,135255434215631),(1330,8117540287063730061449),(1331,127008694296791),(1333,106115557081250),(1334,1148555360443572417),(1335,9003042556540749717573),(1336,9445602263833815302289),(1337,314470321470415540720478142508),(1338,16980418723),(1339,92367298945108),(1340,9445746394417000456352),(1341,9445872500154570481824),(1344,1153045214095073440),(1345,563003286044188704),(1346,633902378470275654318923940002),(1348,6494015113551380127764),(1349,17614360282423148789742580150055354372),(1351,9445746396066469290144),(1352,1148544913472413864),(1353,1153060609606852796),(1354,53332488618049),(1358,1139536612759666850),(1361,1139534415615606868),(1362,127008761372838),(1363,106113610686599),(1364,140753327890608),(1366,495453140528439334),(1367,8412710711890688999622),(1369,563017030140936269),(1370,10133700616),(1372,1139534415213011092),(1373,134155788370125),(1375,1139516821281816738),(1376,121510330744965),(1377,1040455223477338247),(1378,141304223498304),(1380,572010485164728385),(1381,13503588675189469765710),(1384,218257487486980),(1387,9445872502353861918882),(1388,17593662578695),(1389,123709555245192),(1393,1139536614907412668),(1394,792726454291169289),(1396,507923),(1397,53332421550148),(1398,572010485097603104),(1399,1153045214430666912),(1400,454892702778163205),(1401,5839044670),(1402,1040457422299537541),(1403,37480611392548597437677612),(1404,1769950940997263366),(1407,1139531666433941652),(1409,140204712960220),(1411,77380661434362020106969276),(1413,1139529467276443853),(1414,981897982156210240),(1415,17614380569795091068487600269024206854),(1416,8523227183),(1417,563003284902903825),(1418,1144034165945630846),(1423,563003285440167968),(1424,16912310332),(1425,32038895677780574549164076),(1426,38085074315869460290191404),(1427,8389484636),(1429,454899300049461268),(1430,68726054076475),(1432,9408965508355497582782),(1433,69827176046639),(1435,103912372183072),(1438,37480722203628425615786028),(1439,37480722217145821701881905),(1440,1148524020469465248),(1443,127008492937429),(1445,1108007568553975958),(1447,127002116628567),(1448,1013431426489106600),(1450,35737282281494),(1451,262470492295739762522475110406),(1452,563000535318634528),(1453,1153060606787821713),(1454,68725651284027),(1455,140200686092464),(1456,1004420927289540672),(1457,4685936918816468164630),(1461,3837386691975785865248),(1462,1135029716073300092),(1464,486445941273698372),(1466,140202833797283),(1467,20605184100368234123130393486312914948),(1468,9335178535360133562461),(1469,1139516821214609553),(1470,7181320242),(1471,563017030409134125),(1472,8523702366),(1473,69825297129531),(1474,38387195225429858958237718),(1475,141295700901952),(1476,1148557009711014095),(1477,1067410293204492356),(1478,141302344679488),(1479,130857387729111),(1480,9335151500565344010402),(1482,108864805675144),(1483,572024229395554336),(1485,572025876515348512),(1486,108312969494662),(1491,1148555359436914878),(1492,127008023158934),(1493,53330676514864),(1496,5839167558),(1497,5839044627),(1498,572024229395554366),(1499,68916594074382001775902852),(1500,69826370846779),(1501,572024227247915055),(1505,4095636594410358423596),(1506,1013429777355882700),(1509,140750441873570),(1510,4094124070),(1513,2150158271677774314969489882955825),(1514,9334899274795613192337),(1515,454899300049502253),(1516,8412688191693260423366),(1517,140203236565158),(1518,571992890025566240),(1520,981902380337037398),(1521,5838635016),(1522,15053110669932885622862),(1523,9408947493957323702462),(1524,14610384306913283522592),(1525,50583642480708),(1526,463926293533294599),(1527,297273313494040598),(1528,140204712960213),(1529,1153027620231151761),(1530,131400163344478),(1531,1837515932202229766),(1535,16912310364),(1536,56629211316271),(1539,9408979014198187532320),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1543,1126003273486450751),(1544,1004420928631717972),(1546,468430992672546863),(1547,436895898266763281),(1549,1842008535035191302),(1550,6308945939),(1551,15101239489),(1552,8523395679381877997718),(1553,463922444504784918),(1554,1148538315932745878),(1555,68726725288027),(1560,7674638263316085088392),(1561,572025878663061566),(1563,1135033565236396137),(1564,140752857964720),(1565,14462814842529937571886),(1566,8117490733720645304465),(1572,2150190453584585924434242635448324),(1573,3837386693622905561120),(1574,139099160354837),(1575,1103503968993730758),(1576,549493036985049138),(1578,572010485164728400),(1581,98531513050719486512644174),(1582,222855202075917003446466691076),(1583,292766964148076561),(1585,53327656263688),(1587,140204712829121),(1588,140200551743650),(1590,563003285842878496),(1591,1153045214564901024),(1592,52232909922324),(1593,9445877009802451091630),(1594,5839142982),(1595,436884902143975441),(1597,140751381332143),(1600,9003002018649834406021),(1601,68725986992195),(1602,53330676203540),(1603,1153061707239112879),(1604,127008962683044),(1605,1013430876934627488),(1607,1153045214564942039),(1608,120960776315013),(1609,69823350931504),(1611,1153061706366836926),(1612,46732801212438),(1614,32989308690452),(1615,8449491560009778503700),(1616,8302021240249244057760),(1618,140203236540623),(1620,53881573187643),(1621,118761148940424),(1622,130857387704535),(1624,1153061707440578750),(1625,130857387614374),(1627,1013431976446263389),(1628,1013431976446263501),(1629,1031443076219551892),(1630,56080931921940),(1632,495453140528439343),(1634,9445872500154771898583),(1636,468430992873914404),(1637,9076798002144061571207),(1638,69823350849558),(1639,69823350874134),(1640,68725181521973),(1642,139103590695076),(1643,1139528366354497600),(1645,50583239294995),(1648,69824827367477),(1649,1098996520874180756),(1651,53327790481416),(1652,139102651064525),(1654,923334691372802184),(1655,5838782483),(1656,563017029335531597),(1657,127002116546625),(1658,67625804152854),(1659,102266461036706),(1660,140203236311206),(1664,139104060408001),(1666,563003285440069692),(1667,1135026966690889852),(1672,563000534513369133),(1673,47834259144711),(1676,53332622835729),(1677,88255422209552704338296836),(1679,123709823844559),(1681,2150190453584585937947240675246101),(1682,981897982155816976),(1683,32038969451239472898433028),(1686,572025879535558743),(1688,125908511531156),(1689,35738154803217),(1691,262473514868597264271750602830),(1693,1013431976379072662),(1694,69826370846742),(1696,2576128491667288936085707345477676),(1698,1022438075987951764),(1699,959359089606967428),(1700,30830043577577798159613956),(1703,7896165820435117408342),(1705,1747451633954234372),(1707,139103254085719),(1708,2435051291319650533380),(1709,1008926177124515936),(1710,140754468847821),(1711,262470492037476332790507159556),(1712,69825901010991),(1713,139103590686896),(1714,1153061706232332450),(1716,1148555359436914881),(1718,2576175536713549185944262510354485),(1720,69825498636358),(1721,5838979125),(1723,540389003854550648213962006995134970904580),(1724,9999654948),(1727,46732801130504),(1729,1153061709118496958),(1730,6308945958),(1731,68723436593188),(1732,572024229798355023),(1733,6912925703),(1734,1108016365720846423),(1737,14647264289761727758386),(1739,122407539720160235898421252),(1741,69825498636353),(1744,30830043654138991824912388),(1745,1819482839713095684),(1746,68725584339012),(1747,32947139744644019507281964),(1749,441403896880578610),(1751,572025877991931983),(1753,68725584339004),(1754,31435797989182994966487072),(1755,123709555261636),(1756,16980295843),(1759,477429394961874964),(1760,2069021205924720595483996020948996),(1762,139102583947432),(1764,69827176546369),(1765,247613700556247612757293187076),(1766,9408866404422468894882),(1767,11207614486),(1773,499956188252192790),(1774,9335034403677772824780),(1775,1947346557761475254684861759275012),(1776,139103322169537),(1777,7305658333200229924999),(1779,140203236565190),(1781,139103724937380),(1782,139103590449316),(1783,88255274419400942188396548),(1786,68726725247027),(1787,2147663877),(1790,139103657287785),(1791,1112523264218669252),(1794,1099008066954502340),(1796,126459139391593),(1797,1819512527936544812),(1798,15089828512195668254741),(1802,1010196854899879905402200621122),(1804,1035947774888738918),(1805,563009333223759925),(1808,125907236135081),(1809,32039928803546090067722260),(1810,14905446628856040955950),(1813,563000534983155748),(1814,140752589668572),(1817,69825498636373),(1818,572024227046481959),(1819,2435145868011806728196),(1822,30830043577577798159638532),(1824,32038969482773466383122454),(1826,15369609380),(1828,999917878962077875),(1831,135805055565988),(1832,4612140935321771057205),(1834,2535563671855448907461402672087084),(1835,38085074315869460290175015),(1836,9335178535360335151292),(1837,2555846079644937008643969332379670),(1843,262474421489161483201370275844),(1847,963875880353570880),(1848,15503482966),(1850,37480611406061045989883941),(1851,37480611406062145702838309),(1853,8781650092566125265031),(1855,1148557008704118946),(1856,1148557009576755393),(1860,1139544861982810300),(1862,9445872502354197463202),(1864,14905541226988338266156),(1865,140202699489448),(1866,436900846203306001),(1867,123709890871459),(1869,2150098845719558045365482201071620),(1870,1148557007630540963),(1872,269902968640626434002379194434),(1875,936862535100989575),(1876,69826370871318),(1877,1148540514956050595),(1884,140204712960188),(1887,8523726907),(1890,123709823836368),(1891,1013431426489106595),(1893,1824004582758588422),(1894,7969723103255637049476),(1895,2535563672762512274618840083185730),(1896,936857587298902149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22aa1aec27f054d 0xf9617282ef07ca 0x3412267c7a51aa5 0x13cc11282ef091e) (w 0x8ec11f89c2891f 0x332406c81d0847f 0x1744509859912a2 0x274a0e8c2810b02)) (q (w 0x186437483370b9e 0x34622e7c85d04f2 0x1d6c31f87dd0882 0xcdc36d85250d67) (w 0x9e42e780b11142 0x173e417885d0dd2 0x21723adc1830fe5 0x191c354415582aa))) (q (q (w 0x1fce28882728f4b 0x20401b82911975 0x32ac00d40378706 0x1c341b78abb00f6) (w 0x233c3d6866908fe 0xe0c33b83af093a 0xdbc22786fe8523 0xebc24084d70e1a)) (q (w 0x113c0af449d8706 0x5c4123415f8036 0x1f341e084690042 0x32ec06b80eb06da) (w 0x144c27483af093a 0xa4428e850b02be 0xdc19742478706 0xe0c148850b048e)))) (q (q (q (w 0x57c3f683e6806f 0x32ec0ed866909ae 0x19dc1d780f3132e 0xde1c18037076e) (w 0x15aa0afc0f30609 0x3cc3ff41db81aa 0xe0c0b88d25048f 0x15a44088a448523)) (q (w 0xdc264844101aa 0x156c04a85a2865f 0x19dc197899104c6 0x256227845b0706) (w 0x6c00f836f1085 0x91c227845b1322 0xebc0ed84e9012a 0x1fe204ac4410706))) (q (q (w 0x66c08e84e91af2 0x22aa123cc8903b7 0x17cc0ab8247169e 0x381457a80010bce) (w 0x12243b08c891bce 0x13241c18677075e 0x55e04a8037076a 0x179c04a81db0355)) (q (w 0x1f8c12582d883b7 0x15a46a2817101ae 0x31542968d2d09d2 0x5c417085c0848f) (w 0x198c6c382470fba 0x19dc0ed85a304c6 0x116c23484410992 0x1e40ab8383089e))))) (q (q (q (q (w 0x2540d5819b006e 0xcdc4ec89b283b7 0x37fa123c17b0dd2 0x1ba436d8a170c52) (w 0x1f9409e87e285b3 0xb64292856902e2 0xb667108441066e 0x173c16c88111619)) (q (w 0x35c12a42d98cee 0xbbc64f82559c56 0x11a41d782d9065f 0x55c1c1844f08b6) (w 0x66c01b80790992 0x76c00080950356 0xe0c19741578912 0x95612a829c83b7))) (q (q (w 0x137c15f82910ad1 0x1b5c36a83370a4a 0x15ac0b887ea8523 0x361435942d9823a) (w 0x14942e0432f8ac2 0xed41978568876b 0x7ac0de829105b2 0x18cc314862f03ca)) (q (w 0x169c33182630bce 0x11040ab8e4f0ab6 0xefc227845b08d2 0xdc2648383012a) (w 0x4440b887dc82af 0x66c19c4291929e 0x17cc6f682fb0b46 0x2352197c3830cee)))) (q (q (q (w 0x22ac683852d1022 0x15ac2b484e9065e 0x254227845b0882 0x132423481570522) (w 0x11fc26b4095806e 0x35c18241578902 0x8541758004860b 0x32f442c895117c6)) (q (w 0x22cc2c483050206 0x228413988b71ab6 0x116c2278157012a 0xcbe01b84cd0992) (w 0x37dc44d8ddf126d 0x361408188ef0232 0x5bc0f281bd19de 0x139417d885f0c66))) (q (q (w 0xebc244832f0356 0x1f7c43a83bf0706 0x356c26888a108d2 0x113c0ab80950992) (w 0xcbe01b84cd08b6 0x113c0ab80951061 0x25601b84cd08b6 0xce628580eb0ff1)) (q (w 0x2a2204ac32f0129 0x1f3403d83c500d6 0x142c19c87f901e2 0x327c42f8279012a) (w 0x132413988b7060a 0x57c01b84cd0706 0x31ec18186f480d7 0x83415e8cf70416)))))) (q (q (q (q (q (w 0x19dc1d780f30f02 0xdc26684c904e6 0x198c1c18e4f1c42 0x3a9a0afc1ab0ab6) (w 0x57c6ad430380f6 0xdc26681ab1c8a 0x3ac1f3415f80d6 0x25418183af01e2)) (q (w 0x1ba431f43058706 0x386c197c85f04f2 0x13a408e88b90c2e 0x356c2f383050ff2) (w 0x2541c18e450b4e 0x1ac2648273116e 0xc1601b84cd02be 0x25430b81db065d))) (q (q (w 0x57c2648273116e 0xc140cd8037099a 0x24ec607820a865f 0x198c33586050c36) (w 0x4742f385a30c76 0x9e407587f909d2 0x9540ed82e510be 0x9cc45b86771172)) (q (w 0x13340af8e210992 0xc0c1f3819b006e 0x6b41d78383012a 0x30e212ac32f060a) (w 0x24c2181c2790dd2 0xca4081803d1a82 0x22e4302822f1276 0x9e4181863b0c1a)))) (q (q (q (w 0x24d42fa81db10be 0x66c12a8d5b07e2 0x19dc035815f060a 0x22844598875012a) (w 0x13342648273116e 0x12740d5406b806e 0x11fc2ad8abb1472 0x1ae33b806b0cd2)) (q (w 0x4060808627144d 0xdc266806b1061 0x291c04f820a80d7 0x27e30b8559087e) (w 0x57e2fb81b10b4d 0x24c449585bb134d 0x13b46c28d711702 0x30cc08e832b09ea))) (q (q (w 0x6c6081852d00f2 0x1ac2f985e71076 0x35c4a880f283b7 0x66c20a81570ff2) (w 0x1e42c48d4f134e 0x8be01b84c9114e 0xdc26481db105d 0xf441c815a83b7)) (q (w 0x13d434280790502 0xf8a0adc11d09da 0x28ec305425581e6 0x1e42978c0d0ac2) (w 0x24bc120822e8607 0xf40ad830302c6 0x13b44dc82e504aa 0x22ac08e84e909ea))))) (q (q (q (q (w 0x1e401b84c9114e 0x17cc2fa85e700d6 0x179c0d8415b83b6 0x23220b1c06b02b6) (w 0x36146b889310b76 0x14b40b18103169e 0x56e03585f302b6 0x36146b88b851299)) (q (w 0x5520b1c52d0206 0x58a0d8c8ab0fae 0x6c60d881db81be 0x58c4528d611891) (w 0x304140807901be 0xf46c38b270c9e 0xa5c27481b10d0a 0xa044a880d70ff2))) (q (q (w 0x25401b84c905f6 0x15fc3348e0500d6 0x169c0cd86770b46 0x209a060c38302b6) (w 0x30441780651b36 0x30603580370992 0x1c6460e84ad1765 0x4546fb8d8b12c6)) (q (w 0x35441a883b104e 0x1e4035848900ca 0xe0c04a81030222 0x31d42b084ac81ab) (w 0x361415c864d1bea 0x189c36f415b8206 0x20f47498c6904a2 0x156c2d386630bee)))) (q (q (q (w 0x3540cd8e4f1c8a 0x3560608383075e 0x179c5ed81bd02b5 0x3224702883b0002) (w 0xe0c33b848901aa 0x444060806b012a 0x35601b84c9105e 0x6aa0adc65d17cd)) (q (w 0x56a0d8c19b12c6 0x2f84117c6170ab2 0x156c2d386630202 0x31a40d88e4f1c8a) (w 0x22b42e78bf11156 0x30401b84c9075e 0xde1c180d51c42 0x35471083af18d1))) (q (q (w 0x98a117c22f0706 0x39142d3822f0202 0x388463486630cba 0x4061d7838301aa) (w 0x66c14b81b11081 0x21a20d8c1ab0502 0x56417182ed05fa 0xb9416381b11192)) (q (w 0x28d447c829717fe 0x1e44a880d901be 0x66c2c2866b0cc6 0x13a408181ab0502) (w 0x6ac4a880d71a8a 0xebc63481010336 0x3541c18e210182 0xb62080c0370222))))))) (q (q (q (q (q (q (w 0xe44256856308ba 0x1a9c3228cf50962 0x179c081806b012a 0xe0c24480010b4e) (w 0xdc08880c111aa 0xbcc002406b81aa 0x3cc08b88591072 0x1ac2748d4501ae)) (q (w 0x232c2d381030bce 0x40400088d511a2 0xe0c24485890b0a 0x1601b81110182) (w 0x30ea035c47f0939 0x31240e182ed15f2 0x13a45ff81b11192 0xb1c0de8bdb0ff2))) (q (q (w 0x35cc51a8297046e 0x254406b80d901be 0x40cd811100f2 0x1ac14084890182) (w 0x35451c855b0356 0x40c33b80051576 0x161c2d34005806e 0x1ae156878e806f)) (q (w 0x209a04acc630041 0x16453b40d580ca 0xc941118dc88203 0x6c608086850206) (w 0xd120eec46503b9 0x1bcc3ec40938126 0x8be3738cb08447 0x32e2120c5131a3d)))) (q (q (q (w 0x90440b845f133a 0x11ac41781010d0a 0x772111c223104e 0x88e0be82230a7e) (w 0x88c41e854b0ba9 0x269a111c24116a2 0x13341114241862a 0x6c427689a68447)) (q (w 0x24ac03288271592 0x17146968829106e 0x88c418852d1566 0x269a128c1010d0a) (w 0x20dc0b981b113f6 0x2acc2e28d2d1052 0x35408086850a5a 0x20c412889b708ea))) (q (q (w 0x105c4f241b18446 0x209c0b9852b0ad2 0x88c41881b1010e 0x464027870484a3) (w 0xf7408184b51bee 0x30742b383f509da 0x5cc0808829106e 0x20c40d88087104e)) (q (w 0xb32027c2510446 0x28d402280d91892 0x9565aa8bef0502 0x256c3878b1300e9) (w 0x22a2131c1731c16 0x98c5148b5909ea 0x226c5f78b550cde 0x20a441b8df70232))))) (q (q (q (q (w 0x209c0b981010912 0x149c12881b1010e 0x40c1118831009e 0x4061fd8c5e809f) (w 0x20ca0d8c31f104d 0x37dc65d80b91516 0x20d407c80c90f52 0x2d1c0578b4b1996)) (q (w 0x132423e8829106e 0x97a057c04f105e 0x15a41fa8bd30886 0x1d0c05785250612) (w 0x8cc02281b10e02 0xbbc0b988670696 0x20f4043867f104e 0x88c4188829106e))) (q (q (w 0x6d2057c04f105e 0x13d427682131736 0x18ac0b98bbb0696 0x2e634282ef1336) (w 0x352064c5290611 0x88c41880af0172 0xb02057c8371052 0x147461e40d58a9e)) (q (w 0x20bc28e86788363 0x166c01a41b5809e 0x20bc3f781b501aa 0x19e201ac0af009e) (w 0x13c41780350a16 0x147c41d4035815e 0x25046a340af806a 0x2bc57f8c8101aa)))) (q (q (q (w 0x20ec33984c91616 0x13c417847d006a 0x13e1738c9c806b 0x20bc02c881511b9) (w 0x2be3608035105a 0xc5a06ac9451075 0x286c32382e50d7e 0x23943ae41b58d96)) (q (w 0x6d453983250427 0x20a40b98aed07ea 0x3545c185f30ce2 0x323a111c035105a) (w 0x20c4128c6ed0a8a 0x2be05780d50446 0x209a06ac16d0235 0x20b405780ad815a))) (q (q (w 0x13cc4eb40af806a 0x20f4581883b0447 0x20b40578087104e 0x38c1644263806a) (w 0x2a1214bc2e5062e 0x19c4371867f0a86 0xb0601a87ef1b8a 0x20f43738543191d)) (q (w 0x2be1318831015e 0x20c40578009105d 0x2be01a882d04c6 0x88e01a82231059) (w 0x20c2131c20f1365 0x20bc02c80090446 0xb664138035105a 0x1a843138e89102d)))))) (q (q (q (q (q (w 0x93c3f78ad7138a 0x19416c859f171e 0x20d42c289bd0ce2 0x209c111883b015e) (w 0x19416c80551062 0x80a02ac0af106a 0x10c2057c0e30df2 0x168c2d283730336)) (q (w 0x29bc24b422381c6 0xb663df8344849f 0x1cdc321876b18b5 0x3b12171cbb90d9a) (w 0x25cc08e42fb88ca 0xbf634284f306a6 0x19943498abb04e1 0x198c3c686710cc6))) (q (q (w 0xc162f986710cb6 0x1af417288150689 0x20ec33885f3060a 0x14a4297817305fa) (w 0x19441382fb1062 0x20b441487ef106e 0x1542928589006a 0x10142cd42fb8d82)) (q (w 0x16a401c83c70796 0xe1c24186690cae 0x25041b740398fde 0x14943f784850072) (w 0x19ec1af403980aa 0x332c1c383d30366 0x19fc02a85250072 0x33440d9c2fb107a)))) (q (q (q (w 0xd441688271076 0x332c08487a90586 0x20f401c88ff0cfe 0xbec04380550a4a) (w 0x5cc64c81b285fb 0xb0c17e82c11062 0xd441680f9104e 0x21c47f81090f52)) (q (w 0x15429280391996 0xe617d883d0cfe 0x1cd40d9cb031075 0xd4416883d0583) (w 0x20c417d8087104e 0x369217ec0390996 0xd4c5ac8a510642 0x20a441b895d1076))) (q (q (w 0x209c41e85250b12 0xc1601a882d010e 0xe1c17e84190abe 0x209c0b984a90046) (w 0x132c41882fb010e 0x1ea2011c0550072 0x2fac06d80e10292 0x2dc5288e230a46)) (q (w 0xd44168829106e 0x245c0d940b78952 0x20f42c4855f016e 0x209c0b98035105a) (w 0x132c41882fb010e 0x29420a4c0550072 0x5242b584eb09e2 0x12a402a8829106e))))) (q (q (q (q (w 0x209c265883102e6 0xd441682fb010e 0xb02011c0230072 0xd4416883d0832) (w 0x20c417d8087104e 0x8c02a80390996 0x25bc48b87348047 0x20c4279846f0b12)) (q (w 0xd441680590012 0x149c0438827105e 0x24418852d0a56 0x20b4011882f00aa) (w 0x6fc5914023806a 0xe607f858b0576 0x15619581bf1385 0x21e4e1805711f1))) (q (q (w 0x388a036c09d00d9 0x1f4204ec49707e6 0x15c0db8539088a 0x25f44cf82b704ae) (w 0x38c2468523102a 0x14bc69b864d013a 0x2bb42b3882f0882 0x162441b8ac90ad6)) (q (w 0x5cc360802309d2 0xc1202bc035105a 0x8c2748567070e 0xf3c4938be48293) (w 0x5243d480b70092 0x159c2c488290a46 0x384417802309d2 0x106404e8035105a)))) (q (q (q (w 0x20dc0b9833b0ace 0x20b402b802309d2 0x8c2748a95006a 0x1064071809c80af) (w 0x13a441b81730ad6 0x15c01a882d0046 0x15e01184e913ae 0x2b205bc9f90551)) (q (w 0x15e01a882d00ae 0x20c4056c03503c1 0x194161414980ae 0x145c28388168367) (w 0x6de02b88310046 0x20bc265810902a5 0x1b0c02b88310292 0x166c48285411c92))) (q (q (w 0x6cc28b8507036e 0x20bc26580230fde 0x52602b88310292 0x146441d8065085d) (w 0x8c2748035105a 0x8e0a480571062 0x17e44bb81511389 0x183c62d405788b6)) (q (w 0x54e3b587b90293 0x1bf42508be91075 0x5845f680e301b6 0x38242c08c4b0972) (w 0x20dc2ab8a91106a 0x8c41988290fde 0x20b4032882702e6 0x2f4c3ae41b3806a)))))))) (q (q (q (q (q (q (q (w 0x2d7460581b7916a 0x2bb42b5880516b2 0x6fe0b985670a5e 0x1243d48b9d1da1) (w 0x20a441b8c0d0dfa 0x19242ce41e18882 0x7841ba83f70922 0xc5c2cd858d0336)) (q (w 0x6fc41d850d0a42 0x35c07180db0a46 0x12e40b085670ad6 0x20dc27481b3107a) (w 0x8c41988290fde 0x20b4032882702e6 0x1e2408c42c1806a 0x1bf41d18071106a))) (q (q (w 0x1f442228c0d03c2 0x163436e814f02f2 0x38c06d83170a46 0x159c2b5883b01ae) (w 0x20dc0df84b902c2 0x5cc01188331052 0x20b41608065104e 0x14417c41bf806a)) (q (w 0x1c43a88bab0232 0x110c5bb8a2517a6 0x1b740a781790fa2 0x20dc06b80e10b1a) (w 0x209c0b980231052 0x13cc41d831709e2 0x1dda028c035105a 0x13c4414883715a2)))) (q (q (q (w 0x6d20f0c035105a 0x105420d88170bf2 0x7820dac035105a 0x46c0da877f00e6) (w 0x20dc1c48051022a 0x13c40b98aed1052 0x157c5c184f31076 0x1464138035105a)) (q (w 0x22d20dac775036d 0x110c36880750e1e 0xddc02581b50836 0x38c64c811b1656) (w 0x20dc2af8b8300a2 0x2bb401188331052 0x20b4278882702e6 0x31dc1584051806a))) (q (q (w 0xb240258075116a 0x326408d8b2b06ee 0x6d60b98aed01c6 0x1d7412b8ae90441) (w 0x84a0dbc837116a 0x6dc40a81e182e6 0x1b0408a811b0096 0x303438581b50a46)) (q (w 0x15a42978c0b144a 0x13cc41d89bb00a2 0x6fc27881730582 0x8c4198065104e) (w 0x20dc4148035105a 0x5e422c87d0836f 0x2ddc2c686dd029e 0x6d40db80d701c2))))) (q (q (q (q (w 0x303451282970e16 0x1442b4852f1816 0x13cc278883b1376 0x20a441b8aed037e) (w 0x209c0b980231066 0xb0401a882d00ca 0x27144bb88168047 0x26ec43d812b0dc2)) (q (w 0x20f40d984f31076 0xd441687ef0046 0x14628c82508047 0xa920d9c0231062) (w 0x266c33d82e50586 0x5346278e4913e2 0x5f42ef84e90a0e 0x1fbc41e85450932))) (q (q (w 0x1944138035105a 0x8c41884650996 0x23aa032c1b31076 0x141c40b859b0c2e) (w 0x150c37385730a2e 0x20c4265846500ca 0xaa2011c7ef0046 0x3941bb406581ae)) (q (w 0x3847658da281cb 0x6ce3528496829b 0x2b601180ad105d 0x40c46f852b01f9) (w 0x20c401f80fd80b2 0x8c4178059015a 0x25d2011c035105a 0x29ec58a40358a2a)))) (q (q (q (w 0x2b62658cc51502 0x22b40538111113d 0x194453641b59bc2 0x6d434885191d02) (w 0x6dc065840e836f 0x144441041b79bc2 0x98401141b7836e 0x84e04382cc837f)) (q (w 0x562110c0871a91 0x35cc06c888d063e 0xc2c03c83310206 0x63a130c0a70d3a) (w 0x38d44e142978cfe 0x14cc21042c18656 0x8a161c9670c0e 0x1e5c27c41a7834e))) (q (q (w 0x150c21e80228593 0xbee2798a0285f3 0xbf607d80ff0ded 0xc16195803d1d21) (w 0xc5644f80a71159 0xcbe09886b712bd 0x175219ccabb17c1 0xd7e28889fd0c62)) (q (w 0xdde0db8b3710b9 0x2f842578a631119 0x179c32d869306e6 0x1eac05d86b911f6) (w 0x1334155816d06ee 0x19cc28888a315de 0xaae1af88ad0dda 0x1444155832f0045)))))) (q (q (q (q (q (w 0x293c19c42ab8dda 0x146409886630d26 0x4ee09d86ed0ce2 0x1adc67b819117c1) (w 0x4c43498695105e 0x4c637688070276 0x2a4c2b686b70045 0x4c6376813115c6)) (q (w 0x24c1fd8b3317b9 0x2c4c064877507ba 0x8a049c68502ea 0x26441e1413b8352) (w 0x7ae0f580228353 0x8a197c5770541 0x72c01141a5834a 0x6ae0d580228397))) (q (q (w 0x1620e4c1c90045 0x30c43c743398f0a 0x224a1afc26b0e62 0x8a060c8b90182) (w 0x264c01141e783ce 0x18743318d6886ef 0x325c6ad43838aa6 0x202c4a38a59020a)) (q (w 0x19f419b86d70d2e 0x349a1dac6e90c22 0x184a1dbc323063e 0x2bcc15d83bf8722) (w 0x40c6c6815b063a 0x29621e1c67d0c22 0x2ee21e5c6d712aa 0x192c0ff43cf858e)))) (q (q (q (w 0xf8e73a87630536 0x27521f9c5550bdd 0x166a1fac6910cfe 0xe9423e8ce90086) (w 0xe962118bc28087 0x10163238a211b92 0x18dc32082650c49 0x106e266869a882f)) (q (w 0x12ba210c1730fbd 0x14d2217c5e90ade 0x1bb401a443198e2 0x10f63488b06806b) (w 0x24a2215c51f0855 0x35453d443f8ce2 0x33a41f087bd189a 0x15041f7444f8dda))) (q (q (w 0x150c20b44598a76 0xf7e1ef86ed0d8e 0xa8c539892b1225 0x5b43e386851736) (w 0x151464785750dce 0x85c1ef87c51b4a 0x1b243fb8cc90b2e 0x15741b983610f4e)) (q (w 0x1ebc2c084650996 0xe3c204840707e2 0x13f423587bd0f96 0x8c1b584a91ce2) (w 0x18dc4c68c4e8547 0x13a408e85e70b4a 0xc342d243df8ae6 0x32dc08e89f10bce))))) (q (q (q (q (w 0x1f1c1ef86f30fee 0xdfc3e2845916ea 0x11943de82a314ea 0xdc4738846b0996) (w 0x12a41b58201173a 0xc36373896a8547 0xdaa1bfc1e50045 0x1b2401143df875e)) (q (w 0x7ec0db83df0c06 0xfba0fdc37d06d6 0x5f42668ca11916 0x1e2c232899b09d2) (w 0xdf41b581fb0fee 0x3b1c0c0822e87bf 0xfba0c0c1fb06d6 0x6042ea83690a7a))) (q (q (w 0x606266837d06d6 0x1f1c1ef8111103d 0xdac15187c90302 0x60400487bc8303) (w 0x2620c0c2a30f92 0x2dac5f68b3d029a 0x6543fe87f702e6 0x53601182170b02)) (q (w 0x13cc0b68b6b1679 0x38c1728497029e 0x85c0a6820501ee 0x16045758cc916e2) (w 0x1e9c73887cb09fa 0xdac5ce837306c2 0x102c20383f10f5e 0x1ef40c087cd071e)))) (q (q (q (w 0x1f341b9833881ef 0x3de07b87bd0302 0x5cc1a582e51115 0x1f3412b82790fee) (w 0x804639836b0302 0x1f2c25785e701ee 0x5363d7837306d6 0x1ecc2948b830e01)) (q (w 0x15aa0a7c5f1167a 0x2dac0a783f707fa 0x1bbc3fb81731896 0x16041b087a7029a) (w 0x1f2c2578cc9042e 0x1ebc1b5881f06e6 0x8c0c087cd0f8e 0x207c3e480f71d3a))) (q (q (w 0x5361b58e7106d6 0x207c0a68e711bf9 0x39c427e414d86d6 0x7ee738836a829f) (w 0x1cf4151c1210611 0x1e2c1a5825f0e8a 0x1c12184c1731896 0x46c1ee80fb005e)) (q (w 0x1f1c064c0c90232 0x18340b886e9082a 0xeec05480210c82 0x794140806f0106) (w 0xd843d387fd04f2 0x1f2c1008195173a 0x8061b581810f9a 0x208c33f8eab0975))))))) (q (q (q (q (q (q (w 0xc2412b8093024e 0x5cc3c58b6b0696 0xdf426482010fee 0x85c01185e70bd2) (w 0x1f2c2c08cc916e2 0x1e9c0a6814f03f6 0x1f341b5837306c2 0x1f2423e87af0302)) (q (w 0x339c010412781ee 0x79403780830206 0xdac0ca8b9d04f2 0x6043e681270046) (w 0x40c5728118829b 0x5cc3c58bab04ae 0x4443e2814d0fee 0x3dc1b58195173a))) (q (q (w 0x8c09381810f9a 0x125c172806481ef 0x824032c4f31a0a 0x207a093c19709e6) (w 0x3dc5ce837119aa 0x8241e9414d86d6 0x1ef40a684f3024e 0x6043e68b9d06e6)) (q (w 0x3dc1d7836b01ee 0x1cc69340f786d6 0x1d7401081ff058e 0x79412b827b0696) (w 0x1e9c08a811b00de 0x338a093c17306c2 0x35c62688030ce6 0x5cc6258126829b)))) (q (q (q (w 0x113c1f741278b02 0x33141e0806f073a 0x1bb4265846515b6 0x53c0a681270f9a) (w 0x6540c98e710f96 0x12a407b85ab0f5e 0x36e401187f70f8a 0x20c04a41278f8a)) (q (w 0x794037814d0303 0x9e40ca819301ee 0x49c0db87cd1b72 0x602093c0230f8a) (w 0x4443e2414d80de 0x65e25087c68303 0x6043e484c9055d 0xdbc3e280f70ce6))) (q (q (w 0x2dec0104181824e 0x1ebc3d3816102e2 0x38c1b880f7087e 0x1f1409381810f7a) (w 0xf1c0a6802283cb 0x3dc1b685190f9a 0x49c0c087bd01c6 0x5cc3e1414d8f8a)) (q (w 0x268c172816103ca 0x3dc21f87af0f4e 0x6043de80e306e2 0x7ee3e681e58f8a) (w 0x6046ee814d0996 0x49c1f383e107da 0x1f320a6c4e90f8a 0x1bc0418465012a))))) (q (q (q (q (w 0x3dc1b68ecd0782 0x60401187bd01c6 0x273c3e14095824e 0x17343108b91037a) (w 0xdc434085c70b86 0x6046ee802306da 0xf9c1f087c507da 0x3ec75441ff824e)) (q (w 0x21f41f18c4914e6 0x79427884eb0606 0x24743e3812503cb 0x254414c819d05ca) (w 0x7fc3e585d115e2 0xa0404a84cb0f9a 0x10fc3d783610f4e 0x1ef4071837101ee))) (q (q (w 0xf841f681811bba 0x5343e2812707ce 0x1ed44cf87c2812b 0x38642e18aa5037a) (w 0x254328836d06e2 0x6046ee80230502 0xfb41f083e70f8a 0x1e9c0f2414d824e)) (q (w 0x67414c8af106c2 0xa0409280e312a2 0x3dc21f87af0ba2 0x1f140c087bd06e2) (w 0x79412887cc83cb 0xfb40c08ddd029a 0x1f1409383e707c2 0x13a45e281fa829b)))) (q (q (q (w 0xfb40c08ddd029a 0x1f1409383e707c2 0xdbc47681fa829b 0x37740a687c706da) (w 0x49c1f383e107da 0x63a0f2c1810f8a 0x23a417286bb0bf6 0x1b8427480950ca2)) (q (w 0x37740a687c703ca 0x49c1f383e107da 0x2560c087bd0f8a 0xc2a0a6c0590a01) (w 0x74093418f80b2 0x796079842c824f 0xfca0fdc5430c61 0x5bc21041ff8a8a))) (q (q (w 0x82653a8a9c8403 0x2a9a128c5dd1019 0xd4402c42af82fe 0xb3e2ee82ce8607) (w 0x182184c4cd14f1 0xec441240118022 0xc2e74b848680c3 0x2f5219cc5130bc1)) (q (w 0x175c6d343198632 0xda6235888486a3 0x33021b5c0f70851 0xfc02c438f8c12) (w 0xebe1b185e4807f 0x10da1b1c3630cbd 0xbbc1d543bb8dc6 0x6662e881988757)))))) (q (q (q (q (q (w 0xb0a1efc6851775 0x38441f42c38726 0xfce2c08bec87c7 0x8a136c26d0045) (w 0x9dc011426f84de 0x9e613c802284ef 0x8a15ec2bd0045 0x994011427b84f6)) (q (w 0x20e041802284cb 0x8a03ec07d0045 0x1ec011407780ee 0x71e0e3802280f7) (w 0x8a0d6c1ad0045 0x74c01140818102 0x7560ea802283a7 0x8a0efc1df0045))) (q (q (w 0x7a401141e383c6 0x7a607d86228047 0x2c3c2578b3f092d 0xdd471143f78ba2) (w 0x32a41fb848d0916 0x131434087cb0b02 0x1a345c18bb50a4a 0x390457b80f901fe)) (q (w 0xd1457681e11622 0xdb40b9832512fa 0xf9c1f68ddd06de 0x1f143d7812707c2) (w 0x1ef43d38361012a 0xaf45e541e18302 0x49c0f087c30dde 0x2540cb80950f8a)))) (q (q (q (w 0x6041f383ed1bba 0x65e3e2812707c2 0x15141b680f91a75 0xfb46ee81970f9a) (w 0x49c1f0818107ce 0x1c541a241e18f8a 0x61401044078692 0x15140f0840702de)) (q (w 0x12843e187c7064a 0x1e9c0cb87cd036e 0xfb46ee809506c2 0x1f1409383e107ce) (w 0x3dc1b889290302 0x2563e280950712 0x16a20c0c4cb1b6d 0x80a0c2c3d30356))) (q (q (w 0x6043e641978336 0x169a0f0c36d01ee 0x61408e85e7032e 0x254279837101ee) (w 0x1e7418d87c2832f 0x65c3e3867f0aae 0xdc407b8185012a 0x65c00287bc832f)) (q (w 0x35c08d419783c2 0x2ad426041e194ae 0x2c7c3de81e10ca2 0x2541b7836d01ee) (w 0xdbc55a84c483c3 0x2d5c04c436f86da 0x4643e380ff15da 0x2a0c292836f0cfe))))) (q (q (q (q (w 0x843de8443088a 0xf0403780830992 0x1e9c2b58441078a 0x2540cb87af06c2) (w 0xf9c1f681811ab6 0x26607b836d07c2 0x7821b7c0831729 0xf1c1e0806f0882)) (q (w 0x26427987bd0992 0x356c1b7802102e2 0xdb404a80f70302 0x2661f383ed07c2) (w 0x4143208b8b0f95 0x182427041e18dd2 0x193c23c8c4887c3 0x13b44cd82eb0526))) (q (q (w 0xa4e34283e10eea 0x1eba1f0c6770b51 0x66c4b143ed800a 0x7042df4409812a) (w 0x1bcc647440b847e 0x11642748c9f0f86 0x179c50184f30f9a 0x169c2fa809501c6)) (q (w 0x105e07b81970326 0x1086254814f0131 0x184446b836d0b8d 0x8121b6c7c706e2) (w 0x38c05785950366 0x47435789b8815f 0x2645ba87c70d0a 0x16642cb82fb0f9a)))) (q (q (q (w 0x2542108091015e 0x2be20b87af01c6 0x1ee406483990331 0x2c4c5b581d10ed6) (w 0x46401080ff15f2 0x1bc04185810236 0x39c43d7837f0f96 0x140c98195029e)) (q (w 0x12a43d383610132 0x9e404a80af0f7a 0xf840c981968193 0x1ef41b880f70f5e) (w 0x3624149414f815e 0x1a14166842f0b02 0x395c02682eb0e7e 0x23e451a8859046e))) (q (q (w 0x67c3d383610226 0x108404a8951033a 0x1f0c0a780c90b12 0x1f1c182893a8227) (w 0xbac39d8b5f047e 0x2164568870305ca 0x1e9c1b080ff01f6 0x67c0b8802104fa)) (q (w 0x45c0648951033a 0x2543e1814f0226 0x18142b0892e8227 0x1a041b685c91336) (w 0x1df20d9c371012a 0x2cb400686ab09aa 0x16040ac81c30d12 0x26cc0ce81b30f96))))))))) (q (q (q (q (q (q (q (q (w 0x2bc25487a706c2 0x28d40de80d901be 0x53c0648113021e 0x1732006c0950f86) (w 0x1f2c34083a91236 0xbac09b81b102b2 0x6f400682e505e6 0x37c06c810f146a)) (q (w 0x5c4010811301ae 0xd843e180c902da 0x2bc3de83710f4e 0x13d46af400d812a) (w 0x12ac1038a1f01b2 0x1f2c2c083f316d6 0xe3411982a306da 0xf843d784210696))) (q (q (w 0x2e43e3867f0812 0xd84006817305de 0x2541b880f70f4e 0x1f32006c0af0f7a) (w 0x2bc3de800d08d6 0x81c46c89f2801b 0xf7c6d78d4106a2 0x5f457786e70f8e)) (q (w 0x1a7c1fe864d0506 0xeac14c829d042e 0x144c24f80d7044a 0xd8460f87c305de) (w 0x1f2404a80f70f4e 0x28d2057c4cd001a 0x40c6b981591b82 0x2d7c1f78a6a8193)))) (q (q (q (w 0x18e422d86191022 0x9e4374880903c2 0x44e2f385910b2a 0x216432280d90191) (w 0x20e45af82e50d52 0x6740cf82790226 0x1f2404a83610f4e 0x91a064c3ed001a)) (q (w 0x2542064c0c904f2 0x1f0c06487c703b6 0x343e480af0f9a 0x1ebc0cf81628227) (w 0x1f1c1b880f707c2 0x1f3400687c90192 0x1f0c089819b015e 0x97c27a81648193))) (q (q (w 0x1bf4382874517d2 0x81c06f80d915f2 0x8cc0b982ef0546 0x19f41b6411390ce) (w 0x44c1f987cb029f 0x102402283e10f5e 0x5cc05c89e10f8e 0x2543d383610192)) (q (w 0x2bc3e6837101ee 0x1f32057c00d0f92 0x343e480090606 0x3b12006c0af0f7a) (w 0x132c1e0839d0616 0x1682057c0f708ca 0x8ec20240c99666 0x44e15b82bb050e))))) (q (q (q (q (w 0x3dc00683b1111d 0x287a0b2c7bd08fa 0x4862b584190242 0x59600681e502c9) (w 0x6c6613811d14a1 0x312c0d9c6fd17d1 0x1a041b641e187e6 0x36c0f087cb0736)) (q (w 0x1f0c25c817302c2 0x61415e87af0842 0xdc407b87a706c2 0x1f340b2800d06d6) (w 0x782102c095015e 0x1f0c0b8816101b6 0x1f2c04182790042 0x64c0ca81e703c6))) (q (q (w 0x108425c80991ce2 0x12a43d383610f5e 0x1f340b2800d06d6 0x5961028095015e) (w 0xb940b981210acd 0xf4c0cb891f0f76 0x1f341b5820502ca 0x2540068361015e)) (q (w 0xdc407b81848243 0x53c3e34165801a 0x17443e58e33029f 0x243e681650f5e) (w 0x59609087c9018e 0x133423286f301a1 0x212c3e687c30a4a 0x1ef40818b4f19e6)))) (q (q (q (w 0x53c09087c902ca 0x64e2e887cb01a3 0x2f8a0cac3af1a35 0x1f240068707004e) (w 0xd8c5f141978242 0x6540cb8cc905aa 0x1dd439c872b0ebe 0x59400687a706c2)) (q (w 0x1a1421785810822 0x64c06887cb0586 0x65609087c9012a 0x65423a8531053d) (w 0x36da0cac1210f92 0xe443e68197899a 0x11d40818c750872 0x1ef409087c901ee))) (q (q (w 0x10bc516420582ca 0x840cb87cd02e2 0xa2463a839106de 0x3dc3d386470c9a) (w 0x1f2c10281650f7a 0x1f24081809501a2 0xd8c58742178242 0x1f340b888ef1626)) (q (w 0xe4c1b781970042 0x3dc3d383610722 0x8140b287bd001a 0x85c15c81c10d62) (w 0x64c06887cb0206 0x8609087c9012a 0x108c21789a50331 0x8452d8cf5096a)))))) (q (q (q (q (q (w 0x8143d383610206 0x64c06887cb032a 0x8609087c9012a 0x35c4559841f0481) (w 0x1a1429685c51a5a 0x37245bf8112812b 0x1eba068c685064a 0xdc400681850042)) (q (w 0x443f0402181ee 0x45c013829a8023 0x19346e5411381be 0x12541fc837a822f) (w 0x65623280be8327 0x1c0a0cbc3b10551 0x12fa102cecb19b6 0xdfa10bc4c50766))) (q (q (w 0xaf41ab4225837a 0x9bc132820a8467 0x91e2a288908483 0x28d2149c0f3065d) (w 0x19240818c750b72 0xa4e15e8292853b 0xa7e25483311119 0x4a2151cac11921)) (q (w 0x118c1518a050a16 0x38c69888928253 0xc745d342b781ae 0xe9c0e585ca8587) (w 0x12f408487cc8607 0x9bc0f543059282 0xcc01889508617 0xd4639b8c3a865f)))) (q (q (q (w 0xd5e259841d0961 0xd862f5819d0b31 0x26b21b5c0051295 0xcdc119436d8cfe) (w 0x100c0a8423384f2 0x17e421e86b5086a 0x356a0a8c3890d22 0x1a4440589bb00ae)) (q (w 0x22dc139867f0256 0x4c00c812686e3 0xdee30883f4824f 0x195402e85f7176d) (w 0x259400d854d184a 0x3e3148017001e 0x7aa00bc6110605 0x71c02f820b034a))) (q (q (w 0x71e0028c3680bb 0x1e842f987fb0411 0xe660e488da8723 0x6f44e18c151649) (w 0x5c408d806f06fe 0x9e44688b7b0fd6 0x25440cd885910d6 0x21ac4a88311033a)) (q (w 0xe9e09380e30b02 0x165c27485e71a01 0x153c26243ab892e 0x1fac0b8811501f2) (w 0x2441d5837306de 0x2f121b7c48301c6 0x216a1d5c5150a0a 0x21bc66a43af836e))))) (q (q (q (q (w 0x17dc13786408767 0xf860d585a687bf 0x160c48984b70331 0xd1c4ef810c8333) (w 0x9b4105410d8c22 0x1b6c1ad86990c3e 0x6c00643478db2 0x1b6434b8015003e)) (q (w 0x8be33f8543045e 0x78a1f6c1871229 0x54010405d80ba 0x114c00ac01f0036) (w 0xf6c13c810514b2 0x64006401b8c22 0x52006c01d0026 0xdfa00fca8f0a92))) (q (q (w 0x13340a043ef9b9e 0x151c29e80148283 0x78a0a0c3090282 0x3c11781cf069e) (w 0x150c32a81cd044e 0x2024554800d06ca 0x119413c863f0c32 0x128c00f857a801f)) (q (w 0x18040d385a4803f 0x39bc42d41a78ce2 0x5460a88014839b 0x512113ca3d0c79) (w 0x24fc06d80e103c2 0x189c59841459b4a 0x57c331829718d2 0x57e2ab818507c2)))) (q (q (q (w 0x8c415a82531be9 0x1d04191834904b2 0x2d642b584190f6e 0x2d74641856706a6) (w 0x36aa118c4f3164e 0x87c24b425389aa 0x13cc071820305f6 0x22dc37083708407)) (q (w 0x133c6cb8158843f 0x1141a2831f1c16 0xaea0acc96305de 0x52050c10f0142) (w 0x64057409b8136 0xa82057c01d0026 0x6f40f141e583ca 0x9b40df878e84b3))) (q (q (w 0xaf40bd857706aa 0xcbc24b426d866e 0x2be0578886852f 0x4ac4dd80570029) (w 0x15e33f86910dc2 0x34e1408d1101a5 0xf5c2ec8c5b1189 0x1dc404883491c16)) (q (w 0x1c1438181a304ae 0x12c07d872703d6 0x28f417e819b00de 0x28ec4ff811b022a) (w 0xa04254817301c6 0x382a048c2bf00f2 0x95c2e88349118a 0x1c9c38181eb0346))))))) (q (q (q (q (q (q (w 0x66c07f80fb00de 0x326451e811b05fa 0x5cc0718a3b13fe 0xafc03c82810122) (w 0x68e27980d28123 0x38c006805710d2 0x4bc08a40918122 0x15c45b412f80f2)) (q (w 0x34048885f19a2 0xad623285de8123 0x15ea095c12b0755 0x150c23286e702fa) (w 0x24604883098996 0x3417780571139 0x3640ac433790b6 0x15c14c889d02b3))) (q (q (w 0x5cc1408a3b066e 0x216c4368899001a 0x15e04888971126 0xd1418e8517045d) (w 0x4ac44e82ef0dce 0x1b9c186830102da 0x216c02b84cb08ca 0x1f040a440578122)) (q (w 0x2dac71282b10ede 0x81a048c5811896 0x301c45180911896 0x326408d80970096) (w 0x229c0b980e30636 0x1b0406388a1114a 0x3ae4451409180f2 0xb941778059012e)))) (q (q (q (w 0x334445b412b91d2 0x1744095414984e6 0x394424788ba8257 0x524095888d1192) (w 0x8b2048c0570122 0x25dc2fd89531aca 0x25c47482e507ca 0x3423286e719a2)) (q (w 0x24602b80910012 0x217c3338203012d 0x24422381cd08aa 0x34cc6ac409180ae) (w 0x46413080d905da 0x40c35888ef1476 0x5cc448889710da 0x1ac451d82548257))) (q (q (w 0x4ac44e81030876 0x21b444c889302e6 0x24442d8891112e 0x152c716412b80ae) (w 0x14da101c6e30a32 0x191434384b106ae 0x2be462487990c5a 0x1ac4089831f01b2)) (q (w 0xa046b9843b1802 0x1b04101889d0206 0x224444b886d1132 0x157402b809110b6) (w 0x1a8c75c40578256 0x5cc0ac412b801a 0x22744b1843b005e 0x21b444c88930256))))) (q (q (q (q (w 0x2a8a095c89510b6 0x566581838b0c2e 0x39146b289530029 0x119400689630336) (w 0xf7c0ac889d0dce 0x225409584650dce 0x216c44b80570ba2 0x122c25740578122)) (q (w 0x5145284091967e 0x106448b8b59013a 0x36c0d9412b9506 0x51662583f30972) (w 0x85a0acc1a50615 0x6143f681650216 0x616335866d051a 0x5404fc81d013d))) (q (q (w 0x131461283b90cd2 0x2640d9c10b0986 0x57c291838712ca 0x23040d58e4516da) (w 0x49c33f86c10942 0x382c04581988407 0x22e1c68d33063e 0x2441fb848d02c1)) (q (w 0xc7c654875d08e2 0x49c250409189fe 0x312c03c8090824f 0x16040b98b6b07e6) (w 0x22c20082488123 0x244045c34b071a 0x5cc62583f316d6 0x49c46488cd0b02)))) (q (q (q (w 0x49e06386c10406 0x80e234808306bd 0xc82103c16d0402 0x294404e8da50062) (w 0x2a0c1a98b590832 0x1b040b980318e6a 0x13cc5ff8079018e 0x23c023422f8d3a)) (q (w 0xf144b2859b0276 0x1ec0408164811f 0xdcc4098523011e 0x36c2688da503c2) (w 0x584220841914a2 0x5cc39a8a830972 0x13cc5ff822f100a 0x31c36081270d3a))) (q (q (w 0x27c6ad408f80f2 0xee42628c250cd2 0x259404c83050216 0x155c0af83870a46) (w 0x202c33f81ab1c8a 0x454134825e8133 0x1c0476587430236 0xc7c200873f0e76)) (q (w 0x27e03c83450696 0x2b4401480271991 0x1cec765811b022a 0x27c17882e90e7e) (w 0x160403c8c4b07e6 0x22dc04c88af040e 0x22cc40588b10942 0x192014c057011e)))))) (q (q (q (q (q (w 0xf4c0af818506e6 0xbd2032c67f0356 0x36cc2f5874f165a 0x29440d882051356) (w 0x31c54183f316d6 0x12e42c0880500f2 0x80c3ea408f89e6 0x2184047816d02e2)) (q (w 0x12844348b6100ca 0x21943fb886310be 0xa602b86c10052 0x16041f98c4b013d) (w 0x25c60388a30122 0x23e0b980c7114e 0x23c279812b0e69 0x229c43888a102e6))) (q (q (w 0x1b0401481cd114a 0x2da014c0c700ae 0x169c2d283730cd6 0x2462f3808f87a6) (w 0x196204fc3090051 0x185c4ef40b78d22 0x1e444a9878f002a 0x1194114854b055a)) (q (w 0x15c014809f0dce 0x5944b281b28053 0x2db4291815f070e 0x1b0461b81ab1c8a) (w 0x19404c409f8cfe 0x13cc01840998aae 0x2644a588bd02e6 0x369204cc4a90d82)))) (q (q (q (w 0x106452881b10b1e 0x5cc27985670e6a 0x1744402894b118a 0x1e404f80990b12) (w 0xa425084a90d82 0x640b2409980ae 0x26404fc01d0026 0x1b045b080648133)) (q (w 0x217c4348667013e 0xa402b84a10132 0xcea032c309013e 0x26645888a509e6) (w 0xde5058373006d 0x1b14093c5d11145 0x3f2095c0a7111a 0x49c45240fd807e))) (q (q (w 0x8c2093c94b01fa 0x1e8c29b416582e6 0xfc1cb8393124e 0x22842f18bb11b7e) (w 0x162404c81651166 0x25c3608079024e 0x19401480570256 0x217407e885e807f)) (q (w 0x1aa01fc065007e 0x6ac1ef8e4503f6 0x174445184650dce 0x19401f80090472) (w 0xa602b8029013e 0xee400a86171cf5 0x2594261810b184a 0x57c722838701ee))))) (q (q (q (q (w 0x312c045403f8356 0x5cc2c08b6b07e6 0xfec5fb819880cb 0x2dac03282f105d2) (w 0x22542c08c4b07e6 0x1b046088523007e 0x5cc25488991006 0x128444e889710b6)) (q (w 0x19601480571006 0x1b046088523007d 0x174444a80571006 0x224c014889700ca) (w 0x307201fc3090052 0x37dc38c84770016 0x2e1f9810311de 0x904032c22519dd))) (q (q (w 0x226c012820d0e32 0x45408c80d700de 0x21b440181ab07a6 0x9642d81730206) (w 0x17442c08b6b0015 0x216c0b98025112a 0x152c035400b90da 0x1b9c232880307be)) (q (w 0xfac11640259126 0x1b9c4a980b70f22 0x224c23280250a96 0x225c01f88910016) (w 0x103a005c0570052 0xb9404840258012 0x341b6800a8053 0x11bc1838dbe807f)))) (q (q (q (w 0x1e4071803f0b9e 0xc0202bc00b067e 0x149409e400f801e 0xc44535889d190e) (w 0x1ba419f86c116be 0xc744368899001a 0x224c01f88911ae6 0x15c44b800b04f2)) (q (w 0x35cc18e83ec807f 0x3c31f88910c32 0x1ba413c803f08ca 0x3602b800d0016) (w 0x52007c6e90465 0x27c401403f8aa2 0x3e2bb800e80af 0x15e2005c00b001a))) (q (q (w 0x120c4df814f035a 0x19c40d380150416 0x7240e58585137a 0x4bc39d400d8b3e) (w 0x22e37083f480d7 0x1b044348b8706f5 0x2db407c87f48123 0x6f4360808b146a)) (q (w 0x334400586111966 0x38c0d180908133 0x246005809910be 0x3574524839f007d) (w 0x19f404b86e11352 0x52201fc00b0c22 0x24401f82ef028e 0x174c1ba89da807f)))))))) (q (q (q (q (q (w 0x383406e87710f62 0x13cc356849101a6 0x115442e886908de 0x215c432885f039a) (w 0x2c2d78091007e 0x277c63486d6807f 0x184433e8465021a 0x2c01f80918dce)) (q (w 0xe0c00a403f80ae 0x26630886e9109a 0x35a204fc0e305f5 0x1a9c2b286830a4a) (w 0x179c04c809709e6 0x18e452c8e7f0882 0x1ba430883b5020a 0xfc005805704f2))) (q (q (w 0x9402b82f8816f 0x2de005803f016e 0x37603d8081029d 0xb5c70580a50691) (w 0x1e422183dd0eea 0xb0a052c44502e6 0x9bc132875d13c6 0x24fc2f3863b04ae)) (q (w 0x1104292841914a2 0x5cc39a856706a6 0x2ffc30880790d82 0x28cc0ad40f789e6) (w 0xf640de85570fea 0x72401141279966 0x1844093402384ca 0x1f9c04b41278016)))) (q (q (q (w 0x2c09380b700ae 0x82c147814e8257 0x24d42bc8399194a 0x161438d81ab07a6) (w 0x51e00b867d0d82 0x2c02b80fd01ed 0x217207bc12b0d3a 0x3de09380f701fa)) (q (w 0x22842f185250785 0x3de005812701ee 0x3dc05b805704d9 0x184452c809881ef) (w 0x378a04cc2790dd2 0xeb40e580770216 0x1b9c5c481508217 0x51e02b81468257))) (q (q (w 0x111c1e5816d0295 0x8ac16e82d30dce 0x18dc12081b91b06 0x117c52c89df021a) (w 0x4ac0a383eb002a 0x18441ed86e705f2 0x2dc005867d00ae 0x2bc012410d81ee)) (q (w 0x2dc07b810d057a 0x1cbc00386fc804b 0x78c5688dce800f 0xc8c18f82570e76) (w 0x5cc4338bab008a 0x10ec0cd802f057e 0x22c44e82ef12c6 0x21b444c809910b6))))) (q (q (q (w 0x2c30880251126 0x28d40838da08117 0x35cc29280df01b2 0xa041e18cbd0206) (w 0x21b42d7808b1122 0x2c048800b004a 0x1494347408b80ae 0x4646fb83c31136)) (q (w 0x224c0b9810311de 0x22c093889110da 0x2c04880250016 0xb841e1409180ae) (w 0x6c0b684411126 0x9e43748675020a 0x2244048885b057a 0x15c005808b024e))) (q (q (w 0x16144de400b804a 0x13cc12782fa8037 0xa24239864e804b 0x11940fd857a80af) (w 0xbea045c6e314f6 0x1a9a048c4f3017a 0x1cea04cc6ab0436 0x89c64240af908a)) (w 0x2de0b982811802 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(2,1876181),(3,14647174209520560816132),(4,15100207189),(5,2089172),(6,626472017339735923373007716478),(7,17114341428),(8,125354191388688),(10,14631420108),(11,17114652807),(13,139103724937421),(15,77379554463064067940032672),(16,9798992004),(17,127005942472840),(18,604183958513105492052617633812),(20,69217054195936639607873588),(21,413828221588305785956144592261691656421381),(24,171523084265770160210834779044938192003104),(26,139103322087612),(27,8449347444823514849340),(28,32038895682285823443959815),(29,118761216065669),(30,69827377405997),(31,1148534466097618997),(32,17614035677213385455411782785286946820),(33,76472749417889753648914594),(34,562985691106353184),(35,7231862344207974834228),(39,35738087759892),(40,16980386007),(42,69822545518599),(43,67076786659347),(44,8322211925),(46,56221839806623086982258740),(48,990910679573217332),(49,140202833780944),(50,792723703498203155),(51,8523377665533124206727),(52,77378373754334915199254673),(53,32038674280816295408828436),(54,7637843850511506276487),(59,9731907719),(60,67),(61,1122439),(62,9731907717),(63,936845490254913669),(64,1122437),(65,1187977),(67,4161183751),(68,103910358917182),(69,9408979012007151009878),(70,7231902889799566033029),(71,71335072812815776356147252),(72,4612140935321770827796),(73,314474552821496182661750202385),(74,38388006936220545789386818),(75,138552828133500),(76,68727664771117),(77,119860458823823),(78,32039928803547739469381652),(79,563009333559468085),(80,2150190459327278769558703166464021),(82,262472608100423056806730104849),(83,16979255381),(84,468430992672440327),(86,77380624540860126845993086),(87,262463237744553761983762071556),(88,123709421002838),(89,137454054760658),(91,2150190462954056241913390176567300),(92,38388006936217794929762357),(93,1153060608063275196),(95,1040455223410819208),(96,1144040214466658388),(97,155037179535383),(99,6980034645),(100,38387896255731911054688272),(101,139102449033303),(102,954832948380205121),(103,38388006895678800341073940),(104,4686036000757518966806),(105,563000536660877332),(106,10804690952),(110,127003392024702),(114,55531041890309),(115,38085074315868360040349718),(116,10000425012),(118,117107988783156),(119,10000310324),(121,14295408692),(122,66498779337645338905329716),(126,6510272597),(128,1012672734978306524923184807953),(131,51682885386247),(133,127008022601863),(136,16980287575),(137,29140413759493),(139,30226281675577079130800132),(142,69827377856604),(144,118207298977924),(146,572014334193319983),(148,9408825884671951413410),(150,1139534415682797773),(151,218256615145492),(152,1139536614907363414),(153,69825900986415),(154,68723436593172),(155,986405429000274068),(157,11074052148),(158,20937876497287303204485386083500556341),(159,68725651234869),(160,1153061707440627872),(161,37480611406061045452939286),(162,20771297059784267152163433666025095189),(166,8322211907),(169,970583075800442688314964295726),(170,66801047699544089108652085),(171,117112150016204),(172,101166680703028),(174,123709353992340),(176,32040260898990309553471508),(177,69825498636292),(180,549493036447866899),(192,123709488152772),(196,224307217989731),(197,216060880781411),(198,140204712976574),(199,8322375767),(200,139103322087600),(201,97926681156481205154250756),(202,127008694263944),(203,7859159749997756579892),(208,1315079681447600132),(210,11611185204),(212,8043753302521682133125),(213,15369281588),(215,101166680678452),(218,1144053408674095230),(219,16980385985),(221,15101255873),(223,12953460911),(226,1324114368627269638),(227,1135033564229763177),(228,15503581351),(229,15503515783),(231,126455515504774),(232,463926290513428486),(233,12416508069),(234,11208532105),(235,2515281263461055152098503842873376),(236,16980222145),(237,572010484828905493),(238,123709958037664),(239,12416491657),(240,20771297059784267152077864721134534660),(241,101166882275492),(242,6936804524215174332468),(243,101166211170440),(244,3557031955),(245,101166882259080),(251,1806001728584532012),(252,139103522553943),(253,1148541615004549206),(255,122609976574048),(256,123154966519841),(258,14942277077604128309252),(260,139103590424764),(261,102266259734690),(262,1098981124422664244),(265,262474118224558294381086736423),(267,9076798001593970106518),(268,139102516682914),(270,1144038014773264510),(271,140202765942880),(272,252559717577876198672423862276),(273,9003074083391569305653),(274,96768030212135),(277,138554371768461),(282,33551454981404708403732486),(284,1035951623716372582),(286,1153060605781328017),(287,7449518127),(288,12483698850),(289,1139516820946174112),(290,490925348289355796),(291,1013432525932642388),(293,572025875709927444),(294,140752589611201),(296,105561505751093),(297,53882311630898),(300,101166882258983),(301,16979583063),(305,32988906004525),(306,1450159),(307,69823509822539854161035350),(309,936844940499099784),(312,609133602755144512689226924182),(313,139103255052384),(314,95118494408840),(315,12953460881),(316,1581233),(317,1450129),(322,139103523487844),(325,12550823988),(326,12013690932),(328,7896165809441477500961),(329,117110941712436),(331,414377898519199749),(334,56631493320757),(335,139095066730549),(336,846777896022474804),(337,118761551675525),(338,9002857885867223187508),(339,9002839868169239298100),(340,9002857882567748780084),(341,1139534415145902166),(343,12953198727),(344,15089914069593136472110),(346,123709823836320),(347,8449617710279448502293),(350,12953526324),(351,12886417461),(352,69827176079407),(356,15052975560844552863820),(358,32040297616812779986280454),(359,4575346525265165926444),(362,97926828775478587331739657),(363,1842018981268160520),(364,35738289020960),(365,262470492037476332792856092678),(367,46733606740021),(369,21103725760616665366321801553984733228),(382,213859440975876),(385,15973802119),(393,103915527094324),(394,1144053407936053374),(395,16980090932),(396,1139507474359156881),(407,4630945797),(408,139103723774005),(410,69825297276990),(412,123709958037649),(413,436899747228983361),(414,30225580730828577084637190),(417,563017027993190445),(419,42540468488702562094593440484603216032),(424,38085074315869460088864812),(427,47834259382294),(428,139102986444973),(430,9002839860471583375411),(431,77076695575638383357132852),(432,4612154448320548741165),(433,32039855012066195602448405),(435,97315302416444),(436,1139534415212888240),(437,1035951073892573280),(439,23204159871769938978107308483699834465748190404661),(443,106115221471368),(444,1459212463857246212),(447,96768164659336),(452,16980549684),(454,53330676531260),(455,572014334193737775),(456,9445872503453977682082),(458,103912372674668),(461,572015433638223937),(466,4095636603756207259692),(467,345768924182930827468994225950923606720565),(468,127008023109798),(469,1139534415615680718),(471,1139534415010627648),(472,16443416628),(473,1153060608197230756),(475,32038969482774016138862596),(477,77078356093389130263961686),(478,1139533865390080096),(479,140203235270695),(481,140203236507735),(487,69826370838587),(489,16443547700),(494,15053020595190753755202),(496,129757741613108),(497,46732801024005),(499,932334193106534532),(501,1148556458747240655),(503,792723703497924630),(505,56631627087879),(515,3911007016940120309782),(517,468430992672464943),(518,9076838533990616522902),(521,123709890871429),(525,134155519828115),(533,139103053660244),(536,105784551419031454325784596),(537,846777894210412596),(540,53332421566486),(541,68723839246356),(547,1013427578131185728),(548,68723839295520),(550,139103657795686),(552,932341890627543176),(560,8523395679381877866535),(561,140202162692303),(563,69823657405496341939363893),(565,15101255893),(573,14351972260597132320786),(585,1013429777422925957),(588,15101255815),(589,118761685901447),(594,3837377684774383362065),(595,9261364524272049627284),(599,59380540940356),(604,55531511914501),(606,999917878962077846),(620,14757823148216879308818),(621,9372080965826292457557),(622,1022420481855488052),(625,66498890031623878579757190),(627,1787965340110987268),(637,1567320846489067604),(657,14429610036),(696,140204712501300),(699,12953559092),(717,981902929958592674),(726,247613700076686311137898283014),(730,4058752127208774164559),(736,137453853434069),(743,140202094542912),(746,1148541614937571541),(758,4575283477618826264620),(766,1139542110049198132),(767,139103590523025),(769,1135037413527748780),(778,8523251542751781896337),(790,563017027187785773),(794,7859141735599918301236),(798,2150190453584585924434242635489284),(816,1026944425064693846),(819,1035953271506542656),(823,47834393460768),(856,57181517570055),(873,62871226962398830050476096),(877,1153061708313116862),(882,990909028627644563),(888,2576175536713659888931101622157374),(891,1751936540138848260),(893,1769950938648330244),(894,1787965337157812228),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(901,3252489),(904,3350793),(905,3285261),(907,3350799),(908,25389877416323669033009156),(911,118211795263540),(912,3350811),(913,3318049),(914,3350817),(916,3252517),(923,1769972931565568044),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(931,3285297),(934,140754468692020),(939,9408979010358152020020),(940,37480611406056647406305300),(941,1013416031379800116),(942,53330676531248),(945,37480611406061045989883948),(946,3318085),(947,69823015378970),(948,2679109),(950,3252551),(953,14794766178158820032578),(955,14610298737421724516418),(956,14942268070955837972498),(957,14647120165776485146642),(961,3318097),(963,15052948535398095282194),(970,3318109),(974,1148553159809441954),(975,3318111),(978,68726724984883),(979,80273342496875),(986,1139531664957227170),(999,1098981675520647220),(1001,139102718173317),(1016,1153060606586519697),(1017,1139532216122646624),(1024,59380540940324),(1026,68726255427661),(1031,30226281734124973664026628),(1032,17114554581),(1036,292768064666263573),(1037,47833453936662),(1038,125909249400884),(1045,1031448024222597253),(1052,68726724976693),(1059,9335065932723656384674),(1060,117661972291668),(1061,1040401339219894294),(1064,15503843494),(1068,4026966036),(1075,563003284097843253),(1081,1144032512986611838),(1083,1144040764491153513),(1086,8523595835),(1087,9445746396616225120463),(1089,8523395679932774629508),(1094,139103657705574),(1101,5838544903),(1134,69827377741886),(1140,5704745013),(1143,5838733332),(1144,4685950410921437724716),(1145,8254898198),(1146,2150173131189781296628164591108116),(1148,4161183766),(1157,314474552821518694062750154812),(1158,1067469668241670228),(1159,1134995625105686592),(1160,106115691282594),(1164,262472306053458114634320543810),(1166,1148557009576755388),(1169,1148547662855405744),(1174,1040450275608510614),(1175,69827377872990),(1181,69827377872958),(1182,139102718173331),(1184,122060287959175),(1185,69827176415297),(1186,69827377741889),(1188,9408979022453115945148),(1189,1035953273654026336),(1190,572013234078015492),(1191,1134986279256858657),(1192,3557064724),(1197,262470492037476332793191841836),(1201,68723839246372),(1202,968383332164452484),(1203,69827377635407),(1212,118761551667347),(1214,69823350833184),(1215,69825498669118),(1223,8523287566048020906046),(1224,14631444613),(1227,118761551667348),(1229,69827377725500),(1231,69823350849574),(1241,4026966052),(1245,16980336855),(1249,4161183782),(1254,9445602264933595472032),(1255,69823350874150),(1274,1153045214095073300),(1278,140204712829133),(1279,5704687652),(1284,140752992198832),(1288,15101239429),(1289,46732801359908),(1290,4685968437415044956180),(1292,69825297129510),(1298,123314344747336099095494722),(1300,68723839180817),(1303,9445881522747994710178),(1306,3557081110),(1309,3557031941),(1310,292763115857379348),(1313,563017030140862524),(1319,1139534415548506272),(1320,311992929939422362203222278210),(1321,113260906021007),(1322,17614238573116594006839822205619388460),(1327,141304223744096),(1330,8117540287063730061449),(1331,127008694296791),(1333,106115557081250),(1336,9445602263833815302289),(1345,563003286044188704),(1349,17614360282423148789742580150055354372),(1362,127008761372838),(1366,495453140528439334),(1367,8412710711890688999622),(1369,563017030140936269),(1372,1139534415213011092),(1375,1139516821281816738),(1377,1040455223477338247),(1378,141304223498304),(1381,13503588675189469765710),(1384,218257487486980),(1388,17593662578695),(1389,123709555245192),(1396,507923),(1398,572010485097603104),(1400,454892702778163205),(1401,5839044670),(1403,37480611392548597437677612),(1404,1769950940997263366),(1407,1139531666433941652),(1416,8523227183),(1417,563003284902903825),(1423,563003285440167968),(1424,16912310332),(1427,8389484636),(1430,68726054076475),(1440,1148524020469465248),(1443,127008492937429),(1450,35737282281494),(1452,563000535318634528),(1453,1153060606787821713),(1457,4685936918816468164630),(1461,3837386691975785865248),(1468,9335178535360133562461),(1470,7181320242),(1472,8523702366),(1475,141295700901952),(1478,141302344679488),(1479,130857387729111),(1480,9335151500565344010402),(1483,572024229395554336),(1485,572025876515348512),(1492,127008023158934),(1493,53330676514864),(1496,5839167558),(1498,572024229395554366),(1505,4095636594410358423596),(1509,140750441873570),(1510,4094124070),(1515,454899300049502253),(1516,8412688191693260423366),(1521,5838635016),(1524,14610384306913283522592),(1529,1153027620231151761),(1530,131400163344478),(1536,56629211316271),(1541,122408425186410819356295234),(1542,119688342092277903713206338),(1546,468430992672546863),(1547,436895898266763281),(1549,1842008535035191302),(1550,6308945939),(1551,15101239489),(1552,8523395679381877997718),(1553,463922444504784918),(1572,2150190453584585924434242635448324),(1573,3837386693622905561120),(1576,549493036985049138),(1581,98531513050719486512644174),(1582,222855202075917003446466691076),(1587,140204712829121),(1590,563003285842878496),(1591,1153045214564901024),(1592,52232909922324),(1593,9445877009802451091630),(1595,436884902143975441),(1602,53330676203540),(1605,1013430876934627488),(1607,1153045214564942039),(1608,120960776315013),(1609,69823350931504),(1612,46732801212438),(1620,53881573187643),(1622,130857387704535),(1625,130857387614374),(1628,1013431976446263501),(1630,56080931921940),(1634,9445872500154771898583),(1636,468430992873914404),(1638,69823350849558),(1639,69823350874134),(1642,139103590695076),(1643,1139528366354497600),(1648,69824827367477),(1652,139102651064525),(1654,923334691372802184),(1656,563017029335531597),(1657,127002116546625),(1660,140203236311206),(1672,563000534513369133),(1673,47834259144711),(1677,88255422209552704338296836),(1681,2150190453584585937947240675246101),(1686,572025879535558743),(1688,125908511531156),(1694,69826370846742),(1696,2576128491667288936085707345477676),(1700,30830043577577798159613956),(1703,7896165820435117408342),(1707,139103254085719),(1708,2435051291319650533380),(1712,69825901010991),(1713,139103590686896),(1714,1153061706232332450),(1718,2576175536713549185944262510354485),(1720,69825498636358),(1721,5838979125),(1723,540389003854550648213962006995134970904580),(1727,46732801130504),(1730,6308945958),(1733,6912925703),(1737,14647264289761727758386),(1741,69825498636353),(1746,68725584339012),(1753,68725584339004),(1754,31435797989182994966487072),(1764,69827176546369),(1766,9408866404422468894882),(1773,499956188252192790),(1781,139103724937380),(1783,88255274419400942188396548),(1787,2147663877),(1797,1819512527936544812),(1802,1010196854899879905402200621122),(1810,14905446628856040955950),(1817,69825498636373),(1819,2435145868011806728196),(1822,30830043577577798159638532),(1834,2535563671855448907461402672087084),(1836,9335178535360335151292),(1837,2555846079644937008643969332379670),(1843,262474421489161483201370275844),(1850,37480611406061045989883941),(1851,37480611406062145702838309),(1862,9445872502354197463202),(1866,436900846203306001),(1869,2150098845719558045365482201071620),(1872,269902968640626434002379194434),(1876,69826370871318),(1887,8523726907),(1893,1824004582758588422),(1895,2535563672762512274618840083185730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719986 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da05ec5090029 0x5cc51d885905ce 0x3de0d5837e816f 0x82082c1090041) (w 0x4e00e80130032 0x4a44b289790b35 0x4c23184c90546 0x11f433f84c90976)) (q (w 0x2b4451a40198016 0x662ab8018803b 0x19c20184e314c9 0xe8c5d483c70782) (w 0x19e009837d0992 0x4364a88e7510b1 0x24e5cd80930191 0x5e4676809b0169))) (q (q (w 0x2d6377823c8137 0x26c064c4570029 0x372204dc27b19da 0x1b42093c5dd0bb2) (w 0x2442094c32b047e 0x2d404d81df0632 0x4c13b89bb0486 0x4ae1e78762816b)) (q (w 0x51e14c8e770535 0x32ca04dc1790135 0x17cc11141498c0a 0x1134458414b8b0a) (w 0x1de03b8020829f 0x4b4662887f0029 0x13cc434412d8dda 0x227a0a8c85b10be)))) (q (q (q (w 0xccc1ad415b89b6 0x4c10c415f82f6 0xc440af87b482cb 0x520c2c2790026) (w 0x1cea0ccc51d0a16 0x6a20d1c2eb05e6 0x2041c283e9073a 0x4c10541a78546)) (q (w 0x6b600989108353 0x29aa0d8c0130625 0x4c53841b38026 0x7360098abe8373) (w 0x18d20efc01307cd 0x4c2cd42038026 0x3d600980f4840f 0x1d5a105c0130f39))) (q (q (w 0x4c6e642198026 0x88e0098e8c8437 0x28ba113c0131721 0x4c44142298026) (w 0x8be0098bca845b 0x1d6a118c01304e1 0x4c42342338026 0x1a60098068847b)) (q (w 0x359211fc01306bd 0x4c02142438026 0x36009800c8087 0x902124c013068d) (w 0x4c02e42418026 0x4e009839080bb 0xda2059c0b30029 0x1bb46628191040e))))) (q (q (q (q (w 0x8f4557424f8996 0x2ba416f8c48847b 0x126c0ef42558502 0x986287801483bf) (w 0x92436d861f0365 0x92633e86eb030e 0x9a608182811cb5 0x502136c653094d)) (q (w 0x18a0c3c6eb030e 0x5a4624406388ca 0x1194266801e84df 0x5c456c401f8de6) (w 0x4dc13581b284e3 0xe8403641b388d2 0x89c0d689cc80db 0x10e4733422786b2))) (q (q (w 0xa040818d710226 0x82147c52d183a 0x6b214dc08100f6 0x14b45b142a38bf6) (w 0xdfc13581ce855b 0x1de03e8076839f 0x32f203ec0051185 0x7145e6426b83b6)) (q (w 0x1bec17b872d03e2 0x50c17e80fb0e96 0x720f8c21500f2 0x7603c873b059a) (w 0x224444f802f02c5 0xa0447489b30532 0x25f4588821282c7 0x5cc19289cf024e)))) (q (q (q (w 0xb4e40c82988587 0x23e408f8ad10e39 0x21f419482d10a52 0x26cc01780790d1a) (w 0xbe140829901b2 0xbfc18781ad00d1 0x223446440698372 0x22ac633885c823f)) (q (w 0x1cec1a884e68373 0xb46140813f1a22 0x23346e481b710c9 0xb762ee85d911a2) (w 0x2ba170c1b710b9 0xebc44e40af826a 0xb8617088aa85eb 0x35c0718ab9113d))) (q (q (w 0xbe63d2829885ef 0x6b428480c916b5 0x19cc0bf8bf3044e 0x72430a40c98dde) (w 0x32403481cd069a 0x1a613c86ef0fe2 0x32646580191149 0x52a0e6c5cf1159)) (q (w 0x22dc457814b8ce2 0x235400c88aa844f 0x13641ea8aca85f7 0x134c37842fd8ef6) (w 0x4fc194887d0bd2 0x34b445942ff9072 0x3a8409f43018bb2 0x6442e413f9072)))))) (q (q (q (q (q (w 0x6445c430590d6 0x18c11c43079142 0x317465442399196 0x962184cae912fe) (w 0xb145e6819b0482 0xa04086829912a2 0x131c288812c84b3 0xa66175802e825b)) (q (w 0xb4a175c2811a45 0xc9466680871d36 0x36406f8281024a 0xc3652780148617) (w 0xc3e1408c010c79 0x234210fc21f1171 0xbda189c8a70032 0x355c45b42f78032))) (q (q (w 0xa0408187588633 0xc8666b88688637 0x916179824505f1 0xbce17d82f7043d) (w 0x324a009c6ef0025 0xd82131c2ed04c6 0x146c05e42f98b02 0x125c3bc8ca8817b)) (q (w 0x1cb439985610316 0x71451d832f01be 0x2ba44e180871a92 0x21f4194802f0a52) (w 0x53e0a788c88317 0x2bc40a3808703e1 0x716140895110b2 0x46a110c2211385)))) (q (q (q (w 0x2282199c1150096 0xbd444942e185c2 0xd1e28f8afe866f 0x22e21a6c8ad113e) (w 0xbec1708019036a 0xd4e302812a869f 0x12ec1e484850535 0x1a0426584650a8a)) (q (w 0x84c4e743598746 0x13c035435f864a 0xd0410989c280d7 0x84e027885900d6) (w 0xd0646180191145 0x7c21b2c08306fd 0x3fc27488bb0972 0xb940a181850412))) (q (q (w 0x59444b88e913fe 0x232443186ef0502 0x7140c5810c86d3 0x228c05a87e08317) (w 0x67c0b6817110c2 0x62c02a81f11476 0x254442c819b1bd6 0x1a414840b58502)) (q (w 0x46428f8aff10ba 0x745688a35009a 0x35c11083290e76 0xda405a80d901be) (w 0xfc42e0826680d3 0x306c07c83dd037a 0x23cc292852f1386 0xcac02a86830d16))))) (q (q (q (q (w 0x2d403482c10252 0x10ac0c2405586d2 0x216c13c86ef1412 0x5202ac36900aa) (w 0x35c2aa854f132e 0x132429281290316 0x154455889d168e 0x11844e1405586d2)) (q (w 0xcac1d180f90a4a 0x62c45581430252 0xa0405a88e913fe 0x20c04d406981c6) (w 0xda40348054816b 0x218c0dd88b080ab 0x2d1c67481fe80d3 0x22ba0e2c0690317))) (q (q (w 0x7c40728861036e 0x27fc0a5814301fe 0xa040e2833711d2 0x2e3412641c580d2) (w 0xb840e288b710d2 0x76400a405580aa 0xe8c0b2889f06de 0xd3c0098a090682)) (q (w 0xc14340801904f2 0x3240e68b8705f6 0x13a457f405580aa 0x149408a856701ae) (w 0x7165d48b4701f2 0x1f743ef86ed18dd 0x66c0f1827b0fd2 0x5b40b7810f12a2)))) (q (q (q (w 0x4a458885250692 0xb4c0de82e706be 0xc944e78ccf057e 0x1541cd833f0502) (w 0xc8c63b8d588253 0x84c19981e90443 0x71444f80e30236 0x32400c81731476)) (q (w 0xb940aa891c838b 0x634339831d071a 0xcfc0e288ad0016 0x1bc06a41558192) (w 0x641798195015a 0x2b617d8a5f043e 0x22b400583bb0281 0x55410f8a5f015a))) (q (q (w 0x15409480c905f6 0x35fc0898e3c80ab 0x226407c8057146a 0x1b2c2928b47098a) (w 0xe8c340864f08da 0x231445383130502 0x17740f985d90bb6 0x77c00a405580aa)) (q (w 0x33a426481a7127a 0xb7c16140ad9376 0xda40a780ad112e 0x2f457f40d59192) (w 0x51c0de80d70752 0xa0447c8a350656 0x216a094cba901f2 0x52009c0130296))))))) (q (q (q (q (q (q (w 0x1bbc0ec89bb1412 0x6120a0c85b04f2 0x218424b86ef09d2 0x3fc0f880e5065e) (w 0x38c47489ff0286 0x4a400982810282 0x153c03380148253 0x2fd2033cb470aaa)) (q (w 0x125c5c786450ac2 0xcbc51d88c1092a 0x50c07f81f101ca 0x227407188e913fe) (w 0x354094828100ce 0xb0c173802e8253 0x2182094c129029f 0x32b20aac227036e))) (q (q (w 0x13a416080bb06a6 0x164c24a84970c8a 0x23a44ff82e502aa 0x62c19b801301c6) (w 0x3e44964013958a 0x1254037846d1afe 0x11940718373017e 0x132c23583370302)) (q (w 0x4e1d18013116e 0x119c0de8525131d 0x2d205dc325139e 0x4a0aac2011376) (w 0x35409483a30176 0x38da009c07900aa 0x35fc51a811302e2 0x131402b80f91932)))) (q (q (q (w 0x2df45a3846d1132 0xa041d185251166 0x23145c082dd0d02 0x1e400985dd0bb6) (w 0x155411840138032 0x1254006801b08da 0x7c4072832f0682 0x39c4dd80f901fe)) (q (w 0x227c07188e913fe 0xbec189828100ce 0x4c06486810032 0x74110811a801b) (w 0x38c16f80ff01f6 0x19c44f8c991476 0x6418980c900f2 0x36009800d02e6))) (q (q (w 0x20c3f5816f0235 0xc1423280bf00de 0x3445c81b505ee 0x6400980c905f6) (w 0x4e0b2885c801b 0x7c4072814b1145 0x58c4ff814301fe 0x229c14080131122)) (q (w 0x1b0400688ab114a 0xa6c561401b829e 0x19cc508841b0042 0x5bc3ee4055899a) (w 0x2c440f383490106 0xd7c15f81bd0336 0x229c19289cf13fe 0x15444882df067e))))) (q (q (q (q (w 0x6c17088a1114a 0x8a200dc00d1156 0x22b402ac00b0dc2 0x3445288ab0036) (w 0x243c29281dc801b 0xc6404b81031096 0x3384254811f04d6 0x253c13b83648037)) (q (w 0x9244d983190336 0x46425a852504d2 0x8dc6a4889b00b6 0x36451a831d037a) (w 0x32f40818d7301be 0x6c46a814d031e 0xa7c43484a9023e 0xce418c4057801a))) (q (q (w 0x5bc0b985250fd2 0x226c02d8119096a 0x36451a83231a92 0x32f40818d7301be) (w 0x2fe2548097029a 0x36006829f00ae 0x15e4a8821510b1 0x35c0718347112d)) (q (w 0x50206ac8c900ae 0x38c1a680bb00ce 0x64254805701ae 0x2ee00680d50746) (w 0x15c07180671139 0x2ee00680d50176 0x353a009c2630025 0xbb45eb89b30336)))) (q (q (q (w 0x224400988ad0372 0xcc4006805701c6 0x4e14080bb023e 0x16c25a85250415) (w 0x36451a88691a92 0x32f408180bf01be 0x235433e888903da 0x4c455811f0036)) (q (w 0xc22006c00d0176 0xa0442c810d028e 0xa54017401380f2 0x6740cf801305d6) (w 0x17442c080a903a2 0x4e140813300f2 0x1224009816510c1 0x6c0b283048037))) (q (q (w 0xde43b48c5a8037 0x200425785d1033e 0xf442ec85db117a 0x1400d85d707ae) (w 0x31ca00dc00d0912 0x5ec0af835b0546 0xbe37782790622 0xafc42d80e304b1)) (q (w 0x6c00c85af005e 0x2ee00682810266 0x32642e882b31559 0xd6c104816d117a) (w 0x1bbc13c831d05ca 0x226443286cd11d2 0x3405d85dd0bb2 0x114400a40bb8036)))))) (q (q (q (q (q (w 0x1fac13b80830bfe 0xd044078a3b02e2 0x17441d340bf82f6 0x3fc07d89bb017e) (w 0x38c474805701ce 0x2ec1898305113e 0x6c03c80190502 0x16bc01740bb801a)) (q (w 0x2ec00d800b10ba 0x96c18a401b801a 0x6c25481110016 0xd14173830e8037) (w 0x49c1928ccf04c6 0x38c1a6402f80f2 0xbc18980b701ae 0x12a40b98a3b00f2))) (q (q (w 0xbe00d800d0032 0x1e417682e705d5 0xbaa05dc2811802 0xd144d9820f063e) (w 0x5cc05b80bb0696 0x2de1408c0100f2 0x2ee05b818f114d 0x2ea05fc00b0629)) (q (w 0x6e00d800d005e 0x12f408487d30241 0x13240ff80431282 0x394457402f99d2) (w 0x93c3cc83b30df6 0x9046388535158a 0x3ec30382c510fa 0x50c0958e7501fe)))) (q (q (q (w 0x15c09982e50336 0x12a414088e913fe 0xbe017833701c6 0x38c08b8def1425) (w 0x81406281928087 0x1c9c39586f70eca 0x22ca021c0e30086 0xbe360802f05ba)) (q (w 0xb84004811105e9 0x1e401740bb84e6 0xd3c182402f8176 0xbe05d84a9005e) (w 0xf743458c511285 0x181c2db844b07fe 0x16d205dc9cf0502 0x372417186d10c86))) (q (q (w 0x28ea062c325024e 0x3142f680bb02de 0xcbc578802d09f6 0xac438187830f2a) (w 0x2ba4043804f1c4a 0xc2c4a88859024a 0x49c140832504c6 0x22ba027c02f0952)) (q (w 0x6c02740bb856e 0x1db43cd404f801a 0x16f420e8c5b0a6a 0x1b3436886430d16) (w 0xcd206ac609064e 0x1e7c24a84710a6a 0x31439f80330c0e 0xc9413189ff04aa))))) (q (q (q (q (w 0xb7c07180d5024e 0xbc254804f0067 0x2242027c00d0036 0xbc1398ce10556) (w 0x354004803281ab 0x6c017804f04e6 0xdac449404f801a 0x396132822281ab)) (q (w 0x1bb42358895049e 0x174400d85af01aa 0x10a086c00d009e 0x45408d83e30096) (w 0x16b450a404b81c6 0x273c57480870b66 0x38c2e88281064a 0x27d41d5857c822f))) (q (q (w 0x55426586ed08ca 0x434071804b02da 0x13c2e8801b005e 0x3946b1410d801a) (w 0x43413982850dda 0x3400d804f0ba2 0x11ac44f404f80f2 0x572072c0191172)) (q (w 0x11942b981fb0272 0x22b44a486e30116 0x44433987f3099a 0x22e07280bf04e6) (w 0x43628c816d0569 0x28f42e88c4b00d5 0xc5445c810d0096 0xc4c03c8489007e)))) (q (q (q (w 0xcfc04580e300b2 0x3400d804f005e 0x1400988c08037 0x2274254800d119a) (w 0x233405b40138036 0x4e00d800d0026 0x76c00d88cd0635 0x2dc00d80131156)) (q (w 0x4e006801b119a 0x46a017c07f0041 0xdfc0378083129e 0x51c0cd89c3037a) (w 0x38c14089ff0266 0x9e44668013001a 0x233405b801b10d2 0x21a2009c00d0036))) (q (q (w 0x22ac67088b7183e 0x4c44e88b708d6 0x6ec04b403f8036 0x12e45b88690912) (w 0x222402581170065 0x34009803f00b2 0x86c5a040138036 0xb1c19e858904f2)) (q (w 0x2be43a9832d03de 0xa74358831b182a 0x233444482811ae6 0x71c434817b05f6) (w 0x4c2d788d50016 0x233405b801b001a 0x22da006c00d0036 0x2c006803380c6)))))))) (q (q (q (q (q (q (q (w 0x3600d801311aa 0x5fc13e82af005d 0x231403388a68027 0x2b440268a348037) (w 0x68c09a801d015e 0xbf46c9403f90b2 0x1ee401f800315e2 0x4d40d1873703ee)) (q (w 0xb0442c82810496 0x122400d804b8d0a 0x2262027c00d00f2 0x12a035c5d7013e) (w 0x1ac1258079019e 0x59a025c00d009e 0x2d409181090a9e 0x2a940d387e30242))) (q (q (w 0x6cc05a404f8992 0x13c42e87dd0106 0x5b417e864f0afe 0x28d40de804d0232) (w 0x3fc13887b9063a 0x7dc39d8049010e 0x36400d801d0e6e 0xb0414c803d0502)) (q (w 0x35c07180df0d0a 0x193a00dc00d0096 0x6f42e6857f05fa 0xe8c07f87b9146a) (w 0x1cdc0fb873b0d02 0x1ac44b8891003a 0xf414c82c10036 0x38c00686850502)))) (q (q (q (w 0x9ac02580d901be 0x94403c80b88037 0x6e006801b067e 0x56c04882970085) (w 0x1a7400c8067113e 0x73407f8951001a 0x1e442c805701ce 0x6c14083130192)) (q (w 0x64033889e8087 0xd44043801c8093 0x38c02481cc803b 0x10e00d80c90086) (w 0x219c51d83b70231 0x95c10781eb00de 0x258c15f8bab0336 0x5cc00682ef067e))) (q (q (w 0x6c03c83130086 0x158459382d08087 0x352444d81070232 0x37c06c8a35046e) (w 0x32f403c8d730206 0x3400d80430502 0x126005889e8037 0x28ec18f80d90081)) (q (w 0x219c1778cbd00f2 0x5cc022833f04a2 0x12e14d837e808b 0x3402180450035) (w 0x2a403a80ae8037 0x1e42e8858115e2 0x10e01e82810266 0x443f084690025))))) (q (q (q (q (w 0x11a40e7401190c2 0x1f6c13c8083055e 0x10c008800510b6 0x66c0b68171019e) (w 0x1cec4a88709025e 0x1e42d782eb0e02 0xa6401e82810266 0x1b944a087a68023)) (q (w 0x13a417285251922 0x2e0403584c902f6 0x229c1288b271642 0x3122008c69d0022) (w 0x17442c08af10816 0x3ec0e6801900fa 0x216402b813501ce 0x4418980790502))) (q (q (w 0x2cb427687868027 0x2a417582d11836 0x21dc2c083610816 0x73400c8d3100fa) (w 0x4c06b80df01b2 0xc4c03c82810b5e 0x34a009c4890022 0x2c44f815b01c6)) (q (w 0x3434e80110026 0x94405b40118036 0x340088013867e 0x2acc14740118036) (w 0x157434283010a5a 0xcb437e87548087 0x1162ee81f502d2 0x158427a82db11dd)))) (q (q (q (w 0x11409e82d10a56 0x10e414e8d7300f2 0x7040e182810226 0x10e0218103146a) (w 0x42022c4f51c29 0x4c006801b0086 0xfa008c00d0036 0x91434280138582)) (q (w 0x22840c388ac8037 0x8b201fc0e50092 0xd6445640438926 0xfc244800b1172) (w 0x4a027c0c9060a 0x1e412286851476 0x4e008804f001a 0x5ac0918a530095))) (q (q (w 0x1a4452404b82ce 0x2284058885c80af 0x1094213892e80d3 0x34c6b689670156) (w 0x193c0bb825d05fa 0x1f040c487230e86 0x7dc0018027005a 0x1d0439f873b0e02)) (q (w 0x2544160801b15e2 0x1a1403c828110b2 0x4c0278135048a 0x216a001c011001a) (w 0x19c44940138376 0x10a00dc8b11142 0x299c1d184cb048e 0x55c059402788d6)))))) (q (q (q (q (q (w 0x13340ae8c8b04da 0x6a016c17d0a26 0x440348057004e 0xfba001c00301c6) (w 0x2bc40578ad100de 0x217c0608279115e 0x66c09a873b0502 0x11ac009402792a2)) (q (w 0xa0409980268027 0x1e412286c10026 0x28d414d8224804f 0x9e402580f90212) (w 0x149405182b510be 0x24bc0b68177063a 0x181c391812f0de2 0x13a427784f7082a))) (q (q (w 0x395439f873b0336 0xa04099895101a6 0x1e40138135048a 0x6ec45c402780d2) (w 0x1a40138019060a 0xfe01f8304804f 0xbe41c782ff05d5 0x4c43a80d50176)) (q (w 0x9c071803f00d2 0x4400680030b5e 0x17a41ca81368007 0x30442888af002a) (w 0x7741f886c11162 0x6f4026811902da 0x28d41668d410a4a 0xca41958849129a)))) (q (q (q (w 0x1e46b98103007a 0x37c07180d70952 0x2ac0bb4013997a 0x1d1c392808504ba) (w 0x13e43c987970e26 0x1aa409f83fd0832 0x12d43168269003a 0x16c08c84d50c8a)) (q (w 0x13402982d11a26 0x4c51a82371a92 0xa0403c8d730206 0x32f407180df01b2) (w 0x4e0018011001a 0xf4194811304dd 0x35cc081829d1ac2 0x76342828100f2))) (q (q (w 0x9e122826910b1 0xcb427c83cd027d 0x2be460d87530f2e 0xb44129802701c6) (w 0x44c51a81c30382 0x1e46b98103053a 0xc009801d0502 0x229a001c011001a)) (q (w 0x2262009c8650376 0x60c0098009003e 0x4400188651166 0x4e06b802c8007) (w 0xa6c0108ac30471 0x133401680f101d6 0x7625480090092 0x36402080b50401))))) (q (q (q (q (w 0xc7c408811317ae 0xa046b981030876 0x22e40058005115e 0xbbc670801d10ea) (w 0x44001833f04a2 0x4c024401d801a 0xb2200fc43b0012 0x20e460d825307fa)) (q (w 0x1040f083f30506 0x36440880b50402 0x94443a82ef01be 0x16041b08489067e) (w 0x2c1b58005115e 0x338400f85af1172 0x340018011003a 0x7600680030876))) (q (q (w 0xc07180130199 0x7ec2ea4013801a 0x12428988ad02ba 0x74008801301ca) (w 0xc2a009c0e301ae 0xc1c05d801b0ba2 0x4c45988751142 0x74001801101c6)) (q (w 0x4e28182608023 0x44006843b0005 0x17541f580128007 0xec082400d800a) (w 0xad42838207097a 0x151424c817d1972 0x82008c4650996 0xa6c56d8ac3070a)))) (q (q (q (w 0x3ac0164013899a 0xb941b340138026 0x1bc200dc0350322 0x235200ec4f709de) (w 0x1a04206401f8066 0xce0018232804f 0xd614680ed054d 0xd0c5da80930eb9)) (q (w 0x1a1403c832502e6 0xf600182928077 0x40c03c82ad0129 0xae406b835c807f) (w 0x78c03781bd17c6 0x6ac1e9827903d6 0x10600182bd0206 0xb201ac0030069))) (q (q (w 0xc0401f404381e6 0x10c458403f8aba 0x77c0cc40438006 0xc23e80610a46) (w 0x136514895a8097 0xc1e98b79011d 0x17cc66a8663062e 0x472029c003009f)) (q (w 0xc01b80298052 0xa60148a42806f 0x22202bc1cb0041 0x16e005889f064a) (w 0x149408a80f9042d 0x1af406b84e90ace 0x19ac334805b0552 0x33541f0865d0cc6))))))) (q (q (q (q (q (q (w 0x227c066889d121a 0x2c1e985891122 0xc0d58173000a 0x15ac16b8a2480b7) (w 0x18fc07b844100de 0x2f345cb8605037a 0x1bd457b82cb1d7e 0x95c58882110076)) (q (w 0x25f4093834500a6 0xcfc005855d064a 0x1402d81ab02e6 0x6ac02740538006) (w 0x56c018404f8006 0x14c468804f11aa 0x14005858900b6 0x227a018c07902e6))) (q (q (w 0x56a029c00b1b36 0x14c053833b1c66 0xc600280310016 0x1d2416b807304bd) (w 0x30346058a250dfa 0x2bdc165887d172e 0xc10884f309e2 0x3b2c3a4825e80a7)) (q (w 0x15ac297809d014a 0x84407f80530ace 0x101c1a28ae91622 0xc94093897d15da) (w 0x15dc0f2405382e6 0x78c0f5805f0006 0xc0d582bd04f2 0x6b202dc00510b6)))) (q (q (q (w 0x5ec1aa84dd103a 0x21a415e82790aee 0x18602780030356 0x19e018805b09e6) (w 0x18400186850051 0xc402d81ab00ce 0x35c01240298006 0x6ac15e82a109ba)) (q (w 0x15dc46a800307a6 0x13c00180050016 0x2c02d802910d6 0x82012c031000a) (w 0xc2bb87cf0866 0x9e40f181eb00be 0xc1e981ab057a 0xc0bc823e8053))) (q (q (w 0x16e1b98da48063 0xa9202fc003035d 0xc15440618006 0x1ae00182a080cf) (w 0xa3203ec00301e5 0xc0d0407f8006 0x21e0018388810b 0xa2a044c0030761)) (q (w 0xc18b408b8006 0x24600181b0811f 0x15c2049c0030a45 0xc57b40958006) (w 0x27e0018576813b 0x17f2051c0030e31 0xc10140a58006 0x2a6001871e814f))))) (q (q (q (q (w 0x1d32055c00301e9 0xc10c40af8006 0x2ce00188f08163 0x346a023c003008d) (w 0xc07440b78006 0x2ee00180ee8173 0xe2060c0030419 0xc0d540398006)) (q (w 0x34e00182bc819f 0x69206ac0030275 0xc00740d78006 0x3660018158801f) (w 0x65a02ec00300b9 0xbc41d240038006 0x242c46e893b05d2 0x14027889281bf))) (q (q (w 0x3b3c01b404f804a 0x25146e480cf0846 0x1a1444988b300f2 0x22e4254804f116e) (w 0x13e01280050016 0x94027802910bd 0x16c46e4885e8053 0x31c5d880410d0a)) (q (w 0xa41de88a1012e 0x94449800b1172 0x10442f404f800a 0x22c401488a119e6) (w 0x1400588b9009e 0x20ac0104029804a 0x132c04984990536 0x1a2c26986ce8083)))) (q (q (q (w 0x1060208028809f 0x24ec2ec801d006d 0x9403c8005019a 0x2ec010401d864a) (w 0x8740658130804b 0x7201bc0050016 0x25c4248009019e 0x14005821d006e)) (q (w 0xca00ec0410052 0xde42d803381a6 0x32e49d85d90de1 0x1040198005088d) (w 0x3332002c029003a 0xba43b387210186 0x764ad83dd050e 0xa60d4808b00cd))) (q (q (w 0xa2020c08b0351 0xbea014c0a50392 0x2c456405180a2 0x2c00488b8814b) (w 0x2fe05f80968187 0x12e05484c90095 0x1c5c382802b0ee5 0x11ec3c384d90e86)) (q (w 0x32b444b402b82e6 0xac654857f0b02 0x3afc43e8b970c0a 0x3fc108809d0d1a) (w 0xd145748b1112fe 0xc94066875d080e 0x1e402588951132 0x8d2066c00502e6)))))) (q (q (q (q (q (w 0x2e5c0158ca90b02 0x1a345e68ebf10fa 0x25fc07f8211013a 0x101c1a28ae91622) (w 0x229c192803b0eba 0x1e40b980cd1146 0x12c42d402b800a 0x224a015c02b10ba)) (q (w 0xae01588a10096 0x3a5201dc4f11b69 0x1e402940cd8a5e 0x66c1ba8cc8819f) (w 0x6f4238837f1232 0x16045e6887d1952 0x2a2c72a84b881c7 0x31430380e3013a))) (q (q (w 0xb641a2812715d2 0x25f45888257064a 0x3afc0de8148818b 0x37c04e80e3979a) (w 0x24c14d80c51162 0x25f41a282d91622 0x1419288af024e 0x9d43018640818b)) (q (w 0x1dc2348ced0dea 0x8040aa809304f6 0x1e436080c502da 0x1de002802b019e) (w 0x3b2c49d84230861 0x1cfc04e8a190f3e 0x84407f80e3059a 0x25f41a284071622)))) (q (q (q (w 0xba04ec127064a 0x24c13d84690216 0x174404e816d0402 0x22bc03c80771296) (w 0xbe002802b019e 0x35da03bc0b50fa9 0x1ddc16b807100e6 0x1dc0b880cd144a)) (q (w 0x54427884eb1376 0x219442f848909e6 0x1f5413d86d280e3 0x159c2b281710882) (w 0xe437e407390be 0x201404c80b3181a 0xe625c86851336 0x303456882710df9))) (q (q (w 0x21a44dd8077182e 0x12e40b080db0072 0xa6c038807310c2 0x14432885f0126) (w 0xe40598ae8813b 0xe6342899b0132 0xe443489bb00ed 0x1c4039809d02e2)) (q (w 0x217c04988610536 0x1e4017800510ca 0x21c4029402f8056 0xbc42e802b1142) (w 0x5ec0d683548057 0x6a40df802f813e 0x27c06b80610116 0x224069807d007a))))) (q (q (q (q (w 0x14e0698376807b 0x35c02f805d0041 0x34c049802f03fa 0x14a02ec02b04f2) (w 0x2372029c07b0396 0x290c01c80990166 0xe603c868509e6 0xaa012c0b90049)) (q (w 0x1bbc04b405f807a 0x17c4488039045e 0x228406988a71146 0x14015833f00ba) (w 0x36402080a68057 0x366c19040238046 0xac01f80590952 0x10608888688073))) (q (q (w 0x25a01cc03d0071 0xe401584a904b6 0xbc06b806a8073 0x96069809f004a) (w 0xe2029c27900a6 0x230201cc02b007e 0xaa01fc005050a 0x34202ec0390632)) (q (w 0xc94754881b1bb6 0x217c457805f8206 0x186002802b0072 0x252a01ec03d00ba) (w 0x164063806100a6 0xe4015803d1126 0x8f4647402b800a 0x4b437684cb08ca)))) (q (q (q (w 0x228c0158661000a 0xe600288c1000a 0xe601c84a9007d 0x104a01ec46b0055) (w 0xad40108bd9073a 0x132c0be80931972 0x14e002849908ca 0x228c01e802b0cc2)) (q (w 0xcc430403d800a 0x193467888f48067 0xd244cf82bb021e 0xac2ae8b110476) (w 0x37244a28423064a 0xa1c5e1405d8d0a 0x3334299823b0b76 0x2bcc6e483430576))) (q (q (w 0x1a141928103128a 0xb201cc039007a 0xe4019403d80fa 0xaa019c0050056) (w 0x2840f040118022 0x13c2c080e1165a 0x7406f88f508e2 0xac2ae805d100a)) (q (w 0x24ec2ec88dd0846 0x2ba4342834300f2 0x2f0a00ec3250066 0x32c1ea8db305d2) (w 0x1764402805d0686 0xcc015855d1276 0xe63428079064a 0x1464057817d0619))))))))) (q (q (q (q (q (q (w 0x22ac01586ed0036 0xf4448401b8022 0x7642e802b003a 0x229401c80131121) (w 0xcc015801d0ba2 0x4e008885d0036 0x1574009833f00d1 0x47a008c0110056)) (q (w 0xaec57985bb19e6 0x12a408183251a7a 0xcc02f80108027 0x7601e802a8037) (w 0x4e008801b0025 0x24009801d006d 0x212004c0110056 0x132008c7010e4e))) (q (q (w 0x11dc3f083571626 0x226c05188110136 0x4642248df700de 0x5cc6368c8516aa) (w 0x40c461800b0912 0x240028341117a 0x362a5800c8027 0x230c0058013115e)) (q (w 0x24002834103f2 0x1e44618019007e 0x2c2009c009000a 0x90c05e80150aa2) (w 0x22b44fe86e1012a 0x2417d8009015a 0x193c25282ce8037 0x2d414484770fd2)))) (q (q (q (w 0x122440881d70146 0x3214004817311aa 0x101c08181731bee 0x5cc21c8c4b16d6) (w 0x362c0c781110b02 0x44400f81030ba2 0x4c03c801b0012 0x7600481528037)) (q (w 0x58425c80db0df5 0x2dac00e873d09d6 0x5cc01d8c4b07e6 0x17442c08079060e) (w 0x14400488d10026 0x2c0248059017e 0x1f7200dc0090036 0x7405a87371452))) (q (q (w 0x12c45688110626 0x5cc5b58c4b0012 0x58200ec5d10b02 0x5cc2e884f3028a) (w 0x7c00e8048803f 0x6c03c81730892 0x7600480130626 0x2423580631159)) (q (w 0x2942a28052803f 0x2400e8307003e 0x114080895a803b 0x2d6452a401f89da) (w 0x2dac589801f0ace 0x17442c084491896 0x1145f4401f82ea 0x7c03a87110e16))))) (q (q (q (q (w 0x28c144847716fa 0x321462581191bee 0x31c2c0817316d6 0x7e2e88d8b0206) (w 0x382c008876505a9 0x19bc62581191bee 0x1f7c1008a290892 0x22e44598811016a)) (q (w 0x31c03e8103005a 0x242e88079003e 0x6c2e880c70092 0x46004801d0026) (w 0x3962009c52b1845 0x1b433180150a42 0xa6c0e583030b9a 0x23c4dd80930042))) (q (q (w 0x21cc04386810746 0x444658009115a 0x9c00a401b8012 0x23415c838101f2) (w 0x32b42e68029037a 0x19c13f866b0cda 0xe8c04789bb0176 0x35404386810102)) (q (w 0x22b400888cb0036 0x2a44398ba8802b 0x2445680111196 0x24c02b8c208037) (w 0xc1c0b98a830a4a 0x21cc00483590746 0x12445680111196 0x294200ec0090036)))) (q (q (q (w 0x110420c83c500b6 0xc1c0b98a83163e 0x234404083590746 0x2445680111196) (w 0x12200ec805003a 0x5200dc0090036 0x7446a40158012 0x2400d88c3002a)) (q (w 0x30a00ac079000a 0x6e004848901fa 0x226c12080650145 0x321408c8df700de) (w 0xf406088b902e6 0x22400d800100fa 0x1cea000c0090206 0x4024401d9452))) (q (q (w 0x2403c80150036 0x21440cc80aa8003 0x244001401599f2 0x120400a81d30392) (w 0xe00b807d00fe 0x11c120822b1245 0x3541c289910182 0x5c001829b0042)) (q (w 0xe002807d0112 0x120401a81d50029 0x224011801701ba 0x204402a80030012) (w 0x2400880c90016 0x743f140038002 0x37dc05a889b000e 0x5cc08c844916aa)))))) (q (q (q (w 0x47c46280431022 0x1e00581030032 0x14946c283bf0969 0x1c00ac1030786) (w 0x4001801100f2 0xbc03d80d88003 0x21ac13c80d3004a 0x2da001c0090002)) (q (w 0x37dc3bb83630e52 0x5c4589801311de 0xc2003c5810206 0x1c3ea808308d2) (w 0x5443186670872 0x218443280410206 0x12400180790002 0x7340078009000a))) (q (w 0x2400080030032 0x4006885e800b 0x7340888005001e 0x12400080030032) (w 0x122400540018012 0x30002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u101 Z1932 101),Z2797⟩,⟨⟨(R u100 Z183 100),Z4091,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨(R u12 Z521 12),(R u78 Z1532 78),(R Z2355 u14 14),Z3323⟩,⟨(R u79 Z812 79),(R u100 Z1751 100),(R u57 Z2490 57),Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z2851⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1335,Z2166,Z3167⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1557,(R u78 Z2375 78),Z3449⟩,⟨(R Z904 u20 20),(R u100 Z1798 100),Z2586,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),Z2011,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2220,Z3211⟩,⟨(R u78 Z716 78),Z1609,Z2413,Z3525⟩,⟨(R u27 Z954 27),(R (R u100 Z1865 100) u116 116),(R (R Z2618 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,Z2052,(R u121 Z2938 121)⟩,⟨(R u12 Z474 12),(R u85 Z1490 85),(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨(R u79 Z770 79),Z1659,Z2439,Z3633⟩,⟨Z1032,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2824⟩,⟨⟨(R u78 Z287 78),Z4099,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 (R u27 Z1251 27) 57),Z2117,(R u57 Z3112 57)⟩,⟨(R u79 Z551 79),(R u78 Z1538 78),Z2361,Z3351⟩,⟨Z830,Z1755,Z2541,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R Z1983 u167 167),(R u120 Z2888 120)⟩,⟨⟨(R Z375 u136 136),Z4128,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1339,Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z651 78),(R u27 Z1566 27),Z2385,Z3491⟩,⟨Z923,Z1808,(R Z2591 u116 116),Z3774⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u85 Z1159 85),(R (R Z2034 u36 36) u56 56),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1452 21),(R u100 Z2251 100),Z3231⟩,⟨(R u78 Z720 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3550⟩,⟨Z969,(R (R u100 Z1869 100) u116 116),(R Z2642 u116 116),Z3870⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1217 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z2942 121)⟩,⟨(R u78 Z491 78),Z1504,Z2329,(R u120 Z3299 120)⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨(R Z1040 u116 116),(R u101 Z1895 101),Z2770,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨(R u78 Z293 78),Z4114,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u12 Z567 12),(R u78 Z1542 78),Z2367,Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2554,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u120 Z2900 120)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u27 Z1355 27),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3196⟩,⟨(R u78 Z703 78),Z1583,Z2394,Z3503⟩,⟨Z927,(R u100 Z1845 100),Z2600,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1169 85),(R u100 Z2044 100),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1470 u157 157),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z754 79),Z1643,(R u79 Z2424 79),Z3604⟩,⟨Z1016,(R u37 Z1876 37),(R u60 Z2649 60),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4083,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1222,(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨(R u78 Z503 78),Z1515,Z2340,Z3306⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1704 65) 101),Z2472,Z3651⟩,⟨(R u21 Z1050 21),Z1905,(R Z2777 u56 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z334 79),Z4118,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2158,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u78 Z1546 78),(R u78 Z2371 78),Z3417⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),(R (R Z2563 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4029 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2198,Z3207⟩,⟨(R u78 Z709 78),(R u79 Z1595 79),(R Z2408 u15 15),Z3519⟩,⟨Z933,(R u100 Z1855 100),Z2610,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨(R u12 Z462 12),(R u85 Z1482 85),(R u37 Z2287 37),Z3260⟩,⟨(R u79 Z764 79),Z1655,(R u79 Z2428 79),Z3611⟩,⟨Z1023,(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4087,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1226 120),(R u57 Z2083 57),(R u121 Z2981 121)⟩,⟨Z512,(R Z1525 u14 14),(R Z2351 u14 14),Z3318⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1734 u36 36),Z2485,Z3666⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),(R u120 Z2793 120),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2804⟩,⟨⟨(R u100 Z186 100),Z4092,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1242 57),(R u121 Z2102 121),Z3105⟩,⟨(R u27 (R u12 Z522 12) 27),Z1533,Z2356,Z3325⟩,⟨(R u79 Z813 79),(R u100 Z1752 100),Z2511,Z3694⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2852⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1336,Z2167,Z3168⟩,⟨(R u79 (R u78 Z645 78) 79),(R u27 Z1558 27),Z2376,Z3473⟩,⟨(R Z906 u20 20),(R u100 Z1799 100),(R Z2588 u116 116),Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2020,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1445 u76 76) u91 91) u124 124),Z2221,Z3225⟩,⟨(R u78 Z717 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3545⟩,⟨(R u27 Z956 27),(R u100 Z1866 100),(R (R Z2620 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u120 Z2053 120),(R u121 Z2939 121)⟩,⟨(R u12 Z475 12),Z1496,(R u101 Z2317 101),Z3293⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1666 1) 37),Z2444,Z3635⟩,⟨(R Z1037 u116 116),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4000,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),Z2826⟩,⟨⟨(R u78 Z288 78),Z4100,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1268 121),Z2122,(R u57 Z3117 57)⟩,⟨(R u79 Z556 79),Z1539,(R u78 Z2362 78),Z3353⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,Z2547,Z3704⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4021 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u120 Z2893 120)⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1340,Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z654 78),(R u27 Z1571 27),Z2387,Z3495⟩,⟨Z924,Z1809,Z2592,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R (R Z2036 u36 36) u56 56),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1456 21),(R u100 Z2254 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3598⟩,⟨Z972,(R (R u100 Z1870 100) u116 116),(R Z2643 u116 116),Z3871⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨(R u78 Z492 78),Z1507,Z2330,Z3300⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z1041 u116 116),(R u101 Z1896 101),Z2771,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),Z1957,(R u120 Z2838 120)⟩,⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u12 Z570 12),(R u78 Z1543 78),(R u78 Z2368 78),Z3376⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2557,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u120 Z2901 120)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u27 Z1358 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u78 Z704 78),(R u79 Z1587 79),Z2399,Z3505⟩,⟨Z929,(R u100 Z1846 100),Z2601,Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3239⟩,⟨(R u79 Z755 79),Z1645,Z2425,Z3608⟩,⟨Z1017,(R u37 Z1878 37),(R (R (R Z2670 u20 20) u36 36) u56 56),Z3901⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4084,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R u121 Z2978 121)⟩,⟨(R u78 Z504 78),Z1518,Z2341,(R u120 Z3310 120)⟩,⟨(R u12 Z796 12),Z1712,Z2482,Z3661⟩,⟨(R u21 Z1052 21),(R u37 Z1906 37),(R u120 Z2790 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z335 79),Z4119,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2161,(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1548,Z2372,Z3418⟩,⟨Z883,(R Z1788 u36 36),(R (R Z2565 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2217,Z3208⟩,⟨(R u78 Z713 78),(R u79 Z1599 79),Z2409,Z3521⟩,⟨Z934,(R u100 Z1857 100),Z2613,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R u120 (R u100 Z2049 100) 120),(R u121 Z2935 121)⟩,⟨(R u12 Z463 12),(R u85 Z1484 85),(R u37 Z2290 37),Z3261⟩,⟨(R u79 Z767 79),Z1656,Z2429,Z3612⟩,⟨Z1026,(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37),Z3907⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4088,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1227 120),Z2086,(R u121 Z2982 121)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1527,(R Z2352 u14 14),Z3319⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1735 u36 36),Z2486,Z3668⟩,⟨(R u85 Z1061 85),(R u37 Z1911 37),(R u120 Z2794 120),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2806⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4093,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨(R u27 Z528 27),(R u78 Z1536 78),Z2358,Z3327⟩,⟨(R u78 Z818 78),(R u100 Z1753 100),(R u121 Z2516 121),Z3697⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4017 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u37 Z1973 37),Z2858⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,Z1337,Z2168,Z3178⟩,⟨(R u79 (R u78 Z647 78) 79),(R u27 Z1560 27),Z2382,Z3475⟩,⟨Z920,(R u100 Z1800 100),(R Z2589 u116 116),Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2026,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1447,Z2222,Z3226⟩,⟨(R u78 Z718 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3546⟩,⟨(R Z959 u20 20),(R (R u100 Z1867 100) u116 116),Z2640,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z2940 121)⟩,⟨Z479,Z1500,(R u101 Z2320 101),Z3294⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨(R Z1038 u116 116),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨(R u78 Z290 78),Z4101,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u121 Z1271 121),Z2126,(R u57 Z3118 57)⟩,⟨(R (R Z562 u76 76) u91 91),(R u78 Z1540 78),(R u78 Z2365 78),Z3355⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2551,Z3706⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R u101 Z1986 101),(R u120 Z2894 120)⟩,⟨⟨Z392,Z4132,Z392,Z392⟩,(R u27 Z1352 27),Z2188,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z656 79),(R Z1577 u15 15),Z2388,Z3500⟩,⟨Z925,Z1811,(R Z2593 u116 116),Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1461 21),(R u100 Z2260 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z722 78),Z1633,Z2420,Z3602⟩,⟨(R Z983 u91 91),(R u37 Z1873 37),(R Z2644 u116 116),Z3872⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,Z1219,Z2064,(R u121 Z2944 121)⟩,⟨Z495,Z1511,Z2332,(R u120 Z3304 120)⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z2465,Z3645⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),(R Z2775 u56 56),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),Z1958,(R u120 Z2839 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4116,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1544,Z2369,Z3384⟩,⟨(R u85 (R u65 Z868 65) 85),Z1783,Z2560,Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4027 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u120 Z2905 120)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u78 Z705 78),Z1588,(R Z2404 u15 15),Z3506⟩,⟨Z930,(R u100 Z1849 100),Z2604,Z3816⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1180,Z2046,(R u121 Z2932 121)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u85 Z1478 85),(R u37 Z2281 37),Z3258⟩,⟨(R u79 Z762 79),Z1653,(R u79 Z2426 79),Z3609⟩,⟨Z1018,(R u37 Z1879 37),Z2700,Z3903⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4085,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z2979 121)⟩,⟨Z505,(R Z1521 u14 14),Z2343,(R Z3313 u124 124)⟩,⟨Z797,Z1729,Z2483,Z3663⟩,⟨(R u21 Z1057 21),(R u37 Z1907 37),(R u120 Z2791 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2849⟩,⟨⟨(R u79 Z344 79),Z4122,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2164,Z3158⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1553,(R u78 Z2373 78),Z3445⟩,⟨Z901,(R u100 Z1796 100),(R (R Z2566 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1431,Z2218,Z3209⟩,⟨(R u78 Z714 78),(R Z1601 u91 91),Z2411,Z3522⟩,⟨Z936,(R u100 Z1859 100),(R (R Z2615 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1204 u20 20) u56 56),(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨Z469,(R u85 Z1487 85),(R Z2299 u173 173),Z3262⟩,⟨(R u79 Z768 79),Z1657,Z2435,Z3613⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3908⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨(R u12 Z516 12),(R u78 Z1529 78),(R Z2353 u14 14),Z3321⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1749 100),Z2487,Z3670⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u120 Z2795 120),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),(R u101 Z1936 101),Z2823⟩,⟨⟨(R u78 Z284 78),Z4094,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨(R u27 Z532 27),Z1537,(R u78 Z2359 78),Z3328⟩,⟨(R u78 Z819 78),(R u100 Z1754 100),Z2537,Z3701⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u120 Z2887 120)⟩,⟨⟨(R Z374 u136 136),Z4127,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1338,Z2169,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1562,Z2383,Z3488⟩,⟨Z922,(R u100 Z1801 100),(R Z2590 u116 116),Z3769⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,(R u85 Z1158 85),(R (R Z2032 u36 36) u56 56),(R u57 Z2925 57)⟩,⟨⟨(R Z429 u137 137),Z4149,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1449 21),Z2250,Z3227⟩,⟨(R u78 Z719 78),(R (R Z1630 u64 64) u160 160),Z2416,Z3548⟩,⟨Z968,(R (R u100 Z1868 100) u116 116),(R Z2641 u116 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R u100 Z2055 100),(R u121 Z2941 121)⟩,⟨(R Z484 u14 14),Z1501,Z2325,(R u120 Z3298 120)⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R Z1039 u116 116),(R u101 Z1894 101),Z2753,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨(R u78 Z291 78),Z4102,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1280 121),Z2135,Z3129⟩,⟨(R u12 Z566 12),Z1541,Z2366,Z3357⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2553,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4024 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u101 Z1987 101),(R u120 Z2899 120)⟩,⟨⟨Z395,Z4133,Z395,Z395⟩,(R u27 Z1353 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z702 78),(R u79 Z1582 79),Z2390,Z3501⟩,⟨Z926,Z1817,Z2594,Z3795⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2043 100) 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),(R (R Z2272 u76 76) u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z723 78),Z1638,(R u79 Z2421 79),Z3603⟩,⟨(R Z988 u91 91),(R u37 Z1875 37),(R Z2645 u116 116),Z3899⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨(R u78 Z502 78),Z1513,Z2335,(R u120 Z3305 120)⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1703 65) 101),Z2470,Z3649⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u78 Z2370 78),Z3390⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R (R Z2562 u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2197,Z3206⟩,⟨(R u78 Z706 78),(R u79 Z1589 79),(R Z2406 u15 15),Z3517⟩,⟨Z932,(R u100 Z1851 100),Z2607,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u120 Z2047 120),(R u121 Z2933 121)⟩,⟨Z459,(R u85 Z1481 85),(R u37 Z2284 37),Z3259⟩,⟨(R u79 Z763 79),Z1654,(R u79 Z2427 79),Z3610⟩,⟨Z1020,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,Z1225,(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨(R Z509 u76 76),(R Z1524 u14 14),Z2346,Z3317⟩,⟨(R (R Z801 u14 14) u15 15),Z1732,Z2484,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u120 Z2792 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2850⟩,⟨⟨(R u79 Z346 79),Z4123,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1331,Z2165,Z3166⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u27 Z1554 27),(R u78 Z2374 78),Z3447⟩,⟨Z903,(R u100 Z1797 100),(R (R Z2567 u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z2009,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1443 u76 76) u91 91) u124 124),Z2219,Z3210⟩,⟨(R u78 Z715 78),Z1606,(R u79 Z2412 79),Z3524⟩,⟨(R u27 Z953 27),(R u100 Z1862 100),(R (R Z2616 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨(R u12 Z473 12),(R u85 Z1488 85),(R u101 Z2304 101),Z3263⟩,⟨(R u79 Z769 79),Z1658,Z2437,Z3632⟩,⟨Z1029,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4090,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1235,(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1530,(R Z2354 u14 14),Z3322⟩,⟨(R u79 Z811 79),(R u100 Z1750 100),Z2488,Z3689⟩,⟨(R u85 Z1064 85),(R Z1931 u166 166),Z2796,Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
