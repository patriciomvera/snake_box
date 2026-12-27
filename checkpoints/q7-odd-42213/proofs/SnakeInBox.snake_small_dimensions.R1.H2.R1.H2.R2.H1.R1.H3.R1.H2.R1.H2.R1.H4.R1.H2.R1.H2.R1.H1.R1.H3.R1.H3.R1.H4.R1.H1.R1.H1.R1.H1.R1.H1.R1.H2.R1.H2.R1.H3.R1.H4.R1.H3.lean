import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2743000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981379) (lf 57349) (lf 57349)) (lf 11879653543) (lf 1712209) (lf 9445881521099734106334)) (node (lf 40133852274697) (lf 26941055115281) (lf 69825364418639) (lf 3244337)) (node (lf 12147957909) (lf 1384601) (lf 136905372803241) (lf 3342703)) (node (lf 158336117121040) (lf 11953832472922519257092) (lf 141303419347177) (lf 16107462768))) (node (node (node (lf 873787397950718084) (lf 14362083414) (lf 873787397950718084) (lf 873787397950718084)) (lf 876603) (lf 16107839694) (lf 3260675)) (node (lf 11611021453) (lf 132503030833297) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 118207768879251) (lf 1548349) (lf 62129722662957) (lf 15771762704)) (node (lf 29140078338053) (lf 118211393151111) (lf 679987) (lf 15771959336))) (node (node (node (lf 13221798021) (lf 17046683744) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 52232641470535) (lf 3162391)) (node (lf 2951695242168969052168) (lf 12282388627) (lf 1062977070778040484) (lf 3342667)) (node (lf 13745439023113) (lf 1564859) (lf 69826572574767) (lf 126454038577176)) (node (lf 8412526040113556504708) (lf 745549) (lf 17114783975) (lf 136351522422836))) (node (node (node (lf 11208417415) (lf 16643981419) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 9076798002144061472918) (lf 3195173)) (node (lf 10403094675) (lf 34088551858198) (lf 127008828350631) (lf 3162467)) (node (lf 1269901) (lf 2105533) (lf 8855513644349823500462) (lf 1597603)) (node (lf 100617059360903) (lf 7449731143) (lf 8523833403) (lf 589891)))) (node (node (node (node (lf 286727) (lf 17046683715) (lf 286727) (lf 286727)) (lf 11879653541) (lf 53331750395977) (lf 9445881518900173848766)) (node (lf 79791760533807327459983364) (lf 11216124826914795126800) (lf 140202699579599) (lf 3195187)) (node (lf 1237015) (lf 1116992775226982552) (lf 1925227) (lf 83572547584016)) (node (lf 417827) (lf 1630279) (lf 141303419314385) (lf 17046683683))) (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 6107619411) (lf 3350935)) (node (lf 9731956871) (lf 16174686353) (lf 59930162520133) (lf 3227973)) (node (lf 118207768879239) (lf 1423205656064114732) (lf 68726792429613) (lf 139647641436176)) (node (lf 88255274414894044026257412) (lf 1035941177349128326) (lf 2023635) (lf 139649252048936))) (node (node (node (lf 2617319431) (lf 131956697071716) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 51682885648454) (lf 3293463)) (node (lf 936828446616682632) (lf 29140480991253) (lf 1892455) (lf 3293521)) (node (lf 13745371906056) (lf 1564847) (lf 110620845065368920025317422) (lf 136349643374616)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 16577781943) (lf 13087719478))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 16711884953) (lf 3211559)) (node (lf 7748434236364146507923) (lf 12819292327) (lf 8781695141208057757862) (lf 3342691)) (node (lf 10403111055) (lf 565315) (lf 62129856946257) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 4058707078566841466894) (lf 68727732019261) (lf 786499)))) (node (node (node (node (lf 1106053) (lf 15301640264) (lf 1106053) (lf 1106053)) (lf 15637749897) (lf 53331750395921) (lf 17249067249)) (node (lf 84122371432581) (lf 11879702673) (lf 139652943757518) (lf 3277117)) (node (lf 47830433718279) (lf 4094124059) (lf 1007723) (lf 100065222246416)) (node (lf 1466531) (lf 47833655336967) (lf 9445818464107209818288) (lf 11274838056))) (node (node (node (lf 2508919334607006007301) (lf 139652339056726) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1925307) (lf 1761491) (lf 3195149)) (node (lf 11745222791) (lf 3557187603) (lf 59380406698052) (lf 3211591)) (node (lf 118209782145171) (lf 1548469) (lf 132507057823917) (lf 98966247473176)) (node (lf 125905424130181) (lf 44535120437257) (lf 2056371) (lf 12080185396))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 122610110881991) (lf 3326235)) (node (lf 1204243) (lf 29140413874196) (lf 61029808136231) (lf 3342675)) (node (lf 972861642219094152) (lf 17114325179) (lf 132507192058063) (lf 11275624488)) (node (lf 56628540203047) (lf 5436448837) (lf 17249018089) (lf 125356540198966))) (node (node (node (lf 40133852209159) (lf 139654083887216) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 549490837693284378) (lf 3162411)) (node (lf 1243006692703223812) (lf 1499305) (lf 132506789404901) (lf 3309933)) (node (lf 104463940632718) (lf 1614019) (lf 62129789829200) (lf 15302156388)) (node (lf 22542605918217) (lf 14027448463) (lf 8389492796) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 16107044936) (lf 1335431) (lf 1335431)) (lf 483373) (lf 62128917192721) (lf 3187075)) (node (lf 756688309476966532) (lf 97318390276241) (lf 53332622835744) (lf 3211583)) (node (lf 10256632912558071889926) (lf 12819325083) (lf 2056427) (lf 117657408552976)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 1007699) (lf 11275075624))) (node (node (node (lf 13221568645) (lf 1925216) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 1777861) (lf 3195157)) (node (lf 1187857) (lf 12282405043) (lf 128108474425509) (lf 3195211)) (node (lf 118209782145159) (lf 69823216705591) (lf 69826572574823) (lf 10201137176)) (node (lf 6641602578041397330052) (lf 43985364631560) (lf 1126035161941164210) (lf 126455917625396))) (node (node (node (lf 13355786375) (lf 15436054630) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 9076798002144061571270) (lf 3277089)) (node (lf 5570207763) (lf 34638307680279) (lf 56631426072614) (lf 3277151)) (node (lf 1269907) (lf 1564861) (lf 140203773452495) (lf 12215148598)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 8523849851) (lf 131953610063926))) (node (node (lf 22541666164741) (lf 1450033) (lf 53332690001999) (lf 3309867)) (node (lf 1220755) (lf 1482921) (lf 132506789404841) (lf 3244399)) (node (lf 122058542596238) (lf 1613893) (lf 62129655382064) (lf 1925155)) (node (lf 22542538801160) (lf 16040845519) (lf 69827176546398) (lf 1597547))))) (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 53331750412361) (lf 9445881521099734106302)) (node (lf 40134926016521) (lf 62125695672361) (lf 12913153249393756520526) (lf 3260721)) (node (lf 12147925125) (lf 2039977) (lf 1117020816129425576) (lf 3252619)) (node (lf 1335331) (lf 11953940561512599404548) (lf 132507057856721) (lf 16644333688))) (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 14027440272) (lf 3293443)) (node (lf 94567664820356) (lf 11879653521) (lf 15504023779) (lf 3350935)) (node (lf 10268893319) (lf 68723570860085) (lf 68727060930637) (lf 131951059927056)) (node (lf 55528894341157) (lf 127007486173319) (lf 67076786634802) (lf 131952670539816))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 52232641470487) (lf 3211543)) (node (lf 79724190736521) (lf 6863008549520194945170) (lf 1044961022799544484) (lf 3178833)) (node (lf 18143619768329) (lf 17114325179) (lf 69826438291535) (lf 10201423896)) (node (lf 1368103) (lf 647235) (lf 17114783959) (lf 12080611380))) (node (node (node (lf 13355901063) (lf 16644923512) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 9076798001593970114710) (lf 3227941)) (node (lf 10403111059) (lf 30239925518358) (lf 131407143297191) (lf 3195235)) (node (lf 1548443) (lf 2105521) (lf 9372026984762365821102) (lf 589859)) (node (lf 127005875364007) (lf 5302181903) (lf 8255135803) (lf 1597512)))) (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (lf 11342749833) (lf 62127843418185) (lf 9408965512754617893054)) (node (lf 79791760605864921497911300) (lf 11216124826914660876304) (lf 14967038159) (lf 3178813)) (node (lf 30238247673875) (lf 1531963) (lf 893035) (lf 10939924496)) (node (lf 811043) (lf 47834058006599) (lf 9445818464107210014928) (lf 17046986878))) (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 5839151123) (lf 3178761)) (node (lf 96216999387271) (lf 1466419) (lf 59930162520101) (lf 3293509)) (node (lf 118209782161559) (lf 12685107381) (lf 110016382146554406048989228) (lf 10200834072)) (node (lf 95119098552453) (lf 44535120453701) (lf 2023603) (lf 100067638165556))) (node (node (node (lf 4764803079) (lf 136354743648356) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 51682885648406) (lf 3326231)) (node (lf 936845489248256140) (lf 33538661720085) (lf 61029808365639) (lf 3162451)) (node (lf 17593863946248) (lf 17114325167) (lf 110621361578709332567638062) (lf 10201563160)) (node (lf 56628540153895) (lf 1695939) (lf 16577650871) (lf 12214403126))) (node (node (node (lf 13745036271623) (lf 17047576702) (lf 13745036271623) (lf 13745036271623)) (lf 16040468655) (lf 136354006220952) (lf 3227943)) (node (lf 1220629) (lf 9076653868811560468630) (lf 9076843046387410583718) (lf 3178861)) (node (lf 12819062935) (lf 581699) (lf 62129856946225) (lf 786467)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 8389607532) (lf 1597536)))) (node (node (node (node (lf 1335429) (lf 15435874376) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 62128917192777) (lf 17249018097)) (node (lf 92918464454789) (lf 16174686383) (lf 53332689952801) (lf 3309885)) (node (lf 47832447000599) (lf 8254890043) (lf 1941739) (lf 9664225296)) (node (lf 1859747) (lf 56629748359175) (lf 9445818464106941382832) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 15301640288) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 1728659) (lf 3244301)) (node (lf 13892706439) (lf 3959873587) (lf 59380406698020) (lf 3227975)) (node (lf 12282159239) (lf 1548461) (lf 131957302050988) (lf 100065759117336)) (node (lf 125906229502117) (lf 43985364631620) (lf 1859795) (lf 117659824472116))) (node (node (node (lf 9597689991) (lf 15772467302) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 119311441649815) (lf 3178785)) (node (lf 1543675923) (lf 32988905898004) (lf 60480052543558) (lf 3162463)) (node (lf 155035032051730) (lf 12819292335) (lf 132507192058031) (lf 12080021539)) (node (lf 56628540137479) (lf 7315529805) (lf 16712016089) (lf 126456051843126))) (node (node (node (lf 40134925950983) (lf 16644014200) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 1826911) (lf 3195179)) (node (lf 1243022085866012676) (lf 1499289) (lf 136904835916005) (lf 3342701)) (node (lf 122056126677134) (lf 1630403) (lf 62129789829168) (lf 15435874339)) (node (lf 26940786663433) (lf 14966972615) (lf 2089087) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 16643981384) (lf 1597575) (lf 1597575)) (lf 385059) (lf 101553901283135817486237712) (lf 3195139)) (node (lf 1207006484530069517) (lf 132503030833321) (lf 6510215200) (lf 3244351)) (node (lf 10256777027746147745798) (lf 12550824091) (lf 1941613) (lf 9664462864)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 1007667) (lf 125355600674856))) (node (node (node (lf 11074117765) (lf 16107044960) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1777813) (lf 3227925)) (node (lf 26940249612297) (lf 12550840499) (lf 128108474179749) (lf 3244363)) (node (lf 7896026202252887867526) (lf 69823216672815) (lf 62129856897103) (lf 117657945423896)) (node (lf 8412526040113757855906) (lf 43985364615176) (lf 17114800375) (lf 12080472116))) (node (node (node (lf 10134610055) (lf 139653412798566) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 8191327264458147414166) (lf 3293473)) (node (lf 5570224147) (lf 30239992635415) (lf 60480052314150) (lf 3293535)) (node (lf 1532059) (lf 1564849) (lf 140203773452463) (lf 548899)) (node (lf 127005338443943) (lf 6376005711) (lf 8389615707) (lf 136351656640566))) (node (node (lf 40133852209157) (lf 26941189333009) (lf 69825498701911) (lf 3326251)) (node (lf 10268876933) (lf 1482905) (lf 136904835915945) (lf 3260783)) (node (lf 999903581216882830) (lf 55530505183301) (lf 141303419363565) (lf 1335403)) (node (lf 26391030841352) (lf 14966972559) (lf 69827176546366) (lf 1925315))))) (node (node (node (node (node (lf 286725) (lf 1015875) (lf 286725) (lf 286725)) (lf 11342766217) (lf 62127843434569) (lf 9445881521099733975230)) (node (lf 40134926082057) (lf 62125695639569) (lf 12913288357932669026382) (lf 3309873)) (node (lf 1220741) (lf 2039961) (lf 1117024664621465768) (lf 3187075)) (node (lf 303139) (lf 15369543813) (lf 132507057856689) (lf 1015843))) (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 16107839632) (lf 3318163)) (node (lf 1171471) (lf 16174686377) (lf 8634112179769926238370) (lf 3178821)) (node (lf 12282175639) (lf 68723570810925) (lf 68727060930605) (lf 136349106503696)) (node (lf 55528894275589) (lf 127008023044231) (lf 2056439) (lf 136350717116456))) (node (node (node (lf 1105927) (lf 15301697636) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 47834326425623) (lf 3227927)) (node (lf 114908697059465) (lf 1482805) (lf 1062975421309026468) (lf 3211601)) (node (lf 18143619751945) (lf 1564855) (lf 69826438291503) (lf 15771828248)) (node (lf 30239724216359) (lf 745551) (lf 17114783927) (lf 139650057355316))) (node (node (node (lf 13356032135) (lf 1015915) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 16711885015) (lf 3309861)) (node (lf 12013723795) (lf 34088551759894) (lf 9076870068535266394310) (lf 3228003)) (node (lf 1220749) (lf 140750240579760) (lf 9372022478413690945710) (lf 1335368)) (node (lf 127005338427527) (lf 7449862223) (lf 17114816699) (lf 14362001475)))) (node (node (node (node (lf 286739) (lf 14362001480) (lf 286739) (lf 286739)) (lf 15637749925) (lf 44535388905489) (lf 141304358969585)) (node (lf 84122371432583) (lf 11879702697) (lf 17114587351) (lf 3195197)) (node (lf 47830433718291) (lf 4228358203) (lf 909419) (lf 92368640737296)) (node (lf 1351843) (lf 56630151028807) (lf 9445818464107210014896) (lf 98967321215016))) (node (node (node (lf 4630683653) (lf 136353804124246) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 6107586579) (lf 3211529)) (node (lf 11745239183) (lf 3691421747) (lf 55531981545509) (lf 3342661)) (node (lf 12282159251) (lf 1548475) (lf 110016824881924623630434348) (lf 10939990040)) (node (lf 125905692598437) (lf 40136939708425) (lf 2056419) (lf 12080144436))) (node (node (node (lf 2617434119) (lf 15301836900) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 47834259308566) (lf 3244315)) (node (lf 936845489248256136) (lf 32988906012708) (lf 61029808365607) (lf 3227987)) (node (lf 17593863929864) (lf 2089151) (lf 110621361574202983892762670) (lf 139648178307096)) (node (lf 56627600613383) (lf 1925327) (lf 2039929) (lf 117659958689846))) (node (node (node (lf 40133315338247) (lf 136355548954736) (lf 40133315338247) (lf 40133315338247)) (lf 12819226791) (lf 6376087635) (lf 3309863)) (node (lf 29138736029715) (lf 1499317) (lf 9076870068535266164902) (lf 3195245)) (node (lf 12819062927) (lf 680003) (lf 62129856716849) (lf 1335392)) (node (lf 1384489) (lf 14966989007) (lf 68727664902204) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 876616) (lf 1597573) (lf 1597573)) (lf 385069) (lf 53331750363153) (lf 141304291852528)) (node (lf 92919001391241) (lf 132503030849681) (lf 6510329936) (lf 3326269)) (node (lf 47832446984211) (lf 4228341787) (lf 1958123) (lf 13087408144)) (node (lf 1351717) (lf 56630687948871) (lf 9445818463007429755056) (lf 11274879016))) (node (node (node (lf 10000343173) (lf 15435874400) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 14430134419) (lf 3244303)) (node (lf 13892968591) (lf 3691405331) (lf 55531914428452) (lf 3342663)) (node (lf 14429642887) (lf 12685058221) (lf 130307833233580) (lf 10201096216)) (node (lf 125905692565637) (lf 360328107062231048) (lf 1859763) (lf 12080382004))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 135804250415255) (lf 3211553)) (node (lf 1812111379) (lf 846776247694688404) (lf 60480052543526) (lf 3211615)) (node (lf 155037179535378) (lf 17114325175) (lf 140203907735759) (lf 12080930868)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 1153058410315186392) (lf 12214689846))) (node (node (node (lf 22541129293829) (lf 139654620758136) (lf 22541129293829) (lf 22541129293829)) (lf 16040452239) (lf 53332690034775) (lf 3244331)) (node (lf 10268876947) (lf 2039991) (lf 128108608659625) (lf 3162479)) (node (lf 122058542629014) (lf 1728707) (lf 508967238280806448) (lf 15436374118)) (node (lf 26940786647049) (lf 16040714439) (lf 69827243532351) (lf 876611)))) (node (node (node (node (lf 1335443) (lf 1015880) (lf 1335443) (lf 1335443)) (lf 483375) (lf 101553901350691461298487312) (lf 3227907)) (node (lf 1207006484530044932) (lf 11879686289) (lf 1859683) (lf 3277119)) (node (lf 10256777044238822162438) (lf 16845856923) (lf 68727060930661) (lf 125353990062096)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 811091) (lf 126455112319016))) (node (node (node (lf 13221601413) (lf 16643981408) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 118761350267028) (lf 3277077)) (node (lf 44533509529617) (lf 12148170899) (lf 130307497435301) (lf 3260747)) (node (lf 1253401) (lf 1432179320012849198) (lf 62129856897071) (lf 10201333784)) (node (lf 8412490009117514285188) (lf 647245) (lf 16712130791) (lf 15772057652))) (node (node (node (lf 11208351879) (lf 16107044971) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 9076798002144061571222) (lf 3326241)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 131407277777095) (lf 3318163)) (node (lf 12550627475) (lf 2105535) (lf 131407143362735) (lf 1597475)) (node (lf 127005875314855) (lf 7449747535) (lf 8389615675) (lf 12214829110))) (node (node (lf 40134925950981) (lf 62125695688745) (lf 69825498701903) (lf 3178801)) (node (lf 1253525) (lf 2039989) (lf 136905372803301) (lf 3285391)) (node (lf 53328528744465) (lf 42336097181701) (lf 132507192107185) (lf 1925283)) (node (lf 26391030824968) (lf 16040714383) (lf 69827176415294) (lf 16107044931))))) (node (node (node (node (node (lf 155655) (lf 1597564) (lf 155655) (lf 155655)) (lf 15637749927) (lf 62128917192783) (lf 9445881521099197104318)) (node (lf 79790579942186610048679940) (lf 11215841098488869093392) (lf 12913288357382577635406) (lf 3326257)) (node (lf 1482901) (lf 16711491737) (lf 1117024664621449384) (lf 3219847)) (node (lf 319523) (lf 125357547602052) (lf 141303419347153) (lf 1335420))) (node (node (node (lf 2483101701) (lf 14362173526) (lf 2483101701) (lf 2483101701)) (lf 1417379) (lf 1728595) (lf 3326211)) (node (lf 1216014781417381894) (lf 132503030800529) (lf 1876069) (lf 3195205)) (node (lf 14429659287) (lf 1423171021246464044) (lf 68726792429645) (lf 9664692240)) (node (lf 88255274378863047984037892) (lf 963883583311200390) (lf 2023651) (lf 11275305000))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 52232641372183) (lf 3277079)) (node (lf 792713258540826760) (lf 33538661834789) (lf 1062977070777794724) (lf 3244369)) (node (lf 17593863946260) (lf 17114325175) (lf 110621361578709332567834702) (lf 131951596797976)) (node (lf 56628003282983) (lf 745539) (lf 16577781975) (lf 12214362166))) (node (node (node (lf 7305658333200028598407) (lf 1925244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4058562945784431820814) (lf 14564384921) (lf 3162407)) (node (lf 12013756563) (lf 12282388647) (lf 9076870068535266394278) (lf 3309923)) (node (lf 103364428988556) (lf 1597507) (lf 1974385) (lf 14362001443)) (node (lf 127005875298439) (lf 7449731087) (lf 139654822969530) (lf 14362894422)))) (node (node (node (node (lf 9518817198302440767492) (lf 786504) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637815465) (lf 62128917192781) (lf 17249067257)) (node (lf 92918464454791) (lf 97318524493969) (lf 17114587343) (lf 3244349)) (node (lf 30238247673863) (lf 4094124083) (lf 876643) (lf 98965710602256)) (node (lf 1368227) (lf 56630687899719) (lf 8892402629997261095088) (lf 100066832859176))) (node (node (node (lf 4630814725) (lf 14362312790) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 12470404365078690807826) (lf 3326217)) (node (lf 13892722831) (lf 3959857203) (lf 59930162274341) (lf 3162439)) (node (lf 14429642899) (lf 12685058221) (lf 110016824868412175078228012) (lf 92369177608216)) (node (lf 125906229469349) (lf 44535120453641) (lf 2056403) (lf 13087703092))) (node (node (node (lf 4764917767) (lf 139653278580836) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 51682885550102) (lf 3277083)) (node (lf 936845489248239752) (lf 32988906012692) (lf 56631493189671) (lf 3277139)) (node (lf 10268893321) (lf 12819325111) (lf 140203907735783) (lf 11274616867)) (node (lf 30239724199943) (lf 15705161922) (lf 16712130793) (lf 12214599734))) (node (node (node (lf 22541666164743) (lf 16107143280) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 8255168603) (lf 3326247)) (node (lf 29138736029701) (lf 16711606453) (lf 9076870067985174806694) (lf 3244397)) (node (lf 14966513807) (lf 811075) (lf 62129722499121) (lf 15301640227)) (node (lf 26940786663461) (lf 16040730831) (lf 8389607484) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 1925192) (lf 1204359) (lf 1204359)) (lf 368675) (lf 62127843385361) (lf 3162371)) (node (lf 756683911430455428) (lf 11879686313) (lf 6510329888) (lf 3162431)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 1925347) (lf 9664266256)) (node (lf 29140078370853) (lf 56630687883271) (lf 1007715) (lf 117659019165736))) (node (node (node (lf 11074084997) (lf 876640) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 1728709) (lf 3178773)) (node (lf 927837190414786694) (lf 92484965266054652776169490) (lf 59380406452260) (lf 3162443)) (node (lf 14429905047) (lf 1564735) (lf 1957999) (lf 13087473688)) (node (lf 125906229436549) (lf 40136872591368) (lf 1728691) (lf 125356405981236))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 135804653068487) (lf 3244321)) (node (lf 3422724115) (lf 1499191) (lf 495452590436827174) (lf 3244383)) (node (lf 155037179789339) (lf 17114325167) (lf 140203907735727) (lf 12214255651)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 2056315) (lf 15772074038))) (node (node (node (lf 40133315338245) (lf 17046683772) (lf 40133315338245) (lf 40133315338245)) (lf 8781505959783715618958) (lf 69825498701915) (lf 3260715)) (node (lf 12147925139) (lf 16711606425) (lf 136905372803303) (lf 3211631)) (node (lf 122058542629006) (lf 1859779) (lf 62129789599792) (lf 876579)) (node (lf 26391030841380) (lf 13893165199) (lf 69826438225983) (lf 1925187)))) (node (node (node (node (lf 1597587) (lf 17046683720) (lf 1597587) (lf 1597587)) (lf 483363) (lf 132505178595473) (lf 3252619)) (node (lf 9731940485) (lf 16174686381) (lf 6913040483) (lf 3309887)) (node (lf 10268893331) (lf 9224227824150620029082) (lf 62129722662989) (lf 126453501706256)) (node (lf 55528088969221) (lf 127008023109831) (lf 811059) (lf 11275165736))) (node (node (node (lf 11074183301) (lf 1015904) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 1761367) (lf 3293461)) (node (lf 1771031555610981269512) (lf 12550856883) (lf 1062977070778040516) (lf 3293515)) (node (lf 18143619768341) (lf 1432213954964701230) (lf 69826572574799) (lf 125354526933016)) (node (lf 8412526037914533249156) (lf 630851) (lf 16712130775) (lf 131953475846196))) (node (node (node (lf 13355835527) (lf 16108052592) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 9076770979996205891734) (lf 3178789)) (node (lf 10134659219) (lf 34088551858214) (lf 128108608413863) (lf 3342687)) (node (lf 1269909) (lf 1548465) (lf 140203773255855) (lf 1335363)) (node (lf 127004935774343) (lf 6375989319) (lf 8523833435) (lf 139650191573046))) (node (node (lf 22541666230281) (lf 62125695688721) (lf 69825364451415) (lf 3211569)) (node (lf 10268876933) (lf 16711590057) (lf 132506789388457) (lf 3309935)) (node (lf 158331889188880) (lf 55530236715013) (lf 141303419363537) (lf 16107044899)) (node (lf 11342766245) (lf 8781650092566125265038) (lf 69826371108926) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f243cc38f0891 0x92c0b3487b8bb2 0xd2c119487d8492 0x17f21a1c3430697) (w 0x122422c487f8b32 0xe3c22748818b86 0xcec0e282de9107 0x197c33a81a70446)) (q (w 0x185c30e86190c3e 0x16d42734885801e 0x14e42fd48878b56 0x222e040814a9113) (w 0x112a446c59b05c1 0xab4170488f8b42 0x49c2e1845c9123 0x47c09180209127))) (q (q (w 0x116c2d48460912b 0xd041a4823288b7 0x16a624f84d288c3 0x1ae244bc60f10ed) (w 0xc043d248998e0e 0xd34302489b860a 0x225e44b8872913b 0x227e17983010f1d)) (q (w 0x228639982f10e5d 0xc0c3a4489f913e 0x17e2451c89b0e5e 0x229e22488a58b32) (w 0x22a617d82f90e5d 0x8ca455c6430231 0x97c16f48ad852e 0xab4168425f84c6)))) (q (q (q (w 0x1896312864884c7 0x192617d83010f19 0x1afa457c1010f89 0x88c1e486790dba) (w 0xf8c1f388a69163 0x88c314867a87c7 0x19ee07e815087cf 0x224a453c59f0969)) (q (w 0x1c0c3224893891a 0x192a459c69b0c8b 0x200c010464b8c52 0x147439f48038f06) (w 0x22de2ef85fc916b 0x17fa33cc6790445 0x1f9c44a48b98a72 0x207a44ac1270ed2))) (q (q (w 0xab416748bb891a 0x22fe218845c917b 0x17ba460c5d90bdd 0x67416648c38bae) (w 0x5e41f98490918b 0x23262cd85ee918f 0x1262465c47b0891 0x226437b48cd8826)) (q (w 0x23462a488cf8792 0x1cec469c47b0929 0xdcc1e748d5873e 0x1d1c20988d491af) (w 0x1ce430786130e9a 0x235c26f85bd0baa 0xab416f48d58e8a 0x236e084817891b3))))) (q (q (q (q (w 0x1ccc13682ad05c6 0xbf417a81e90e62 0x63c2e688a303da 0x1c0c30e48dd8386) (w 0x2386007867511bf 0x12fc261824d0a65 0x23960ce81f691c7 0xf2400788df0d75)) (q (w 0x239e01781f891bf 0xb8a474c5b10c15 0xe1447148eb8386 0x23be28e857891db) (w 0x1aea478c2ad0599 0x165c25948f38e06 0xfdc1f988dc91eb 0xdcc46a8465074e))) (q (q (w 0x67425a48d580ca 0x189e314862691bb 0x126a314c0e30275 0xfac1e748f78826) (w 0x175247cc3730b26 0x175247dc60908a2 0xd3430448fd88ca 0xdcc47e83a707e6)) (q (w 0x16f426f84e300ca 0x9a410081e891ff 0x24062f282328403 0xbd40c7830303d1) (w 0x241620983b89207 0x1e5c4158907810a 0x240c13481db0b26 0xdcc1d3880d07d6)))) (q (q (q (w 0x137c27180650712 0x242604283b89207 0x113a485c389120d 0x242c3e5490d8226) (w 0xe2423d890d0f1e 0x244615682e2921f 0x243e48787df0226 0x243c3d8890b0f19)) (q (w 0x244e23d890c921f 0xfac2c988710fb2 0x7a4134890f074e 0xe241b982f505fa) (w 0x138c03281c3031e 0x23f4181890309be 0x23fc46a84df0b7a 0x23fe084814a84d3))) (q (q (w 0x3a481c4190931 0x163230ec61f0c3a 0x56c0ba45358a6a 0x204428e88188c3f) (w 0x245603f814a921f 0x1c0248bc085076d 0xf542f5491987ce 0x2476200858e9237)) (q (w 0x1edc28e86130f7d 0x248619b85fa923f 0x126a470c8e10445 0x104c1d94923882a) (w 0x19d633a8222924b 0x12c2493c59f05bd 0x1aec1e449298b2e 0xcd419582328d77)))))) (q (q (q (q (q (w 0x24ae01b80988657 0x94a073c0e70585 0x106438b492d8142 0xaac16a492f8826) (w 0x214040870c9263 0x24d62cd85fc9267 0x185e30c8617001d 0x113230cc15902e9)) (q (w 0xd1c30149378226 0x24ee084844e9273 0x52a480c5191201 0x63c100493d821e) (w 0x24fe17a87cc8403 0x23f44a0c373074d 0x2516077814c9287 0xb8a4a3c11305c5))) (q (q (w 0x44c4a4c44d0b42 0x25361c284c29297 0x52a4a7c5a10899 0xd543054951810a) (w 0x25560ce81f892a7 0xc0c0f4822d079d 0x255e032818f06e6 0x255a4acc90710dd)) (q (w 0x244c3ee4957873e 0x1944a0495b905e 0xcdc08488c692bb 0x25741fb82df05c6) (w 0x70c4ab85f3055a 0x179c07385b892bf 0xfdc1f9817b02b6 0x109c084833712ba)))) (q (q (q (w 0x11ec465844f10f6 0x256c4af87d70f9a 0x16f41c485f312ae 0xbf446a84e1031e) (w 0x255e05080ca82f7 0x1f7a4adc8c9059d 0x20c24aec17b0c1e 0xe2446b839f1296)) (q (w 0x183c43588d50386 0x24ea0bdc17b12ba 0xbd40bd493b8712 0x257e15080ca92bb) (w 0x20724b0c4150931 0x2140a64963920e 0x16e428c88d692cb 0x16f41cf843105ce))) (q (q (w 0x2552270c17b09c2 0x11ec3d44967810a 0x56407449698f2e 0x241c3df496b81f2) (w 0x25743d8878d0c26 0x257617e88d50712 0x18a60bb862902f1 0x1eaa4b6c3510c15)) (q (w 0x7740bd87b31296 0x23541c481c312ba 0x5ee134839f05fa 0xe9c27087bd11ad) (w 0x5ec4a182fd06e6 0xc142de806509be 0x9a621080cc82f7 0x16e2270c51d0bd5))))) (q (q (q (q (w 0x17b218ec31d0636 0x1b5246ac525064a 0x121c44cc3c91132 0x250e2f2896c91af) (w 0x23ec30483f3074d 0x7a247dc373074f 0x23ec13682f7060e 0xc1e032818f1082)) (q (w 0x1cf43e7894b1041 0x23f40bd81c30712 0xe9a47dc4df0b7a 0xdcc2de88fb05d2) (w 0xba627184df00ca 0x21021d3c5bd0ba9 0x138c0bd830705d2 0x7ea174c5bd09be))) (q (q (w 0x5ec4204307810a 0x138e28d84c089bf 0xba6174860f09bd 0x12ca26fc4310879) (w 0x167426948fb8b3e 0xee24b6c44d12bb 0x2d40bb496f882e 0x25ce29c85f892e3)) (q (w 0x117a4bac55b0465 0x1fc38b49778862 0xccc1194979810a 0xde4262432d865a) (w 0x25f624f84d492f7 0x1b14353c7070d4d 0x26061fa856292ff 0x260e2a185451161)))) (q (q (q (w 0x136a4c2c59d09b1 0x14e44be49878396 0x262e2cb84d29313 0x17b24c6c5d90bf1) (w 0xe24277498f8a3a 0x264e19b887a9323 0xeea4cac0390879 0x26660418997882e)) (q (w 0xc7a4cdc9850899 0xe3c40c431f82b6 0x164275499d9056 0x406080843c933f) (w 0x180a4d0c5391319 0x170427789a38b5a 0x269e1bc83ba934b 0x3a4d4c4310201))) (q (q (w 0x170427346278c4e 0x26b62ec85ea9357 0x1ca24d7c0830775 0x136a4d8c871050a) (w 0x2b40bc49b3871e 0x26de05480cc936b 0x15ca4dcc51b0b21 0x105c2bc49bb8a72)) (q (w 0x26fe24f84d8937b 0xa143a349c1871e 0x240430149c38e12 0x15c02e80c6938b) (w 0x20641428716938f 0x272e25184e49393 0x24024e6c5d90bf5 0x273e30486050aae))))))) (q (q (q (q (q (q (w 0x23ce1e488f30d51 0x18124e8c5ad0989 0x274e480823306a2 0x181e30385a50c11) (w 0x63401d824b0379 0xb0e0c882c2837b 0x15922f3c5190bcd 0x14542b045658a2a)) (q (w 0xea61b983a88ac3 0xe1a252c3770949 0x63c0f4438786e2 0x7ae0c781ea83d3) (w 0x14ca2b1c5150ac5 0x6340dc45338a26 0x6fe0c681be8373 0x6ea0e0c18d0381))) (q (q (w 0x16fc47e41bb831a 0x39e18d80e68c13 0x260218dc4671351 0x142c29748fd8a2a) (w 0x14b6285852c8a5f 0x752295c50b0a55 0x61c0ec41d5830e 0x75e0c381d683b3)) (q (w 0x10ba15bc189056d 0xda41c1442f86da 0xe661b583988707 0xe6a1cec36b0739) (w 0x14342a5439b86d6 0xe061b483808a97 0x151a2a6c50d0a99 0x14342a445478a1a)))) (q (q (q (w 0x128628784a08a93 0x6a20d3c185034d 0x8ac47c41a9830a 0xf8e24083e291f3) (w 0x22124c0c50d1305 0x188c0074885830a 0x186e30d800e8c47 0x88a007c621001d)) (q (w 0x19cc11146218ce2 0x88e33b82228ce3 0xf2215bc689056d 0x1ae41e446738d6e) (w 0x1a2635e83c88cef 0xf2235bc6bf0791 0x1b3421743c98d82 0x1af6367842e8d73))) (q (q (w 0x10ba35fc6d1085d 0x1b94250442f8d96 0x1b2e37484a08d83 0x1282366c6e30941) (w 0x1b8425046cf8dce 0x1a5e38286968943 0x199a320c7050c81 0x1c1435746678e0a)) (q (w 0x1b4638286d28d5f 0x1882369c7050de9 0x1c1433946218e0a 0x10be382842e8ce7) (w 0x18c2250c7050941 0x1c1c31c46318e0e 0x198638386608c73 0x1bb2346c7070d19))))) (q (q (q (q (w 0x1c1c30d46e18e0e 0x19c638386708c37 0x19da15bc707056d 0x1c1c36646778e0e) (w 0x18ee381863a8d9b 0x19aa331c7030cc5 0x1c0c354466b8e06 0x1ace38186b28d53)) (q (w 0x1b0235cc7030d71 0x1bf437d46c18e06 0x1a0e37e86828dc7 0x88a007c6fd001d) (w 0x1bf434442238dfa 0x18fe36e863e8d13 0x1aaa32dc6dd0cb5 0x1b7436446ab8dba))) (q (q (w 0x1b6e36e86da8d93 0x1ada311c6dd0c45 0x1a8c35046b78dba 0x194635186508d43) (w 0x18ba337c6a30cdd 0x1a8c34a462f8d46 0x1976351865c8d2b 0x82343c6a30d0d)) (q (w 0xf2c01046a38ff6 0xdd61ba80208797 0x821b8c3710041 0x1fe401046dd8eba) (w 0xd9e1b380208dcb 0x821b9c3730041 0x1e4c010437786ee 0x1ba63f780208dcf)))) (q (q (q (w 0x82376c7e30041 0x202c01046f5900e 0x1bf63ff80208df7 0x82381c7e70041) (w 0x1fcc01047058f92 0x1cde39b80208e0f 0x823aec7eb0041 0x1c5401047938f5e)) (q (w 0x7e00f83ce8043 0xf3a38ac761079d 0x6c1e74015802a 0xf3e3be87148037) (w 0x1292351c77d0d45 0x64407344a58326 0x1b760c186dc81cf 0xd9a372c77b0dc9))) (q (q (w 0x64c1bb43678ebe 0x1b2e0c586ca86ef 0x1282367c18b0d9d 0x62c36644a18316) (w 0x1b060c586c08d9b 0x1ba2373c7510dcd 0x1d9437646e98ee2 0x1bd63c386f48e2b)) (q (w 0x1bf237dc78b0df5 0x1da438146fd8f02 0x1c163ac87048e07 0x1cda383c7750e0d) (w 0x1db43ae47378e5a 0x1d863aa87928ebb 0x1312010c70b0041 0x10f42d985f10a36)))))) (q (q (q (q (q (w 0x1c2e0ce84b68b67 0x1e4e0ce88a70599 0x66c15882af11c1 0x200a3d7c2d3059e) (w 0x218c00a801b003e 0x7742e484ea8f93 0x8ec1ea88b08fc7 0x1f9e25984b50a16)) (q (w 0x1fae3d8838f0f71 0x113c21583910c39 0x14e43dc47ef8896 0x77427347f38f7e) (w 0x1fee03f81fc8ff3 0x1ffe4c7859b1189 0x19cc0cf86a50701 0x17aa403c4b30962))) (q (q (w 0xeea405c4b30b2e 0x103c24d49838826 0x71c0e688e09353 0xa74148823293ab) (w 0x275e085861c8523 0x27662cf82b30fcd 0x127c29c81cb09a9 0x7dc0cc867893b7)) (q (w 0x277619d82dd0672 0xf2245bc477116d 0x11c24efc407081e 0x177c2fc49e18bbe) (w 0x15b6249856d13be 0x1adc4f1c51f0ae1 0x125423e84770bee 0xce41f386790ada)))) (q (q (q (w 0x5240f982e48adb 0x17ec2f083e693cb 0x27a60e5897c93cf 0x7ea4f5c2bb063d) (w 0x23824f6c14b05ba 0x14342b949ef8566 0x6140fb49f18a16 0x4bc07449f3830e)) (q (w 0x3dc0ac82bd086a 0x218c1488724857b 0x1d6414847838f06 0x1ba23acc7110fae) (w 0x2772431c09f057a 0x1e4037810b0c46 0x191a4eec9ed028e 0x14ba4fac11d001e))) (q (q (w 0x189a297c6b70de2 0xb824fbc07900de 0xf9c31382b30216 0x67c0cc81c9038a) (w 0xb824fcc1fd03f6 0x27f608589fb856a 0x27de4fe89f713f1 0x27e61a2834d0fbd)) (q (w 0x18f24ffc5a105c1 0xac079810f001e 0x5340a581fd13fa 0xe0425b49ed93da) (w 0x12cc0cf83809403 0x1041c34a038962 0x281e2468458940b 0x181a504c1cb09b1))))) (q (q (q (q (w 0xbb43e64a0b869a 0x283e24587c8941b 0xeec0fe84af0af1 0xb7a508c0850826) (w 0x7bc4ec4a138b36 0x118c08482e505c2 0x7e24ecc47308fa 0x6240c282e30286)) (q (w 0x7241714a15830e 0x27be0e489ee942f 0x21ac00a801b0df5 0x286e28d85709433) (w 0x31a50ec34d06c9 0x28860548a1f8142 0x15c2511c2ed0fa1 0x1dba512c50b0a1a))) (q (q (w 0x289e0c2818b0966 0xb8c4ebc10f13ad 0xad407981489453 0x7e40cf8a2905b2) (w 0xbb43e34a298c76 0x28b629c85709457 0x2014517c51d0961 0x28c61b4836f0fda)) (q (w 0x142c28885ed10c9 0x28d62ec898e9467 0x188451bc68b064d 0x1ba251dc3131473) (w 0x2a40578a3d802a 0x28fe15e884702f2 0x7bc33a8a2905bd 0x165c2ee84b303ea)))) (q (q (q (w 0x19cc51b4a298b36 0x5a401b80c69483 0x218c081816705aa 0x16c451f81350dd2) (w 0x1dc44a1860b0522 0x170c19882bd108e 0x1a72431c34d091a 0x1a76186833f0446)) (q (w 0x201e2cb85db100d 0x11dc2b689e70791 0x15b628f856b08fa 0x1bd400a855909d9) (w 0x118c0fc81350386 0x241c1dd8389095e 0x21dc283881d010a 0x27a442c85c70ada))) (q (q (w 0x10c451881ed0ad6 0x2194426828304fa 0xaf42b388670f0a 0x125423982ed0fba) (w 0x12cc24f88588adb 0xb541c4819509ca 0x20742d685b1120e 0x170c1a6860b0a0e)) (q (w 0xcc4426856703da 0xe244b149e7820e 0x17dc42c85c713b2 0x279c43b89db08ee) (w 0x11cc2b685710a6e 0x9f42188a31092a 0xbb43ee8785109a 0x15b4209881c8adb)))))))) (q (q (q (q (q (q (q (w 0x15b447b881c8adb 0x17ac2888a3a8adb 0xcdc1b249638be2 0x1474513896293b3) (w 0x15b4162827d0506 0x279e28885ea93b7 0x23042f785db11ad 0x19e418685fa9477)) (q (w 0x27ba51fc6b711ae 0x279417082e5005a 0x170c4fe84630212 0x28fc23b884f0d3a) (w 0xe241ef8a3b0bd2 0x243c04289070776 0x15bc2b5849508e6 0x159c16289630a46))) (q (q (w 0x2114141827d0862 0x2042487ca230ede 0x276c48749e591ee 0x20722b6ca310ada) (w 0x17aa487c84d1422 0x15e4203840f100e 0x201e4f8851d1422 0x1af44edc2b30b45)) (q (w 0x1adc4fe86cf0cf2 0x150423b85f70d12 0x218c2f4884f0a72 0x149429b83e51476) (w 0x15e42bb84950a46 0x288c0be871d13e2 0x27be245845a90c7 0x218e408841310c5)))) (q (q (q (w 0x182a508c5dd0bdd 0x218c4f24a438b86 0x15b44f9890f100e 0xa0c4b1456d9462) (w 0x14743b382c504fa 0x208c41788071046 0x182a2b6ca310ada 0x71c26a4807869a)) (q (w 0x4d440148638a7a 0x96c2fd490f825e 0xbb43ab49e584b2 0x96c2ff4a31942a) (w 0x1b8433f4a4584b2 0x8ec1e982890a5a 0x19cc375852c948f 0x142c11d83d31493))) (q (q (w 0x29262858a489497 0xee2526c46106c9 0x284c4f24a4f8712 0xe72509c25904ae) (w 0x1f9c0fc849f00a2 0x284c1448219046e 0x11dc33b867f0d62 0x184450e4a5187be)) (q (w 0xee41bd8a5094a7 0x17e252ac4930776 0x1f9c2cb849f0a92 0x1bdc1448219046e) (w 0x19f23f3c6770cfe 0x12da52bc2890c42 0x35430d8a59805a 0x15240a484710dee))))) (q (q (q (q (w 0x72c0e482dd0b3a 0x295c11b81f90966 0x177c45b85f90672 0x10242018a470fce) (w 0x21dc5098a55092a 0xcc417687dd14a6 0x1e14402881d010a 0x15b40be886f10ca)) (q (w 0x19cc36140d584f2 0x295619c82de8fcf 0x167c11b81ef14ae 0x296e1e884b1096e) (w 0x1a9c33b836f1405 0x296c52ec41b0d8a 0x297e11d852c94b7 0x7bc52ac2b314a9))) (q (q (w 0xdbc37584b50c42 0x2924296875b06d2 0x189c3564a498a16 0x29861b4802d0702) (w 0x143c1b7819f11bd 0x289c53084b1096e 0x11dc069810f1492 0x185c31b80f291bf)) (q (w 0x29742878a029493 0x1b1435386e114be 0x7cc1714a038836 0xb40a64a5d8296) (w 0x186c36a848694bf 0x185c33e828894c7 0x12cc1b4837f046e 0xdfc48b4a658962)))) (q (q (q (w 0xdbc1e48a510c4e 0x34c0878a650a1e 0x280c042814d0296 0x284c523847707b6) (w 0xdac1b489169407 0x168c0ca8930948f 0x294628784b29263 0x52a532c37f0c35)) (q (w 0xa04208814d11be 0x11dc1ed8a5b00fe 0x10542048a028503 0xbb43ee8a130502) (w 0x11dc525878510ca 0x294a140c80507b6 0x18441a689cf065e 0x21dc2e1878704f2))) (q (q (w 0x125c140847310de 0x3562b680d50936 0xa24140c6870791 0x279411c850b0a4e) (w 0x230423b847d0bd6 0x294c3ec432f8bb2 0x237e19882ed0fbe 0x280e12c825705c9)) (q (w 0xdbc52b830f0b45 0x8e41b6875b0fea 0x1764460832f13ca 0x43c018861c8feb) (w 0x12a42558143027e 0x18c42d182e10136 0x27f433f8681061e 0x8ec34e828914ae)))))) (q (q (q (q (q (w 0x3c0cf81f88063 0xb943488143021e 0x96412b832713fa 0x176c2368031043a) (w 0x8ec29388d71476 0x96416f409b942a 0x166c51481ef0c63 0x17c42f5880b0472)) (q (w 0x1a744fe842e8d23 0x19f42ee85ef0062 0x149c11d828914ae 0xc9c30e868e9453) (w 0x166c0fc85ef033e 0xb9416f8143021e 0x96412b89fd0d1f 0x26c1e28a29043a))) (q (q (w 0x26e50a86910476 0x294a348c50b13cd 0x1ff440489e78662 0x5f43fa88df0136) (w 0x26e3488279058a 0x191c08e800101e5 0x34c33986890c6e 0x1fc0a6814b1456)) (q (w 0xf6c34882c50fea 0x17ac29384770936 0x127c2d146478bb2 0x22c451f82b30a92) (w 0x7e2515c6b70dfe 0x28aa51fc187030a 0x12d2344c6890d7a 0x1a241b6836f1262)))) (q (q (q (w 0x34c0878a3f14c2 0x10540a6814b01d6 0x149c32387f500fe 0x17ac4f283210472) (w 0x15b42ec88c108ee 0x191e24d83db0d22 0x14a4344c2390be1 0x245c4f4839c8feb)) (q (w 0x3cc000837f023a 0x2140a6814b01a6 0x17ac2a585270836 0x190435786d30d92) (w 0x19f434285dd0c72 0x1a441448a570cfe 0x190624d83db0fea 0x106c36282b70b45))) (q (q (w 0x12ac4fa804f122e 0x7e4069819f095e 0xade162814d0296 0x106c362868d064d) (w 0xe7448b4931810a 0x189c36386b50836 0x12bc08789e90c3a 0x7e415b810b033e)) (q (w 0x11b42f589310296 0xb1446b8a3b0bb6 0x294a15bc3db0d22 0x1fdc3fe88090656) (w 0x164215bc2b70ebe 0x18443f8851b0a9e 0x1ff440484d70962 0x135e1b5836906de))))) (q (q (q (q (w 0x17aa15bc2b70935 0x1b1e29383d11252 0x87412d8257056d 0x9e4162864104aa) (w 0x26c24d86c70fea 0x19063558684856f 0x12d414480850702 0x6140c5821b147e)) (q (w 0x1b1c3fa82b7000a 0x106a15bc09b0936 0x294c40c493192fe 0x17742f78321103e) (w 0xf1c1938a3a92ff 0x188436d868b090e 0x1a44162897f0cf2 0x1fc20a827b147e))) (q (q (w 0xf6c32386c7056e 0x9e42b6809b0936 0x295a04dc0d50fea 0x21ec522830d1462) (w 0xf1451442b79182 0x1a14364841b0786 0x1fd4348828912c6 0x27f426b868e878f)) (q (w 0x87412c825b04ae 0x12d226bc7f504f2 0xb7c0f781c914ca 0x19dc34e859d085a) (w 0x100c52385ef0062 0xf1c33f85dd0566 0x135c144896314ae 0x10040be87f50d22)))) (q (q (q (w 0xadc46f8a150d8e 0x26c24b849502fa 0xb1406a86910fea 0x1362018c2790ada) (w 0x95c4be409b809e 0x127c25940d584b6 0x135e1f284d2878f 0x1e452f468587be)) (q (w 0x26e026809a8d1f 0xe02364c02d0969 0x123443b497f87a2 0x1e2c4358a4c942b) (w 0x28ae2a785929453 0x2962518c49f0961 0xcf42fd4a3b833e 0x172c09b82ea9497))) (q (q (w 0x17e252cc2b9149b 0x21da52dc5110a1a 0x181a52fc86f0c22 0x216450a8a618a9e) (w 0x26a50ac86f10ee 0x12343054a65893e 0x12641ee85f894cf 0x142c5284a6988fa)) (q (w 0x29ae52387e094a3 0xee2536c9290bd9 0x34c5244a6f8806 0x29ce020837094e3) (w 0x204253ac4150775 0x1bc49e4a77810a 0xedc347838294f3 0x20441c480850812))))))) (q (q (q (q (q (q (w 0x7e2347c43108c6 0x171c2314a7b8056 0x72c3748843074a 0x53401581f9057a) (w 0x1dbc313802300f2 0x42c0848a790fda 0x167c2fb82de94fb 0x10241cc84d909b6)) (q (w 0x210c23b81cb0792 0x1a3c2e185c7109e 0x42453e86ad0d6a 0x29e421887ed108a) (w 0x2922347c3db08e6 0x52c0a382b500f2 0x125c24d868f14ba 0x1fb43b782c514f2))) (q (q (w 0x6c374468f9446 0xf2252ec015003e 0x11dc34383bb07aa 0xadc144849308fa) (w 0x176446085eb0472 0x20445098085109a 0xcc45118a53109e 0x211413c868f02fa)) (q (w 0xc42b688490fda 0xade29585ea8063 0x7f2344c23b0d11 0x29c2347c19f00f2) (w 0x7ec0a5814d009a 0x6345394a1393e6 0x29f6239845a94e7 0x29fe30d810b0f95)))) (q (q (q (w 0x42453ec38914f9 0x178c34e85ee9503 0x1ad433b867113ee 0xeec201839d0d62) (w 0x258c2578527076e 0x27cc0e581c50392 0x2140fe819903f6 0xaa438845e38d22)) (q (w 0x27e452c8a838fb2 0x5f416285e311be 0x178e04281fb0386 0x13442a4830d1231) (w 0x100c2fc85fd04ca 0x12bc1db83bb0926 0x178c46085d90bd6 0x6640fd89f30d22))) (q (q (w 0x15222f1c08503fa 0xaa443849198df2 0xf444984a598e52 0x291c509493192fe) (w 0x176c2434a85810a 0x762543c8c10bde 0x186c10e830d13fa 0x14a41b7849f064e)) (q (w 0x27cc0fb880b096a 0x237a544c68d0d1e 0x29fc23b82e50eb2 0xdb42d147598cee) (w 0xc344b184ab0eb2 0xc2c10e830f0bba 0x2a240cc81f1064e 0x1a4434789f3058a))))) (q (q (q (q (w 0xbb4346807f00de 0x1b0c33386d1150e 0x1fc498841b0d8a 0x1b1c24b83db0d1e) (w 0x1f8450944ab8936 0x1a3c255868d858a 0xcdc24f8a148957 0x35c3ee82e10b46)) (q (w 0x11b4237814714be 0x186c33b8a7f08ee 0x35e1ed841b0d8a 0x50408589dd14c5) (w 0x167c0f882e305be 0xf041e984b1096e 0x24c403789f301ae 0x35e34783db00fe))) (q (q (w 0x1b0e285850f0961 0x24c436180d70fb9 0xbb434783db00fe 0x1b14370852c81af) (w 0x12c425a841b0332 0x24c406b836f077e 0x35e1ed868f00fe 0x1a321dfc5e10bf5)) (q (w 0x125c25580d70d1e 0xb143478a850936 0x32a06bc0310ada 0x107c0b9841b82c2) (w 0x4d4054801b0916 0x2bc20f80ca8957 0x1c5404f80150d1b 0xaf415488170956)))) (q (q (q (w 0x1b0e0be87171032 0x107c2a8839f07fd 0x54362c48b015e 0x219c42c84ab0dea) (w 0x5f439382a9057a 0xbb43ee81cb10de 0x21452381fb0bc6 0xc42b680d70d86)) (q (w 0x273c14f836481af 0x27b22f1c611069a 0xb1417687d114ee 0x14aa361c7ed0ede) (w 0x1522368c6b70de2 0x12ac51e46e18e02 0x72c42186c5108e 0xaa4408808503f6))) (q (q (w 0x5f438e82bd1446 0xc406b88490d86 0x78c27340318ada 0x279c41540d78aa6) (w 0x1c623acc2790d87 0x284c361807f0552 0x1f94415868f058a 0x1c0a361c8230eb2)) (q (w 0x20a400f80150036 0xc9a46fc48f0eb3 0x2834498c9f70672 0x14a435b83c90d26) (w 0x17ac23b86470d8e 0x29a424b849b1182 0x1f943b382c50bb2 0x15b43618831104e)))))) (q (q (q (q (q (w 0xc441780311046 0xf2434989308c8f 0x11f423b832f0d6e 0x17ac29485271182) (w 0xcec51c432f8bb2 0x14a4197887b0672 0xb142ec88c10bd6 0x20c441387e50ece)) (q (w 0xcc417687cd14a6 0x20ac0be87190552 0xc4323882f1046 0x2141dd40318ada) (w 0x182a2b6c379065f 0x10c423146478b5a 0x18441a189ce8d87 0xa4c1a189c49263))) (q (q (w 0xeda4e2c611053e 0x127c25a49dd86fe 0x27b60e581f893cf 0xd924fbc3d30bd5) (w 0x14dc2fc4a0d8552 0x28561c3843c9427 0x288e057841f0191 0x29ca51cc379076d)) (q (w 0x541c34a3d8036 0x16b42734a63887a 0x13dc306854f0c02 0x18042d684e494ef) (w 0x13dc53b854f02f6 0xd5c4e74a778c1a 0x11f423b86b694ff 0x11f423b86ba950b)))) (q (q (q (w 0x2a2645b86ba950f 0x2862545c4030931 0xeda50cc86b003e 0x12344044a8d8712) (w 0x2a462a68572951f 0x182a549c4730931 0xfac2104a9587ea 0x1046208849a952f)) (q (w 0x2a6614f82930465 0x42454dc38908c5 0x2a7e2ed85ea953b 0x7a2550c48b08b1) (w 0x2a8e27584e504e2 0x7da252c5170949 0x10d41ba4aa58396 0x2aa609a86fa954f))) (q (q (w 0x32a555c40911ad 0x158a14ac295015a 0xbf40184aad87de 0x2abe0408a748063) (w 0x135a558c3df0931 0x149c25844d7871a 0xda41d94ab386f6 0xe341d94ab586d6)) (q (w 0x1a1424c4ab78806 0x2ae635586f08d0b 0x275c55dc1d305c5 0x2af633c86750c46) (w 0x2afe1ee83d909a5 0x1bdc2a546858d0a 0xda41d987e09583 0xcc0654ac386d6))))) (q (q (q (q (w 0x10c42dc4033819a 0x182c29b84d4958b 0x2b1e2f785d70b2e 0x1394174c2e909cd) (w 0xea2564c5bb0be6 0x5f44b04acb87ea 0x2b3e28e8572959b 0x2b462e0854f1389)) (q (w 0x15824cfc057133d 0x125226ec3f509ba 0x106424d4ad388e6 0x11741f983a895ab) (w 0x16fc21a8ad788be 0x2b6e1c684d295b3 0x261443c4add8a76 0x2b8619088c095bf))) (q (q (w 0x2b8e29881b30981 0x139a572c51d1359 0x13020bdc4e502f6 0x4cc3734ae78946) (w 0x128c0bd4ae9825a 0x189a575c5bd09e6 0xf243f7810d0222 0xf8c1f44aed8d76)) (q (w 0xfa629f838b07c7 0x1812577c38f0771 0x2044cb4af18c1e 0x2bce040896e932f) (w 0x125a57ac13912ed 0x62416f4af788ea 0xdac49b4af9830e 0x128c2dc4afb86da)))) (q (q (q (w 0x2bfe232845c95fb 0x168a070c0e106cd 0x2c061b7836d055a 0x181a581c53715d5) (w 0x3fc0704b058aae 0x2c1e465880881c3 0x14dc2a784d30fe1 0xda41b589249613)) (q (w 0x20242e1889c9617 0x2c2c3f0489d8bb2 0x2c3e2ec85a2961b 0x1802588cb0d0ff9) (w 0x232a300c5c10a9e 0x276a589c36d06d6 0x119c4494b158626 0x119c0a848938862))) (q (q (w 0xdb41b5844c962f 0xdac03483b69633 0x2c6e0a887e106d2 0x2c761b4836b076d) (w 0x237258fc5c708bd 0x2c6a590c36f06d2 0x10f41c2836701c6 0x1fb2591c43101c2)) (q (w 0xbec3d68b231642 0x2c6a3f6c3010f22 0xdb41b5844d0212 0x3863f687e501c2) (w 0xd343088b090c0d 0x112446584731012 0x1fa43f28b0d0ffa 0xdb41b580e108ce))))))))) (q (q (q (q (q (q (q (q (w 0x156427740e186de 0xbe453587908fdb 0x2c26070873514d7 0x15562aa848f0c0d) (w 0x2272586c663034d 0x20242eb8611151e 0x168c3f48b110bb2 0x2bec3f2836f06da)) (q (w 0x2c243d682ad100a 0x3863e380e10e6a 0x227622e83f308bd 0x1fa257fc5bf15fd) (w 0x14dc2694b099626 0x16f427b85d49637 0x2c8e27983a69643 0x1172592c43108b1))) (q (q (w 0x116a593c45900c6 0x2c9a594c1350742 0x2cae2df843108ca 0x13940f283f90ac5) (w 0x4d42314b2d89d6 0xdb41b58448965f 0x2cce08982e09663 0xd2a59ac1130295)) (q (w 0x5e406682450632 0x1a438980a90192 0x2b0c1db8401082a 0xda43fb875f06d6) (w 0x112408484730fc2 0x2c1c1b6836b1632 0x916070836d06d6 0x26da18cc17d1205)))) (q (q (q (w 0x100420a8713011e 0x1e443fe82a5156a 0xd2e3f08a471616 0x1cd2389c3a108c5) (w 0x1eb2070c0e10696 0x20142ec8b0105f6 0x1f9407088931012 0x1252070c7c7048a)) (q (w 0x29ac3d642458802 0x16942d78b268697 0x26de07e87349207 0x14ca070c0e10fd1) (w 0xfbc3034a6b84a2 0xdb45874ab587da 0xdac2694ac386de 0x24c2583c53906de))) (q (q (w 0x1fdc3af8225151e 0x1d7c19688090b86 0x1f1c57d87e50fee 0x1d7c54785e29263) (w 0x2bec3f288090b86 0xd2a498c9310f8e 0x201449885d91602 0xd2e3f48b110f8e)) (q (w 0x5d2498c8930fc9 0xea422c4a8f869a 0x2c460f484e6961f 0x2c9e1a582fb0e69) (w 0x24c24dbc34b136d 0x1a40a881091632 0xd2c39a87e1163a 0x1eb41568ac31012))))) (q (q (q (q (w 0x26dc40287c7164e 0x4242398a8e9263 0x119c3f28b190892 0xdac56188091262) (w 0xd2c39a80e106da 0x1f1c59387ad055a 0x4ac45f40e1900a 0x3f421e434b8b96)) (q (w 0x1f1e1aa82ea86db 0x152a45fc5cb05d5 0x119c26f493184c2 0x2a3e17980e0936f) (w 0x254a561c24b0371 0x17143e349538b8a 0x2a3c52387348f8f 0x2c9e17880e0948f))) (q (q (w 0x70c29b88e90f8d 0x1e423e3c4d909a6 0x223c1714b27964e 0xd461a889ea966f) (w 0x116c22e83a5154d 0xa3445649eb8b8e 0x22b62e084e4851b 0x139c27485c71281)) (q (w 0x153c2e084ec954f 0xce419d88b09673 0x2cf602081b89677 0x134c26c826103a9) (w 0x1f8e25187e2967f 0x12625a0c5230bd5 0x1cda5a1c3b90286 0x1d1400a801b003e)))) (q (q (q (w 0x2d1e44782e0968b 0x48c0a84b498226 0x3d607a843c9697 0xce41ee83e70dc1) (w 0x2d362fe85f90676 0x1f8a5a7c3250bdd 0xc7c14647e389ea 0xa362da85ad06ca)) (q (w 0x198c08b8a17034d 0x2d4633c86750c46 0x15825a9c23f0be1 0xb322b0c27507fa) (w 0x11325a9c32516a6 0x2d5608b82e300a2 0x1d5a5abc48d0c0d 0x6240c3812505c6))) (q (q (w 0xe242274b598212 0x2d760428a3e96b7 0x2d863a78b5f8ec6 0x4025b1c5db0b45) (w 0x1474513410188d2 0x2d9e3bf8b658ede 0x19a5b4c51d1015 0x22942254b6b8712)) (q (w 0x2db603f814c914b 0x2dbe0c4818705c5 0x5400d801f0db9 0x6240c389468dbb) (w 0x9e41b249478eae 0x1cac17c8b6096e3 0xf541d94b7385f6 0x14dc239860696eb)))))) (q (q (q (q (q (w 0x2de628d8ae696ef 0x2dee30585af08c5 0x1b763bc848b0db9 0x2df62ec847b12e5) (w 0x2dfe2ec847b0bf1 0x1d5a5c0c46708b1 0x4242314b8395f2 0x2e1e1d58494970b)) (q (w 0x139c5c4c3f51281 0xd942b386149717 0x20c13c85f30512 0x28fc4f98337067e) (w 0xc14180874f15f2 0x85e10f821b042e 0x1a0c10b82f30ead 0x3c431b863d0d2e))) (q (q (w 0x1d8c16882cd0642 0x6140068005027a 0x160c48b730ea6 0x113a10bc5370ae1) (w 0x13d45b34683827e 0xbc45b0469789f2 0x251c002872b16c3 0x2cda002c0050e56)) (q (w 0x153c56449478226 0x2e36358839a96cf 0x11ec486c38f1219 0x2e461c78906971f) (w 0x29a41ec85991195 0x2e5615f831e9727 0x2a1a5b3c4f716cd 0xfbc2b24b978d52)))) (q (q (q (w 0x2dc22b2c58d0b2a 0x2e0a5b8c3370642 0xa941b2833705e2 0xc845af874f1707) (w 0x2dcc3a98185059a 0x2dc44f94b998312 0x1d3c179875715f2 0xc845cc872b1706)) (q (w 0x1d4c0c28189059a 0x14cc26049f396e6 0x83c14b820916e3 0x2be419b828d06ca) (w 0x2d941908b610eae 0x6245af874f059a 0x1d4c0c287790306 0x1e144f9877f16e6))) (q (q (w 0x54403483ba8307 0x3f4209843d06f2 0x27cc3bf8b590ec6 0x60c39584670862) (w 0x60e3b580050ece 0x39c146c5e70b71 0x1b740ba4297863a 0x2be419b8109052e)) (q (w 0xbc4251875716de 0x1d9c2e3843116e6 0x1ae454346dd800a 0x1ddc3ad800d08ee) (w 0x14dc48e475b800a 0x146c3ad85f9092a 0x1b743b78a271566 0x168c152876b0d2e))))) (q (q (q (q (w 0x62c0c487850bb2 0x1a5e3c48b5d0e9e 0x2acc25a875b170d 0xeea36ec18b030a) (w 0x126c3ad814507aa 0x146c2c78401092a 0x1dbc27f85d90bd6 0x136426a85370dba)) (q (w 0xa942d186970ee6 0x62c0c387850bb2 0x1dac0c2818905a2 0x2dcc3a98b5d0e9e) (w 0x1a5e0c186110f12 0x4fc17182f10ead 0x624168818711ee 0x1d3c3bf876b030a))) (q (q (w 0x1b765b9875316ba 0x1b723b7c17d11ed 0x22cc19f46978d2e 0x1d5c5b78af90236) (w 0x86c006800905e6 0x263958005043e 0x1d9c34b84670e55 0x98a002c763000a)) (q (w 0x1d4c1788757030a 0x10243ad400d96e6 0x168c3b184970936 0x1cac09f87850bb2) (w 0x6240c382e30602 0x1dac17887570316 0x1b74004400d801a 0x1e240c186110ec6)))) (q (q (q (w 0x2d640a84009801a 0x1a40028b5d0e56 0x1d3c16880eb147e 0x2dcc3a981890012) (w 0x1cd2002c763030a 0xdbc3674009951e 0x60e1b786c0801b 0x12820c2c36f0d95)) (q (w 0xdbc366418786de 0x62e57d80088313 0x294a10dc43115fd 0x170453b421f8552) (w 0x5ee2de817a8943 0x2bf234bc5bb15e1 0x172c57a46c18b7a 0x1b3600b8ad88d97))) (q (q (w 0xfa2297c50b0a5d 0x169c27643e98902 0x10141f444e989d2 0x13b60ce826287d3) (w 0x295a367c49f11b9 0x1b760028323064a 0x2382395c01f1479 0x96418680d30136)) (q (w 0xb8c0fb82d1059a 0x140e582ad11b2 0x7dc11c82cc8e6b 0x1cd60e582ad0e6a) (w 0xab439a802505a1 0x72c0fc82d701c2 0x143439ac19d093e 0x1aa41c0474f93d2))))))) (q (q (q (q (q (q (w 0x6142d143818d76 0x1d5e0d282d08ea7 0x1d6e0e6806f03f1 0x11323b1c1cb05c5) (w 0xe3c3b3c42b021a 0x7441868abc8ed7 0x1dce00282e305c2 0x1dde186830f05bd)) (q (w 0x9643bcc92709a9 0x12ec1c3477f84b6 0xe3c26947858082 0x522459c49f0f13) (w 0x211c52e48dd8226 0x2476086844a91c3 0x48609481210df5 0x121633b86d50909))) (q (q (w 0x12c2493c38f0899 0x12c62ce837b0a3e 0x27ce08a82b505c5 0x263a0d4c2370351) (w 0x28b247ac51d11ea 0x14544ba498f8a3a 0x1c5a4bac5c109de 0x104c20c88170522)) (q (w 0x106420a8818944f 0x5400f8020947b 0x125251fc7210036 0x9842bb4a5d88da) (w 0x11b435e4a7784ae 0x25c61ab89708d7b 0x2a3e02a805908b5 0x12cc1ea85211161)))) (q (q (q (w 0x17e256cc005096a 0x17ea578c5df08fe 0x1ad41cd4af5911a 0x11fc24088b08d6b) (w 0x144c04af9800a 0x1ebe00287ae9303 0x185a4eac00513a9 0x140074617800a)) (q (w 0x186e002861a801f 0x1872313c0050c4d 0x14311461d800a 0x19e600286788c47) (w 0x19d21f3c00507cd 0x143104675800a 0x19c600286708c43 0x1fba111c0050445))) (q (q (w 0x144b147ef800a 0x27d600289f492c7 0x295a458c0051161 0x145244a57800a) (w 0x29c60028a709493 0x275a34ec0050d39 0x1455e49d7800a 0x2bb60028aec957b)) (q (w 0x2cea57dc0051699 0x145a84afd800a 0x2bfe3048796800b 0x2cee3a484671059) (w 0x2cec23284690e75 0x2d3623487469677 0x2d46311866d03ad 0x1c9a5acc6230cf1))))) (q (q (q (q (w 0x18aa5aec81d082a 0x188c3324b5f8c2e 0x19ac0ea4b61834e 0x104c2bb41d58cea) (w 0x16ec2de885a96cb 0x5400d875c96df 0xf225b9c839003e 0xe2c1d94b838c4e)) (q (w 0x167c26a4b878806 0xcec46c4b9985c6 0x6741684b9b83a2 0x4a45478150973b) (w 0xb3c0158b608253 0x91c1b24b61859a 0xf6c2b84247849e 0x22aa5cfc53f0bf2))) (q (q (w 0x68c16648ab8c36 0x77c1d284ea9743 0x11d435d4ba38b8e 0x17644444ba588f2) (w 0x26460e18990974f 0x2cca5d4c34d10d5 0x6740fe4b33855a 0x2eb60e184ee9757)) (q (w 0x217a5d7c47b10f5 0x104c5d8c7210552 0x18843524bb3882a 0x15cc014897f04c2) (w 0x23940fe84b70af2 0x14743ff83250646 0x17243fc497f833a 0x2ed627884e68ff3)))) (q (q (q (w 0x1454273806509c9 0x21446e4bb78a2e 0x1aec359839a9773 0x2cbe1d28b2e9777) (w 0x2ef615681cb05bd 0xeea5dfc4c1108d 0x1fc5d84bc192f6 0x2f160e581fa9787)) (q (w 0x2f1e0e58307102d 0x7f41dd819512f5 0x10544bdc5170a26 0x9e441c88170106) (w 0xf341548a3f0f42 0x2cac2188b0e9793 0x1bc1cc4b0f8b7e 0xbcc0fd84db168a))) (q (q (w 0x22c435987d7038e 0x101c23b8a8715fa 0x17e42918525061a 0x23045bf857716ca) (w 0x14e42ec8ba71376 0x2f2e3fb8509079a 0x145c28985050981 0x171455287d6979b)) (q (w 0x2a9628a85190c06 0x21ac4338bcb16e5 0x9e45e68195154a 0x217c264835b079a) (w 0xd8c3d088471792 0x2f2629288b0954b 0x2d1417a8bc70fad 0x1e841e68279060a)))))) (q (q (q (q (q (w 0x72c4884aa5954a 0x205a5e5c113178f 0x16ec3014bcd96ca 0xbec3de4bcf8c1e) (w 0x9e40fb819d17a3 0x1f5c0e589470e8a 0x170c2e284731052 0xd6c3d086030c0e)) (q (w 0x2f4e55285190a2a 0x15e25eac1cb128d 0x1474118877d144e 0x2dcc308885f10ce) (w 0x9e45528bd3079a 0x2f4e17687bc944f 0x7ea5ebc1cb11c9 0x2f0a5ecc1cb00fe))) (q (q (w 0x9e41e381fd0a3a 0xb925e1c7a1154a 0x2f0c4334bdb8bee 0x72c3eb82f3168a) (w 0xf3413c819d03ee 0x2ec25e1caa50f42 0x1f5c5ec81cb1312 0x1ef417d82ed168a)) (q (w 0x2a94513886b1786 0x26261e682790f42 0x14e42bb8417102d 0x113c2688572944f) (w 0x2384089851d166e 0x11cc260882910ce 0x21ac30186070b86 0x8243eb8b45144e)))) (q (q (q (w 0xbc41808363041e 0x144c28a851904f2 0xa8c51f835b0a2e 0x2624152885f079a) (w 0x262619188bc8413 0x145428c85c314cd 0x299e0be849a944f 0x16e2552c38f0765)) (q (w 0x145c28c84310b96 0x2f0e2e086029763 0x7a415180b70c51 0x2de1ad83cd045a) (w 0x174314c06102f1 0x251a05bc473016e 0x171c4148bd988f6 0x145427484e50386))) (q (q (w 0xa8c3904bdd8a2e 0x24241dc87a10102 0x2f8618387a097bf 0x172427381c303ba) (w 0x29225f1c5170a2a 0x67449b88dd0856 0x131c1d288e11052 0x6540178379154e)) (q (w 0x7f41db81c30392 0xa8c3d08085060e 0x162c42f84170e42 0x2f8c3eb8bdf0802) (w 0x144c1e68279102e 0x82442987f70a2e 0x2cda2c5c3890a2a 0x1f5c4148113016e))))) (q (q (q (q (w 0x13940e185c90b8e 0x214c28b858b09d2 0x2d1428a835b0412 0xce400240b7879a) (w 0x70c1018be08b17 0x1ad2101c279102e 0x2ecc40b46b58c4e 0x25ee042897a9767)) (q (w 0xe2440b8bb317bd 0x145c28a85c709de 0x12525efc20910a6 0x2f0c435847b1766) (w 0x14541ad820910a6 0x80c5ef88290a32 0x2dc1e68b4516e6 0x80e49d82ea816f))) (q (q (w 0x2da49dc5c909de 0x6743de40b786c6 0xb8c2d089369767 0x145c28984be97bf) (w 0x23840418baa97c3 0x2f8e1e684f1102e 0x7f40ca819d177d 0x144c13c8083177f)) (q (w 0xa943d082a9147e 0x2efa5f2c3cd0a2e 0x12fa5dfc5170a26 0x8ac59ec4c1167a) (w 0x205a5f3c5170a26 0xc0405b4be597ca 0x15e41d8870a97d3 0x2384433897f0a3a)))) (q (q (q (w 0x2fa43d08bbf17ce 0xf3413c8be510be 0x141a4bfc2c50a12 0x168a5dfc567094e) (w 0x6143118be58856 0xc9419183e70cf2 0x2fa60f8807d059a 0x168a5f5c2cb1181)) (q (w 0x19d42158bed8306 0x2fac1678323110a 0x2fa40fe81970336 0x2efc40b88670bb2) (w 0x1fdc28481c50392 0x162a5dfc2ad0f42 0x27cc0cb819b0676 0x2efc0fb88e505be))) (q (q (w 0xab43d087f70a12 0x19d406d8bec8b17 0x1cc19d8339110a 0xb8c16f81970336) (w 0x2efe15681f703f6 0x168a5f4c9051071 0x19d4311818301b2 0xb3419283230cf2)) (q (w 0x2fa40f8807d04c6 0x17645df81c50392 0x205c28384a710ce 0x1d642e384ef0712) (w 0x145413c85670b16 0x1fdc28b8509079a 0x162e15687a110a6 0x217c1548be3147d)))))))) (q (q (q (q (q (q (q (w 0x2f0c3eb886b0b16 0x9e41b182f3060a 0xd6c1e685150a32 0x25fc05b820910a6) (w 0xe14021458b8f42 0xe142624043813e 0x2f8e17980b6947f 0x21ac43385d9177d)) (q (w 0x67440b83631786 0x70c5f187d703ee 0x146413c87a10b16 0xd6c3fb85090a2a) (w 0x112a104c20910a6 0x83c104458b822a 0x17c0bc420992fe 0x2dc1048bd092ff))) (q (q (w 0x8261d28b10816f 0x1fe2588cbe7108d 0xb7a3fcc5170a2a 0x27fc49b4bbf926a) (w 0x9042594bd18226 0x21fc43c4be3847a 0xabc15889d497d3 0x2b7e1c78ade97d7)) (q (w 0x266a044cb5f0111 0x2b7a4cdc397022e 0x20a43eb8b5f8396 0x181c2e185c508e6) (w 0x2fb628a85190c06 0x2eaa5f7c6630ce9 0x72c1724bf184f2 0x2fd604281fc97e7)))) (q (q (q (w 0xb325fbc3e70e01 0x14f44584bf9832a 0x139c5db81e897f7 0x6741e34bb78b7a) (w 0x8b428a8bb697fb 0x14745fe4bb78a2e 0x2edc4298be7108e 0xbf418187bd0f42)) (q (w 0x163442f8867176f 0xbd42898515016e 0x30062ec85ec97ff 0x104c1c78b43089d) (w 0x217c17a8bb69807 0x2ede5ff88670c26 0x2cfc5ffc6230cd9 0x21ac5d48bce980b))) (q (q (w 0x2e9a5d4c5150a32 0xc344584bcf866e 0x302620988d2980f 0x21e2605c5db1161) (w 0xdfc25a4c0d8b42 0x14e45b24c0f833e 0x148428f88b09823 0x14860ce8b688a3f)) (q (w 0x1ef43eb81cb12a9 0x211c04282fd05ea 0x13dc27e87a110a6 0x2edc42f88170a02) (w 0x14844334c138e8a 0x1ef418187a11826 0x3943664c1585fa 0x2dfc4148ac50586))))) (q (q (q (q (w 0x145c118851910ce 0x14e417e85cf0ba6 0x13cc4298ba91826 0xbd45db8c15108e) (w 0x17c1d440e59072 0x39618280e4958b 0x184428c834d1785 0x171449c4ba98a2a)) (q (w 0x20a249cc5150a32 0x181c2e18473121a 0x146440b834d0c06 0x1f5c5d488530a2a) (w 0xc249cc6111272 0x1b744334ba991a6 0x255416681fd038a 0x2ea43de819d055a))) (q (q (w 0x24e443580850a12 0x13e43d088170802 0x2e441c84f1108e 0x16342c883cd0846) (w 0x217c2898515016e 0x70c4aa8bd29753 0x2ea43eb85c909de 0x21427888470a2e)) (q (w 0x164420089090712 0x163440b84f90f42 0x217c2898515016e 0x2ede19b8b329753) (w 0x275a5d4cba90e89 0x134454383b900f6 0x23644e6887f05c2 0x2f4e15687f70a12)))) (q (q (q (w 0x304e07780ed1579 0xd9419082cf1742 0x168c5e983370672 0x219c2ec8ab31736) (w 0x127c17c87bd055a 0x1fdc28484ff108e 0x24e443588170802 0x16442c688531072)) (q (w 0x305605b85130a2a 0x19fc19c89fd0c35 0x1dfc144802f14ae 0x7e41dd8393046e) (w 0x72c042890903f6 0x108c05c8c150f42 0x1fdc28483cd102e 0x2dc42985910802))) (q (q (w 0x24e443585130a2a 0xbc43eb4c1590be 0x2ec61558bb0982f 0xd14570cae106c9) (w 0x30543eb88671833 0x2dc42f893910d6 0x306e0ca84c4982b 0x305260ec9d70ce9)) (q (w 0x19d25d4c7451752 0x275c13182cf047a 0x1fdc284807b0282 0xce41dc8c15855a) (w 0x70c46c82e30676 0x1ef41568ba3154e 0x145c1e6851505f2 0x82440b83890802)))))) (q (q (q (q (q (w 0xe2448988290b8e 0x163c28b822d17ba 0xb5c2898515016e 0x1252104c93910d6) (w 0x8b63fb8509150e 0x2b6a5d0c3251741 0xce45d088b11302 0x168c5598a5d17a6)) (q (w 0xab43fb8509093e 0x305256dc5d91736 0x1dca5e9c1411312 0x98c16680ed064a) (w 0xb8c0e18213032a 0xeec034807b17a6 0x2b6c4238be106f2 0x1ef41568b9b102e))) (q (q (w 0x10043fb850905f2 0x144c28a80b70b1e 0x824429893910d6 0x211c0188bb28ee7) (w 0x7e41bc8195098e 0x205c5c780850776 0x214c3b987a10396 0x100449c886b0412)) (q (w 0x144c28a80b70b1e 0x1dce0428a4e8413 0x1fe42e487a109ca 0xb4a3fcc5170a2a) (w 0xdfc257861d01da 0x7f40e3822d0dba 0x6744aa837b078e 0x2141dd87f70a12)))) (q (q (q (w 0x24e443589090726 0x2e43de8b1110be 0xf3421182f10f42 0x163c20087f910a6) (w 0x205c2898515016e 0x20e443382090fae 0x8243eb82ed10be 0x82642f88671072)) (q (w 0x1d5a116c6270d7d 0x21ec19c8abd01de 0x4bc0ac817508e6 0x27c05486a301a2) (w 0x8441ae80cf019a 0x20a420a8ba10e42 0x2e3c56d82ad1736 0x2dc3fb8509182e))) (q (q (w 0x1ef2068c85310d6 0x13fc42380d105f2 0x24e4433858909f2 0xc944ea40d19072) (w 0xb3401180ed0646 0x6540dc81f905a2 0x1e843fb85090456 0x3b45c145898f7a)) (q (w 0x2ec42c484c48d7f 0xeec1c783791052 0x21428b85131212 0x15142fc45898f42) (w 0x1bac3788621150a 0xc8c19285eb0a56 0x23042ec87f70a12 0x219c3de85890812))))) (q (q (q (q (w 0x217c41c893910d6 0x42c4424589894e 0xb8c0cb819b021e 0x2ef40e5833903f2) (w 0x129c2c487d7055a 0x1fdc28484c90a06 0x214072893910d6 0x1ef442f80d10f42)) (q (w 0x1fe615782cc8b13 0xe7236ec6dd14ae 0x2a1c0278adb8d66 0x29a40a5837b08f6) (w 0x5f45578acd1212 0x27943fa86dd082a 0x13c4423819d03fa 0x14243de858910a6))) (q (q (w 0x21ac43385d90fee 0x1e8404288391272 0x162642f820901a2 0x295a588c2b305bd) (w 0xde45578a5594aa 0x7e40ca8237098a 0x1f5c0e58bc50efe 0x1424264850305da)) (q (w 0x24e443585170a26 0x1e8404280e510be 0x152455988ce8a07 0x112c1c5859d0852) (w 0xbb43eb81131226 0x11ec5bf887b04ca 0x214c27888470062 0x3443d085890a06)))) (q (q (q (w 0x219c10487f70a12 0x217c41c893910d6 0x11f42a185f881a3 0x2ea406888168413) (w 0xb453840d18e8a 0x189c35683828a07 0x24e63fa8b588b13 0xe3c214847f0891)) (q (w 0x2ea631086ea9743 0x25aa20ec7e70839 0x1f9e21982c1025a 0x205a4b5c4090935) (w 0x15a4423897b92f6 0x2ec606887450a3a 0x18725d9c25d03f5 0x205a5eec6750392))) (q (q (w 0x15ac5d84be18826 0x30562ec80d10bf2 0x2ec60688bb11799 0x4dc2318773102d) (w 0x273419c87d70b96 0x9f42b5856f1162 0x11ec41484311762 0x3054239847708fa)) (q (w 0x1fdc28485250a46 0x17642f580d10e8a 0x1dce3d0883910ce 0x44c17281cb10a5) (w 0xb425d8c7d70b82 0x7f40a18145111e 0x211c5f0897a979b 0xbb43de8bcd033a))))))) (q (q (q (q (q (q (w 0x1d1406887a11072 0x214a4bdc839092e 0xe240e181cb12ea 0x8ac089844f166e) (w 0x2f3628b82310efa 0x21ac5e6897b0fad 0x25ee3d087450ee6 0x2f3608681110c4d)) (q (w 0x25ec414834d144d 0x19e24bdc77310d6 0x13542bc8265047e 0x189c2cf82b313be) (w 0x7dc4f982e30c46 0x2f140e5807900de 0x1f5c42984750226 0x170c2e285c11052))) (q (q (w 0x145428c83370c16 0x1dcc43587f70a12 0x34441c87a10e8a 0x2ec2513c97b08e6) (w 0x14641a6860b0b8a 0x201a5d8c4730a2a 0x2ec4403c8290b86 0x14644bd8473144e)) (q (w 0x1d143b9886b0a2a 0x125441c497b8f42 0x17ac2ee8c0a944f 0x289c20784070ade) (w 0x9f441c87f70a12 0x1e844bd88670506 0xc8c2f6440781a2 0x2f864588a278bba)))) (q (q (q (w 0x44c0e588c905c5 0x17142e087d710a6 0x2ec434e83370c16 0x21ac28485150a32) (w 0x11cc433880708e6 0x25ec13e8283080e 0x14643d0877310d6 0x101e06887450a2a)) (q (w 0x15c23b9c2391161 0x12524bdc5770476 0x20e440b8bb18826 0xe4430e4c0b81a2) (w 0x12c0248bde982b 0x19c43344c1f8226 0x308e17c84069843 0x15c2610cc2103ad))) (q (q (w 0x309e4ef8c258a46 0x23545a08afd182d 0x14242ec847708fa 0x219c60584070fee) (w 0x1a742f74c1781a2 0x1424615c8d51853 0x44c15682e304ba 0x17143eb85c31052)) (q (w 0x302c23983370c16 0x305c43585150a32 0x219c3a28c230f7a 0x19c2616c83901a2) (w 0x177419f869916a6 0x44c171825d185a 0x170c3eb8829055a 0x305c435860b0b8a))))) (q (q (q (q (w 0x142428a8519066e 0x1d1441c8c0b08e6 0x305e61187bd10ce 0x70c5e98a4f09dd) (w 0x1f5c15688d905c2 0x171c40b841305e2 0x2e9c414854110a6 0x14542ec847b0bf6)) (q (w 0x305c60584070a2e 0x3444338c230f7a 0x254a068c7451072 0x201a203c5150a32) (w 0x21ac20387d71666 0x308c3de8c1701a2 0x11cc3a285150a32 0x101e17d80d19816))) (q (q (w 0x3423a2c0fd01a1 0x2345a5480785e6 0x2d2e09380d0949f 0x13525e9c1c309b5) (w 0x14e44b98c0b8b2e 0x18843458328982f 0xc8430a83649847 0x159c19b80e5016e)) (q (w 0x19d408a87ee985b 0x6740cb8817000a 0x142445e82cd0056 0xab441c847b0fee) (w 0xee2617c33b0672 0x12641c5817f0106 0x4f42848afb0a92 0x2d7c41c847b01a2)))) (q (q (q (w 0xf9c32d8701102e 0x17645bf83250cf2 0xcec6178c2d10ce 0x21ac23d85090672) (w 0x2bee20387bd1072 0x1f5c57d887b10cd 0x20e4435847b100e 0x2bee06883010f42)) (q (w 0x70c16e8b5b12e9 0x145c118877d0456 0x8c613285768457 0x214a3bec4070f79) (w 0xf22115c1cb0456 0x45c30e497588ea 0x15dc20c808896b7 0x34409e87f716ca))) (q (q (w 0x4f40784c2d9072 0x45c30b863701a2 0x30be3fb89f3166e 0x13bc1c48905102d) (w 0x72c0f888530b82 0xb340cd8c2f0386 0x2bec28b8515117a 0x1df440387d7055a)) (q (w 0x66c6164c2f9072 0x99408b81fb03ee 0x1a744f98b3704fa 0x1df42f985090456) (w 0x8ae57d88070fae 0x66c142807503f9 0x19e432a862302fe 0x45c08a81c50ce2)))))) (q (q (q (q (w 0xc9411582e105be 0x1fdc2848c2f0646 0x1df415680d1027a 0x30a203ac8070fae) (w 0x136426d859704ca 0x2ef40e582e3088e 0x182c5a985c110a6 0x145428c807508e6)) (q (w 0x1df415685f30a12 0x1d657d88070fae 0x30aa115c4971071 0x136426d859704ca) (w 0x2ef40e582e3088e 0x11cc30585c110a6 0xd3443380750456 0x142428a851910be))) (q (q (w 0x1df43d082ad0be6 0x1d657d88070fae 0x2f0c4298bed102d 0x145428c834d0c22) (w 0x1d603a8afb0f42 0x8ae30b863701e1 0x1d428cc30101a1 0x18de0e9899a80eb)) (q (w 0x1df612e826509a9 0x3ac0688069162d 0xe240348a388fef 0x119c22f8151098a) (w 0x34428b85130862 0x1d441480eb102e 0x295c3fb8bc490cf 0x141419c833b0ace)))) (w 0x171c5f3886b10a6 0x1e8428488670b86 0x39603a882901ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,548888),(6,222108194734179),(7,1805979735667294212),(10,15705161861),(13,15705161863),(15,15705161875),(16,657604719426961424),(24,8412530502476195242009),(25,936845489248256133),(33,8449347457471455756421),(58,1925207),(68,178283313818643190094904737796),(77,56631425687559),(91,1925297),(104,1925272),(106,56631627227183),(107,74357830281905344559374511),(112,1491011),(114,319903477708311224954427477724759056359440),(115,100067639189659),(122,972892981387534483),(128,1121511769090990233),(144,9371914347487110922366),(148,8191327264454321799303),(189,9187550532977523703905),(193,218259904036963),(194,224307217989731),(195,213861857525859),(196,216060880781411),(197,5839020087),(211,10773348923201055662084),(212,10773348927599706152964),(220,810742502202318980),(221,1026919682631073957),(222,125355601207437),(223,1026919682362613892),(224,1026919682631049348),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,10847144912193109417990),(244,819750800968704134),(245,1035923583082487942),(256,100067437764742),(257,609126650398519927660924878935),(260,572024229798355023),(267,131399223705680),(269,136904097587350),(271,140203907317905),(273,1806001728584532012),(277,2435078315666797805572),(278,27204004155144888637243396),(280,508950742586228783),(290,14026547294),(291,140753394712749),(303,30239925592079),(305,30240126828564),(308,8855364993670578290824),(320,11252991316006586122306),(326,9372053999211693686962),(328,1053944579265675409),(330,1085481871150817420),(331,76775866361542194415173787),(347,110016861820450416188031020),(350,14429888659),(353,837769598330101906),(372,616568497283720817802066059390),(387,328789163828887577),(396,508960090515251217),(397,118210654806169),(398,1108009767241474203),(399,1126004373065261234),(405,1053946228801650850),(406,128655545450658),(407,360328106927792153),(417,1148546560659128482),(421,999917878961954969),(424,1148555356550946997),(435,80273342496835),(438,118761350267033),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(448,262470492037476336092465086468),(449,1459221259950268420),(451,15302434948),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504854511622),(467,1153058409375654104),(468,126457663250566),(479,69826370846779),(483,59380540940324),(484,15053020595190753755202),(485,932334193106534532),(487,1687715),(497,38387453479846891496267846),(499,1842030525603495980),(500,572019280922140745),(515,1925301),(520,53331481591825),(525,936845489919369358),(526,2271892347914856037619194541916176),(535,1751949738842415122),(557,999917878962077846),(560,128655679652002),(578,311992929976338370547801489474),(592,9408961006405741690977),(594,15436906723),(597,8892384604050120908935),(600,508962288800735305),(619,463924644064911433),(622,1080995317846433966),(623,118761685811348),(624,68727664943205),(625,1044961022799282285),(628,1071984270166769830),(630,454893802491289620),(641,2545947948336170573830),(652,1925289),(655,2292182188181463838263381710028846),(656,563012082606710825),(661,13429734148748914294828),(662,13429788193594314162220),(663,307042076661112988414421516332),(665,16108069036),(666,633898146676450631113330000044),(675,13503584177088541540430),(676,13503521126143398363182),(677,13503584177088541343790),(678,13503584176538181550126),(682,1153061708514320574),(688,131957436235919),(689,1144046262788145326),(690,633902075796053850299794063534),(694,887253111956381721),(708,30225949706249592599789572),(709,423386199232012307),(724,60480052568134),(729,69218973049173059629457468),(753,9408947495606255321250),(755,17047707834),(768,9445881521099398504670),(771,1153061708313116862),(772,140754200363223),(779,1751936540138848260),(780,122058542596243),(781,1769950938648330244),(782,1787965337157812228),(783,122058542899350),(784,1751958533056086060),(785,1823994134176776196),(786,3318039),(787,1842008532686258180),(788,999903582089232519),(791,3350793),(792,247725470584791078),(795,56630687752199),(796,3219733),(797,3252501),(799,3318037),(800,2662705),(802,3252503),(803,9408947493957323702462),(804,10268082216),(805,3350807),(808,3350811),(813,3318049),(814,3350817),(816,3219749),(817,3252517),(819,3186983),(821,3252519),(823,3350823),(824,1769972931565568044),(825,14352044320389790793794),(826,1783483730447679532),(827,14499618272979467206722),(828,1819512527466643500),(829,118757524684936),(833,3468379737510098706453),(834,463924644199129120),(835,3350833),(836,8389009453),(838,1085481321462112396),(839,454889953395154949),(840,1024107),(842,3350845),(843,1148555360644874430),(846,4649056922774018572332),(848,3350847),(849,129202415255684),(851,3219781),(852,3252549),(853,3318085),(855,3187015),(857,3252551),(858,252563344724350999821138575364),(859,14942340130748496445506),(860,1787978535861379090),(861,14610298737421724516418),(862,1801492083522560018),(863,17614096554156082120614521895129235460),(864,9224493560170953719986),(865,1108007568553853078),(866,1085494518219399313),(867,68726255394893),(868,454917440850272261),(869,972895730301067399),(870,9187514495383337353363),(871,463926291520200745),(872,2271899778577775274351287710793772),(873,3187055),(877,3318111),(878,2535578531063748523536143618441232),(880,15053047628335000698926),(881,3285359),(882,80273342496875),(883,756685010740740136),(884,1026900988382969956),(886,729663412976517192),(890,80273342496892),(893,1143994578694602878),(894,1080944183911415920),(897,963850593599782998),(898,819735405523927094),(899,1035908187637710950),(901,486444289657053225),(905,74357129229057803783684231),(906,80273342496840),(917,128656686489765),(922,3911173669917072728105),(923,684627416702812184),(930,1925269),(935,463926290647785513),(937,15053092659383337893938),(939,454892702778163205),(940,14362984534),(941,463893304023654407),(942,80273342496864),(944,810728206269186100),(945,463901001544704022),(947,47833453633555),(949,463918595274121235),(951,508960089105965073),(953,2150158270771006118243477641109550),(955,33539064520742),(956,495452588020785190),(958,56631426015279),(959,463901001477644326),(961,1116994974048518160),(962,15637979301),(964,495452590436966473),(969,454900949786730537),(983,2150098844208105591415721020260358),(995,5172623582532897940802930366758982),(996,16644685944),(1009,1040457421293019305),(1011,1499283),(1013,1035926876180766772),(1014,77078097838972647616594086),(1015,119989355976491107170304004),(1017,8855473082259450224692),(1018,68726255132717),(1020,32989308690468),(1021,216195324518277137),(1023,4612194980714644938793),(1025,1116972980930379896),(1027,1925303),(1029,68726725320740),(1073,508963389318750249),(1084,463922444504809545),(1085,69827377741886),(1086,95118830026900),(1087,69825297276990),(1088,9408812373322977894598),(1089,463922444504735766),(1090,1416241616446957777358985134688689933623803908),(1091,1071984270166614182),(1092,572024230469492798),(1093,328780366661992465),(1094,67624126308374),(1095,51682885394454),(1096,34088551882774),(1097,17114521753),(1098,84122774044758),(1099,141295700902008),(1100,12950091770787864870978),(1101,10268639272),(1102,9076770979996205965462),(1103,3624206360),(1104,83566507917336),(1105,8053391384),(1106,572017632124526614),(1107,55529901023268),(1108,12147032088),(1109,19949268380100378662846468),(1110,9408911461862038323398),(1111,1143998427991883828),(1112,262470492037476332793191841836),(1113,495452590638293065),(1114,8412399913481976782872),(1115,69825498669118),(1116,572019281996005438),(1117,122609975935048),(1118,32989040254996),(1119,7932955736241568268438),(1120,8523849788),(1121,16845348924),(1122,454896551270432809),(1123,9371909869178868383886),(1124,8389099571),(1125,572010484829143110),(1126,508960090515644448),(1127,13540387581146570522690),(1128,2271904730338006202848682145497134),(1129,69825498636368),(1130,563017031214342189),(1131,311992929939422362203222278210),(1132,34088551882790),(1133,122058542530583),(1134,391843405828882440),(1135,140202699571286),(1136,15302508644),(1137,8855491125252108075204),(1138,454892702644117542),(1139,310770916827136005),(1140,9408947493956987895987),(1141,91812912316438),(1142,8855491125252108075141),(1143,563012082606932016),(1144,32989040255012),(1145,11990861078954968186946),(1146,563012082606768164),(1147,62128917127200),(1148,77380144857964063204180141),(1149,59380406312996),(1150,1144046262788087982),(1151,83015275585544),(1152,1148555905367113890),(1153,1130525566757953671),(1154,508960089106333704),(1155,4169401049959085973529),(1156,360328107062009881),(1157,7342313101425507639321),(1158,3800452665382795665433),(1159,1117010915222388856),(1160,30240126844950),(1161,4685909891719534927897),(1162,184665178586136593),(1163,328801260268757017),(1164,14610325770565971460142),(1165,68727664648261),(1166,423386199231766547),(1167,77682671415708311308050484),(1168,105011884277870),(1169,53331213156369),(1170,508960089106333764),(1171,463918595878494230),(1172,67627213692996),(1173,756695457309204614),(1174,8707709976289488437393),(1175,79172421296209),(1176,13503584177088541343783),(1177,756683907134595081),(1178,69825297104947),(1179,391858252256043033),(1180,20771337619641134942900394858547036164),(1181,4827785482278566801817606686490711),(1182,247715573369208839),(1183,136903559659574),(1184,117661570228358),(1185,1148553160883421371),(1186,238708374114467845),(1187,423386197419933721),(1188,391851654179504150),(1189,391851654179504153),(1190,1044961022799282309),(1191,47833453846550),(1192,328785314934104086),(1193,1148555359906676919),(1194,454892702174330888),(1195,936845491127328910),(1196,72540124406297331178479641),(1197,68723503702036),(1198,60480052420678),(1199,8892267487367984693388),(1200,436900845800652817),(1201,563009330539249708),(1202,328785314934104084),(1203,3726571094801937383449),(1204,9371909852130196578344),(1205,53331481927712),(1206,495452589698629654),(1207,508946894765039624),(1208,1148539964663128218),(1209,572024230469492830),(1210,1010191112170186332089059213378),(1211,1108004270018969750),(1212,79167588868105),(1213,62129789599789),(1214,60480052568102),(1215,999908531435126919),(1216,314470321470415540720478142508),(1217,508960089106317320),(1218,56630419439654),(1219,495452588557656105),(1220,562982392705753108),(1221,67627347927110),(1222,69827377872990),(1223,4686036006804967432272),(1224,9076870067985173766183),(1225,105011884302430),(1226,972892978166177925),(1227,508946894630887441),(1228,508946894631018513),(1230,1080981565830127687),(1231,9076843046387410083975),(1232,572025879736934494),(1233,9445881518900173889726),(1234,77380661366797577248817318),(1235,108307264643080),(1236,62128917159968),(1237,9408911461862038323366),(1238,8523849836),(1239,360328106927792145),(1240,9372026932528314458153),(1241,495452589698654246),(1242,999903582626168977),(1243,118210654576788),(1244,9445818464105330507885),(1245,572019282331623472),(1246,508966136420106257),(1247,56631627399206),(1248,463926292795432998),(1249,8855121781692070961176),(1250,77078097884015242771832994),(1251,792725353370058887),(1252,1080943080238358569),(1253,9076870068535266418886),(1254,69827377872958),(1255,633902378211998707192077582498),(1256,1130533264211607716),(1257,633902378211967181993612247202),(1258,2150190453584585897409895756611588),(1259,14647012062339038109700),(1260,140750106263615),(1261,549493036112371767),(1262,454903699236519941),(1263,123314603042287727034376258),(1264,572008835830136858),(1265,508967237811044429),(1266,69827176046639),(1267,56631627382820),(1268,495452590638030889),(1269,69823657410009289765077124),(1270,463901000940683272),(1271,972895730905170070),(1272,7584178224),(1273,47832447107091),(1274,25994340335139282386731012),(1275,68727664681037),(1276,12818825270),(1277,34088551628819),(1278,34088551653395),(1279,45633893752854),(1280,97926976340410233052758020),(1281,30239858483222),(1282,15302434981),(1283,9408947481861890392262),(1284,463924642386993193),(1285,140754603065566),(1286,1153054008510218385),(1287,136354408882296),(1288,8389099579),(1289,131400163344478),(1290,1026939476390346884),(1291,247725470047715335),(1292,17047339134),(1293,130299712094288),(1294,140754602655920),(1295,792728651904958600),(1296,792728651904909447),(1297,1085481319381696648),(1298,7584178256),(1299,68726724976693),(1300,9445876983410548113534),(1301,77380661380308928101482672),(1302,572019282331623504),(1303,563012082607079492),(1304,59380540940356),(1305,876604),(1306,572025879736918076),(1307,1747430194417139756),(1308,108306794856456),(1309,486444287844851717),(1310,131947905556497),(1311,1062975421308764293),(1312,2150158270771006118243477641134124),(1313,9408965508355497582782),(1314,69825296998447),(1315,4899495977),(1316,2435204416456364179460),(1317,96114288681857373186736174),(1318,968378385771675814),(1319,972861642084851847),(1320,7181475876),(1321,140203907317936),(1322,2576143350271125651360332959236112),(1323,33853833920188962826453008),(1324,1144011620587798544),(1325,8523702366),(1326,53332421533776),(1327,141295700902000),(1328,9445881516150925017278),(1329,8634103165972460978324),(1330,56631627014151),(1331,53331682861073),(1332,572024229395554336),(1333,16108069005),(1334,563009333827764284),(1335,436892599463755784),(1336,2435204417556077133828),(1337,108312969494662),(1338,436889300592893960),(1339,62127776063527),(1340,247720521641435143),(1341,184668476852469765),(1342,972895727079120967),(1343,633902378211998707191070949538),(1344,972895723387936791),(1345,819752446477123600),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1348,980486898419940577872737484862),(1349,436900846203641888),(1350,109406306467848),(1351,999917878961578119),(1352,906210194089666827543604756526),(1353,122602056712224),(1354,77078245480477032680317118),(1355,16107839687),(1356,1085496165540438178),(1357,9076798001593969721415),(1358,9076798001593969074199),(1359,8389492827),(1360,9076770979996205965510),(1361,609136625549358428175966994566),(1362,463918595744276548),(1363,71939646596776409689276550),(1364,9371914346387263750270),(1365,20937491109219495005680807752510283842),(1366,1144046262788169902),(1367,436889300592959505),(1368,436893149622231072),(1369,563005485335814217),(1370,1153061706366836926),(1371,463924093235306564),(1372,2990405),(1373,463901001544548359),(1374,144296838723706290810476723457673614475268),(1375,56631426162767),(1376,14462814868921438027822),(1377,810740302977540228),(1378,126457663250575),(1379,631423777164660361275428536358),(1380,9408961004756541432034),(1381,131407076188294),(1382,436900845800595473),(1383,563012083211083824),(1384,9408924973760431661218),(1385,14966071376),(1386,62128916791313),(1387,74357424381469331744276614),(1388,18777495625973433720823837405930176548),(1389,14647174208971610841094),(1390,508963389319012425),(1391,463922444504735782),(1392,1153025970023686269),(1393,8892375604550803300525),(1394,69827377897573),(1395,1062977070912282788),(1396,824251100920053800),(1397,1121527164602982497),(1398,17614177713508382658974751463701684228),(1399,463918595744276488),(1400,69826371084375),(1401,508946894765105169),(1402,572017629976780822),(1403,53332421566496),(1404,2576128491667288936085707345477676),(1406,2576128490155799620174094440783916),(1407,9445854489601129496616),(1408,67074706038837),(1409,1121523316177100897),(1410,9445881516150320775343),(1411,69826572509251),(1412,8523538499),(1413,62128917127235),(1414,14647165178680061501444),(1415,9187514498681939878094),(1416,34088820334630),(1417,69825498636355),(1418,441397847553171511),(1420,5839020054),(1421,131398552535110),(1422,4899495944),(1423,8523368657784919343254),(1424,1153058409979633880),(1425,1153058409308528856),(1426,1108007568621101254),(1427,548904),(1428,999917878962151559),(1429,136904097587335),(1430,5152341178370962201361577613508743),(1431,9076838537839242788999),(1432,6308945987),(1433,391847256133115929),(1434,391843406298685448),(1435,423386197419933718),(1436,9408924972660920205478),(1437,119305065381912),(1438,71335183677961894102401192),(1439,88859848212345678522023942),(1440,68727664943181),(1441,29319919473868721944207383),(1442,13825671192),(1443,423386197889835030),(1444,423386197889835033),(1445,15772344471),(1446,1121528263174127640),(1447,68727664451629),(1448,252559716987521837668862312452),(1449,68723033915437),(1450,391858251249369095),(1451,1153061708313059518),(1452,262463237744553761983627837444),(1453,119989097627488584571437060),(1454,79173159493713),(1455,3800452665382795665449),(1456,2028404386586195586886435954900998),(1457,563003835598651442),(1458,508967237542551600),(1459,1148554810352263394),(1460,68727060865060),(1461,6124994650490130194503),(1462,184665178586120209),(1463,136905774579814),(1464,8855482116403384123556),(1465,1687648),(1466,490936345016475718),(1467,1153061705090981983),(1468,1044962122512236653),(1469,631423777755100336306609701014),(1470,4686036006804967399511),(1471,572025879535558743),(1472,9076798001593970114713),(1473,262470492037476332790507159556),(1474,9076798001593970114583),(1475,436896997912944708),(1476,131406002446470),(1477,609136625549358436973200851078),(1478,14462706763836066160646),(1479,38387195238940657974698009),(1480,34155954870289455863111705),(1481,4685909891720273322016),(1482,1126004373065261239),(1483,98229908794118235862171714),(1484,495452587550883862),(1485,572013781216305199),(1486,454892702778335252),(1487,572024230469533775),(1488,572013783632502857),(1489,8560329705974398263431),(1490,119687567288493311217205314),(1491,572025879736934462),(1492,1643872141999194156),(1493,454892702644117512),(1494,9076870067985174806567),(1495,572025878663061566),(1496,62128917299273),(1497,283753167957860360),(1498,74357830308926942525276326),(1499,860235361274994713),(1500,3210062261837581459476),(1501,2150187984958800258232302042628102),(1502,463904850171043881),(1503,572008833883758630),(1504,71335072983952561390821384),(1505,9445881521099197178046),(1506,463901001410486280),(1507,463901001746030614),(1508,20771479616327491572077834781940203566),(1509,3800421122591875735577),(1510,15089828501747556081668),(1511,860257356205662311),(1512,391851654649405465),(1513,91816603738182),(1514,3800452665381587591193),(1515,3800484172986658979881),(1516,4685909891718528155673),(1517,4685972946511357853718),(1518,17613609726801645310645872814238875652),(1519,3210048751038498021398),(1520,20771378196846996932004104412875571244),(1521,55531914371117),(1522,549493036447842323),(1524,4685936917166730846270),(1525,2150190453584401461496005454520324),(1527,1319612968828518444),(1528,797192662938886152),(1529,463904850170945558),(1530,328789163828871193),(1531,1652879341253935148),(1532,90713736257586),(1533,18777597050402363529304283675741339692),(1534,486445391383273513),(1535,1328598175166021636),(1536,69827377856572),(1537,34155954870293305093595161),(1538,2089330846582459044890558647549956),(1539,2150158270771006118244577354039340),(1540,572019281593294921),(1541,67627347927078),(1542,463922444504735795),(1543,454917443333464069),(1544,4685981958111477964848),(1545,144296838723706290810587421937615168020501),(1546,119989097659022580941733892),(1547,572019281996005414),(1548,1153022121732989053),(1549,1062975421309026341),(1550,2150098843603716468584700197396484),(1551,391843405828792327),(1552,262474118076930293647676858374),(1553,4575269945379467411500),(1554,563012083210911821),(1555,8275532637455916043283586448203842),(1556,38085775553376679274856492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743000,get4 s2743000 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743000 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39420a80831781 0x20e428b8513102e 0x65c42384070f42 0x2d2c1668195033a) (w 0x101c3de82ad117a 0x1d441488070fae 0x39606883010f42 0x13c440b890510bd)) (q (w 0x13bc27388470712 0x214c0ce81f10b8e 0x23645de82cd0386 0x20e428b8515055a) (w 0x1f5a284c0751052 0x394068850905e6 0x146420387bd0f42 0x101e120857881cb))) (q (q (w 0x5640b880c302cd 0x234048835d0d46 0x105442f87210b22 0x54424a84010826) (w 0x144c28a88170e8a 0x3941908839016e 0x34403a882908ce 0x2de03a88291696)) (q (w 0x171c1e681290751 0x344233845b08ba 0x1d441484730862 0x49c06880fd016e) (w 0x1d606880751052 0x2de03781110291 0x30e1f283db0aed 0x2f3431383970899)))) (q (q (q (w 0x3961f0898c81a3 0x762094c4810892 0xf360fc81fd04ae 0xcfa284c05103f1) (w 0x13342d145138d32 0x145e2b8885c8a2b 0x6a60fc81a903f5 0xcfa28cc15b02e1)) (q (w 0x1a643498327042a 0x308a351c61b0c46 0xccc4e747218472 0xacc33c45e38bc6) (w 0x1e8618985a28e8b 0x29ea3dec2ed0fb9 0xac0fe47d7804a 0x143c2d147f7804a))) (q (q (w 0x19a41e648078a22 0xf641f08570902f 0x177e2ef83c89053 0x221241cc23b03f9) (w 0x211e0ce82ad032e 0x17f2033c0a900cd 0x15d2429c5e1061a 0x15d613e81fb04c2)) (q (w 0x13c42a784a31159 0x219e35b800c90bf 0x19d2435c38b071e 0x1fe2442c28304fa) (w 0x19bc0ec47f98646 0x22b61c5838f0792 0xb6416d82670ce9 0x166c2f5499b8566))))) (q (q (q (q (w 0x29ee02e81ea939f 0x7e2284c04b0a11 0x1424226804d008e 0x2bee1ea85788a13) (w 0xf22561c03b1585 0x14ba57dc9df15f6 0x45406e452f87aa 0x2d2e08a844c962f)) (q (w 0x72c5de85f709b5 0x72c2fa87529783 0x2f0a3a9c2e305c2 0x153c5da4be78a9e) (w 0xeda5dac5c10946 0x1ed25f6c39100e6 0x1992615c7cf05da 0x13c425f4c2d8d56))) (q (q (w 0x27ee08a89fa985f 0x30ba60dc51b1835 0x1d41a14c2f8946 0x8ce03a82328687) (w 0x23b2230c07508c1 0x1d429a48ed80ea 0xcae03a832a8a6b 0xcb2471c07511c5)) (q (w 0x1d44e9432d80ea 0x5603a801493a7 0x6a148c0750521 0x1d400f401b80ea) (w 0x271603a89c4803f 0x298a255c0750955 0x1d454c4a6380ea 0x2b4603a8ad09533)))) (q (q (q (w 0x219203ac0750e55 0x34c455472b8d22 0x2ed43ba48ab8012 0x63c3b8878b0f02) (w 0x153413e85788ee3 0x17744ed4c318ae2 0x30ce00a876093b7 0x30d6130825d1399)) (q (w 0x121251bc621146d 0x7c3824c3795fa 0x7c37a4c39802a 0x2d561568b549877) (w 0xcb261ec5dd146d 0xa943038a530aae 0x30ca61fc34d0c22 0x1302619c01f0036))) (q (q (w 0x310627f81ad0a62 0x5fa621c06d0771 0x11c1dc427f84fe 0x195c13f8674988b) (w 0x5400f86e684ff 0x2c161ab8b04988f 0xb32624c09b167d 0x6c61d4c4b8b36)) (q (w 0x312c2f74c3b802a 0x313e1c8844c989b 0x181a628c56102f1 0x45c6274c538a6e) (w 0x315628e84b6989f 0x8ca035c06b0295 0x2cfa1a7c353069e 0x1f8c42d4353893e)))))) (q (q (q (q (q (w 0x1ef63de87c28fc7 0x2dca1a9c66906a5 0x6c6234c57891e 0x30e600d8c38988f) (w 0x75a62cc53d0aed 0x27cc4fd8c5b84ba 0x317e2a085fa98bb 0xb320e0c24b0381)) (q (w 0x187c119424b847e 0x8f40d3461f869e 0x200a630c2d1059e 0x13aa631c133025a) (w 0x23f42734b8b9716 0x319e1208a3698cb 0x2c0c3dc4c6984ca 0x200a581c9730bf2))) (q (q (w 0x139a635c11f0246 0x24041a84c6d8aa6 0x44c0a343518466 0x31c61e983b298df) (w 0x262a510c08f1441 0x24a42704c738a72 0x31d630e8ba49253 0x216a510c2991441)) (q (w 0x74426a4c778c1e 0x148c5e44c798a7a 0x31ee0be87289793 0x1a5a63ec11f0ec1) (w 0x29dc5a84697869a 0x15e41ee857298ff 0x84410780cc9903 0x8462af860a841f)))) (q (q (q (w 0x1f224e9ca7f13a5 0x155c29a4a7f891e 0x522641c32d0666 0x14dc2744c8580e2) (w 0x32261c88b82990f 0x1a72645c04909b1 0x323e1718c8d84ba 0x2ea42954c919666)) (q (w 0x2b560be8ad49753 0x2e0a649c3251919 0x2d6264ac397072a 0xe246434c9783a6) (w 0x326605780cc990f 0x69a5b5c1c316d5 0x25042774bef97de 0xafc63682329937))) (q (q (w 0x17241a782eb0b6a 0x327e11e8c22993b 0x10541dc4ca1861a 0x4441cb896c9947) (w 0x329e2478c38994b 0x5ea654c1950985 0x66c4234a139426 0x2f065e08448908f)) (q (w 0x26ba02fc05f1281 0x20c4824cab882a 0x2e265c48aa2995b 0x2452657c61d1109) (w 0x5f45b6491582fa 0xbf417a87aa96db 0x32ce18f8a989963 0x13aa65ac0b10465))))) (q (q (q (q (w 0x31942754cb780c2 0x5400d871498cb 0x154450c4cb9803e 0x13dc40d4cbb8a9e) (w 0x2cf412184c0997b 0x321e0e18c86997f 0x13a2660c1c312a9 0xd3c0bc4cc38386)) (q (w 0x2b9e2788ae6998b 0x284a128c25102cd 0x32e2509c5ad0bae 0x1bc0a54cc7891e) (w 0x7665ff81d880df 0x2fea5ffc0731209 0x31444a94bfb8a76 0xb32628c355024a))) (q (q (w 0x1cc0fd4cc9832e 0x2c413a8c9a9997 0x119c1a54c9b816a 0x25c624789708697) (w 0x2c3a06bc5c901ad 0x240444b0f88ca 0x1ad61b586b48113 0xd4258bc2b5162d)) (q (w 0xdac5dd43518656 0x21ae1b7886a9777 0x147a5e4c50b1791 0xdac64a451f8a16) (w 0x2fee2868bfa992b 0x1dfa64dc26f1935 0xd342f1477f83a2 0x31760038c5c8bc7)))) (q (q (q (w 0x320a456c3911159 0xda457d4c838c22 0x1a8e18686a295f7 0x2c5a56cca5115b1) (w 0x143c4354b178856 0x178e30885e290d7 0x2bea456c36b1159 0x1f45c149f193e2)) (q (w 0x2040a64afb8816 0x16942d882ea9707 0x14fc29c86b4999b 0x333e12085728d6b) (w 0x187e1a789b50c3d 0xeda4dac1c91775 0x2e3257dc3b315f6 0x2fdc2a64b8d8ce2))) (q (q (w 0x33460cd82d09777 0x84624783570421 0x2b22669c09102a1 0x335625184f30ab2) (w 0x14dc17583370bfd 0x42427584e90b6a 0x1724465844b0712 0x4cc37d4cd788f6)) (q (w 0x1e2c2a789aa99b3 0x31f24d5c18f0326 0xac41684c7d8246 0x337617a87d899b7) (w 0x1e3a66fc2f50f9d 0xbd43994ce185ea 0x33962ac860a99c7 0x5e25c9cb930931))))))) (q (q (q (q (q (q (w 0xfb40664ce7815e 0x15e2674c0af02f2 0x13ba675c23f046e 0x31a676caad07d6) (w 0x1ec4a24cef8126 0x128c0d8894c99e3 0x13a4443820299e7 0x21fc2fc83370a6e)) (q (w 0x172423d8cd70b32 0x11fc21489e08407 0x1d5c1bf88a693c3 0x12c435d48a7834a) (w 0x12c622587ef0852 0x2d4266bc2af059d 0x201c3384cf58856 0x75c5a886690856))) (q (q (w 0x9c60f823d061a 0xb8c46e88bd04ba 0x38415682631666 0x229260fc11305ae) (w 0x244c59b8c87990e 0x33e607c876099ef 0x2cdc225833b19e9 0x44c16b80e11692)) (q (w 0x11ec0898cf699eb 0x33ee028844e99ef 0xdc267ec11705c6 0xe141e7801b003e) (w 0xee41bd8c8899ff 0x50458c4c898776 0xf8448c4b1d963a 0x1fbe22788a50fde)))) (q (q (q (w 0x205a48cc38907fd 0x5141dd48178c36 0x340e35283829a03 0x1ba682c3d1076d) (w 0x99443f406f8222 0x1fbe3f788a50896 0x160ce81970009 0x44c59b8cfb19e9)) (q (w 0x33ee1e7837299eb 0x341e1ad895708c1 0xb5c07082ad0009 0x2d5412e8b50800b) (w 0x342615688ea96ab 0xe1c01e80390191 0x13bc10384e49a17 0x310a103c5a50b5a))) (q (q (w 0x10a42254c43882e 0x8aa687c47f1a1b 0xac166422b8012 0x10ac2c54d118456) (w 0x22ac215844a8b17 0x34c11548ab8456 0x34560e288d89a27 0x9741f34d178676)) (q (w 0x27cc4fd858b0ea6 0x13b4423842b022a 0x98c45e823d055a 0x285e08b8a168ea7) (w 0x1b823a9c2ad0ea6 0x344445e46e187ce 0xab44624d11855a 0x346e19088c49a33))))) (q (q (q (q (w 0x250268ec3050e99 0x63c0c984ef07e6 0x16742244d1f8032 0x348e17d87549a43) (w 0x206a692c1131229 0x1c5a693c7250102 0x95c52b4d29922a 0x34b60408ca29a57)) (q (w 0x34be19b84731691 0x216a698c34d0aa9 0xacc5ac4d33871e 0x34d65bb896c96b3) (w 0x252a69bc1cb1295 0x13ba4a5c1cb071e 0x34e62ae81e50746 0x52269dc2f90f89))) (q (q (w 0x26145e04d3d81d6 0x19e24c2c1cb071e 0xcdc5bb4bc18672 0x34fe284862296ef) (w 0x1c8611587210fed 0x2f2c0e589f30455 0x22f43eb82ad142e 0x162c1154d418396)) (q (w 0x269e20989a69a87 0x35164b9859910f1 0x276251eca3d0e45 0x72c60b49d984f2) (w 0x351e0e58b98982f 0x251a6a4c9b3101d 0x27642fd4bdb97b6 0x352e29c8d4693b3)))) (q (q (q (w 0x260a4d3c069134d 0x2f326a6c07d06fe 0x1e44a24d4f80f2 0x354e215844c9aa3) (w 0x15225c9c47b1725 0x21fc6aac5f904ca 0xbcc3ef487f8b32 0x131c25185049aaf)) (q (w 0xde428d8195098a 0x20c4d7857903fa 0x136461849af850a 0x186c2bc86f703e6) (w 0xecc03e807307aa 0x16742158441120a 0x5fa6acc47908f6 0x195a6adc6730ca6))) (q (q (w 0x185c3524d5d8c3a 0x1674624844e9abf 0xf226b0c879071e 0xe2c2584d638812) (w 0x1f8e3f187de8963 0xb8a5adc11516b5 0x22cc4284cc39986 0x143428b4d658a1a)) (q (w 0x98456045178a16 0x359445989c10cee 0xecc01483829583 0x1aa45d24d658772) (w 0x2d6c6a94d679aca 0xdfc1bd8ba50c3a 0x354e1c786370766 0x18b430d842b1695)))))) (q (q (q (q (q (w 0xecc1dc8029010e 0x21e004838f0c6e 0x189a316c5ad09dd 0x134a5a5c0ef01da) (w 0x13626b4c59d0882 0x1ec26b4cd691262 0x4b466c4d6b8826 0x33661c78916825b)) (q (w 0xbaa457c8af0e99 0x27fc4934d6d8266 0x26ee11b89ba93ff 0xeda4eec07b13b9) (w 0xe5c2274d6f805a 0x10ac48e4d718222 0xe3c3b58c04923b 0x2c1e58387fc980b))) (q (q (w 0x113a6b9c3010e99 0x44c5e8896d0bee 0x12c6258844e9aeb 0x28fa6b6c1e71ad9) (w 0x11ec6a24a3f836e 0x1cbc4b4890c9a8b 0x35de20483b8921b 0x17f259ac0851669)) (q (w 0x8ca6bcc5e10672 0x179406b84e511f2 0x153c5688bc30b5a 0x294206bc3470c22) (w 0x145a47cc845033a 0x20526bdc85d0826 0x145e42e85170826 0x35f6287850d09a5)))) (q (q (q (w 0x35fe287850d09a9 0x18724e5c5511395 0x7145ee4d8181de 0x360e24e84c097bb) (w 0x34826c2c3d50a55 0x8ca55fcabf07b6 0x122c1d442a18542 0x275c1714d2188be)) (q (w 0xab407680ef17ba 0x36260e8897c9b0f 0x139c272806503d1 0x16942d5831e9b17) (w 0x363e2d388e29b1b 0x2a760a58a9d0771 0x16e26c8c1090291 0xbaa6c9c1910326))) (q (q (w 0x95c0fe4d9580ca 0x365e0ce808512aa 0x36661f5801b0751 0x366e23e853f0bfd) (w 0x18141f7857f0841 0x4c41b84d9d8c16 0x940a341318272 0x13cc27241398296)) (q (w 0x2ed26cfc5bd0946 0x33226d0c85f00ca 0x350c4554cc9864a 0x12402584d89157) (w 0x1162532ca650296 0x17aa6a1c37306ea 0x26ba61ec5f1187a 0x103c4f14da3882e))))) (q (q (q (q (w 0x369627984c293c7 0x369e2ee85db1791 0x2e2a6d4c4731319 0x2e2e0c9818f0032) (w 0x15be28e856f1ac9 0x131244cc8990905 0x36b628d8dab99fe 0x36be0c9818d0981)) (q (w 0xd2a6d8c2dd1105 0x10c42e5812b1a42 0x122c1e7412b88ce 0x34861ef88b08697) (w 0x170c1fb83fd16f5 0xe4c26d4b7b82f2 0xfdc0bc4db383a6 0x2b5c1d484571b6b))) (q (q (w 0x115e21884c90032 0xcdc22b834b08b5 0x119c18086e7177a 0x6400e80130e5a) (w 0x4c00e8703112a 0x1cb21a5c72d0032 0x99434e44578602 0x1c541c78985130e)) (q (w 0x1b9c5de8cc91a82 0x4c00e878708ae 0xd2c156877b0032 0x115e5e485708697) (w 0x1c124c2c3eb0751 0x741a58d4185e6 0x348c39680190026 0x644526434b8e5a)))) (q (q (q (w 0x286c2624a4d831e 0x13bc28385371437 0xde43ba85c91716 0x241c1978389071e) (w 0xbcc17887370dce 0x64c0c7818d0ace 0x7400987690826 0xd1452682f50032)) (q (w 0x64009801d0e0a 0x6341138b70949b 0x175c27042278326 0xd342e08d238c16) (w 0x1dec3af8d530eea 0x2ec429b8473149a 0x354e28e84130ae2 0x13842cb8ab311ad))) (q (q (w 0x1dec3af85f31aa6 0x15c45d883e5153e 0x1e2a6a9c51d0826 0x1ba428e8d53135a) (w 0x1e1c00c8013003a 0x1d7c29188d69aa7 0x2ec42f58db78ef6 0x1c0c2188d930bae)) (q (w 0x1e1c00c801d0026 0x286e67f8a1a9b73 0x64c0c683d707ca 0x27f45ac82e09b77) (w 0xeec03d80710286 0x131444983790e6e 0x17bc28d85250d3a 0x6346dc8a9f0936)))))))) (q (q (q (q (q (q (q (w 0x17cc3bd875f0326 0x364c5268dbb0bae 0x4c38185c30862 0x1e1c6a98019003a) (w 0x1a8a5acc4131762 0xb8c17282ad056a 0xeec03d80710286 0x131444983790e6e)) (q (w 0x2a7c24d85ef0a36 0x63400c8013003a 0x175c2f9875f0326 0x36e62e184311b26) (w 0x36dc2bc825b0ae1 0x36ec5ac8a771b72 0x1e1c5d88a4d0826 0x7400987030be6))) (q (q (w 0x25025accd530032 0x10fc23980191b6a 0x146c0578daa9b6b 0x5f40bc85eb0042) (w 0x63400c8013003a 0x126c6d5c4730326 0x36b26dbcd930bae 0x1dd46d6c5710ab2)) (q (w 0x109c30589270a6e 0x4ec0898db70b5e 0x64009801d0e6e 0xb5c2098193031a) (w 0xd3421f8d5308e6 0x1e1c5268b591762 0xff429b8a1a884f 0x6346da817909de)))) (q (q (q (w 0x11cc2098193031e 0x63429b8dac9437 0x356463a4dad8326 0x113403e80730856) (w 0x36b427783890772 0x13d43738a1b0212 0x109c09e834b0eea 0x63c00c8013003a)) (q (w 0x104c3bd875f0326 0xd342b38d53044e 0x36aa0c9cb591762 0x4f449b813b0b32) (w 0x1c1c1a5838f0936 0x4c00e81930b82 0x1e1c16b84130032 0xd34526843f1aa6))) (q (q (w 0x115a0c9cbb116b2 0x14e44e683390676 0x64009801d0e0e 0x89e3c587870ebe) (w 0x89c2e385e71b25 0x11ec23e87030862 0x740c9878b08ee 0x104c11780190026)) (q (w 0xefa0c9cbb1149a 0xcec28f42278672 0x8be2fd85710672 0x3bc0d288fb0ead) (w 0x64e0c98764884f 0x1db222bc2f10a09 0xd1417541938326 0x1d4228fc5cb026e))))) (q (q (q (q (w 0x4c382896505e2 0x187a3afc01d0032 0x13bc383477b826e 0xb9429b85390386) (w 0x42409b870515ea 0xdd41b9837708c6 0x119c5a248fb8326 0x11942e18a069437)) (q (w 0x2252503c37506e6 0x2ec465c4895887e 0x11cc0c983cb16e6 0x2d66233845a949b) (w 0x64c1b98895149a 0x7b456a8286912b 0x12fc33885050cfe 0x15c4470851b0476))) (q (q (w 0x1c542098b65045e 0xd9c37283770ace 0x14e40c983cb06e2 0xce423e84770e0e) (w 0x172c38285f50676 0x16fc2e388950e6e 0x8be0c983cb16e6 0x1bd2376c1930dd9)) (q (w 0x171c383822f1342 0xcbc47389d6845f 0xa1c6a581cb010a 0x19d4338867f15aa) (w 0x104c5b285710476 0x2f242f548958a72 0x17d423b847d11cf 0x104c1b384950dea)))) (q (q (q (w 0x17d619d83390e2a 0x4dc526cad308c5 0xdcc20985f50e0a 0x1c54117819306ea) (w 0x8be0c983cb16e6 0x23ea2fac4650879 0x11cc29c87070b8e 0x2b4e11785fd0bf6)) (q (w 0x1c1c0e582f90dcd 0x23ec38285c705be 0x166c117847305da 0x2efc3824d5395a6) (w 0x13bc2dc81c30572 0x17fc38385370b8e 0x2b4c2eb8d531172 0x8bc1ba837306ee))) (q (q (w 0x225438a42b98326 0x1b942338b730e6e 0x165c63c83bf06ce 0x166c170810908b6) (w 0xdcc2e587050bf6 0xf2c29c88b908e6 0x8bc2e387070326 0x23641738704912b)) (q (w 0x14dc2dc84ef0386 0x17fc3b085d70e0e 0x11cc15c85fd1172 0x22541ba837306ee) (w 0x225447d8193045e 0x281c37d422f845e 0x1bea15cc193045e 0xc9a173c22f091a)))))) (q (q (q (q (q (w 0x1a544ed85ef0a4a 0x11b42ed8a9f030e 0xe0c46b86a50d5a 0x30c437186d88b73) (w 0x16e41e08523090e 0x13241ef8149005a 0x14141978909010a 0xb1417c84950dce)) (q (w 0x10fc1b386e50ace 0x1c1437a81090572 0x1c542098463026e 0x64c1ba837305ce) (w 0xae611786fb0b86 0x23c42dccc1b0be1 0x9741568b530d3a 0x1d84156889105c6))) (q (q (w 0x1bd438288e30572 0x1b941bb8567026e 0xb9c231810906e2 0x170c0c9837506e6) (w 0x286c253822f0df6 0xdcc17384590796 0x1bec2e1819306ea 0x64c1e58b73045e)) (q (w 0x14dc1a68d228573 0x14745b984130ae2 0x1bec17385c30dea 0x1ba40c983cb045e) (w 0x64c1e58cb90572 0xae60508166845f 0x312a173c19d1015 0x17fe46a83250346)))) (q (q (q (w 0x2a8c2e981070879 0xdd417f837306ee 0xbbc2de819306e2 0xbbc577870685df) (w 0x1cdc0428b730826 0x1d641ba83710202 0x1bb40c983cb045e 0xdb2080c2ff0dce)) (q (w 0xb9c3b042ef88d2 0x147418186e70202 0xbbc48387368203 0x238c2798707071e) (w 0xddc2b3810111c2 0x1d645b9837506e2 0xc0c37386ed045e 0x40637a81930796))) (q (q (w 0x21406782a30dcd 0x5d4084814900d2 0x1bec2398021069a 0x3ac604849515aa) (w 0x104c21e815f02ca 0x159c5b9842108d6 0x8bc3ac837506e2 0x1bb408081930796)) (q (w 0x11d424a41658e6e 0x2dcc36cc41305df 0x64c1e5822f0eb2 0x29dc0fb48958dda) (w 0xc3c3738bc904fa 0x21ac38385a309ea 0x6546b2838f0882 0x2e9447184c50d52))))) (q (q (q (q (w 0x238428d852308f2 0x13842f785eb092a 0xd9c37283770ace 0x8bc3ac86f506e2) (w 0x104c44a81930796 0x64c1e58b730dda 0x23845fc84c49173 0xddc2f8851b0a3a)) (q (w 0x1bd445c859b06e2 0x1b9a46bc1930796 0xc040bf88e1135e 0x19c445886551566) (w 0xc942b8857904b6 0x125423c88d70bd2 0x1b942b384130936 0x59409e86ed06ce))) (q (q (w 0x22e42ee8597112a 0x8bc3ac81010dea 0xf2c5b981930796 0x96c61e41018326) (w 0x17a42b885790d12 0x13140d9835082cb 0x14746d388e104aa 0x11e40b285f10a36)) (q (w 0x1d845b98413092a 0xd9c37283770202 0x176437d86ed06e2 0x8bc3ac86f51172) (w 0x1132080c1930796 0x140c0a6422f8b32 0x3b430d45038296 0x27ec5998a488ddb)))) (q (q (q (w 0x10f244ac2d701c2 0x232446247858f0a 0x3b40ce8cda9173 0x1ec0388c049193) (w 0x23861c586b691af 0x216a47dc39f1395 0x252c40f49e793ce 0x9342b24a0790b6)) (q (w 0x1f122b2c2250486 0x21d250dc87505fa 0x2f740fc4ad385ea 0xb4419180ed01de) (w 0xab40428c4d16a6 0x1f7c404886910ee 0x1ea40ca881f15a6 0xfc40634ad38e9a))) (q (q (w 0xc145694bbf819e 0x2b4e43a830310ea 0x2aa25fcc4310be9 0xfc2fa4aa9825e) (w 0x286a2fac4310082 0xe843654a1b95a6 0x10ec07c86fb1432 0x1f1401f82630fbe)) (q (w 0x10ee083819501d6 0x10f4020812102a1 0x1b2e21d843108ce 0x163c22d83f900e9) (w 0x9e443884010712 0x7f44c183bb076e 0xde43c281950f52 0x10f40208121097a))))))) (q (q (q (q (q (q (w 0x10ec40f843108ce 0x48636580691082 0x48404a8a750e51 0x10c4233843d06f2) (w 0x1a4420843b103e 0xfe422c40958d96 0x21c2090c5c709ca 0x10455446cb919a)) (q (w 0x29d621d8431087a 0x2b4e2b38a590b1d 0x30161fa83f908b5 0x29f61d98a7d0929) (w 0x21c45698c0500e9 0x2abc53e84010826 0xde404a874d103e 0x10f453a8785097a))) (q (q (w 0x1d6420843b0862 0x1d24f6c08513d9 0x121c24a4a758872 0xf9c45886df0812) (w 0x7e45fa82570472 0x15ec48c46df810a 0x1ca41dc80af0b0e 0x5140be84931452)) (q (w 0x2aac24d458788e6 0xf5c40488690b0e 0x2bc23081788b0f 0x161c56687290916) (w 0x6bc3e282d1054a 0x28641eb86df0f52 0x17c42ed85dd0642 0x93443b85eb139e)))) (q (q (q (w 0x2024434878b0a36 0x210440f843f032a 0x33a22c3c0950e9a 0x11841548a190416) (w 0x1b7e3c5817d0e52 0x2466038804d0295 0x98c53ec0ed1b01 0x1be43378919167e)) (q (w 0x134c130854b0e02 0x135c231838909b2 0x1f1436f849708e6 0x20240f681af035a) (w 0x1b7e2b38431032a 0x22fc1a7835d0ac9 0x7e40e181cb0fbe 0x216c36f87a9010a))) (q (q (w 0x30bc2d385b5093a 0x6543c58587097e 0x1d344208a75103e 0x341c0bc4565812a) (w 0x286423180af07d6 0x125439484731b1e 0x1594438841315aa 0x207c218878b14ea)) (q (w 0x159642080950e9a 0x1f142e38bbd10b5 0x6b40d982970f52 0xcdc23089f9068a) (w 0x122c057817902e6 0x1e2c0be87291432 0x210404a874d0862 0x21c225cc5650972))))) (q (q (q (q (w 0x27b43d484ff11ee 0x171c2e5885b0fbe 0x2543a6881f032a 0x161e25c85651082) (w 0x52c01680d30b11 0x2144b2875b076e 0x13fc23187a90712 0x125c204887108e6)) (q (w 0x654404849b11ee 0x1d3440f84a70862 0x12e42b28841012a 0x21454e45898b0e) (w 0x1ea420984730dbf 0x13c427a88710d96 0x1b2c2c4885a8d97 0x10c42b284b90b0e))) (q (q (w 0x210404a874d103e 0x1f145e387a88973 0x4dc0db81b10fbe 0x159625c81091552) (w 0x1f8c3e28d0909d5 0x115408481af09ea 0x128c03a84b908a6 0x2a8a03ac56510b6)) (q (w 0x6dc1844565996e 0x1d409b85cd1552 0x1d650d80950972 0x1ca204acbbf0029) (w 0x1d3225cc915018e 0x161e21f831b0062 0x22bc3a684671429 0x10fc0df82c50062)))) (q (q (q (w 0x162603a87a90862 0x1b2e01f8041136d 0x295c3f1c17d1245 0x2fd46cb851d0646) (w 0x21dc434880b189a 0x8d4365874d103e 0x1042c387c50376 0x1ea442781950b12)) (q (w 0x1d32020c84100ea 0x279c427423581fa 0x162603a8a048b0f 0x1624218843b0879) (w 0xeac5498a9c8877 0xbc402043ad875a 0x1b2e35e84968b13 0xeac0a582db09b1))) (q (q (w 0x11bc24d85a30762 0x3c35d86cb092e 0x34ea1d5c6850c3a 0x42c0a3846f81da) (w 0x161c4b5837f0756 0x21a4264849f14ca 0x1d3421f81951012 0x10ec420881f08ce)) (q (w 0x1f7c03a8041109e 0xab469d43ab8b12 0x1b2c5b1458785c6 0x1b2e201849a8d0b) (w 0x248e34288af8d76 0x3c49188f70a59 0x161c08589d705b2 0x7b4404886918b6)))))) (q (q (q (q (q (w 0x24f22c3c6f10cda 0xec424d466d80e2 0x11bc5a843b1896a 0x167c24f82e304ba) (w 0x4e40a3814b0762 0x11be33681ed1012 0x6540a082d11a75 0x33c01d81c09247)) (q (w 0x7fc553857f0383 0x2e8c1b286c50416 0x2fc27c82a50e52 0x18cc5b2809d10e2) (w 0x275c12f826504b2 0x23c44a283210d3a 0x248c4b58d3b058a 0x21a424e849f10b6))) (q (q (w 0x11bc16c83371012 0x2760ca884f103e 0xdfc31183ab0b0d 0x27425984b512d6) (w 0x654404846f0216 0x1f7c3368841087e 0x119c3a6881f0b12 0x1d442780410876)) (q (w 0x14b44cd8684813b 0x1aec053828b0a8e 0x18d420184150826 0x29e37c86ef0d02) (w 0xeb405383b10771 0x65443484b3096a 0x21040f68431087e 0x216c2e3800f13ae)))) (q (q (q (w 0x19b404e89fd0756 0x1d3440f85890fbe 0x213c020843b08ce 0x34ea053c80900ea) (w 0x70205fc14104c6 0x1054394820b05f2 0xe2405f83b90802 0x21c427c82a509d6)) (q (w 0x2d4412b826116ca 0x167c24e82df0386 0x21040f68195014e 0x27f41d5885b0b8e) (w 0x16243ef866d013a 0x10ec233874d103e 0x29e40480750082 0xef41e08487092d))) (q (q (w 0x20244eb86d7014e 0x119c3a68841087e 0x29e2c487df0876 0x29c03d89451a75) (w 0x10ec40f84670e9a 0x167c1d840a78082 0x27405382e10296 0x207c233874d032a)) (q (w 0x1d4427843b1082 0x21da03ac5890fbe 0x65469d88f1064a 0x1f7c0208075013b) (w 0x27464640758b12 0x23c409f82e105c6 0x1d469d8263055a 0x119c3a6819510d2))))) (q (q (q (q (w 0x16243ef80410876 0x5a425c88408083 0x1ea40dd824302ce 0x38c0b340758212) (w 0xa4413b409d81be 0x24540f1855d0e52 0x5a44208a190466 0xd3c084816702b6)) (q (w 0x6ac03a40a78f16 0x9541198075836a 0x188c0b3867902b6 0x1e2c011803b007e) (w 0xabc158880910d2 0x12c03482d3064a 0x21dc16885a1089a 0x1f140848149032a))) (q (q (w 0x1d205fc12d1062 0x216a03ac03b006e 0x1ea2053c0a70eb6 0x19d430e80a705e2) (w 0xc8c03a823304aa 0x59c0ad8c4d064a 0x3b4077812d0076 0x21a43c580bf01d6)) (q (w 0x1f1443b81951012 0x21dc0ca8c4c8077 0xec03ac3210f8a 0x31ea01dc04105da) (w 0x11cc1f684970192 0x56c11980b502f2 0xfc0b388411432 0x1e2c1a781b9006e)))) (q (q (q (w 0x25d424b40379586 0x10444a28bcd007f 0x1ca403f891502fa 0x27e41b286150d1a) (w 0x21a44208a1907ae 0xdc12185cd1012 0xbc43d48ac300ea 0xbb416b88310f8a)) (q (w 0xde0208a1b0076 0x2ccc1718c9311e1 0x21a417c87c5055a 0x20c40898877032a) (w 0xee01b87df0082 0x3bc03ac32317b9 0x98c4788cc901da 0x21a43e282ad05c6))) (q (q (w 0x44c43b81951012 0x15ec27440a78f52 0xc841c481c31452 0x273c2f8822f05c6) (w 0x2964617851b0bd6 0x245442040b58ace 0x286206fc7a9017f 0x6ae06380cf07e2)) (q (w 0x14c065841f1431 0x1ca40d581bd1256 0x14e09e81bd01be 0xcbc2008cbb0b1d) (w 0x37e2788379097a 0x20c408980b510ed 0x6cc06f80bf09e2 0x2fd442d827900a6))))))))) (q (q (q (q (q (q (q (q (w 0x44c0ca881f1296 0x14e41880a70f52 0x6cc30a83311451 0x14c5fa82790b9a) (w 0xec0ca87a9014e 0x10441880370fbe 0x2da442740a79436 0x21dc0ca881f014e)) (q (w 0x1f7c01d805310e2 0xb8201bc041006e 0xdc6b9403b991e 0xee45b581f880a7) (w 0x2efc39484150106 0x56437d8a190166 0x6e4121824902ce 0x65417d881f1586))) (q (q (w 0x30bc69940a78f52 0x32ac20a83790772 0x23440f87291362 0x21f40ac81fd0df6) (w 0xb140df81b9049a 0x2ce03487a9032a 0x29c05982fb0f89 0x14c01b874d1082)) (q (w 0x1a72053c0411062 0x8ac4f989fb038a 0xab41668cc9142e 0xbcc3e287df04c6) (w 0x21a4053802305f6 0x1ea401b874d032a 0x104418887700a6 0x29e01b82348083)))) (q (q (q (w 0xab44788cc90075 0x6544348d570212 0x14c3d480370e9a 0xbec3a6405390ee) (w 0x10401b80530f8a 0xf441c14037814e 0x14e2518da48083 0xb4a053c6130c11)) (q (w 0x367a059c239046e 0x2d62518b6f05d2 0x1ec205fc3ed1865 0xe7c55040df9296) (w 0x4d40978d428357 0x233c61841b593d6 0x6f66b584948377 0xcb41b2827916c9))) (q (q (w 0x1ec44a587b90ab6 0x11cc1a686070a6e 0x1e343078755037a 0x1ecc18287310606) (w 0x5ea0dec7c11962 0xd920dfc5bb1346 0x6f43da41c1865a 0x7fe1598bdc837b)) (q (w 0x13dc2518c8314a5 0x90e3aa8b6715a2 0x1efc12180df0f71 0x1cc465887b3037a) (w 0x1f04181878d060a 0x6f624685e281bf 0x1f042dd80df0eaa 0x37c3078b568487))))) (q (q (q (q (w 0x137422c42498f82 0x16ec30285af0baa 0x9241358465091a 0x1f0406f82430c1e) (w 0x58c0bb424386b6 0x181c1b2832d04ea 0x183c3aa834d091a 0x37e12187c101be)) (q (w 0x33da121ccf70f71 0x1ee406f87c50ba2 0xc143988cb11296 0x9263e083030f1a) (w 0x9245908c090f7d 0x32c43d8894b0f72 0x37c3e283030f1a 0x9263e083050e62))) (q (q (w 0x9ae19c833b146d 0x9d630984fd0ba9 0x5bc09780330ec1 0x10c422f8459026a) (w 0x32c40e589bf0712 0x1e3412487b30b7e 0x2c820b7c7c10606 0xba63e0828b8c26)) (q (w 0xaa4174816f0f71 0x125420084150e1e 0x13843df416f8f62 0x1f143e185d902de) (w 0x2c0c3df416f81be 0x17640b787b704ea 0x16fc06f87c50f86 0x5be3e082490f66)))) (q (q (q (w 0x17ac3df891f1641 0xba63e184a709c2 0xba43db838500a5 0x17643aa81b50bea) (w 0x5bc23985bf0f86 0x1f143e082490f66 0xe2459242e981be 0x72c2df849f09b2)) (q (w 0x5bc23982e90f72 0xc0c3c682490f66 0x239a1a7c7c11962 0x1fcc2fd83390676) (w 0xd3c3db82750f7e 0x5bc23b847d05d2 0x32c412487b30b7e 0x37c3e285d90f5a))) (q (q (w 0x15e20b7c7c10f86 0x104c2b842498506 0xba618187c084eb 0xcb419985530a69) (w 0x174c4a58242869f 0x11a43d987311962 0x5bc06f87c508ca 0x37e174878d0f82)) (q (w 0x1ec20b7c2930659 0x19410040df81be 0xa32032c4e509ce 0x37c3da4201863a) (w 0x90e2e388fa81bf 0x26b2149c17d0299 0x6ac61942e98a36 0xc220d5c5c70862)))))) (q (q (q (q (q (w 0xc7623385cd026e 0x1e344838389149a 0x119c39885c70862 0x6ac3da87b10826) (w 0x12342b143ab8f7e 0x13ac27281db07f2 0x13d425185c708a2 0x118c1cf8c32875b)) (q (w 0xeb409784310b8e 0x6ac5d18cf30ec2 0x6ae1d584f50946 0x6ac27882431865) (w 0xeae67f84be8357 0x29221d6c12f0ec1 0x72c17187d7056a 0x42409881490f56))) (q (q (w 0xe4c22d87550f5a 0x2141bc83b70712 0x4dc2e584628263 0x1ec038861c8763) (w 0x31f40ac81728823 0x314048808d0ec2 0x10c45c0408d817e 0x217c6d08940818b)) (q (w 0x11460498bbe8877 0xc741e582a3013e 0x11642318135025e 0x108454b84250862) (w 0xc762e380bf0eaa 0xb8c170866918b5 0x271c01c809888bf 0x81c5df84ef087a)))) (q (q (q (w 0x16b42d7815f02c2 0x250c6ce81770522 0xfc43e285c1069a 0x10942358c0907de) (w 0x1ecc3da8421152e 0x173405f8755063a 0x5ca0afc7b10f7e 0x81e04f816118fa)) (q (w 0x81c18ec291018d 0x30243e285c11286 0xfbc3da87b10eaa 0x1084212808d07e2) (w 0x2363df80bf02be 0x2343d985c70189 0x2360af80bf152e 0x3143878a670e61))) (q (q (w 0x2fc20083eb083e 0x30cc04685c70f6a 0x1f142e085e2818b 0x3143d9849508f6) (w 0x23405f84010eaa 0x107c619408d8f6a 0x126c0be870f018b 0x49c5ac415f8802)) (q (w 0x1cc4062842307d6 0x3163da80bf02be 0x1eac0afc24104d5 0x172c4608a2d174e) (w 0x10c444084590f8a 0x10043dd8421152e 0x1ee406287bf017e 0x2e9a103c7c3011a))))) (q (q (q (q (w 0x57e4608a2d02be 0xc240b084510795 0xa440bb812f026a 0x170c4a1834d08c6) (w 0xec43d5815f0f8a 0xfbc1f8843108ce 0x81c2128421152e 0x1d543dd80c50f7e)) (q (w 0x1f0c2e680bf0802 0xc72062c08d0f72 0x5f409d870f00aa 0x17ba0afc755027a) (w 0xb8c4f9859b0d46 0x8c32481cb05ca 0x18dc0af873118fa 0x1ed43d987ad0f56))) (q (q (w 0x115c476415f8212 0x175c1e584e10f6e 0x57c4a981330b5a 0x5dc071815b02c2) (w 0xfbc1f8834d02f2 0x1d543da8c330936 0x3142e680bf0802 0x1ee43e185670be6)) (q (w 0x2ad4619408d811a 0x2343df834d0c22 0x1f1446987b4811b 0x100406287b3011a) (w 0x1194592408d81be 0x3161f580bf8b7e 0x2aea071c6a91ac9 0x122c619415f8136)))) (q (q (q (w 0xc76093845b040f 0x17f2121c4f10485 0xf841d943f19aaa 0x109623e84030bf2) (w 0xecc1dd804b0739 0x11f4201849488a3 0x17ac634898c88af 0x176443d88c1061a)) (q (w 0x11be1d28b1e88d3 0x265225ac3a11865 0x3d43b040ff81fe 0xe241db80ff06f2) (w 0x10c4103831d151e 0x19ec3d8806908ce 0x37a07ac467024e 0x11cc4d040df8b9a))) (q (q (w 0x12e60828cf8863b 0xeb225ec13508dd 0x8f425b43ad826a 0x116c25a83a8896f) (w 0x13fc2c783ad180a 0x96460344dd854e 0x2d945d3852308ee 0x13743df87f31342)) (q (w 0x23044d6851b0482 0x115c3c6870f0f86 0x1ee43d88131155e 0x1eec3d681ab070a) (w 0x37c3e080f50e62 0x4c63da808d06f2 0xe401e82a9019d 0xde455783870e1e))))))) (q (q (q (q (q (q (w 0x1edc2ec84e10f7e 0x23409887b10f86 0x81c07a87310f6a 0x17ea067c431087a) (w 0x214c19e41318efa 0x17642fe898d04ca 0x116a0d5c6b70d3e 0x12e41038135096a)) (q (w 0xa8c64c40cf819e 0x2abc387808d1866 0xcbc3c683bb00d2 0x1ec407a87310f6a) (w 0x2bc04680c8896b 0x20438780691866 0x12e607a87310f62 0xeb4057816102e5))) (q (q (w 0x1ec4040870f013e 0x12e461980f50e62 0x284677876082c3 0x5e40ac84611442) (w 0xa8c61980af02e6 0x5240be81090e1e 0x1cc43aa8161029a 0x19d20b0c7b501ea)) (q (w 0x5e44eb83371622 0x2bc01782370efe 0x30cc0e589ed178a 0x118c3d585c70f72) (w 0xe2438781090762 0x2144848b6d0292 0x1eb425a81610f1a 0x3d439884310f76)))) (q (q (q (w 0x1a320b0c7b50f62 0x56c54c84610142 0x2bc22a817302f2 0x27c03480c888ab) (w 0x32608483ad0292 0x27c01982950541 0x56c1d08761052b 0x3240b9846302b2)) (q (w 0x10c43aa80af08aa 0x30cc06780f50e62 0x1c3c20987bf0802 0x1ec43da8161082a) (w 0x27c5df8c328193 0x5861d680930546 0xc22150c17d1115 0xec4150870f02c2))) (q (q (w 0x1cc4218810908a6 0x11943da87b101ea 0x2bc6194161819e 0x234065445382f2) (w 0x284199816702da 0x114c1a084610522 0x1ec4150870f0eaa 0x1cc43da80eb02c2)) (q (w 0x140a0b6c0c901ea 0x105455783b9009e 0x100c19b8a88896b 0x3cc1dc863b08a6) (w 0x1eec3d68001009e 0x30ca25cc0d30282 0xe243df846308aa 0x12e428183b71306))))) (q (q (q (q (w 0x4fc4b584b50e1e 0x3240b0816d0282 0x1cc421887550f5a 0x33c3da87b101ea) (w 0x85c30540c9840e 0x184453040cf869a 0x5b609a871282c3 0x1bb2103c4110d75)) (q (w 0xf6455f445581de 0x3bc013826287b3 0xd0428c44b5928a 0x2ae402044b98522) (w 0xbc11f84af1b0a 0x140e2648ac089bb 0xfc4429826517ed 0x176423f8af110f6))) (q (q (w 0x25041f98a948a33 0x130c4a6837087e7 0x151e08086fc8a5b 0x1e02296c52d036e) (w 0x17246b6455d8326 0x15fe2ac801a8af7 0x40e07b81030a8d 0x79c2e483a30fd9)) (q (w 0x16261868c668b0f 0x9742cc85eb0bde 0x44c5a489470896 0x12c02489488b1f) (w 0xcfc18a8b168ba3 0x126c33581450d36 0x9743b583af18b6 0x162c23d89f313f6)))) (q (q (q (w 0x2d627980b4862b 0x16a22eac5a1189d 0x22522fac9bf1262 0x31bc172813900a2) (w 0xb8a319c11317a2 0x182a31ac2e118b6 0x19ee2eb85971636 0x188c4d6837d18e1)) (q (w 0xdf62a289810cf2 0xacc4ed84cd05bd 0x27fc23f837d0886 0x384286887b13f6) (w 0x110e31b838f05ae 0x162c43c842906f9 0x18dc22183390bee 0xb5c070850d071e))) (q (q (w 0x14ac1bf83b286fb 0x143435b83e907ba 0x26b41e98b7486ff 0xf74622861c8887) (w 0x10a421588b106fe 0x1bcc4c6844f0892 0x19e41f3867515f2 0x1a06132898c86ff)) (q (w 0x56c0bb468590f6 0x64e0c987708d47 0x34c236bc9ab0ab9 0x132405a46ed8c22) (w 0x1bf627889ca816b 0x2dea06bc5c501ad 0x4140214713891e 0x4861cf81208087)))))) (q (q (q (q (q (w 0x3120dac5c70369 0x142c2c440c587da 0x162628686e087db 0x235a370c0ed19b5) (w 0x2cc42584761810a 0x6ae52d81aa8963 0x368a0b2ca2502c9 0x542a3477183da)) (q (w 0x201c43385a28f03 0xf2423f83f08f83 0x23c22efc5df0e02 0x1fb61928c01047e) (w 0x17ba3f9cbc91359 0x24ac16a48078bb6 0x18c40fb41038206 0xc3c18682e08c63))) (q (q (w 0x6c1d186fc861f 0xf7c07246fd8b7a 0xf741ed898c81cb 0xafc620823287b7) (w 0x148c52042bf8b6a 0x17bc2f5830f0482 0x97413284da87bb 0xee402083b690cf)) (q (w 0x222e0e583069103 0x1c9a467c3030f4d 0x134445248d782fa 0x250403188c691cf) (w 0x23f41fa8c9b04e6 0x23ee4a08aa284e7 0x247e306854f037d 0x302491c19b0c4d)))) (q (q (q (w 0x11c2e840a5814a 0x3063088a2a808f 0x17460a38d4f0299 0x125c23a89df0935) (w 0x24c623d84689257 0xca49ec47b0d09 0x2bc1d686a30522 0x12341a68c3308a6)) (q (w 0x1d540be808d0e1e 0x3243e280f50e62 0xeb61a68160811b 0x1f142e187550bc5) (w 0x123447b87bf0192 0x23604680c90f8a 0x1adc37f85f50da1 0x23604687b088a7))) (q (q (w 0x1efa4a1c0f3016d 0x25163df85791ad6 0x254a4a4c59d1ad1 0x2d6c2f587ab0bae) (w 0xee41d9802907aa 0x1bdc37c86770812 0x11e423987ad0f76 0x25d623d87c508ea)) (q (w 0x33340bc8c4114f5 0x4241aa89531202 0x1bbc6c285ea9337 0xa44cd87ab16b6) (w 0x1eb43aa83b90766 0x1f1423987b9071e 0x266e3db87bf08f6 0x266c20484530bd5))))) (q (q (q (q (w 0x13642cb849d08a7 0x152c12a821504c2 0x1eec29b89750bea 0x11e423d838f0f5a) (w 0x1f0a4cdc7b908ea 0x11ec3d687bb08a6 0xe3c264847508f2 0x12742cb821504aa)) (q (w 0x266c3c44453893e 0x249c26484530f86 0xbac15f878c88a7 0x22cc0e181c70f6e) (w 0x954229853709b6 0x17141c787bf0eaa 0x181215fc47b0f8a 0x136c0e18ccd0c22))) (q (q (w 0x249c08484730a6e 0x24dc3d585c506aa 0x11ec3e28731071e 0x152c5e98ccc85d7) (w 0xafc175897512a6 0x249c3d5810906aa 0xe3c3e187bf126e 0x1f1423c84730e62)) (q (w 0x10446bb42bf88f6 0x252437b86f90cee 0x11ec23c8475057e 0x1dac1c787ad0f76) (w 0x11a42a542bf8e62 0x102413086b70dfe 0x10a45a184d307b2 0x21e42278adf0b3a)))) (q (q (q (w 0x1cc43d687bb057e 0xee215fc7c3071e 0x1be433b84111a0a 0x1ed2175c54b0dee) (w 0x15d44b14453811a 0x21420982491167 0x1ed43d887c30a3a 0x25143da49498e62)) (q (w 0x25163e1851d0ace 0x22143d58b5b05c5 0x67c0f785dd05e6 0x1eec40584e1139e) (w 0x1ecc4a2851d0f5a 0x3d63e1894901ea 0x1eca4a2c4530f65 0x167460749498192))) (q (q (w 0xdec36383ba92eb 0x266e1c58a6e8d8f 0x10a435d84030f69 0x268e3d687bb0892) (w 0x1eec4d18ba50f69 0xdec04283b90f5a 0x250c30e49a3922e 0x1d9c4ee89a30c76)) (q (w 0x253c17049438f5a 0xd601a84de929f 0x2dfa4d1c59f1411 0x26c60bd89ab8a6e) (w 0x12862508d2f123d 0x125a4dbc4791515 0xfb42f749bf88f6 0x21ec4e3c5d9135a)))))))) (q (q (q (q (q (q (q (w 0x1f0c4e5c47b127a 0x257a4f5c7c513cf 0x27ac3da495f8142 0x16224a4c7c51292) (w 0x27ae22b88c110a6 0x13bc0f187550381 0xbcc39889430712 0x271430185ad0f62)) (q (w 0x3d43df854f0c22 0x1e344a485c90eaa 0x35a4a1c7b305e2 0x241c3da49ff89e2) (w 0x1efc178878d0712 0x1ec43aa894913fe 0x25242ac8c32940b 0x286e5358bbe9433))) (q (q (w 0x13141bc89830f69 0x65413c8c331436 0x79c0fc83070132 0x172450c84ef0386) (w 0x1dc438780850946 0x27fc39887bf0f62 0x1edc06f87551292 0x37e178878d1286)) (q (w 0x188428d85dd0bd5 0x9f4141865f098a 0x7e418381a9032a 0x1eec2ac84ef0386) (w 0x2143e187bf0946 0x30cc3db83850046 0x1cc43d885c901be 0x1edc3aa894913fe)))) (q (q (q (w 0x2814178878d1286 0xbcc4a187b70e62 0x37e4a4835508a6 0x46207dc0fb19a5) (w 0x21e4325804d0856 0x102424983c915be 0x114e2e287c68233 0x1eca2e4c9f70929)) (q (w 0xbcc15f464b811a 0x192c387c0df0f72 0xafa325c49b0826 0x104c2148119027a) (w 0x125443c888307b2 0x1ee416b87ad0f76 0x2343d9864b01be 0x13845a08d668233))) (q (q (w 0x1c3c3e285c50cf6 0x464239849308f6 0x2343d987eb0f86 0x1ee41a287ad0f76) (w 0x1ed43d8864b01be 0x466542898c81bf 0x92215fc1cb0eed 0xe3c2a642498a4a)) (q (w 0x1adc35486ff1aca 0x125423c8475174a 0x1eec2bc857104b6 0x357a325c4130f5a) (w 0x3594023807d0b16 0x1c3e1c5899b08f2 0x7145b2826505c9 0x111c4ed8bc904fa))))) (q (q (q (q (w 0x1aa46b2844110d6 0x1c3c5d88475174a 0x1eac3d687bb0c96 0x192e20980df0f1a) (w 0x17ac0b2c1650be1 0x192e209864b0a46 0x1fac387c537130d 0xd3421d86070f72)) (q (w 0x37c3d584730dda 0x1faa3e3c6110f66 0x10ea3f5c38910be 0x28243dc886b8dda) (w 0x1f1c3f584490b3a 0x1e343d5864b0f7e 0x2343d987c501be 0x298a046c7b10f6e))) (q (q (w 0x192e2358bb901d6 0x3d43df86ed1865 0x1f143c687b5011a 0x3d61248afc811b) (w 0x23406489310f65 0x2363e187b50f76 0x2f223c6c0bb050d 0x36c456f47b788ee)) (q (w 0x3244f387b28f73 0xc0404640c98f6a 0x113c1c587b08f67 0x11e43d987310226) (w 0x1f1e3da80df0f56 0x1eac39887bb0b1d 0x5923f5c7c301be 0x2234171825d1b4e)))) (q (q (q (w 0x1eb43dd83dd0b36 0x1eac39881130f8e 0x1fac23a87c301be 0x11c04541658f6a) (w 0x277c0a581390c5e 0x2b540b284130926 0x1eb43dd87eb08ea 0x1cc4089808d03da)) (q (w 0x59606f87ab0f6a 0x189c04583150ecd 0x52c02381390c5e 0x10243d843158226) (w 0x1eb43dd83150792 0x2bdc3e3808d03da 0x37c3d587b50e62 0xc5420a87b0862b))) (q (q (w 0x124c2c743158f6a 0x1ed439887bb062a 0x37e3e180df0f56 0x37c24a8473187d) (w 0x3243e2808d0eaa 0x1ecc0b287bf0f6a 0x43c642408d928a 0x37e0898bda8193)) (q (w 0x18c20b2c3f71589 0xbec0464315838a 0x18be195808c8b1f 0x2b8a318c3ef11d1) (w 0x285a398c4a309e2 0x246c45845d58baa 0xa7423086a28eab 0x31cc4b9429d8522)))))) (q (q (q (q (q (w 0x7fe15a81fe8d47 0x295a3b3c2fd0119 0x3e42a347ab80fe 0x1b723d8c1050f5b) (w 0x1b7648a81fd1992 0x8ec68b87770f55 0x2f5c68c81f90a16 0x1eae0e5819d17fa)) (q (w 0x1ece5ec86091019 0x1ed617a87cb0c26 0x204427e81cb0f65 0x1f2c30988130f56) (w 0x1e543b3881905ea 0xd3e1af834e8f67 0x1ed62e68cbd0f69 0x1eee3048baf1019))) (q (q (w 0xb741b282a91a51 0x129c1a787bb066e 0x173465e87650c26 0x15f62be8cbe8f7f) (w 0x15f41b283370f75 0x2bac2518553065a 0x32f43da87bf1022 0x184c16285cd0f66)) (q (w 0x206417a87cb0eca 0x32e22a9c7950ece 0x164c2988343156a 0x1d9430989c50b1a) (w 0xcb23d9c4fd0b76 0x16d418f47b58eca 0xa7c54c857d1202 0x155c3b282c506ca)))) (q (q (q (w 0x1ecc2ab87b5069a 0x207c309881109fa 0xd3468d83648f67 0x1ed630982a9055a) (w 0x349440688bb0bc5 0x1c5a3b2c81f0eca 0x207c2dd87650f6a 0x1f2c3ca85530f66)) (q (w 0xc0c3b3881905ea 0x203c1828739103a 0x98c0a081f88aa7 0xce4085810f108e) (w 0x1d960e588d9178e 0x1fb443d85c915f9 0x1dfc13347b38bb2 0xcec12f854503a2))) (q (q (w 0x99e25a89d684bf 0x1a7c0778989067d 0xe542e486b7192a 0x247422785990852) (w 0xb8c0e88b330896 0x28423dac2ad0226 0x2d4c34e47bb8646 0x97464f47bf8bde)) (q (w 0x1f0e17182e1061e 0x325a316c62d0c15 0xab444882e304ba 0x5d41fd81708f8b) (w 0xbb6176808c87f7 0x9da3e3c2b117c9 0xcf2055c1e10156 0x8fc16947eb8d32))))) (q (q (q (q (w 0x23a61928c011177 0x1faa4a1c2fb0e95 0x251643d87eb8ce2 0x2526309860f0ac5) (w 0x6e427984a316e1 0x158c1fe89569313 0x1f7a4e2c225155a 0x1f74591860f16fe)) (q (w 0x13cc251817b0a6e 0x1304127825082f7 0xc14399424f90fa 0x1f340bd87ce84a3) (w 0xe942b2846e82f7 0x10c40908c3888df 0x5ee0bd84a309e6 0x1afa43ec06302f1))) (q (q (w 0x335461c46bf81de 0x13cc25189b093cf 0x1f744f387df1363 0x11943e649e78f9e) (w 0x23b20bdc17b13ce 0x2d82476c4f30946 0x10824f3c2cf01da 0xbd40bd49f787de)) (q (w 0xbf4173808c82f7 0x1474181878f140b 0x1f740bd87d10fb2 0x286e4cd8c889433) (w 0x28861cf848b08c5 0x522018c0310119 0xbd450c4a25810a 0x153c2d68bc29433)))) (q (q (q (w 0x27e448f4a2996ce 0x337c50c84f70fbe 0xe2466084e89457 0x286427b88cb010a) (w 0x337c515817b0fa2 0x28ac66f8b7f0a6e 0x29c3e64a4184a2 0x286427b8a41149b)) (q (w 0x264c5064a418ece 0x184c24b817d0e22 0x28ac23d82cd0642 0x29042d08cdf1432) (w 0x1d9c0bd87d1033a 0x94450c84f7149a 0x5ec181878e82f7 0x5ee17a87dd0f96))) (q (q (w 0x13a2128c919102d 0x34324c9c551073e 0xc5436e4a1988ea 0x2140ce86dd855a) (w 0x122c05f4a2b8226 0x147449440bf873e 0x5c17e82c29253 0x5ec16b85bd1546)) (q (w 0x23f42f386c10606 0x130429982250452 0x5e25184f3016a 0x21dc43883791251) (w 0x179e21c828a816b 0x17344278929112d 0x5c2f3887106f2 0x5e2f38437006e))))))) (q (q (q (w 0x2c8c42785e70169 0x281200bc439002e 0x1ea443b80b58a3a 0x5c029884f0606) (w 0x1b7443b4437806e 0x21040428113033a 0x182468e808d1062 0x10dc43884f705fa)) (q (w 0x21a40bd83030f52 0x5c029884f103e 0x2d43d44437806e 0x225c309830310e2) (w 0x5c029884f0b9a 0x286a00bc437006e 0x19440ab80dd0822 0x112c23c8ba50792))) (q (w 0x17c4165837b0b32 0x24a45138a9f09c2 0x104c28e84271016 0xab408982d701c2) (w 0x5382f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,548888),(6,222108194734179),(7,1805979735667294212),(10,1687685),(11,139654688727166),(13,1687687),(15,1687699),(16,657604719426961424),(24,8412152194057900466201),(25,936845489248256133),(26,972895730166472837),(27,17047003262),(29,38085074302354262623354902),(31,1010191112170150298344103624736),(32,1459221260285812740),(33,1031414484353220741),(35,47832446869511),(41,338959621447214006000949404354000315654169),(47,117661570228367),(50,74357719601440902302056625),(51,7305658333200229924999),(53,144128933447737351),(55,391835709717291015),(58,170158797070203461017491916287379673071620),(67,255041945181172799619350069264),(68,21761550277852453192908804),(70,1474612),(74,792713258406576261),(77,56631425687559),(78,103364227653772),(82,5276129119441548091400),(83,136905372795095),(85,71938096854073946101915783),(89,29140346839060),(90,1121465034276118569),(91,391835709247488007),(95,136904701567183),(96,9408924972660920287408),(97,62128782958640),(98,136903627776207),(100,328793011045695495),(103,77078245480477026371338320),(104,1012666085185398941849200246788),(106,56631627227183),(107,9408924972660920082594),(111,4685972942113311342617),(112,1491011),(113,14647165198473687015494),(114,69827377619015),(115,100067639189659),(122,1416267480067650637452562045243227398650388521),(125,972861642219069573),(127,972892978501722245),(128,80273342496881),(129,594268045049027507308498854022),(140,1002769819828112259811612655682),(144,70126220951342823417462991),(148,572025877991931983),(149,1035946124077375622),(150,1144014920800567422),(152,4686022494356817854511),(156,17593863946245),(175,463924641380319239),(176,1148550411634589886),(178,15436669071),(182,9076798001593970188423),(183,132503836172450),(189,16711999542),(193,218259904036963),(194,224307217989731),(195,213861857525859),(196,216060880781411),(197,5839020087),(201,89618654216292),(211,10773348923201055662084),(212,88255274414892394825711620),(213,2576175533086661015109635825705014),(218,8523395679932774629508),(220,810742502202318980),(221,171521090464356158835883649262087309901865),(222,1148553161084690594),(223,633902378322665666335762530401),(224,1153025970024071330),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,252559717282696764445979361284),(244,819750800968704134),(245,1035923583082487942),(255,262463237633895815541051154436),(256,9372053999211693621403),(257,70126220757660545743331415),(259,2150158270771006149771421596925961),(260,572024229798355023),(263,1049453073729200270),(264,1148555360443424943),(267,131399223705680),(269,136904097587350),(271,140203907317905),(273,1806001728584532012),(275,69826370822199),(277,108097937136992260),(278,27204004155144888637243396),(279,67625804152854),(280,508950742586228783),(281,102266259734690),(282,139647976980504),(289,1085494519158989007),(290,14026547294),(291,140753394712749),(292,563012081197359145),(293,490925348289396781),(295,8560320698772324827284),(296,1137437378543429011116677655401865328453550084),(303,572013781216280623),(305,30240126828564),(307,119988322814696793961603095),(308,8855364993670578290824),(309,38387305766268418042265644),(313,628947897750393122043287224519),(314,508967238280945737),(319,980482667179396270340092207128),(320,11252991316006586122306),(325,136905372786904),(326,9372053999211693686962),(328,102266460979345),(329,436862909092601864),(330,72845455315074671814230149),(331,76775866361542194415173787),(334,999896434928132238),(336,436889297707253777),(347,110016861820450416188031020),(348,846771848037433489),(350,14429888659),(351,463904300683681833),(353,837769598330101906),(371,563009333827641385),(372,15905841277),(373,1405099412452998438134860474997095350292127762),(374,1499188),(375,53332421566544),(387,328789163828887577),(391,33539064520726),(394,247725470450524196),(396,508960090515251217),(397,118210654806169),(398,1004372544281518183),(399,1126004373065261234),(405,103915996954786),(406,12685000866),(407,360328106927792153),(417,140200551743650),(421,10939588632),(423,77380144830941917630406818),(424,1148517422460141730),(425,118478530806414892184436742),(435,80273342496835),(438,118761350267033),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(446,314474553005990649944881946668),(447,1416267479403036632131254762764965254745407532),(448,262470492037476336092465086468),(449,1459221259950268420),(451,15302434948),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504854511622),(467,1153058409375654104),(468,126457663250566),(469,1062977070778040526),(470,140203907670238),(472,999917328870719671),(479,69826370846779),(483,59380540940324),(484,15053020595190753755202),(485,932334193106534532),(486,88859811120683203371794438),(487,1687715),(492,56630687965263),(493,69827377635407),(494,20771662167917444751394687008098385942),(497,38387453479846891496267846),(499,1842030525603495980),(500,572019280922140745),(502,490926998093725742),(504,110621398517234025747955790),(505,77078245480472634096861318),(509,113812205420694),(515,508950742452011053),(520,14647043593583743614985),(525,936845489919369358),(526,2271892347914856037619194541916176),(530,4686022487208381456452),(535,1751949738842415122),(541,9408924972111030304974),(545,572025877320769606),(552,98531217821736868141146180),(553,631416522429119541329473060934),(554,14499438108649850052614),(555,69825498570825),(557,999917878962077846),(559,118478493705750165850341382),(560,12819202210),(564,572025879267098676),(567,40878466961410820707946165641032302727),(578,311992929976338370547801489474),(592,5172631015917081038899903925248025),(594,15436906723),(597,1085485719508623495),(600,279806489139381418888288976900),(602,247727118711201797),(603,486444289657118765),(604,797226204553945230),(606,1040450275608510599),(619,463924644064911433),(622,504463087085592613),(623,118761685811348),(624,68727664943205),(625,1044961022799282285),(628,1071984270166769830),(630,454893802491289620),(641,20937612818534210775861838628795260994),(644,391858250309730311),(649,1765480327390117934),(650,4501505510174120886311),(651,16107004001),(652,21104030011616605038841566175724806188),(655,118209782366374),(656,563012082606710825),(661,13429734148748914294828),(662,594281345004146879235148103814),(663,307042076661112988413951754284),(665,16108069036),(666,77380144857964065150337196),(675,131951194325124),(676,13503521126143398363182),(677,13503584177088541343790),(678,13503584176538181550126),(681,16711024712),(682,1153061708514320574),(686,1966243),(688,131957436235919),(689,1144046262788145326),(690,609136625549358428175966994583),(694,887253111956381721),(695,802222928558244470100425490481),(698,4169450593401734242312),(701,1040435979809603719),(702,596759340813595965367361347752),(703,140203773452423),(707,9408879933364500881543),(708,33854018585804027250196524),(709,51682885427219),(711,1253428),(724,60480052568134),(729,69218973049173059629457468),(732,8449626707035288993829),(740,563017030140936269),(744,123615875086324776118198292),(746,391853303446970375),(751,8275537588913694137928542201675842),(753,1148553161084747938),(762,110621361578704934185582662),(767,563012082606710829),(768,9445881521099398504670),(771,1153061708313116862),(772,140754200363223),(779,1751936540138848260),(780,122058542596243),(781,1769950938648330244),(782,1787965337157812228),(783,8191178622027722571921),(784,1751958533056086060),(785,1823994134176776196),(786,3318039),(787,1842008532686258180),(788,999903582089232519),(790,631423777755140872551546732710),(791,103915527094324),(792,77078097798430905121358003),(793,391847256132943897),(794,88859811125191751070040070),(795,56630687752199),(796,3219733),(797,3252501),(799,3318037),(800,2662705),(802,3252503),(803,9408947493957323702462),(804,10268082216),(805,337597995324406478121290611718815110995993),(813,3318049),(814,3350817),(816,3219749),(817,3252517),(819,3186983),(821,3252519),(822,328793011515498503),(823,3350823),(824,1769972931565568044),(825,14352044320389790793794),(826,1783483730447679532),(827,14499618272979467206722),(828,1819512527466643500),(829,77078097798420454123036742),(832,572025878461538351),(833,3468379737510098706453),(834,69827377741871),(835,3350833),(836,8389009453),(838,1085481321462112396),(839,454889953395154949),(840,1024107),(842,3350845),(843,140204511797470),(846,4649056922774018572332),(848,3350847),(849,572019281996005446),(851,3219781),(852,3252549),(853,3318085),(855,3187015),(857,3252551),(858,314470926228392185669124931588),(859,14942340130748496445506),(860,1787978535861379090),(861,14610298737421724516418),(862,1801492083522560018),(863,2150158270771006118239077379776518),(865,1108007568553853078),(866,1085494518219399313),(867,563005483926495240),(868,454917440850272261),(869,53331616145440),(870,9187514495383337353363),(871,463926291520200745),(872,2271899778577775274351287710793772),(873,3187055),(875,127558852305022),(876,508960090314432585),(877,3318111),(879,4990022472863264430258460295430169),(880,29139474259987),(881,3285359),(882,80273342496875),(883,756685010740740136),(884,1026900988382969956),(886,17114734799),(890,80273342496892),(893,1143994578694602878),(894,1121528813870424199),(897,963850593599782998),(898,819735405523927094),(899,1035908187637710950),(901,486444289657053225),(903,1076416940488450089),(905,1148536116372553878),(906,80273342496840),(912,20605184021130399021559869065257959430),(917,107),(920,1085494519158710445),(922,3911173669917072728105),(923,684627416702812184),(930,14905446623357811671084),(935,463926290647785513),(937,2576128489248662452534512252690452),(938,20771662150581448055358514477337526316),(939,454892702778163205),(940,14362984534),(941,463893304023654407),(942,80273342496864),(943,6013967360491073511444),(944,255045269985431162929767718921),(945,463901001544704022),(946,314468810313032924497208221721),(947,2039860),(949,463918595274121235),(951,508960089105965073),(952,74962256284648831390654481),(953,2150158270771006118243477641109550),(955,33539064520742),(956,495452588020785190),(957,8191322743263783567505),(958,56631426015279),(959,56628540219439),(960,131955220955270),(961,1116994974048518160),(962,1049457474527338644),(964,495452590436966473),(966,91880170278820815613206537),(969,454900949786730537),(976,441397847553171506),(981,314470623701919972427928248345),(982,131951395651716),(983,2150098844208105591415721020260358),(984,16107348102),(985,21104029996758604189170456233704349749),(986,171523084265777587851144282796035953565721),(987,21104030014093391627327606410210394158),(988,3800452665382795730999),(989,8389091381),(990,8321941556),(991,311998673333261756620094193710),(992,2474706541639984282934696663859250),(993,37480611392546948035944470),(994,17614360195764928077464281604348329988),(995,549493036447866899),(996,16644685944),(1003,22542538678277),(1009,53331213099025),(1011,1499283),(1013,3910993502292410744876),(1014,572025875844210733),(1015,2576143349063638848935083852873732),(1017,314474553079719074496292274222),(1018,68726255132717),(1019,26391030702085),(1020,68723436593188),(1021,216195324518277137),(1023,4612194980714644938793),(1025,1116972980930379896),(1027,8389353532),(1029,68726725320740),(1035,2068969203979667413389927084244996),(1044,62129655373895),(1052,490917101146767368),(1059,21103644531929143198848045331077283846),(1065,69825297096763),(1071,1148550411634647238),(1073,508963389318750249),(1075,56629546967087),(1077,1148550411634647254),(1084,463922444504809545),(1085,69827377741886),(1086,999908531435061383),(1087,110621398472192531379150926),(1088,11953940559863398596612),(1089,463922444504735766),(1090,14610330271413866733609),(1091,1071984270166614182),(1092,572024230469492798),(1093,3800358072196757004313),(1094,67624126308374),(1095,51682885394454),(1096,34088551882774),(1097,17114521753),(1098,26296424220595049344319492),(1100,262472306053458114634320543810),(1101,10268639272),(1102,9076770979996205965462),(1103,3624206360),(1104,83566507917336),(1105,8053391384),(1106,572017632124526614),(1107,454903698095767557),(1108,12147032088),(1109,3468379712220525805572),(1110,2150158273491089243907087965470759),(1111,980480551227314681445693800480),(1112,262470492037476332793191841836),(1113,309519165960606218480674742280),(1114,8412399913481976782872),(1115,69825498669118),(1116,563005482785480745),(1117,490925348289355796),(1118,32989040254996),(1119,7932955736241568268438),(1120,8523849788),(1121,16845348924),(1122,454896551270432809),(1123,9371909869178868383886),(1124,454892702174224403),(1125,572010484829143110),(1126,508960090515644448),(1127,16711122984),(1128,2271904730338006202848682145497134),(1129,69825498636368),(1130,563017031214342189),(1131,648586522572103705),(1132,34088551882790),(1133,122058542530583),(1134,391843405828882440),(1135,140202699571286),(1136,1002763471676183598563062243394),(1137,1080991469287522500),(1138,454892702644117542),(1139,38387195225429858958237718),(1140,572025875709927444),(1141,91812912316438),(1142,1121528264114610309),(1143,563012082606932016),(1144,32989040255012),(1145,11990861078954968186946),(1146,563012082606768164),(1147,62128917127200),(1148,125351506649129),(1149,4990047236500344315688310736748678),(1151,83015275585544),(1152,1148555905367113890),(1153,1130525566757953671),(1154,508960089106333704),(1155,4169401049959085973529),(1156,360328107062009881),(1157,7342313101425507639321),(1158,42207329717820056603665903332098498600),(1159,1117010915222388856),(1160,30240126844950),(1161,4685909891719534927897),(1162,436871705521209361),(1163,328801260268757017),(1164,328784215422476295),(1165,68727664648261),(1166,51682885181459),(1167,77078208564476386293039201),(1168,105011884277870),(1169,123615100264526885496700934),(1170,508960089106333764),(1171,463918595878494230),(1173,123314603042287726832926752),(1174,8707709976289488437393),(1175,79172421296209),(1176,4686036002956273967156),(1177,756683907134595081),(1178,69825297104947),(1179,391858252256043033),(1180,20771337619641134942900394858547036164),(1181,4827785482278566801817606686490711),(1182,572025878663061551),(1183,136903559659574),(1184,117661570228358),(1185,12147720216),(1186,314474552821482660866946351148),(1187,423386197419933721),(1188,1157562009472581806),(1189,3800421132487614603289),(1190,1044961022799282309),(1191,391851654649405462),(1192,328785314934104086),(1193,1148555359906676919),(1194,454892702174330888),(1195,936845491127328910),(1196,72540124406297331178479641),(1197,68723503702036),(1198,60480052420678),(1199,1085481871016599694),(1200,436900845800652817),(1201,563009330539249708),(1202,328785314934104084),(1203,3726571094801937383449),(1204,9371909852130196578344),(1205,53331481927712),(1206,495452589698629654),(1207,508946894765039624),(1208,140201625510042),(1209,572024230469492830),(1210,454909196996255749),(1211,1108004270018969750),(1212,79167588868105),(1213,62129789599789),(1214,60480052568102),(1215,999908531435126919),(1216,314470321470415540720478142508),(1217,508960089106317320),(1218,126457864577158),(1219,495452588557656105),(1220,616566683636723439986317525124),(1221,67627347927110),(1222,69827377872990),(1223,4686036006804967432272),(1224,9076870067985173766183),(1225,8892375605649576943782),(1226,972892978166177925),(1227,508946894630887441),(1228,508946894631018513),(1229,436896997912944648),(1230,1080981565830127687),(1231,9076843046387410083975),(1232,572025879736934494),(1233,463909248217538601),(1234,77380661366797577248817318),(1235,887284450722586697),(1236,62128917159968),(1237,1076430138319315031),(1238,8523849836),(1239,5030631862141673035567899817091089),(1240,75264155698166861983916119),(1241,495452589698654246),(1242,17614339972782491715439018332471500839),(1243,436896997912944672),(1244,9445818464105330507885),(1245,4685981960860659458085),(1246,508966136420106257),(1247,69825498636320),(1248,463926292795432998),(1249,8855121781692070961176),(1250,9372026984758473236625),(1251,572025876381073454),(1252,1080943080238358569),(1253,572025878663061556),(1254,69827377872958),(1255,8389492787),(1256,1130533264211607716),(1257,77380661402831873436385442),(1258,2150190453584585897409895756611588),(1259,14647012062339038109700),(1260,9445579712296412626993),(1261,563003834994483255),(1262,454903699236659205),(1263,123314603042287727034376258),(1264,69825095983130),(1265,508967237811183693),(1266,69827176046639),(1267,2028404386586195586886435954958342),(1268,495452590638030889),(1269,21104030011618116196143109907912441900),(1270,3800358072196287201305),(1271,972895730905170070),(1272,123314603001751481291939888),(1273,47832447107091),(1274,25994340335139282386731012),(1275,16108085457),(1276,12818825270),(1277,47832917008403),(1278,34088551653395),(1279,9408924972111030050978),(1280,97926976340410233052758020),(1281,30239858483222),(1283,76775275615304244483399705),(1284,463924642386993193),(1285,140754603065566),(1286,1153054008510218385),(1287,136354408882296),(1288,8389099579),(1289,75869282704328803736100958),(1290,1026939476390346884),(1291,391843407506776071),(1292,53332421566486),(1294,140754602655920),(1295,792728651904958600),(1296,9076838533990616522902),(1297,1085481319381696648),(1298,328785314464317460),(1299,68726724976693),(1300,9445881520549642690750),(1301,170159794802595731748581856685262163484697),(1302,572019282331623504),(1303,563012082607079492),(1304,59380540940356),(1305,876604),(1306,572025879736918076),(1307,3910984495093021786156),(1308,108306794856456),(1309,486444287844851717),(1310,1080943082923106385),(1311,1062975421308903557),(1313,9408965508355497582782),(1314,69825296998447),(1315,4899495977),(1316,2435204416456364179460),(1317,96114288681857373186736174),(1319,972861642084851847),(1320,7181475876),(1321,140203907317936),(1322,2576143350271125651360332959236112),(1323,33853833920188962826453008),(1325,8523702366),(1326,53332421533776),(1327,141295700902000),(1329,1026939476390822036),(1330,3800484196624749502471),(1332,572024229395554336),(1333,16108069005),(1334,563009333827764284),(1336,2435204417556077133828),(1337,108312969494662),(1339,62127776063527),(1340,247720521641435143),(1342,14647012061239526465542),(1343,140204377366648),(1344,972895723387936791),(1345,819752446477123600),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1350,109406306467848),(1352,906210194089666827543604756526),(1356,132503634845858),(1357,9076798001593969721415),(1358,4990022472863264430258459691393032),(1359,8389492827),(1362,463918595744276548),(1367,436889300592959505),(1368,436893149622231072),(1369,563005485335814217),(1370,1153061706366836926),(1371,463924093235306564),(1374,144296838723706290810476723457673614475268),(1379,631423777164660361275428536358),(1380,9408961004756541432034),(1381,131407076188294),(1382,436900845800595473),(1383,563012083211083824),(1384,1148550411634221218),(1386,62128916733969),(1387,74357424381469331744276614),(1388,2292162378722577750530310229311524),(1389,14647174208971610841094),(1390,508963389319012425),(1391,463922444504735782),(1392,1153025970023686269),(1394,69827377897573),(1395,1085497268072390820),(1396,824251100920053800),(1397,1121527164602982497),(1398,17614177713508382658974751463701684228),(1399,463918595744276488),(1400,69826371084375),(1401,508946894765105169),(1402,572017629976780822),(1403,53332421566496),(1404,2576128491667288936085707345477676),(1405,153825243944818340661019213899207897399302),(1406,2576128490155799620174094440783916),(1407,9445854489601129496616),(1408,67074706038837),(1410,1153061708514443439),(1411,131949919002691),(1412,8523538499),(1413,62128917127235),(1414,14647165178680061501444),(1415,1121522765952377038),(1417,69825498636355),(1418,441397847553171511),(1420,5839020054),(1422,391853304252145685),(1425,1153058409308528856),(1427,548904),(1428,999917878962151559),(1429,136904097587335),(1430,5152341178370962201361577613508743),(1431,9076838537839242788999),(1433,391847256133115929),(1434,3210062261837581516825),(1435,423386197419933718),(1436,9408924972660920205478),(1437,119305065381912),(1438,71335183677961894102401192),(1440,68727664943181),(1441,29319919473868721944207383),(1442,13825671192),(1443,423386197889835030),(1445,15089733919008555704326),(1446,1121528263174127640),(1447,68727664451629),(1448,252559716987521837668862312452),(1449,68723033915437),(1450,138849662721518068680408353185193921757188),(1453,14647106643980540108804),(1454,79173159493713),(1455,3800452665382795665449),(1458,508967237542551600),(1465,1687648),(1467,1153061699789250623),(1468,1044962122512236653),(1470,4686036006804967399511),(1471,572025879535558743),(1473,328780366661976081),(1474,9076798001593970114583),(1475,436896997912944708),(1476,4990064567963310287404147288637574),(1477,1108013067185864867),(1478,2150187981331801415933833607741446),(1479,38387195238940657974698009),(1480,34155954870289455863111705),(1481,572010484829118496),(1482,1126004373065261239),(1483,98229908794118235862171714),(1484,495452587550883862),(1485,572013781216305199),(1486,454892702778335252),(1487,572024230469533775),(1488,572013783632502857),(1490,119687567288493311217205314),(1491,572025879736934462),(1492,277331515939669825596911108140),(1493,454892702644117512),(1494,9076870067985174806567),(1495,572025878663061566),(1496,62128917299273),(1497,283753167957860360),(1498,1148550411634647206),(1499,860235361274994713),(1500,3210062261837581459476),(1501,311994441502579288907440308268),(1502,463904850171043881),(1503,932341889620869256),(1504,122106193731488467680346156),(1505,9445881521099197178046),(1506,463901001410486280),(1507,463901001746030614),(1508,309519165997544756919495245870),(1509,3800421122591875735577),(1510,15089828501747556081668),(1511,860257356205662311),(1512,391851654649405465),(1514,3800452665381587591193),(1515,3800484172986658979881),(1518,2150098843603716459575852614696964),(1519,3210048751038498021398),(1520,20771378196846996932004104412875571244),(1521,55531914371117),(1523,9445881521099398504638),(1524,4685936917166730846270),(1525,2150190453584401461496005454520324),(1526,391853304319385607),(1527,262473513614020486333089488900),(1528,797192662938886152),(1529,463904850170945558),(1530,328789163828871193),(1532,136903627669652),(1533,279808000370424893023302664236),(1534,486445391383273513),(1535,4169401049959085973511),(1536,69827377856572),(1537,34155954870293305093595161),(1538,1076479072627450006),(1540,572019281593294921),(1541,67627347927078),(1542,463922444504735795),(1543,454917443333464069),(1544,4685981958111477964848),(1545,144296838723706290810587421937615168020501),(1546,119989097659022580941733892),(1547,4685981958111276490793),(1548,1153022121732989053),(1550,2150098843603716468584700197396484),(1551,30830818381368988665061396),(1552,262474118076930293647676858374),(1553,4575269945379467411500),(1554,563012083210911821),(1555,8275532637455916043283586448203842),(1556,38085775553376679274856492),(1557,6442893364),(1558,2662693),(1559,1085497268072390852),(1560,906210194089666827543739220009),(1562,69827377356839),(1563,17614218290707897049534109230584750124),(1565,1687676),(1569,508946894765039623),(1571,13825802280),(1572,88859848212345678522023959),(1574,68723503702052),(1575,391858252457369607),(1576,77078245453459833969107097),(1577,1153061707239112815),(1578,563012082606833700),(1579,17114587232),(1580,508963388110798895),(1582,10847144930335655264275),(1583,572024230469156911),(1584,88255274419400942389723140),(1585,1116993323036344440),(1586,628947897750361596845895303334),(1589,1116976830361927800),(1590,74357830281905344559308966),(1591,391843406298685460),(1594,2150175607069896720337864199553028),(1595,1157562008867946598),(1599,2292164849161604518157858751168516),(1600,62129655373872),(1601,77077913376036608451936418),(1603,574473998380395573308752715798),(1604,144296506903556983148246651605430898327556),(1605,463924642386616327),(1606,4649056922774018555943),(1607,311992928758700120052307689494),(1608,20937491084450417059085756914458632214),(1610,262474421489161483201370275844),(1614,596757225156310956348273868950),(1615,4575269945379467411493),(1616,4575269946479180365861),(1617,436889300727111688),(1618,495452589698260999),(1619,140202699309110),(1620,1044961022799544357),(1621,436889300593090577),(1622,4169401049959085973521),(1623,2292174748450383325177172637827076),(1625,75566755912345146663248034),(1626,837764099563708551),(1629,132507192057982),(1633,71939646596761006392098838),(1634,8191178622027722571918),(1635,17114587208),(1636,562979093835259945),(1637,328789163828887559),(1638,1130507972356915350),(1639,508967235126427693),(1640,238718270792957957),(1642,1148554809681158351),(1643,32989308690452),(1644,3800421132488487018521),(1646,136905304703030),(1647,16710893622),(1648,136900472389672),(1649,136899398647832),(1650,77078245480481981489340606),(1651,999912929481638033),(1653,62127776047141),(1654,5152341178370925285346085134778534),(1656,328791912003870725),(1658,314467601055266492132563820548),(1659,70126220505421030774726681),(1661,927850934444277892),(1662,423386197420032007),(1663,15369617605),(1664,2951807851951936446485),(1665,1747451636101980164),(1667,936853736726339726),(1669,1026935077471395982),(1671,69825095983126),(1672,2213857015963320467462),(1673,108099036849946628),(1674,279253417023889449),(1675,571987392802971689),(1676,454896551404675113),(1678,139654687866904),(1679,9076870067984973611171),(1680,2150170653798176453410861072367660),(1683,1116971880478351369),(1685,33853833920188962692194320),(1686,436889300727177233),(1690,633902376145341804362129260566),(1691,3800421130838347161625),(1692,9076838540037728886919),(1694,81915294171144),(1695,1002757728983297929059017834500),(1696,689131016330182710),(1698,4685981958111478079561),(1699,495452587550908438),(1700,495452590302748710),(1701,4685981958108659130390),(1702,4169419077551936315397),(1704,238713322386694149),(1709,262470492037476332791513939984),(1710,1301576577401798660),(1712,88859848194340627136561192),(1713,1010191112170163810792387452994),(1714,11953940563712092479558),(1715,17614299425299583302691257629165535298),(1719,328801257114370053),(1720,463922444504342535),(1722,4685936913317299150873),(1724,69825297080375),(1725,131948576776265),(1726,7181492294),(1727,7181492262),(1729,1062977070777532515),(1730,13429734148748914237484),(1731,65965089389670053909351535265074847765),(1732,495452590638030895),(1733,609138438975003871658447847592),(1734,135802438254779),(1736,83014805782536),(1738,74356280566225577106915463),(1739,3726571094802340061209),(1740,15436751047),(1741,572019281593229374),(1747,37783470270965980770877486),(1748,122604070346862),(1751,129757943210147),(1753,495452588758982663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743000 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a06ec0af143d 0x228a0abc1170722 0x2f82213c1ed0b9a 0xc1439d443791aa) (w 0x128c2be80648bcf 0x1946182873c8afb 0xb92083c1070119 0xb5c07082e103fe)) (q (w 0x362c11285348d83 0xc9403a406580ca 0xb3403ac2d701c2 0x225e09389ee8dbb) (w 0xbf404685210e95 0xa2c3a384270e5e 0xff431448fd860a 0x8942b18c6507f2))) (q (q (w 0x26245c4860f06ba 0x13cc57588ed1646 0xbf447e873f0946 0x5ec16b85bd0516) (w 0x194421f8305084e 0x18a64d8865087fb 0x2e24314857f002d 0x10fc213865115d6)) (q (w 0x5ec16b84f30946 0x18a6182874b0b7a 0x1941b285b51965 0x284c43d8537066e) (w 0x109c16b85bd16fe 0x194423d874b02f6 0xc143968613069e 0xd3448f40658c52)))) (q (q (q (w 0x194403280170e5b 0xd3410b81be80cb 0x147460480170c1e 0x194403287470826) (w 0xc14314873f0e96 0x1d1a032c3fd0ba6 0x109c182872f016a 0x6fc182874a837f)) (q (w 0x85e1128988837f 0x89421881210ac5 0x183c2b8851b167a 0x104c032873b074e) (w 0x14dc27984a3084e 0x1d1c0df873f15d6 0x1cec23283050ca2 0x6fe17e830500ca))) (q (q (w 0x1cec0df84f7014d 0xc1439c830500ca 0x16f45c48ac880cb 0x5da0dfc17b05ae) (w 0xae21d3c0ad06ae 0x5641d383510656 0x2841a840f781ee 0x1e0215cc3a702ce)) (q (w 0x3012195c01f0036 0x29221fec39f0aca 0x3842d082b5189e 0x9cc273442785ae) (w 0x14944e7456589d6 0x2f222e9c2e10d82 0x2a1c6bc46298a7e 0x1e060778b9c8ca3))))) (q (q (q (q (w 0x1b7615686dd05c5 0x224205fc0bf0029 0x12f43d648fd93ae 0x2fc2188465142a) (w 0x25223d6c4650516 0x2c8c47683fd042e 0x16f425184f315d6 0x1d9c162817b05ae)) (q (w 0x1eb423283030516 0x346403a8954842f 0x21427680ed01de 0x48400f875c8517) (w 0x10c405f830308de 0x16f425184f308ca 0x1d721fec17b05ae 0x2fc50a80f9097a))) (q (q (w 0x85c1fe84650862 0x2fc66a8758817f 0x1944a88796842f 0x5e21fec0bf101a) (w 0x176429b83f91242 0x4244178217002e 0xc0c5c4805d07fa 0x2fc4108aeb09e6)) (q (w 0x16f40bd82d70946 0xfe437e856287f3 0xc0c5c4821703ca 0x2fc4108aeb09e6) (w 0x16f40bd82d70946 0x79437e856483cb 0x16f410b83031712 0x13cc251817b05ae)))) (q (q (q (w 0x79605f882115d6 0x13cc18186fd1711 0x128c05f882115d6 0xfe62de817b05ae) (w 0x2cb44c4829d1389 0x4405483f904e6 0x1c6410b83031712 0x5ec16b85bd02fa)) (q (w 0x1da43b382c500ca 0x208457584f30946 0x1e5a0f2c1e5017e 0x5ec3b383030516) (w 0x20340328827105e 0x2fe05f81e51046 0x117a0f2c9110ecd 0x51c038821788aa))) (q (q (w 0xab416b80e10296 0x2fc2648b350226 0x9ce3b3817b00ca 0xab43c088c90db9) (w 0xc0c3ca819d0226 0x5ec3b38273102a 0x3192139c0bf00ca 0x444c482250afe)) (q (w 0x13cc5c48767058a 0x16f425180bf087e 0x23ac112c17b05ae 0x203c1fccaeb0517) (w 0x44c3b382ad03da 0x159c0bd8065017e 0x1e521fec2731022 0xff61fe845f8606)))))) (q (q (q (q (q (w 0xab418183f90f35 0x159c0bd81130ece 0x9ce03280bf04e6 0x9cc1fcc3030f31) (w 0x19d46c38bb884e7 0xb8c0e282d701c2 0x9ca237c2ad0226 0x2fc08983fd12a2)) (q (w 0xe0a139c17b00ca 0x105c4cc857907aa 0x1aea1fec181050a 0x104c4cd854d184a) (w 0x1a944ed842907fa 0x185c32a86f7001a 0xce422a861d0c46 0xb5c0708b33142e))) (q (q (w 0x3bc0768085055a 0x340a006c21d1772 0x3423743fd8ce6 0x20da006c2ad1992) (w 0x34285850d04ea 0x2fc032817b0992 0x332006c2730ece 0x2a421080610972)) (q (w 0x33543868225133e 0x33dc00b8303037e 0x16f425184f315d6 0x159c006855d087e) (w 0x9cc0be80bf02f6 0xc0c3cd41bf80ca 0x341fc800d037e 0x1e7c0298798801b)))) (q (q (q (w 0x2fc03287670606 0x29445ee4053801a 0x1e045ce832301da 0x6743ff89671992) (w 0xb5c070800d00a6 0x1d9c0bd8065055a 0x262425c8a1e801b 0x444cf80a900c2)) (q (w 0x2bac38b8b89044a 0x128c279880f02fa 0x16f40f680b51022 0x5ec3b382c505ae) (w 0x157405f843f00ca 0x117c00682730ace 0x3b436e400d801a 0x465ce8781033a))) (q (q (w 0x14e66a857f11f5 0x1d9c15681ed0515 0x1942b3817b0226 0x3441f8aeb017e) (w 0x3222054c00d119e 0x104c16b80e11432 0xc8450e40b59336 0x1e0407680b4837f)) (q (w 0xc0c3d38085173a 0x207443280a9109a 0x1d9c156800d107e 0x5ec03280bf0226) (w 0x2fc250817a801b 0x21bc27b8065107e 0x154461d40a9801a 0x244c0e1838909d2))))) (q (q (q (q (w 0x2a400b847b128e 0x2fc41f886f09ee 0x2a6006817b00ca 0x206442487810fdd) (w 0x132467b84f709e6 0x44c15682d701c2 0x1d9c05f847b001a 0x1e8a05ac17b00ca)) (q (w 0x89600684f709f6 0x92e192824b0bd9 0x5ec05a822519ed 0x11ba05ac0bf00ca) (w 0x19d2139c2ad1992 0x38466488bd1b0e 0x702145c2ad05ae 0x706251857d18da))) (q (q (w 0x20cc1a78bf106c9 0xb8c19b81c30382 0xc0c3cc80851666 0xab416282d70c26) (w 0x1940bd81130ece 0x16f45c58017016a 0x3441d80bf087e 0x21220e0c017016a)) (q (w 0x13cc11280118022 0xab441b81c109ee 0x19405f81130ece 0x2d4054800d02f6) (w 0x5c05a880f002e 0x89442e8010802f 0x1d9c15684f709e6 0x2a4006817b0226)))) (q (q (q (w 0x28aa008c065017e 0x1d9c18187a310ba 0x2a405f806502f6 0x14c57540a9801a) (w 0x16f405488490946 0x44006843f05ae 0x2fc00b830302f6 0x4600880170e5a)) (q (w 0x1d9c3068bb71451 0x19405f801702f6 0x154c00680111076 0xbfc046400d801a) (w 0x10d4097845c8023 0x1c344998ca2802f 0x12343768b0e80a7 0xcc40464065801a))) (q (q (w 0x113c23985e28153 0x1e741c785bb0ea2 0x44c2b38553001a 0x17344518ce10f2e) (w 0x1d440b7406580ca 0x2bfc486878e816b 0x13f417a83050c12 0x154c309800d0f3a)) (q (w 0x1e643cd80650ace 0x14d44d58afe817f 0x5ee3f1870c82df 0x4d409780150dcd) (w 0x2b40bb81710916 0x1e5c218829702f6 0xcb40b785cf171e 0x1d4405a83590666))))))) (q (q (q (q (q (q (w 0x159c2a9879d0c26 0x3405f84a7094a 0x228c17a878f05fa 0x1943d487990b9a) (w 0xb0c14640b58f4e 0x16fc218812f02df 0xcdc1a08baf0f2e 0xa84386417b8f52)) (q (w 0x184c084817b141a 0x154c05f84a7094a 0xbd417e800d0ace 0x1943cc85cd1146) (w 0x2920bdc0b50f4e 0x24cc0b8841502fa 0xaa41ad815b0e1a 0x2963a882791532))) (q (q (w 0x10c423286cd02dd 0xd045d787970b7e 0x5ec0528365066e 0xbd445182fd016a) (w 0x159c2a986130b9a 0x1e9c3cc80650f52 0x3405f84a7094a 0x14742918d6480cb)) (q (w 0xaec1a0831e814b 0x23dc3ca40b58662 0x1943cc87a3017f 0x5dc14e841a82df) (w 0x123c0578ab502e3 0x5f4386834d188e 0x1d4430788a302de 0x1cba0b7c7990b9a)))) (q (q (q (w 0x5ee3cc817d060a 0x1e8c0068bcf0f39 0x7060b787a900ca 0x1e7429c8b7f0f2d) (w 0x8963d487a3001a 0x894062848b02e1 0x5ec623870d015e 0x5bc3cc80650ea2)) (q (w 0x2fc3cc40c58382 0x1e9c03287a3018a 0x1d442e185e280cb 0x186205fc48d0f46) (w 0x3161a6848d025e 0x16c40b181030611 0x2efc06583ef0c16 0x2bc04f8177053a))) (q (q (w 0x1943a882a10e1a 0x424244813d0b86 0x1c4c09a80c50dce 0x159c16b8795069a) (w 0x2fe3d480bf188e 0x2fc39788930f51 0x32e0ac83fa817f 0x1c341ee821f0f45)) (q (w 0xbec397863302fa 0x11d423c879f0f22 0x22440468331111a 0x5843d141038f4e) (w 0x2e64156879d07ba 0x1a7412e826505c6 0x1e442f785eb0482 0x58e3d4834d0f3e))))) (q (q (q (q (w 0x2aca0b7ca030461 0xab45a981a7095a 0x19241318ba50cca 0xa41158b5b0c46) (w 0x111c39783b30772 0x1e440898117022a 0x1a2434e41718f3e 0x58c6d385f10af2)) (q (w 0x104c0b8810302de 0x1e9c3cf87910f46 0x11e423987950f52 0x2fe05f879708ea) (w 0xc7c081ca9914a5 0x2c142d285ab065a 0x11cc05f86110bc6 0x2fe3d4834d0ea2))) (q (q (w 0xcb42f885571371 0x184410f82a90642 0x104c20a87a30e1a 0x1d4405f84950802) (w 0x2fe3ca87a90f4e 0xd1c09b8713188d 0x123c67341638f1e 0x5ee3768c4682e3)) (q (w 0x182c0e0c5af0879 0x11ac112c9f70072 0x41404f8033018e 0x2bc0b8829d15d2) (w 0x2b543868c47091e 0x227c09e817b0f46 0x1e3c2e2834702c6 0x1ea40328751017e)))) (q (q (q (w 0x1ec0778148817f 0x2fe05f879882c7 0x28da0bdc8a90119 0x2a1434942318eee) (w 0xa36135832710f6 0x24f42e488531161 0x1e7c3c8879712d2 0x17ac2f782410be6)) (q (w 0x6aa14bc0bf0bb2 0x1e7215dc87b15fa 0xb0e3d180bf174e 0x89c240833b0fe5) (w 0xbee578898d139a 0xbf62a08a450aed 0x1dec37382290529 0xfdc02987510fce))) (q (q (w 0xec41c483a107d6 0x26214ac4310916 0x261217fc0cd0066 0x2844ab80c700b2) (w 0x261417f431f82ca 0x3664066433182ca 0x14c154833100b2 0xe2409e879502ca)) (q (w 0x5e403183308683 0x14c5b2816504f2 0xcdc3518473027a 0xe2426985970bf6) (w 0x1e741a087a30a72 0x27aa029c795017e 0x11dc45b898d04ca 0xa5c1cf8c468663)))))) (q (q (q (q (q (w 0x1e5422b84c90662 0x26b4460824100a6 0x2e5c24a4053817e 0x26b40298413014a) (w 0xe243cf87910886 0x14e3d38795017e 0x19dc46886691ac1 0xcc62ee87c6852f)) (q (w 0x81a1a0c48d13a5 0x122c62342078ed6 0xd6e2d0824a86b3 0x15521d0c76b0821) (w 0x27942bb43f98c1a 0x28d44f344178a82 0x176446a8323055e 0x10861c78d748837))) (q (q (w 0x67e35a819f15b1 0x10d648d840b0775 0x23219ac3350119 0xbe404642d585aa) (w 0x6be0d7808c85f3 0x2320d9c1b30119 0xb1418441b7836e 0x6e616281b88613)) (q (w 0x232073c2c501cd 0xaf404642c58636 0xc6e1a8808c857b 0x2321a8ca3f0119) (w 0x250c046445d8a5a 0x11be398808c88bf 0x23207bc0f70119 0x2d404642b98572)))) (q (q (q (w 0xf6c07283b8811b 0x12264eb8148816b 0x12862b385cd0ee1 0x12960fd89910771) (w 0x300225ec19705a5 0x134e190835f1372 0xab41718d171839 0x13de19c884689e7)) (q (w 0xce441883f90eb1 0x209c19b82590cea 0x20bc18187971992 0x2ef449f8767055a) (w 0x20943f2819b13ae 0x1d9c1818797001a 0x154c4f6882b127e 0x3441283030f2e))) (q (q (w 0x20940e581fb127e 0x1e5c2a98085001a 0x2af21fcc93f0606 0x13dc19c82d101de) (w 0x72c15688d91a2e 0xb8a27dc10f0216 0x3441281cb07f2 0xc0c3cb893f055a)) (q (w 0x221418343f98ece 0x24fc0e581e48a5b 0xc0c3cb800d104a 0x66c4eb852c83cb) (w 0x72c45e82d10646 0x4fc47b452d855a 0x1f9441388210a5a 0xc0c3cb800d104a))))) (q (q (q (q (w 0x1d9c41781e507f2 0x33420f2c80d127e 0xce427943f981de 0x13ce0cd819711b2) (w 0x2a7c18689e50ee5 0x27346008b9f0ae6 0x1f22296c5d91682 0x14d61aa8c6302e2)) (q (w 0x18ba2a6c5c30d85 0x113a15cc2b9074e 0x2e621d3cb37190e 0xb7a2aac1cb01be) (w 0x2bf44e645639346 0x7dc11d8c008acb 0x125a11dc197064a 0x72c2b1457d827e))) (q (q (w 0xcdc62989868ac7 0x1e0c50f457f8ac6 0x20e2114c2290e4a 0x7942f345bb832e) (w 0x16f6542849683cb 0x115c24a84170f6d 0x104c4608323135a 0x4245e345cf8bb2)) (q (w 0x18360f2882c8bcf 0x1866130826511b1 0x17c42ee851d17dd 0x15da317c5ef16a6) (w 0x1d62319c27d0c32 0x17b2324c82b0dda 0x2f1c3ed45ed8b36 0x1a8e13e8c588d27)))) (q (q (q (w 0x365235ac8d70e95 0x239c67a406380c6 0x11ec08989471226 0x1552366c0ef0d87) (w 0x169c32345558226 0x1cdc14980208b4f 0x17440378b4a8527 0x1122323c92b0ba3)) (q (w 0x11e429d839512ba 0x1bf623d88a48dcf 0xcf2269c4d306c9 0x10a4350844b0226) (w 0x1e62350c8d10bbe 0x17ba396c7951812 0x1a844e387318646 0x1e7c3ca838f0e5a))) (q (q (w 0x21ec49e8b7f0f22 0x39423d85d90b92 0xb3a396c7990f4e 0x2d0a0d5c1ab0afa) (w 0xbb43ca81ab0806 0x113c3c785a10852 0x172439689131196 0x1e9c3c885d908f6)) (q (w 0x6cc16a41ab8f32 0x5ec0d580be8afb 0x1cb62f980be8357 0xa5e46887b9052d) (w 0x311a3a8c41511a5 0xc442c4476987ae 0x278443c8b4f0bde 0x1e7c3b482970852)))))))) (q (q (q (q (q (q (q (w 0x24f45bf81ab0f22 0x1e6443d85d90b92 0x1e5460487950f4e 0x1e6421f89690f52) (w 0x1a0445b41ab8e5a 0x1bc43688621150a 0xa5e29584570dd6 0x17341848295188d)) (q (w 0x1e6409e81ab0f2e 0x18642fd42958f2a 0xa542e787a28623 0x2fc3ca87990f22) (w 0x107c02983fe852b 0xd643cc8c47015e 0x137a1acc1ab0f2e 0xe2403483b706f2))) (q (q (w 0x311c093889702a2 0x1cbc23380fd0f2a 0xa560d58797052a 0x13342a445cf8b1e) (w 0x1bfc10e877713b6 0x2a1c542828d0d72 0x1e4447b849b07a6 0x22dc4e689fd08ae)) (q (w 0x1e7c120826b10f6 0x2e12146c5d90bde 0xb0c1ee80530b8e 0x5f438683590f46) (w 0x21ec29b8473051a 0x90413589cd116e 0x1e7c4d685ef08ae 0x6ac3cb84310f22)))) (q (q (q (w 0x2fc176878f0bb2 0x1e642e7872f0f2a 0x11cc54e4053852a 0x1e9a0d5cacd017f) (w 0x1943d2405380a6 0x34c08d405380a6 0x105c53b8c0a80cb 0x95c605428d8a72)) (q (w 0x73c51b425793ca 0x73e087830f05ca 0xa5646c804d1121 0x20b2161c241096d) (w 0x310a1acc81b1106 0xc0402943dd80a2 0x12de21589268603 0x26ba188c33b0621))) (q (q (w 0x38a2e7c1ed0b9a 0xf8a071c6bb083a 0xf8e1ed85430902 0x12ac2ca820f05fd) (w 0x185a107c41f015e 0x2f0217fc10b021e 0x19e220ec33b0fda 0x13c4fa44ab944e)) (q (w 0x1bc646f860a8d03 0x1dd20d7c1af00a5 0x24bc51e46ff8696 0x26f428e88328e1b) (w 0x2b7a396c2850942 0x2bea397c1cb08f6 0x24442028041088a 0x185c03a86330d4a))))) (q (q (q (q (w 0x285c0cd819d000a 0xc8c214842b055a 0x10d447083b680eb 0x8ac33c807d005a) (w 0xc8c03a8263062a 0x166421584291a22 0xab46648a170012 0x168c2ed86b680eb)) (q (w 0x31540c2838b0816 0xb40e583b70776 0x30c23b4c07d0fae 0x176c2f486b70816) (w 0x13840c247738bb2 0x249c1ef87730b46 0x18745ad858b089a 0x19e41f387010ed2))) (q (q (w 0xc5447887f90cea 0xab46648a1704c6 0x17646d38a908ed3 0x60c38081ef0b46) (w 0x1433a83e713e6 0x1dce0ce819b055a 0x71413e83af03f5 0xe3c3dd87730c66)) (q (w 0x1d41568cc90012 0x289c16587528eeb 0x2b9c420851b1802 0xe241c7883510be) (w 0x65441b82d701c2 0x20d23a9c19d1066 0x21040b086110afe 0x7c446c833709ee)))) (q (q (q (w 0x45430b86a51102 0x1d4c224844d08e6 0xb5c070819b033a 0x15fe1568a17106e) (w 0x72c3b187d716b5 0x164a3bdc2d701c2 0x153c21d8ad107d6 0xfae278861110be)) (q (w 0x2104221837f1359 0x2b44529437f906e 0x149c385443b8eda 0x110448d85a3030a) (w 0x17641c583f10bbe 0x20d421d884106fe 0xc8433a87010ef6 0xc5447887f907ce))) (q (q (w 0x20dc16b80e104c6 0xdfe1568cc90ace 0x236427b83eb1081 0x2824440883503e2) (w 0x10ac30b87530d4a 0x6742bf88330b3a 0x10fc50b837f0336 0x1db441b82d701c2)) (q (w 0x12341d6437f855a 0x10ec3b683ea8877 0x30455a8b7287d7 0x18441a6876d15a2) (w 0x259c179873c8183 0xbb44a089a50386 0x170430185b10af6 0x1cf2220c053101e)))))) (q (q (q (q (q (w 0x1f3c1bf858f0c96 0x20fc02986ed0882 0x17041a686030b5e 0xfac41986110a9e) (w 0x3421d8821101e 0x2f7a060c0c109f2 0x139427383890386 0xc341df43eb8226)) (q (w 0x10ee2458b72877f 0x110604f83630129 0xd0e308834306c9 0x263a2bdc3e50b11) (w 0x148c516457f8826 0x177e0158d128b27 0x246c5184603852a 0xdcc1d8464b8a4e))) (q (q (w 0x1d4e52387e08e17 0x2b9a3bdc0a905a9 0xd2c37f819305d2 0x1b5a1a5c4a70327) (w 0x151c2788ae705d2 0x1e061c3837114e6 0x1e0e2a38321043d 0x1e2c55780210be2)) (q (w 0x151c1a5851b135a 0x29cc3ae83870e2a 0x1dea3c5c37106f2 0x1e3e1b8819114e6) (w 0xf242ed8b4f056d 0x3b407786270de6 0xe341c984090f1e 0x13fc0298917065e)))) (q (q (q (w 0x1e04383878b1b5e 0x4042a380eb0696 0x29cc1bc83670dca 0xe1c253875d0e2a) (w 0xcbc029434b86e2 0xa5c6d783d309fe 0xc8c37d89ad0a36 0x151c4ad83250f06)) (q (w 0x129c1b386e50202 0xdc438a8aaf0042 0xa5e3ae8379070e 0x1e3a17cc2f900a5) (w 0xd2c0c98297020e 0xdc42538a730a8e 0x64e1b88787070e 0x31da14bc01d0de9))) (q (q (w 0x122c594434b801a 0xe1e2868bba86e3 0x2ea21a0c5c30681 0x15146c447818a16) (w 0x11762ae845c8f07 0x1b422aec50d11a1 0xda41c046d18a16 0x25604f809486d3)) (q (w 0x95a07bc01d01ed 0x1504314425784b6 0xe061ca83e284b7 0x15ba002c19b0009) (w 0xd841a743958a46 0xd8624f8a64869f 0x14a1f1c3c50a31 0xa6402945018a02))))) (q (q (q (q (w 0xa6e14d80528533 0x14a151c2a300a5 0x13fc02942a5854a 0x13d627a805289ff) (w 0x14a27cc4f900a5 0xbc402943038606 0xa9e153805285e3 0x14a147c28f00a5)) (q (w 0x23c02940938126 0x8361068052811f 0x14a0edc1db00a5 0x77402941df83be) (w 0x6b60d6805283bb 0x14a0d8c1b100a5 0x82c0294205840a 0x4600880528417))) (q (q (w 0x7a2029c21300a5 0x7b40f541e983da 0x6e60f681b883d7 0x1412109c1ed0a0d) (w 0x7b404b450583da 0x2660f68098812f 0xaea0f6c1ed0611 0x159c3b842bb94b6)) (q (w 0xbae28682ea8613 0x1faa283c5670b9d 0x3002186c8c1061a 0xc3428cc3250b76) (w 0x1bec43d898d04ca 0x1b941d8848d08e6 0x1bd416b837506e6 0x4ac39b808505da)))) (q (q (q (w 0x151c278871509fe 0x15be246854c861b 0x13ec39b846706d9 0x3324084856f0df6) (w 0x64c1b386e51222 0x72c37a837506e6 0xc34382836d855a 0x151c27f84f10e0e)) (q (w 0x173e4d686fa89f7 0x146c2c085310682 0x1cdc4f68195098a 0xc3438284fb058a) (w 0x13fc27887150e0e 0x1bd42a3819306ee 0xddc65489ec861b 0xba41d543418326))) (q (q (w 0x1c141d8848d0df6 0xdcc1bb87370682 0x1bd418683cb06ea 0x1c141b682c48683) (w 0x64c26483410256 0x7a46d483b08683 0x139437d853704e2 0xddc42f85c709d6)) (q (w 0xdd41b986f50a8e 0xd0438a4271861a 0x130a138c2710e0e 0xd0c37d41af835e) (w 0x146c62689ad0642 0x130c25f8195035a 0xddc0c981af0dea 0x1c121a0c547054a))))))) (q (q (q (q (q (q (w 0xdb6131834385e2 0x9c6138830d0681 0x12fc261824d0371 0x4c62a28130849b) (w 0x1a642168abd0679 0xb1c0bf86710b46 0x21ec46084970646 0x4c432d8a850d6e)) (q (w 0x13fc26142c78bb2 0xd0649886fa861b 0x1b941a086110a8d 0xbe21a0c6f50eba) (w 0xb145a283758062 0x64c1a0870304e2 0xb163ae818d0796 0x275416685e90f8d))) (q (q (w 0x4ac38189c117d6 0xf1c3fc87050a52 0xd9c0ce8c0f0e9e 0x132438a86f50dca) (w 0x177c45e412b893e 0x364115434191e2 0x165c30c8c288757 0x28244c38bbd1992)) (q (w 0x1c0a27dc2ad071e 0x2a141f845e99126 0x1c043ae84570c53 0x1d3c293867907ce) (w 0x1fb418a82e70ff2 0x6742f486fb0bb2 0x1bd408086e506ce 0x17a66a082ad0602)))) (q (q (q (w 0x9c412684f10dfd 0x64c2a385e90dd2 0x1c0c180813d06ee 0x142411545e98e2a) (w 0xb4c2d082b1005a 0x4f40ce88c50f26 0x16e62dc8c4c8a13 0xbcc382872f09f5)) (q (w 0x93427887070dca 0x151c38a83770326 0x1d742f486f50602 0x13ec09586e889f7) (w 0x9b40f4412b8602 0x2b44277836505e6 0x1bec65d86110b82 0x9b61b983770a8e))) (q (q (w 0x202c29384570ab9 0x1bfe49e8b7f07c6 0x17042a78d1f1415 0x1bfc37d826d0c22) (w 0xc9409587070e2a 0xd9c3ae85090642 0x151c37a81010dca 0x1ba40ce85e9087e)) (q (w 0x4ae2c7830109f6 0x9320d7c4ff035d 0xdcc272426d89fa 0xddc2a3854f0dae) (w 0x140405344e58df6 0x27b438240a78a8e 0x1ba40ce871505ea 0x3438380a704da))))) (q (q (q (q (w 0x1cdc1bb81930a8e 0x13449c40a78256 0x259c6cb8bab0ff2 0x1c1a136c085033a) (w 0xb2c27881f913aa 0x16e412683250646 0x2544076826d0dd2 0x1b941b3808512ca)) (q (w 0x35441bb81930a8e 0x1c5409587370dea 0x1aec4eb834289f7 0x4ac39b86e506ce) (w 0x100c55883b88a03 0x25ac16588070a02 0x1c5427d814d0296 0x69409587370dea))) (q (q (w 0x104440388ae8a13 0x1b941b380ed0596 0x1c5437a812b0e6e 0x1b2e36587148bd3) (w 0x42c382875f0e15 0x1bea36bc12b0e6e 0x104454386ff94a6 0x1b941b384730dae)) (q (w 0x151c152812b0e6e 0x1cdc0a38321092e 0x201c28046d78256 0x17a40a386cb0dae) (w 0x1bd438a84fb0862 0x14240d2812b0e6e 0x1044280814a8a13 0x1bfa280c0ef01da)))) (q (q (q (w 0x1cda2f4c54708ee 0xd9c35d812b0a02 0x1b5c0a645018dca 0x313419085e90a02) (w 0x142424d8403092e 0x1cdc37a843112d6 0x151c27d82a50256 0x63413844038e2a)) (q (w 0x13ec20186e9061a 0x100e1bb81930a8e 0x63c186851f03d9 0x1ba41388191031a) (w 0x29c1bb81930a8e 0x1fd469540a78256 0x1c520c7c1fd03f2 0x6743fc818f010a))) (q (q (w 0x5f437a81010dca 0x29c09587370806 0x127c10482c68323 0x19e42ec8c210c96) (w 0x97464680490646 0x1c144488911117a 0x1b941b3814305e2 0xdb40d181a502fa)) (q (w 0x1cdc20181910dea 0x2732024c0a70256 0x294c30c86fb083a 0x188c19083230cea) (w 0x43c08588bd13ae 0x8415486e506ce 0x68c0d2854702fa 0x1240a4840306da)))))) (q (q (q (q (q (w 0x1cdc37a80a70322 0x1260c883430256 0x13e42e388c109c9 0x1f120fec5470dea) (w 0x68c0fe87071422 0x3bc372836711e2 0x4fc178870501da 0x29c0c884030092)) (q (w 0x29e09587370dea 0x171c4c98cfb09d5 0xc8c3e2870709f2 0x24440e180a7064a) (w 0x3b409f82f10e0a 0x100c0c8804901de 0xddc2a386e506ce 0x1d7409587370dea))) (q (q (w 0xd1459987048093 0x1c0c0958737066e 0x161426240a78092 0xa9414f824d0372) (w 0x8403f82928323 0xc841b28a0d054a 0x1cdc053854712b6 0x8203fc6f50256)) (q (w 0x283413c82a50ff6 0x151c19082cb06ca 0x1fc0958737014e 0x2d5448840a78eba) (w 0x1c140898b330f8a 0x131437488b905e2 0x16642ee851b047e 0x31342f785f1032a)))) (q (q (q (w 0x1fc07780ed014e 0xddc0c986e506ce 0x1c0c37a812b0e6e 0x151c308875d0092) (w 0xcf46c3826280ff 0x29e33a86710d32 0x3bc2d08d3f0d3d 0x1fb4474824b067a)) (q (w 0x21ec48e893d014e 0x1fc37d85d908f6 0xd9c372812b0e6e 0x12438186f50ff2) (w 0x223c12540a78eba 0x1a6422a86710222 0x176407786c3067a 0x6e623d887b127a))) (q (q (w 0x98c0fec8e90fd5 0x24f43fc80a70372 0x1fc37d847b10f6 0x1cdc02487030eba) (w 0xd9c37286f50256 0x6943618342814f 0x64c2a3830d0dd2 0x1c0c03f86fb06ee)) (q (w 0x4ac39b875d0092 0x160426941b9832a 0x93426281910b06 0x6540dc819d0dd2) (w 0x21ec29b8337014e 0x1fc37d847b16fe 0x1bd41bb81930a8e 0x12602487030eba))))) (q (q (q (q (w 0x252c38a40118022 0x1c1c09587370022 0x1241764011801a 0x44053c70500ff) (w 0x41c5fc40119006 0x200c00887030326 0x9c401840118092 0x10fc10782f9079e)) (q (w 0x1bec4d6851b0552 0x1d742a380a9043e 0x4ac39b80490dea 0x6e626283748323) (w 0x26b428d8191058a 0x84054821f0df6 0xddc0c9854702fa 0x1243ae86f5087e))) (q (q (w 0x6e2107c12b0e6e 0x184437d89ad0a36 0xddc0c98547058a 0x1bd43ae8049087e) (w 0x820dcc12b0e6e 0x6e438a8191082a 0x863ae820f0936 0x1c020c8c04905f1)) (q (w 0x140c2fa842901a2 0xb920dcc76b071e 0x72c4f48bd516ee 0x11ac0e0420f8226) (w 0x17340c985470c02 0x3ac09580210022 0x251c1b98bac843f 0x2ee410f84731a3e)))) (q (q (q (w 0x1c1c2a785c10e2a 0x6441bb8547041e 0x4ac39b80210e06 0x1a82107c5470c22) (w 0x244c2e48d7907c2 0x11ec5d7893d16fe 0x2acc38a421f8bb2 0x11fc130859f0aba)) (q (w 0x2bd417282e10902 0x1bd40808367168e 0x83c37d85550226 0x1cdc0c880210e06) (w 0x2acc2ae42718256 0x1c541c5859d0852 0xd9c2fb844f0896 0x1c0c08986f50202))) (q (q (w 0xcec09587370042 0x30041618a368527 0xa7e2ec85271236 0x1a943478bf51401) (w 0x19cc29487f50332 0x2634240829f15f2 0xcec19c829315e2 0x83c37d855504e2)) (q (w 0x1b941b38191014e 0x8438186f50092 0x29e374812b0e6e 0x6341b9885f0b9d) (w 0x30bc278851b0986 0x1fc382894b0e0e 0x1c0c05381af0e2a 0x4ac39b80490042))))))))) (q (q (q (q (q (q (q (q (w 0x1bd42a3819306ee 0xe3c0b18b508043 0x9c168407f80a2 0x14a053c0ef0292) (w 0x1d02095c29b035a 0x25ba0c6c00d060a 0x64640d87251a4e 0x22020c9c2ed0fb5)) (q (w 0xbc43ed41998d5a 0x24dc2678910835f 0x82107c59d0226 0x78c0f3823302ba) (w 0x3bc3d7841a82bb 0x168a0f1c3230002 0xac0d342718852 0xc8c15787f9059e))) (q (q (w 0x205a149c6610ce2 0x5241588beb009a 0x2140ce8b9d114e 0x2a7c21b429f92ce) (w 0x176428e8435173e 0x1fa40428d97107e 0xb16407883b106e 0x12e025804f0291)) (q (w 0x47e091811f0041 0xc0a091c48d0435 0x20d409b87cf178e 0x1d9c0918109001a) (w 0x6c44a64123907a 0x2caa0d8c4f50946 0xe1426f421b863a 0x9040418a56858f)))) (q (q (q (w 0x34645eb8bfd03f2 0x5e218ec1cb033a 0x2b5a19ec45b02ca 0xe401a43438862) (w 0x56c65a8010806b 0xe60ba817902b2 0x188c0fc807d101d 0x2ef44f9841d09ee)) (q (w 0xbcc3e781cb0c6e 0x20dc3f4858f0602 0x17643984175907e 0x61403a85a286cf) (w 0xdfc41d836707ce 0x1fb40ba813d106e 0xbcc3e78311055a 0x129c180883f0bb2))) (q (q (w 0x20fa1b3c58f101e 0x2be41f8436d935a 0x1c042ec85270a3a 0x20cc41b836d07ce) (w 0x176418887ed06ce 0x1f3c41f81750fd2 0x694364417585e6 0x16742278b5b0eae)) (q (w 0x5d4094848101ca 0xd9c41988370cea 0x176418882ad0fda 0x20fc17987cf0fd2) (w 0x163c41f85d90e62 0x4240b88cfe8253 0x131417987cf1222 0x20c0fb871b032a))))) (q (q (q (q (w 0x13d4251880f03f6 0x15cc28d851d1066 0x210441f80c11076 0x96419b858f0252) (w 0x20d20bac26504ba 0x9740ba83679a92 0x9741b3417584ca 0x6545bc436784ca)) (q (w 0x23940fb85731066 0xd9c060883b0602 0x96412e826502ea 0x5d62c781291082) (w 0x9f4567826111c9 0xd9e17987ce84cb 0x5d41798d150f9d 0x98a0bac3010b1e))) (q (q (w 0x144a1b6c02f005a 0x17fc51383738ce2 0x1a741a043758a3a 0xdde03a87688683) (w 0x20dc3f4880f0bbe 0xab450b883f027a 0x22f4191800486ff 0x4541bf83cf84c6)) (q (w 0x163c41f8175106e 0x2104060883b0602 0xddc407437f8252 0x20fc09e88370fd2) (w 0xddc0cd822a86ef 0xdde1568a17027a 0x4f441b8775101d 0x1da45c64403907e)))) (q (q (q (w 0x11341ef84030ff2 0x1fa41bb858b0856 0x332450b8175106e 0x1dca1bbc2ad107e) (w 0xc8c2c5842b0186 0x98c45e83cf03de 0x33241bf891106ee 0x20dc3f482ad0602)) (q (w 0x20fc264858f02ea 0x4a442080c11076 0x30e1918cd68183 0xdde22683df0895) (w 0x148c3fc89230791 0xe1c2b8437f9792 0x1aa41c143df8492 0xdfc35d800117da))) (q (q (w 0xd9a1bfc51d0a46 0x33241a040c18182 0x1f3c1568bbd142e 0x4a409e883705e6) (w 0x30441a858f02ea 0x2f1c1b34129907e 0x30441a858f0252 0x4a65a08c368183)) (q (w 0x3482060c0c10601 0x17ec2d4898d0efa 0x5d62ec849f1302 0xd0629481a30965) (w 0x6f21b3c47b1ae1 0x6f2201c5c30eda 0x6414b41bd8b86 0xd0a14bc1bd0026)))))) (q (q (q (q (q (w 0x72c3bc445b8bce 0x14c414d85948967 0xf640dc429b89fe 0x1d8455989dd0772) (w 0x1f72269c49f071e 0x122272c8591296 0x12600a801f0036 0x7c00d80150041)) (q (w 0x10a41fc8aec8037 0x208200fc8790b42 0x8e420344eb8182 0x240c5658458880f) (w 0x170c30286070b5e 0x13ee389801a88b3 0x6a280c5b11485 0x9840ea4503815e))) (q (q (w 0xd3424684588a13 0x9c012826288b3 0x81a289c36d1306 0x1b9c55283b91236) (w 0x51a103c38f0826 0x99e16b80e104ce 0x138a2c0c1710035 0x2c413b44e3893a)) (q (w 0x30c1928bee8b07 0x1cf22c2c8bd04c6 0x104c63f459589d6 0x16a616b80e10a26) (w 0x128c17683eb0f9d 0x23c09a80668b9f 0x372033c3a503be 0xe4462140dd8532)))) (q (q (q (w 0x19ac62e861c83bf 0x25ac5d288cc8533 0x69c13f88ee874b 0x22f40618665047a) (w 0x162c455862304c6 0x5bc1ba85848bcf 0x2d6c62e889101e2 0x9da2f4c63b0cd6)) (q (w 0x76c1ab80ad051e 0x73466541db8ab6 0x9de1c98bfe839b 0x7da0f5c26f03d5) (w 0x9be646869d04fa 0x15f2147c4070d39 0x222c40e4335866a 0x128445a435790b2))) (q (q (w 0x8c2250c285137a 0x27b4563877f046e 0x8c604281cb178a 0x6a22adc1090b01) (w 0x1f5c17f81410cbe 0x147441484368afb 0xbbc456426584ca 0x185a177c41314ee)) (q (w 0x1a9431081870662 0x7e413e819b0706 0x2141778967060e 0xe441c784130492) (w 0x289c2ba83de85df 0x266c1c782ef0a46 0x104c0428907065e 0x285c11583ce85df))))) (q (q (q (q (w 0x7bc4784331855a 0x2260cd808887bf 0x1e464a859b1681 0x2f1469b89f305c6) (w 0x15d60898a190396 0xf546d3842b0f81 0x29244cd81c503fe 0x92447785790fee)) (q (w 0x2142ea8307065e 0x44c50c84131772 0xb8c159837283ff 0x1740f5430785ca) (w 0x5e46288ccd00bb 0x1fdc46e4125824a 0x163c399407980f2 0xad406982e283d7))) (q (q (w 0x17d60bf849a856b 0x33221aac3550fb9 0x9042f545ff855a 0x163c39f42418bde) (w 0x122624486748c03 0x1816042899b003d 0xe241d788ff0a99 0x23c0498546875f)) (q (w 0x29c41d78d6e8c97 0x170c0a5814d153a 0x6401043af8862 0x1d2a009c01d0026) (w 0x21f41d440198602 0x18bc478401d82ca 0x22440e883a9851e 0x15be2b781091222)))) (q (q (q (w 0x144c209834d003a 0x1cf43a08743055a 0xc0439987390e8e 0x274200ec0190be6) (w 0x146c39f84bf041a 0x169c1bc85eb09c2 0xfd4492867b1486 0x15bc1a685c30712)) (q (w 0x1d043a185130826 0xc0439c87470e7a 0x6400e889f055a 0x27c5df40198be6) (w 0xbe41788018803b 0x83635e85148033 0x16e02d805504d1 0x76151864b0039))) (q (q (w 0x1bd408482a10e4e 0x5b41a680c50e26 0x6421885c3107e 0x7438842698656) (w 0x1c4c2a381090542 0x1f3c4fc816d018a 0xfd621885c30be6 0x17cc448816f0751)) (q (w 0xea62898413055a 0x145c1d481090e25 0x2d4c33a43a9869a 0x1614076861d0f76) (w 0x244412e81d306ea 0x151c08480231122 0x20d406284bf8e26 0xd340b683a9106e))))))) (q (q (q (q (q (q (w 0x17cc13483f5055a 0x38400c84310b86 0x7439142698656 0x1c4c2a381090542) (w 0x20ec062834d02da 0x6421885c304d2 0x5b425f401d8656 0x207415680c5069a)) (q (w 0x206440988150f96 0x170c2f9832b003a 0xbc407080190862 0x5f45c1401985f2) (w 0x236414a85a8803b 0xfd4195426993fa 0xea618087cb0e66 0x19fc466878d0771))) (q (q (w 0xe1c33883e51052 0x23bc51385710c32 0x18b21c3c4130a3a 0x224448883370386) (w 0x15641cf84630212 0xa1a1fac4310b86 0x279c33f810f0542 0x15dc12c828f0526)) (q (w 0x182c292851d0a6e 0x104c15685f3019e 0xcaa067c269066e 0xbc400c83a907ea) (w 0x6600981bd05f2 0x289a1d4c9d71221 0x7b21fac2190da2 0x6444984bf8b9a)))) (q (q (q (w 0x146c6c185a28a2b 0x289c0ca819b0756 0x1fe406185dd055e 0xd1c09b84fa8757) (w 0x29e41d745158a2a 0xb5431880328a8f 0x56c0b481b70522 0x4bc15c81010656)) (q (w 0x15be0548107026a 0xc241c4872708c6 0x170c2e6886f120a 0xc41a680850862) (w 0x4c00c843f08be 0xa5e28a881d052e 0xc1c1a6810909f5 0x9242c787430be6))) (q (q (w 0x6420986a30396 0x147429183828bbb 0xf5c0118c3108a2 0x40435386af0da6) (w 0x2cbc32a86530036 0x17cc21f817f057a 0x170c25084130862 0x7ac2ee88f70e82)) (q (w 0xdca2eec58f0032 0x17743a3462d82de 0x177628a858f052e 0x1c4423189f90add) (w 0x1f6448383090712 0x10c42e185f30b9a 0x4c00c843f0062 0x1a7450883728adf))))) (q (q (q (q (w 0x52401686c102de 0x9241c484630212 0x17cc20989071306 0x6404284310b86) (w 0x6404285468c5f 0xb541f785008a8f 0x84280c1b70066 0xcac148813502d2)) (q (w 0xd3415e815b09f6 0x1c8c05481070572 0x15bc317854702fa 0x10fc2ee80310a2e) (w 0x145400c80e1052e 0xcc08042978026 0x13ec148813502d2 0x100438682b902b6))) (q (q (w 0xd3408382bd0936 0x4022a3c8190026 0xcac09a82910a02 0xd3427d815b02d2) (w 0x2a408382bd0572 0xc42a3817d0e2e 0x163c14b88190e72 0x4c28a8019087e)) (q (w 0x14541768013037a 0x1fa433683ae852f 0x224c39e80850f9e 0xa5c28a880f0032) (w 0x1c1ce8908875f 0xcc11880f30802 0x1abc0a481010046 0x4d41eb82910c72)))) (q (q (q (w 0x5a432a86530212 0x60427d832b02b6 0xebc1a682bd0572 0x21441b843f020e) (w 0x1cb438d88930e7a 0x643e784031076 0x145440785c3107e 0x14541768013052e)) (q (w 0x77459c4007891a 0x98c64f88bc8033 0x40628180cc81e7 0xa9c080841f0035) (w 0xce429c8268826b 0xefc6114169844e 0x257c2458cc48463 0x4c09b841f015e))) (q (q (w 0x150c1c6898a852f 0x9f45b242a78412 0x328416842b98a82 0x70c28f439d859e) (w 0x26c08e43af8556 0x206c4b0872487af 0x140627a84c08807 0x1f22281ccf113ad)) (q (w 0x3f43a045158486 0x151e2458cfe8a3f 0x215442487ab0fb1 0x30c19288b08adf) (w 0xc9425e45c3917a 0xe341c986be897b 0xd261a483648bbb 0xe0a201c17d0805)))))) (q (q (q (q (q (w 0x104c40d462f805e 0xb5c0f6463190da 0x19862e38b2e8c73 0x1c92339c97f0761) (w 0x1fe40c744038806 0x844bf854c8cf7 0x12341a680c5121e 0x18bc07782d0818b)) (q (w 0x284211454d8706 0xa6c2c6825307de 0xa941998531035a 0x23dc40d429b89fe) (w 0x108e56a872487df 0x243c04f8093177d 0x163615180af02f2 0x2e9a347c3ef10d9))) (q (q (w 0x149423b847d15fa 0x18c42c98a2d1342 0x215c436880110c2 0x243c04982288c63) (w 0x2bc2c6846308c2 0x1c941958a0f073e 0x1dbc00984310b8e 0x18c43a4886d1036)) (q (w 0xcaa114c83d10e6 0x1c94246834d0b1a 0x1d2441e868f02fa 0x8a60d7822910ea) (w 0x5321cfc503028d 0x163400d45039a4e 0x20041cf458d941e 0x1a3400d439f9036)))) (q (q (q (w 0x1c942c684610142 0xa941cf858d82fa 0x2e6c19286750026 0x21d445e832310ae) (w 0x1d2441e8229037a 0xe7e009886110e6 0x140c318c6c50035 0x140e1cf82290e92)) (q (w 0x140c0be86310e49 0x8a41cf8749107a 0xc8c1928674873f 0x126c2048a868a07) (w 0x19b430e84970d1b 0x1a764eb85028d1f 0x1a7e40088610d1d 0x4c40d81bd10ea))) (q (q (w 0xe7c07780ed0b1a 0x8a4152883d0e92 0xcaa0d7c1af0026 0x8a600984b9015e) (w 0xe7e09b834515c2 0xfbc0be872503da 0x6bc43a88730c2a 0x12e63a4883d10da)) (q (w 0xd3427d813703d9 0x19ca25cc1af0972 0xd1400a8011141e 0x10c43f38297026e) (w 0x7b227dc7db0023 0x25940be87250022 0x20f40d784b91036 0x3bc34f458d8e92))))) (q (q (q (q (w 0x6f443a881b01da 0x4439241bd8026 0x6f43ed849b082a 0x295c0fd40119036) (w 0x212c0ce86dc837b 0x21845e388570a2a 0x4fc39284fb10e6 0x3b4077801102fa)) (q (w 0x6bc3a4858d107a 0x1441dc40118972 0x94e0d68252835f 0xec42db805d117d) (w 0x4c119405d82ca 0x118600984608467 0xcb225cc0131201 0x4c148432d8026))) (q (q (w 0xf2e00983ca8523 0x178a27dc01315a1 0x4c18d45158026 0x16360098c9c8637) (w 0x187a2f1c0131905 0x4c683461f8026 0x35e00980d68ce7 0xa720dac0130369)) (q (w 0x4c1a7429d8026 0x40e0098102869f 0xe234fc01313fd 0x4c0ae40398026) (w 0x17602e81788027 0x2cea0aec89b0021 0x1abe008813d087e 0x339a35fcd191095)))) (q (q (q (w 0x25c0b28d990ce6 0x283c07f889706e2 0x10c409381510f92 0x57400886af01fa) (w 0x3fe1918bc8812f 0x1f220aec5370949 0x1abc2e38431113a 0x460088127012e)) (q (w 0x7ea04bc13700b9 0x27f20b2c1c704ae 0x420e3c10b191e 0xc0c008437188ca) (w 0x1abe685843c8ce7 0x36442df890b12ed 0x15b421e46c5810a 0x104c21886c501d6))) (q (q (w 0x2f1c1fc869c8adb 0x1a7615688bd1736 0x1ff4006885519ba 0x5c1e546c590ba) (w 0x10f42a3832b1656 0x16fc36280eb058e 0x183c22c43cb8862 0xf2c4388459801a)) (q (w 0xbd42b743cb90de 0xf2c22c800d10e2 0x86c22d43cb8ada 0x338c00687410b7e) (w 0xf2c3a587470e9a 0xdc4008867308b2 0x4bc16387148797 0x16fc10d83430f62)))))))) (q (q (q (q (q (q (w 0x207440c800d1026 0x207c5728811103e 0xf2c22c881d1032 0xb1a10dc3710022) (w 0x2cac00b875d0f62 0x86c1b885bf0876 0x2b9441f40178022 0x5c41d88411066)) (q (w 0xc1410d81230436 0xf5445840178022 0x86e08783988247 0x11dc54289df0b25) (w 0x15cc2078bfa858f 0x65c263851b0af2 0x245438f4343832a 0xd401e81091446))) (q (q (w 0x298c50a8bf9113a 0x63442184ed01d6 0x10c427e85bf001a 0x259c2a9437188ca) (w 0x21343a581cb0ace 0xe663398011002e 0xf2e16b80e10d39 0xf40be8a230e39)) (q (w 0x28545fc868f006a 0xf2c07580ed14c6 0x1cfc422884f07f2 0x10c416b80e1055a) (w 0x72c4b343cb88ca 0xc8c3c1831c88b7 0x142c22d874d1a32 0xdc41cc83cb17fa)))) (q (q (q (w 0x4427e85670aa6 0x25da18ec673002e 0x5242308109063e 0xc843888a83141a) (w 0x159c4b282d302fa 0x1c4218fc19d010a 0xf40848a23122a 0x28545fc889d006a)) (q (w 0x1f4418f80eb14c6 0x10c423282f50e66 0x154c33985bf001a 0x4427e86130ace) (w 0x184c304831d002e 0x210201ac011002e 0x1f3c39e88330f56 0x159c00682f5106a))) (q (q (w 0x184c01a860909fa 0x5e33980170022 0x116201ac5450fd5 0xc14008801708ca) (w 0x39c10040118022 0x14fc240898c802f 0x39e0ad8232807b 0x17420adc0b70f5d)) (q (w 0x230443942018302 0x11ec41e431d90ea 0xc7e0088875105a 0xc7c1f486851161) (w 0x21d441688611002 0xc8c008881b10da 0x2d0418e8873064a 0x21cc43a85d910da))))) (q (q (q (q (w 0xc7e0898d0e863b 0x11fc43d86850fd5 0x1eec5a7831f06e3 0x21cc2ec874910c2) (w 0x44416831d10ea 0x17643f58888863b 0x44c1568c90863f 0x21841e5c3250733)) (q (w 0x1d2418e85f3105a 0x182a22cc0110fb6 0xcac22dc5591186 0xd34232c4730b82) (w 0x21b441e8413092a 0x215c439881b063a 0x13f422c887289fb 0x1ec44ca844088b3))) (q (q (w 0x182c0998c630b5e 0xcac2ac81710c0e 0x11ac21183470b82 0x4418e886d107a) (w 0x108e42b84730e92 0x206c41e8bb110d9 0xee2211c4590846 0xe3c1f788bd028a)) (q (w 0x206c2098011105a 0x4441688610796 0x21cc21187db107a 0x1d24436831d0be6) (w 0x31c11280328797 0x41404f80af053a 0x17141a38535002a 0x206c1c78191013f)))) (q (q (q (w 0x44416847310da 0xc7453f809e818f 0x4441e840308d6 0x4423580c70e92) (w 0xf2c211831d0e92 0x146c2518500813f 0xfec05580e6818f 0x257c0198c631006)) (q (w 0xd62055c41f015e 0x44416885708f6 0x1f22073c875107a 0x39e04f80e70dda) (w 0x11ec5dc84f9074d 0x64607787ee820b 0x13242b3847b020a 0x178c0f684f8820b))) (q (q (w 0x184443584fb143a 0x20043ed810510ea 0x20b43a4881b013e 0x289417841058022) (w 0x11ec0c887491036 0x27c2b3880110ea 0x20b426487491036 0x64607381050022)) (q (w 0x16bc0428d3d14c5 0x153c06b8bc309f2 0x644308886b0dda 0x27c2358105068a) (w 0x39c3a480111036 0x124430f40d7907a 0xaa450680ab0666 0x11ec5bf84030a6e)))))) (q (q (q (q (w 0x39e416834510ea 0x39c082c6ed0035 0x1d24008809f0fce 0x1f9c055801a81cf) (w 0x2dfc20185370552 0x39c308887508f6 0xd14084809f10e6 0x1d2406b81130fb6)) (q (w 0x27e41e8011105a 0x80a035c17d00d5 0xe140e040ab83ba 0x231c1fb805e81af) (w 0x39e44d809e80bf 0x15dc052853b11e5 0x157c02d41918af2 0x215c2328bb080b7))) (q (q (w 0x21d41a682ad0ec6 0x27c17987db1812 0x44416886d1036 0x215c0928692844b) (w 0x8940734125813e 0xeb443a422590e6 0x162218ec47308f6 0x1bf422783e11992)) (q (w 0xab443d833b0672 0xccc08288748667 0x1d8c42b831d0ace 0x27c17987db055a) (w 0x39c1128011105a 0x2d7c42b422590e6 0x2ec42238cac86b3 0x44416886d1036)))) (q (w 0xeb62c08724874f 0x21d41a68109074e 0x894073886d1812 0xe9e008882d1036) (w 0x215a1e5c8c110e9 0xc7422386070e1e 0x20b41a6861108e6 0x31d8022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,17114521721),(4,548888),(6,2040039),(7,1805979735667294212),(8,14429388853),(9,8523220015354830086276),(10,1687685),(11,76775866361542194414968885),(12,77077913376038258323415080),(13,206),(14,436889297707237393),(15,144296839291685567187284862469377897078809),(16,9798992004),(24,8412152194057900466201),(25,936845489248256133),(26,314470321581154544810528784428),(27,17047003262),(28,8191210147224308711544),(29,38085074302354262623354902),(30,572025879736803407),(31,1010191112170150298344103624736),(32,1459221260285812740),(33,1031414484353220741),(35,47832446869511),(36,1687605),(37,39034340671495),(41,8560081975006121230376),(45,631421964403057214934020661383),(46,69521425950588290357968937),(47,1144031966452498582),(49,9076694405056833142919),(50,10256777027746147770374),(51,1040449721154461736),(53,436862909226819591),(55,391835709717291015),(58,20771479608894108680445437068150382616),(60,3209981193195998093317),(63,118430394334162628607013271436267014504466),(67,255041945181172799619350069264),(68,1460464725499939339041032682676230),(70,16778747956),(71,79723788034088),(73,79723788017704),(74,96766755143813),(75,8486502191233922162729),(76,684622468900487209),(77,56631425687559),(78,103364227653772),(79,136349643374645),(82,97927603583770077184991302),(83,238718269719232517),(84,1548340),(85,70126220757639103253241896),(89,29140346839060),(90,572025877454987272),(91,391835709247488007),(95,4990005140187314409279371438399496),(96,10268442711),(97,68723436593172),(98,1148554258850807928),(99,1040457419010711592),(100,328793011045695495),(101,113812205387923),(103,1563332546365848217938674261999948561886745321763139551257),(104,1012666085185398941849200246788),(106,56631627227183),(107,1130529415048102021),(110,932340240353394728),(111,4685972942113311342617),(112,1491011),(113,152464114680003253823326610698850307424272),(114,69827377619015),(115,136347495342120),(121,37480611379036149355233300),(122,1416267480067650637452562045243227398650388521),(123,1148539960636350516),(125,972861642219069573),(127,2535581007851886648684505255551022),(128,114361021636744),(129,140203907317946),(130,2089201),(131,1220660),(140,1002769819828112259811612655682),(143,10268893316),(144,70126220951342823417462991),(145,2211045117290069521017846190424108),(146,42374172997506639345894480724376231958),(148,1393962651480716977909279152454272982404489260),(149,72846340952451042572828712),(150,1144014920800567422),(152,572024229798363183),(154,132500883046440),(156,17593863946245),(171,423386198628032519),(173,17614035677211874039828804271960432660),(174,4990044759104865115717044688723976),(175,463924641380319239),(176,1148550411634589886),(177,328791911534084101),(178,572013780679335944),(180,2576145823431785255815565338279961),(182,9076798001593970188423),(183,4169324483266855952406),(184,1148531717184864401),(186,21104029996760417836154294109888528428),(189,3489988632),(193,218259904036963),(194,224307217989731),(195,213861857525859),(196,216060880781411),(197,5839020087),(198,16710942744),(199,2535578531065519451496867065626632),(200,170159960956100154507344685960306933383216),(201,136347495350324),(204,15052993564246603268100),(207,778592301538894886786583903855441671859618260441345703942),(211,10773348923201055662084),(212,88255274414892394825711620),(213,40878122108415084103726418137956098056),(214,125905692565544),(215,360328104981364743),(216,127008962027560),(217,125905692565556),(218,1040453574210543748),(219,125905155432500),(220,171520924209432253768833766933943132823556),(221,171521090464356158835883649262087309901865),(222,2271892336428437271148201213296648),(223,140754602557501),(224,138003206406292),(227,311992928684886119410523381779),(230,463910897015136263),(231,262462028929455148593148272647),(234,262460819745340580137078677510),(235,10847144907794660253702),(236,252559717282696764445979361284),(237,1148544910317723688),(238,127005875298344),(239,508954591547760647),(241,172884213875445627200328659243124222271493),(242,16711860310),(244,819750800901324841),(245,100059182432280),(246,1116992773346992169),(254,2576175536712442259689454986182676),(255,11419241678048069227707105895907836016573307756569),(256,8296218610373591283919408542720016),(257,70126220757660545743331415),(258,11208302632),(259,170161456479579711333135274096672410976281),(260,572024229798355023),(261,11074084904),(262,8113265932381745753840366622400530),(263,3800475183379724541977),(264,1148555360443424943),(265,1117024664621449257),(267,16948995721480942823127809714049687558),(269,807162900397206027469699883031),(271,21104030011616605038868587772683673625),(273,1806001728584532012),(274,9150125545845562974230),(275,69826370822199),(276,131953274830993),(277,108097937136992260),(278,27204004155144888637243396),(279,67625804152854),(280,38387970060748993486766124),(281,12483674284),(282,139647976980504),(285,4686035973815725793318),(288,8389607469),(289,1085494519158989007),(290,14026547294),(291,140753394712749),(292,563012081197359145),(293,563017027187785773),(294,70126147164355527891656745),(295,8560320698772324827284),(296,1137437378543429011116677655401865328453550084),(297,71335072812822378862182440),(299,69825900978223),(301,314474553079813667132507963450),(303,572013781216280623),(305,30240126828564),(306,170161456479579710728414046813134543822889),(307,14646962521644095184916),(308,2292164854299797605025054921654297),(309,38387305766268418042265644),(310,170158797780117511030789220672765228630020),(311,311995045965313446489771810852),(312,549493036716580914),(313,2535563670041617366103649683841049),(314,508967238280945737),(315,4169428084751191056391),(319,980482667179396270340092207128),(320,11252991316006586122306),(325,2535563661880814667870792604524569),(326,572019281995890735),(327,38085332759447022556651566),(328,12483698833),(329,973058653721331985961728704552),(330,34088551882759),(331,1085485721589309585),(332,982955222011022847953982242820),(333,1153054011127341096),(334,122057670140046),(335,17614319648279299138864498670638931988),(336,436889297707253777),(337,11879456808),(338,16174686248),(339,572013784035090505),(346,30239120072723),(347,110016861820450416188031020),(348,4685981954811332255785),(349,2576175533086661015109635825705004),(350,14429610036),(351,463904300683681833),(353,55529901105197),(354,72540235104788815188140057),(355,67798842475394741524407004547374637122),(362,846774597487591476),(371,563009333827641385),(372,15905841277),(373,171520924371664293196915263360373226676242),(374,1499188),(375,1405117107468385343215070171774069336430682137),(376,1499176),(380,426024),(381,38388006967750140556230711),(382,572019281391910959),(383,14351864157159685283844),(384,1253416),(385,2039848),(387,38085074275327716654104598),(388,9150616447001911697425),(390,8892362092100640342056),(391,33539064520726),(392,572024226576769071),(394,247725470450524196),(396,508960090515251217),(397,140199410892852),(398,42374172999949269352311942845754056727),(399,2576175538829649066669577385394220),(405,1966286),(406,1548462),(407,360328106927792153),(408,20771337584975489112424852646787170308),(409,172884213855153323446829233002849287610390),(410,1031422182813761588),(414,8486502191785355755670),(416,563005485335617581),(417,21194327443423477171087729953128370748338265727013),(420,140750106263727),(421,141303955308646),(423,1085495069049127101),(424,1062975421308510260),(425,118478530806414892184436742),(426,140200551350326),(427,8486060750499979010073),(428,614087777147818421416431640617),(429,563017029201076269),(432,463926289104052231),(435,4685936918815997894663),(436,32039854985043498058162180),(438,37936842579973),(440,314474552821469166011251343404),(441,4649056922773817245740),(442,311998673001220384184714305582),(443,47834259382294),(446,314474553005990649944881946668),(447,11419241682132122102779394201258668717117832241170),(448,572025879065714767),(449,1459221259950268420),(451,1405117107468385355598702690471764572739305512),(458,97927603583770076715204657),(460,311992929644143835590567493657),(461,12027736546106405347334),(462,37480611401553047779131412),(463,77380107860866182696394877),(464,119989688017884433942257673),(466,980482667179571931618227011616),(467,9150665990447714238517),(468,119988322814696794364256260),(469,574473393843541145018658127878),(470,9408956474763131158544),(471,118209781325863),(472,999917328870719671),(479,69826370838587),(483,59380540940324),(484,15053020595190753755202),(485,1144050653183541308),(486,88859811120683203371794438),(487,2535563670040953260794049395326994),(491,84024144933895957916082194),(492,56630687965263),(493,69827377635407),(494,508946892684664839),(495,2213857015964998377511),(497,2576175538527417607280464620920876),(499,1842030525603495980),(500,572019280922140745),(501,609138438975003871652071530521),(502,490926998093725742),(504,110621398517234025747955790),(505,77078245480472634096861318),(506,2535578529251724983796537707946037),(508,238718270792998917),(510,262473514794756239832709087236),(515,62127776178221),(520,14647043593583743614985),(523,572024230469304367),(525,2576175538828173128982547298197510),(526,122106193817080500637327413),(528,4685936913317500477465),(530,4686022487208381456452),(531,26296830048979516374818820),(535,1751949738842415122),(538,4612235519709502054408),(539,170161456479584663999728471862468642512942),(541,14967038048),(545,572025877320769606),(552,98531217821736868141146180),(553,631416522429119541329473060934),(554,14499438108649850052614),(555,69825498570825),(557,631423777496845914876092063804),(558,72544109497576520995094580),(559,8321925144),(560,1564844),(564,572025879267098676),(567,1085494519158644788),(578,311992929976338370547801489474),(580,17613609726801645310645864016870703108),(592,376371555339239573461573763089),(594,4990062091780815136696132941717512),(597,122106119953543011462660140),(600,279806489139381418888288976900),(601,495452588020785193),(602,247727118711201797),(603,463918595274096659),(604,140204578291884),(606,562979093499682836),(607,819738703185748009),(617,20937876512142583823452369077993390105),(619,463924644064911433),(622,504463087085592613),(623,118761685811348),(624,68727664943205),(625,1044961018638082147),(626,69519949801178195271426073),(628,1071984270166769830),(629,14362550368),(630,454893802491289620),(633,2576128482901396048662391750434841),(634,128108608659496),(635,21103644531930654356122563617545666566),(636,132506789404712),(637,140203907670193),(639,132506789388328),(641,14610384314609596538926),(642,1117024664621465641),(643,69215467793954101220679697),(644,274854727395639739822861770758),(649,4169401049958079438853),(650,140204243296478),(651,16107004001),(652,4686035973815725793288),(655,126453837250584),(656,563012082606710825),(661,13429734148748914294828),(662,38388006967750141965844546),(663,307042076661112988413951754284),(665,16108069036),(675,125909048418501),(676,13503521126143398363182),(677,13503584177088541343790),(678,97926681079911213450018841),(681,16711024712),(682,4685936913316292403225),(685,140200484413463),(686,277332120254960645426268094510),(688,131957436235919),(689,463909248687333417),(690,21104030006664844438919634463823945772),(698,20771479608898944900295780043164295193),(701,33854018585813373099032620),(702,2028404385075001378344305879605269),(703,38388006967746293205311561),(704,140200484454545),(705,8781505959783715618951),(706,2535563673969962174541594146013188),(707,9408879933364500881543),(708,33854018585804027250196524),(709,51682885427219),(710,72846340961463739788607638),(711,1253428),(713,4686036006804967260237),(714,14362083352),(723,1148548762098712766),(724,18777414486423941722101818540110790662),(729,69218973049173059629457468),(732,8449626707035288993845),(733,490921499461754888),(734,122408425186410818081144864),(737,20771337592410081520240225495651041300),(740,563017030140936269),(743,4990062092083231730089518810169369),(744,123615875086331373792002073),(745,309519165886738179041609826308),(746,391853303446970375),(750,17614360255191490793514664174337335317),(751,166646381895917574),(753,9408924972660718805168),(755,2427566483159394510532037649158625337444080081986612412420),(756,297082179529773031778586823742223603424296449435959300),(758,68726724984883),(762,1297090024365555728),(767,562980193548214313),(768,125351036878872),(769,18740379584585983085174805),(770,144296839352550129878872963197983881764889),(771,1153061708313116862),(774,14362280022),(779,1751936540138848260),(780,61026586763311),(781,1769950938648330244),(782,1787965337157812228),(784,1751958533056086060),(785,1823994134176776196),(786,3318039),(787,1842008532686258180),(788,551318249168895581599034108214585485525058),(790,2555863416548474951957613574979606),(791,1459221259950268453),(792,132506655056017),(793,4169324478868675223593),(794,88859811125191751070040070),(795,56630687752199),(796,1116976274163015721),(797,3252501),(799,3318037),(800,2662705),(802,3252503),(803,2292174757820628414914616174575641),(804,140202094755926),(805,1080944184649654312),(808,980486898419940576772554711095),(813,3318049),(814,3350817),(816,1040453574143393927),(817,3252517),(819,3186983),(821,3252519),(822,328793011515498503),(823,3350823),(824,1769972931565568044),(826,1783483730447679532),(827,14499618272979467206722),(828,1819512527466643500),(829,2535578531065519428978868928774152),(832,25994524856640257776566276),(833,3468379737510098706453),(835,3350833),(836,8389009453),(838,980486898419940587218384994336),(839,21103644608685959512202549106485379076),(840,1024107),(842,3350845),(843,140204511797470),(847,1148550411634647223),(848,95042914215101602865291598805677765901195661822771225),(849,508963388110790697),(851,3219781),(852,3252549),(853,3318085),(855,68916741657343986374942862),(857,3252551),(858,684626316519809057),(859,14942340130748496445506),(860,1787978535861379090),(861,14610298737421724516418),(862,1801492083522560018),(863,74961813071869564712034345),(864,32038821863774984626946052),(865,38386973832958182785490948),(867,563005483926495240),(870,314466089639593440526574231573),(871,463926291520200745),(872,277331515718263861816842534956),(873,3187055),(876,508960090314432585),(877,3318111),(878,2535563660369472862852026797801476),(879,4990022472863264430258460295430169),(880,29139474259987),(881,3285359),(883,508963389251969103),(886,17114734799),(888,77078245480485829243027542),(894,572017632325853206),(902,131951059804241),(912,20605184021130399021559869065257959430),(917,107),(918,37783396483982538771341329),(919,38387195238940657974698025),(922,3911173669917072728105),(930,14905446623357811671084),(935,463926290647785513),(936,572010484829069329),(937,548905),(938,20771662150581448055358514477337526316),(939,454892702778163205),(940,14362984534),(941,463893304023654407),(944,255045269985431162929767718921),(945,463901001544704022),(946,314468810313032924497208221721),(947,2039860),(949,463918595274121235),(954,1393950400152047917457832493078084165705179160),(955,33539064520742),(957,97867541938228),(958,56631426015279),(959,56628540219439),(960,33853944789819433645621292),(962,1049457474527338644),(964,495452590436966473),(976,441397847553171506),(983,2150098844208105591415721020260358),(984,16107348102),(985,21104029996758604189170456233704349749),(986,171523084265777587851144282796035953565721),(987,21104030014093391627327606410210394158),(989,8389091381),(990,8321941556),(991,311998673333261756620094193710),(993,37480611392546948035944470),(994,17614360195764928077464281604348329988),(995,549493036447866899),(1003,22542538678277),(1011,1499283),(1013,3910993502292410744876),(1014,572025875844210733),(1015,2576143349063638848935083852873732),(1018,68726255132717),(1019,26391030702085),(1020,68723436593188),(1035,2068969203979667413389927084244996),(1065,69825297096763),(1073,508963389318750249),(1075,56629546967087),(1077,1148550411634647254),(1084,463922444504809545),(1085,69827377741886),(1087,110621398472192531379150926),(1088,11953940559863398596612),(1089,463922444504735766),(1090,14610330271413866733609),(1091,1071984270166614182),(1096,34088551882774),(1098,26296424220595049344319492),(1099,972895730905170073),(1100,262472306053458114634320543810),(1102,9076770979996205965462),(1103,3624206360),(1104,83566507917336),(1105,8053391384),(1107,454903698095767557),(1112,262470492037476332793191841836),(1113,309519165960606218480674742280),(1115,69825498669118),(1117,490925348289355796),(1118,32989040254996),(1120,8523849788),(1122,454896551270432809),(1123,9371909869178868383886),(1125,572010484829143110),(1126,508960090515644448),(1130,563017031214342189),(1132,34088551882790),(1133,122058542530583),(1134,391843405828882440),(1137,1080991469287522500),(1138,454892702644117542),(1140,572025875709927444),(1143,563012082606932016),(1144,32989040255012),(1146,563012082606768164),(1147,62128917127200),(1148,125351506649129),(1150,119988322846223092274110468),(1154,508960089106333704),(1155,4169401049959085973529),(1156,360328107062009881),(1159,1117010915222388856),(1160,30240126844950),(1161,4685909891719534927897),(1163,328801260268757017),(1164,328784215422476295),(1165,68727664648261),(1166,51682885181459),(1171,463918595878494230),(1173,123314603042287726832926752),(1174,8707709976289488437393),(1176,4686036002956273967156),(1178,69825297104947),(1179,391858252256043033),(1181,4827785482278566801817606686490711),(1182,572025878663061551),(1186,314474552821482660866946351148),(1187,423386197419933721),(1189,3800421132487614603289),(1190,1044961022799282309),(1191,391851654649405462),(1192,328785314934104086),(1193,1148555359906676919),(1196,72540124406297331178479641),(1197,68723503702036),(1199,1085481871016599694),(1201,563009330539249708),(1202,328785314934104084),(1203,3726571094801937383449),(1205,53331481927712),(1206,495452589698629654),(1208,140201625510042),(1209,572024230469492830),(1210,454909196996255749),(1212,79167588868105),(1213,62129789599789),(1214,60480052568102),(1216,314470321470415540720478142508),(1217,508960089106317320),(1219,495452588557656105),(1222,69827377872990),(1224,9076870067985173766183),(1227,508946894630887441),(1229,436896997912944648),(1230,1080981565830127687),(1232,572025879736934494),(1235,887284450722586697),(1236,62128917159968),(1238,8523849836),(1241,495452589698654246),(1242,17614339972782491715439018332471500839),(1243,436896997912944672),(1245,4685981960860659458085),(1247,69825498636320),(1249,8855121781692070961176),(1251,572025876381073454),(1252,1080943080238358569),(1253,572025878663061556),(1254,69827377872958),(1258,2150190453584585897409895756611588),(1259,14647012062339038109700),(1260,9445579712296412626993),(1265,508967237811183693),(1266,69827176046639),(1267,2028404386586195586886435954958342),(1270,3800358072196287201305),(1272,123314603001751481291939888),(1273,47832447107091),(1274,25994340335139282386731012),(1276,12818825270),(1277,47832917008403),(1278,34088551653395),(1283,76775275615304244483399705),(1284,463924642386993193),(1286,1153054008510218385),(1287,136354408882296),(1291,391843407506776071),(1292,53332421566486),(1294,140754602655920),(1296,9076838533990616522902),(1302,572019282331623504),(1303,563012082607079492),(1305,876604),(1306,572025879736918076),(1308,108306794856456),(1309,486444287844851717),(1317,96114288681857373186736174),(1319,972861642084851847),(1321,140203907317936),(1322,2576143350271125651360332959236112),(1323,33853833920188962826453008),(1326,53332421533776),(1327,141295700902000),(1332,572024229395554336),(1333,16108069005),(1334,563009333827764284),(1342,14647012061239526465542),(1343,140204377366648),(1344,972895723387936791),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1350,109406306467848),(1357,9076798001593969721415),(1359,8389492827),(1362,463918595744276548),(1367,436889300592959505),(1369,563005485335814217),(1371,463924093235306564),(1374,144296838723706290810476723457673614475268),(1382,436900845800595473),(1389,14647174208971610841094),(1390,508963389319012425),(1392,1153025970023686269),(1394,69827377897573),(1395,1085497268072390820),(1399,463918595744276488),(1401,508946894765105169),(1403,53332421566496),(1406,2576128490155799620174094440783916),(1408,67074706038837),(1411,131949919002691),(1412,8523538499),(1413,62128917127235),(1414,14647165178680061501444),(1417,69825498636355),(1418,441397847553171511),(1420,5839020054),(1422,391853304252145685),(1427,548904),(1433,391847256133115929),(1440,68727664943181),(1443,423386197889835030),(1445,15089733919008555704326),(1446,1121528263174127640),(1447,68727664451629),(1448,252559716987521837668862312452),(1449,68723033915437),(1453,14647106643980540108804),(1454,79173159493713),(1455,3800452665382795665449),(1458,508967237542551600),(1467,1153061699789250623),(1470,4686036006804967399511),(1471,572025879535558743),(1475,436896997912944708),(1480,34155954870289455863111705),(1481,572010484829118496),(1482,1126004373065261239),(1485,572013781216305199),(1488,572013783632502857),(1490,119687567288493311217205314),(1491,572025879736934462),(1495,572025878663061566),(1496,62128917299273),(1497,283753167957860360),(1498,1148550411634647206),(1500,3210062261837581459476),(1502,463904850171043881),(1506,463901001410486280),(1507,463901001746030614),(1508,309519165997544756919495245870),(1509,3800421122591875735577),(1510,15089828501747556081668),(1512,391851654649405465),(1521,55531914371117),(1523,9445881521099398504638),(1524,4685936917166730846270),(1527,262473513614020486333089488900),(1529,463904850170945558),(1530,328789163828871193),(1536,69827377856572),(1537,34155954870293305093595161),(1540,572019281593294921),(1541,67627347927078),(1542,463922444504735795),(1544,4685981958111477964848),(1545,144296838723706290810587421937615168020501),(1546,119989097659022580941733892),(1547,4685981958111276490793),(1548,1153022121732989053),(1551,30830818381368988665061396),(1552,262474118076930293647676858374),(1553,4575269945379467411500),(1555,8275532637455916043283586448203842),(1557,6442893364),(1558,2662693),(1560,906210194089666827543739220009),(1562,69827377356839),(1563,17614218290707897049534109230584750124),(1572,88859848212345678522023959),(1574,68723503702052),(1579,17114587232),(1583,572024230469156911),(1584,88255274419400942389723140),(1589,1116976830361927800),(1591,391843406298685460),(1594,2150175607069896720337864199553028),(1600,62129655373872),(1605,463924642386616327),(1610,262474421489161483201370275844),(1615,4575269945379467411493),(1617,436889300727111688),(1618,495452589698260999),(1619,140202699309110),(1621,436889300593090577),(1622,4169401049959085973521),(1623,2292174748450383325177172637827076),(1629,132507192057982),(1633,71939646596761006392098838),(1635,17114587208),(1636,562979093835259945),(1639,508967235126427693),(1644,3800421132488487018521),(1646,136905304703030),(1647,16710893622),(1649,136899398647832),(1650,77078245480481981489340606),(1651,999912929481638033),(1653,62127776047141),(1654,5152341178370925285346085134778534),(1658,314467601055266492132563820548),(1659,70126220505421030774726681),(1662,423386197420032007),(1663,15369617605),(1664,2951807851951936446485),(1671,69825095983126),(1672,2213857015963320467462),(1675,571987392802971689),(1676,454896551404675113),(1678,139654687866904),(1686,436889300727177233),(1690,633902376145341804362129260566),(1691,3800421130838347161625),(1692,9076838540037728886919),(1698,4685981958111478079561),(1699,495452587550908438),(1701,4685981958108659130390),(1702,4169419077551936315397),(1704,238713322386694149),(1709,262470492037476332791513939984),(1710,1301576577401798660),(1713,1010191112170163810792387452994),(1714,11953940563712092479558),(1715,17614299425299583302691257629165535298),(1724,69825297080375),(1725,131948576776265),(1726,7181492294),(1727,7181492262),(1730,13429734148748914237484),(1731,65965089389670053909351535265074847765),(1734,135802438254779),(1739,3726571094802340061209),(1741,572019281593229374),(1753,495452588758982663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743000 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd64008886b0d7d 0xbcc3ed83cb063a 0x44416881b013e 0x21cc11280e7074e) (w 0xc762038c22844b 0x196c3a8817f092d 0x218443d833b0cf2 0xe9e43a847b1036)) (q (w 0xe9a01cc4610071 0x1f6c4398323064a 0x89404f813d05e6 0x12921d3c011105a) (w 0x31aa142c083050a 0x1c940b8814f012a 0x181c2d38363050a 0x21b440d832b0ab2))) (q (q (w 0x104c09285c1069a 0x27c073881b10da 0x49623983a7069a 0x4242238cad0759) (w 0x44416881b024a 0xe9c1a680e710da 0x39e436881b1762 0xd340818d8d0a29)) (q (w 0x13ec1ac412588e6 0xbcc3ed812514a6 0x206c1d380e70602 0xc8404f8011105a) (w 0x564010409f844a 0x27e04f883c81cf 0x340c681130fa5 0x53e181809e824b)))) (q (q (q (w 0x11f421b80ff1179 0x2e6c209859308ee 0x29207fc9a10bb2 0x2a1c2ee8a2d0d52) (w 0x2684209859308ee 0x440f240a581fe 0x286464a40ff813e 0xab40898913014e)) (q (w 0x52a0f2c47b123a 0x89604282f5024a 0x56409d805b0659 0xa440bb8179143a) (w 0x181c2f282f50ac2 0x216c1a5834d0d2e 0x16e006847308f6 0x1c7c02d8bb11025))) (q (q (w 0x4f4008822502fa 0x16e04f800d1026 0xbd40bbcbcb0f95 0x3fc04f805b1722) (w 0x252c66f405b829e 0x20840068835101e 0x53c04f801100b6 0x2bdc2e88d6280b7)) (q (w 0x34dc66e42258932 0x21544ce800d10aa 0x44415809f001a 0x228c02dc14f00b6) (w 0x1d8c2b088da850b 0xd343998607055a 0x343a0847305ea 0x2d7c67143038c1e))))) (q (q (q (q (w 0x1d046a2874d0606 0x16543068739001a 0x27c142801100b6 0x5ca181c09f060a) (w 0x293c05780fb01ce 0x6c577848f0e1a 0x21c4084815100d2 0x3f4156872f0ec6)) (q (w 0x1f62073c8190e8e 0x215414280e705ee 0x442ca860d001a 0x27c1818b4d0e8e) (w 0x4944a8405b80b6 0x39e07f814f013e 0x53c04f800d09c9 0x1f5411240fb81fe))) (q (q (w 0x1764073894b0412 0x11ec070814f01f6 0x49419940e781fe 0x139423d85670fa6) (w 0x27c00680ff00b6 0x1fac5f440fb829e 0x4fc1678323064a 0x151443c844f0b42)) (q (w 0x252c1c78b7f0faa 0x3407384e501f6 0x3fc23d814f013e 0x16c2b3809f0aa6) (w 0x27c006883501cf 0x53c4a587ce81f7 0x154c07380fb01fe 0x39e02d8567013e)))) (q (q (q (w 0x3407dc10510b5 0x496073805b013e 0x4944a581050fbd 0x39c0a780ff00b6) (w 0x39c0bb80fe81cf 0x27c17a8125029e 0x3fe5e6819881cf 0x632092c26109b1)) (q (w 0x183423d809f16be 0x39c671801101ce 0x39c04f8d1d013e 0x5cc182809e82e7) (w 0x41402d414f829e 0x159c2a9414f829e 0x16e0a7809f00b6 0x16c00880e70b29))) (q (q (w 0x130412785328023 0x171c27a84a3002e 0x213421882d710b2 0xb3c2e6846b01d6) (w 0x444788195055a 0x260c0a288f680b7 0x3ac26f837910de 0x16c417874b107e)) (q (w 0x300202dc2ad059e 0x230442d409f818e 0x128c21c84c2818f 0x23c40ca80c709ea) (w 0x53e19d8bee81cf 0x20cc0b482690fda 0x39c0b9c849109e 0xab416788f10056)))))) (q (q (q (q (q (w 0x27c39f40e79466 0x48204fc7410e9a 0x31c090c4f50946 0x1c44f340c78862) (w 0x20ac41889830fda 0xde416b80e1018e 0x3ac47881950b66 0x482063c2ad059e)) (q (w 0x31c41088350862 0xb3c07585b319fe 0x65404f80e7055a 0x27c0b9805b11e2) (w 0x654015805b1466 0x16e15688f1059e 0x21dc063cc09107d 0x14411785ef10de))) (q (q (w 0x2ccc171825d16a2 0x384253805b0226 0x3b4478802b05ae 0x20ca073c2ad059e) (w 0xac02d884f0d86 0x39c15682cf11e2 0x18740d782e280b7 0xcec33a89d70822)) (q (w 0xab40b4841304d2 0x21dc073c2d701c2 0x21c2090c51710de 0x23c40d188c1070e) (w 0x3b401581210a2e 0x23c40d182ad059e 0x28d441f412180b6 0x16c090883b1082)))) (q (q (q (w 0x65404f874a80b7 0x1d2a04fc05b11e2 0x1d3404f8121946a 0x53a02dc05b0e8e) (w 0x27e134851302d2 0x2b60bc80ad0465 0x3bc209840701cd 0x27c16840e781da)) (q (w 0x53e20980e7080e 0x5ce156886510de 0xa3c28d82590af1 0x9a427a84a30982) (w 0x216c43480370826 0x1b3460f417790e2 0x109435e887e831b 0x1c04001836d0b46))) (q (q (w 0xf9c2c2809f0306 0x63428b86750446 0xb442ec83110fda 0x144440409f855a) (w 0x275c20882e30333 0x145c33a86a90c3a 0x3b40d7c2d701c2 0xc8c188809f01de)) (q (w 0x5dc0b987ed0bb2 0x21140a7409f855a 0xab404f8849109e 0x151c21c81b4813f) (w 0xb4441081950986 0x6c427a82ad183e 0xd920a7c8350946 0x118405181738546))))) (q (q (q (q (w 0x185400b824f02ce 0x442e684310b8e 0x5e25181b109ea 0x33d441f85f705f5) (w 0x3bc00b88211666 0x20d4419814f01d6 0x38404f883b1082 0x1dda04fc32105ae)) (q (w 0xca4334821d03ae 0xbfc085868b0c36 0x8f416b80e10f86 0x53e61083a88147) (w 0x176419183110a06 0xb443ab823d0146 0xb5c07082ad0192 0xcdc0b987228147))) (q (q (w 0x18744eb829500d6 0x21bc2ec83110a06 0x3bc07680e70c2a 0x145c19085cd0146) (w 0x4416b80e1013e 0x186412c8b6481cf 0x21c42098269051e 0x19d2073c51701ce)) (q (w 0x53e16b80e1029e 0x19b417183dd0301 0x88c0a789d70cb2 0x176419183110a06) (w 0x28c077883f0fda 0x39c41d8841106e 0xb5c07082ad013e 0x1504281874a813f)))) (q (q (q (w 0x1304331851b04ea 0x101c3a18195034e 0x1cfc25184f50826 0x10ac39d40e78e82) (w 0x60c00b80f10b46 0x176418885030c76 0x39c13180eb0e96 0xc8415682d70e7e)) (q (w 0x144c3a687430e82 0x1d2a073c73d0e8e 0x1d1c3a680e715ca 0x53a02dc05b013e) (w 0x25ec55e409f8cda 0x38420981690a72 0x23c4015825f05ae 0x39e15682cf01da))) (q (q (w 0x22440aa89d70c99 0x35e419c831708ee 0xac16b80e10bc2 0xab416780ed11e2) (w 0x5ce3f6886e82ab 0x3b40738155157a 0x38447882cf0056 0xab412f851705ae)) (q (w 0x104c0b4831c81cf 0x97c16b80e1014a 0x110c54240a5855a 0x21ec4e684d102d3) (w 0xa8c1b2833711b2 0x99c0be86150e46 0x173433a8679193e 0xc8412f82d701c2))))))) (q (q (q (q (q (q (w 0xab4168851701ce 0xc8c43741778022 0x145c07380a502ee 0x4fc4eb868c82ef) (w 0x3b455e830f10a6 0xb5c070817701de 0x39c156825f0a2e 0x145c07380a502e6)) (q (w 0x2af43dd8876814b 0x3b428982d701c2 0x2d92073c2ad059e 0x39a0b9c6190efe) (w 0x5cc20988f119d6 0x275c281887681cf 0x5cc07384070076 0x29443884130a26))) (q (q (w 0x145c16b80e1055a 0x2af411f89ba814b 0x23c4167802b01da 0x39e16b80e1055a) (w 0x89c156825f01e5 0x15344cb41778a72 0x14b40c08b410a3a 0x38413381770bb2)) (q (w 0x196c33a86a905ae 0x97c29c82270cf2 0x38433a8a7d055a 0x36cc156825f05ae) (w 0x333a0bbc539044e 0x89c07381770472 0x210441b853904be 0x16c15680a51076)))) (q (q (q (w 0x23c409081a6814b 0x48616389a081cf 0x198c2898c2301cd 0x89c209897b0cea) (w 0x19e41f381210e86 0x14e40b9897b044e 0x1d0c39e874d0826 0x38402d80a50e8e)) (q (w 0x12c08e405b85ae 0x104423d81490772 0x2c2c16782b1126a 0x27c2025c6450826) (w 0x25ac4c1817d050e 0x1adc02580ed0822 0x1fac33e88b71b36 0x19d433c83e70c42))) (q (q (w 0xa1c2bc404b9616 0x11444fa84af0542 0x186c358867f0826 0x39e17887dc814b) (w 0xac58580a513cd 0x29616780ed059a 0x61c2d18a5d085d 0xa020bbc1a70cbe)) (q (w 0x15e42d1828714ba 0xa841bd84af095a 0x1c44c183b9009e 0x3b40bb8b0b014a) (w 0xabc16682cf0056 0x296209804b0bc2 0x5de29f847d0bf1 0x17840bb8c090149))))) (q (q (q (q (w 0x278c1e440a58096 0xb34015862713ce 0x14ba015c2cf01da 0xac0388983095e) (w 0x11f42cd85d9059a 0xbf420b827508ee 0x104c58580a50a82 0x166c46a80e6814b)) (q (w 0x104c0528ceb059a 0x1ec0178982814b 0x2ebc3aa8450830f 0x140c3f586b3116e) (w 0x14fc07385d90646 0x2942038b0b0a82 0x105c3f541b18826 0xefc07385d9139a))) (q (q (w 0x104c05284070362 0x6c617887d8814b 0x29628b805b014a 0x16c0dac2f10fbd) (w 0x1c41dc40a5814a 0xaa112c39303af 0xabc4b9820908ee 0x25ec146804b0bc2)) (q (w 0xae20982250a72 0xac1df831f1845 0x104c29c828d12f6 0x6d458385170362) (w 0x1f3a015c05b014a 0xac02d804b85e2 0xa2a015c05b113e 0x12fc015405b82aa)))) (q (q (q (w 0x10c41d840a58022 0x8fc2398bb0847f 0x20ba11fc9070712 0x294015823f1812) (w 0x22c40f183fc849f 0x3945d8847704ca 0x93c2ec8249086a 0x104c48385170ea6)) (q (w 0xac15c80851306 0x8fe11f802a83c7 0x21dc11f82ef1061 0x1d4c0f180a505ae) (w 0x125a052c02b0a2e 0x12fc00841e3950e 0xe1416585b8847f 0x11448c802103f2))) (q (q (w 0x2143a9843f13ea 0x1164b280ed1aa2 0x114127c9bf1055 0x3b413688490946) (w 0x1d4c6a8896512a2 0x11ec3f742658a2e 0x42409b819b1056 0x306413c822917ea)) (q (w 0x1f9c132817d0e46 0x21bc30a823f05ae 0x1734052885510e2 0x996008802b0ea6) (w 0x132402e848b0655 0xd1412789510212 0x1d4c28b87650fb2 0x93e1cf87d880bb)))))) (q (q (q (q (q (w 0x267423d8443003d 0x5f4391824f1056 0x1d9430a886f00ba 0x9940528871054e) (w 0xac3a985cd0a2e 0x29641f805d8022 0x44127c5cd0c71 0x128c3f3804484cb)) (q (w 0x2594076826d1066 0x2140a58d51106e 0x1163e788350ea6 0x6141e482c904e1) (w 0xfa403785d1102e 0x9b413280451042 0x35444b2814b01da 0x2142ec84350ea6))) (q (q (w 0x9543384045906e 0x6041b28655065a 0x235406183450452 0x1c6c41d88370bb2) (w 0x188c0cc81f884e3 0x17bc33c82cb0d56 0x317a0ccc7530f76 0x9c213ac27d1766)) (q (w 0x9c604281490212 0x9c407780ed0331 0x9943e782c50e5a 0x9d441b88d5008a) (w 0x44042883b0bb2 0x1dac5d0837e808b 0x11cc04b882107d2 0x26843e7852d066e)))) (q (q (q (w 0x13243b28539174e 0x176430a8275008a 0x20ec4208837014a 0x1d4c2e6808500ba) (w 0x1d2c022c0110056 0x1fe428e862e80bb 0x1acc33c843708a2 0x2a1423b847b0d52)) (q (w 0x104c4b588cd150e 0x141c39f40a58bb2 0x444e1870911de 0x19c20ccc7470826) (w 0x306432a82910616 0x66411f80b902fe 0x235430a8177014a 0x1d4c2e6805d0bb2))) (q (q (w 0x1cf43a682b90e86 0x1143a380110056 0x2a141d586788333 0x15fc2c989a10e7e) (w 0x14e4282897b00ba 0xae40cc84c904ee 0x1d0c39e874d0826 0xac3a980450e8e)) (q (w 0x75a015c0110b9a 0xb8c0b785a900fe 0x9a460f811301da 0x1c3ee882f055a) (w 0xbc400884131616 0x146c12940458056 0xe1c2f580a11046 0x33c5a985d70972))))) (q (q (q (q (w 0x170458585f308e6 0x1c6415182ad104a 0x44003832d02fa 0x1f3438c81db1762) (w 0x4428b8007104a 0x2d4c316405d82fa 0x104c15682690226 0x27432540cf8f76)) (q (w 0x182c25c80dd0142 0xcb4195855902e2 0x1c441a685c103b6 0x17cc23980cf0fa6) (w 0x23dc02e817d0a2e 0xbc45d8802b008a 0x1fc11787be808b 0x2ccc17180ed04ba))) (q (q (w 0x1761568c1f0226 0x2174415886f0362 0x1c2f980450ffa 0x27c2022c0110056) (w 0xb8c50c828f07be 0x44c59988dd1696 0x17544cd82ad0c66 0x104c3a9882f0fba)) (q (w 0x254a04ec0851306 0xcac07585590382 0x11cc050c4470292 0x2144c18379120a) (w 0x2164417809d1762 0xac003846b0be6 0x4402285170b9a 0xa2c0e381ae813b)))) (q (q (q (w 0x18cc28982ad0a2e 0x1f32067c4130492 0x145c3a980cf05de 0x254c3d881c081bb) (w 0xcac24785590b0e 0xbbc41288230946 0x14843dd80dd05ae 0x17cc4c18379013a)) (q (w 0x1734015800708d6 0x11428b80850ea6 0x3b463a409d8022 0x25944b5806f092e) (w 0x9ca037c7531aa2 0xde405040dd8f76 0x11cc249832f0772 0x26406640a1810a))) (q (q (w 0x2bc099829d0066 0x3361a6848f02e2 0x12540b7c4010036 0x1c8c06e87d90142) (w 0x20ac437806f02fa 0x11428b809d10aa 0x1734015800708d6 0x1c41740458022)) (q (w 0xe72050c011013b 0x219c1dc82ad028a 0x2841c787dd17a2 0xac20988f705e2) (w 0x66643780450a2e 0x2d4c33a837311f9 0x144c0d8c2ad0f76 0x1f9417887cd02e6)))))))) (q (q (q (q (q (q (q (w 0x8ba0b9c5171056 0xe8410383a50286 0x104c60183b908ea 0xbaa0e3c38f1616) (w 0x28644b6877d08f2 0x44c59987b5041e 0x71c3fe82f10fb2 0x6640b9838f0ed6)) (q (w 0x145c01580070be6 0x25620b9c011008a 0x58a050c0a1071e 0x2ec208ec003023a) (w 0x4741c183c1090e 0xf9c32186d50d5a 0xe343dd80cf0ce2 0x148413b89830d46))) (q (q (w 0x20ac20989070492 0x1812067c517010a 0x1bc48484090926 0x1d4c05080cf071e) (w 0x17cc022851702e6 0x116008802b000e 0x307c089866d042d 0x20843f4804b055a)) (q (w 0x1212050c011000e 0x113c202840b0852 0x97403f83b9126e 0x2ccc07681451222) (w 0x2840258c1f0226 0x1fa441b883b0be6 0x4401580071042 0xd342c040a1808a)))) (q (q (q (w 0x1c6c042814b0212 0x3b46ae8180819f 0xab45dc85d507f2 0xe2c202890882e7) (w 0x148c31783cc8333 0xcbc4848c310722 0x199c32a86a7010a 0x6040b786530da6)) (q (w 0x1f3c38d883b0be6 0x33c29087e902e6 0x2840cc883f0e5a 0x20ec01580071042) (w 0x4a2050c011008a 0x8bc56e842911aa 0x2ccc10789371106 0x12c067c38f0226))) (q (q (w 0x1fa40038821107e 0x4a6008883b106e 0x5be1c78d351105 0x11401581290141) (w 0x249c21483fc8253 0x54126417382c6 0xd1c229849d019a 0x7c23981730212)) (q (w 0xde441984010816 0x336429081991212 0x33c3e781290a0a 0x13241c78af30e36) (w 0x1fa4410883f0142 0x1c022883b106e 0x11600885cd0056 0xbc439985130bd1))))) (q (q (q (q (w 0x244b58ba50be6 0x1d1c20988cd0e86 0xac003873b0e96 0x286022873d0022) (w 0x2d4c291827f0af1 0x77c2f38ba50f76 0x144c2f4865702fe 0x227c2098009055a)) (q (w 0x1cf43a387430be6 0xac003873b0e96 0x28602280a10022 0x113401d877511e1) (w 0xcc403a811506ee 0x92415685130c66 0x148c33b40758826 0x194c36986551862))) (q (q (w 0xef41c58d64819b 0x33632a86a7019a 0x334250817f11ed 0x104c3a586d90a42) (w 0x243a180070e76 0x1d1c05080110be6 0x286022802b0e7a 0x3541ca87f50955)) (q (w 0x1adc0c883fd0d52 0xa61dc80290d76 0x1340f9808703a9 0x14f434480bb09b2) (w 0x15c42bc8597045e 0x148c4d48b410f76 0xe3c55283b90052 0x1d2c36c80a10dce)))) (q (q (q (w 0x1d0c39e873b0826 0x1c02280090e8e 0x53a014c0110056 0xae45e80c9064a) (w 0x1222022c2f10fa5 0x72427b40878186 0x4fc48882e10dba 0xab41fc808701da)) (q (w 0x2ee08e81a68143 0xff435d8c15076d 0xdc4088841a8193 0x33e2ec88d51a1e) (w 0xb3a06ac8a7102d 0x50407f411d8bda 0x4a6330802081ff 0x2732050cd170141))) (q (q (w 0x5063f5887b0af6 0x246c0c0840d0769 0x22c443389cc82e7 0x2e8422188e91302) (w 0x646061838f0702 0x16843dd8b5302e9 0x3bc1d080d10192 0x110c0c886bb0792)) (q (w 0x1dac1c783811742 0x18d422283b68193 0x41b680270b46 0x98c15685850306) (w 0x64645e85030cd6 0x71e3938631105d 0x6ae0be84150355 0x2b3421885c7017d)))))) (q (q (q (q (q (w 0x20fc4178b5d0d6a 0x21640e380810172 0x1c41240b98052 0x192441840bf90b6) (w 0x1f3400387de838f 0x52c34083b683af 0x27604e887683b7 0x21640c680ab0fb9)) (q (w 0xa442c84f9107e 0x297c5f340ab8172 0x2ccc1f583370b5a 0x153c2e084f90ace) (w 0x18c1f941df90b2 0x139c44385ad06aa 0x77c3ee81dd0032 0x13e443b85c10a9e))) (q (q (w 0x2e4055843f10b2 0x354412840198052 0x1b844b380850ea6 0x90c00d4063833a) (w 0x1fba0eec0290157 0x1d4c156811307f2 0x3e400980e883bf 0x14c408484330582)) (q (w 0x253457387ef0042 0x79c0fc81950336 0x128c27882030386 0x11ec04287530ace) (w 0x3a60b187ee8027 0x3a4088813f01a9 0x4c426819d00c6 0x11ec48e81df0fba)))) (q (q (q (w 0x216404287530ace 0x2e400c8029107e 0x259c0e1893a8027 0x213423985ad0b62) (w 0xd5434f816117ce 0x21dc2a7856714be 0x64014823f05ae 0x4e05c801310b2)) (q (w 0xfc42a484770ac9 0x662ec896b14d2 0x18e14d84611419 0x1ae435e83c510fd) (w 0xc076802a8173 0x88c0c185a30172 0x1bdc46083230a06 0xc443f682ad0526))) (q (q (w 0x115413340d58bb2 0x6433686f70df2 0x3e62ec83110fda 0x28e09f80a31181) (w 0xee454283db07e1 0x1c040a280510886 0x10741f3802b029e 0x58c44889110672)) (q (w 0x354051c0f90146 0x20d43e987ed0622 0x58607085d910a2 0x28a06ac69101a9) (w 0xc443f680d50d22 0x27a051c0e10bb2 0x229c015409f896a 0xedc25489ac8057))))) (q (q (q (q (w 0x2e448880510b46 0x3bc076813f029e 0x27c0c080810056 0x88c33a87010caa) (w 0x20cc3dd83e70ce2 0x1fb415681610156 0x208441b85d90622 0xa400985670146)) (q (w 0xc942948c008057 0x27e318871080a3 0xfc2051c7cd003a 0x27a05cc6f9150e) (w 0x18740a5804f1a5a 0x3bc07680b90822 0x17644b58a690146 0x1f342b380e10e56))) (q (q (w 0x13c0be809e809f 0x58401587cd0f9e 0xbc400980290ace 0x13e05080f88057) (w 0x14643a988510fa6 0x1d4c027409f810a 0x13e34880850a32 0x6746cb87f90281)) (q (w 0x1f42051c0850a32 0x1cac3e680a30156 0xa42b3809f009e 0x20ca027c02b0026) (w 0x52c076826d0156 0x1f3c05089651aa2 0x13c41b88351042 0x21428c87530052)))) (q (q (q (w 0x7ea027c02b0026 0x27e2ec89e5186a 0x27c28c87bb0281 0xb5c04fc567010a) (w 0x13c39580290026 0x28e4263402b8056 0x4ac0d6853100d2 0x196c0388172809f)) (q (w 0x246403f8481186e 0x2444074841d0c46 0x20dc07780ed1a1e 0x1fb40898b330622) (w 0x1fe2ec818d183e 0x17c27482050269 0x14dc38883370212 0x2dfc566887b01d2))) (q (q (w 0x1f4c3e784f908f6 0x4c014856700fe 0x384015843f0be6 0x14345bf883680bf) (w 0x17e178805e80ff 0x17c03f80dd013d 0xae014802b0026 0x294c41886310e51)) (q (w 0x2040d5405f854a 0x2041a7805e8103 0x13e42e384310156 0x1c4208567038e) (w 0x17e0088567038e 0x204427819d0cf5 0x21a42e384310156 0x2142b381c7000e))))))) (q (q (q (q (q (q (w 0x1c420801100be 0x4c0148567038e 0x17e008802b017e 0x27e41080071081) (w 0x21a4404805d0369 0x1fc402e80448143 0x178c529404590a2 0x17627c82a510d6)) (q (w 0xac00980450052 0x4c050805f087e 0x63a022c05f0056 0x79c2c640a1833a) (w 0x2534298812d0042 0x213c25184f115ce 0x5f43dd87e70142 0xdc06e806f0fbe))) (q (q (w 0x2142b388691082 0x286082802880df 0xac02f80fb00de 0x4e0148013008a) (w 0x38407982670ca1 0x18740f1402b85ae 0x12d44b5802b01da 0x57c16b80e104be)) (q (w 0x2c52015c2ad093e 0x229c4fe88b7045a 0xab4079839d059e 0x2b2022c2d701c2) (w 0x70c031804f06ba 0x1c9c26884730212 0x35e417082df0642 0xb3c00e830b044e)))) (q (q (q (w 0xab412f80f3073a 0x13e01484ff0026 0x3bc16b80e10d1d 0x4bc065405f81da) (w 0x23c04980210036 0x82c09a405380a6 0x244419b81c300a6 0x17c35a813f1122)) (q (w 0xa415284ff009e 0x68c5f188f0809f 0x4fc4488339157a 0x57c02280ef01da) (w 0xab412f849f0056 0x2132015c2d701c2 0x20bc009802b009e 0x27443280e7107e))) (q (q (w 0xc8c0aa402b8022 0x13e1568c12808b 0x168c02fc42d02e9 0x1f142c2849f1566) (w 0x1764580804f02c6 0x18e156825f0fda 0x1024037c7811359 0x50c1b687570776)) (q (w 0x13c133806313ae 0x1fb4156825f0cea 0x1a4402285d91602 0xeec206806e811f) (w 0x50c0c0836d0eae 0x18c32d826713ae 0x97c06186790cea 0x176458087ed055a))))) (q (q (q (q (w 0x18c3dd804e80c7 0x1fb4580808f106e 0x18e2ec82ad04be 0x102429382250175) (w 0x198c43d8a85135a 0x19e433a87eb0c4a 0x1be47480c30e56 0x1f4427f82e90981)) (q (w 0x1bc098849d093e 0x522037c5d9032a 0x19d4312841107ae 0xb442cf81310cf2) (w 0x1ba047c72b0dc2 0x18c2ec808f05e2 0x23a406180290ace 0x752037c02b0026))) (q (q (w 0x2c1b784d90262 0x30c474806f06d6 0xac031872b0bb2 0x1be01485670026) (w 0x188c43d839302d1 0x3402047c6790fd6 0x24e204896b1236 0x263443384770bb9)) (q (w 0x17640498545139a 0x23c2ec8b4e8127 0x3bc39580930f76 0x18c0378b2701da) (w 0xa42b380130056 0x4c2b380630096 0x2a7a025c0290056 0xeec20485c30a56)))) (q (q (q (w 0x1ec3ab86f3156e 0x30c55e83e706da 0x22f4131823d055a 0x8cc6c6846280c7) (w 0x130418685310a8e 0xe24427849d09fe 0x136c4be84d5066e 0x9540e8861911b2)) (q (w 0xec084810b00c6 0xab443488090862 0x6542b381c7000e 0x22f41908263047a) (w 0x71c00388410022 0x75a037c0110ace 0x44037808f85e2 0x25ac37782b680df))) (q (q (w 0x4fc4eb8c0b12fa 0x2af43e281d10c32 0x1eec15680ed01de 0x210404782ad16a6) (w 0x1c404886900de 0x159c015804b038e 0xae00880130052 0x10441c983611101)) (q (w 0x12e33a86ab0c46 0x1aac31183931101 0x12e025867880df 0x23e413800710d1) (w 0xe3c6be80c901cd 0x199463040938842 0x1d84311859f093e 0x51c0a6811100f6)))))) (q (q (q (q (q (w 0x22f2051c76b18de 0xab408982630f86 0x219c03140ad81ce 0xe3c6be876b1666) (w 0x124c60682d080c7 0x1ec1db83b9005e 0x1c444040bb871e 0x197c33286170d56)) (q (w 0x249c026850880e3 0x167c2d0878909b2 0xe3c6be81a705a2 0x2ec0388325009b) (w 0x30c03184d312b6 0x35f43b58567015a 0x18e0518093071e 0x22f40b1823d0f89))) (q (q (w 0x35f43b5811304c6 0x1362051c0c3071e 0xc942cf87890a12 0xedc01782d305a2) (w 0xe3c6be800100f6 0x22ec08e407b8186 0x1ec038804d064a 0xe3c06180a309a6)) (q (w 0x18c41f404d8ed6 0x1360498567009a 0x219c21484d705d5 0x83c49b888312da) (w 0x1dac1c781131666 0xf9409282ea80c7 0x249c4b6859d0852 0x1c63b5838f1106)))) (q (q (q (w 0x44407f845506a5 0x134077806300e2 0x1361c785670126 0x75438088e90a95) (w 0x312406182610cde 0x2c6458e878909b2 0x2c1b7818b100a 0xe3c6be804d0786)) (q (w 0x4c01485670056 0x72c6bf87648017 0x95c0598c228057 0xfe45fa82d3055e) (w 0x132c3d0404d8336 0xb3c0cb82311846 0x27d415886e101b6 0xac3958149009a))) (q (q (w 0xe4c04281650ea6 0x7ec26889cc809b 0x30c25e8a570fd6 0x1d4c015872b009a) (w 0x18e00e808502ca 0x295c2cf8853059d 0x308a03dc1cd0136 0x1ee03d87af10a6)) (q (w 0x24e0cb80b317e9 0x124c03d80c31289 0x259400e80631212 0xac39580930292) (w 0x18e04281650ea6 0x1ebc167859f0135 0x60405e81fa80f7 0x1ab42d1865d099a))))) (q (q (q (q (w 0xfe444c804108da 0x150c157831310a6 0xa7c4b282311846 0x1cac0b2807b00c6) (w 0x2140a480930056 0x245c48483d10ea6 0x1e0454f4041809a 0x1b6c2a184830782)) (q (w 0x19e43f585fd0bf6 0x1ec02083230bb2 0x1cac0b2829f00c6 0x2140a487530056) (w 0x1dfc1b940418126 0x6a026cbbd178a 0x1340eb8063852e 0x24c042801d0e52))) (q (q (w 0x30c0e38007011e 0x442b38041013a 0x1040e380071082 0x4c01480110ace) (w 0x1904144401d8016 0x10540e683610a9a 0xabc24d89f503b6 0x5944a8804b12d6)) (q (w 0x1d4c015872b010a 0x12e4ea81bc8083 0x17e4026c6bd0b45 0xa240fd84d1099e) (w 0xe4c22a800f0cfe 0x1cac02585e1055e 0x21407780ed02ca 0xa240e6400f8ea6)))) (q (q (q (w 0x1a9435686170d0e 0x124c42988c51102 0x12c157800f1212 0x3b4077804102fa) (w 0x1d4c395808502ca 0x19e44b3806e801f 0x3bc042875313aa 0x3c41f404181da)) (q (w 0x59402087bb0ace 0x292a007c72b010a 0x1a642cd888109a2 0x2d2c22a82cd0d5a) (w 0x1d6c0fc83c70472 0x8640cb85bb17ea 0x1d4c01580ef001e 0x2aba007c08502ca))) (q (q (w 0x1a944b582890706 0xbfc09f877f0cfa 0x1d4c5e38735178a 0x42015c0ef010a) (w 0x18c3944041813a 0xac0eb85cb0102 0x71c00384311082 0x44007808f0ace)) (q (w 0x1042f682cc8057 0x65c2dd8bf50472 0xa400e800f0056 0x3e00580850026) (w 0x7c23d80c9107d 0xf643a98cd907a2 0x761c78d7d1212 0x1e0432e827b0401))))))))) (q (q (q (q (q (q (q (q (w 0x13743798bf50186 0x159c41f8a9f1b0a 0x121404983d10ea6 0x25940498493053e) (w 0x33641e8801f1296 0xe3c6be890907b2 0x3fa00fc753003a 0x1c400f80ef0372)) (q (w 0x24241ec83d1003a 0x1d4c007838f19b2 0xa42b380130016 0x18a2007c74b0017) (w 0x328c1dd80e506f6 0x1142009c4150bb2 0x36c2d184ad084a 0x4c03686350c3a))) (q (q (w 0x64453817f082a 0x1acc32d87010e7e 0x19e41f380ab0cd6 0x30c2ec83110a06) (w 0x1d0c0048567001e 0x1d3413188bd055a 0xbc43998011000e 0x2c01487410e76)) (q (w 0x98a00ec00b0e7a 0x7400fc8bd047a 0x7600582f10e66 0x1b40788c210569) (w 0x640bf8013004a 0xf9c31f865b0e02 0x1cfc3dd80090cf2 0x743a185670156)))) (q (q (q (w 0x1d3400785d90622 0xbc43998011000e 0x2c01487410e76 0x1d2a00ec00b0e7a) (w 0x1ccc003874d0fda 0x7400882f10016 0x30da00ec00b0e76 0xa54363848108f6)) (q (w 0xf8c14c804702ae 0x22f40c881a50cea 0x176418882630186 0x8ac1b68b868057) (w 0x162c6bc8cfd0b12 0xc44156847b16fe 0x159c015873d0bb2 0xa43a587430012))) (q (q (w 0x2c44f800b003a 0x1d0421f805c8057 0x7600e80290016 0x743a687ed0055) (w 0x76005874b113e 0x244426884090231 0xae08d83b70776 0xc000836d004e)) (q (w 0x17c31140278012 0x127c0af8ab30b46 0x19e432180270b0a 0x2413180c30ce2) (w 0x9e2ec8b9b055a 0xc1b680250055 0x5a44c640038012 0x3642d184cd099e))))) (q (q (q (q (w 0x9615685d9056a 0x9407880010005 0x2411186790c7a 0x180c17040019736) (w 0xe15683390ff2 0xc33886430001 0x1d345cd8743004e 0x74005873b000e)) (q (w 0x3c005873d0022 0x400588a08003 0x9624f83408003 0x3c013c7ed113d) (w 0x4439d80070e9a 0x1592000c0010016 0xe3c221838106fa 0x1d0c004889f1742))) (q (q (w 0x2c00e80010e96 0x4540df8d108057 0x2c31b834d02de 0x1844152801d0002) (w 0xac3a6889f0052 0x1d2c013802b8016 0x68411540278016 0x18dc00f88f1022a)) (q (w 0xd340b7889f064a 0xac013874d0c22 0x2c00e874b0052 0xf542f840018002) (w 0x232a00ec4090766 0x1d0200fc5d906b6 0x4a013c00b03ba 0x1bdc00c817f0106)))) (q (q (q (w 0x345c33886790caa 0x4e0ce87f90012 0x17644f28c3511c9 0x1fe400981410057) (w 0x159c013873f033a 0x1c3a687430052 0x44005800f0002 0x2013c00b0e7a)) (q (w 0x21ea020c011049e 0x25c239898d006a 0x1324003874d0e86 0x1043dd8733068a) (w 0x1cec00780270002 0x1cca013c00b0022 0x17fc664823b075e 0x1c3a68027001e))) (q (q (w 0x44000800b0e76 0x1954041817e801f 0x125c2c486711336 0x24f423d8b7f0f76) (w 0x3c3a5873d004f 0xa42b387430002 0x9142c840358016 0x1d2c01482e70a36)) (q (w 0x11cc39e80010016 0xd3427d86070e7e 0xa42a7886b0c22 0x106007800b087e) (w 0xac4039807d03b1 0x85428c85ff0476 0x1d342ec80350496 0x43a580090082)))))) (q (q (q (q (q (w 0x19e201ac00b0e82 0x22c2020c93d0f76 0x38c1fa808302ca 0x1fe40ba40478886) (w 0x1adc0208047033a 0xe3c5d083810886 0x7c04180e28083 0x110c02080250a32)) (q (w 0x7e1c78ba10702 0xd400f80a10e99 0x1d0c000800f0e96 0xa42b3800b0012) (w 0x2e17887ca8003 0x208a007c1890099 0x21c2012c84f000e 0x207a014c82b000e))) (q (q (w 0x122c6734035800e 0x11e000881c8083 0x2b943d880171021 0xc8417885f30ace) (w 0x12e3188818802f 0x5f438b8067002e 0xc4445e850304ce 0x20542ec82f10f96)) (q (w 0x4023880d1026 0x22dc12d89ac802f 0x1854570404d939a 0x442f985cd0ace) (w 0xcdc38b82a30096 0x53c14a810f00d6 0x1fb44068813102a 0x3bc2ec8311008a)))) (q (q (q (w 0x2c0008047002e 0x30c0fe40178002 0x28d458687f88097 0x33c15d87eb0d76) (w 0x172458988d502ee 0x21ec02580ef0bb2 0x17603f893d08f6 0x11ec07286831725)) (q (w 0x17c3dd86a080bf 0x21ec2e4804b00ba 0x63423d893d16fe 0x176400b8b1300fe) (w 0xd44064017808e 0x4400b8001006b 0x97434881b080bb 0x2ccc08980ef1222))) (q (q (w 0x1740058c1f0316 0x5e0008047002e 0x1d5c0af808b010d 0x5f427f8811093e) (w 0x13c09082671032 0xf9c33a82d701c2 0x2054310862b0cf2 0x1fb402282ad04be)) (q (w 0x4d4102805280bb 0x83446c4053854a 0xcdc4e6887b13fa 0x99c0be871700a6) (w 0x65402e81211032 0x88c1f3867904c6 0x203440a804f0cea 0x97c2ec82d701c2))))) (q (q (q (q (w 0xd402287ed055a 0x11c00b800b0022 0x140c460404f8002 0x79402580ef0c3a) (w 0x11ec48e887b0b92 0xd9c589807f127a 0x187434d40538bb2 0x144411087c7067e)) (q (w 0x83c599818b0362 0x7440e982ad014e 0x2c02981131222 0x40238017009e) (w 0x11c448e81528017 0x5e23a84290bb6 0x52c1cb859d1915 0x24ac5e68b4b01a2))) (q (q (w 0x3252027c0ed01de 0x32944b68b4b184e 0x4fc50c80ed01de 0x4407404f809e) (w 0x4441cd400b8016 0x11fc2148d0f0892 0x361c281405d878a 0x21c0f884f280c7)) (q (w 0x1ae3f5804c80cf 0x11602d804500c5 0x1764580806704c5 0xab41fc87ed1a2e) (w 0xf1c45b812280b7 0x5043f582090d9e 0x67401580510ff2 0x122c00d402b8bb2)))) (q (q (q (w 0xac40880ab012e 0xd143f088151032 0x1eec035402b8f96 0xd92028c5d911aa) (w 0x9d419689790452 0x159c30a805104aa 0x1f2c09b83450056 0x20342ec85f30b9a)) (q (w 0x4440a87e1101e 0x1fb4022805a8057 0x203c01580459a2e 0x11c00088150fc2) (w 0x1acc02e402b8016 0x17c2e480b90aba 0x24f45bf847b00a6 0xa4460c40518bb2))) (q (q (w 0xc6430a830b0e2e 0x1442b388d500d6 0x11443d87cb0096 0x2c24407893d08f6) (w 0x17cc2ec802b00fe 0x11c00880010b9a 0x401a802b8016 0x166c46a40458022)) (q (w 0x17945ca404b9992 0x7842c140518206 0xcb41af80210aae 0x540f680510fce) (w 0x207c40c86ed069a 0x2c00880010b9a 0x15ac2f840158056 0x12c13e815b009e))))))) (q (q (q (q (q (q (w 0x13c4ea81fa809f 0x13e626819b0096 0x193c2f580171791 0x166c2cf88630446) (w 0x7ea00bc6e70096 0x43430e89d5110a 0x7da028c0b70292 0x6a029c6e1195e)) (q (w 0x16e2e08cc708b6 0x3b40a287bb009d 0x191c02d881312b6 0x13e40a834d0fc2) (w 0x182c3d880d70041 0x6c2ac848f0b0e 0x16e3f385c50946 0x8467f813302e1))) (q (q (w 0x6540218a190686 0xb44034814303ea 0x10e1fc87e700a2 0xb2c4ea875b00a5) (w 0x5c1fc804301da 0x1f2c02d88130a0a 0xd3402783230732 0x191c408817d0e2e)) (q (w 0x207c407846b0a42 0x159c02588150fc2 0xac022843f002a 0x442e680470016) (w 0x439c400b8002 0x2a044c340018016 0xb3a005cc17178e 0x409e82cd0bbe)))) (q (q (q (w 0x5e1568117002b 0xae20a80770775 0x4f400b84b71a21 0x2021c6370002) (w 0x14e400580458602 0xcf424580488017 0x2164023cbbd066e 0x119c0008127008a)) (q (w 0x11c022404f8002 0x5fa023c001024e 0x137c00c83791956 0x19e4338865b0dee) (w 0x204c428851f0f76 0x17fc09e8009008e 0x6600080451a2e 0x2ef419b843b0679))) (q (q (w 0x640008127008a 0x159c00c8835008f 0x66027800108ce 0x122c67f823509bd) (w 0x44003813d067a 0xcdc01284670002 0x2f1c5de874f0212 0x400c802590b6)) (q (w 0x440228007087e 0x2164005886e8033 0x2c023404f8032 0x137c4d388348017) (w 0x409e851f02a2 0x49c00588551026 0x119c00c8001009e 0x10fc00080250002))))) (q (q (q (q (w 0x2e0088045000e 0x1241bc8a8d112d 0x3f40a8806909be 0x4093800b0f96) (w 0x122005c00108ce 0x10c42e38127113a 0xbcc00084670016 0x1c84131400b8002)) (q (w 0x35e42c5800511e2 0x409e8a1708f6 0x11468b82ad10ca 0x21ba002c00b105e) (w 0x660028877020a 0x7c458a84451209 0x189c13184ed030a 0x236444889fb0456))) (q (q (w 0x24147831d177a 0x285c4328001027a 0x104c3198513055a 0x17040ae4025808a) (w 0x7c442c84a316ca 0x10c488884d03de 0x9400b8d1911e2 0x11400c881d0826)) (q (w 0x1443b800b105e 0x13ac00040058fba 0xeea002c0050016 0x26b42958d8507a6) (w 0x40420f8758802f 0x5fc4b585bc8033 0x196c37580170106 0x243dd86790c42)))) (q (q (q (w 0x5e0228001027a 0x196c090817f0149 0x4f4004867907ce 0xc06140258002) (w 0x4a001c001027a 0x409e80170e9e 0x4e0228d170bfe 0x104c41185070049)) (q (w 0x20340098ae502ee 0x17fc68b85d90006 0x2c4138011008a 0xab42ad803a8027) (w 0x224414a8014802f 0x1eec1b94015855a 0x1c6400b8015802a 0x209c2ff85cd0612))) (q (q (w 0x1140e3880d1062 0x192012c0110016 0x140c01d82950c8a 0x208c68c84ed06ea) (w 0x20342098633004a 0x4c41881c7069a 0x2c000813d104e 0x4e02285ff055a)) (q (w 0x286422780e50f65 0xf3c30e87d705ba 0x1fc001858b0cea 0x2468b8baf08f6) (w 0x285c2ff8001027a 0x207a001c045055a 0x20640098003020a 0x1fdc0158a56804b)))))) (q (q (q (q (q (w 0x4545ad83cf06da 0x2419185030076 0x17fc1568001027a 0x1142ff8015008a) (w 0x26dc01f402b8006 0x7ec041817f12d6 0x189c30b82590ca6 0xc544f988d90336)) (q (w 0x4f4004802b038a 0x1141568a170002 0x5a012c013004a 0x1fdc40f89c9069a) (w 0xec5ad8115079e 0x17fc15680090a06 0x11401280750ace 0x4c0008003027a))) (q (q (w 0xc02285ff002a 0x27cc04440158026 0x71418a81fb0832 0x409e827d0c66) (w 0x5402282ad142e 0x409e802500ea 0x560098003008a 0x145c3c4886b10a1)) (q (w 0x143c43488f9102a 0x4c00180150a1a 0x2c27580450016 0x9a001c0050002) (w 0x4f4004801f169e 0x1f2c2ec80450002 0x1f343ea800109d6 0x4e002800b0006)))) (q (q (q (w 0x4c3ef81050fb1 0x356c05240138006 0x11ec5be81770b92 0x4f400485d9127a) (w 0x11436c804b0002 0xa740488094802b 0x1242c080af023e 0x27e45d884730002)) (q (w 0xc2438880150fbe 0x1142e687d10f96 0x4c3e687d5000a 0xc005801109d6) (w 0x1400985210002 0xbcc0004003808a 0xe2c780018006 0x295a002c00105f1))) (q (q (w 0xaac04082df0672 0x2a408382d50b56 0x5940e5843110ca 0x2f144f68237032a) (w 0x159c41f8001010a 0x2c05588588017 0x274417874b103a 0x6ba005c0050006)) (q (w 0x20fc4f68283030e 0xb6419d881d06ae 0x352c11384b30216 0x4643784c90a72) (w 0xd2401981e919d9 0xaf4330829d0042 0x4e054848b015e 0x10c42e6801b0c2a))))) (q (q (q (q (w 0x42e382d7000e 0x128c40e83090e4e 0x2c437801110b2 0x2743a585cd094e) (w 0x1ef40028003105e 0x33dc41f400b8002 0x1394278886b10ee 0xbb43ee82f9103a)) (q (w 0xc3a5800b087e 0xcd418d40118002 0x70400d85b70422 0x260c2358379087a) (w 0x1f740428bb901d6 0x173406388770b82 0x2074272801110de 0x1d2c21f82f905da))) (q (q (w 0x20fc000800b0006 0x4600187388017 0x10c41c285470251 0x245c0978a9a802b) (w 0x10c41bc8547002a 0x1d9c43940158b8e 0x2882005c0010016 0x43b340178b8e)) (q (w 0x840588232803f 0x11840db808d02f2 0x118c19a82d50b4a 0x11cc1c481090556) (w 0x21ec2b182e505be 0x2a4083800b0862 0x9600081cb057a 0x4005833b138d)))) (q (q (q (w 0x940558740804f 0x1cec000858f004e 0x1cf2015c0010b1e 0x14940728afd08ee) (w 0x305c29689871682 0xb5c0708ba70a72 0x6a01fc7430bb2 0xacc1708109002e)) (q (w 0x10c416b80e1009a 0x26b43db8bb08087 0xae40bb80430672 0x1d042ec82d701c2) (w 0x1cf439c800b007e 0x163c39d802b0e8e 0x44e5402b8002 0x163c005873d007f))) (q (q (w 0xae00280010056 0x19dc00e83ed0bd5 0x219c2cb854b0dee 0x11e423a85631412) (w 0x72c5af838f1366 0x7600082d701c2 0x10e4a7899105c9 0x11600081b71299)) (q (w 0x1d02023c00102f5 0x1d0c2b3801d10d6 0x763a680070e76 0x28246b385971235) (w 0x3841c78b5f154a 0x17d2024c41305ae 0x1b641848049019a 0x4400e87470826)))))))) (q (q (w 0xb5c07084a70e7a 0x1c39d800b0e86 0xc3a4802b0e9a 0x7143a2401d808e) (w 0x14ca015c2e505c2 0x42da8107066a 0x960138024808f 0xd405580499026)) (q (w 0x3a025c819101a 0x21ec2a486f70dc6 0x3e2ec80b5139a 0xb6c0e581c5017e) (w 0x52c069857d05ba 0x21416b80e112ca 0x4f8002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,153),(2,40),(3,17114521721),(4,548888),(5,1876092),(6,2040039),(7,1416267479901416033101646944355083239741865992),(8,589848),(9,23386858726812390656271160212633111539608268996649),(10,69823915659912820493197337),(11,1040449725517127830),(12,8892294510615016308822),(13,206),(14,136354810224664),(15,249),(16,9798992004),(18,8449577129504760324137),(19,125902604722231),(20,1080933187922559062),(21,122105418770074589490126870),(24,8412152194057900466201),(25,936845489248256133),(26,69277353427016),(27,17047003262),(28,999893685343649912),(29,38085074302354262623354902),(30,572025879736803407),(31,69827377766487),(32,968387732090044561),(33,609138438938087789088779722774),(34,127558718603397),(35,131957302010083),(36,69521684204970680225554473),(37,69215467789453800061198377),(38,38388006967742992321331258),(39,313080549209146416533789466441157974425625),(60,3209981193195998093317),(63,69827377848407),(71,69277353599062),(76,684622468900487209),(79,69277353508950),(84,1548340),(85,132506655170775),(90,572025877454987272),(95,1035897191648772182),(96,10268442711),(98,1148554258850807928),(99,572025329980989513),(111,4685972942113311342617),(112,1491011),(114,69827377619015),(122,1416267480067650637452562045243227398650388521),(123,1148539960636350516),(125,132506587218022),(128,114361021636744),(130,2089201),(131,1220660),(156,17593863946245),(178,572013780679335944),(182,9076798001593970188423),(184,1148531717184864401),(187,572024230469443663),(201,136347495350324),(204,4169356017261548478489),(207,778592301538894886786583903855441671859618260441345703942),(212,88255274414892394825711620),(217,125905692565556),(219,125905155432500),(221,171521090464356158835883649262087309901865),(224,138003206406292),(227,117656200806486),(231,262462028929455148593148272647),(235,819724409534857270),(245,100059182432280),(255,11419241678048069227707105895907836016573307756569),(265,1117024664621449257),(269,807162900397206027469699883031),(271,21104030011616605038868587772683673625),(288,8389607469),(291,140753394712749),(292,563012081197359145),(309,38387305766268418042265644),(311,311995045965313446489771810852),(314,4686022496002326732808),(334,122057670140046),(336,436889297707253777),(350,14429610036),(351,463904300683681833),(353,55529901105197),(362,846774597487591476),(374,1499188),(387,38085074275327716654104598),(388,9150616447001911697425),(397,140199410892852),(407,360328106927792153),(410,1031422182813761588),(424,1062975421308510260),(436,32039854985043498058162180),(449,1459221259950268420),(484,15053020595190753755202),(501,609138438975003871652071530521),(510,262473514794756239832709087236),(531,26296830048979516374818820),(538,4612235519709502054408),(541,14967038048),(555,69825498570825),(558,72544109497576520995094580),(559,8321925144),(560,1564844),(564,572025879267098676),(567,1085494519158644788),(578,311992929976338370547801489474),(600,279806489139381418888288976900),(624,68727664943205),(625,1044961018638082147),(626,69519949801178195271426073),(628,1071984270166769830),(642,1117024664621465641),(662,38388006967750141965844546),(665,16108069036),(682,4685936913316292403225),(686,277332120254960645426268094510),(698,20771479608898944900295780043164295193),(702,2028404385075001378344305879605269),(711,1253428),(714,14362083352),(723,1148548762098712766),(740,563017030140936269),(743,4990062092083231730089518810169369),(745,309519165886738179041609826308),(768,125351036878872),(779,1751936540138848260),(813,3318049),(816,1040453574143393927),(824,1769972931565568044),(827,14499618272979467206722),(840,1024107),(842,3350845),(855,68916741657343986374942862),(859,14942340130748496445506),(860,1787978535861379090),(864,32038821863774984626946052),(867,563005483926495240),(872,277331515718263861816842534956),(876,508960090314432585),(879,4990022472863264430258460295430169),(886,17114734799),(888,77078245480485829243027542),(894,572017632325853206),(955,33539064520742),(957,97867541938228),(959,56628540219439),(962,1049457474527338644),(1015,2576143349063638848935083852873732),(1077,1148550411634647254),(1085,69827377741886),(1098,26296424220595049344319492),(1100,262472306053458114634320543810),(1113,309519165960606218480674742280),(1115,69825498669118),(1120,8523849788),(1123,9371909869178868383886),(1134,391843405828882440),(1137,1080991469287522500),(1143,563012082606932016),(1146,563012082606768164),(1155,4169401049959085973529),(1159,1117010915222388856),(1161,4685909891719534927897),(1165,68727664648261),(1174,8707709976289488437393),(1176,4686036002956273967156),(1187,423386197419933721),(1189,3800421132487614603289),(1190,1044961022799282309),(1199,1085481871016599694),(1201,563009330539249708),(1202,328785314934104084),(1208,140201625510042),(1210,454909196996255749),(1217,508960089106317320),(1238,8523849836),(1242,17614339972782491715439018332471500839),(1251,572025876381073454),(1254,69827377872958),(1260,9445579712296412626993),(1270,3800358072196287201305),(1276,12818825270),(1278,34088551653395),(1283,76775275615304244483399705),(1287,136354408882296),(1292,53332421566486),(1303,563012082607079492),(1309,486444287844851717),(1322,2576143350271125651360332959236112),(1333,16108069005),(1334,563009333827764284),(1343,140204377366648),(1347,119688342092277903713206338),(1359,8389492827),(1389,14647174208971610841094),(1406,2576128490155799620174094440783916),(1418,441397847553171511),(1443,423386197889835030),(1467,1153061699789250623),(1491,572025879736934462),(1495,572025878663061566),(1498,1148550411634647206),(1500,3210062261837581459476),(1506,463901001410486280),(1529,463904850170945558),(1540,572019281593294921),(1544,4685981958111477964848),(1557,6442893364),(1558,2662693),(1579,17114587232),(1600,62129655373872),(1619,140202699309110),(1629,132507192057982),(1633,71939646596761006392098838),(1635,17114587208),(1650,77078245480481981489340606),(1671,69825095983126),(1692,9076838540037728886919),(1699,495452587550908438),(1702,4169419077551936315397),(1725,131948576776265),(1727,7181492262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743000 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5946bf823714a9 0x2140e589ed178a 0x8402c83fe80a3 0x9c24589cd0a6e) (w 0x2094000800b057a 0x2bc20f80330202 0x14438f82a90036 0x2c025804f02fa)) (q (w 0x9441a4053894e 0x30b41c140259042 0xcbc017891b0352 0x27b45e28051017a) (w 0x42ec80850396 0x960298024805f 0x42400d83370081 0xaac183872905be))) (q (q (w 0xb5411b877f02fa 0x27b45e28037013e 0x1c08380a90396 0x9404781c7017e) (w 0x2c025804f010a 0x130a012c001094e 0x71c00ac037002a 0xb7416d8bb5001e)) (q (w 0x34c2be81c3038a 0x38425389650296 0x12c042800b05ae 0x9427884a30992) (w 0x231c274400f8002 0x2bc04c805500ae 0xaa400d80190aa2 0x5f4055871908c2)))) (q (q (q (w 0x13c4022846f027a 0x6600085f30946 0x6600c80ab1041 0x640e380070029) (w 0x9425184f1001e 0xbc027400f8096 0xd4200ac02910aa 0x5b401089ad0a36)) (q (w 0x2c15e801b0916 0x42e384a30862 0x3c014882b002a 0x3e00584a70096) (w 0x19c417186b10435 0x135429280e50b3e 0xce419d852d09b6 0x20940e58ba70a72))) (q (q (w 0x12416b80e1104e 0x5601a800b001e 0x5c08481390ba5 0x2054218801b004e) (w 0x660058015001e 0x185438b80130035 0x128c00e82d702fa 0x42e385f30862)) (q (w 0x159c4068019101e 0x740028015001e 0x1ae458a4013806a 0x238c4608a87093a) (w 0x27f443d88b7009a 0x35ec4c18379004e 0x10d42b382d701c2 0x2c00780850bb2))))) (q (q (q (q (w 0x14b427184d4802b 0x27b429c8d7f032a 0x6616b80e10396 0x3c00c80151069) (w 0x4c2b385050016 0x5600e8005001e 0x271c0e78adb150d 0xb5c07088c108d2)) (q (w 0x104c48382490002 0x2d42b38d7b0033 0x2142ec843504ea 0x1b7c2b48a9e804b) (w 0x21ec28684731132 0x52c2be82dd139a 0x2d416b80e112ca 0x404285d9086a))) (q (q (w 0x424120802a8053 0x20dc00d8027002e 0x196c218800b0bb2 0x171c01280290302) (w 0x2c00784a70862 0x2d400c40258992 0x2142ec843504ea 0x13240128821104e)) (q (w 0x4c0058309002a 0x5600e8005001e 0xde42618047098d 0xdc00cc5671306) (w 0x2142b38505013e 0x140078013000e 0x22ca012c015003a 0x9241bc84c50a36)))) (q (q (q (w 0x21400584131306 0x128c04f8001006e 0x4c0078007004a 0x1e00a801d000a) (w 0x27b40ca8019013d 0x2142b38505017e 0x140078013002a 0x15643784019803a)) (q (w 0x41c0e0834d0036 0x4f44c1846b06f2 0x441885c1010a 0x540038019013e) (w 0x1400e800f0026 0x205410f880e800f 0x155400582d701c2 0xf4c48d832e801f))) (q (q (w 0x17644d682410da2 0x3c04280b50027 0x343c16b80e1094e 0x26d2007c00b0226) (w 0x11ec03f80df0b92 0x176408986fd1226 0x343c007803d101e 0x5600585550226)) (q (w 0x2ebc2098d7b01e9 0x662b382d701c2 0x60432a86910ced 0xc240a584350032) (w 0x3c01e8015010a 0xb5c07085d91a1e 0x740038113000a 0x2ddc4a3400f8016)))))) (q (q (q (q (q (w 0x204c0e58bf31a8e 0x206440f886b0c22 0x215200ac113087e 0xdc3bd401981f6) (w 0x32ec1f585ab0b82 0x9600084f10946 0x16bc2d8878505a9 0xa61f580278c16)) (q (w 0x170400d8559091e 0x9443880a9069a 0x4f423580190946 0x2ee4075894b087e) (w 0x1c002800f002a 0xc1a00ac001003a 0x35fc29e85750506 0x6608981cb1a8e))) (q (q (w 0xd3466385590051 0x207c23585c10036 0x10fc09e81070152 0x1400c88130946) (w 0x54005801d000e 0x664078001001e 0x9f41fe852312c5 0x260c12481ff005a)) (q (w 0x38450c84131af6 0x2142b3811305ae 0x45dc81991296 0xcdc62b8026804b) (w 0x6c2ac80430b9e 0x11ac2e084a30152 0x10fc09e8841106a 0x3ac089894b001e)))) (q (q (q (w 0x5400c80251772 0x2c00e8005000e 0x15f2003c001094e 0x40e582d701c2) (w 0x1044af8460801f 0x1c9400d80af083e 0x424007896502fa 0x243c01c400f907a)) (q (w 0x2bc20f895f0066 0x1c94154801b141e 0x3e41e800f0542 0x129c00780ab10ad) (w 0x1c00e881b000a 0x14e430a89d8801f 0x2a42f985d91822 0x16d416a40158002))) (q (q (w 0x21d406281b7129a 0x2c2648505002a 0x20f4083881b000a 0x1c054800f10da) (w 0x5ac12340158002 0xd44535853302ce 0x185400d8017121e 0x3c08384310be6)) (q (w 0x5442b84a30152 0x3392007c001000e 0x6dc16a801b0b62 0x21d41a680c5091a) (w 0x5442b85c7001e 0x400381070152 0x13a2007c007105a 0x5604c80570746))))) (q (q (q (q (w 0x1c94154841f0201 0x11400a81130542 0x215c25184f10aa2 0x6c40d80051296) (w 0x1c00e813d001e 0x21b4604881a802b 0x66003800f002a 0x34e44b8815908b9)) (q (w 0xcd416a831b0976 0xd3430585b10382 0x17042ac8a7f0152 0x6c00a801910ea) (w 0x128c21f813d08d6 0x74007894b10ae 0x41c003881b000a 0x1e003883d0002))) (q (q (w 0xbb2007c00103d6 0x3e00780158002 0x2d423484770025 0x3842538001010a) (w 0x1f2c00581d70faa 0x146c0d9892c8027 0xa741b289ad08c2 0x1c4400d80af0916)) (q (w 0x4c2b383090c2a 0x1f2c2f987cd0152 0x3c3e7800503ae 0x4e00080070016) (w 0x43ea89310015 0x4ec03084ee8017 0x3dc25185c10ab2 0x1c444fc87d302e2)))) (q (q (q (w 0x241c1848389071e 0x329c00d86ed0fb2 0x4f421f800b0fbe 0x1f3c00980050f96) (w 0xbb40008007001e 0x400381930002 0x163c39d4007803e 0x416a400b8002)) (q (w 0x4e0008106801f 0xaf200cc001064d 0x4054401d8002 0xa60008030804f) (w 0x258a016c0011855 0x4135402f8002 0xce000845e8063 0x73a01ac001084d))) (q (q (w 0x430040398002 0x600081ea807b 0x20f2020c195001d 0x1cf40608043813e) (w 0x1ddc0e5855c808b 0xf2434a8019043a 0xc429388b70bf6 0x26b412084e108ae)) (q (w 0xcc2ec87391182 0xf400187430012 0x260038029000e 0xa400480150001) (w 0x27b2000c007000a 0x5b441a85ab0082 0xafc41a40098cc2 0x42434580170032))))))) (q (q (q (q (q (w 0x8401186c10c2e 0xc401c89fd0012 0x176446082410876 0x7441f880f0036) (w 0x20dc3f48013004e 0x4001873d0862 0x6000802d000a 0x2c41080290009)) (q (w 0x2162000c0070002 0x26001874b0aaa 0x207422589750fdd 0x384089847b109a) (w 0x24264800705ae 0x1f72004c0030e96 0x14004800b802a 0xfc00040098002))) (q (q (w 0x543ec40098012 0x66003884c802f 0x1bf44898177033d 0x16642ce84290856) (w 0x31c0e4825d0672 0x644a38b470896 0x11ec08982d701c2 0x1400480030e96)) (q (w 0x401f800b0002 0x203a005c83f0013 0x2bf4015401d8012 0x2d436386b70482) (w 0x343c002801d010a 0x421f85950226 0x2c2ec88370fd2 0xb400380091066)))) (q (q (q (w 0x2a7c24240018012 0x2e000881e8013 0x28bc161859f0075 0x76000851d14da) (w 0x2e00581051031 0x107c05785b70d5d 0x9c394801b001e 0x11ac0a5817d0026)) (q (w 0x10fc0898a07001a 0xc3a680850052 0x1c42080370fbe 0x2c00a80050002) (w 0x252c014400f820a 0x6a009c007000a 0x169c1f540218ab2 0xd3400d8021091e))) (q (q (w 0x215400685c10426 0xc3a380290026 0x2c007883b10e2 0x5c0008007000a) (w 0xa40214003801e 0x2e00280070002 0x23bc13e8249005d 0xcc001851d0826)) (q (w 0x40088045007a 0xda2006c005000e 0x23bc6408079081e 0x3e00280030a3a) (w 0x23d41378a3b1129 0x7240f981ef11ba 0x3c141827d060e 0x44c50c851d003a))))) (q (q (q (w 0x203c00080050006 0x2c40e8811102a 0x543e58007001a 0xe240108cc2801f) (w 0x23744838d4d006a 0x20fc43b84e50226 0x84c04287dd0032 0x34007800b0ace)) (q (w 0x1c00080050006 0xc01287d08023 0x4e0038005001a 0x4c28e86c70375) (w 0x104c4838d7b071e 0x38404285670db2 0x14001800d0332 0x2425840138002))) (q (w 0x1b1c08988dd1476 0x20cc41b87cf0a3a 0xc0cc80110026 0x3c00580e1010a) (w 0x1c0028001001a 0x1f002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h110 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1020 92),Z2011,Z3258⟩,⟨Z159,Z1194,Z2399,Z3547⟩,⟨(R u106 Z501 106),(R u96 (R u92 Z1437 92) 96),Z2691,Z3825⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z1734 u42 42),Z2896,Z4010⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4124 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1057 21),(R (R (R Z2058 u100 100) u102 102) u112 112),Z3323⟩,⟨(R u78 Z287 78),Z1224,Z2511,Z3612⟩,⟨Z542,Z1500,Z2766,Z3913⟩,⟨Z900,Z1809,(R u57 Z2928 57),Z4029⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),Z2181,Z3422⟩,⟨(R Z378 u136 136),(R u121 Z1277 121),(R Z2589 u122 122),Z3670⟩,⟨Z567,(R u96 (R u79 Z1582 79) 96),Z2815,Z3933⟩,⟨Z934,(R u37 Z1875 37),(R u121 Z3036 121),Z4047⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2221,Z3489⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2636,Z3765⟩,⟨(R u110 (R u78 Z706 78) 110),(R u96 (R u92 Z1645 92) 96),Z2855,Z3992⟩,⟨Z979,(R u37 Z1970 37),(R u57 Z3118 57),(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4101,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 Z1026 92),Z2022,Z3262⟩,⟨Z163,(R Z1206 u32 32),Z2425,Z3555⟩,⟨Z512,(R u92 Z1444 92),Z2700,Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2902,Z4015⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u57 Z2076 57),Z3328⟩,⟨(R u79 Z331 79),(R u96 Z1228 96),Z2547,Z3635⟩,⟨Z547,(R (R Z1524 u14 14) u32 32),Z2771,Z3917⟩,⟨Z908,(R Z1814 u100 100),(R u121 Z2937 121),Z4033⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3428⟩,⟨(R Z401 u80 80),Z1296,Z2594,Z3694⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R u79 Z1587 79) 96),Z2829,Z3937⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),Z4052⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,(R u85 Z1156 85),(R u106 Z2265 106),Z3500⟩,⟨Z455,(R u92 Z1372 92),Z2643,Z3774⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),Z2862,Z3998⟩,⟨Z983,(R Z1983 u167 167),Z3167,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4106 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1035 92),Z2026,(R u96 Z3299 96)⟩,⟨Z178,(R u96 Z1216 96),(R (R Z2429 u109 109) u112 112),Z3602⟩,⟨Z521,(R u21 Z1455 21),(R u37 (R u21 Z2720 21) 37),Z3902⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,Z2909,Z4020⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4132,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1073 85),(R u121 (R u106 Z2093 106) 121),Z3373⟩,⟨(R u79 Z343 79),(R u57 Z1245 57),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩,⟨Z554,(R u96 (R u78 Z1538 78) 96),Z2792,Z3923⟩,⟨Z925,Z1831,(R u121 Z2941 121),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2201,Z3449⟩,⟨Z406,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2613,Z3706⟩,⟨(R Z613 u80 80),(R u79 Z1595 79),Z2838,Z3982⟩,⟨Z954,(R u37 Z1906 37),(R u92 Z3096 92),Z4057⟩⟩,⟨⟨⟨Z150,Z4164,Z150,Z150⟩,(R u85 Z1168 85),(R (R Z2299 u46 46) u173 173),Z3517⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 (R u92 Z1425 92) 96),Z2674,Z3816⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4002⟩,⟨Z992,(R u101 Z1988 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4110 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1046 21),Z2031,Z3318⟩,⟨(R Z191 u100 100),Z1220,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨(R Z533 u15 15),(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨Z896,Z1787,(R u57 Z2924 57),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4136 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u110 (R u106 Z2154 106) 110),Z3413⟩,⟨Z353,(R u121 Z1265 121),Z2571,Z3663⟩,⟨Z558,Z1566,Z2811,(R Z3928 u100 100)⟩,⟨Z930,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R u121 Z2945 121) u122 122),Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),Z2217,Z3472⟩,⟨(R u1 Z415 1),Z1353,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3754⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u92 Z1633 92) 96),Z2849,Z3986⟩,⟨Z962,(R u37 Z1959 37),(R u57 Z3106 57),Z4061⟩⟩,⟨⟨Z155,Z1182,Z2387,Z3524⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 (R u92 Z1431 92) 96),Z2680,Z3821⟩,⟨(R (R u79 Z775 79) u80 80),Z1712,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4006⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,Z2016,Z3259⟩,⟨Z160,Z1195,(R Z2404 u15 15),Z3548⟩,⟨(R u78 Z502 78),(R u96 (R u92 Z1438 92) 96),(R Z2697 u100 100),Z3854⟩,⟨Z830,(R Z1737 u42 42),Z2897,Z4012⟩⟩,⟨⟨⟨Z35,Z4125,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2059 u100 100) u102 102) u112 112),Z3325⟩,⟨(R (R Z296 u69 69) u102 102),(R u96 Z1225 96),(R u121 Z2516 121),Z3613⟩,⟨(R u79 Z543 79),Z1507,Z2767,Z3914⟩,⟨Z901,Z1810,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4030⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,(R u85 Z1103 85),Z2183,Z3424⟩,⟨Z380,Z1282,(R Z2591 u122 122),Z3689⟩,⟨Z570,(R u96 Z1583 96),Z2823,Z3934⟩,⟨Z936,(R u37 Z1878 37),(R u121 Z3037 121),(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),Z2222,Z3491⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2639,Z3767⟩,⟨(R u110 (R u78 Z707 78) 110),(R u96 (R u92 Z1650 92) 96),Z2856,(R Z3993 u100 100)⟩,⟨Z980,(R u37 Z1971 37),(R u57 Z3124 57),(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1029 92),Z2023,Z3263⟩,⟨Z164,(R Z1208 u32 32),(R u79 Z2426 79),Z3598⟩,⟨Z515,Z1447,(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,Z2906,Z4016⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),(R u57 Z2080 57),Z3351⟩,⟨Z332,Z1235,Z2548,Z3639⟩,⟨Z548,(R u96 Z1527 96),Z2776,Z3920⟩,⟨Z921,Z1819,(R u121 Z2938 121),Z4034⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3430⟩,⟨(R Z403 u80 80),Z1305,Z2606,Z3697⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1588 96),Z2830,(R Z3938 u126 126)⟩,⟨Z945,(R u101 Z1894 101),(R u121 Z3041 121),(R Z4053 u100 100)⟩⟩,⟨⟨⟨Z146,Z4161,Z146,Z146⟩,(R u85 Z1159 85),(R (R Z2274 u100 100) u112 112),Z3501⟩,⟨Z459,Z1393,Z2644,Z3810⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1672 1) 37),Z2863,(R Z3999 u112 112)⟩,⟨Z985,(R u101 Z1985 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,Z2028,(R u96 Z3308 96)⟩,⟨Z179,(R u96 Z1217 96),Z2444,Z3603⟩,⟨Z522,(R u21 Z1456 21),(R u101 (R u85 Z2736 85) 101),Z3904⟩,⟨(R u85 (R u65 Z875 65) 85),Z1775,Z2910,Z4021⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4133 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2100 106) 121),Z3375⟩,⟨(R u79 Z344 79),(R u57 Z1248 57),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨(R u79 Z555 79),(R u96 (R u78 Z1540 78) 96),(R (R Z2803 u102 102) u126 126),Z3924⟩,⟨Z927,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2942 121),Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,Z2205,Z3469⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3750⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1596 79),Z2839,Z3983⟩,⟨Z956,(R u37 Z1908 37),(R u92 Z3098 92),Z4058⟩⟩,⟨⟨⟨Z151,(R Z4165 u126 126),Z151,Z151⟩,(R u85 Z1170 85),Z2382,Z3519⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 (R u92 Z1426 92) 96),Z2675,Z3817⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4003⟩,⟨Z995,(R u101 Z1995 101),Z3211,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4111 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),Z2034,Z3319⟩,⟨(R (R Z271 u5 5) u14 14),Z1221,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3609⟩,⟨(R Z534 u15 15),(R u85 Z1490 85),Z2753,(R Z3909 u112 112)⟩,⟨Z897,Z1788,(R u57 Z2925 57),Z4026⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4137 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u110 (R u106 Z2156 106) 110),Z3415⟩,⟨Z370,(R u121 Z1268 121),Z2583,Z3665⟩,⟨Z562,Z1571,Z2812,Z3930⟩,⟨Z931,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3026 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),Z2218,Z3473⟩,⟨(R u1 Z421 1),Z1355,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3755⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R u92 Z1637 92) 96),Z2850,Z3989⟩,⟨Z969,(R u37 Z1960 37),(R u57 Z3111 57),Z4062⟩⟩,⟨⟨Z156,Z1188,Z2388,Z3525⟩,⟨(R u78 Z496 78),(R u96 (R u92 Z1432 92) 96),Z2682,Z3822⟩,⟨(R u79 Z776 79),Z1724,Z2887,Z4007⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1999 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4099 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1023 92),Z2017,Z3260⟩,⟨Z161,Z1201,(R Z2406 u15 15),Z3550⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 (R u92 Z1439 92) 96),(R Z2698 u100 100),Z3866⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2898,(R Z4013 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R (R (R Z2063 u100 100) u102 102) u112 112),Z3326⟩,⟨Z300,(R u96 Z1226 96),Z2537,Z3632⟩,⟨(R u79 Z544 79),Z1518,Z2768,Z3915⟩,⟨Z903,Z1811,(R u121 Z2935 121),Z4031⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R u85 Z1105 85),Z2185,Z3425⟩,⟨Z386,Z1288,(R Z2592 u122 122),Z3690⟩,⟨Z576,(R u96 (R u79 Z1585 79) 96),Z2824,Z3935⟩,⟨Z941,(R u37 Z1879 37),(R u121 Z3038 121),Z4049⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u106 Z2252 106),Z3495⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2641,Z3769⟩,⟨(R u110 (R u78 Z715 78) 110),(R u96 (R Z1656 u80 80) 96),Z2858,(R Z3994 u100 100)⟩,⟨Z981,(R u37 Z1972 37),(R u121 Z3144 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4104 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1030 92),Z2024,Z3295⟩,⟨Z172,(R u96 Z1213 96),(R u79 Z2427 79),Z3599⟩,⟨Z516,(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,Z2907,Z4017⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4130,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u57 Z2083 57),Z3352⟩,⟨(R u79 Z334 79),(R u57 Z1239 57),Z2551,Z3641⟩,⟨(R u79 Z550 79),(R u96 (R u78 Z1529 78) 96),Z2777,Z3921⟩,⟨Z922,Z1822,(R u121 Z2939 121),Z4036⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4146 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3445⟩,⟨(R Z404 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2607,Z3701⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 (R u79 Z1589 79) 96),Z2832,Z3939⟩,⟨Z946,(R u101 Z1896 101),Z3052,Z4055⟩⟩,⟨⟨⟨Z148,Z4162,Z148,Z148⟩,(R u85 Z1166 85),(R u37 Z2287 37),Z3505⟩,⟨Z462,(R u96 (R u92 Z1421 92) 96),Z2645,Z3811⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1677 1) 37),Z2869,(R Z4000 u112 112)⟩,⟨Z989,(R u101 Z1986 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),Z2029,(R (R Z3311 u112 112) u126 126)⟩,⟨Z184,Z1218,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3604⟩,⟨Z528,(R u21 Z1461 21),(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z883,Z1782,Z2911,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4134 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u121 Z2106 121),Z3385⟩,⟨(R u79 Z346 79),(R u57 Z1251 57),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩,⟨(R u79 Z556 79),(R u78 Z1543 78),(R (R Z2804 u102 102) u126 126),Z3926⟩,⟨Z928,(R (R Z1840 u44 44) u164 164),(R u121 Z2943 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2206,Z3470⟩,⟨(R u1 Z411 1),(R Z1339 u122 122),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1598 79),Z2840,Z3984⟩,⟨Z957,(R u37 Z1911 37),(R Z3099 u122 122),Z4059⟩⟩,⟨⟨⟨Z153,Z4166,Z153,Z153⟩,(R u85 Z1171 85),Z2383,Z3521⟩,⟨(R u106 Z489 106),(R u96 (R u92 Z1427 92) 96),Z2677,Z3818⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 (R u65 Z1703 65) 101),(R (R Z2882 u52 52) u184 184),Z4004⟩,⟨Z1001,(R u101 Z1996 101),Z3227,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4112 u100 100) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),Z2035,Z3321⟩,⟨(R (R Z272 u5 5) u14 14),(R u96 Z1222 96),Z2488,Z3610⟩,⟨(R Z538 u15 15),(R u85 Z1493 85),Z2764,Z3910⟩,⟨Z898,Z1791,(R u57 Z2926 57),Z4027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R (R u106 Z2167 106) u122 122),Z3417⟩,⟨Z373,(R u121 Z1271 121),Z2586,Z3666⟩,⟨Z565,(R (R Z1574 u15 15) u32 32),Z2813,(R Z3931 u112 112)⟩,⟨Z932,(R u37 Z1873 37),(R u121 Z3027 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),Z2219,Z3475⟩,⟨(R Z429 u137 137),Z1358,Z2626,Z3756⟩,⟨(R u78 Z650 78),(R u96 (R u92 Z1639 92) 96),Z2851,Z3990⟩,⟨Z971,(R u37 Z1961 37),(R u57 Z3112 57),(R Z4063 u126 126)⟩⟩,⟨⟨Z157,Z1189,Z2390,Z3545⟩,⟨(R u106 (R u78 Z498 78) 106),(R u96 (R u92 Z1433 92) 96),Z2684,Z3823⟩,⟨Z795,Z1725,Z2889,Z4008⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4100 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1024 92),Z2019,Z3261⟩,⟨Z162,(R Z1203 u32 32),(R Z2408 u15 15),Z3551⟩,⟨(R u106 (R u78 Z504 78) 106),(R u92 Z1440 92),(R Z2699 u100 100),Z3868⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1761 u100 100) u102 102),Z2899,(R Z4014 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4127,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1061 85),Z2064,Z3327⟩,⟨(R (R Z322 u5 5) u15 15),Z1227,Z2541,Z3633⟩,⟨(R u79 Z545 79),(R (R Z1521 u14 14) u32 32),Z2770,(R Z3916 u126 126)⟩,⟨Z906,(R Z1813 u100 100),(R u121 Z2936 121),(R Z4032 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),Z2188,Z3427⟩,⟨(R Z400 u80 80),Z1293,(R Z2593 u122 122),Z3691⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1586 96),Z2827,Z3936⟩,⟨Z943,(R u37 Z1882 37),(R u121 Z3039 121),Z4051⟩⟩,⟨⟨⟨Z139,(R Z4159 u126 126),Z139,Z139⟩,(R Z1154 u151 151),(R u106 Z2253 106),Z3498⟩,⟨(R u65 Z449 65),(R u92 Z1369 92),Z2642,Z3773⟩,⟨(R (R u78 Z718 78) u80 80),Z1659,Z2859,Z3997⟩,⟨Z982,(R u37 Z1974 37),(R (R Z3155 u109 109) u126 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4105 u100 100) u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1033 92),Z2025,(R u96 Z3297 96)⟩,⟨Z173,Z1214,(R u79 Z2428 79),Z3601⟩,⟨Z520,(R u21 Z1452 21),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,Z2908,Z4018⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4131 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R Z2086 u42 42),Z3359⟩,⟨(R u79 Z335 79),(R u57 Z1242 57),Z2560,Z3642⟩,⟨(R u79 Z551 79),(R u96 Z1537 96),Z2778,Z3922⟩,⟨Z924,Z1825,(R u121 Z2940 121),Z4037⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨(R Z405 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2610,Z3703⟩,⟨(R u92 Z599 92),(R u79 Z1591 79),Z2837,Z3981⟩,⟨Z953,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),(R u92 Z3087 92),(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4163 u126 126),Z149,Z149⟩,(R u85 Z1167 85),(R u37 Z2290 37),Z3506⟩,⟨Z473,(R u92 Z1424 92),Z2646,Z3813⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1678 1) 37),Z2875,Z4001⟩,⟨Z990,(R u101 Z1987 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1045 21),Z2030,Z3317⟩,⟨(R Z190 u100 100),(R u96 Z1219 96),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3606⟩,⟨Z532,(R Z1470 u157 157),(R u101 (R u85 Z2745 85) 101),(R Z3906 u100 100)⟩,⟨Z894,Z1785,(R u57 Z2923 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4135 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u110 (R u106 Z2148 106) 110),Z3412⟩,⟨(R Z349 u69 69),Z1256,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩,⟨(R u79 Z557 79),Z1553,Z2806,Z3927⟩,⟨Z929,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2944 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2213,Z3471⟩,⟨(R u1 Z414 1),Z1341,(R (R Z2617 u52 52) u179 179),Z3753⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1599 79),Z2841,Z3985⟩,⟨Z959,Z1958,Z3105,Z4060⟩⟩,⟨⟨⟨Z154,(R Z4167 u126 126),Z154,Z154⟩,Z1180,Z2385,Z3522⟩,⟨(R u78 Z491 78),(R u92 Z1430 92),Z2678,Z3820⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4005⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3231,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4113 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),Z2047,Z3322⟩,⟨(R u78 Z284 78),(R u96 Z1223 96),(R u57 Z2490 57),Z3611⟩,⟨(R u79 Z539 79),Z1496,Z2765,Z3911⟩,⟨Z899,Z1808,(R u57 Z2927 57),Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4139 u112 112) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),Z2170,Z3418⟩,⟨(R Z374 u136 136),(R u121 Z1274 121),(R Z2588 u122 122),Z3668⟩,⟨Z566,(R (R Z1577 u15 15) u32 32),Z2814,Z3932⟩,⟨Z933,(R u37 Z1874 37),(R u121 Z3028 121),Z4046⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),Z2220,Z3488⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2630,Z3757⟩,⟨(R u110 (R u78 Z704 78) 110),(R u96 (R u92 Z1643 92) 96),Z2852,Z3991⟩,⟨Z972,(R u37 Z1969 37),(R u57 Z3117 57),Z4064⟩⟩,⟨⟨Z158,Z1192,Z2394,Z3546⟩,⟨(R u106 Z500 106),(R u92 Z1435 92),Z2686,Z3824⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1728,Z2893,Z4009⟩,⟨(R u92 Z1017 92),Z2009,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
