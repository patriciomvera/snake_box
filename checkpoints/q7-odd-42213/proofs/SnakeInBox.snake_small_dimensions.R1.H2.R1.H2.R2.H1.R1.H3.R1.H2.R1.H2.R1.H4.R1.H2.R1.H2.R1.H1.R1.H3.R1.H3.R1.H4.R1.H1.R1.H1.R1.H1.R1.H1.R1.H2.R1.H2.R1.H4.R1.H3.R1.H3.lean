import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2725404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771828248) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 15638077637) (lf 16980484269)) (node (node (lf 9731907717) (lf 136351656640566) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 53331750412305) (lf 140754200477928)) (node (lf 47830433718279) (lf 101717107859607) (lf 1567320846287716428) (lf 3252619)) (node (lf 122058542629006) (lf 17114325179) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 1695949) (lf 17114718383)) (node (node (lf 9731956871) (lf 16644595832) (lf 9731956871) (lf 9731956871)) (lf 1450159) (lf 15101206673) (lf 2072701)) (node (lf 12282159251) (lf 136901614297241) (lf 16980353229) (lf 3178785)) (node (lf 24741763391493) (lf 17248542905) (lf 60480052543526) (lf 3277149))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 7315628109) (lf 1153052362061512880)) (node (node (lf 3025491222364862709779) (lf 15772418144) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 120960373522580) (lf 69827176546398)) (node (lf 17593863929864) (lf 8254906427) (lf 15101321431) (lf 3309867)) (node (lf 125906229502117) (lf 811075) (lf 1908967) (lf 3285391))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 6375989319) (lf 1859795)) (node (node (lf 1220755) (lf 16644923512) (lf 1220755) (lf 1220755)) (lf 32988905898004) (lf 6376104027) (lf 2105599)) (node (lf 12684845205) (lf 1548469) (lf 53332622934048) (lf 3244351)) (node (lf 56628540137479) (lf 56630687883271) (lf 909419) (lf 15771762704)))) (node (node (node (node (lf 286727) (lf 11274616867) (lf 286727) (lf 286727)) (lf 216195324652584968) (lf 114362498449544) (lf 139104127393965)) (node (node (lf 10268844169) (lf 14362894422) (lf 10268844169) (lf 10268844169)) (lf 11745419407) (lf 1712335) (lf 140754200363192)) (node (lf 10256632912558071889926) (lf 9076653869361651925142) (lf 16980353243) (lf 3350935)) (node (lf 158336117121040) (lf 1564847) (lf 59380406452260) (lf 3342667))) (node (node (node (lf 2483200005) (lf 15435874339) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 1695939) (lf 131407143362735)) (node (node (lf 13892968591) (lf 17047249022) (lf 13892968591) (lf 13892968591)) (lf 11879686313) (lf 5839151123) (lf 68727664902236)) (node (lf 14429642887) (lf 136901614280873) (lf 53332690001999) (lf 3227941)) (node (lf 55528088969221) (lf 17248526513) (lf 131407277777063) (lf 3211615))) (node (node (node (lf 2617368583) (lf 123156577386536) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 14027432077) (lf 1007667)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 828746454143238280) (lf 16845873339) (lf 140202699612375) (lf 3244337)) (node (lf 8412526040113757855906) (lf 1859779) (lf 15638257833) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 15772057652) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 7449731087) (lf 17114800375)) (node (node (lf 1253525) (lf 17047576702) (lf 1253525) (lf 1253525)) (lf 846777897163571348) (lf 8255168603) (lf 17249050873)) (node (lf 12684796045) (lf 2072765) (lf 123709958095056) (lf 3350935)) (node (lf 100617059377319) (lf 15503843527) (lf 1958123) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 127557309071496) (lf 69826438291503)) (node (node (lf 1207006484530069517) (lf 15302418532) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8781505959783715618958) (lf 14027448465) (lf 8389615675)) (node (lf 100615582834835) (lf 12416639157) (lf 16980386013) (lf 3260685)) (node (lf 417827) (lf 140200551866551) (lf 1044961022799544484) (lf 3260753))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 385059) (lf 1925339) (lf 15906709713)) (node (node (lf 936828446616682632) (lf 14362173526) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879653521) (lf 1794259) (lf 1153060609606910172)) (node (lf 1253401) (lf 16711622809) (lf 69825364418639) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 140750240579768) (lf 8781695141208057757862) (lf 3228003))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 15906611405) (lf 67076786634802)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 51682885550102) (lf 9445881518900173848766)) (node (lf 155037179535378) (lf 68723570810925) (lf 14967038159) (lf 3227955)) (node (lf 1368103) (lf 15369609413) (lf 16712016101) (lf 92368640737296))) (node (node (node (lf 9740061023700435124228) (lf 12214362166) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 16040730831) (lf 17114783975)) (node (lf 12147925125) (lf 1499191) (lf 14832853147) (lf 17249018081)) (node (lf 120958896783508) (lf 16980091053) (lf 140752589652176) (lf 3293509)) (node (lf 127004935774343) (lf 15503777927) (lf 68726792429645) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 647235) (lf 17114718439)) (node (node (lf 13758505101) (lf 1925187) (lf 13758505101) (lf 13758505101)) (lf 1369121227842879528) (lf 15101206733) (lf 16980599003)) (node (lf 14429659287) (lf 12416639145) (lf 16980386013) (lf 3211543)) (node (lf 1466531) (lf 17114325167) (lf 61029808365639) (lf 3277139))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 6241787981) (lf 1153052362330144976)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 14698569875) (lf 1153060608667254972)) (node (lf 18143619751945) (lf 4094124083) (lf 140202833862875) (lf 3162411)) (node (lf 99517145063557) (lf 1597507) (lf 15638257893) (lf 3309933))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 1695823) (lf 2023603)) (node (node (lf 10268876947) (lf 136354877866086) (lf 10268876947) (lf 10268876947)) (lf 33538661720085) (lf 1108003719927611542) (lf 17249067261)) (node (lf 1794203) (lf 1548475) (lf 1843297) (lf 3277117)) (node (lf 56628540153895) (lf 13758931077) (lf 1908905) (lf 13087408144))) (node (node (node (lf 92919001325703) (lf 125356540198966) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 16040845519) (lf 16577781943)) (node (lf 1237015) (lf 34088551858214) (lf 1810525) (lf 3162371)) (node (lf 14966513807) (lf 1432179320012849198) (lf 15504023779) (lf 3227975)) (node (lf 8486322024707362447522) (lf 14027382981) (lf 16980484325) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 14027366537) (lf 15906480301)) (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 53331750395921) (lf 1153058410315186360)) (node (lf 47832447000599) (lf 105015642841239) (lf 15101305051) (lf 3260675)) (node (lf 122058542596238) (lf 12819292335) (lf 59380406698052) (lf 3244363))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 1679555) (lf 16040714415)) (node (node (lf 11745239183) (lf 16912449603) (lf 11745239183) (lf 11745239183)) (lf 11879702673) (lf 1712273) (lf 68727732019293)) (node (lf 14429642899) (lf 12416622761) (lf 1826911) (lf 3293473)) (node (lf 55528357437477) (lf 17248542897) (lf 495452590436827174) (lf 3293533))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 14027432133) (lf 1153051262549885104)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14765555860) (lf 69827176546366)) (node (lf 828746454143238280) (lf 4501284810151336230938) (lf 140202833862863) (lf 3326251)) (node (lf 125905692565637) (lf 1614019) (lf 15638257833) (lf 3309935))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 7449731143) (lf 1859763)) (node (node (lf 12147925139) (lf 16912449643) (lf 12147925139) (lf 12147925139)) (lf 103915996995749) (lf 6241869907) (lf 17249067233)) (node (lf 14832328853) (lf 16980091061) (lf 53332622835744) (lf 3277119)) (node (lf 88858040197222780681601030) (lf 12027664488512300269574) (lf 876643) (lf 136349106503696)))) (node (node (node (node (lf 286739) (lf 11275624488) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 1044949476048404616) (lf 9298226494919463764140)) (node (node (lf 11342585993) (lf 15033172035) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 14027448465) (lf 2056315)) (node (lf 10256777027746147745798) (lf 9076626847213796245654) (lf 1810651) (lf 3178761)) (node (lf 1335331) (lf 17114325167) (lf 128108474179749) (lf 3178833))) (node (node (node (lf 4630683653) (lf 15436374118) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 6107586579) (lf 68727664902204)) (node (lf 14429905047) (lf 136901614280857) (lf 69825498701911) (lf 3309861)) (node (lf 55528894341157) (lf 17248493745) (lf 128108608413863) (lf 3293535))) (node (node (node (lf 2617434119) (lf 125355600674856) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 14832738501) (lf 811091)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 101165338640520) (lf 9224227824150620029082) (lf 14967070935) (lf 3260721)) (node (lf 8412490009117514285188) (lf 1613893) (lf 16712016101) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 16712130791)) (node (node (lf 99516071190661) (lf 138555109113976) (lf 99516071190661) (lf 99516071190661)) (lf 828761849185206420) (lf 4501428942933745877018) (lf 17249050849)) (node (lf 14832607373) (lf 12685058221) (lf 140752589668572) (lf 3178821)) (node (lf 127005338443943) (lf 13893165191) (lf 1925347) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 647245) (lf 61029808201775)) (node (node (lf 1207006484530044932) (lf 15435874371) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1450033) (lf 15101206733) (lf 8523833435)) (node (lf 118207768879251) (lf 101717107974313) (lf 1843421) (lf 3178773)) (node (lf 811043) (lf 12819292335) (lf 1062975421309026468) (lf 3293521))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 1053962173398220994) (lf 15906709681)) (node (node (lf 936845489248256140) (lf 15772336214) (lf 936845489248256140) (lf 936845489248256140)) (lf 1450153) (lf 1728659) (lf 1153060609606910140)) (node (lf 18143619768341) (lf 9150418326558640242840) (lf 12913153249393756520526) (lf 3260711)) (node (lf 99517413531813) (lf 140750240579760) (lf 9076843046387410583718) (lf 3342691))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 14832738445) (lf 2056439)) (node (node (lf 29138736029701) (lf 139653278580836) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 155037179789339) (lf 1423171021246464044) (lf 17114587351) (lf 3178813)) (node (lf 30239724216359) (lf 1876165) (lf 15638241449) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 14027448463) (lf 17114783959)) (node (lf 1220741) (lf 34638307680295) (lf 14967070875) (lf 2105593)) (node (lf 120958896783500) (lf 1564735) (lf 1859683) (lf 3342661)) (node (lf 127005875364007) (lf 127008023109831) (lf 68726792429613) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 745551) (lf 16040911055)) (node (node (lf 11610988677) (lf 1597547) (lf 11610988677) (lf 11610988677)) (lf 1369121227842879504) (lf 123709085556881) (lf 16980598971)) (node (lf 100615582834823) (lf 12416639129) (lf 16980353229) (lf 3277079)) (node (lf 1859747) (lf 12819341497) (lf 56631493189671) (lf 3293523))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 7315529805) (lf 1153052362330144944)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 14765670596) (lf 2089087)) (node (lf 17593863946260) (lf 4094124059) (lf 15101321435) (lf 3195179)) (node (lf 125906229469349) (lf 565315) (lf 136904835916005) (lf 3342701))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 11879686309) (lf 5436465223) (lf 2056419)) (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 32988906012708) (lf 1108007568553853078) (lf 17249067257)) (node (lf 14698111123) (lf 16980091067) (lf 53332690051105) (lf 3309885)) (node (lf 56627600613383) (lf 15369543813) (lf 16712016041) (lf 117657408552976))) (node (node (node (lf 10268778631) (lf 126456051843126) (lf 10268778631) (lf 10268778631)) (lf 4228243471) (lf 14966972559) (lf 16577650871)) (node (lf 30238247673875) (lf 34088551858198) (lf 68725987057755) (lf 3187075)) (node (lf 104463940632718) (lf 1432213954964701230) (lf 1876069) (lf 3293511)) (node (lf 8486285992611741450374) (lf 15637995717) (lf 15906676941) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 138548666662936) (lf 286725) (lf 286725)) (lf 26940786663433) (lf 15637979273) (lf 139104127590605)) (node (node (lf 10268778629) (lf 139650191573046) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 1513254010252525584) (lf 140754200477880)) (node (lf 47832446984211) (lf 7010591510958326464662) (lf 139103322218715) (lf 3293443)) (node (lf 53328528744465) (lf 1564855) (lf 59380406698020) (lf 3260747))) (node (node (node (lf 2483101701) (lf 15301640227) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 1794253) (lf 140203773452495)) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (lf 11879686313) (lf 1728595) (lf 68727732019261)) (node (lf 118209782145171) (lf 12416622745) (lf 53332690034775) (lf 3326241)) (node (lf 29139809902597) (lf 12685090993) (lf 56631426072614) (lf 3342685))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 14832771277) (lf 1007715)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 1761367) (lf 69827176415294)) (node (lf 84122707067016) (lf 12819341499) (lf 15101321423) (lf 3178801)) (node (lf 125906229436549) (lf 1630403) (lf 16712016103) (lf 3342703))) (node (node (node (lf 13745036271623) (lf 126455917625396) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 5302181903) (lf 1728691)) (node (node (lf 10268876933) (lf 16913358972) (lf 10268876933) (lf 10268876933)) (lf 103915996881045) (lf 8255152219) (lf 17249050873)) (node (lf 12684845197) (lf 1548461) (lf 53332488618016) (lf 3309887)) (node (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 1007723) (lf 138548129792016)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 127556637982856) (lf 1957999)) (node (node (lf 11342651529) (lf 15033983072) (lf 11342651529) (lf 11342651529)) (lf 12819226767) (lf 15101206735) (lf 8523849851)) (node (lf 10256777044238822162438) (lf 9076653869361651826838) (lf 16980353243) (lf 3211529)) (node (lf 303139) (lf 2089151) (lf 1062977070778040516) (lf 3211601))) (node (node (node (lf 2508919334607006007301) (lf 876579) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 368675) (lf 1925327) (lf 17248936169)) (node (node (lf 2951695233922430500872) (lf 125358687682646) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1450157) (lf 12470404365078690807826) (lf 68727664771132)) (node (lf 118209782145159) (lf 12416524441) (lf 69825498701903) (lf 3162407)) (node (lf 55528894275589) (lf 104466222612656) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 15906480325) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 51682885648406) (lf 9445881521099733975230)) (node (lf 101165338624136) (lf 1548349) (lf 17114587355) (lf 3309873)) (node (lf 8412526037914533249156) (lf 1459208065340948484) (lf 1908965) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 14027448519) (lf 16712130775)) (node (node (lf 10268876933) (lf 139654620758136) (lf 10268876933) (lf 10268876933)) (lf 846776247694688404) (lf 14967087323) (lf 2105597)) (node (lf 103364428988556) (lf 139100905971885) (lf 1153045214564942032) (lf 3195205)) (node (lf 100616656707719) (lf 15503909063) (lf 2056427) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 548899) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 630851) (lf 13503516619794991923246)) (node (node (lf 9731940485) (lf 15436636262) (lf 9731940485) (lf 9731940485)) (lf 26941189333009) (lf 1712333) (lf 8523833403)) (node (lf 10268893319) (lf 101717107974297) (lf 139103322218701) (lf 3227925)) (node (lf 1351843) (lf 140200551833775) (lf 1062977070777794724) (lf 3162451))) (node (node (node (lf 10000375941) (lf 16644333688) (lf 10000375941) (lf 10000375941)) (lf 483363) (lf 1679437) (lf 17248886993)) (node (node (lf 936845489248256136) (lf 136353804124246) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879653521) (lf 14698602707) (lf 1153060609606779068)) (node (lf 13745439023113) (lf 1531963) (lf 12913288357382577635406) (lf 3309863)) (node (lf 95119098552453) (lf 140750240546992) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 15906480269) (lf 2023651)) (node (node (lf 1243006692703223812) (lf 15435915366) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1482805) (lf 999917328870719638) (lf 141304359002361)) (node (lf 1269907) (lf 1423205656064114732) (lf 17114587343) (lf 3195197)) (node (lf 56628003282983) (lf 1613957) (lf 2040041) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 14966972615) (lf 17114783927)) (node (lf 1482901) (lf 34638307680279) (lf 14698569883) (lf 17249018081)) (node (lf 120958896734348) (lf 69823216705591) (lf 6913040483) (lf 3162439)) (node (lf 127005875298439) (lf 127008023044231) (lf 13429720636300764741676) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 745539) (lf 16040911023)) (node (node (lf 13758734477) (lf 1925315) (lf 13758734477) (lf 13758734477)) (lf 11879702697) (lf 14027432081) (lf 17114816731)) (node (lf 118207768879239) (lf 16711622839) (lf 1810637) (lf 3195163)) (node (lf 1351717) (lf 12819341489) (lf 61029808136231) (lf 3342675))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 14765670548) (lf 69827243532351)) (node (lf 13745371906056) (lf 8254890043) (lf 123710025162959) (lf 3244331)) (node (lf 125905424130181) (lf 581699) (lf 15638257893) (lf 3211631))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 6376005711) (lf 2056403)) (node (node (lf 10268876947) (lf 139653412798566) (lf 10268876947) (lf 10268876947)) (lf 32988906012692) (lf 9076798001593970114710) (lf 17249067257)) (node (lf 12550627475) (lf 16980091067) (lf 53332689952801) (lf 3162431)) (node (lf 30239724199943) (lf 1630279) (lf 1925227) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 12214689846) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 8781650092566125265038) (lf 2039929)) (node (lf 47830433718291) (lf 30239925518358) (lf 68725987057741) (lf 3195139)) (node (lf 122056126677134) (lf 12819325111) (lf 59930162520133) (lf 3342663)) (node (lf 8486322024707295297670) (lf 13356277897) (lf 15906676909) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 127557309087940) (lf 139104127590573)) (node (node (lf 11342520453) (lf 14362001475) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 15101206735) (lf 136905708339384)) (node (lf 47832446984199) (lf 9076653869361651925158) (lf 15101305051) (lf 3326211)) (node (lf 158331889188880) (lf 17114325175) (lf 55531914428452) (lf 3293515))) (node (node (node (lf 4630585349) (lf 15302156388) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 1925325) (lf 140203773452463)) (node (node (lf 113811198713999) (lf 17046683715) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 6107619411) (lf 68726792364093)) (node (lf 12282159239) (lf 16711622837) (lf 69825498701915) (lf 3178789)) (node (lf 55528894308389) (lf 17248526521) (lf 60480052314150) (lf 3162463))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 15906513101) (lf 1007699)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 52232641470535) (lf 69826371108926)) (node (lf 101165338640532) (lf 12685107379) (lf 17114603743) (lf 3211569)) (node (lf 6641602578041397330052) (lf 1728707) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 12080472116) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 7449862223) (lf 1126035161941164210)) (node (node (lf 12147957909) (lf 17046683755) (lf 12147957909) (lf 12147957909)) (lf 846777897163571364) (lf 6376087635) (lf 141304224751841)) (node (lf 14832328845) (lf 16980091053) (lf 1153045214564942032) (lf 3326271)) (node (lf 88859811120685952352403462) (lf 14430101703) (lf 1941739) (lf 139647641436176)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 127557309087880) (lf 69826438291535)) (node (node (lf 6198790635083801870468) (lf 15301640259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 123709085573265) (lf 8389615707)) (node (lf 10268893331) (lf 9076653868811560468630) (lf 15101305037) (lf 3195149)) (node (lf 319523) (lf 12819325111) (lf 1062977070778040484) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 1794243) (lf 17248919785)) (node (node (lf 792713258540826760) (lf 126458199326806) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686289) (lf 1761491) (lf 68726725247036)) (node (lf 7896026202252887867526) (lf 16711622825) (lf 69825364451415) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 1153025970829459632) (lf 9076870068535266394278) (lf 3195235))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 13758931085) (lf 679987)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 47834259308566) (lf 9445881521099197104318)) (node (lf 155035032051730) (lf 68723570860085) (lf 140202699579599) (lf 3326257)) (node (lf 8412526040113556504708) (lf 1679557) (lf 15638241449) (lf 10939924496))) (node (node (node (lf 9739988966106397196292) (lf 139650057355316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719399) (lf 14966989007) (lf 16712130743)) (node (node (lf 12147957909) (lf 139654889193596) (lf 12147957909) (lf 12147957909)) (lf 846777897163456660) (lf 14832853203) (lf 17249050849)) (node (lf 120956615032972) (lf 16980091061) (lf 140752589668560) (lf 3227973)) (node (lf 127005875314855) (lf 14430036103) (lf 1941613) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 745549) (lf 13503584176538449985582)) (node (node (lf 11611021453) (lf 876611) (lf 11611021453) (lf 11611021453)) (lf 26941055115281) (lf 14027432081) (lf 17114833147)) (node (lf 12282175639) (lf 136901614297269) (lf 15101305037) (lf 3277077)) (node (lf 1368227) (lf 17114325175) (lf 1892455) (lf 3227987))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 5436448837) (lf 17248886961)) (node (node (lf 936845489248239752) (lf 138552827412566) (lf 936845489248239752) (lf 936845489248239752)) (lf 1450129) (lf 14430134419) (lf 1139548160517701820)) (node (lf 18143619768329) (lf 4228358203) (lf 123710025195735) (lf 3326247)) (node (lf 125905692598437) (lf 140750106329264) (lf 9076870067985174806694) (lf 3195245))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 1243022085866012676) (lf 15772467302) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 33538661834789) (lf 1108007568553951382) (lf 17249067261)) (node (lf 1532059) (lf 12685107381) (lf 9371954918371161194702) (lf 3244349)) (node (lf 30239321546759) (lf 15369609413) (lf 16712016041) (lf 9664225296))) (node (node (node (lf 9731907719) (lf 123157516910646) (lf 9731907719) (lf 9731907719)) (lf 3154436111) (lf 16040714439) (lf 16577781975)) (node (lf 12147925125) (lf 34638307581975) (lf 9224371956933029675162) (lf 2105569)) (node (lf 10403111055) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 13429788191944845393964) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 17114718415)) (node (node (lf 918828891648401540) (lf 16643981379) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 1843409) (lf 17114816699)) (node (lf 118209782161559) (lf 101717107875993) (lf 2072797) (lf 3244315)) (node (lf 29140078370853) (lf 12819308721) (lf 60480052543558) (lf 3178845))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 7315497029) (lf 1153052362329948336)) (node (node (lf 5570207763) (lf 15033262176) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 14094467220) (lf 69826438225983)) (node (lf 17593863946248) (lf 4228341811) (lf 140202833862871) (lf 3260715)) (node (lf 99517413499013) (lf 680003) (lf 128108608659625) (lf 3244399))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 7449747535) (lf 2056371)) (node (node (lf 12147925139) (lf 16643981419) (lf 12147925139) (lf 12147925139)) (lf 29140413874196) (lf 1794139) (lf 17249067233)) (node (lf 10403094669) (lf 12685058221) (lf 53332622934096) (lf 3211583)) (node (lf 56628540203047) (lf 56630687948871) (lf 893035) (lf 126453501706256))) (node (node (node (lf 84122371432581) (lf 15772074038) (lf 84122371432581) (lf 84122371432581)) (lf 4058562945784431820814) (lf 1712209) (lf 141303956185273)) (node (lf 30238247673863) (lf 34088551759894) (lf 1567305453124927564) (lf 3227907)) (node (lf 122058542629014) (lf 1564859) (lf 59930162520101) (lf 3162443)) (node (lf 1384489) (lf 15638077639) (lf 16980484301) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23c61ef85290995 0xc3235bc51f0d6d 0xc22182c3050cb2 0x6e4177430d858e) (w 0x1a3436240f181e2 0x984131816c91e7 0xe041c5824a91eb 0xe2e32386c48703)) (q (w 0xba2227c44f013d 0x23e61b088f7864a 0x23ee339854f09a5 0xbe247ec4fd0ac1) (w 0x6c411c837703a6 0x1bec38087270e7a 0x23fe00686f90dfe 0x240632c86630b5d))) (q (q (w 0x10ca481c64905f5 0x1332482c5450a76 0x197425e49078c9e 0x242e15d82fa9213) (w 0x135a486c6970d61 0x244608c890f8ce6 0x244e0aa80df02d9 0x24560878115003d)) (q (w 0x135626a865709b5 0x12fa48bc53d07ce 0x246e07b891987aa 0x218a399c7c10e65) (w 0x92a48ec86d0bf2 0x167a1bfc37f0712 0x1b6435a491f8aea 0x175434449218d2e)))) (q (q (q (w 0x24963e587809247 0x249e198832d10a5 0x1b32494c6d50d01 0x176c344492b871a) (w 0x24be1cb8308925b 0x24c618d832d1081 0x24c43f883190fd9 0x24ce1f685b29263)) (q (w 0x136249ac67b0611 0xcbc401493787da 0x1b0249cc9270fda 0x24f6265893b8c8e) (w 0x24fe19283230fd9 0x1aca4a0c3cf0975 0xfbc26d49438d2e 0x135226dc6730aa6))) (q (q (w 0x1f2c38e494587de 0x42638c81088e3b 0x42a4a3c65905d1 0xa9412547198e32) (w 0x9ec13b82f89293 0x9ee1e784c284ef 0x15c24a5c2b3076d 0xaec16f494d893e)) (q (w 0x19a433688b8929f 0x254e2fc86b892a3 0x20fa4aac65f0d65 0x21ba4abc325065a) (w 0x1eb43c3495981de 0x256e11c841f0e82 0xba24aec66d0d09 0x24f24afc0e30596))))) (q (q (q (q (w 0x7a232c46508d2 0x6cc177446987de 0x25861b186b4927b 0x1d0e11c87090e85) (w 0x12f24b1c0e90289 0x19d41844965895e 0xe140f6830492cf 0x25ae167830892d3)) (q (w 0x92a4b6c64d0b0d 0x154c488496f8d36 0x25c628f84bc9223 0x228641a88a1003d) (w 0x130a4b9c3ef09b1 0x25d61e7851d01c2 0x92a4bbc1e90609 0x199426043918722))) (q (q (w 0x11a61e2846892f3 0x25ee0ca81970449 0xeda4bec5ef0d71 0x1b124bfc2b30dda) (w 0x199418549818d26 0x1d0411c49838cae 0x261633486848e83 0x18e24c3c5470add)) (q (w 0x112c2194989889a 0x15bc2b8847509da 0x12e40ad84f69317 0x12e615983b482b7) (w 0xaa630082a90c85 0x24524c6c38b0999 0x245608c881f1112 0x664409867b0615)))) (q (q (q (w 0xacc113498f832e 0xae417e49918bb2 0x26560d382e09327 0x9ea4cbc2bb05b9) (w 0x2240a249998a3a 0x11fc03184109337 0x267e1ed84be933b 0x1ab24d0c4af09ad)) (q (w 0x69c16d49a38d1a 0x269e072814c934b 0x5ec23a84f30aad 0xf4c2c849a98306) (w 0x26b632486ac9357 0x1ef24d7c52b0995 0x18544d8c41f124a 0x26d615d82f89367))) (q (q (w 0x1bfa4dbc6970d91 0x3439e89b98f8e 0x26f60d3820a9377 0x107c00689b90f05) (w 0x26fe2f786aa9373 0xb6a4e0c1d105f9 0x19142c249c38576 0x56428684f6938b)) (q (w 0xd741b8824a938f 0x27260d3858686bb 0x332383c7090e0d 0x98412547098596) (w 0xc3417582e9071e 0xb3433349cb858e 0x273e063812e939b 0xec24e8c2cd0495)))))) (q (q (q (q (q (w 0xd341d949d386fa 0x11b4301843293ab 0x275e1e286410c76 0x182c320825f0c71) (w 0x1a7c12549d98c72 0x277608184d093b7 0x27724efc2bb05f9 0xd941bf49e18a56)) (q (w 0x324f1c3b7076a 0xeba37fc7010dfe 0x182a380c2870502 0x279631d8641088e) (w 0x4fa4f3c34d0d59 0x1d0c3e249e980da 0x27b621f86a893d7 0x65c0f989d10611))) (q (q (w 0x27be16382e693a3 0x8e24f8c1eb0495 0x17bc35449bb9376 0x1cf639e823893e7) (w 0x160a4fac64d05f1 0x1e0c20f49f78c8a 0xdac1ab824a8f07 0x27e60ac84f686d7)) (q (w 0xba24fdc69d0a9a 0x98417449fd8076 0x280615c82ec93ff 0xc32501c31713dd) (w 0x19243624a05862e 0x1bec37c800c940f 0x1bee1c283ac8df3 0x133a504c34d0759)))) (q (q (q (w 0xe1c3654a0b8206 0x283e07c84d0941b 0x1f6a4edc5ed13b5 0x3fc09f4a1180da) (w 0x2856067813a9427 0xbfa50bc6970d95 0xc7443a4a1986e6 0x287633586809437)) (q (w 0xbf250fc0d30281 0x193c17e4a218206 0x28960818a23899e 0x832513c3db0b21) (w 0x5540b84a29834e 0x28b604b80b29457 0x157a517c9ad05b9 0xf745074a318a56))) (q (q (w 0x28d627c85649467 0x215a51bc3db0985 0x33251cc8470a56 0x60a51dc0e102aa) (w 0x1a1a4e7c181139e 0x12cc4b843218642 0x28fe0ac8170947b 0x5f2520c15502f5)) (q (w 0x3e42674a43818a 0x107c49287a8948b 0x2aa523c535124b 0x2340a642898512) (w 0x292e1e584c29493 0x1612526c4af097d 0x294616f8a4f8c9a 0x111e32084470c75))))) (q (q (q (q (w 0x167a529c4d310bd 0xdaa52ac4cf0c96 0x295e1da83b1053e 0xec41db82ab0701) (w 0x197c12d82e694b3 0x2d252dc25f0d66 0x127c2044a5d8146 0xb1c4fe8a0294bf)) (q (w 0x49425b84d893fb 0x12bc26c4a038cf6 0xd8c472836a94c3 0xd641b2824a94c7) (w 0x299e2ba85a094cb 0x1e343b6c7cb0ed9 0x29ae2e8868694d3 0x8f416481cb05cd))) (q (q (w 0x183c308895a847b 0x29be32585a494db 0x169a538c5790b5d 0x7442d04a7383b2) (w 0x29de02a814a94eb 0x3ac0a6803105d5 0x29ee15083b494f3 0xed41db838314c9)) (q (w 0x92c53289d294fb 0x274e53e82ad0542 0x15c253fc0ef05d5 0x2a0e28a8a818926) (w 0x2412542c68d0d81 0xdfa482c85d10d2 0x2a1e1d883b7055a 0x263a544c5410add)))) (q (q (q (w 0x145c2b84a8b823e 0x2a3e283856a951b 0x65c140811b03f5 0x269a548c3070612) (w 0x16a41834a93810a 0xc2a2d4c3870d96 0x51a54ac1d101f2 0x130a54bc14b005e)) (q (w 0x16ec3434a998066 0xa041da4a9b8cd6 0x2a761af836b06fe 0xec41db82ab06fd) (w 0x2a860518290953f 0xdac54e837f053e 0x92a54eca9f06be 0xedc1be8383055a))) (q (q (w 0x7cc1834aa38762 0x29be53784ce954b 0x1ae2553c1570695 0xe1c1834aa98a22) (w 0xf2c2c34aab8cea 0x2abe0ab8170955b 0x16ca558c5f90d65 0x3bc25f4ab380ae)) (q (w 0x2ade33182ea956b 0x3255cc4af1569 0x19c42d747078e0e 0x2af634686a89577) (w 0xdaa55fc6770b65 0xe0c1b54ac18542 0x2d2561c3b7076a 0xe541c84ac58142))))))) (q (q (q (q (q (q (w 0x2b1e0e282ea8723 0xb1c18682870615 0x2b262f7863e850f 0x5d24ffc9ff05d5) (w 0x15d42d24acb806e 0xa1e14389ca959b 0xc361c386750619 0x1b2a4e5c0a508f9)) (q (w 0x17042074acf93b6 0x1741834ad1893e 0x2a2e1788a8a95a7 0x2b560ca819914fd) (w 0xc1256bc65f0d95 0x45c0a34ad9870a 0x2b7634686c295b7 0x276a56fc3f115a1))) (q (q (w 0x2b8636886cd0c42 0x1a2c17d83730d99 0x2b045514ae38c92 0xab41db4ac19586) (w 0x194c368435f86be 0x98c0e546cf8d9e 0xe422746d1806e 0xa2602c8288889f)) (q (w 0x7e2368c1950da1 0x66416941f9832e 0x18ae2f4862a85a7 0x7da1fbc3c507ed) (w 0x65c0fe41f7832e 0x7ee0cb81fa83fb 0x72a305c5e70c15 0x6540e341cb832a)))) (q (q (q (w 0x7360ca81cc838f 0x7220e7c195039d 0x19bc50241c9832a 0x2b0e3368680940b) (w 0x23e2186c3110619 0x177c2fb40e781ce 0x17d62ef85f48bef 0x79a0f1c18f03c5)) (q (w 0x63c0f241e7831e 0xb160c882c483cb 0xf8a256c3bf0959 0xef41f243e3877a) (w 0x6be0c681ae87cb 0xf3230bc5e10c2d 0x178430a43cd8776 0x15de2f185768c2b))) (q (q (w 0x25a20d8c18d0361 0x4a426d48f9824e 0x25a618b89fc89b7 0x262a1b6c36d14b5) (w 0x19e44e8498b8786 0x275e11f89d693a3 0x119211ec2470479 0x19d42d442478a62)) (q (w 0x16a62f08a6c88cb 0x3247fc18d11fd 0x1bf400647058e0a 0x36381800c8dfb) (w 0x8e2381c7390471 0x1cfc11c47398e76 0xb163a882c48473 0x107a39dc77f083d))))) (q (q (q (q (w 0x1e1420f473f8f02 0x1dfe3c3841e8ea3 0x12b220fc789083d 0x1e5c25647818f36) (w 0x1e1e3cc84ac8f0b 0x12b23c4c79d0959 0x1ec42bb44ad8f2a 0x1e5e3d985768f2b)) (q (w 0x1d722bbc7af0aed 0x1f24396475d8f92 0x1dd63e487748e5b 0x1c0a3ccc7c90f4d) (w 0x1f2439d47038f92 0x12b63e484ac8e77 0x1d52387c7cb0e1d 0x1f2c3db47558f96))) (q (q (w 0x1bf63e586fc8f37 0x1cfa39cc7cb0e71 0x1f2c2bb473f8f96 0x1c563e387148aef) (w 0x1cc2394c7c70e51 0x1f1c3b747318f8e 0x1de63e387788edf 0x1e12162c7c70589)) (q (w 0x1f1c3ca47858f8e 0x1c463e087108f2b 0x1e423a5c7c10e95 0x1f0400647918f82) (w 0x8e63e08238801b 0x1c8a3a8c7c10ea1 0x1eb43b847238f5a 0x1dee3d6877a8ee3)))) (q (q (q (w 0x1e8a3c9c7ad0f25 0x1eb43d5479d8f5a 0x1c163d687048f47 0x1e023bfc7ad0efd) (w 0x1da43b347818f5a 0x1cde3b487368ecf 0x1d3a392c7690e49 0x227400f474f8ed2)) (q (w 0x10a6214801e8ed3 0x7a1e3c3c7003d 0x205c00f43c38786 0x1eae44d801e8f4f) (w 0x7a1dcc3b9003d 0xf2400f43c5878a 0x108e211801e8793 0x7a217c42f003d))) (q (q (w 0x224400f47ad908a 0x1ec6452801e8f5f 0x7a3d9c8a9003d 0x21cc00f47b79112) (w 0x1f1e44a801e8f83 0x7a3e4c7f5003d 0x217400f47cb911a 0x7e3ec801e8feb)) (q (w 0x10ca00ec01d0865 0x5421947d99036 0x6600c8432802b 0x1da2219c8330fb1) (w 0x62c3d347699066 0x1eae41887aa8f4f 0xf221dcc8190771 0xc6447c43c98336)))))) (q (q (q (q (q (w 0x1e5e0c987968fb3 0x1e522bbc1930aed 0x202c3d647958326 0x1ebe41387ae8f5b) (w 0x1eca3d8c8390f61 0x207c3db47b3907a 0x1f0640987c08f6f 0x1f223e3c82b0f8d)) (q (w 0x208c3e547c98fd6 0x1fd640787f48f97 0xc1200fc7cf003d 0x69c52847cf93a2) (w 0x206e0d38588902f 0x21160d3896d05b5 0x217615f82bd1375 0x5400c801d1141))) (q (q (w 0x293c16d487391c2 0x7bc33c85b29113 0x224613386b4911b 0xed244ac06d0421) (w 0xf2c260489b8706 0x229630686c2913b 0xb24454c03b05cd 0x1914354423d847a)) (q (w 0x97c4b748e18b0a 0x26ea12fc6b90d6a 0x1b320eac1d503b6 0x9940e548f98d2e) (w 0x197c17382e90076 0xba24b6c6b90d6a 0x92a11ec2c9047a 0x2da155c2ab053e)))) (q (q (q (w 0x674368821100c6 0x3ec37f496f83fe 0x27f61b983ac93a3 0xdd410581a30e81) (w 0x2602527c37705ee 0x1a4c27549818a4e 0x296e0ec8a6694a3 0xaac34d82c9154d)) (q (w 0xbdc1074a6d8766 0x6341054ae5827e 0x12d44e34ae7831e 0x3324e3c6990a96) (w 0x2bae25b8ae98246 0x37e06f81550596 0x1f5443f88130555 0x3ec3828a4e95db))) (q (q (w 0x2b9409d806b00ce 0x2b961f685b6949f 0x2bbe03580670e0d 0x1c1c16080fb05f5) (w 0x68c0eb81d30e86 0x2bc6108820f0352 0x3ec579c2c305f5 0x2bd45778af095eb)) (q (w 0x2bc61c2830895df 0x19ec16383110256 0x82c54a813a95ef 0x2be633988f8952b) (w 0x2bee1c2838d1109 0x2be257ec64f05f5 0x3438b4aff871a 0x12f238bc0d701fe))))) (q (q (q (q (w 0x12bc28f8b0181ea 0x135c09483c29607 0x72a582c6590596 0x2c14176896f04b6) (w 0x13e41ea85610a46 0x12bc0ff84bd097e 0x16140d483cc960b 0x33c54a4b078b06)) (q (w 0xc444f782e9033a 0x1cec3cf8500952b 0x19ec1638a949613 0x2c2e0ec85a4952b) (w 0x3de07180f70771 0x23ea586c4510d69 0x146c4a048fb87ce 0x15442a58872961f))) (q (q (w 0x2c4e32482f89623 0x63417e81370419 0xbf258ac18f0322 0x643d94b1783ae) (w 0x2da58cc8e9002a 0x23e2040c0950102 0x1dc5624b1b8db2 0x2c761c683b2958b)) (q (w 0x2c7e0508097015d 0x1bea590c3110611 0x161441246fb8622 0x2da591c18d0326) (w 0x3fc4e84b258da2 0x4f2593c2fd13a3 0x2c9c17a82c301ae 0x2c9e38a820d0352)))) (q (q (q (w 0x161c188819d13dd 0xeec1e0888f10e2 0x2cae09589a09653 0x238a596c1291289) (w 0x2cbe2ef85e50d56 0x1c0c598c75306a5 0xbe259ac33d1667 0x81c100873d164e)) (q (w 0x192432286910b0a 0xdec11c8762840f 0x179459a4b27866e 0x2c0259ac6af0d52) (w 0x2ce627c8b37895e 0x291a59dc5e50d51 0x2cf64d186ad0d1e 0x291c3a083370d85))) (q (q (w 0x4a44b94b3f8efe 0x162403583cc92e7 0xb043284b418422 0x2d162a884d49687) (w 0x2d1e09483ef0032 0x142c28e83d50f5e 0x233425784bd097e 0x1ab25a4c0f501be)) (q (w 0x199425e4b4b8d22 0x5d436882ed169b 0x13e407a8361169f 0x20456288a096a3) (w 0x2d5628e887296a7 0x2d5e09181291141 0x2d6613882730d85 0x2d6e58a8af71021)))))))) (q (q (q (q (q (q (q (w 0x2d7613882730d8d 0x22925afc6d91285 0x2b143d848a58d16 0x2d8606f84a30102) (w 0x18fa5b1c09706fd 0xe0457c4b658c1a 0x1bb45afcb5f0c02 0x2da6067814096cf)) (q (w 0x2d860c28b610fc9 0x2dae39d87b50bed 0x2db62ef82530876 0x2d825b5c5df16d5) (w 0x2c4c5ac4b619606 0x2c72589c27104de 0x1c0c3a24b1d8dc2 0xac2c44b6f8536))) (q (q (w 0x2d861498b6096e3 0x180435988a50c7d 0x1bb41d9837306fe 0x1e2a452c87f1026) (w 0xbe25b9c4850e76 0x8045b78b7586ea 0x160c2c4864d049e 0xf045834b77886e)) (q (w 0x12143c6876d0e7e 0xfb42694b0796ee 0xb045ba4b778cee 0x1ed42c387030402) (w 0x17dc40a83bb0782 0x1dca5b5c5df16d6 0xeec01583cd0e0e 0xf040d489b896eb)))) (q (q (q (w 0x2dd42c185890bc6 0x2ec07f8b6b1646 0xb1c18882e89373 0x26e629389b896d7) (w 0x2de637c871301ad 0x23e25bdc6d7136d 0x19ec5954b7d872e 0x4fc10282fc9657)) (q (w 0x1bf43d4853496ff 0x2e0633989a08f53 0x2d9a452c3631149 0x2d9e442887f1026) (w 0x2806328819d1401 0x1cf25c1c5e30b09 0x4fa162c33f058a 0xa5c24181411372))) (q (q (w 0x149c22e8b0700da 0x2bdc441833f9626 0x149c5b6883711c6 0x16924dcc8a308ba) (w 0x2dfc46d82050c9a 0x3e41ee83ed027e 0x81625789a109a6 0x246c09681250f61)) (q (w 0x220c57bc4af1342 0x81429188ef0ce6 0x2c0c4dc88ef0ce6 0x2d842b285610a46) (w 0xa6c3a7841e840b 0x2d6412885df0be2 0x268c293852d0d52 0x2c7444249b98d1a))))) (q (q (q (q (w 0x2bec1b083ad0622 0x9c413782fe9607 0x2dbc19c8650960f 0xefc40a88970782) (w 0x268c4dc8b5904a2 0xb437f4b138d1a 0x15fc09b813301fe 0x194417d80910afa)) (q (w 0x1d1c3a483390e1e 0x2c9c14d8b6f15ea 0x6a4106402d84a6 0x1d6409b80ff001a) (w 0x9bc1a98af505fe 0x139c016823304e2 0x17c45238b3d0d1e 0xbe2048cb1504a6))) (q (q (w 0x81c100857d84e2 0x1aa447082510c92 0x2bd425642018d5e 0x1a44356802d164e) (w 0x94c14d8b6f0e8a 0x1bfc3ab402d8be2 0x83435681a906a6 0xbe409b80ff0c92)) (q (w 0x9bc57a820785fe 0x106c016823304e2 0x2c5410082530122 0x8062ef8b3a8123) (w 0x229c256c3611639 0x6145898b030122 0x246100829305aa 0x1c6c086800101ad)))) (q (q (q (w 0x2ec39d87510e26 0x1b40a0813f1652 0x117410082d51626 0x268c1a685270aca) (w 0x634686a90be2 0xb0430a85750ca1 0x1dfc3e1895b167e 0x63c0c6820c81af)) (q (w 0x1d443c380d6821b 0xf04500858681af 0x4345ba80d7077e 0x4fc06780bb01fe) (w 0x4589806d0282 0x2d641a682510be2 0x1a344d185270d52 0x62b2845d0402))) (q (q (w 0x35e2f982510d5d 0x1e4c35485f10909 0xa6c5b7874d0d22 0x159422e80d70402) (w 0x1e343aa83528e1f 0x80416a8b3d090a 0xdac58e474988ba 0x1d2440c8899114e)) (q (w 0x17bc30c863e8e93 0x168c2c186e11126 0xef41dd83c1114e 0x1d263a485648b47) (w 0x17c421b89f70d51 0x9b411987488eb3 0x1d6406b82930e1e 0x1d32387c0910aca)))))) (q (q (q (q (q (w 0x161c14d83cd0ee2 0x140c681930462 0x15943ac80d70e1e 0x29a4242470f8122) (w 0x27de2bf86508e93 0x2e0446e86771341 0xefc2738a469403 0xce450085750ca2)) (q (w 0x148c10086910d5a 0xd4c59e4a0181f2 0x1e8c3a98535083a 0xb5450087410e06) (w 0xa5409f810d0402 0x43ac870f00da 0x35c048856508ba 0x2d6c5b74091840a))) (q (q (w 0x268c4798b5d066e 0x106420d802c883b 0x2cd43a68793090a 0xb606b82010536) (w 0x9bc57a85a3040d 0xa4c119827104e6 0x11fc0c2802d01ae 0x10745818b150eb2)) (q (w 0x2442b0855f030a 0xb54102820101ae 0x1342d2402d8526 0x9cc1378a668123) (w 0x8162ba858481af 0x167a103c36316bd 0xf3220ec46108ce 0x12c04845a38ee6)))) (q (q (q (w 0x1c3e01585868123 0x23ba3a6c4370799 0xfb455f4a018aa6 0x29a646e8a478b82) (w 0x160a55fc6190c81 0x6a45b84b138aea 0xc441b189ee962b 0x106c20b84849653)) (q (w 0x6400e87c09677 0x13b4228854f002a 0xd8c490894316ce 0x1146441888510fe) (w 0x220a59ec387075d 0x11042c44b3f8dda 0x1bb44514b5b887a 0x19ec095830e96bb))) (q (q (w 0x1db63b683cc96bf 0xdfa5b0c0cf12c9 0x17843604b718c02 0x1b844774b7f8bca) (w 0x3ec38b4b858dda 0x1b3a38bc13f0282 0x236c5008b878c32 0x2d8409d4a0191de)) (q (w 0x2e261f685ac96c3 0x102a5c5c5750121 0x117c3604b8d8946 0x2e0a5c7c52d0ac6) (w 0x9443554b838bbe 0x1a8c4fb4b918be6 0x27de1638b208d47 0xf0a590c0bb16f1))))) (q (q (q (q (w 0x2ce40164b93807e 0x17cc4e28b90805b 0x2e460f9830e938b 0x12f41f780e30f5d) (w 0x2e5625784d91236 0x1eba509c0671425 0x12bc09681251236 0x2e66014820c972f)) (q (w 0x23241fa867709b9 0x83406f81d90f5e 0x8403581410052 0x284c44788250e0e) (w 0xbe25cdc0fb01f2 0x16942d3864d0d7e 0x234c46481d907c6 0x1df44d086730cee))) (q (q (w 0x284c25780f91736 0x1eba2d3c45d0a46 0x284e00a801d0032 0x842016c02d1691) (w 0x2bda5a4c1a900d6 0x12bc49b4af78cf6 0x2e7610182fc9737 0x4fc0a0804b1641)) (q (w 0x27da590cae7041e 0x20e45314b9f8cf6 0x148c4794a6386c6 0x12bc07a84c09743) (w 0x2e961b986c49747 0x22125c9c1951725 0x1bf429380fb1702 0x2e9e07c85230e7e)))) (q (q (q (w 0x1f9a5d4c2b70fa9 0x10dc3a44bab856e 0x1a3c29a44378e9a 0x79a29ac9a30d5a) (w 0x1bf4119833715ea 0x17cc1e0857506a6 0x2b9c10588e10b0e 0x2c0a3a4c7551692)) (q (w 0x2e9c29382ff15da 0xefc328474d8e7e 0xcdc59a857f0e9a 0xcd411983390d22) (w 0x1d240d1820306a6 0x8045a48ae705aa 0x2a543aa806d00ce 0x1cb43cc8535069a))) (q (q (w 0x10dc242878d0f16 0x158422e8b4900da 0xbb229ac5650eb2 0x3e44d083610cb2) (w 0x6740a080cf027e 0x148c29a857f8422 0x2be450045358ac2 0x15cc2ba81d114d2)) (q (w 0xbec32882fd06e6 0x4ec5c280bd08a2 0x2e9c29384e709d2 0x1e3429186fd0e7e) (w 0x1ea205ec45d090a 0xbe409a80fb149e 0x1624326820305fa 0x2f420b843b0b06))))))) (q (q (q (q (q (q (w 0x1b421b806715ce 0x160a05ecb4908ba 0x229220bc5df0bc6 0x220c3ea8b67056e) (w 0x105c291847f017a 0x2d2422e806d086e 0x1e6c2fb4451952a 0x161c24281a30f1a)) (q (w 0x10561e084150b06 0xd8c57b80bd1105 0x10dc20b841508a2 0x11742918b4900da) (w 0x158429a85230afe 0x2f659c802d0aca 0x105605284910165 0x19640cc89730785))) (q (q (w 0x246c25f896f05da 0x3d425782b70946 0x2d1c00f443781be 0x10dc25787e11236) (w 0x614285851d01be 0xb459b80bd06c2 0x2d8407c8b94817b 0x741e244378ce6)) (q (w 0x2b8415683b288a3 0x12fa274c6e1071a 0xadc32184d307f6 0x1b435487dd0bde) (w 0x4ec09f8ae3019e 0x159423f86e10b4e 0x19cc25785610a46 0x21e45cb830c8a6b)))) (q (q (q (w 0x81c46845358a6a 0x13e42b085230a6a 0x233441386e1086e 0x1dfc3dc85f4840f) (w 0x149c12c843b086f 0x15942b089a30d52 0x1a345c78b3709f2 0x81c469888f1196)) (q (w 0x14d63e28614840f 0x33c0368b050fb9 0x209c2d3813b027e 0x15fe23f8a9510f2) (w 0x9ae04b860104d5 0x13e42b2857f0ac1 0x81c4688363166e 0x20456287ae840f))) (q (q (w 0x1f7406f82b70946 0xb405e8207030a 0x2f61c086ca805b 0x81e1d98b710c85) (w 0x15fe30e81f30b5d 0x1f6a2d3c2930959 0x2c84256806d056e 0x169c4438b4905aa)) (q (w 0x643db44ad915a 0x169e459801d002a 0x2d422fbc0f5169d 0x3d45b5474983fe) (w 0xd4a3aac34d0e9b 0x21d23cccaef06ea 0x107c3ad87990eaa 0x43ac85f30efe))))) (q (q (q (q (w 0x15944d186a90a4e 0x1a345c787490ac2 0x22c4443881d05aa 0xb445684ad1172) (w 0xc441c183ae8003 0x50458a87168e93 0x122405380b48e2f 0x1c5c031806d0fb6)) (q (w 0x92c150874910ea 0x180434d86990b4e 0x1ae435a85ef0bfe 0x207c45982d509f2) (w 0xd8c4568887103a 0xe141d740a78dda 0xcfc43a47178622 0x20741498b6d0e2e))) (q (q (w 0x1bb41b188b1110e 0x1584293856508ba 0x22e445688b7014e 0x2b34457433f895a) (w 0x11f40e883dd0b56 0x188c05482910c82 0x1a642d3824b06fe 0x1ad42ff86010d36)) (q (w 0x1bb440f88b30d72 0x158429183630a3e 0x2c8223ec56508fe 0x11f415b87db00da) (w 0xcfc5a4888705aa 0x22b400088b7014e 0x13e42fb4001805a 0x107c3ad8798814f)))) (q (q (q (w 0x14b429389b90efe 0x1aa42f985f11346 0xddc599433f8d1a 0x17cc19f88f306ea) (w 0x1a3405389a30d52 0x221c40e81ff05aa 0x21d458e88b91162 0x1f6c15b83610df6)) (q (w 0x2d92053c8ad030a 0x1a2c2d386c30922 0x1ae435985210a1a 0x29b41b9837f0c02) (w 0x22e405388b70dda 0x1f6c1b082b7163a 0x22cc40f8001030a 0x196c3694001805a))) (q (q (w 0xfbc09684d8805b 0xf3c20440a78cf6 0x15240298873092a 0x19cc47d84d309b2) (w 0x135219fc3ef095e 0x2b8223ecb571622 0x2b3a256c6e10702 0x1b8415682a10702)) (q (w 0x17de2ba85868b57 0x1aa238bc3610e99 0xadc1d947498876 0xadc25182068e9b) (w 0x118c2d242078dda 0x1d560ec857514b6 0x16ac2e08619088d 0x2dda3ccc6e10c32)))))) (q (q (q (q (q (w 0x183436047a9895e 0x17041f6840e914b 0x122424a887292df 0x280634d86b29373) (w 0x1582527c61d0b69 0x645c94a6989f2 0x14b4293877e94db 0x14b42938782952b)) (q (w 0x23a400e8b18959f 0x2bb62a988a695c7 0xdaa4a1c6d51285 0x2a7c54e8a57051e) (w 0x2a76241856494af 0x2bbe15682a10495 0x2bde0cc819505cd 0xbba17ac2f50ca1))) (q (q (w 0xd8457b4af986c2 0xf9c1f784509607 0x2c16257891a88a3 0x2c661f3855109a5) (w 0x16cc2d6828b03ed 0x103c01984068517 0x2cce07184be9643 0x82a454c8a905d1)) (q (w 0x2c344a14b3583b2 0xfbc09684d49287 0x2ce625b83c6961b 0x5d25a7c1290f65) (w 0x28c0594b518132 0xf2c2fb4b618546 0x2a961c98aa496cb 0x1b6e33486db0d01)))) (q (q (q (w 0x27ae0ef89eb0c2d 0xf8a20ec41d0ac5 0x78417e4b67809e 0x1cf438289d116db) (w 0x116c2cf4b718e82 0x107620e8b7788be 0xc1a5cac44310e5 0x17bc3574b9783d2)) (q (w 0x2eb62a484d2974f 0x6ba5d7c1230f5d 0x17042d64bb184ae 0xf4c0e54bb38c32) (w 0x1a263798688976b 0x121c2b74bb78baa 0xa340554bb98a8a 0x1a12146c17f02fa))) (q (q (w 0x3740a346e78dce 0x2ef623a83f69777 0x5325dfc07b0f59 0x1eb25e0c08501d6) (w 0x130a5e1c10f022a 0x17e43584bc58a22 0x2f263328ab4978f 0x51a5e5ca790066)) (q (w 0x18642d54bcd823e 0x15455945ab8ce2 0x2f3e2fd86429567 0x5224c2c6dd1309) (w 0x17bc2c14bd180aa 0x135a5eac57517a7 0x1b6450b4bd7823e 0x2f6e374868497b3))))) (q (q (q (q (w 0x260e08f898309b1 0x52a5eec07b078d 0x148c5964bdf822a 0xd7c1c083b097c3) (w 0xfc2c581ca97c7 0x51c029814c8b17 0x2ed61ea8bb497cb 0x2f9e17589ff0395)) (q (w 0x163a341c66b0d05 0x1fc0a14be98af2 0x49c3d64beb81ca 0x2b4c5024bed8242) (w 0x2aaa502c2c70cde 0x2b4e0f9862715ae 0x24825f7c05d03f5 0x11aa5f8c3690a3e))) (q (q (w 0x17143434247848e 0x2fce25784ba88d7 0x12ea5fac66911f1 0x4b45304bf787a6) (w 0x2fe624f856e94c3 0x2fee0c7819105f1 0x2ff61df83bd1415 0x15aa4a5c3231295)) (q (w 0xf425e4bff8dea 0xb2c5c94c018976 0x221a601c2ef05d2 0x3141dc4c0597fa) (w 0x302615d8650980f 0x1fca605c3c1077e 0x18843674c0d9416 0x301e0768c06981f)))) (q (q (q (w 0x183430c859f1125 0x194434688a70d92 0x1b261e083bf077a 0x130a608c49f0acd) (w 0x1ad2609c0f307aa 0x19cc4954c1586d2 0xee2495c68d114e 0x194260bc0c501e6)) (q (w 0xef45224c198d1a 0xfa42d64c1b877e 0x307e3388625183b 0x26ba610c587111d) (w 0x2d0a611c3bf077a 0x12bc488433d867a 0x2e2633b8b889223 0x30961df83bd099d))) (q (q (w 0x1b3a109c2130b5d 0xee2613c61f0a86 0x60a614c01d002a 0x7146104c2b88e6) (w 0xee41b082ef033a 0xc9460383c10776 0x30be0638146985b 0x30b66038325185a)) (q (w 0x306e6038c1b028d 0x306c4438119152d 0x306e6038c2f0772 0x30be1dc80850289) (w 0x2722618c67709b1 0x12fa619c3c10776 0x30cc4478c3587a6 0x301c257884310b6))))))))) (q (q (q (q (q (q (q (q (w 0x30cc4474c37985a 0x306c1968c369873 0x30ee13281c6986f 0x3e461780cb1869) (w 0xef461984cf111e 0x30b442d8c07077e 0xcb44218c37110e 0xda435c4c079836)) (q (w 0x30b619681469837 0x24da617c08d0291 0xef458549378cee 0x2ed425f4c378782) (w 0x6ec1dc80cb187b 0x67461081c50382 0x2c82610c3c10776 0x170444583ed093e))) (q (q (w 0x30dc44380011126 0xbbc19188431416 0xefc1de83b906c2 0xc8c2ec8220987f) (w 0x2b3442181d10566 0x310644783bd186e 0x301462089371125 0x32e61f80cb018e)) (q (w 0x30d4332836105d9 0x1fcc4388c210196 0x151c36740cb980e 0x32e07b80ca9843) (w 0x30fe30f85550d9d 0x1a3445382b31639 0x17bc34586b71146 0x194444783bb0b06)))) (q (q (q (w 0x2f235bc3bf0782 0x229c31086e10ce6 0xd9453288a30d1a 0x1a2c42186b706d2) (w 0x2ff444386511866 0xf041df88991032 0x21c415d8c070fe6 0x2f644780cb10b6)) (q (w 0x305c065c4af1869 0x1fcc05e8bfd110e 0x51205ec871180e 0x29161df83bd148a) (w 0x301e26b847509b1 0x2fd260bc51f12c9 0x171450e4bf58daa 0x310e611888a9883))) (q (q (w 0x311625e844b097d 0x2872623c2ab0765 0x71451345bb8b76 0x289e25784d2943b) (w 0x3126269805f09ad 0x312e1df83bd0995 0x1a02626c10305f5 0xf4c2c64c4f8baa)) (q (w 0xad615a864098a3 0x3a45fe8a450fe5 0x29164388bfd0fe6 0xef4522807b1819) (w 0x291643880bd077e 0x12f427c8be10ac1 0x12bc5874c0d895e 0x24dc2d2889298a7))))) (q (q (q (q (w 0x1a34328812905e6 0x2d7437088a7095e 0xbce1e083bf077a 0x229a62acbe111e5) (w 0x1b1226dcc5509b6 0x1b64453890317c2 0x2f417984db1146 0xbce4388a45110e)) (q (w 0x228c34682f518a9 0x13cc2a8801918a6 0xf041df8899165a 0x229c5768b8085eb) (w 0x221c17980f905ea 0xbce43880bd148a 0x12bc26dc0e912e1 0x2e062448410948b))) (q (q (w 0x2f8603d811512c5 0x13d627a84f10979 0x295a5f0cbe10179 0x295e19188991032) (w 0x17644c88061081d 0x1f5c0c2856308fe 0x295e191807d14ae 0x221a62acbfd0001)) (q (w 0x158427c8bfd17e6 0x2bc5b183b298af 0x2840ab82ab00ee 0x20640c283610fae) (w 0xf4c62b87d79132 0x295e52b884318aa 0xf4c25d81631869 0x12bc42d8c33111e)))) (q (q (q (w 0x12ec0b184be96c7 0x315623f855e82c7 0x210c15d81610d6d 0x12bc0b183d316c6) (w 0x1fcc42d8bfd110e 0x1ade2a88b2c82c3 0xf3c0b084f5168d 0x221c257889902c6)) (q (w 0x5863f98a5717fa 0x229c35e82f505f5 0x1a2c49588a315fe 0x58e29182bb1816) (w 0x216c07a87d71819 0x1fcc0b08c0502c6 0x21c41798be1017a 0x221c2a08b2c82c3))) (q (q (w 0x3a43f9416397fa 0x51217ac16305e7 0x1fcc03d82f5022a 0x2f40b0888b02c6) (w 0x309444340bd90e2 0x58e289856c82c3 0x15c217ac2b30c85 0x12dc06644f58dee)) (q (w 0x1f5e08980db0596 0x13d2495c4b30979 0x295e28984f5893e 0x280257fc0191851) (w 0x226457f4a018bf2 0x2d1e2598c3495ff 0x2d8e24385450ad1 0x2f8623784710d9d)))))) (q (q (q (q (q (w 0x3062602cc490789 0xee2606c3c1077e 0x171c3434c1981ba 0x30660768c189853) (w 0x315e24e8099016d 0x223a62cc4890c81 0x147c4a986b917a6 0x18ea5e9c3c10776)) (q (w 0x2f4a62dc64308e2 0x2d764518b5d06d2 0x206411d8aed0959 0x299445386731132) (w 0x2ff444388991032 0x2bb42744bd390e2 0x221c45386731032 0x2bb65e9887117fa))) (q (q (w 0x5c238ac7150ead 0x2bfc1b080f50a3a 0x221c05e85510a96 0x1a34605885b17fa) (w 0x23d461e475790e2 0x2f41b082ed1296 0xae45fe8887095e 0x216c1e083bf0ca2)) (q (w 0x2d74576868d1816 0x302c42d80f510e2 0x21c45ae8aed0d1a 0x2ba458283b89297) (w 0x216c15c8b2d01ee 0x1a343ab8c0b0ca2 0x12bc4a586e1114e 0xefc5ae8bfd110e)))) (q (q (q (w 0x3de43880bd0782 0x1d5e0a0899d0ac9 0xee24a5c3d3080d 0x27aa4cec11d0226) (w 0x1a44566859f0356 0xef460686510b0e 0x225c40a83bf0832 0x21c415d83c10776)) (q (w 0x25bc2918c548833 0x1b8436448978f52 0x19c434582bb0a46 0x1a3445384191126) (w 0x221a20cc8711816 0x1064364c4cb1222 0x3dc3f983bf077a 0x21c4605868d114e))) (q (q (w 0x1b22488c51f1146 0x3dc3f983bf077a 0x2674076899e8d93 0x25be257867309ae) (w 0x309407c838d02fd 0x1b24291896f110e 0x229c07b87f3017a 0x228c4388c0b0d1a)) (q (w 0x1b26488888f0a3e 0x3dc3f981190289 0xcc03d83b890e3 0x221c3eb8ab910e2) (w 0x2f41df83bd0996 0x21c607b87f301de 0x246c4ce89450771 0x1fcc05e84af0fae))))) (q (q (q (q (w 0x1f5e438852301ee 0x2141dc84b30e11 0x3e40be814500a2 0x2f43eb8887184a) (w 0x148c07b87f301de 0x1b2442d805190e2 0x1c261f885ac8d93 0x1f5e25786c90979)) (q (w 0x132a179c0f705e5 0x223c3eb88870832 0x130c1df83bd07a6 0x14442d82f30d92) (w 0x3a40b840519146 0x20640bf839906ba 0x3dc3f980bd1132 0x26bc45380510d92))) (q (q (w 0x132c2918c2501f2 0xefc52b888b077a 0x3dc52287f2817b 0x14605e888700a2) (w 0x135a05ec3d317e5 0x47c4d040f7896a 0x30ec2c642f38cf6 0xefe33083998b22)) (q (w 0x51a20cc49f0821 0x3745a346c981d2 0x46c03d814a8faf 0x3e408f81609033) (w 0x21c613c861682c3 0x12ea488c6d50d09 0x15c4c1491b8a22 0xc824a2c67b00aa)))) (q (q (q (w 0xc6c02843218cde 0x52c03d8c1892df 0x1440b0896f028e 0x25be39881e682c3) (w 0xbf2131c263038d 0xfd459c4983920e 0x267633b84d509ae 0x267e0dd82c905cd)) (q (w 0xc1a4a4c29d1291 0x15c1fb49eb8cf2 0x2916203841108ee 0x2ba622084e1083d) (w 0x2732576c6771735 0x19c42da49cd8cf2 0xddc4ad4aff8c32 0xfc0e34b3986ea))) (q (q (w 0x169413c81e2968f 0x15e44464b5d8b3e 0x272e24589ca911b 0x1f22175c0f505d5) (w 0x200400a8019003a 0x290e0618a429737 0x2f4e24384930031 0x2fce081890705f5)) (q (w 0x1aac014870715d1 0x303616d86ad05ba 0xa2418d81170609 0x217642e82dc9833) (w 0x2eb633984b51759 0x2232612c3510d59 0x143c4a045bf8b7e 0x41c58b81b0911b))))))) (q (q (q (q (q (q (w 0x1d0439e87050e52 0xb6c12b86ae8e53 0x13c267494186a2 0x2e5a61dc10705fa) (w 0x47c26c4b978706 0x1cec25383e298ab 0x20a42d085a50c1e 0xf343b585c10eea)) (q (w 0x209459185870be2 0x6440c785cd0ca2 0x64c0c68009000a 0x3176346882d102a) (w 0x158a552c6791549 0x31862958c5f830a 0x1332556caad0981 0x29c2631c6d30a46))) (q (q (w 0x13e44f94a7183e6 0x3196077814293e7 0x20a249dc93b0999 0x2b344144c678b42) (w 0x103c0c783dd07da 0x31ae036814098d3 0xbf24a2c9450295 0x1e9a636c191031e)) (q (w 0x31be00a8019003a 0x2fea638c5230f51 0x63c5104c7386e6 0x1c5c4088a218322) (w 0xec41b6837e98eb 0xd8c417818b076e 0x31de14983b286db 0xd8c191880915ce)))) (q (q (q (w 0x1c5c4088bfb06e6 0x18643388a1698f3 0x47408987a698f7 0x31e41b64c7d960a) (w 0x1d443c3436d8dda 0x2b9c14983ac98f3 0x2022640c80918ff 0x148c3674c8395ce)) (q (w 0x15446374c858c1a 0x832643c82f0a96 0x14ac3604c8980c6 0xc9c3444c8b8d1a) (w 0x17d43554c8d8baa 0x324633886cc991f 0x31f62578c7d126d 0x2042527c1eb149d))) (q (q (w 0x27f438b8c9397f6 0x62c1598a4f06d6 0xc8c1f68677105e 0x17457649fd8b92) (w 0x1c5c33b85b30516 0xa2e2e089fd07da 0x208456880630219 0x202414585790002)) (q (w 0x31f43f483ed13fa 0x3bc0a3428b898a 0x3e408187e9064a 0x20440c8818f05fa) (w 0xa2e145881d0e2e 0xd5e1918357133d 0x31cc4cfc3610759 0x252419187171022))))) (q (q (q (q (w 0xd5e417818b06ae 0x2bc05a8449190d 0x1b43e680a30306 0x2b9c086829300c6) (w 0x31b463f80f906d6 0x31d440e882f0316 0xd5c40487171022 0x18c07c8c648893)) (q (w 0x1c5c4088c6d021a 0x11224fec3571012 0x20444fe87e918e6 0x1d3c14d44498e2e) (w 0x1b423183e30efa 0x2b9c08685a10b4a 0x8b40c98009031e 0xc943f48c750462))) (q (q (w 0x20a41ab88090892 0x1db43bb43578516 0x16942f8846307c6 0x63c59185870b42) (w 0x64c0c68009000a 0x209463a836d106e 0x1126145882906ae 0xd7c1b5838114f5)) (q (w 0x26c430b435f97c6 0x2054118868d0d1e 0x20dc59185f1105a 0x16942d0846306da) (w 0x20a41ab88250326 0x2ad2145c18f0516 0xf2c1458651094a 0x209422487e90b0e)))) (q (q (q (w 0x64c0c6819106ae 0x16142f883cc8517 0x64c0c680050b0e 0xdb61c384b886af) (w 0x30d2224c1850ac1 0x142c63744b9894a 0x13423a7c82f0a3a 0x1d3c261476d8266)) (q (w 0xf2c3b5873b08b2 0x2c8c2c385f106ae 0x20b440a84b9104a 0x33c0c98651094e) (w 0x20340c6819105be 0xf4c26044b98516 0x205630f8c588e9f 0x2b9c14986e10765))) (q (q (w 0x20441c383191012 0xdec5fd482d9442 0xc6c38988110eba 0xd3441687e901aa) (w 0x140c882df05b6 0x8d4118818d0016 0x1a3441d828b101a 0x3e40a3482d8972)) (q (w 0xa4c5248c8293fb 0xbf44088387075a 0x20ec0c787e913fa 0xd3416f80cf0d1a) (w 0x20340c8818d05b6 0x32024fec4b90516 0x18342d088290b7e 0x63c2678c6307ba)))))) (q (q (q (q (q (w 0x293e1c386750326 0xb3440489490759 0x3e409a8967021a 0x28844088387149e) (w 0xd343528b2313fa 0x62c0c882df05b6 0xa2c406818d105e 0x1a3441d86470d16)) (q (w 0x260a25cc82d0972 0xb3418346a58206 0x259e1a6897c905b 0x20340c6819105bd) (w 0x1974260497d8516 0x292e0678a4a93fb 0x293e1d9834d05b5 0x51253dc32d0761))) (q (q (w 0x1c5406a4ad180c6 0x8b4005800506aa 0x11bc2b84005846a 0x1625c80048017) (w 0x64425386930ca1 0x10e428047158326 0x25f400282da97c7 0xa2c406818d0322)) (q (w 0x1304623844e800b 0x204432e8269070a 0x288435a86b902ae 0x33c1b4817502e2) (w 0x14417818b12fa 0x12e441b85110dde 0x1d741bc838a988f 0xd540998753099a)))) (q (q (q (w 0x25f451082db0ac2 0x64462388210a56 0x8d4118822d031a 0x14145880d0972) (w 0x4cc1bc898c98b3 0x1d743ce8be30ac6 0x8b41aa87530eb6 0x14ac25c82350462)) (q (w 0x116c32389ae845b 0x8b416d4231971e 0x6444be87151442 0x14145880d031a) (w 0x19e4538400598b2 0x146238820845b 0x8d61668aa6800b 0x20dc0028bf11075))) (q (q (w 0x33c4b840058972 0x1bcc2ea8ac28973 0x1d761988bda8e2b 0x1e7619680830299) (w 0x190c4c6c4710c55 0x12bc48c4a218c76 0xdcc1a68c7694e3 0x311e0678c1697b7)) (q (w 0x20dc002881d12fa 0xdcc18c8c9298b3 0x318e15983b3076e 0x207461a8c691049) (w 0x1f3462e84a3000a 0x1294086806300da 0x64434681930ca2 0x1f3463188088f9b))))) (q (q (q (q (w 0x20340c682db069a 0x1f360c88c590516 0x20bc0c5831b13a5 0x2fec5ed8ae693a7) (w 0x318c40489d31022 0xd3406787cd0fd2 0x6340c882db12fa 0x320a3e6c28b101a)) (q (w 0xd341d98c630526 0x6445fd82db06e6 0x1fa6145880d031a 0x64434f8aef149d) (w 0x20340c6882f0316 0x1fa440883870516 0x319a0c5c7cd1076 0x62c365860d0c32))) (q (q (w 0x63c3f48811070e 0x1f3441d86730326 0x1daa0c5c005103a 0xd5c23183e30eea) (w 0x240c78a67159a 0x21c3d34009800a 0x2bb40f781251322 0x29c41280091052)) (q (w 0x20742578319186a 0x13e46004193800a 0x25f4067819286af 0x25f40678971106e) (w 0x64e002881d095e 0x64c408818d129d 0x20a23bac28b101a 0x30d457688250012)))) (q (q (q (w 0x20dc002881d095e 0x63c17e80f90dda 0x64c408818b0322 0x62a0c7c775019e) (w 0x225c414418b8dee 0x2c8c41b80090d4e 0x12bc61a8971104a 0xb6c16f8063019e)) (q (w 0x20740c68191021a 0x20340c78809000a 0x160c588210516 0x1e52004c1610fe5) (w 0xf043cb410d8782 0x62e1e0857682c3 0x220c6c3171409 0x1b5c63d418f97fa))) (q (q (w 0x64e33489108323 0x2982145c2b71639 0x177c57443178cf6 0x15de34b89428783) (w 0x1e6236bc3111581 0x1b841af47758ce2 0x1e5633c8ad286bf 0x16d23cbc24f1389)) (q (w 0x15da2d8c5b10caa 0x109c3ba45778daa 0xe561ca87948b6b 0x1f8a3acc4390eb1) (w 0x22823bac8530116 0x253a3cac85300fa 0x15d44e44799834e 0x1f3600e8a6c8f4f)))))))) (q (q (q (q (q (q (q (w 0x147c07a890912c1 0x2ec04889ba8fd3 0xb7c16d8271066e 0xaec4da82fd0416) (w 0xb6a3f9c00503b2 0xaec3f9820b04a2 0x8c16f47f383b2 0xbc402882bb0fe6)) (q (w 0x15d40ec87f3841a 0x296c2f08809834e 0x1e0c3b783cc901b 0x20760b086509023) (w 0x832410c1ad05bd 0x190a412c1db00ce 0xbf2157c601055e 0x1e4c3dc482983b2))) (q (q (w 0x113622686b88f27 0x15c23dcc1d91305 0x19d45be482f8942 0xcdc19c82f8906f) (w 0x9c44fa85a09077 0x40c09e491184e6 0x1a5c36c8c909287 0x25f64668a1292c3)) (q (w 0x50409f80bb16e9 0x3f426649bb800a 0xbbc01f8ab8938b 0x41416182fc9393) (w 0x3bc0dc8af893a7 0xc9463249f5864a 0x284e08a8142940b 0x293e19280ef15f1)))) (q (q (q (w 0xb2c25f8be50785 0xc9407782e90cca 0xd84527819513ea 0x5400e801e93eb) (w 0x15aa527c7e10032 0x1b544db400b8016 0x126428b856c936f 0xe1418c83048933)) (q (w 0x139e27387868a2f 0xbec17c804b0215 0x1504091899c8217 0x1b02008c01b0022) (w 0x1b0a4cec6930a5e 0x1df41f24a619206 0x14bc298895a8efb 0x10e42b04a6d800a))) (q (q (w 0x1b9434044398ac6 0x142d44ab98cda 0x75600281d48b53 0x3237cc0050df1) (w 0x1437e400d800a 0x1c1e00287068dfb 0x1c1237fc0050dfd 0x143a04705800a)) (q (w 0x1d0e00287428e83 0x1c0a39ec0050e79 0x1439c4703800a 0x8e600282388e73) (w 0xb124adc00512b5 0x145b742c5800a 0x2b4e0028b749583 0x2c9a573c00516f1))))) (q (q (q (q (w 0x144e84ae9800a 0x2be60028b7093a3 0x2172591c0051671 0x14606485d800a) (w 0x160028728964f 0x2282394c66b10f5 0x79259cc0d901ca 0x1e825b7c7050e6a)) (q (w 0x1d023a8cbe30ea2 0x1bfc3df4b718e0a 0x22b40d3884696eb 0x8ec1e981ce96f3) (w 0x99412d863c8477 0x2f6e37c870a96fb 0x1c143954be380e2 0x1cc40f141b18362))) (q (q (w 0x19a44db41e38e7a 0x5400c87ca936f 0x107a5fdc8c1003a 0x14345cd4bfd8e0e) (w 0x19342d0450d8a42 0xddc4da4c0d85fa 0x49426b4c5983be 0x113225bc4b70cf6)) (q (w 0x69c16f444b8896 0x89c0188220889b 0x9a4133817498bb 0x27c60cb89f084cf) (w 0x195c08f831b0611 0x1e7c27f4c638cca 0xa40d8479f8e76 0x2f020d8c2db05ba)))) (q (q (q (w 0x1bf40844c65864a 0x14a429287828213 0xf5407684c298cf 0x130c017840898d3) (w 0x198c1a54c6d87aa 0xaec626434b8cb6 0x17a424f863898df 0x17b43594c738bce)) (q (w 0x16f462846b38bce 0x23ca63ac5eb0bce 0xe344748c778a56 0xadc3f04c7b86e6) (w 0xbec07c8aec98fb 0x3843b44c7f8576 0xe1463f887e9903 0x2fec1b98c7b0b4e))) (q (q (w 0x23942188427085a 0x31ee1d1839d0d66 0xbec40080f90d91 0xe1443f82bb18de) (w 0x441694c7f86e6 0x2e8426b40118492 0x441c3830311d2 0x169c33b84af0cce)) (q (w 0x10b421385ed18fe 0xb541b985eb0862 0x1acc472839f18f6 0x2f22008c3a3073a) (w 0x3bc5f282e91806 0x17a410d82128493 0x162c38442138bd6 0xb2c25f8b930426)))))) (q (q (q (q (q (w 0xbbc17486590cca 0x84e2f585e9047e 0x86e2f585e90e11 0xe7c1ce80f50425) (w 0xf92008c01110d2 0x22a2109c7830ef2 0x76417c42d38cb2 0xe741cf82488607)) (q (w 0xc0e15d8302873b 0xdcc181838510fd 0x1c26485887e8747 0x1e40a580f90236) (w 0xe7c1b983a310a2 0xe74434801111ae 0xbec07c8bba8747 0x4445dd48a98576))) (q (q (w 0xe7c1b988a910fe 0xe8c3b4839d10d2 0x52c061814c8747 0x2e8608a87689153) (w 0x2eee088811b0ed1 0x2a5c07c83850e11 0x21a41cf83730746 0x163c466439d873a)) (q (w 0x2f260368c7c8747 0x300e43f81d9041e 0xe745cd8293070a 0x235c213842d0862) (w 0x4615988510022 0xe762f585e718a1 0x1632628c1d9041d 0x17ac2f38c7b8b9a)))) (q (q (q (w 0x4743b44c7d87a6 0x164a63fc8a90296 0x31f44664c8387a6 0x19b63368a6a98fb) (w 0x29ae2f585e71905 0x277a59acb3510fd 0x32460818c8783b2 0x21a453fc32514fd)) (q (w 0xa4c105819d034e 0x76435288011927 0x19d429188b310fe 0x1b2c36786590ce6) (w 0x17b42f4801110a2 0x7643524c9598fa 0x49c0fd8306992f 0x32563708c949933))) (q (q (w 0x31fe0a680ed18fd 0x84264dc0d115a5 0x2f244284c9d9792 0x327e0ec89bc9793) (w 0x2fbe1838bef0611 0x9144728a630d65 0x764036820e8d67 0x21441498c9c9943)) (q (w 0xb1c64c89f6993b 0x328e16981ca9933 0x2e82652c6bf05fd 0x18c0a588a918ca) (w 0x293c650880118a2 0x10b42138293056e 0x22a6428887f0862 0xd3453183571345))))) (q (q (q (q (w 0xb4e32b824505a6 0x326416981cb05d5 0x91411f88a9058e 0x31f42bd85970022) (w 0x2002163cc9511d2 0x7441828bc9022e 0x44149820b0422 0x21a44288c7d034e)) (q (w 0x21a40d38b35058e 0x214463e8293058e 0xc6c64e8b9a858f 0x69c10581d910fe) (w 0x10c421684270526 0xb4e63e82c710a2 0xc941888c031735 0x214416382d310d2))) (q (q (w 0x10c421684270526 0xb4e1a78996858f 0xb1a175c1850ac9 0x19c436542c78566) (w 0xac405589ce86af 0x44216824503ee 0x21a44de897c9153 0x134407c89f718ea)) (q (w 0x7440f783dd10a2 0xa4c33c85af0b5a 0x14ac218842d084e 0x17b4008835711d2) (w 0x17a42f58b891166 0x16c2527c2c711ae 0x13440e88a6387ba 0x293c43f81031306)))) (q (q (q (w 0x22cc6398bfb0a56 0x10c45cd85eb1712 0xd5c4748427085a 0x17a400882c711ae) (w 0x14ac3524a4f8bda 0x74433b88b3166b 0x17ac2f485b10b5a 0x2f2600088689743)) (q (w 0x235a3bec7070ef9 0x293c601c2c70b82 0x2b9633b8ae4949f 0x16dc519ca33061d) (w 0x26f44344c658cf2 0x27be4f7886898e7 0x230231bc637149d 0x40c268852b0dee))) (q (q (w 0x19c41ee887f11d2 0x293c2d785b10cf2 0x17ac31b8b891166 0x2e6c16388d70bd2) (w 0x3256213842d0862 0x25f40e582e718e5 0x10b4218823f0526 0x293c1d583a9084e)) (q (w 0x7dc007865903a2 0x91416388d70cf2 0x235c63a8851192a 0x69c4f74c73858e) (w 0x31d44be820b033a 0x744639821b03ee 0x9141498851192a 0x18dc52783ab0752))))))) (q (q (q (q (q (q (w 0x10b421882c711ae 0x193c505421b884e 0x289443f43a985fa 0x16b40e881ef07ba) (w 0x17ac5c488b30b5e 0x148c45449ef8bd2 0x40c0e881f11306 0x86c4f7867910fe)) (q (w 0x109c21684311736 0x17ac31b8b891166 0x22a616388d70bd2 0x13440558523139d) (w 0x22a42d883dd07e2 0x21fc08182b1048a 0x4410d89ef0cf2 0x17ac31b8b891166))) (q (q (w 0x2e6c16388d70bd2 0x86e213842d0862 0xe8a31bcc751199 0x8441d1c19d034e) (w 0x1632454c5eb0bce 0x8fc4e7c58f168e 0x18e24f7c5eb0bce 0x17a41fc814d0756)) (q (w 0x33c25f821b0bce 0xacc4288203129e 0x27bc4be8c9300c6 0x16c432b867910fe) (w 0x22a416a85af1202 0x10b421885eb0436 0xacc42885e9084e 0xeae14982c711ae)))) (q (q (q (w 0xeac0e883a30415 0xacc42885e70526 0x12a432843a38bd6 0x43608686508757) (w 0x50a1d1cc030745 0x2eec4b5442781ca 0x41426646398ed2 0x25ae3388bd89153)) (q (w 0x4433c811713ed 0x21a410d82c711ae 0x3ac3b440118746 0x16c0c140eb81b6) (w 0x43c0a349ef80be 0xc945e083c501b6 0x21a206dc21b1066 0x21a206dc0db0746))) (q (q (w 0x15c10d83a3140a 0x2f4206dc0db00be 0x16b410c81f700ba 0x17ac12285e90b6e) (w 0x4406d82c711ae 0xe8c43480ef064a 0x196407340118436 0x86c1d188690022)) (q (w 0x36e02e8a768023 0xf1210cc31b1799 0xbe201ec03d018a 0x2bf4505421b940e) (w 0x12bc48d42c78206 0x14442578c008747 0x6be01481ae9067 0x281612a82590b09))))) (q (q (q (q (w 0xd60b9803502e1 0x1ba0b9c6fd0e31 0x41c537406f97b6 0x46426a471987c2) (w 0x29be32c82e6949f 0xb6c0d385cd1199 0x15410b81fa94ef 0x7e40308316842f)) (q (w 0x1d0c3e2406183f6 0x81218bc61703f3 0x1a343554afd834e 0x2f0627d85a89713) (w 0x1b125e6c6f30d09 0x3a42614bd1952a 0x17b41c6835697b3 0x28325edc5e90dc2))) (q (q (w 0x17b62f485ed0cea 0x179c2f485d90c75 0x2f22506c6e10022 0x83409f81a70206) (w 0x23343f0806d030a 0x18ec31f85cd0946 0x7642f385e90022 0x17b443f8a0d10a2)) (q (w 0x28365ed88d70dc2 0x18fc506849f1181 0x442f385e90dc2 0x34c0688af8941b) (w 0x14ac26a88b29793 0x4fc2b180f90a46 0x21443f0806d030a 0x18ec2ec83ff0946)))) (q (q (q (w 0x179c2f4863f08fe 0x283447488c10022 0x300e4e8873c97b7 0x2f6a639c03b038d) (w 0x179c2f4863f093e 0x1f825edc8010022 0xfb425188b318c2 0x4431e8ba108fe)) (q (w 0x283447485e70bd2 0x14ac59b88b29743 0x6142b2856309f2 0x318623f84a30fc2) (w 0x2b3c3c184fb0abd 0x18f263ac8990bba 0x179c2f4801118c2 0x4ea630ca0d11d2))) (q (q (w 0x19443c280bf01f6 0x2b3c1ce88cd0aea 0x158c27d84fd0a56 0x128c3f081850aca) (w 0x11fc34688990bba 0x179c2f480110c7a 0x23a463088690576 0xe765d088d7141a)) (q (w 0x148c2958b2b1165 0x128c3f081850ac6 0x17a4008863d08fe 0xe9c0ba47e18bce) (w 0xe743f0887e9743 0x1bdc4608a0d11d2 0x1e221cec6ed11ca 0x2ec42c147e18e0e)))))) (q (q (q (q (q (w 0x3445fe45838b0e 0x318615e82da9763 0x324e296860f0d81 0x325616f80d30799) (w 0x2d240c28b591581 0xafc37f806b143e 0x17743b78c95057a 0x69c50688e91132)) (q (w 0x121427d8448992b 0x1e3c63a8acf0f06 0x20942f885f3192a 0x17740d387a7040a) (w 0x23a43468c931132 0x328c5374449941a 0x21fc1b983111932 0x42958c9711e6))) (q (q (w 0x235c224886906c2 0x17642e088cd10a2 0x2304472839d0b9a 0x23a45ed86f70dda) (w 0x2004122823f141a 0xb3c0908a3a873b 0xf8456644498966 0x127c31f41db83b6)) (q (w 0x283601485869003 0x75e39e81d70dfd 0x2f251dc4f90179 0x29ac4664a6f8a3e) (w 0x3f4080870694d7 0x1a441a786aa97b7 0x4ac2a089a098eb 0x17b44744c958cf6)))) (q (q (q (w 0x11c02283a88bdb 0x148c5954c998206 0x79439c872e9657 0x32861448182993b) (w 0xe72651c373133d 0xc940a34ca781de 0x2002653cca7073a 0x442f385e90dee)) (q (w 0x1bbc28c8c1a9003 0x51c06d8c809953 0x36e1ce8305152e 0xe7251bc0f3146d) (w 0x20044604c818232 0x23060e882fe9003 0x23ca655c5130985 0xe7419280111946))) (q (q (w 0x239437686b29947 0x2004474852b1946 0x328e32285a08d67 0x7ec33c8beb0c71) (w 0x60c1828c1900b2 0x91418d8385022e 0x18da02cc39d085a 0x18de15d82db034e)) (q (w 0x2fae381875306a9 0x235c00281d913a5 0x18dc01481a7033e 0x22642ee899705b6) (w 0x18de1bb83750576 0x2ac14489ef0b61 0x17a42e0863d0946 0x442f3842d048a))))) (q (q (q (q (w 0x30664068c7c93df 0x27bc2318a0f0305 0x155c60c88d70c2a 0x1314218842d0ab2) (w 0x1f144008c8b0a56 0x1bb447283510e86 0xdcc008834d0766 0x177435988690c6e)) (q (w 0x18de474837506ee 0x235c1ee85c10b61 0xe2c18181d1135e 0x16443f8637136a) (w 0x10b42ac85570bd2 0x23a429584c50862 0x214435988691002 0x31a45dd80da80b3))) (q (q (w 0x1bb447289a309f2 0x441d683b5069a 0x36e1c2839d0636 0x128c1b980f91941) (w 0x74431e89b505fa 0x17a404689910bb2 0xcb400885e7085a 0x36c43f82bb073a)) (q (w 0x10c421685590aae 0x21a440088e9098a 0x109a02cc0590d66 0x1b842f640db8106) (w 0x2a72213c0590d76 0xe344cf443189fa 0x1641ce83250022 0x149420f45ed90d2)))) (q (q (q (w 0x1ace08386fe8c6f 0x1c4c1ce813101a9 0x274c4c181070df2 0xd3453b48019132) (w 0x17a43708b1d0c76 0x214415d80110bce 0x164213887f0bda 0x1be438980d491cb)) (q (w 0x744046821e81ab 0xe7419680111002 0xb6c014819d11ca 0x109c43f82bb05ba) (w 0xe341968a090bda 0x239402c839d0022 0x17b60f08718884f 0x1c4e13a827d0b41))) (q (q (w 0x148c1c686e10d9d 0x1662f48059084e 0x1da406780830291 0xae416781ed05ba) (w 0x1c6a213c309060a 0x2ec014810b001a 0x242c4da82db0096 0x1362085c2bb132e)) (q (w 0x51c1ce43fb87f6 0x164c1fd858e8e33 0xb6c0ce81a7119a 0x16445985eb0bce) (w 0x2e7c18488690572 0x47c33d8c630636 0x214402c88b3073a 0xc94008899e87f7)))))))))) (q (q (q (w 0x29043b445e7873a 0x51403d80850156 0xe7421682451336 0x265c64080cf06e6) (w 0xfec43f85e710d2 0x2ae02c88b306e6 0x109a216c39d13ea 0x22cc1b9811f0cf6)) (q (w 0xe74055832d00b2 0xe72213c42d10d2 0x1c6e06785e7985a 0x1da40e88083043d) (w 0x3e408e811305fa 0x67438d839d0022 0x21fc15d899705b6 0xcb402c88b3084e))) (w 0x10b4434839d0156 0x23 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,1182075622925584638699248678375628351238979588),(4,548888),(5,140752589652175),(6,1805979735667294212),(8,15771099196),(10,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(22,9408947493957323702462),(26,120958896783493),(30,7342691439533838475398),(40,1491011),(44,1925207),(48,1035946123473518759),(55,19948161548430509430849540),(64,114361021636741),(72,56631425687559),(83,118211594346631),(94,15369732311),(101,15369691284),(106,2435078315666797805572),(107,56631627227183),(109,828755250437603461),(111,14429888659),(115,12148162713),(117,1058445428503257222),(120,846777897163497605),(123,1108007568822427798),(132,19949268380100378662846468),(133,25994340371188422854221848),(134,14647264289761727758386),(173,1126021967399051411),(176,224307217989731),(177,140752589668560),(185,25994340200031293565616132),(197,216060880781411),(198,1121500773102297223),(199,5839020087),(200,140204712976574),(201,140204713124024),(215,10773132750418941878293),(216,2028404386586195586886435954900998),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,1026919682362613892),(231,1026919682631049348),(234,2150190453584585897409895756611588),(235,17613609726801645310645872814238875652),(237,463926292795170823),(241,262460819745340580137078677510),(242,10847144907794660253702),(243,10847144912193109417990),(251,819750800968704134),(252,1652879341253935148),(253,1035923583082487942),(254,1035927981531652230),(256,8389484636),(258,59380540940324),(259,9335106471165804429457),(265,262474119257666047147430658054),(267,1035925232752582793),(268,118209782161556),(269,572008833883758630),(278,8781695141208258961583),(280,4685909891720273322016),(282,1126004373065261239),(284,1806001728584532012),(285,887308094383890564),(286,8412562077158187901096),(291,38387453479846891496267846),(292,103366442524825),(303,633901773306272447823716139170),(305,810740302977540228),(307,130306893258900),(309,9334899274795613192337),(315,30239925592079),(317,14765629588),(323,609137228278080628430688403604),(324,113260906021007),(325,17114300561),(326,8191282194922742087814),(340,9445872504002324045993),(341,1053944579265675409),(343,9445872504002324045969),(346,9445804950007913455761),(354,262462330902642123870004674578),(355,391851654649405465),(361,562982392705753108),(373,436899746758729745),(377,122060220588185),(378,1153051262549885097),(385,463904850171043881),(386,855785096552431766),(390,140200014946454),(395,38085258972469627871150124),(400,136904768413849),(414,441397847553171511),(415,1148554258850832504),(421,1022421581635739802),(427,9445881521099197178046),(430,1139539361270186146),(431,1148546560189440162),(437,1053946228801650850),(438,1153061704688918697),(447,128655679652002),(448,1148546560659128482),(453,69825297276990),(456,9408893424920318804130),(458,9445881510650212442287),(460,70126147164355531113824388),(462,1925272),(465,139103322169540),(468,3210048751038498021398),(469,549493036447842323),(476,80273342496835),(479,70126147096801536703266948),(480,15053034108739421585474),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,178125984538628),(497,1468220762757849094),(498,1468229558850871302),(507,1035945575865442438),(509,1058450378319003708),(522,113811265822860),(523,7181475908),(524,127558449922184),(526,463924644199129120),(527,15053020595190753755202),(529,923326993851793540),(532,932334193106534532),(535,986377388634980484),(536,563003284902903825),(537,119860593524899),(539,269902968788186869195566759980),(540,53332622811168),(547,1153052362061488304),(548,1499283),(549,1153060606586691772),(550,454892702778335252),(551,108313439240333),(552,70730204196258027511496836),(562,633902378359536635932134793394),(564,968383332164452484),(565,136905708331192),(574,9150553446643296927864),(588,140752589668557),(598,9408947491757964492962),(603,122060220588179),(604,16980262933),(618,122060220711062),(621,16980263065),(627,1801492083522560018),(628,1148553159809400994),(634,1843420),(646,1139532215585275928),(651,100616656699542),(666,1837529677708247086),(699,1148557009912176828),(702,247725470584791078),(703,9076843046387410460847),(705,88255311515560969450618884),(709,1049447026616762533),(721,224305472905220),(723,981902380337037398),(724,314470321470415540720478142508),(725,1148546563343524002),(728,1071984270166769830),(730,140203236368546),(733,140754200355045),(735,1040457421293019305),(755,129203958890644),(758,56630687752199),(762,1639370194458083372),(763,56631627382820),(773,1135037413527748780),(778,1648378493358686254),(779,1648386740299874350),(789,1144045712428351662),(795,1010191112170186332089059213378),(796,609137530730900965671031586948),(822,136904567349432),(833,1153058409375654072),(836,16712007864),(849,37782953708079925550268453),(850,423386197419933721),(857,119989097627488584571437060),(859,14430101639),(868,12349284502),(871,1153061708313116862),(872,125355601207437),(875,1153050159749701794),(877,17114800360),(883,1139547611433017528),(892,1751936540138848260),(893,103366375415984),(894,1769950938648330244),(895,1787965337157812228),(896,1153024871049322663),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,1058445972151377942),(903,454917440850272261),(904,3285261),(905,56631426015279),(906,2040023),(907,1499317),(908,129204965523604),(910,3219739),(913,3318049),(914,3350817),(916,1121532109115932726),(918,3186983),(920,3252519),(921,3285287),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(932,563017029805285453),(933,3285297),(934,140750240579729),(935,125908847050900),(936,307041169708493862060008505410),(938,463926292258414633),(939,70124929098225129814695956),(940,68726255394893),(942,139104933036185),(947,3350847),(948,129202415255684),(950,3468379737510098706453),(951,3252549),(952,3318085),(954,1116968032187777040),(956,3252551),(957,3318087),(958,30830486412040401280090116),(959,14942340130748496445506),(960,1824007332880343058),(961,14610298737421724516418),(962,1787978535861379090),(963,1801489334743490578),(964,1837518131762454546),(968,3285329),(969,2990417),(970,9150242661430939549736),(971,68726255132717),(972,454893802491289620),(973,3219821),(974,92919001415813),(975,32040076413534073967444034),(977,3318111),(979,463926291520200745),(980,15503966423),(981,80273342496875),(982,756685010740740136),(983,1026900988382969956),(984,1134987379439861884),(985,1143994578694602878),(987,963850593599782998),(988,3800452665381587591190),(992,819735405523927094),(995,1035908187637710950),(996,684627416702812184),(997,1008886589873487968),(998,8634058124478226407589),(999,70730683699002957085638806),(1003,15369183379),(1004,12282306695),(1008,27204004155144888637243396),(1012,17181941941),(1017,262474421784165260546250424356),(1018,810728206269186100),(1028,3911173669917072728105),(1030,463926290647785513),(1032,32039854985043497856811012),(1034,1153061707910340784),(1035,486444288650321940),(1036,101167351931015),(1037,486444289657053225),(1038,15053092659383337893938),(1040,454892702778163205),(1042,463893304023654407),(1044,463901001544704022),(1046,9076653871010986516646),(1047,140752589652113),(1049,139103322169477),(1051,1153061709319749815),(1053,33539064520742),(1058,454900949786730537),(1070,2150098844208105591415719610859524),(1080,1648386740299874343),(1081,1117012568181407864),(1092,486444289120182308),(1094,15101214925),(1096,9445872513899875238061),(1098,216195324518277137),(1099,1040449720550170716),(1101,1153022671958966447),(1102,120960373129285),(1104,1116972980930379896),(1106,131400163344478),(1108,423386199232012307),(1120,91813382119446),(1136,563009333827960868),(1144,463924093772251215),(1145,69827377741886),(1146,95118830026900),(1147,846776247694598292),(1148,9445881522749001416894),(1149,140202162667727),(1150,563003286044123168),(1151,1416241616446957777358985134688689933623803908),(1152,1071984270166614182),(1153,67624126308374),(1154,1013432525396541492),(1155,51682885394454),(1156,16846127252),(1157,34088551882774),(1158,1153061709319864540),(1159,1148539965200285846),(1160,463901001477644326),(1161,103366240919692),(1162,84122774044758),(1163,123709488226454),(1164,14094073989),(1165,139103322128580),(1166,1067452076055625780),(1167,60480052568134),(1168,140204712886460),(1169,17181909176),(1170,12950091770787864870978),(1171,101715094208552),(1172,1148557009912512744),(1173,14765162643),(1174,140754199969961),(1175,9408947464267556602006),(1176,101708449775640),(1177,9076843046387410722982),(1178,7932955736791659724950),(1179,127008023134358),(1180,101712878960664),(1181,572017632124526614),(1182,6936804533563641110676),(1183,101716972601368),(1184,563000534513369133),(1185,391843405828882440),(1186,7932928714642126192775),(1187,1112492474403037332),(1188,1053944579265732770),(1189,127558718456006),(1190,17181712604),(1191,30240126828564),(1192,136905774579798),(1193,1153060608197492924),(1194,1153060608666992819),(1195,101715093651496),(1196,1143998427991883828),(1197,262470492037476332793191841836),(1198,140754200223928),(1199,103366442524819),(1200,1148557008704356542),(1201,10268885128),(1202,14765711508),(1203,1153060607592603709),(1204,1121499673590669445),(1205,1148557009174192318),(1206,633901773084911518939671339176),(1207,14647174191377277050886),(1208,16980263060),(1209,135254360342663),(1210,1679507),(1211,7010591510958125162646),(1212,120959433859220),(1213,1044936279962443912),(1214,1026940575633997924),(1215,139100838887593),(1216,69825498669118),(1217,423386197419933718),(1218,17114800312),(1219,140754602959056),(1220,9445804950007913750725),(1221,9445786931761113522373),(1222,1144045712428376238),(1223,968375085894385718),(1224,101166412513416),(1225,98409981984790),(1226,454896551270359060),(1227,32989040254996),(1228,1679508),(1229,84122707067025),(1230,69826371084375),(1232,135254830145686),(1233,69827377725500),(1234,454896551270432809),(1235,101165338525829),(1236,76775054650753708889129102),(1237,127558718603428),(1238,68725651243059),(1239,572010484829143110),(1240,13540387581146570522690),(1241,274854729019115366590001463342),(1242,34088551882790),(1243,1148557009912447198),(1244,136354073288824),(1245,2804215865172004241414),(1246,454892702644117542),(1247,130300517498940),(1248,91812912316438),(1249,32989040255012),(1250,423386199231766547),(1251,16980336855),(1252,64986699608819880439218309),(1253,1071978770998018193),(1254,9224412492627606724791),(1255,71335183677961894102401192),(1256,14647012062339038109700),(1257,47832447107091),(1258,140750240481341),(1259,77380034150470326601253037),(1260,633901471222454571343560704204),(1261,1148555905367113890),(1262,423386198426705945),(1263,30240126844950),(1264,4685909891719534927897),(1265,1153050159816769698),(1266,633901471222454571343560442028),(1267,103912238432348),(1268,184665178586136593),(1269,8523251547150365376678),(1270,563017029805252677),(1272,8634116660276118233255),(1273,130306959974522),(1274,12148088985),(1275,1107989974220185750),(1276,1126021967399051474),(1277,140202498285778),(1278,138003474841748),(1279,828761849185280148),(1280,1153060608197230779),(1281,118210789040275),(1282,55531914371117),(1283,69825297104947),(1285,391858252256043033),(1286,454917442997755909),(1288,7895855029175781105673),(1289,828746454008922247),(1290,81915763957782),(1291,9445881522749001547966),(1292,105007051751446),(1293,1121513967375269942),(1294,1044961022799421573),(1295,238708374114467845),(1296,77380624464302782478155950),(1297,391851654179504150),(1298,391851654179504153),(1299,135254830145734),(1300,454892702174330888),(1301,120958896734355),(1302,936845491127328910),(1303,563000534983155732),(1304,572010485164728400),(1305,609126650398519927660924878935),(1306,121502545084448),(1307,15369732229),(1308,9371909852130196578344),(1309,15369691229),(1310,16979755155),(1311,120960977436820),(1313,122055791108238),(1314,8818588628804915822788),(1315,127008761372838),(1316,101166412406932),(1317,14764515349),(1318,14430011540),(1319,122060220711065),(1320,4685896383670841393178),(1321,74357129206533206764601396),(1322,495452589698629654),(1323,225),(1324,77380661348759538299584657),(1325,495452590638030889),(1326,936845491261546632),(1327,123708347285640),(1328,572017629976780822),(1329,1071984270166507591),(1330,128655545450658),(1331,60480052568102),(1332,121502545199136),(1333,15771926628),(1334,2576128491667288936085707345477676),(1335,16980418775),(1336,14429618309),(1337,495452588557656105),(1338,91816603738210),(1340,828761849185116293),(1341,1153025970829336729),(1342,9445786909219447242914),(1343,99517749035161),(1344,140752589652173),(1345,140754468741325),(1346,69827377872990),(1347,1153050160085270690),(1348,140752589611216),(1349,968375087236669593),(1350,140752589553869),(1351,140752589668571),(1352,4990042272347147856988088550359193),(1353,12349284485),(1354,122408425186410819356295234),(1355,101165338640517),(1356,120956212289669),(1357,136904701681848),(1359,9445786911418537492625),(1360,8781505959783715618961),(1361,9445786911418537664674),(1362,1040432681274720431),(1363,1126004373065261234),(1364,1153060608667295932),(1365,1148519072331612326),(1366,8117513229724589768740),(1367,120958897053844),(1368,1153060609606852796),(1369,9076843046387410083975),(1370,115461875736729),(1371,1022418282630906004),(1372,139104932921559),(1373,9408911461862038323366),(1374,69827377856604),(1375,9445881511203122577584),(1376,3910970979345934680080),(1377,140754200363223),(1378,114361021636743),(1379,8449437547608159715461),(1380,1153052360450637933),(1381,990895283188695173),(1382,56631627399206),(1383,119688342092277903713206338),(1384,84122707066889),(1385,342311506240749574),(1386,101167217795225),(1387,9445881518900173586611),(1388,101167352037526),(1389,101167351931028),(1390,69827377872958),(1391,127008693616775),(1392,77380661402821425928437922),(1393,1144034165945630846),(1394,1071983720075550886),(1395,2435204416456364179460),(1396,4649056922774018572332),(1397,968371786755506323),(1398,15503909014),(1399,128655344148642),(1400,1107986675685277846),(1401,34088551628819),(1402,34088551653395),(1403,103366442524835),(1404,144296838723706290810476723457673614475268),(1405,12818825270),(1406,486445391383273513),(1407,1148545463832068262),(1408,14765670581),(1409,12349513891),(1410,14429888645),(1411,30239858483222),(1412,37480611536681379444654146),(1413,463924642386993193),(1414,122060220588167),(1415,16980263117),(1416,1117015317564457080),(1417,59380540940356),(1418,486444287844851717),(1419,247725470047715335),(1420,135254360342735),(1421,1148557009710989502),(1422,17114300592),(1423,792728651904909447),(1424,127557309087877),(1425,2576128490155799620174094440783916),(1426,68916446356294430599815304),(1427,170161456337575601869779096912309474443270),(1428,139100503318692),(1429,14429904991),(1430,14899929223),(1431,16912310332),(1432,1747430194417139756),(1433,115461875736723),(1434,4685909891718528155673),(1435,14765711541),(1436,1116976830227726456),(1437,184724061036560),(1438,9445881487010712445104),(1439,141299458998326),(1440,802217790180640615974389973017),(1441,549493036112371767),(1442,118211393142934),(1443,887308094182588581),(1444,454889953395154949),(1445,68725651243067),(1446,14765416596),(1447,9371914346387263750270),(1448,990904630581035153),(1449,9150521906049252991096),(1450,1117014218254172280),(1451,1117010915222388856),(1452,69827176046639),(1453,55531578957860),(1454,88859848212345678522023942),(1455,968378385771675814),(1456,114360954527884),(1457,15101296847),(1458,108308808376356),(1459,1468220762757849127),(1460,81915763957768),(1461,103366375415956),(1462,463901001544548359),(1463,252559716987521837668862312452),(1464,262463237744553761983627837444),(1465,32039854998555396720312336),(1466,1652857348336697348),(1467,56631426162767),(1468,8412679160296561352741),(1469,1148557009711120606),(1470,1071984268623061157),(1471,8523702366),(1472,127557241962632),(1473,7181475876),(1474,17248010364),(1475,1153061707843354814),(1476,69827377856572),(1477,56631627014151),(1478,1044943978355630216),(1479,572024229395554336),(1480,74357461157846294518423702),(1481,108312969494662),(1482,9150566960191495512184),(1483,9076626847213796319401),(1484,184668476852469765),(1485,981897982155882520),(1486,2029367050631890780169),(1488,1157546062929625228),(1489,120960709066933),(1490,105011884277854),(1491,130300517253180),(1492,100067436838928),(1493,139649856028688),(1494,140202431144134),(1495,8412683654553561759844),(1496,17614096554156082120614521895129235460),(1497,1148553160413692102),(1498,108313439436965),(1499,2039992),(1500,17181712591),(1502,1035950524204638342),(1503,6198795139782940852264),(1504,21104030009139818081447655068085469228),(1505,756688860172288040),(1506,139103322013844),(1507,1153060609606852828),(1508,144296838723706290810587421937615168020501),(1509,828761847507263621),(1510,16712122552),(1511,9445777926760882086064),(1512,1002769819717413776021634170942),(1513,1053966022494265479),(1514,130299040931908),(1515,9076798001593969991833),(1516,14765555865),(1517,15089828501747556081668),(1518,7785255666367503343748),(1519,101165338525831),(1520,1153061706366836926),(1521,19948751844240868136501252),(1522,101165338624135),(1523,68915560935102388437680260),(1524,1062977070912282788),(1525,4575269945379467411500),(1526,824251100920053800),(1527,609136019573626447386241253544),(1528,2089213),(1529,423386197889835033),(1530,1148557009912316094),(1531,15369732306),(1532,17181712606),(1533,1008926177124515936),(1534,262470492037476332790507159556),(1535,136904298971356),(1536,14765670533),(1537,2150098843603716468584700197396484),(1538,609133602644441524198700105860),(1539,1108003719927685270),(1540,549493036112338997),(1541,67074706038837),(1542,495452587550883862),(1543,1153061707239112879),(1544,140752589668572),(1545,1802373),(1546,140754468946140),(1547,16980304020),(1549,140754468831452),(1550,9076870068535266394319),(1551,1148545463832297679),(1552,1153061708313141438),(1553,69825498636355),(1554,563017029805056045),(1555,1153061707440578750),(1556,1121531562649125033),(1557,999914030134444182),(1559,828755250437603476),(1560,1040449725517054102),(1561,55529833930793),(1562,15369650324),(1563,56629345574953),(1564,125348822294569),(1565,391858251249369095),(1566,945850491023433876),(1567,140754602811582),(1568,17181909223),(1569,123153825849411),(1570,14094540948),(1571,16980303893),(1572,1108007568553951367),(1573,6308945987),(1574,391847256133091353),(1575,17181909238),(1576,463901001410486280),(1577,16980304077),(1578,9076766473646994022553),(1579,112711754195080),(1580,572013781216305199),(1581,1153051262549876912),(1582,8560118009301034123397),(1583,436900846270357521),(1584,32989308690468),(1586,4827785482278566801817606686490711),(1587,119687567288493311217205314),(1588,14765203589),(1589,184665178586120209),(1590,120960239321221),(1591,391847256133115929),(1592,15503908959),(1593,810742502202318997),(1594,68726724976693),(1595,572025878663061566),(1596,262470492332655769768214151186),(1597,129757741859012),(1599,1058464122281336968),(1600,15772344471),(1601,129757741858980),(1602,1153061705090981983),(1603,463901001746030614),(1604,75319298277412),(1605,572025879535558743),(1606,2039989),(1607,110016861820443817507520556),(1608,3800421122591875735577),(1609,572024229798355023),(1610,15101255863),(1611,3800452665381587591193),(1612,391843405828792327),(1613,2804215876716876439558),(1614,262474118076930293647676858374),(1615,3800484172986658979881),(1617,67627347927078),(1618,4685972946511357853718),(1619,15772065942),(1620,16980476129),(1621,15101100180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725404,get4 s2725404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1644598119194d 0x2b9446b40ab873a 0x26d418181d1084f 0x16445985eb0bd2) (w 0xb7406787188607 0xfec1c388e9140e 0xe74181887f0636 0x2ac43488510022)) (q (w 0x47c181887e87f7 0x22cc1ce885107f6 0x2ac434801100b2 0x7b407686388607) (w 0x19ec1ce832d060a 0x21fa1fdc5e7070a 0x4c444c83fb0216 0x21a400880591166))) (q (q (w 0x42e1ce83030156 0x42c07c811f0e11 0x4402c88b3073a 0x109a008c0ab10d2) (w 0x17ac2f481d103b2 0x3ac4e487688157 0xc94653811d0226 0xd3402c88b3073a)) (q (w 0xc6c56c40118022 0x71c53540eb873a 0x8fc06780ed0f32 0x42e4288869073a) (w 0x23340d385750fe5 0x21fc055810b186a 0x24dc46b806101d6 0x22cc25785dd048a)))) (q (q (q (w 0x44434885100b2 0x4602c88b31902 0x44030c32d0d91 0x20c63f40ab873a) (w 0x2ac08e81130ed2 0x22cc1ce8011065a 0xff40a2401180b2 0x12bc1ce84d5097e)) (q (w 0x4402c88b30a46 0x22cc08c839d01d2 0x4f2008c39d00b2 0x133a02cc0670202) (w 0x2ae5ed870707c2 0x2a12075c4e50ca1 0x14c4265810b88c6 0x84413781e6847f))) (q (q (w 0x13c1064245841a 0xe763af837a8607 0xfee1b186ef12d9 0xdea213c38d12c1) (w 0x1d7c3ad83530456 0x2faa1a9c6fd0e0a 0xd94570442d84a2 0x127c20344e989d2)) (q (w 0x19422f3c5c10bbb 0x25bc39e45e98b32 0x18e618d892e8bd7 0x194c3458ba50611) (w 0xe0c0cb824a8e13 0x44184830b06fa 0xe0e0118b988613 0xa4108471985ee))))) (q (q (q (q (w 0x178c328471b8046 0x170457f475b8bca 0x1fce14a873c8ed3 0x842400c693083d) (w 0xe141d8485184a6 0xaec0cf88fe90d3 0xcdc362487f834e 0x19d431c48998d2a)) (q (w 0x22ce18d81468c73 0x233633a8387142d 0x83214bc2970fe5 0x1cf414b826f00de) (w 0x3182037c0090dfe 0x1bc1054297869e 0xeca037c00903aa 0xd0432841d586d2))) (q (q (w 0x1fce32486a88683 0xc0a46bc5191299 0x10c1064303808e 0xc0e18184cf0096) (w 0x2c6a131c03704c5 0xc1a472c675070e 0x2072474c199032e 0xbf417d81d90d7a)) (q (w 0x207630c83568d7b 0x23fe33a83870d99 0x1632497c6eb10c1 0x16e42c6494d8cb6) (w 0x25b60828af292c3 0x25824b7c607038d 0x219448e89618af2 0x441c0491d90c6)))) (q (q (q (w 0x92e008824a8703 0xdfa4c5c0111315 0x443e7437f8022 0xa1e00882868f9f) (w 0x27924cfc01113c5 0x441ae49c98022 0xdae008836a86bb 0x27624f1c01114c9)) (q (w 0x4453e49d98022 0x27be0088a8693cb 0xe4236bc0110dad 0x4455143918022) (w 0x283e0088a9e9413 0x296200ac0110029 0x4412f4a178022 0xaae00882aa84bf))) (q (q (w 0x7200cc0110031 0x44103401d8022 0x12b600884ac840f 0xd7a520c01115dd) (w 0x442d5435f8022 0x114600884508b57 0x2f4a4a4c0111291 0x443e64a598022)) (q (w 0x4600889f08f9b 0x109e437842710c9 0x50a4f8c20111c5 0x29964038885022e) (w 0x42600480bb0211 0x2d0a535c10f0f61 0xa4c1054a778d22 0xd845b54a7d833a)))))) (q (q (q (q (q (w 0x543fa4a87910a 0x2a7e0938304953b 0x2a8e13c827515b9 0x1f02570c7031661) (w 0x1ec2572c015003a 0x643e34aef803a 0x30ea579c015003a 0x18844f14aff8576)) (q (w 0x1b8415986cf163a 0x6454e4b1b871a 0x25241d64a9d803a 0x743d64b3186fe) (w 0x25241da4b43802a 0xec41be894896d7 0x252444d437d876e 0xdf61be835b06ba))) (q (q (w 0xb6a44dc09116b9 0x645774b998c92 0x2e643564aef802a 0x2e7e30686ce9733) (w 0x1f2a032c065027d 0x92a5d2c0d901ca 0xe3c1254bbb82ae 0x188431f43938726)) (q (w 0x127c2ec864097a7 0x2d0e00c8b429833 0x792572c01915c9 0x274c4b68c2d84ea) (w 0x318e0f789ea98c3 0x5c4598c1571661 0x114c158809e98fb 0xdfc63e816d075a)))) (q (q (q (w 0x291460c44539662 0x20e2522c2b30bb2 0xdf260cc1951652 0x1e45094c7d8dde) (w 0xedc152837e9427 0x95c16d4c7f94f6 0x21a61b488689903 0x2f1c2e785f91299)) (q (w 0x31740e78220929b 0x328652083b298bb 0x329e09381211141 0x9f4656c25915c1) (w 0x32c61c98976995f 0x22822e3c5c70d05 0x114a341c10f022a 0x3c61b080f1127a))) (q (q (w 0x4ea49ec61d0b5d 0x15144394cb38206 0x32de2a68872996b 0x92a58fc075163d) (w 0x43c3e04cb98c0e 0x32f608787ae9977 0x92a614c66b1851 0xba417782c90366)) (q (w 0xa9e1538b1e997f 0x1f9a58fc1df0b41 0x43c3fa4cc1830a 0x17ec1e885949987) (w 0x32de2aa8cb68b2b 0x278c1b286211391 0x141428a8a9c998b 0x29ae08a8a6a8a2b))))) (q (q (q (q (w 0x1034208846d07ed 0x332630685b0998f 0x1eca65dc1151975 0x1692665c115021e) (w 0x9d45744ccd808a 0x31bc668c2fd199f 0x33560ac816e99a7 0x88266bc351199d)) (q (w 0xec266cc195032e 0xf7c5fe4cdb86e6 0x7845b84cdd87c2 0x33261ee8cc899bf) (w 0xd9c1ad837f16d5 0xa7412f4b6b98fe 0x33860348bda98ff 0x92a671c069143d))) (q (q (w 0xc3c33182cd127a 0x23b249ec6790726 0x20de291852b106e 0x2faa4eac37313a9) (w 0x339e19b8ce584aa 0x3321bec31906f9 0x69443f4ce98cb2 0x33ae141825e90ff)) (q (w 0x33b635c85ef1035 0x1a5c365847911f1 0x27a60c289e891f3 0x190a635c18518d5) (w 0x14545ff4cef8946 0x1ba454189051772 0xc1c3808bee97ff 0xc9c18e88588e03)))) (q (q (q (w 0xb844b3881697df 0x33c62e8868092cf 0x24f2679c61b0b61 0x18041bf493d83e6) (w 0x16344b7859099eb 0x33de03d88a092df 0x29041e88c5b0f99 0x196c2c7858d0d32)) (q (w 0x163e2fc8ab11402 0x25ea4b5c62712d5 0x25aa4bdc32d011a 0x25ae1ae83670702) (w 0x31f22c7c5cd0b1d 0x31fc1d94ab18632 0x23a61c288e898b7 0x317618c81e918b9))) (q (q (w 0x33ca500ca011481 0x17fc3214c7d87d2 0x186430d8ae298ff 0x33e6300824a99e7) (w 0x196c34d857f0d72 0xa8c52e4cfb8d6a 0x56404e88728547 0x33da52ec17102ea)) (q (w 0x186c60e4cf7810a 0x33260e88cc8983b 0x1f3a5f4c5b917d1 0x45c0a54cfd8726) (w 0x32e634d8cb899ff 0x148630285210d61 0x273e358865b139d 0xce01980310b21))))))) (q (q (q (q (q (q (w 0x2412680c067027d 0x2ee428a856b1506 0x1ad465c86b88a2b 0x9842c94a8386ba) (w 0x8b6313822c9973 0x2ce2681c19f05b5 0xa0410b4b39822a 0xa0608b8cba842f)) (q (w 0x31f22cac5cd0b29 0x10f45694c7d8b82 0x1bae37588d69977 0x15fa378c6f117f1) (w 0x170460e457f8cf2 0x2476350891c91af 0xdb23bec3bd0ef9 0xcb45b5436d8dc2))) (q (q (w 0x2bde57b8cbe96d7 0x3c2109c3bd0425 0xef466e40f18646 0x24460ef8910877b) (w 0x13a2384c65f0e11 0x1c63044e9871a 0x30763708cc4800f 0xba21a9c33706a5)) (q (w 0xdbc07a851f169a 0xdb618c836c86df 0x3072274c6e109d1 0x1a6c67c4b4d86d2) (w 0x30761ae86b50d72 0x1b9e337831d0dcd 0x3186329865f061d 0x5fa65ac53b1969)))) (q (q (q (w 0x69416f4cbf82b2 0x1fe03f8144998b 0x310266eccb50ad9 0x19a44944cf98dca) (w 0x86c66486c69253 0x1b1a10dc52b135e 0x198c306830f06e6 0xf7407c85b30b62)) (q (w 0x14ac33c89af099a 0x341609387b2935f 0x66c41e86191575 0x196c35a4abb832e) (w 0x330e08a8cc29a0f 0x259a684c44d119d 0xafc16f4967834e 0x343607e813a9a17))) (q (q (w 0x26ac4b7803b1789 0x2f162bc85bd07a6 0x343e284851b1685 0x23e251ec0e11479) (w 0x14ac2134d11870e 0x239451c44278a46 0x23944034d138a46 0x306a68ac5230a56)) (q (w 0x25ac4904c1b8a3e 0xd7430e86409243 0x1f8c103c207056e 0x17042b1847f18d6) (w 0x75241bc837106a 0x1f8c1c28d17856e 0x214c4018837030a 0x25bc01d8aca906f))))) (q (q (q (q (w 0x147c2de83d31356 0xec261496f8af2 0x220437688369597 0x259c467483799f2) (w 0xecc14f825e9a33 0x21ca68ec3691a37 0x1a6466e85b708da 0x1ad430281f3050a)) (q (w 0xda46548a830766 0x144433c8835070a 0x34642bc88c30dde 0x230c37785111102) (w 0x33e44358853106e 0x235c2ff8432906b 0x341c33c85c119f6 0x17fe35a86990d72))) (q (q (w 0x2432384c52b0e11 0x81a41bc6971122 0x1f9c41e82078b82 0x148c295847f11ca) (w 0x224663585610aca 0x1f9c41e84a3040d 0x22920c8cafb0322 0xe9416e86410c92)) (q (w 0x22962e085ff069a 0x1f3c38483670d69 0x1c262958385114a 0x1c2440782070fa5) (w 0x644295856308fe 0x13e4635813b01f2 0x24f41ae41919122 0x13e42e085ff06ce)))) (q (q (q (w 0x344c09d856101f2 0x64626281911016 0x81e3ea8369141d 0x2104409833318d6) (w 0x64641a867d0322 0x30742ffc2a10765 0x14ac632470986d2 0x1f9c14281f30cbe)) (q (w 0x346c1d9825f0d6a 0xa161b489211a0e 0x259c1b4896f104d 0x147c1c28285101e) (w 0x147c68e4285830a 0xa1440587d1070a 0xccc1034285830a 0x6440c282851026))) (q (q (w 0xc2a0c8c8350cfa 0x158a103c199032e 0x1bb40c842318462 0xa1615c830e8323) (w 0x1fea185c4630ef9 0x1ae44a985ef102e 0x7cc142465f8fda 0xd9c1ae82dd0726)) (q (w 0x197a142c679069a 0x197e3f582850a3e 0x1fc43f780f90dda 0x16f42d948918322) (w 0x19e4434865f0602 0x16f42d643018af2 0x1b64403893b0c1a 0x69c3fd85790602)))))) (q (q (q (q (q (w 0x134448383dd05be 0x1fc433c8d151122 0x6460c887ef0fda 0x81e33c820719f9) (w 0xc0604a80f302e9 0x241c26784610ef9 0x26aa32fc64f057e 0x3182434c5790b7a)) (q (w 0xecc35a825f03e6 0xe1428f86ed04bf 0x218441180f9050a 0x21a445d48918322) (w 0x197c16f819d034e 0x1642cb813d00d6 0x64442488611122 0x97c0cb8c609123))) (q (q (w 0x65c187425f8d6a 0x19e412f82850332 0x144407c8385050b 0x2f143ee48a58dde) (w 0x197c16f81a7105e 0x229409e806d00d6 0x16437785110b2e 0xe141b4825e80b3)) (q (w 0x97e377851101f2 0x4f4036882f0fa5 0x1bbc288805904be 0x1ad432e8c0080b3) (w 0x2fb41b486ef0a22 0x14443778385050a 0x1664488059107e 0x97e1d88ceb076d)))) (q (q (q (w 0x21dc28886ef06d2 0x19f402c88130666 0x15b202cc191106a 0x18a42db847508da) (w 0x18141258b9b03e6 0x1a6440b87fb0c0e 0x341c35a85ef0d36 0x19e43f687ef1552)) (q (w 0x1fe428887eb0dde 0x64402c87f106d2 0x646141824a80b3 0x197434c8b0f10e5) (w 0xcbc37485c68507 0x11b62958a68850b 0x18342d889011465 0x191c1c586c106e6))) (q (q (w 0x15b633c852b135e 0x171e29784a714a1 0xc6447486ed06f9 0x161a02cc0590cf2) (w 0x33d4384437d804e 0x1c2628f865f9836 0x16440988358dda 0x54e38e815280b3)) (q (w 0xb1a448c2bd05b9 0x40c530860d14c6 0x2dba452c1031182 0x1d6c39c48c18952) (w 0x7945b7872f0952 0x9464c8255066e 0xbf44a1899704ea 0x14415d894f18de))))) (q (q (q (q (w 0x14523adc10305e2 0x332449d45158dde 0x24f64f08983121b 0x165c28a8861084e) (w 0x197460a44278206 0x1456377851117ee 0x109a4d7c0e10fe9 0x1640ff875b0b92)) (q (w 0xe3447c4a338b2e 0x2484284851b153a 0x28cc43786d90ce2 0x165c0ff875b101e) (w 0x2e743ad4a3380b2 0x294608182bb129e 0x250c52885c1084d 0x25ac50b44278b2e))) (q (q (w 0x1f4c213886f0db2 0x294441f880f00da 0x19f451983331286 0x109e02c82f10b2e) (w 0x22824b5c0e11455 0xddc4604a1781c2 0x1445f98983099a 0x24f2460c10305e2)) (q (w 0x60249ec52b0206 0x11c423782911776 0x11ae335846a9457 0x214c1b4896f1a11) (w 0x16415d8a33084e 0x33e4435466b99f2 0x1fea213c4270cd6 0x19ae3f6879910d2)))) (q (q (q (w 0x9e43fd882116dd 0x25b436186070096 0xdcc1bf89b505f6 0xccc34581ff18b6) (w 0xd3412f86b50d72 0x1fac1788051132e 0x248440387ef0576 0x1fac2cb86ef0a22)) (q (w 0x2e6a12fc42700b2 0x16bc1f480110c12 0x1a64360860d0b5a 0x341c329868b0d36) (w 0x147c2e486b50d72 0x67433587f90a56 0x97c4cb834d129e 0x4602c84270fde))) (q (q (w 0xe3449088f90a19 0x1fac00888070ce2 0xe2c10d4011884e 0x13c268421b8a56) (w 0x143608382fd07d3 0x1cf43828731000d 0x172410d83770e82 0x208428687990fda)) (q (w 0x14ac44c88690ff6 0x95400886d9100e 0x1fe44a7819d132e 0xbc4028859704be) (w 0x109c3f782bb0ffe 0x16ec3fd400780b2 0xa143f682bb089a 0x1c37487ef00b2)))))))) (q (q (q (q (q (q (q (w 0x69c4444007884e 0x6400e83c28023 0x1661ed83d70866 0x15b210dc3c70981) (w 0x25c212fc5c303de 0xda428f86b50cba 0x346a003c007019e 0x5d4133844f0726)) (q (w 0x1bb4003426786d2 0xa160808d00800f 0x32a435a826713f9 0x33c28f83690dde) (w 0x1a6425889f884cf 0x170445243d78a3e 0x69c0cf8004884f 0x260c1f488c0800b))) (q (q (w 0x10cc1e243e98206 0x14415d80048b77 0x9d45b7400585e2 0xf3c26045c995fe) (w 0xaec4e04607894a 0x19ae22d8b088c13 0x2a7234dc555136d 0x1332444c5090a36)) (q (w 0x248629788c1894e 0xb6a06ac00901a9 0x22a24b7c0d50052 0x12a426648a98952) (w 0x352084c0d50212 0x74c4da49718176 0xc6c0a549b786ee 0x110c23880189383)))) (q (q (q (w 0x1af413a87428887 0x4144e9896d1152 0xaec3cc887f0952 0x1af64a7899704aa) (w 0x1af4083c107162d 0xd3442246bd8576 0x22ec2f780109467 0x2272008cbc70d62)) (q (w 0x22764b38845019e 0x69c4228a4b05c1 0x14d63a185349497 0x25be15d896f132d) (w 0x2692528c5f917d1 0x19d46884a618576 0xb8415f8ad294c7 0x2a0e2e08aba94d3))) (q (q (w 0x2646196808d1321 0x2bfe32b8665060d 0x1c22587c64b0995 0x192c5564b17907a) (w 0x40c4f44aad894a 0x2eee3f4886e973b 0x1ca226dc65709b5 0x9bc56047298cde)) (q (w 0x305628f8c14978b 0x2f1c4a6869900b1 0x76450c8bf4929b 0x227432e80109433) (w 0x22761e5881a8023 0x1ae432e85ef0982 0x33c008834d0d6a 0x31cc260401192ce))))) (q (q (q (q (w 0x3bc47b46b58b26 0x2f1e4118b6a91ef 0x30fa630c8230e11 0x144432f4c3f871a) (w 0x31bc1b981d48cbf 0x23a43298c1483ab 0xc8c17348e98632 0x31960ca819906c6)) (q (w 0x2892398c7310f7d 0x1a6460a4a2583b2 0x3326288800a98e7 0xbc4637833319b5) (w 0x29541b98b9e99b7 0x159a66ec103058e 0xc743424567890e 0xcbc496466f8cde))) (q (q (w 0x24b621983c68d0b 0x28dc32e85210032 0x144402c891b147a 0x246e18c8b3c8a43) (w 0x40c66e852309a1 0x3376150835c967b 0x2182675c3750e81 0xdcc6424cf58fd2)) (q (w 0x15542a6897c990b 0x33ee181870499f3 0x1c6a67ec80b0e11 0x22a4216c0d5085a) (w 0x41c29589b71132 0x209c3844d018576 0x212428f80109a0f 0x5142598bdc8023)))) (q (q (q (w 0x13e46764d09897a 0x33b621c856115a6 0x28ca688cbf1162d 0xc0c05d8ced15a6) (w 0x259c0678aad099a 0x69c21c856109f2 0x34040988cda9467 0xaec3cc89a5069a)) (q (w 0x14ac5bf867d0d42 0x31a46844cdb85aa 0xc1418d87ea99db 0x2ab426680f90266) (w 0x65c0d38967019e 0x1c2440983850a3e 0x28ce66d852b1466 0x130c08a810f0785))) (q (q (w 0x1c22556cc6919da 0x28cc384c7e9101e 0x1fa66838d1119fa 0x33d43f480111175) (w 0x147c55640118fd2 0x17344e747e981d2 0x254c2fc836306ce 0x352008c0110a3e)) (q (w 0x41c64881d913a6 0x7644cb83830576 0x273e45480d492a7 0x31aa519c11715b1) (w 0x32943524aad819e 0xc5408b828699b7 0x1bb4008428781de 0x2cea18ac5590023)))))) (q (q (q (q (q (w 0x2b143d64ce399c6 0xc941244cf58102 0x269453488448493 0x1ac5ed4a69834e) (w 0x34060358a1e99fb 0x205a683cb7f11cd 0x8c2684c5ef019e 0x9f430a4d118a56)) (q (w 0x191c1c586158d82 0x133402682128717 0x122c5714d138996 0x65c4c84d15892e) (w 0x2dae18a86ed16d6 0x253217ac6ed05e9 0x18ec23f8471146a 0x173c37682b305ea))) (q (q (w 0x41435942f58bf2 0x34c0688706820b 0x26742f484ca8d67 0x1ff458484a709ca) (w 0x1a8416a82bb000e 0x8c43ff82f100a2 0x201c29584390ac2 0xdba2f4cb6b17e2)) (q (w 0x7fc2f487ef127e 0x19aa2f4cb6b062a 0x158c2b08439094e 0x19ae68384d1099a) (w 0x25241b98b850765 0x5c4437815718de 0x20f428f836901e2 0x4ec067866b0a56)))) (q (q (q (w 0xc5435085e90206 0x17a65f882f100a2 0x19ae5b587eb1069 0x1a8449fcb85162d) (w 0x1df4069875a9293 0x1df602784630b3a 0x1a843be893b127d 0x1344454831503fe)) (q (w 0x2e145dd477d8206 0x1cc40f2493f8d42 0x24ec231859d0716 0xc540ff877d127e) (w 0x40c268804f099a 0x1df607a80f08e63 0x1cc249fc83d10de 0x2fc45f9898304ea))) (q (q (w 0x2d2398c66b0206 0x1ecc03a80a11a2a 0x25ac1eb82b10602 0x14ac3f383690a3e) (w 0x19ac0c287310a46 0x1d65f883150bd2 0x176460e82a918b9 0xaa617a86ed0566)) (q (w 0xbd62e983d30815 0x1d8c37e879119c5 0x194415e83790ebe 0x9f42cc810101fa) (w 0x26044ce84cd0996 0x8c43a884a709ca 0x158c2b084391292 0x2fc43508c4b1a0e))))) (q (q (q (q (w 0xaa2118c0750cd6 0x158c2b0847f09f2 0x203c03a8859062a 0x20ac15442318462) (w 0x11fc03a887b062a 0x1c2b084f90ac6 0xdf2118c23116d6 0x21f2154ca1f035a)) (q (w 0x2fc44a4437d91ca 0xdba118c2310a56 0x8c611883150646 0x34121b7c5d31355) (w 0x2cfc62d41218242 0x25ac3e082a706fe 0xda43ea851f0602 0x1d418a86a11026))) (q (q (w 0x1d63358231030a 0xc5418c836912fd 0x541e3407580ea 0xa9e1fe84be8463) (w 0xc560ca819b06dd 0x421b7ccb90d69 0x3a425e40118dd6 0xff625889fa87af)) (q (w 0x1fe403a86ed178d 0x1396375801100ea 0x1d603a86ed18c1 0x204a0eac2b303a9) (w 0x7560ea865f11d2 0x75432f8c65101d 0x1bb403a84e50022 0x122424a80148023)))) (q (q (q (w 0x4041f084d080eb 0x12a625489c483ab 0xb1c52a86bf09a1 0x25e456344e58206) (w 0xdd4362459987b6 0x275c12545d38d2a 0x1a7434f857f0b5a 0x18642d583570cb6)) (q (w 0x27c21abc3870dc2 0xc34473457f9476 0x232c0d38b82861b 0x20c41ab85b90bd3) (w 0x22c447388d50cf6 0x170c1ab465f90fa 0x22c4473867b1062 0x197c42788d510fa))) (q (q (w 0x219c095830c8cbf 0xc36458887d0cbe 0x197e458812b10f9 0x17841c38a750609) (w 0x21f432f88e70bc6 0xc64427465f861a 0xf2c5d18867034e 0x105e2ef8205082e)) (q (w 0x13e420b857f1195 0x21f4458865f13e2 0x154c1be430d861a 0xc3645888e7061a) (w 0xdf62f185e10b41 0xc3435d8b2b1a0d 0x1a22186c87d1162 0x74c0eb4417863a))))))) (q (q (q (q (q (q (w 0xaec00282da83af 0x151461585688bc7 0x2ddc22e8b0e8cbf 0x75c4e882fc8cd7) (w 0x1a2615d80d101a6 0x2a9a35ac1df14cd 0x3042398c6530cb2 0x66c33345058a0a)) (q (w 0x2e4412546678332 0xd9c35c47518726 0x14e447f46b98c02 0x204e008881e8f23) (w 0x3052474c6ef18e5 0x2c14149498dde 0x252400885110dce 0x28041d742838dde))) (q (q (w 0xd8c37781c10726 0x1a8460c83111652 0x1b9c28883fa8dcf 0xf9c26943fb8622) (w 0x112c00584328dcf 0x207c1d1851106d2 0x280c1e1444b8dde 0x20cc62980a708a2)) (q (w 0xe8e47484af0746 0x211c456826712cd 0x1bbc28883a310be 0x23a414183fb0896) (w 0xe8e29e856684cf 0x14f451384b71809 0x19ec25788330a42 0x159e3778cc88a43)))) (q (q (q (w 0x2aa432d865d06dd 0x1642d386050d62 0x99c28885210ace 0x23a437783fb0896) (w 0x112c55840598506 0x16602c828311d2 0xf1a133c53d0dcd 0x99c58684b71642)) (q (w 0x14f433d848707ce 0xdbe33d8c548507 0xff21fdc5370a09 0x4941e143fd8a16) (w 0x8c09d444b825a 0x10c420f4023827e 0x22604487d2896f 0x24d2282c36706fd))) (q (q (w 0xd446814521870a 0x4264e781088a7b 0x164c27c834d174d 0xf6c2cc8ab705de) (w 0x13ec20f4567838a 0x11402385a48b33 0x134a302cb8b027e 0x119232dc3c5078e)) (q (w 0x97412589db068e 0xe1c1ca83b50762 0x11961668a40872b 0x211a358c6f30cdd) (w 0x66c2d946e78002 0x207c33b83ed032e 0x153c2a48a9c8ddf 0x20ce008885e8a9f))))) (q (q (q (q (w 0x33621ccc5cb0731 0x94c10545cb8566 0x199a474c1a3040a 0x1e7a333c697095e) (w 0x249429946978882 0x199e33986668f3f 0x66c0ca85f90b25 0x24d6230895a924b)) (q (w 0x66c0ca85cd1355 0x2034030880a9293 0x4c3f589490f5e 0x4c48a80170036) (w 0x1843f549158fd6 0x12030c80d1016 0x274c41d81a51222 0x7644a9820d18a2))) (q (q (w 0x3a418a87ad15a2 0x4c00d8061104e 0x1863f58831002e 0x3a40ec8a491015) (w 0x18407c82bb05fa 0x1eb218ac7eb122a 0x6c18a832d1052 0x3e415d80170026)) (q (w 0x1863f5891500c2 0x2eda18ac50f1501 0xa0418248298662 0x1843e0831b070a) (w 0x65c00b80130036 0xc9456a40618fd6 0x29fc4074281901e 0x1fac0ca819900c2)))) (q (q (q (w 0x20c618d8a8a80c3 0x2f6248ac4f907ad 0x2d9c2cf494d8a3a 0x1ba434249538b42) (w 0x25e637a868492cf 0x2cda4bfcb03101d 0x140c21949c58a26 0xe1418749cf8a1e)) (q (w 0x30d24ebc67b0256 0x14dc62449f181d2 0x280632384ce93f7 0x2b9a513c0d10df9) (w 0xbc4028896d18de 0x26b64d689a4946b 0x123e247849b15c5 0x126e19589471799))) (q (q (w 0xb8c1958a7917cd 0x2f943d942e38936 0x32240a44a3b8966 0xc8444281d91996) (w 0x237451d8ab50b16 0x6741718a9b038a 0x126c13088570656 0xcac6658c2e8293)) (q (w 0x21bc4ac81490372 0x195c5b284be8293 0x30a446e85db0d0e 0x67407a88d30652) (w 0x6ee476886f0376 0x2df2171c5f711b9 0xc863e68cf30912 0x2852194c32710dd)))))) (q (q (q (q (q (w 0x264c174432b8206 0x21bc08181d90656 0xcac23588dc8657 0x2195c85711da) (w 0x632235c8b90cda 0x22144b487b315f6 0x215c403846b0656 0x6ec1b0832912be)) (q (w 0x636476886f0292 0xaac20084051649 0x199416484bf186a 0x3d44a382e90d0e) (w 0x6340c287e7064e 0x6ec1b08807107a 0x526476886f0292 0x231c19386f51245))) (q (q (w 0x526476886f0292 0xbf40818951189d 0x221446e82bb03b2 0x1bcc42b866f1882) (w 0x2b2a0c6c8ed100e 0x28ec61a41bb807e 0xc40a643278662 0xcc407483270653)) (q (w 0xca20e6c2d5039a 0x73619881cd01da 0x632193c54b01ed 0x1a120c6c8ed039a) (w 0x23b40c681cd8de6 0xca60918b4e831b 0x92a0a4c18d0291 0x1eca0c6c309059a)))) (q (q (q (w 0x253c44280a701c2 0x21ba184c0cf095e 0xec0ce830901ea 0x1352195c0cb0613) (w 0x52200c47708f2 0xb8a202c51d0a16 0x234c257819d126e 0xfe01f83290796)) (q (w 0x234a235c0e9100d 0xcac01f42e385c6 0x247c13c8316807f 0x12fa18bc5750b4a) (w 0xfe01f84af0612 0xdc477851f02e9 0x270c0e7834d06a2 0x67441e893f01e2))) (q (q (w 0xbec17e8ccf049a 0x257c0f687b281e3 0x2bc4f487e68613 0x5b42898177118e) (w 0x215c0e4825b02ea 0x3243d941c981f2 0x16fc1c9805f18c6 0x17e41e81b70632)) (q (w 0x32606180c702d9 0x18a43f382ab0521 0x2b8c12589e903e6 0x142c0ab8177118e) (w 0x5d40b685130a3a 0x5de41e839301f2 0x7260e181b50391 0x1d040ab826d0496))))) (q (q (q (q (w 0xdc01d870502da 0x229c473883d0042 0xb841a882bd057e 0x193c267804700c6) (w 0x67400888ef05be 0x22e443780f9027a 0xc40e4432b8242 0x209446e41c9806e)) (q (w 0xc64598417782ee 0x1cf437f817710ae 0xd3c0e4824b04da 0x13e40ab8b9906a2) (w 0x48401b817502da 0xcac06780d101a6 0x67445388e7107a 0x21bc45c801111de))) (q (q (w 0x2e641f08cba806f 0xc6463188dd05c6 0xafc15c82e1037a 0x1aaa090c19d05b6) (w 0x1c1c0bbcb990782 0x118409088570606 0x193c15f8907099e 0x67445382db0c92)) (q (w 0x3e445c801111de 0x9841c9834d10de 0x20f40a48717006e 0x5da090c03f0042) (w 0x34c26780ab08c2 0x192432782bf120e 0x23740bbc2db05c2 0x4840e781c700be)))) (q (q (q (w 0x21bc01b834d04c2 0x67445380f90e2e 0xfc45c801111de 0x2bec1d640378292) (w 0x17e18c82f10566 0x17c1308cb113c5 0x5da02fc83d0632 0x74446e820d026a)) (q (w 0x130432b830f0ea2 0x2d1c27c82b9019e 0x2e6416d82e10726 0x20f41a6826106b2) (w 0x44477886f114e 0x3302090c857033a 0x148c23785610162 0x55c12580a90306))) (q (q (w 0x144c28e88c715c6 0x5b40ba84f109f2 0xe4c0e380310076 0x1582054c263107a) (w 0x287c5ed80b18c6e 0x1b44f481850862 0x2b8c22c84150fce 0x13e4289851d118e)) (q (w 0x239c47a817509e2 0x96c00888ef114e 0x2bec37b83b282ef 0x72642b8c6b118e) (w 0x13cc237848f0aad 0x2840c1817b0166 0x1ecc0e487e715f6 0x5dc067803b01c2))))))))) (q (q (q (q (q (q (q (q (w 0x98c09080a904b6 0x22e4437805f10ae 0xb9461e405f85e2 0x82c14986fb04c2) (w 0x27dc182865703a2 0xc44178819d15f6 0xc22054c85700be 0xe4c4bb830506d6)) (q (w 0xc4405481b30372 0x52441e803700be 0xa7457b4037807e 0xdfc19183ad01ea) (w 0x17e1b081b3107a 0x270a054c4b31665 0xaec63782fd19ae 0x674473805f10de))) (q (q (w 0x22e4081801111de 0x52401b8885007e 0x34c1a781d680bf 0x253c4e1853d01a2) (w 0x21bc090c2bb05fa 0x23bc0ce88a711ce 0x5de42b81030022 0x1de1f880770815)) (q (w 0x185a0dcc3d30151 0x2c1c03581c996ea 0x274c105820d181a 0x40c51281d907be) (w 0x1de251807683af 0x1f9c52b89e9118d 0x1040eb88dd00ee 0x17341e981b90f66)))) (q (q (q (w 0x40c0ce88a7038a 0x179c46341b99172 0x170403b87e713d2 0x1184109407787e2) (w 0x137c0e2c4cd099e 0x1624190864b0be2 0x1dc1e583cf0b0e 0x239c00780410396)) (q (w 0x165c4698857033a 0x41c0e2400f8b82 0x193432585f109be 0xf3c2c385890642) (w 0x165c0ce83cb176a 0x244c3d940778b82 0x2da0e2c1bf04c2 0x84e3f38bab0946))) (q (q (w 0x84c4f48419118d 0x1dc0e281cb0062 0x23bc47385c1001e 0x1b4446981030022) (w 0x215c45c81770372 0x23740ed81d6801f 0x229c0dc88d3001e 0x22e40bb8857033a)) (q (w 0xfc01b888500be 0x1174242400f8292 0x1e7201bc5650ac2 0x334417d405f8076) (w 0xaec07889c280ef 0x332c0de8117110a 0x3a40ce88e701f2 0x114a078c9f510de))))) (q (q (q (q (w 0x221447a89c3069a 0x67441e851702aa 0x50c10a80790f66 0x21bc07480f101b6) (w 0x3c403832d13ea 0x55403d87b281b7 0x3c616a81c711ea 0x2acc02b862d0b6d)) (q (w 0x251c33188dd0f66 0x39c4cf81d912be 0xc9441e8a8706c2 0x844106829303a2) (w 0x215c0ce80f110de 0x3c403814500c6 0x74c57440e781b6 0x41c06a89d312da))) (q (q (w 0x253c15d82db0a7a 0xc9418d886f110a 0x39c01080310286 0x3c403819d11ce) (w 0x4447780db10ae 0x35601f88b90292 0x201a073c00f08d5 0x1da078c00f1996)) (q (w 0x3e415d89c30a7a 0x221418d8a6482ef 0x239c078803102ee 0x215c0078807033a) (w 0x4447780e701b6 0xc60a4803f1172 0xd841d6823d1481 0x20f40df856706fe)))) (q (q (q (w 0xc9445c801111de 0xc44378ccb100e 0x52406d800f100e 0x3e07380d5007e) (w 0x3da018c31b1289 0xacc110403f8a6e 0x142c25e40d58646 0x39e0748caa81b7)) (q (w 0x2ae2078c5130ad1 0x93c17041498baa 0x1b7c55f417784a2 0x6f603d87f48373) (w 0x520dfc5d11295 0x2a720e2c45107ce 0x72e276846f088a 0x330a0ebc0e50289))) (q (q (w 0x136c62742139232 0x2a7210ac86d0dca 0x20dc2bb850911f6 0x257440783810736) (w 0x8f6257886d0daa 0x23e42a48c531539 0x1b54334823d17ea 0x325c3f7423d90da)) (q (w 0x64c334875d17de 0x176c41f85c510ca 0x8f442f886d1252 0x93e4368bf50a46) (w 0x64e436832f0325 0x85450c81030fdd 0xe5c42c421590da 0x21940c9883f042a)))))) (q (q (q (q (q (w 0x8f442f84790c4a 0x1a6c4368889049e 0xe020c9c86d1112 0x203c1278193106e) (w 0x13620c9c86d0daa 0x314c4d0854b038a 0x21b210ac12b095e 0x2cd443041498292)) (q (w 0x7640c9886f17fe 0x20fc3748c4110ca 0x2fbc0a4885f10da 0x248a0a4c3310fde) (w 0x259c0a4886d0dd2 0x124454e414990da 0x2d820c9c641088e 0x188c54e8099093a))) (q (q (w 0x127463f41938326 0x223448286f0847b 0x1bd42ea86810cae 0x14441d18a9c849f) (w 0x9864c2886a84b7 0x40c62087b910c9 0x20fc43586dd05c7 0x2fbc19887ef065e)) (q (w 0x299c43142e590d6 0x1b6c43285d103b2 0x1b3c30686dd1882 0x1b741728523071a) (w 0x2fbc42f832f107e 0x13a2130c86b04c2 0x19a4130880f0aa6 0x11941d7426190d6)))) (q (q (q (w 0xcbc171883e85cb 0x2fbc130886f0a56 0xb8e43583310fde 0x19fc3dc893d10c9) (w 0x14ac197883f05c6 0x2fbc081826110de 0x98643583310fde 0x217a171c6f319e1)) (q (w 0x98643582610e2a 0xc261ee8acd10c5 0x9861308bb710d5 0xc46291852b14a5) (w 0x278c1b2861d1391 0x28c0ac81808643 0xadc3a689e30326 0x6143e94193901e))) (q (q (w 0x127454e41938326 0x27bc15089e28657 0x93c4304331933e 0x2f3a127c86b04c2) (w 0x6140a04261892a 0xe060c2813e86d7 0x13021d1c51d0975 0x2af40e384f90076)) (q (w 0x164443685ef0bfa 0x165c2bd891d12c2 0x243a1e0c5b90af2 0x48c3fa440b8a9e) (w 0x4ac33d84dc882b 0x61452787ee88a3 0x11ae33d8bd688a7 0x1b4c0c1865d0425))))) (q (q (q (q (w 0x14ac4378671071a 0x6143f780e90abe 0x122c43087d30aca 0x2a742388473090e) (w 0x217c22284f908fe 0x84e28581cb0f52 0x7440ec8991107d 0x17bc2c68863159a)) (q (w 0x3dc4378655157a 0x46423588590816 0x7141fc83ff09de 0x72c27c880f07ba) (w 0x219428f886d088a 0xfe60e58a4f0426 0x127c3e982eb10c1 0x11fc1fc87ef0946))) (q (q (w 0xaac05742eb89f2 0x61409787d300a6 0x1ab2057c80f0262 0xbf44e9864906a6) (w 0x2a4c4ab81d905fe 0x2bc3f78cc30042 0x217c42d88590bda 0x1f4a057c0f910c2)) (q (w 0x45c3f781850916 0x31c0ab8167015e 0x11cc1c681830302 0x142c4308a9d0aca) (w 0x72c27c847f0a26 0x21b435d82eb088a 0x2be10988650a3e 0x21bc518851310c1)))) (q (q (q (w 0x11fc175885f015e 0x17f44b040af89f2 0x2460488b6c818f 0x4be2a585511539) (w 0x20cc430892f07f5 0x59e350814910d6 0x5244358a6f1065 0x12844c341cb8d42)) (q (w 0xbae0428bdc8427 0x5244358c531065 0x4bc26a43538d42 0xfee3f783f98232) (w 0x2dea1ffc0dd0fe9 0x314c0e2440b8ce6 0x21ac419880f138e 0xad2235c6a10292))) (q (q (w 0x96a15ac4a30bb2 0x2184497816706a6 0x1a840a4886b1066 0x1354596841482cf) (w 0x96a238c52304b7 0x21ac419846b0a96 0x12d460086a10292 0x1a840a4886b1066)) (q (w 0xd4e1a98a9d1112 0x20fc52d81d91949 0x19dc07c85d910ca 0x11c418884d51642) (w 0x20cc291845110b2 0xd4c244846b10c6 0x52443581cb02ce 0x187c20543118d42))))))) (q (q (q (q (q (q (w 0x102c188886e8817 0x524435883306a6 0x31b412d43118d42 0x1f4c229856109f2) (w 0xd4c244846b1396 0x1a840a4886b1066 0x64c21c445382ce 0x1bb43bb85d90e7e)) (q (w 0x1a4c52d8953107e 0x1b0443283730c8a 0x114c306861b0d8e 0x218c262886710b6) (w 0x102c43784590396 0x524435883306a6 0x21641fd81670d42 0x524435883308a2))) (q (q (w 0xd4c210846b0d42 0x21ac41985510622 0x12bc1a986a10292 0x1a840a4886b1066) (w 0x59e30a86c48293 0xcdc3548caf1509 0x64e34688f31346 0x72e19680e91425)) (q (w 0xc462b780af0ad5 0x18f432186e10c55 0xfd61fa8c3086a7 0xbd21fdc6ed1839) (w 0x323a17ac07d07d6 0x102e346822f1132 0x135409783cf0745 0xe8e09484af07de)))) (q (q (q (w 0xfe2210c0ed1531 0x15d42d283dd188a 0x1f5c06e81d910c6 0x24dc41f87f510ca) (w 0x12bc1d1808d010a 0x7121fcc8590232 0xbcc50184ed0a3a 0x1fd406e896507f2)) (q (w 0x258c40783a3010a 0x3cc4d742f38232 0xfd2228c3a307f3 0x147409743f58252) (w 0x10560948414825f 0x16220aec15d15d5 0x4bc4b2445384aa 0x135c2788ce8825f))) (q (q (w 0x1fd412d8415038a 0x12bc40783a307aa 0x12fc25784bd025e 0x1c4c361412f895e) (w 0x12bc622812e84b7 0x9f444c8378825f 0x1d9434686c5150a 0x1bdc18a43a38efe)) (q (w 0x4be228812e882b 0x13da228c50b13f1 0x335201ec4bb007a 0x2d844f1446b8a16) (w 0xfe404c817508e3 0x2840594477901e 0x11de15b809908ee 0x1b845c3448b89f2))))) (q (q (q (q (w 0x35c3028b70891f 0x34c51340d78aea 0x116e22d866a8937 0x6461a2825d0321) (w 0x287c0698025129d 0xc3c144817a84bb 0x7e2144c2cd02ae 0x23cc0b3889904fa)) (q (w 0x7e6346852f133a 0x226a187c0270799 0xd1626884cb0c96 0xbb2250c0111145) (w 0x98c22b40e381c6 0x140c2878b4284c7 0x31e1e980c6899f 0x135e1e784950821))) (q (q (w 0x1ab426cc3371959 0x133413a86470d52 0x136e0818bf30d4a 0x137602380451445) (w 0x66c0ca85f91905 0x2b34438891e8337 0x8c0278a3489df 0x40c1638cb305fe)) (q (w 0xbec61682fc858f 0x13ce18c8b9689e3 0x145e479827d1509 0x27022a7c1570301) (w 0x1b645314557822e 0x15de3708c3e8acf 0x5721fcc0f507f1 0x1a743c8415d85a2)))) (q (q (q (w 0x1486095852085a3 0x98225ac4b513f5 0x12c422842618b9a 0x162e376858e88a3) (w 0xc21abc67506ad 0x177c26c40318236 0x13662f085348237 0x28aa29ac0d11a15)) (q (w 0x2dfc1d1447388e6 0x163e070827a8747 0x8822d2c34d1711 0x16522dfc2b30632) (w 0x20b2131c5fb04c6 0x20545cd43918722 0x26244ec45c5900e 0x6e62d581b88ba3))) (q (q (w 0x1f1420f852f02cd 0x9445c445db9002 0x6860d0820b04a6 0xd445c482571385) (w 0xf1c1b787c08bf3 0x19bc43c436f878a 0x180c22b45fd8206 0x15f41054457813a)) (q (w 0xce419b82fa8afb 0x15e42de89328673 0x38449545bd8cee 0x181633d887a8c07) (w 0x2a12085c4610215 0x2152230c45f08ba 0x153465f46158022 0x187e29d8a8e8c2f)))))) (q (q (q (q (q (w 0x304a0ebc08503ad 0xf2c3d346298a26 0x2fc1a08af48c57 0x1c9c38186f90582) (w 0x2c4c01482570b06 0x13da160c5750bee 0x2fda1a0c1590a0e 0x1f92283c4b10a06)) (q (w 0x167449d462d830a 0x40c272852b0b3b 0xacc19683b489cb 0x40c29587b88c6f) (w 0x1a742a686cc8c8b 0xfde2e083f68cd3 0x51c0a68bcb14d5 0x10e02184dc8cd7))) (q (q (w 0x19aa26ec6e1157d 0x502077c32501de 0x2c6a335c13b19fa 0x20fc407866d8a46) (w 0x45c18d86c88cdf 0x1022340c8590cff 0x31a4057841107ee 0x45466183d5010a)) (q (w 0x173418443f785e6 0x258a184c4110812 0x12f21fbc57707ee 0xa9c3b44685815e) (w 0x3144107886503a2 0x6a40e442a780c6 0x8340ed8a5b0eaa 0x170426e41c983b2)))) (q (q (q (w 0xa4c14a81c910ca 0x1aec179885f10b6 0x218c3428681054e 0x2e425980dd0fae) (w 0x1ec044883f0fea 0x226031808d010a 0x2e613484550c15 0x1bdc18884151209)) (q (w 0x17cc5028b888393 0x14ac27d819284d3 0xa9e29585168327 0xbce2ba85a904b5) (w 0x26ec3358773061d 0x217a188c28515a6 0xf642614455825e 0x93e33e824e87b3))) (q (q (w 0xce3308033077d 0x322a305c64d1615 0x1a340b3466b8c1a 0x2e3c3bf87c30a56) (w 0x1a342cb885b10ce 0x1c43684fd09f6 0x1a1629585610262 0x1a3455e811b0d59)) (q (w 0x79c104883e8237 0x1043ec8733026e 0x94412a876309a2 0x2b841bc810b0fea) (w 0xd3419b83a30602 0x23cc178885b10ce 0x79c10442518892 0x1ce4399825704a6))))) (q (q (q (q (w 0x79e1bc875f0ec6 0x912104c20f107d 0x1bf439685f50352 0x6a63a387450f36) (w 0x8240e885c10ad9 0x79c11781a90536 0x42c2688101026e 0x13f41288b890952)) (q (w 0x23cc08d84f909f6 0x14ac0c287d3054e 0x216c17886850b2e 0x4c4003886d10ce) (w 0x13f44d9825f107e 0xa9c479811b09f6 0x216c433852b1916 0x4c4003886d0b2e))) (q (q (w 0x13d443041a990de 0x6a40f3c8610a26 0x7d43fa41a988aa 0x2b6c54b830501ba) (w 0x1fbc18d8117070a 0x17041ab41a98352 0x6a60d4880f0413 0x83e12589db1399)) (q (w 0x6f203fc0e500fd 0x45c224896303ae 0x6f601183bc81cb 0x91627e87490abd) (w 0x9466178a9707fd 0x2b1212fc6ed1941 0x1d3a14dc2b70946 0x218c2e683d3077e)))) (q (q (q (w 0xc4406780290bee 0xa6c3e9818518d6 0x843fa87d9107e 0x13e40d4886510b6) (w 0x3943f7844909fa 0x1f4a1ffc14910da 0x2a74635849508ee 0x21bc1b683fd107e)) (q (w 0x132c22c86471926 0x1c1c1de8ae7083e 0x219c0ea84a907fe 0x13e40d4886510b6) (w 0x3943f784fb09fa 0x13a2072c14910da 0x148c295886f0cea 0x2c72072c80f01ca))) (q (q (w 0x23fc156868b13ce 0x21bc33a86e1095a 0x21b440785230a56 0xe8a0d4c0e50292) (w 0x1a3412286ad0326 0xbc442d886708c2 0xdb62af814910da 0x6143e9851d08ed)) (q (w 0x19a454e86810fde 0x21bc33a86e10aee 0x15842af847f06da 0xe1417880e50352) (w 0x85c18240e588aa 0xc6c08b814b076a 0x3940f341a9870a 0x71c05781ba81cb)))))))) (q (q (q (q (q (q (q (w 0x31c43485ab09ba 0xfda063c5cd101e 0x216459e87ef0112 0x12ea0ddc6e101ca) (w 0x101c20680af0066 0x21940dd83dd07a6 0x21bc43185cd018e 0x2a72057c12f10be)) (q (w 0x203c33885b50cd2 0x31e1c685770dc2 0x12541e780890611 0x153464b8a9d0fde) (w 0x296c30686cf0a46 0xe34063886503b2 0x217c07288590aee 0x20fc05786e1025e))) (q (q (w 0x42c4d9408990de 0xa9c29589e1192e 0x76447440af9916 0x28c2063cb231366) (w 0x8fc22f84a5122a 0x219c05787ef018e 0x23cc64582a710b6 0x4bc42f852b048a)) (q (w 0x2be34680e510b2 0x324c25283c110c9 0x4bc42f868d047e 0x17b40d087068377) (w 0x2c8c4d9841f03b2 0x322c153885b0376 0x14ac12288f31152 0x2bc43183d30d1a)))) (q (q (q (w 0x2164097885f0326 0x22441f886701ca 0x2260a4886d10c2 0x39442c893d0fdd) (w 0x8a402f8cc2815f 0x2bc196808d0296 0x2184097885f0112 0x17e04485d90566)) (q (w 0x331c0fe83d50475 0xcb40e589910452 0x2342ec80e50566 0x5262728982815f) (w 0x2bc3f781a18206 0x14ac044805f10ca 0x2164430812f10be 0x1244195405f81ca))) (q (q (w 0x4be3708636815f 0x2c6a0ddc5290abd 0x17c4378089101e 0x79e43085610a46) (w 0x219c0f3855d09b5 0x39442c88610fde 0x21ac262883310da 0x19b42af41e7849e)) (q (w 0x21bc044880f03ce 0x2a720f3c86100be 0x1f4c2bb80af0916 0xff43f78861030a) (w 0x22a2057c05f10de 0x8c0218ae70cde 0x79c057813f0276 0x216442d87ef0206))))) (q (q (q (q (w 0x21bc04481ff01ca 0x255c128402380be 0x8c04481cb03fe 0x330c0768a488087) (w 0x2240ff89570086 0x8e0e484550046 0x15f2021c10319b5 0xc941af405f83a6)) (q (w 0x29f413040898046 0x119454840af8b2a 0x3142072c31b076a 0x72614982b71422) (w 0xf2c0e5c9fd1829 0x146465485ef1036 0x1454456844d019e 0x16443a82bb108e))) (q (q (w 0x14441c483fa83a7 0xda40e982b30766 0x17040dc41d3903e 0x127c52241b9893e) (w 0x7f61b1802283cf 0x278a10bc43d13d9 0x150c2d34229903e 0x12342d3423b8a72)) (q (w 0xc542b5856f0a06 0x4441c877c849f 0x98638b888284a3 0x3d441c89ff06fd) (w 0x40e0837e8613 0x271407a88c505de 0x201441c84c506c2 0x313445b41c181de)))) (q (q (q (w 0xdcc07788050382 0x98442a83090572 0x161421f831081df 0x29041d641c18b0e) (w 0x3d417482c91072 0x2042077c0ef06c2 0x1874550402b8056 0x84e371821284c3)) (q (w 0x332184c1151979 0x92c3d784b1068e 0x29405180a112fa 0x92a066c82702f6) (w 0x28c4be84510692 0x25c41380a502f2 0x49c3d741798132 0x74435241278892))) (q (q (w 0x278c1ac82ab0522 0x12c44be8479104e 0xc243fd816b097a 0x604291812710f2) (w 0x2540b480cd02f2 0x5ae04c8165012e 0x5e629d854512f9 0x5ac4568129175d)) (q (w 0x25404c8097019a 0x25f2066c16502d2 0x332094c5510a96 0x33604b882706fe) (w 0x23220b2c50b147d 0x212c0fb86450b6e 0x5ae43c82b102d3 0x22c3fd816910f1)))))) (q (q (q (q (q (w 0x22b445d816b016a 0x5a63fd834b0486 0xac446486451095 0x14c02e80b50b6e) (w 0x49c3fd887902d2 0x1cc41a5817b0612 0x5a645688bb02ae 0x5ec18486a50ff5)) (q (w 0x1ebc224815510f2 0x2d414881d100aa 0x22b40b4824b0556 0x11e4237847511a6) (w 0x148c67c81790252 0x5944be80a5012a 0x25c1bf8099019a 0x11cc05a4055904e))) (q (q (w 0x5543d7805300ba 0x153c0c081830556 0x25f4052837f00aa 0x26404b882702ca) (w 0xcca02ac0cd012a 0xeb437986350446 0x73c06680b50766 0x3a402e8053012e)) (q (w 0x2840bd80f5024e 0x57c04a80e10f5e 0x1af442540cd80aa 0x33415582b1066a) (w 0x49c46988ad10f2 0x6040bd8cf90252 0x26444788271196 0x3d4011815f019e)))) (q (q (q (w 0x15407087af0142 0x25c413837f012a 0x14741fe897c80ab 0x13e446889a311a6) (w 0x5b40b7834d06ba 0x209c05280a301c2 0x25f204ac15500aa 0x13b4059844508de)) (q (w 0x209c0b6816f0322 0x15404a817d01c2 0xe244f1409582aa 0x209c04a80c9012f) (w 0x11144be409580aa 0x30c237816f09da 0xa7c0c0817b0166 0x15441389e30146))) (q (q (w 0x5b204ac09502aa 0x1540aa809501c2 0x25628783d880ab 0x286295823f1a25) (w 0x2f7a051c2ab0769 0x323401140b380f6 0x3360368ac08193 0x2462093c0f314e1)) (q (w 0x18ac25f415f81e6 0x2374648885682d3 0x2d820b5c8851172 0x1d3432189e30172) (w 0x1f7a0b6c2b70946 0x15ec60a816d173a 0xec1cc416d9056 0x17541e98c351356))))) (q (q (q (q (w 0x23242fe8c868077 0x195c01d8c4110f2 0xb543798c4f0caa 0x1134067816882df) (w 0x33ba0b4c52b120e 0x17bc0c287d51752 0x15d402882050382 0x5de0bb8ac082f3)) (q (w 0x5a407e81a702f1 0x5ac0b786571922 0x1bcc62086db189e 0x7345db831d0baa) (w 0xdcc0b641698192 0x5bc0b4872918de 0x1bcc6208c4f0ca6 0x17540e68bb7063a))) (q (q (w 0x1cc452041698192 0x202c4e1834d0766 0x4f40c2807082db 0x2be438580d11a1a) (w 0x5b40d581ad0e06 0x31bc1b9837706ea 0x5b608182bb109e 0x21340b683e113b9)) (q (w 0x14ac0b488411096 0x310436d816b00a2 0xec2ea8bb7063a 0x1bcc62786550cae) (w 0x5a606482d5039a 0x26d414989d514c1 0x286c45781d9193e 0xec0b488ad108e)))) (q (q (q (w 0x310462786550cae 0x2edc0e686f305aa 0x20ec06641698192 0x8342ef8253136e) (w 0x69c57e8c9f14c2 0xa3c4c640cd83b2 0x5b61cf863b0c86 0x1bcc2ea8ac302d1)) (q (w 0x5be1d2832082d3 0xa4c1a6816d0765 0x2bf464f8a610bde 0x1bcc62086db0ffa) (w 0x1fc45db81cd0fda 0xea0b6c5d5082e 0x5e617186550cae 0x1c840c384830be9))) (q (q (w 0x5f63a187030f76 0x32416a81790ff5 0x5b44148169039a 0x5a6064882902d2) (w 0x195432b803b0ff5 0x1bcc16a8c4f02da 0x106201dc7f912f2 0x127c4c58bbd00ae)) (q (w 0x1b6c561816a80af 0xbc42ea81cd1882 0x3240b4803b0de6 0xc74442416b9052) (w 0x1bcc2ea89230db6 0x6fc4ec416b82d6 0x2b9423c84750a22 0x1bc42b884ed151a))))))) (q (q (q (q (q (w 0x17543798877093e 0x2bca0b6c1690d62 0x11e45a1897d019a 0x15c20381bf0ba2) (w 0x13b42ea8c410a22 0x1bcc378849f0ae2 0x127c2b8850f039a 0x17543798ac30de6)) (q (w 0x40c643884880af 0x5e462088bc82f3 0x15c37987151156 0x5a401d81cd02da) (w 0xee0b588290192 0x21fc4a781350419 0x321c1ba80fb01fe 0xd0202bc1d9136a))) (q (q (w 0x91459140c98a76 0x5a634685f911e6 0x5544d0865915d5 0x6820b5c12301c2) (w 0x244413f416d8a56 0xddc13b861103be 0x60612e89d082f3 0x1a742a4815b08d1)) (q (w 0x34c169837a82b7 0x9143bf83bd0eca 0x134432384a707be 0x77c63784cd0952) (w 0x60e15d810305fa 0x4820c8c34f1695 0x9d46724121834e 0x68617e82fb0672)))) (q (q (q (w 0x130a0dfc4f91359 0x70627c86a7113a 0x242c17e827519bd 0x152407b41cd8576) (w 0x143c13d40f78ce6 0x94e1f5840683ef 0x85213bc0cf0195 0x11ec0bd42158cf6)) (q (w 0xafc1d5417b82fe 0x9fe172870084f7 0xa3e24f86f71511 0x84e0988213011d) (w 0x102410980e51735 0x6e41e183c503ce 0x309c2198019003a 0x1bdc33a838705a2))) (q (q (w 0x1bdc0d441b9893e 0xe144f3874c8353 0x6a4047882f09f2 0xf142f3840903ce) (w 0x2b8c00e868d0786 0x164219801915de 0x6a60dc849f0dee 0x6a60d486f71771)) (q (w 0x18a40d4850309e9 0x112c1e284068353 0x101a0dcc12d024a 0x71400c801d0786) (w 0x19ec14181b9007e 0x280c01f81c48373 0x6201fc67b024a 0x19ec09684b5122e))))) (q (q (w 0x8c1a689ac825b 0xdcc36b84f90766 0x23c47982b7105e 0x148c29f8a5f0f66) (w 0x1ec43d783c50f5a 0x17642e6836f0cb6 0x1640dc803f0786 0xbc433d849f0dee)) (w 0x14dc608403f825a 0x12bc1338433139e 0x1bdc0d4867b007e 0x3f8c52))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,17614035657403322253988199937570127876),(3,1139537711398584407),(4,548888),(5,140752589652175),(6,1805979735667294212),(7,17047003262),(8,16979533911),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,1474612),(21,32039854985043497856811029),(22,9408947493957323702462),(24,118209782161543),(25,70126147096801536703266953),(26,120958896783493),(27,12396648917279309037584),(29,249),(30,5071152112789361013403091452731526),(31,15101165751),(33,4685972942113311342617),(40,1491011),(42,125354191757412),(43,314468810313032924497208221721),(47,247725470450524196),(48,10939588632),(50,144128933447737351),(55,17614360175953655691944139750933315588),(58,14631444613),(59,38085074302354262623354902),(63,84122707042437),(64,114361021636741),(68,140198605430836),(72,463924641380319239),(74,123708816654469),(75,12819341474),(80,2576175536713881281387383289954380),(81,9445588751935421563025),(83,118211594346631),(84,13154820243),(85,1012666085185398941849200246788),(87,1153047412445880358),(88,8275485590898055752009130818682912),(89,12349284487),(92,138554371768461),(94,15369732311),(99,1416248423091927156538183912380439050125164585),(100,137454054760658),(101,15369691284),(102,38387195256937462955843609),(106,1044934630695026852),(107,144296839433610434885571216589253932892164),(109,14698561684),(111,14429888659),(113,846776247694688403),(114,633899657538379058894779728025),(115,15101100185),(117,441403896880578610),(119,1135008273315201148),(120,15101313232),(123,140202431144086),(130,14647106643980540108804),(131,391843407506776071),(132,3468379712220525805572),(133,69827377619015),(134,14647264289761727758386),(141,4686035995257410584622),(144,2535563674272599466825920662413334),(147,1761413),(148,1026943325017047140),(151,140200484610201),(164,314467903397433403022699077654),(169,216060075130907),(173,77077138554231571340345476),(174,118210050556051),(175,1720453),(176,224307217989731),(177,140752589668560),(178,14698381460),(179,13503588686185123004494),(180,21104029996758604189170456233704349749),(181,14899929235),(182,4685936918815998140441),(183,633901471001080129458523283618),(185,25994340200031293565616132),(187,32038674280817944810389520),(188,572013781216280623),(189,113812205420694),(190,18112881625604793142214793353322831896),(192,119988322814696793961603095),(193,171523084265777587851144282796035953565721),(197,216060880781411),(198,74355727132373220223893654),(199,5839020087),(200,68725651234869),(201,38388006936217796607664180),(205,16980418723),(208,37480611392546948035944470),(215,10773132750418941878293),(216,2028404386586195586886435954900998),(221,436899747228942415),(222,17614360255194815450199050153248342034),(223,8154023886062407295017),(224,44734867466674400601219113),(226,981902929958592674),(227,810742502202318980),(228,64684061960702798338531353),(229,1153060607593316500),(230,17614360195764928077464281604348329988),(231,1026919682631049348),(233,9445872500154435289141),(234,463922444504342535),(235,10268885125),(237,463926292795170823),(241,262460819745340580137078677510),(242,10847144907794660253702),(251,15101173908),(252,2576175536713881254364135654137900),(253,1035923583082487942),(254,16980090932),(256,8389484636),(258,59380540940324),(259,1040432681274671254),(260,140203236188322),(263,631419243840500862888850063522),(266,139102650818722),(267,68727664648261),(268,118209782161556),(269,66498151932146012046540932),(276,117660429172822),(278,9408884439714383716527),(280,65894242622850079749456006),(282,1126004373065261239),(284,1806001728584532012),(285,9408852910117939150934),(286,9445872504002122743953),(287,572025877991931983),(290,563017030140936269),(291,38387453479846891496267846),(292,12617949337),(293,102266259734690),(295,1153045214564892758),(296,815244449609097303),(297,1044949476652384391),(301,4686022494356817854511),(302,247727118711201797),(303,1139515171947364514),(304,8523251542751781896337),(305,69219120677191388044361896),(308,572025878931587117),(309,9334899274795613192337),(315,15369691157),(317,549493036447866899),(319,5192905994554401272992831171264674),(320,10939998260),(322,391835709717291015),(323,1107986125795115161),(324,74356538820644808399437968),(325,17114300561),(326,8191282194922742087814),(327,1843415),(331,68723436593188),(333,1187975),(337,114360954527880),(339,572025878663061551),(340,3726683684792017559557),(343,9445872504002324045969),(346,140753461649553),(352,1182079708640177267210661022146486275846348806),(354,262462330902642123870004674578),(355,391847256132943897),(373,950348592085876873),(377,21103969142103361776629507789664149548),(378,1031438677770051719),(384,120958896709765),(385,391858250309730311),(386,855785096552431766),(389,4095636590559383044100),(390,7181353014),(391,178125984538633),(394,17181712589),(395,311992930234619802579892650028),(403,135254628819094),(404,1144032512986611838),(408,17181376674),(412,33539064520726),(414,441397847553171511),(415,1148554258850832504),(418,88859848194340626935234600),(421,1022421581635739802),(425,71335183682455599869984942),(427,1148545463831945378),(430,139100905914530),(437,436862909092601864),(439,64985740238497216365363254),(446,7181492262),(447,12819202210),(448,436862909226819592),(449,22542538678277),(453,13503588675189469765710),(456,631423775873361286408464285858),(457,105015642783906),(458,77380661344279578172383394),(462,1765480327390117934),(465,2576175533086661015109635825705014),(468,3210048751038498021398),(476,80273342496835),(478,262474421489161483201370275844),(479,70126147096801536703266948),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,178125984538628),(491,14765670553),(492,120960037585029),(497,1468220762757849094),(498,1468229558850871302),(500,314467601055266492132563820548),(506,127008023134343),(508,10000318516),(509,139102986289314),(510,2089179),(512,131406069620886),(514,14832746629),(517,110016935620930912435929147),(522,1843405),(524,127558449922184),(526,463924644199129120),(527,15053020595190753755202),(528,120956547833989),(529,923326993851793540),(531,8522967767039405907993),(532,932334193106534532),(534,20605184021130399021559869065257959430),(535,986377388634980484),(536,563003284902903825),(537,119860593524899),(539,269902968788186869195566759980),(540,53332622811168),(545,1076480171736342663),(547,1153052362061488304),(548,1499283),(550,454892702778335252),(551,108313439240333),(552,16779034843),(553,486444289657118765),(555,990906280989720749),(557,56630687965263),(560,69827377635407),(564,968383332164452484),(565,14698053772),(566,995365343147515936),(568,936852637214711948),(574,9150553446643296927864),(583,140203236507838),(588,140752589668557),(589,14499438108649850052614),(592,68177841807427),(596,51682885181459),(603,8275532635339816171544027934752785),(604,16980262933),(615,1013431426019033128),(618,122060220711062),(619,15570935944),(620,4095636594410358423596),(622,1148545463832150192),(627,1801492083522560018),(628,140204243140770),(631,13503584172140067930182),(632,88859811125191751070040070),(633,1107986125593895081),(642,139101040255138),(643,15369773275),(646,423386197420032007),(651,69827377741871),(656,118209849516210),(666,29139474259987),(670,562979093835259945),(683,12282175624),(691,140204712779959),(694,70126220757660545743331415),(699,2089167),(703,138553834791019),(705,88255311515560969450618884),(709,139103590383778),(711,14765629587),(714,15369609380),(716,1010196854899879905402200621122),(718,38387195225429858958237718),(721,224305472905220),(722,103912372674668),(723,981902380337037398),(724,314470321470415540720478142508),(725,140203236139170),(728,1071984270166769830),(730,140203236368546),(733,65894058146399393546289284),(734,127008962699430),(735,1044935730206654628),(738,633895425855351596469057470488),(739,572007736318550042),(740,138849662721518068680408353185193921757188),(741,127555698237603),(745,69825297080375),(749,1010197459362812227416389943362),(750,127558449938628),(753,17614035662355989179312936250324959236),(756,125351506649129),(757,262474118076966323544475885574),(758,56630687752199),(762,1639370194458083372),(763,56631627382820),(764,572025875844210733),(767,140750240579759),(769,1802387),(770,1112515566226948150),(771,120960037584979),(772,91812912341014),(773,463909248217538601),(778,756672915240050728),(779,140202430939286),(783,17181712603),(790,9297807599672186118169),(795,140750240424089),(796,1148518522240049302),(815,1013430876330508438),(819,140204712845475),(820,1153061708849963198),(821,1076430138319315031),(831,1499289),(833,1116976830361927800),(836,65965089389670053909351535265074847765),(843,32947139726638968994381890),(849,37782953708079925550268453),(850,423386197419933721),(857,15089733919008555704326),(858,495452590638030895),(859,14430101639),(860,140754468700333),(868,12349284502),(871,1153061708313116862),(883,68916667739741308687400985),(885,2072801),(887,127558852304982),(892,1751936540138848260),(894,1769950938648330244),(895,1787965337157812228),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,17181941812),(903,454917440850272261),(904,3285261),(905,56631426015279),(907,1499317),(908,2324537473808440926213),(909,26391030702085),(910,3219739),(913,3318049),(914,3350817),(920,135802438254779),(921,3285287),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(933,3285297),(934,140750240579729),(935,125908847050900),(939,70124929098225129814695956),(940,68726255394893),(941,30830818381368988665061396),(947,3350847),(950,3468379737510098706453),(951,3252549),(952,3318085),(954,1116968032187777040),(956,3252551),(957,3318087),(959,14942340130748496445506),(960,1824007332880343058),(961,14610298737421724516418),(962,1787978535861379090),(963,1801489334743490578),(964,1837518131762454546),(969,2990417),(970,9150242661430939549736),(971,68726255132717),(972,454893802491289620),(975,262472306053458114634320543810),(977,3318111),(979,463926291520200745),(980,15503966423),(981,80273342496875),(982,756685010740740136),(983,1026900988382969956),(984,1134987379439861884),(985,1143994578694602878),(987,963850593599782998),(992,819735405523927094),(995,1035908187637710950),(996,684627416702812184),(997,1008886589873487968),(999,8523251547150365327510),(1003,15369183379),(1008,27204004155144888637243396),(1012,16979869849),(1017,68726725247027),(1028,3911173669917072728105),(1030,463926290647785513),(1032,32039854985043497856811012),(1033,139102583545977),(1034,1153061707910340784),(1035,486444288650321940),(1036,101167351931015),(1037,486444289657053225),(1038,1153061709118496958),(1040,454892702778163205),(1042,463893304023654407),(1044,2039961),(1048,118209782243481),(1050,2072738),(1053,33539064520742),(1058,454900949786730537),(1064,490917101146767368),(1070,2150098844208105591415719610859524),(1076,15504023716),(1081,1117012568181407864),(1096,32989308690452),(1098,216195324518277137),(1099,1040449720550170716),(1100,69825297096763),(1104,1116972980930379896),(1106,70126220505415531538866201),(1108,51682885427219),(1113,100615582826644),(1120,51683154124822),(1126,1153061709319880887),(1131,135255434215631),(1136,563009333827960868),(1138,140204712902839),(1144,463924093772251215),(1145,69827377741886),(1147,103366241173657),(1149,140202162667727),(1150,563003286044123168),(1152,1071984270166614182),(1153,67624126308374),(1155,51682885394454),(1156,16846127252),(1157,34088551882774),(1158,574473998380395573308752715798),(1165,9445881487010645278889),(1167,60480052568134),(1168,69825095983126),(1170,139103590449315),(1171,101715094208552),(1174,65894242622850078675615876),(1176,101708449775640),(1178,2150170653798176453410861072367660),(1179,127008023134358),(1180,101712878960664),(1181,572017632124526614),(1182,70126220505421030774726681),(1184,563000534513369133),(1185,391843405828882440),(1188,1876131),(1190,13758922905),(1191,30240126828564),(1193,12027772588649064611918),(1194,1153060608666992819),(1197,262470492037476332793191841836),(1202,14765711508),(1205,14765490323),(1206,47832917008403),(1207,2213857015963320467462),(1208,108099036849946628),(1209,135254360342663),(1210,1679507),(1213,127554691555481),(1215,12349366324),(1216,69825498669118),(1217,423386197419933718),(1223,968375085894385718),(1226,454896551270359060),(1227,32989040254996),(1228,1679508),(1229,84122707067025),(1230,69826371084375),(1231,140749837828258),(1233,69827377725500),(1234,454896551270432809),(1235,101165338525829),(1236,76775054650753708889129102),(1238,4612140932571314167849),(1240,13540387581146570522690),(1241,274854729019115366590001463342),(1242,34088551882790),(1243,571987392802971689),(1244,136354073288824),(1245,2804215865172004241414),(1246,454892702644117542),(1247,130300517498940),(1249,32989040255012),(1251,16980336855),(1252,77380550686333686760472748),(1253,1071978770998018193),(1256,14647012062339038109700),(1259,118209782366374),(1263,30240126844950),(1264,4685909891719534927897),(1265,12685000866),(1266,1153022671958966434),(1268,436871705521209361),(1269,8523251547150365376678),(1271,140750106329250),(1272,15369650329),(1273,130306959974522),(1278,138003474841748),(1280,67625804152854),(1281,118210789040275),(1282,55531914371117),(1283,69825297104947),(1284,1153024871049388194),(1285,391858252256043033),(1286,454917442997755909),(1287,1153024871049216145),(1290,81915763957782),(1291,1116974630197821560),(1294,1044961022799421573),(1295,238708374114467845),(1296,77380624464302782478155950),(1300,454892702174330888),(1302,936845491127328910),(1303,563000534983155732),(1304,572010485164728400),(1305,101167352037529),(1307,15369732229),(1308,9371909852130196578344),(1310,2072723),(1312,12483698850),(1313,122055791108238),(1315,127008761372838),(1317,990847447385677865),(1318,14430011540),(1320,139103724937380),(1322,495452589698629654),(1323,225),(1324,123709689569415),(1325,495452590638030889),(1326,74961518311344329976873080),(1328,454896551404675113),(1332,3726584609449915523078),(1334,2576128491667288936085707345477676),(1337,495452588557656105),(1339,563003834994483255),(1341,1153025970829336729),(1345,15503483006),(1346,69827377872990),(1354,122408425186410819356295234),(1355,101165338640517),(1359,855785096552431751),(1361,69827377356839),(1362,1040432681274720431),(1363,1126004373065261234),(1365,1148519072331612326),(1366,671089673543819281),(1367,120958897053844),(1370,115461875736729),(1373,127558852305022),(1374,69827377856604),(1376,3910970979345934680080),(1380,1153052360450637933),(1382,56631627399206),(1383,119688342092277903713206338),(1385,342311506240749574),(1387,9445881518900173586611),(1388,101167352037526),(1390,69827377872958),(1391,127008693616775),(1392,3910984495093021786156),(1396,4649056922774018572332),(1397,968371786755506323),(1398,15503909014),(1400,1107986675685277846),(1402,34088551653395),(1404,144296838723706290810476723457673614475268),(1405,12818825270),(1407,950363987329343654),(1408,14765670581),(1410,14429888645),(1416,1117015317564457080),(1417,59380540940356),(1418,486444287844851717),(1420,135254360342735),(1421,140202632093858),(1422,17114300592),(1423,495452590436704303),(1424,127557309087877),(1425,2576128490155799620174094440783916),(1427,170161456337575601869779096912309474443270),(1430,14899929223),(1431,16912310332),(1436,1116976830362067064),(1437,184724061036560),(1440,802217790180640615974389973017),(1441,981897982156013608),(1442,118211393142934),(1444,454889953395154949),(1446,9408884438062431862946),(1448,990904630581035153),(1449,9150521906049252991096),(1450,1117014218254172280),(1451,1117010915222388856),(1452,69827176046639),(1453,55531578957860),(1454,88859848212345678522023942),(1455,968378385771675814),(1457,15101296847),(1460,81915763957768),(1463,252559716987521837668862312452),(1465,32039854998555396720312336),(1467,56631426162767),(1468,8412679160296561352741),(1471,8523702366),(1472,127557241962632),(1473,7181475876),(1474,17248010364),(1476,69827377856572),(1477,56631627014151),(1478,1044943978355630216),(1479,572024229395554336),(1481,108312969494662),(1482,9150566960191495512184),(1484,563000534983155748),(1485,981897982155882520),(1486,3579060193706555678737),(1487,1153061707239112815),(1488,1157546062929625228),(1490,1008890439170834528),(1494,140202431144134),(1496,17614096554156082120614521895129235460),(1497,1148553160413692102),(1500,17181712591),(1503,6198795139782940852264),(1504,21104030009139818081447655068085469228),(1505,756688860172288040),(1506,3910970979345800421392),(1508,144296838723706290810587421937615168020501),(1512,1002769819717413776021634170942),(1513,9445881513400602067119),(1514,130299040931908),(1516,14765555865),(1517,15089828501747556081668),(1520,1153061706366836926),(1521,19948751844240868136501252),(1524,129757876101284),(1525,4575269945379467411500),(1526,824251100920053800),(1528,2089213),(1531,15369732306),(1532,17181712606),(1533,1008926177124515936),(1534,262470492037476332790507159556),(1536,14765670533),(1537,2150098843603716468584700197396484),(1539,1108003719927685270),(1540,549493036112338997),(1541,67074706038837),(1542,495452587550883862),(1543,1153061707239112879),(1545,1802373),(1547,16980304020),(1549,17181941996),(1551,1148545463832297679),(1552,1153061708313141438),(1553,69825498636355),(1554,563017029805056045),(1561,55529833930793),(1562,15369650324),(1563,56629345574953),(1564,125348822294569),(1565,391858251249369095),(1569,123153825849411),(1570,14094540948),(1571,16980303893),(1577,16980304077),(1579,112711754195080),(1580,572013781216305199),(1583,436900846270357521),(1587,119687567288493311217205314),(1588,14765203589),(1589,436871705521192977),(1591,391847256133115929),(1592,15503908959),(1594,68726724976693),(1595,572025878663061566),(1596,262470492332655769768214151186),(1597,129757741859012),(1598,15503843494),(1600,490925348289396781),(1602,1153061699789250623),(1603,463901001746030614),(1605,572025879535558743),(1608,3800421122591875735577),(1609,572024229798355023),(1610,15101255863),(1611,3800452665381587591193),(1612,391843405828792327),(1613,2804215876716876439558),(1614,262474118076930293647676858374),(1617,67627347927078),(1619,1116993323036344440),(1625,391843406298685460),(1626,1117016417612955768),(1627,1148554259388268664),(1634,238718270792957957),(1638,463924642386616327),(1639,4649056922774018555943),(1641,20937491084450417059085756914458632214),(1646,139100905939106),(1648,123615875086315979421130761),(1650,4575269945379467411493),(1651,4575269946479180365861),(1653,122106193731488467680346156),(1654,990880988732244116),(1658,7674638260566366494760),(1659,1116976830026424440),(1661,1002757728983297929059017834500),(1663,101167351931016),(1664,238713322386694149),(1668,1067435032081506345),(1671,1139532215585407016),(1672,572010484829118496),(1675,140754468454545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a02cc5c10ddd 0xfa047c3190bb2 0xa1c011403f882a 0x6a61ca8356825b) (w 0xde20dcc7170045 0x95c17041e78ebe 0x99e1a88b890427 0xa8452089e3155d)) (q (w 0x12143c985f48507 0x94407742878876 0x13e43a740ef916e 0x31f457685a684a3) (w 0xa7e00888ae8523 0x326a155c0111155 0x81463582d1887e 0x1fdc3ed87a7104a))) (q (q (w 0xb4e42388ad16f2 0x97a171c51f07f5 0xda41c282e30486 0x445af881e8487) (w 0xe141218199032e 0x17dc21f830e8487 0x10fc569425f840a 0xb9627e8bc085c7)) (q (w 0x23cc0f3c73903cd 0x2ec2184c52b054e 0x3440d8431181a6 0x33c0e041b185ba) (w 0x7060d388e1102e 0x8420dfc1bf1495 0x4011431d80ce 0xc861c28a9e8003)))) (q (q (q (w 0xc9630d83f30b61 0xf1a071c2cb01c5 0x1ce0a2807f00e6 0xf6203fc5251181) (w 0x103a165c015080a 0xcae20685b10886 0x2d121a0c0f50045 0x12c406d43478232)) (q (w 0x121c52c823081b7 0x5449642318926 0x14c02e832a8693 0x17637388aa80a7) (w 0xf0a195c0190691 0x12ec60084f7018a 0xd264e8890a818b 0xd7e1a88c810d55))) (q (q (w 0x265c1b1c6890e79 0xaec17880510a7a 0xe56289860286db 0x304a118c4b30461) (w 0xf425e43998a3e 0x8a01ec6990a12 0x148c274439f86c2 0x10545dc8b428757)) (q (w 0x19cc27443c18c3e 0x3a44cc43d99016 0x215c2a983d887d7 0xd845ec833287b3) (w 0x29045a18b1d079e 0x202c37085770662 0x13e41f9c3fd0076 0xbc419a83390d5a))))) (q (q (q (q (w 0x1ccc1ef84f0866b 0xdec3af87630e7e 0x9d43238245066a 0x260c48384cd009e) (w 0x213c421807f09a2 0x2fc442a83d9108e 0x5540bd433590ae 0x75c03d8b430f5a)) (q (w 0xce607481451332 0x3e408186170fda 0x241c19a82fa87ef 0xf64423838d07ee) (w 0xa2c3e8433590ae 0x23dc3f682c7030a 0x8c1b082fb0572 0x15dc5a1428b9216))) (q (q (w 0xdec3af873f086a 0x192434882fd04ea 0x14a429283fd0516 0x213c5f88855066a) (w 0x215c1ec88471086 0x3034247884c858f 0x964574827504fa 0xe3442786ad0d52)) (q (w 0xd64398436190ae 0xd8427c83f309d2 0x148c1c682f11016 0xf6442383350516) (w 0xb1c42b8bf110aa 0xf64423838d07ee 0x1a2c355428b90ae 0x188431f86cb0bde)))) (q (q (q (w 0x202c3a6834d13c6 0x211a163c2b70dc2 0x314c5a143358022 0x159c47283350a92) (w 0x2ff219ac03b10a6 0x15d40c282a9083a 0x12a43e8884b03aa 0x24c41638263109a)) (q (w 0xcc424a85b5079e 0x210c2bb83fd1686 0xe1c33a880b109e 0x1c5c01184fd09f6) (w 0x13e419a88550dc2 0x19d440583ab1082 0x3dc0e242639082 0x1eb40928a0312ea))) (q (q (w 0x211c25780a71826 0x210440584f904c6 0x2a5c1678bbe81ef 0x3a408b86390286) (w 0x49642087ed1262 0x11c2131ca411639 0x11fc3e8874d0132 0x2d0c2b0855f030a)) (q (w 0x1b8427485770a46 0x3dc09283fd1016 0xa2c4208675070e 0x150c267409990ae) (w 0x1b8c24f856f0ae2 0x26642b80991092 0x92a07bc6f70781 0x28b43118a4302ba)))))) (q (q (q (q (q (w 0xadc05289cb19ea 0x212440581850fa2 0x4961f3848901ee 0x30220aec3e7068d) (w 0x15d40c9828b894e 0x17cc26c895b0612 0x322c3468abd048a 0x5f44d18899054e)) (q (w 0x28c42b082a71132 0x5f64d18abd04b2 0x13e46348bc30671 0x1854479837302fa) (w 0x4c40ae88471472 0x212435d884f1086 0x26401d885301ee 0xa5a0bec4590856))) (q (q (w 0x1c1c0dc840b035a 0x5b40ea884106f2 0x107c4d9875f0f6a 0x213c421873f0e76) (w 0x1a3412288f30952 0x18541538c8b0a56 0x5b604c803b10a6 0x268c081833b0611)) (q (w 0x13ec03f85c7184a 0x1854346816d0326 0x26401d8853109e 0xbcc3d4884c82db) (w 0x10ec293843712b6 0xd3c09285650ac2 0x211c2a8884f1086 0x964346845902da)))) (q (q (q (w 0x1fb404c89a3157a 0x49607b884902fa 0x2cb426a81230f59 0x4940118193960a) (w 0x5b4423855107ce 0x212422c817d0fda 0xf9c0c9412581ee 0x1fb40b688470aa2)) (q (w 0x3dc424845902fa 0x64c19983308327 0x49442a86ed0486 0x5f401d88531016) (w 0x304c59687ac824b 0x5b4423855102d6 0x212422c817d0fda 0x49609284f901ee))) (q (q (w 0x5ae1da8cdd0761 0xa9c122889912b5 0x213c42188471472 0x1aa435682590d76) (w 0xe8a0b6c0990d1a 0x2d0a0bec8f31646 0xd3c1fc8165188a 0x21342ba89530b52)) (q (w 0x5f429187a9165a 0x210c21b873f0eee 0xd340928099109e 0x64e25784c504b2) (w 0x2d0c425850b0179 0x5b40c984350be2 0x212435486ad024a 0x5b604c868d01ee))))) (q (q (q (q (w 0x2cec0c2894d0fd9 0x9f41e787390f1a 0x2a142b0855f1132 0x137c29389811686) (w 0x1ab412c8125109e 0x1a3407b88490d52 0x14b42af41938132 0x21240c9816d08c2)) (q (w 0x33d20b6c09901ee 0x1fb40c287d1056e 0x212424a83cf17b2 0xa6c3e8419381ee) (w 0x3cc3f687ad030a 0x64c5a1816501d2 0x49407b884912d6 0x31a45e186c88553))) (q (q (w 0x128c3e881850fda 0x17bc31d863d074e 0xd344f186ab0542 0x213430685c10552) (w 0x14b46498b8f150a 0x13e404c868d1016 0xaa607b884902da 0x31a40748bc319d9)) (q (w 0xd9404f42c79016 0x27e212816508d6 0x2f6c42080a7108d 0x50409d806913a2) (w 0x1f440c2809f019e 0x12c430187ad0536 0x13ec154841f0f06 0x1fb442784fd1086)))) (q (q (q (w 0x13e407b8849058e 0xfbc4d442f382da 0x504031840900b6 0x64c3d680cf06fe) (w 0xf3c2c7899908ae 0x202c1798b43092a 0xb1c3f680990d76 0x4940b684f901ee)) (q (w 0x26640c98a1480b7 0x13e416387ed0b1e 0x5f44cb419382da 0x4ec011855b04ce) (w 0x13f427d80cf01ea 0x21040c98b4301b6 0x210c02d80f917da 0x1fb41548099109e))) (q (q (w 0x13e407b8849058e 0x13e4609812502da 0x2cb4062405b82da 0x25945a186990a96) (w 0x343c42384af18a6 0x16c40588550c2a 0x16e01d8853024a 0x141c5fb82310ad1)) (q (w 0x31627d85608133 0x238a04ac0ed0129 0x1bb435c40f58022 0x4960a9870c81ef) (w 0x8a0a9c2490045 0xb9c011416d8366 0x64e174802282fb 0x8a0d9c2ed0045))))))) (q (q (q (q (q (q (w 0xc8c011423185de 0xaa618980228493 0xcca163c2c90045 0xb540e342c985aa) (w 0x73e16a81ce838f 0x8a173cab50045 0xb541df40df81be 0xbb650e802285d3)) (q (w 0x8a003c2d5000d 0x2a401140d581aa 0xce16a80328153 0x8a077c0ef0045) (w 0x17401140e381c6 0x8e580802280bb 0x1b0c47984670f3d 0x274409e42d58d1a))) (q (q (w 0x278c1d28bd285df 0xe945648b8885e7 0xe241144309869a 0xacc37b83b5076e) (w 0x8ec47988b88627 0x93c45b83730a46 0x1bdc3758637082a 0x137c3d185328477)) (q (w 0x12341a785a70e82 0x119c24c8163164e 0x2b7447982790a46 0xdfc45b824d0d1a) (w 0xbe445c80ff03a6 0xdcc1c68af51216 0x221c40f88b10ab2 0xc4c12482bb0dee)))) (q (q (q (w 0xfc43a823b0fee 0x23cc3078b2682c7 0x2c6a0e9c68d15ba 0x2dbc0e988b90a8e) (w 0x22c448582f901fe 0xa415d8887103e 0xd344cb80d11386 0xda445b822904da)) (q (w 0xfc43a83130492 0x58c1d9823b0fee 0x74e42382b30dee 0x93e37b8547181d) (w 0x22bc2e18be902dd 0x2e241ba85ef15f2 0x74c12788b90bf2 0xa4068822904da))) (q (q (w 0x270c4cb88b7033a 0x58c1d9834d06d2 0x1bdc443881f1162 0xc4c12482bb0566) (w 0x21d4423823b0fee 0x26dc6014163807e 0x33120e9c2bb05fa 0xdd40e9423b81a6)) (q (w 0x74e0d2819f136a 0x23ea127cc13142d 0x3842114313895e 0x243426843239826) (w 0x10c60643339306 0x1afc199404383b2 0xbe219ac103114a 0x29ca17cc1d90c16))))) (q (q (q (q (w 0xbe617c8373173e 0x31ea0cfc19f10a1 0x51219cc3d10bf6 0x246a19dc07b023a) (w 0x1c121a3c2b30dc2 0x1d42084359904a 0x14144f743618b9a 0x22d20b5c6ed02d6)) (q (w 0x9f44da43898076 0x2984456427984f2 0x169c1a684470b72 0x16ac30c854d163a) (w 0xe34370881f091e 0x2bc2d343a38aee 0x5cc02682f90a9a 0xd344cb83830176))) (q (q (w 0x15dc09886e1110e 0x203445681d913be 0x207c04483a3115e 0x2be1c6812f108e) (w 0x6742ca86170b4d 0x2bc58e82930416 0x277c40680f9115a 0x15dc1d188af03b2)) (q (w 0x2241c6812f108e 0x6a40724089903e 0x22443a86750636 0x1b8440f838d025e) (w 0xc6c53d827e8113 0xe3411483b2815f 0x39615980bb8dc2 0x16144a782d10bed)))) (q (q (q (w 0x1884072412f8aea 0x5ce31080ba81cb 0x19043ed847f18bd 0x169a0d4c5d9056a) (w 0x12745f0820b8a9a 0x1b3c29181a884ff 0x3940b188ab071a 0x1fdc37081ff0566)) (q (w 0xb241da40e58112 0x173402e41a98cfa 0x1fdc37081a90ab2 0x1763708641071a) (w 0x17445586e11841 0x1254105405d871a 0x1b841c686cf17c2 0x16ac0e488ae8353))) (q (q (w 0x7264238875103e 0x1fdc0e481a900b9 0x1fdc07281c902e6 0x8a4553405d8112) (w 0x2ec52082cd0d3e 0xb4a05dc387103e 0x31ac2b080cf04a2 0x1fdc42387db030a)) (q (w 0xd344df82f281cb 0x207c3a6827f13ca 0x6e20b9c3870dc2 0xa84455817301ca) (w 0x1a2c32e8c0f0a46 0xfc05d86210d96 0x39633a83870dc2 0x22dc0728209115d)))))) (q (q (q (q (q (w 0x207c05d8621119a 0x22602e80890dc2 0x8a43108ad709e5 0xe1c33a8089068e) (w 0x1761c486e100ba 0x252417585cd0821 0x1aaa044c3d30fae 0x122419540bb8c92)) (q (w 0x2243eb84b1088a 0xf12044c3d317b2 0x1ee208840700f6 0x30d2044c08913e1) (w 0xf4c043802f0066 0x1f45c08018805f 0x12c417483c70672 0x12ec51b86030cc2))) (q (q (w 0xce2e683d31292 0xba41e3848905e9 0xf4c4a484b30656 0x122412940e58b9a) (w 0x6143ab41738032 0x1f2c20384a3003e 0x33c07083c50f92 0x2244a480e5186a)) (q (w 0x142c0b9851309f2 0xf4c2e680330a3a 0x384017836081c3 0x17341e980330a16) (w 0x5cc1768428805f 0x30d406d86610656 0x17344a483411332 0xbe1e9802f0152)))) (q (q (q (w 0x1f6a019c62d1009 0xcc00887f7030a 0x12cc258832a8153 0x27842ce83e881b7) (w 0x38629581030d4a 0x40c02140e581a6 0xb632a802c8087 0xb20b9c05d1171)) (q (w 0xdac00f402d8aaa 0x10c463341a98f92 0x24f447641c98ac6 0x82e295893a8413) (w 0xeca078c49f01e1 0xde2114c3b50612 0x129c3b384cd0206 0x312128c9b30bb6))) (q (q (w 0x9e436142538a4e 0xa8628e8b5084ff 0xad628f83690601 0x328a0f1c04f03c5) (w 0x26d2137cb5904de 0x242a0eec37703ba 0x2502025c9b50096 0x96422942d18c92)) (q (w 0xba6196805a85a7 0x168a175c04b16dd 0xddc13f42ed8e0e 0xbce187821084ff) (w 0x11843078531048d 0x3ec07f86f8848f 0xddc2fc8cea85eb 0xc06372870885f3))))) (q (q (q (q (w 0x8c203ac0750811 0x1844154231873e 0x44c08e88a08613 0x54e1cf8152823b) (w 0x22ea187ca830611 0x1e402d432b8112 0xcb6044887880f3 0xd1e3e0883106dd)) (q (w 0x2fea112c22500b5 0x16ac22384dd17c2 0xe34365869d1046 0x170437086190ce2) (w 0xf740e883a886c3 0xda608185ad0b5e 0xdae2a8854b17f5 0x12bc629803d0389))) (q (q (w 0x119c26c403d87de 0x12c014897086df 0x17c410b8b128713 0x86e1e1821a8747) (w 0x21d21d2c28f118d 0xa3c3e543a98022 0xede3d380008757 0x28821dfc9490785)) (q (w 0x17bc12082b30bb2 0xf2c1e187c71626 0xf0c41c86ed0f5e 0xf2c3e383b700b6) (w 0x1f2c3db86670f5e 0x1641e1883914ae 0x1641e143c18786 0x3ec014870687a3)))) (q (q (q (w 0x94c09f8141083e 0x1b8422c87b304a7 0x7c3218353030a 0x18c04584030122) (w 0xacc3e082230576 0xee43d580d50b7e 0x1f1c12081971726 0xf0c2ec8a570f96)) (q (w 0x2c4c02d85ef0be2 0x1f1c2ba85f7076e 0x1f2c1e583c107a2 0x25ea06ac7af14ae) (w 0x90618487eb0b86 0xf0c06a80590611 0x28411f81f880b3 0x17c4325830f0143))) (q (q (w 0x211440d858704b2 0x22840d380110f62 0x904140882900b6 0xf2c3d587eb00c2) (w 0x1ebc52b87cb0786 0x28454140d580b2 0x20ac12c85f10c96 0x1e9c422881b0b0e)) (q (w 0xe7c0d940a1834e 0x443d880a10682 0xf2c3d5803b1142 0x1ebc1e181991726) (w 0x28602c8a570f96 0x22c0818381003d 0x23c11187c100c6 0x65c5c982b30bb2)))))))) (q (q (q (q (q (q (q (w 0x28402d80d50786 0x16652b87cb00b2 0x162047c32f0b95 0x33c5264059877e) (w 0x23e2eb808e8143 0x18c050808b0351 0x65c0ca80590446 0x90440981310566)) (q (w 0x1bac3e5808f1142 0x72a047c7b10bb2 0x147c3848c1b1a12 0x1bb402c89250f5e) (w 0x20d43d8808f00b6 0x176402d408f8f62 0x3562a0836a8143 0xb2a0ccc19b0b15))) (q (q (w 0xdc413540f381e6 0x2664a480988337 0x26ca0d9c6110d69 0x177c21b41cb8bc2) (w 0x9061dd881083f3 0x9ba015c3bb0055 0xe3c144425984e6 0x91e1ef824684d7)) (q (w 0x5ba002c1a50009 0x7040df416f874e 0x706152805a834b 0x16a0dac1b500b5) (w 0xa7402d416d82da 0x9ce158805a84df 0x16a140c2b300b5 0x170c02d42898b9e)))) (q (q (q (w 0xa9618c805a853b 0x16a124c24900b5 0x23402d408b8116 0x20e041805a811b) (w 0x16a03ec07d00b5 0xaa402d42b1863e 0x7a60f4805a8553 0x16a0f5c1eb00b5)) (q (w 0x7bc02d41f183e2 0x6de0db805a83df 0x16a043c08700b5 0x7b402d421d843a) (w 0x886110805a83db 0x16a10fc21f00b5 0x88c02d4227844e 0x7ee0ff81fa80b7))) (q (q (w 0xb220e3c1ff038d 0x67c5c441ff83fe 0x9940e3419f86a2 0x89a111c58d0b22) (w 0x7bc2d942658502 0xb26046840c8567 0xb2e02c8b691499 0xc3e050808b1719)) (q (w 0x61420680630595 0xb243e4830f003e 0x16405085dd17f6 0x10a42178423078a) (w 0x190c5ea87c68593 0x96a165c6e109ba 0x2be41bc425b8c22 0x1ce4328875f0956))))) (q (q (q (q (w 0x15841a782d7030e 0x1dfc47984fb1346 0x1a3412d8723152a 0x234050840c830f) (w 0xa26144859085af 0xc24174829d0441 0xc260988195032e 0x2ba18cc6711765)) (q (w 0x1f0433a83870dc2 0xb5c0df880d069a 0x1f1c04487af05ce 0x23c1e480590632) (w 0x2c7a057c3c5078e 0x18405742e784f2 0x18410d43198262 0xbca030c0e90262))) (q (q (w 0x1dc41b983ad0526 0x96c4ad87411302 0x15d41d181a70f4e 0x1a3464987ab0772) (w 0xbc3d7421b811e 0xd3c18d821b05e7 0x13e43568c25069a 0xc643d9868d00c2)) (q (w 0xa041844061811e 0x86c1e282d68437 0x46449b421b80b2 0x2243d7880d0f8e) (w 0x1edc1a384af0436 0xc2602c80e685af 0x1ebc40680610f81 0x86c18487cb005e)))) (q (q (q (w 0x65c63e843280c3 0x1ecc23f8a308437 0x170410d80af00f6 0x2f644cc84f90a16) (w 0x1843e380e900b2 0x54c16b83090f96 0x1ee33c82b280c3 0x186455d83c50b59)) (q (w 0xda057c7b30792 0x26ec3b7806d0f1e 0x1f1c3d38825079a 0x1a9c2b085230f52) (w 0x6fc0d281a70be2 0x1f24680802f0f5e 0x13ba01bc08f00c2 0x1ddc3de825307c6))) (q (q (w 0x126c218841d025e 0x50409f801f01fe 0x18c04585750f82 0x88402d87c7054a) (w 0x6540cb86ef0f5e 0xee4164802f0142 0x1843e484c50f56 0xde01b8281011e)) (q (w 0x6560f782a50609 0xb8432686a70b09 0x4cc090419785be 0x1e5c5e2421b8f32) (w 0x7ea110c211041a 0x225c25189d70546 0x4e422681970572 0x86c3e0822100c6)))))) (q (q (q (q (q (w 0x1eac1dc81a7052e 0xdc0c2801f011e 0x7ee17980610f92 0x1f0415c82a50a41) (w 0x278a10dc94f05be 0x263c129c3ad03d2 0xa940958385043e 0x324c0c3421f85e2)) (q (w 0x1a3464e83a30aea 0x333c022834f0e82 0x242c4ef899704ea 0x18c09b821f0f82) (w 0x7c15b87ab0772 0x6ac0d6819d030a 0xdc0fd808f0436 0x4de17980610f92))) (q (q (w 0x9e43d982f915b9 0xd341a7873d163a 0x3ec4cb89d10e0a 0xadc3d583b901fe) (w 0x6ac0d68185003e 0x4dc09e80370436 0x1f2404782f303f6 0x94c182418780c2)) (q (w 0xa9410dc385131e 0x4f407c81870f82 0x61400f82b7026e 0x1843e481fb006e) (w 0xa94095821a826f 0x156c542418785e2 0x2bc2d789a30c1a 0xf24047829d0cee)))) (q (q (q (w 0x1ab427187868437 0x7843488a77001a 0x86c3e38575039a 0x1eac1dc89c30356) (w 0x74406880d3098a 0xadc0c387c113be 0x4dc0998185003e 0x23c17981fb006e)) (q (w 0x16ca006c0610f92 0xa7433b83250b76 0x59415081cd0f8e 0x341a68351069e) (w 0x61c3e089df03a2 0x33c06980d10266 0x7c15b81fb026e 0x1eac1dc8037030a))) (q (q (w 0x1843e4808f0792 0xde14e80ae801b 0xed2006c00d0755 0xe14057c281054a) (w 0x265c17087c1034e 0xe1463787c0826f 0x1edc03087c906e6 0x18cc2c941fb801a)) (q (w 0xa041568223038e 0x7c03681a8838f 0xd341d9874d0502 0x1843e481fb145e) (w 0x225400f41a9811e 0xecc3a682930502 0x1f240fd834d05b2 0x295c3e581a900c2))))) (q (q (q (q (w 0x7342e489de8437 0x1f040e6c10318de 0x26b414083b5054a 0x17bc12b85930f5e) (w 0x1abc0ce86470d22 0x34410d8b990d5a 0xee40fd81a901a6 0x1f241e480590f56)) (q (w 0x343db808f00c2 0x278a0d4ca570f96 0x18841fe8b1d0866 0x2054165863b092a) (w 0x160414086e10142 0x73210dc1a70bde 0x4dc3e0864701a2 0xed41a682a50d56))) (q (q (w 0xa0410d8c75163a 0x7ec0d581a7035a 0x1eac03087c90dc2 0x343db808f0772) (w 0x65c047413785e6 0xa944e187c0839b 0xa0458e83b5069a 0x193c181421b8dc2)) (q (w 0x2b4a10fc2db14d2 0x2c742c48293063a 0x86c10f834d0d4e 0xbc3d781cd01a2) (w 0x6a427e81fb026e 0x23c03087c90dc2 0x295c3e5800d0f6e 0xde4344894e826f)))) (q (q (q (w 0x6a639e87390ebe 0x34c3278cfb0ec9 0x17e4133835f06f2 0x23cc25482a70352) (w 0x4dc3d9868d0a56 0xee43d580610f92 0x343db808f052e 0xd7a0d4ca570f96)) (q (w 0x126c39c8101120e 0x34c07083790ebe 0x14ac47982a70d1a 0x7ee13381e6839b) (w 0xa5c0d481cd129e 0x1ecc29588f3054e 0x1edc52b87cb026e 0x23c03087c9001a))) (q (q (w 0x241a0d4c3b90f56 0x73616e885d0202 0x13e40e680cf0985 0xa941d6834d1346) (w 0x6ac0d680e10f82 0x16414082890f5e 0x23cc1b982a70792 0x1edc09b87b30a56)) (q (w 0x23c1dc87ab001a 0x1843e48a570f96 0x18bc11441cd833a 0x88c2c981c70c62) (w 0x6740e681a70f5e 0x23cc30683730352 0x4dc3d9852b1916 0x1f2c04783c900b2))))))) (q (q (q (q (q (q (w 0x3600687b714ae 0x12fa01bc671006d 0x3425780590682 0xde01b87b2826f) (w 0x1f2c0d4c52301e1 0x1edc081893d0666 0x71e03087c9026e 0xaa403d897f0789)) (q (w 0x341e481c70f82 0x160a03dc037053a 0x6e43e041c78482 0x9410dc943039b) (w 0x1843e4800d035e 0x86a0d7c1370f6e 0x6bc2fb825f0056 0x1cec395876b038e))) (q (q (w 0x343d583b90efe 0x1a341d1857504d2 0x23c03d87c7048e 0x1843e481370f6e) (w 0x12a408182c4835f 0x194430884cd11e6 0x6bc253899d0a5e 0x343d5868d04d2)) (q (w 0x1f2403d87c70aea 0x4dc3db808f00c2 0x71e00681b8835f 0x1fc1ee85dd0f95) (w 0x71c3e081031416 0x4dc3db8059094e 0x86e05080610f92 0x1f2c0c283a30379)))) (q (q (q (w 0xf74187801f0bba 0x192432782c31416 0x86c05080590f56 0x40c047807b0f8e) (w 0x1843e481370f6e 0x10c401582c0837b 0x7c3e581851966 0xf741ef830f0bba)) (q (w 0x3402c87ab0772 0x77c2f6821b0142 0x1f1c08181bd05fa 0x23c03087c900f6) (w 0x13ba00fc1370f6e 0x134423383a31362 0x40c00f8a551402 0x6bc10d87ab0772))) (q (q (w 0x1843e4807b0f8e 0x73409b87b7011e 0x71c3e0401f801a 0x325c64282fe8057) (w 0x16608181d914b6 0x186433885c106d1 0x7c1e480590f8e 0x1843e481370f6e)) (q (w 0x118c12840598dc2 0x322c4f082450ba6 0x1a342958c77054e 0x10c21387c680f7) (w 0x4dc3db80590f66 0x6be03087c9003e 0x4dc3db85c10669 0x6f63e380610f92))))) (q (q (q (q (w 0x85c5c482d315c1 0x2d020e3c68d0be2 0x17cc3cb81a30ed6 0x14c40e38a6d0e76) (w 0xdd40de899d150a 0x1ecc02181af06ee 0xee400f802b00b2 0x1edc047800d0f56)) (q (w 0x1ebc03087c9026e 0x1543ee401f805e 0x15612480ee8057 0x34c09e802505bd) (w 0x186152826480b3 0x8944f581b50725 0x9241d7408f854a 0x7bc1528aaa81df))) (q (q (w 0x68e1a08230826f 0x40c505859b13bd 0x37445941af8c96 0x4440241118222) (w 0xc406c801e836b 0x47c18d8219152e 0x3665a482ec8063 0x11e023804d0279)) (q (w 0x56a026c4051825 0xc4c0268bad0a16 0x47c1898bfa823f 0xd340b8415b9046) (w 0x234174814c837b 0xc6c50441c781d2 0x6fc406834d10ee 0xd8445e86e11046)))) (q (q (q (w 0x231404488bb038e 0x3a44cc815b0556 0xfc40f885b082b7 0x22f463e8404839b) (w 0x7c40681d118d2 0x43c08a82e913be 0x22ec0a2814d01f2 0x23a087c1530112)) (q (w 0x9bc0e7824b059a 0x7bc11382250382 0x208c096408f853a 0x2cc5d2810e822b) (w 0x2ce43b82e9011a 0x43e059808d0aad 0x8440c8111003d 0x9a413d829700de))) (q (q (w 0x22ec2ba81db034e 0x1a3409888bf0112 0x43c26282ab118a 0xc6c0a988291186) (w 0x21dc406832a80df 0x1be0a9810f00de 0x22f40f782b11465 0x19e408a410f80de)) (q (w 0x50a08ac06f117a 0x7d41068ba500c6 0x22f408b8ad903a2 0x43c08a81a700de) (w 0x164c4f984c0821f 0x1f2c0e18ba507b6 0x23143468665059e 0x22ec2bc84c50556)))))) (q (q (q (q (q (w 0x2b640fa8207021e 0x22f441488c3022e 0x19e408b8af100de 0x87a087c06f117a) (w 0xc6c0874115834e 0x422059c0b3021f 0x69c58a8b5b14da 0x4c435480b30f32)) (q (w 0x17e445f868d04fe 0x231404488bb1116 0x43c43b84c50556 0x59a059c8291186) (w 0x1f1434685f114da 0x9bc12541178e86 0xba40ab809b075a 0x6f40ba87cb06e6))) (q (q (w 0x12c08380e912d6 0x13e41a680b30082 0x208c08b86a91712 0x17e404488bb117e) (w 0x222c346827f0576 0x230c15588c500de 0x43c43b84c51052 0x20840d6870e80df)) (q (w 0x42c32584d1020a 0x1cf4037823f0a62 0x17e404488bb117e 0x222c346827f0576) (w 0xaac462810f10ee 0x1be26288291186 0x14c44b6804b164d 0x1bc2e98375069e)))) (q (q (q (w 0x1a3445f888b0576 0xaac462810f10ee 0x54c41488c3098a 0x7bc14e822680df) (w 0x230c0ad81528137 0x1be03788c71052 0x12059c7390739 0x43e4a78997069e)) (q (w 0xe4208bc34f1121 0x1c4c49a412d8cea 0x16a4361891f150a 0x16120a1c68d0aea) (w 0x7520adc5f30356 0x7b403041bd8a56 0x92a0e1c07d0142 0xecc34f86270382))) (q (q (w 0x320e7c6cd0d9e 0x7c600a801d0032 0x7400c8015003d 0x66304805a802b) (w 0x2fe42a185390029 0x20c006401d862a 0x1bc455400d80f2 0x1e627180ea80df)) (q (w 0x4ea041c0a50029 0x29617880510302 0x502013c0270bed 0x1fe2075c13b19c2) (w 0x21c01b418180de 0x2e431e403780fa 0x81e101894e83eb 0x220a10bc1530fe1))))) (q (q (q (q (w 0xaec29e4219872e 0x87e0a987fa8437 0x52111c2ef0e79 0x5c00f42298a12) (w 0x712009c01b0026 0x13408f846912ea 0x5e26980130626 0x5a00dc9d113bd)) (q (w 0x31d200bc4af0ce6 0x5a0fcc22f03f2 0xc8c25e40178aa6 0x2bb42038053088a) (w 0x4c1e784af07da 0x8c626f801480a7 0x9064a78ce5132d 0x20e62b80830169))) (q (q (w 0x20a05ac6ed1a2d 0x124400a425384e6 0x9cc62b808304af 0xddc13c86c68107) (w 0x8740cd837e84bf 0x271c0b580b50106 0xb7a05ac01304e6 0x1f8a0b5c2dd19ce)) (q (w 0x66e4dc877504a6 0x47c127899910e5 0x4c257833f11f6 0x12bc1eb8802843b) (w 0x636009818c849f 0x5fa129c0131069 0x48c0aa896b012e 0x11a426a40978026)))) (q (q (q (w 0x25e0098c13012e 0x2c444ba879509ad 0x304c0508b57012e 0x4ac0e087ce812f) (w 0x9961528187070a 0x4ac0e0826f0319 0x4ae152867b030e 0x61e4dc8b2108f9)) (q (w 0x63628e850b0029 0x147428581c5030d 0x25e00980a1012e 0x61e1a783510e79) (w 0x147400a426993a2 0x4c10e8313023e 0x10ac1f38074823f 0x1d6026808707aa))) (q (q (w 0x29c58c804d003d 0x29e257867b0892 0x2bb458c804d16ad 0x220406688d90cee) (w 0xbc46784af014e 0x25c401811f11da 0x336009824a812f 0x267a08fc01306fd)) (q (w 0x4c4f1421d8026 0x9e60098a0e8497 0x10a2144c01306b9 0x4c2da42a18026) (w 0xaae0098a408553 0x712156c0130b55 0x4c27441c58026 0xace0098b4c8563))))))))) (q (q (q (q (q (q (q (q (w 0x1fa215cc01307f5 0x4c1ab42c18026 0x83e009820e8587 0xcc210ac0130429) (w 0x4c14142c58026 0x1ce00980728507 0x98a0b7c01302dd 0x4c05142638026)) (q (w 0xf6009803c8147 0x23a0e7c013039d 0x4c164408f8026 0x4e009812c8593) (w 0x32064c0c90029 0x298446740dd81ba 0xb2e08f83b0825b 0x3760a580dd028d))) (q (q (w 0x44c08e800d134d 0x4c449c809701ba 0x3a404b400d812e 0xce451488ce81bb) (w 0x2bac14686631622 0x514450806302aa 0x75c06e899b0676 0x22040ec811902ba)) (q (w 0x236404b800d0062 0x93c6038b54801b 0x4c433b8327095e 0x3604b8119001a) (w 0xc610e81c10595 0x3204bc6b70541 0x55c066400d8076 0x23cc28b81e681bb)))) (q (q (q (w 0x189c12541138a5e 0x19c437181cf0d9e 0x40c15d8cd2823b 0x76371801c828b) (w 0xb3c1528037011d 0x83a01bc6bb026e 0x9ec57c408f836e 0x51e12583ac826f)) (q (w 0xaac0ab817b04d5 0x23b20bdc385056e 0xd9415989c90cd6 0x23ac00688b50766) (w 0x66c0c28cb2836f 0x22d440188810856 0x2e41a9419b801a 0x1dd425180b70546))) (q (q (w 0x66c65981850fc6 0x22d437088ed01ca 0x2844018881001a 0x2de129802f0502) (w 0xdcc1c68c7711d9 0x94c47580b7036e 0x28400688b5005e 0x22040818c870502)) (q (w 0x236400688b51006 0x66e52b88c2816f 0xdcc63b40b7816e 0x5bc58e83b311da) (w 0x2d4a0dbc8eb058a 0x61403241cf8946 0x594151824a80cb 0x1b8410441d78946))))) (q (q (q (q (w 0x170414081b70413 0x200c0038881005e 0xb120dbc00d116a 0x22040db81ff0412) (w 0x3445a85c11006 0x18205bc0b70336 0x51c00f81e9010e 0xa0405083850892)) (q (w 0x2dc030c1c3054a 0x2f6c307841e836f 0x23f4062813f1916 0x316295818500da) (w 0x3140e1c1cf0fc5 0xecc1a6899501a6 0x22d440188df113e 0x22543f141cf801a))) (q (q (w 0x1f8a104c293056e 0xf3c5a989fd155a 0x32dc365818d1372 0x18842bb86750cd2) (w 0x73c12588ed181e 0x200c1c282090766 0x112401788cf034e 0x3120e7c25311d6)) (q (w 0x2d4a062cc6b01a6 0x3143f184a3056e 0x23ac0e786e111da 0x237c44f82530892) (w 0x22d446c80b71006 0x329a062c1b7001a 0xa940ca809b010e 0xd204dc3850502)))) (q (q (q (w 0xd2c65388d7080a 0xecc155817b02ae 0x17041c282c502de 0x3320b7c02f0cf2) (w 0x18f430d861d14ba 0x5d44dc81570172 0xbc2e0816502e2 0x7cc4808aa4832b)) (q (w 0x6de1d3824b0c3a 0x31ac067846d0329 0x5bc0db809b030a 0x200c00382c311da) (w 0x3142e0800d116a 0x2dc22481c3016e 0x1f8c07c89e882df 0x19e40b782b702f6))) (q (q (w 0x2dc062809b1006 0x7bc2b6409b8336 0x52c59c814c816f 0x4b6017812c818b) (w 0x874018826f0495 0x52e0e080cc8063 0x26a046c08d0189 0x1b84162414d8d92)) (q (w 0x214341814c82df 0x26a042c09b018a 0x23604d8927011a 0x26c18d8881025a) (w 0x47c2ff4085810a 0x26a07bc0f70572 0x59a096c8eb0582 0x5944398459101a)))))) (q (q (q (q (q (w 0xbc07483eb119e 0x14ac1a688ed0136 0xa9c3a187c50d1a 0x3445a88ed011a) (w 0x4b41a788df06a2 0x33dc67f400d810a 0x34440831b0222 0x634141400d8136)) (q (w 0x3a4046cb1d0aee 0xd34006809b0223 0x2c5ca400d810a 0x113a005c61f0ae2) (w 0x29740ba896b00e6 0xe841d3865f097a 0x144c07380e90016 0x53400688c30136))) (q (q (w 0xe45d080c48017 0x144c0738bf90842 0x26c04a80ed196a 0x26c341800d1186) (w 0x7b4190400b8016 0x642006c449003e 0x1fc1de403989f6 0xaec08189e100b2)) (q (w 0x7a039c52b0952 0xef203ec08700fa 0x21627e855b0952 0x21e47082d90d5d) (w 0x522005c03b0015 0xbc45d40958a56 0x31601788d28137 0x1d6a073c02f0ff5)))) (q (q (q (w 0x79441d40e581ca 0x1bf41aa872f0466 0x68417a80fb0ea6 0x3b612a82f100a2) (w 0x14439e8c9d0035 0x274438f401b85e2 0xd0c293890b02a2 0x14434a85d306ea)) (q (w 0x3444e1802905e2 0x28a014c2bb05ba 0x9e41ad8367023e 0x4b6014836c8147) (w 0x236a079c0f3003d 0x4402e4149853e 0x22da02ec00b002e 0x2cc1a4414d97e2))) (q (q (w 0xaec0c889410e7a 0x5ee33b860482a3 0x88a0cac12b10f5 0x78c2d0419b822e) (w 0x1bac45b41b78b3e 0xb34137814a8387 0xa941c28307075a 0x2ee05d82dc8297)) (q (w 0x79c479836f15b9 0x142412b82ae839f 0x1bb43a680f7023e 0xe6c0f5826081ef) (w 0x8f407b80a30512 0x28e14e82810dda 0x3de46e8017115d 0x78e43a80171109))))) (q (q (q (q (w 0x7ae4778017116d 0x52407280b71105 0xe2a0f6c00b098a 0x7ce3c284e70836) (w 0x174c2f884e105a9 0x82663a819106ea 0x2e22107cc790d45 0x59a10ec3510be6)) (q (w 0x22ba111c7bf159e 0x45c0e74195832a 0x9b40a3423384ce 0x22fa11ec385054a) (w 0x642125c5e11916 0x2c72127cc750d2e 0x7fc0b742618566 0xcf20b7c00b0cfa))) (q (q (w 0x9ae57a89810fc2 0x94c45b812b1105 0x9e612981ea84db 0x2f22144c34f0051) (w 0x83c0fc428d8576 0xa5c63a819109f6 0x4ac43b41f9857a 0x22c400b88e6841f)) (q (w 0x221c00b88a6853f 0xa8e00888c48543 0x265a155c3a91105 0xaec081894f0342) (w 0xd4410980ba8343 0x7641be80568177 0x265c12a894e83b3 0xa5c1c482fa8427)))) (q (q (q (w 0x56a12ac2bb06ea 0x2a8c4de42af8aea 0x8a2159c68d16b2 0x1e0419e42298a36) (w 0x79439787350316 0x149c57a89b50096 0x62e2e983750052 0x20840b5804b01d9)) (q (w 0x79615d894f132e 0x22aa15cc2eb1369 0x1bac46341c38386 0xb2e0f581c3002e) (w 0xb3646980171159 0x236a02dc08b00b5 0x62c12042cf84a6 0x2d43ee418b83ca))) (q (q (w 0x9740d68185115a 0x29440c581dd01da 0xaec4a78997033a 0x259405180a8816b) (w 0x277c022813f0a3e 0xdd439e801b13a2 0x34c067800b0572 0x28e16780b501a2)) (q (w 0x74421a84510521 0x26d435980f9083e 0x1a4c48185230a5a 0x97c1bb81dd0d16) (w 0xb3c05a80a304fe 0x2a612188748147 0x52051c0a304d9 0x33c2a8854b1332))))))) (q (q (q (q (q (q (w 0x148c441825f0316 0x28c45b87a904ca 0x22c04140a3859e 0x2d614788bc8107) (w 0x3b63d48c5301a9 0xa3c462418b816a 0x99443b418b8316 0x28c0c581c283bb)) (q (w 0x31c436040a384f2 0x178446a88b1053e 0x221a051c0a30bca 0x62e028889304ca) (w 0x1d451e80970029 0x4a20f2c9c718a6 0x4a64ef81d10b7a 0x15442a580530029))) (q (q (w 0x62c05140538f52 0x40c0d483328147 0x52414e81ed0546 0xaaa0d4c00b098a) (w 0xa8c0d4825d807e 0x13140a4829d03da 0x9cc02d41a98016 0x270c151819d0066)) (q (w 0x13442918145023a 0x2dbc64c804f027e 0x277c1b981d104ea 0x40c63780d301a2) (w 0xa7425080f50eb6 0x13140a481a911de 0xce00580a30022 0x15e4116808f10d1)))) (q (q (q (w 0x7bc152803715fe 0xa7401982ab0432 0x13140a481a911de 0xce00580a30022) (w 0xb660f86250059 0x84c43d821511b5 0x14a02dc8db188e 0xcc02d808f853a)) (q (w 0x28e0a688b880b7 0xac2054c0a90015 0x2dbc02784d10a46 0x40c06980d113be) (w 0x19c4451822b0eb6 0x22dc0a481a911de 0x8b4066411d8016 0xa7415280370026))) (q (q (w 0x23bc08e82ab03de 0x52412988b70352 0x2c019824d00b6 0xb741a681988027) (w 0xaec62387991192 0x174c5f589a48067 0x3e4291812916fe 0xaec57687a918a6)) (q (w 0x16e0098033136e 0x12bc576815f0651 0x5c009803300b6 0xcc62382128067) (w 0xcc10a887a8067 0xad44b9801e80b7 0x30c10a84af0faa 0x2bb407c89e9182e))))) (q (q (q (q (w 0x125c12b40c381da 0x4c061805a81db 0x21e2019c03302f6 0x152c079405b8486) (w 0x1ea41fa8b190246 0x236c33b84af15da 0xc2c10540338066 0x41c08189e10476)) (q (w 0x30e29584a90576 0xaf4503827102ed 0x23440e8844d137a 0x31ac2e0802f0ada) (w 0x3ce45b852b11c6 0x158421c87a50a01 0x4d409c86b31242 0x7440d3820d00ce))) (q (q (w 0x1704017856d11a2 0x14ac06182ab01e6 0x22dc45181490026 0x30e129800b0066) (w 0x40c4ef82071285 0x2d8c0b2801481e7 0x7dc2f18513069a 0xdd407980cf01a2)) (q (w 0xaec63789b70476 0x2c45b82a311c6 0x30c151801304ba 0x94c0058033116e) (w 0x67443488d08187 0xec208ec9c314c2 0xdcc08e834d170a 0x19f41788c6f03fe)))) (q (q (q (w 0xcc45b81490026 0x4e12980c30016 0x4c15585c10585 0x23bc00580330292) (w 0x9aa009c2530186 0xaec4cb824102d6 0xa2019c2f100a2 0x6b4019828d05b2)) (q (w 0x15d4048812f0356 0xaec0bc82f100a2 0xce12180508053 0x22b2061c24303c5) (w 0x28c4588029005e 0x440f280130152 0x272c3f340a38016 0x31ac0e285510802))) (q (q (w 0x2f406785090452 0x22e41668c530196 0x203461b80f903b2 0x2a60058011190e) (w 0x113412c82bd1581 0x2b4c06c8a0518d6 0x14d4102843f14d2 0x69c3d38575104a)) (q (w 0xc34017805b1866 0x4c051805d0152 0x44061800b0022 0x28c02e80a90016) (w 0x3d4458405b8026 0x48c1cc82c880bb 0x35401e8b2d09aa 0x440e1403d98a6)))))) (q (q (q (q (q (w 0xf6005803d0147 0x22fc02b821510ed 0x2c01e80a3051e 0x1314165800b0066) (w 0xf8a019c00b0146 0x1dec0db8b5d0c1e 0xf639c872f0e82 0x2b3202bc2771175)) (q (w 0x2e2c023813d008a 0x16c019403d807a 0x5c1d240338026 0xa40538882808f) (w 0x4c471802f11a2 0x89a014c033098a 0x11240a3807d03d2 0x220c02dc2a5070a))) (q (q (w 0x28e01988e30342 0x16c06980e11105 0x22dc14080a10146 0x7a051c0330052) (w 0xa6c25180818102 0x31ac3f280a9856e 0x1e9c1718204817b 0x2f401788d1034e)) (q (w 0x28c64888830892 0x22dc29581bd0952 0xa600980330052 0x2312006c2a50019) (w 0xa6019802914ae 0x15ec14080a104c1 0xdec11783370362 0x684389849b0ebe)))) (q (q (q (w 0xaec63781af0bda 0x23bc0f588e31146 0xa9437080308147 0x23bc05188830063) (w 0x28e01980130052 0x20205ec01d1189 0x112407682b70536 0x220c63587e507fa)) (q (w 0x10d408a40819922 0x2344688015069a 0x30e1fe802f0aee 0x28c4778081019e) (w 0xcc01481eb0026 0xcc01488ef017a 0x235404788b08027 0x274402289de8053))) (q (q (w 0x61c08b801b0336 0x7cc0864033932e 0x1ef401980031042 0x45c0c387390472) (w 0x9fc4cb82bb04ce 0x4c0c580290d1a 0x16e140805a8103 0x65414e805310ea)) (q (w 0x5fa040c0810147 0x20c0aa81230a96 0x291c03a87df0592 0x22c0eb808280eb) (w 0x19442b980750fb6 0xdcc4ef81d103e6 0x12c07f80650f7a 0x1ce411c873d0082))))) (q (q (q (q (w 0xaec06880290036 0x1a3413f82890bf2 0x4c04080cf01a6 0x45c0fd40298146) (w 0x42c3b68d108083 0xe412840758a56 0x91402080750396 0x14ac1538c8b11e6)) (q (w 0xa4611824b01ca 0xa6009868d0ab2 0xa407b808f02e5 0x2cc025801a8073) (w 0xde01780368037 0x4fc2ad820102a1 0x9d45b78c990a1a 0x40c06980d113be))) (q (q (w 0xaec3ad818f18de 0x21ec01888dc8097 0xaa400a40318096 0x22141c683fd005a) (w 0xa94112402d853a 0x112403e8037001e 0x12c14e802d03de 0x4c01480390062)) (q (w 0x244038819a8053 0xbc402885751042 0xb62fc82bb02f2 0xae01580a90fb9) (w 0x6140168031805e 0x1c0c39e870b014a 0x5e41788051051a 0xb614485f90576)))) (q (q (q (w 0x304c4b58b2d0f55 0x2dfc27c834d0a46 0xb44588201165e 0xb9c57c402d8d42) (w 0x5c06285751042 0x45c03b80fb02e6 0x14415d89970426 0xe6016829f05e2)) (q (w 0x1acc53b84fb0f11 0xb9c048828d02a2 0x5c062857502b6 0xe406980d102e6) (w 0xa7c17880510576 0x96c01e402d805a 0x16c18688790aea 0x99c08b80a1005e))) (q (q (w 0x4c014868d005a 0x107c2f880868073 0x79c3a182e51302 0x21e42ba825b036e) (w 0x7e201ec68d1926 0x87401e819109fa 0xbc030805110f2 0xb4186803901a2)) (q (w 0x4c014868d1926 0x78c09581728073 0xa4009802d0072 0x61c27d89a2805b) (w 0x34c35986ff083e 0x23cc12280730082 0x92c153852b0952 0x1a340de8c231926)))))))) (q (q (q (q (q (q (w 0x1bfc3b040398ab2 0x179411b827b06f6 0x13f41888cb2807b 0x60c0a885290ab6) (w 0x6bc637818f007a 0x78415d805900fe 0xe408189df03be 0x10627e8598807b)) (q (w 0x1a3c27584a9029d 0x1342025c525094e 0x1ce03f855b010a 0x206294845b0ac5) (w 0xb7c264864d16b9 0x1e2c24280250ac6 0x1cec39b80eb17b6 0x50427e84fb0082))) (q (q (w 0x20e040813b0202 0x9414387f305bd 0x12dc5f1402580d2 0x132418b802517b6) (w 0x20c2b085650a4a 0x50408b80390102 0xf409d80fd0202 0xc40d68196804b)) (q (w 0x1ce2034c0410e0e 0x192c397859f0c26 0x1a41ef88f1068a 0xf42ad81d50952) (w 0x2ec0128185022e 0x9e0d6802680d3 0x1c415f81250181 0x131c09e802717c6)))) (q (q (q (w 0x9e1f085250992 0x1214025871d0f19 0x9c2af875916e6 0x2ec08b8039062e) (w 0x12e5bb81ba804f 0x1a40188575004e 0x9605d8025030a 0x34c3598bdb00c9)) (q (w 0x9c02080b0804f 0x333409f40278862 0x1acc0558bdb0c96 0x13f427d8041077a) (w 0x19604080d101a6 0x14945b987590061 0x9c03285610aca 0xef2032c0250102))) (q (q (w 0xc418b80870be2 0x1a60c880d101a6 0x1a2038c2d11849 0x1c401885750096) (w 0x614099807f00e6 0xe401280d300ca 0x940308050804b 0x96014802d0026)) (q (w 0x7a401a81c101b9 0x19d40a5800d075a 0x2bec15284f9069a 0x804597887d11ce) (w 0xf401c86a1004a 0x360098029005a 0x2ec346827f0065 0x22ac00e88b8804b))))) (q (q (q (q (w 0x2d44574029808e 0xc60b188aa805b 0x1f140b081f30ca1 0x1d0c39e82390006) (w 0xaec13f80251042 0x45c05d868d0316 0xa3c0ee40038052 0x4c01680310006)) (q (w 0x23c4554003801a 0x36c0644025917a 0x144c0fb8b631212 0x33c0068025005b) (w 0x325444540038006 0x18c00c402580a2 0x22ec410819b13a2 0xaec01780a10502))) (q (q (w 0x253c0ce81170e7a 0x4ac43b82bb02f2 0xc401280bb051e 0x15a00cc031008e) (w 0x8241464025851e 0x15c10782af0366 0xa4018828f1116 0x3400980030032)) (q (w 0x231c01b88768007 0xa0411e4019917a 0x145c29180f110ee 0x62014c75b0466) (w 0x663ad802914ae 0x542f885a502c9 0x22f40178c7d1176 0x148c0e880f1086a)))) (q (q (q (w 0xddc1f489df14da 0x31bc08185f906ea 0x6406980cf031e 0x21dc14e805a8053) (w 0x622018c02d117a 0x1c940498299015a 0x1e843d287110e96 0x93c220845d09fe)) (q (w 0xd7c0a2801b0d56 0x4fc271864709a2 0x1240a88c3b009e 0x277c13a8b6f008a) (w 0x63c63781030052 0x34c06880310576 0x340098019019e 0x16409b40198006))) (q (q (w 0x6bc62c85f906ea 0xaec0c78c6f0206 0x18443b401b8d1a 0x265a00dca570036) (w 0x93a014c0bb028a 0x1e941bd84ff0826 0xa424d86b30ebe 0x7840ef815100f2)) (q (w 0x40c0d7805913be 0xa615d818f18de 0x2ba018c01d1109 0x231c43b8afb0dc2) (w 0x6400d802914ae 0xe00680130006 0x340018a57117d 0x3601f80308007)))))) (q (q (q (q (w 0x2484265810107c9 0x6620d852f094e 0x61a00dc0a710ed 0x80c0e940298d12) (w 0x2a43ed40318336 0x22ac43a8c6b0892 0x19c61986fe8067 0x14d4110818700d6)) (q (w 0xac0d382b3037e 0xbc019801b18d6 0x73a019c117061a 0x87414b874106b2) (w 0x221c45681a70566 0x17c45e84035861a 0x69414b81e70e82 0xf60d382b3006f))) (q (q (w 0x8740cf806d0055 0x29c01e8878808b 0x11461c803d8d1a 0xc3401780350036) (w 0x6e01980d101a6 0x8ec090826914c1 0xa2401440338576 0x22ec6358029825a)) (q (w 0x1a3460580330056 0xbc2f485f9136e 0x302c018894e806b 0x8ec2fc89b70d1a) (w 0x9445540318576 0x302c01980310052 0x962fc89b70d1a 0x942f4857f1161)))) (q (q (q (w 0xda00dc6a10036 0x1a340d382b3043a 0x295c00d8002804b 0x17c40a1401b8026) (w 0x69414b81cf0226 0xa60d382b3043a 0xa4017803f10f1 0x30cc017888e8053)) (q (w 0x17e41ba83628063 0xa463780f3136e 0x2642f440298062 0x8045bf84f90a46) (w 0x4c001801b0052 0x17c40a181ce8053 0x45c05d82b3102e 0xa9c01c82328063))) (q (q (w 0x45c08980310136 0xc612580f30176 0x73c39e81db0dfd 0x69c159821d052e) (w 0x34c125802f1176 0x1de400c403781a2 0x1d412282230396 0xa9c645852b0072)) (w 0x198d1a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,83566440808473),(2,2150150837085366486082543937691666),(3,1139537709519003701),(4,548888),(5,983093),(6,15100526646),(7,17047003262),(8,16979533911),(9,83571205644313),(10,14631420108),(11,2089175),(12,2576175536713696768897453499031573),(13,684616968120475673),(14,2089185),(15,9798992004),(17,14765670452),(18,2576175536713844387886039516487721),(19,170158797699022538564539657861521324810257),(20,1013393487565332505),(21,15301640208),(22,1843348),(23,229),(24,4543574225770094555246711053426708),(25,2535563674272599466825920998088729),(26,67704531934394149557837849),(27,304914104791132860043239382261567209021461),(29,249),(30,310373244210458135006378606107781897748521),(32,123315045764145496264917058),(33,4685936913316292403225),(38,1687685),(40,1491011),(41,15571149015),(42,9298122851647712821288),(46,117656066662507),(47,247725470450524196),(48,1499176),(55,123159664861280),(59,38085074302354262623354902),(61,2576175536713881281385732613005337),(62,9799016488),(63,53332421566486),(68,1876121),(70,17114300564),(72,463924641380319239),(74,38387195238940656766492694),(75,118211392716932),(79,120406456533124),(80,1908776),(83,1761463),(84,1196177),(91,70126220757639103253241896),(92,138554371768461),(97,77078318826046679912194089),(98,17046683748),(99,1416248423091927156538183912380439050125164585),(102,12483674284),(107,144296839433610434885571216589253932892164),(111,14429610036),(113,103365100068916),(115,10201366552),(119,9445588753034395418664),(130,14647106643980540108804),(131,391843407506776071),(132,3468379712220525805572),(133,69827377619015),(135,2535563670040953260794049395326994),(136,17114300569),(138,3726634157842379481129),(139,68723436593172),(141,4686035995257410584622),(143,1564844),(147,1761413),(149,14429904936),(161,21104029996760417836154294109888528428),(162,311992929644143835590567493657),(169,1253428),(174,14430101657),(178,14698381460),(179,13503588686185123004494),(180,21104029996758604189170456233704349749),(182,95118829191208),(183,1148517970738585641),(185,14362329174),(190,846777896962129972),(192,123159664394264),(195,14610384314609596538926),(198,1810638),(201,846777896961998900),(209,12349374516),(210,563009333827641385),(217,572013784303329327),(218,684615321202122776),(220,1499188),(223,563005482785480745),(227,1253416),(228,8032143720095996112946961548836881),(229,33551455035463848864268334),(230,1071984270166253608),(241,100064014549046),(242,16980303912),(248,119860593524789),(250,76171108330861195588665485),(254,16980090932),(255,9150418326556760252457),(266,16980304055),(267,100059182432280),(269,562980193548214313),(270,572025878931218477),(271,125351036878872),(280,13826097243),(282,1126004373065261239),(287,572025877991931983),(290,563017030140936269),(291,572025879065714767),(292,12415565864),(293,1008876143908839511),(298,38388006724525521826414613),(304,140203303665840),(305,17114300602),(311,11879702568),(320,1450024),(321,14765400212),(322,391835709717291015),(325,4501446956782230888501),(327,1843415),(331,68723436593188),(335,8456593494),(336,8456421443),(337,1008874494372872279),(339,572025878663061551),(340,17114652877),(341,963870384137904182),(342,17114652849),(352,2072729),(354,2097336),(355,12550823988),(358,125352782102614),(380,122106193817080500637327413),(384,16980582452),(406,100065826603062),(409,70126220505419381507285014),(416,1220660),(449,22542538678277),(458,1843347),(463,1548340),(501,1679513),(510,2089179),(524,127558449922184),(527,15053020595190753755202),(534,20605184021130399021559869065257959430),(548,1499283),(560,69827377635407),(596,51682885181459),(604,16980262933),(620,4095636594410358423596),(646,423386197420032007),(666,29139474259987),(699,2089167),(723,981902380337037398),(738,633895425855351596469057470488),(745,69825297080375),(756,125351506649129),(757,262474118076966323544475885574),(764,572025875844210733),(771,120960037584979),(831,1499289),(895,1787965337157812228),(898,1823994134176776196),(899,1842008532686258180),(908,2324537473808440926213),(909,26391030702085),(924,1769972931565568044),(926,1783483730447679532),(928,1819512527466643500),(929,1842030525603495980),(956,3252551),(972,454893802491289620),(1028,3911173669917072728105),(1030,463926290647785513),(1038,1153061709118496958),(1106,70126220505415531538866201),(1108,51682885427219),(1145,69827377741886),(1191,30240126828564),(1193,12027772588649064611918),(1194,1153060608666992819),(1205,14765490323),(1207,2213857015963320467462),(1227,32989040254996),(1228,1679508),(1229,84122707067025),(1238,4612140932571314167849),(1242,34088551882790),(1243,571987392802971689),(1245,2804215865172004241414),(1249,32989040255012),(1286,454917442997755909),(1295,238708374114467845),(1304,572010485164728400),(1323,225),(1328,454896551404675113),(1346,69827377872990),(1354,122408425186410819356295234),(1391,127008693616775),(1396,4649056922774018572332),(1405,12818825270),(1420,135254360342735),(1422,17114300592),(1431,16912310332),(1453,55531578957860),(1465,32039854998555396720312336),(1473,7181475876),(1485,981897982155882520),(1486,3579060193706555678737),(1561,55529833930793),(1569,123153825849411),(1589,436871705521192977),(1595,572025878663061566),(1598,15503843494),(1605,572025879535558743),(1609,572024229798355023),(1672,572010484829118496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc400c8035006d 0x6c0148c430496 0xca00cc0030026 0x29c0f182bb00be) (w 0xbc16681a702e6 0xc00982a1053e 0x514006401b8032 0x69c0df8b8306a2)) (q (w 0xbc00e88d2801b 0xc00c801b001a 0x13f408a400d8026 0x35c2f5401d935a) (w 0x8441068285052a 0x1f9c0368185143e 0x51444284490152 0x30cc463801d06a2))) (q (q (w 0x760d382970a6a 0x69c4d68b5b0229 0x98c34f82348053 0x5140b78afb0063) (w 0x74014834d06a2 0x6c00c80030026 0x12040e4401d801a 0x34401382850dfe)) (q (w 0x1b46358185143e 0x7445d888f0056 0x6c0018013005e 0xc40ff400d801a) (w 0xe34370834d058a 0x19f40068b2f11ce 0x6400180130d42 0x2fc4b740038016)))) (q (q (q (w 0x15d44cb80910ca2 0xaec07380530ffa 0x1a34050812b0fe2 0x360018017100e) (w 0x50c24a84890461 0x18342f785f10c7a 0x1de402089530d52 0x15d40c387431926)) (q (w 0x14c3f887fd0366 0x2843ff80090256 0x1fdc00b88070d1a 0x39c140834f06a2) (w 0x3400187f90006 0x3600187f7051e 0x1fdc00681e51009 0xf5400f400d8006))) (q (q (w 0x28403e841915be 0x4e00187f9072a 0x25bc27c834d12d5 0x11840108a31003e) (w 0x174c17c84d90e0a 0xaec45485f90a1a 0x18340e680b70fe2 0x14ac1538c8b0d8a)) (q (w 0x1ffc004868d0026 0x1c40285970142 0x1712003c003001a 0xe34154881d0d3a) (w 0x1c40386e10502 0x1fe2003c0030142 0x5a2009c00314ae 0x91c2ba87f10516))))) (q (q (q (q (w 0x6d407380610d1a 0x1ff43ff80090a56 0x340098003000e 0xa0413040078016) (w 0x2840038807005e 0x2401e40078006 0x1fec10e87ff0026 0xc00b8807000e)) (q (w 0x2c6400a400d85e2 0x19dc257899902ca 0x270c3fe80cf069a 0x343f88809129e) (w 0x1c3fd81a70ffe 0x253a006c0030fee 0x12bc10a87f10972 0x20140018007034e))) (q (q (w 0xc3fb87fb001a 0x24012400d805e 0x6d400380130ffe 0x5e0058003001a) (w 0xe1400b8031100d 0x1c014834d05e2 0xc005800d036a 0xccc38c8108802f)) (q (w 0xeba00cc52b18ee 0x201c1c686e1055a 0x1e643fe85c10032 0x7fc15d81071012) (w 0xa41a680170fe2 0xc0da87ff0cfa 0x2c003800d0026 0x3a4001c00301ce)))) (q (q (q (w 0x360e38002800f 0x1e03780070059 0x3a400a899b013d 0x464009c3eb009a) (w 0x253a00bc00302ba 0x22a400289c3085a 0x4c4083852b0ba6 0x2c00b805d0006)) (q (w 0x1600689b70576 0x1445b82c10005 0x30c0064005802e 0x3a445b800511de) (w 0x2c1558003002e 0x440b94019802e 0x5c15580050032 0x1c00140058016))) (q (q (w 0x45a002c005002e 0x1e001813104aa 0x2a542d3845902cd 0x6941a685f102ca) (w 0xfac456880d14c2 0x3a409880090112 0x1ef43a0868d0006 0x22c44db80070e72)) (q (w 0x5cc006821b002e 0x42c0b4400b802e 0xe0c17b807f09a2 0x22a439e810f0dfe) (w 0x31dc295824b000e 0xc0988009136e 0xaec08385590436 0xfac0f84007801a)))))) (q (q (q (q (q (w 0xc062857707fa 0x237463e80128033 0x1c6c0e88293163a 0x2ba407c8105136a) (w 0x17c1a6818700ee 0x69c4068a610f32 0xc09880090032 0x1c006821b0576)) (q (w 0x2242f440078016 0x1e0068003000e 0x5c0038a5700dd 0xcb2003c0050006) (w 0x4c4004806f004a 0x1c43e800d0006 0x2652b8005002e 0x2e003832d0005))) (q (q (w 0x34014834d0221 0x244428875000a 0x2c00b80070006 0x1433f8002800b) (w 0x1612481a28007 0x12003c0030601 0x25403d40058006 0x92c08182f100a2)) (q (w 0xc0dc40098ab2 0x37c04b818c8017 0x3600184af0046 0x4e00181530fed) (w 0x64a00bc00302f9 0xc1a040198006 0x7600182c68037 0xe7a00fc00303f9)))) (q (q (q (w 0xc00040218006 0x8e001811a8003 0x54a012c00301c5 0xc12440278006) (w 0xae001816c8053 0x3ba016c00300a9 0xc10f40318006 0xe00182168067)) (q (w 0x3201ac61d0199 0x47c1d6400d824e 0x74066826f0042 0x14010802b0032) (w 0xc2002c0290036 0x6600f82810dda 0xac3008955002d 0xa43768019023e))) (q (q (w 0xd431e4017803e 0x2e400a8495013a 0x5c40ba815702b2 0xbc2e080210506) (w 0x22ac0008004802b 0x36017800d0026 0x1c1c2ba89bb1419 0x107c0e5806d18d6)) (q (w 0xa142b18d1116e6 0x200a009c52b0952 0xb44754019836a 0x5e00684c5002e) (w 0x236200ec04311b5 0x40c00e8011012a 0xcca008c0270032 0x14ac08180110b82))))) (q (q (q (q (w 0x2202008c0270032 0x5c008800b0556 0xa008c00d098a 0x14406340038016) (w 0x2e6a00bc27d05e2 0x5c22c823f0c0e 0x9140b284f909f6 0x9f4010801b0046)) (q (w 0xcc3ff88f3150a 0x1a3400680270a56 0x2401780050022 0x1f52004c011001a) (w 0x4c4b581850152 0xbc00588790042 0x91401184f909f6 0x92c64582a711e6))) (q (q (w 0x14346852b1886 0x3400880090006 0x1c46140038076 0xc462800d0546) (w 0x122430d81f4800f 0x13e4141801502ea 0x1a84010801b0046 0x22941bb802f0b82)) (q (w 0x10c45e80070b82 0xc00684c50302 0x2c43b4007800a 0xe52b8003000e) (w 0x1e0018027100d 0x26010801b0119 0x940544007800e 0x45ce87e70042)))) (q (w 0x3c01780050006 0x2212000c003000e 0x600080030016 0xc0008a57118d) (w 0x12 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2725404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3935,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u100 Z1856 100),(R u120 Z2794 120)⟩,⟨⟨(R u100 Z180 100),Z4062,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),Z2020,(R (R Z3099 u108 108) u122 122)⟩,⟨Z521,Z1375,(R (R Z2354 u14 14) u42 42),Z3322⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 Z1583 96),Z2560,Z3663⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z1037,(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z331 79),Z4098,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 (R u96 Z1217 96) 120),(R u100 Z2055 100),Z3158⟩,⟨(R u79 Z550 79),Z1430,(R u78 Z2375 78),Z3469⟩,⟨Z895,(R u96 Z1639 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u85 Z1065 85),(R u37 Z1913 37),(R u120 Z2910 120)⟩,⟨⟨(R Z429 u137 137),Z4136,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1248 57),(R (R u106 Z2168 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1462 21),(R u79 Z2415 79),Z3524⟩,⟨Z927,(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2679 100) 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4157,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u120 (R u96 Z3299 96) 120)⟩,⟨(R u78 Z703 78),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3609⟩,⟨Z956,Z1785,(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1010 u28 28) u148 148),(R (R u100 Z1866 100) u108 108),Z2799⟩,⟨⟨(R u100 Z185 100),Z4084,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1167 85),(R u120 (R u100 Z2043 100) 120),(R (R Z3104 u108 108) u122 122)⟩,⟨(R Z533 u15 15),Z1390,(R u106 Z2361 106),Z3328⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u101 Z1894 101),Z2851⟩,⟨⟨(R u79 Z346 79),Z4102,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1221 120),(R u57 Z2080 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1435,Z2387,Z3491⟩,⟨Z899,(R u96 Z1647 96),Z2627,Z3752⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4025,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2188,Z3258⟩,⟨(R Z615 u108 108),(R u85 Z1482 85),Z2420,Z3547⟩,⟨Z931,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z3866⟩⟩,⟨⟨⟨Z152,Z4045,Z152,Z152⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R u121 Z3026 121)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4161,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R Z1337 u122 122),(R u37 Z2290 37),(R u96 Z3303 96)⟩,⟨(R u78 Z714 78),(R u96 (R u78 Z1542 78) 96),(R (R Z2483 u80 80) u108 108),Z3613⟩,⟨Z967,(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R u100 Z1870 100) u108 108),Z2824⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4088,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1180,(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨Z541,(R u96 Z1421 96),(R u106 Z2367 106),Z3376⟩,⟨(R u21 (R u1 Z847 1) 21),Z1592,(R Z2591 u122 122),Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1049 21),(R u101 Z1901 101),(R u120 Z2897 120)⟩,⟨⟨(R Z401 u80 80),Z4127,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1225 96),(R u121 (R u106 Z2096 106) 121),(R Z3205 u122 122)⟩,⟨Z565,(R u96 Z1439 96),Z2399,Z3501⟩,⟨Z906,(R u96 (R Z1655 u80 80) 96),Z2643,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z462,Z4146,Z462,Z462⟩,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1518,(R u79 Z2426 79),Z3557⟩,⟨Z936,(R u100 Z1750 100),(R u100 Z2687 100),Z3900⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4051,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z3036 121)⟩,⟨(R u78 Z502 78),Z1341,(R u101 Z2311 101),(R u120 Z3307 120)⟩,⟨(R (R u78 Z720 78) u80 80),(R u78 Z1546 78),(R (R Z2487 u80 80) u108 108),Z3639⟩,⟨Z972,(R u100 Z1801 100),Z2770,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u37 Z1878 37),(R u120 Z2837 120)⟩,⟨⟨(R u78 Z288 78),Z4092,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1204 u32 32) u56 56),(R u120 Z2051 120),(R u121 Z3137 121)⟩,⟨(R u79 Z545 79),(R u96 Z1425 96),(R u78 Z2371 78),Z3424⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1599 79),Z2606,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u120 Z2906 120)⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,Z1235,(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨Z576,(R u21 Z1452 21),Z2411,Z3517⟩,⟨Z923,Z1659,(R u120 Z2674 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),Z1958,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z486 78),Z4151,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1305,(R Z2220 u108 108),(R u96 Z3294 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R u78 Z1529 78) 96),Z2435,Z3602⟩,⟨Z945,(R u106 Z1756 106),(R u120 (R u100 Z2692 100) 120),Z3905⟩⟩,⟨⟨⟨Z175,Z4057,Z175,Z175⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨Z512,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3317⟩,⟨(R u79 Z768 79),(R (R Z1574 u15 15) u32 32),(R u121 Z2516 121),Z3645⟩,⟨Z984,(R u100 Z1845 100),(R u120 Z2790 120),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u100 Z1857 100),(R u120 Z2795 120)⟩,⟨⟨Z181,Z4063,Z181,Z181⟩,(R u85 Z1157 85),Z2026,(R Z3100 u122 122)⟩,⟨Z522,Z1379,(R u106 Z2356 106),Z3323⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 Z1584 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u101 Z1890 101),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z334 79),Z4099,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2056 100) 120),Z3166⟩,⟨(R u79 Z551 79),(R u96 Z1431 96),Z2382,Z3473⟩,⟨Z896,(R u96 Z1641 96),(R (R Z2617 u52 52) u179 179),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z612 u80 80),(R Z1470 u157 157),Z2416,Z3525⟩,⟨Z928,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3824⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z495 106),Z4158,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1319,(R u37 Z2281 37),(R u96 Z3300 96)⟩,⟨(R u78 Z704 78),(R u96 Z1539 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨Z957,(R Z1787 u36 36),(R u37 (R u21 Z2719 21) 37),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3982,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2804⟩,⟨⟨(R u100 Z186 100),Z4085,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1168 85),(R u100 Z2044 100),Z3105⟩,⟨(R Z534 u15 15),Z1391,(R u106 (R u78 Z2362 78) 106),Z3351⟩,⟨Z830,(R u96 Z1588 96),Z2583,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u101 Z1895 101),Z2858⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1222 96),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z557 79),Z1436,Z2388,Z3495⟩,⟨Z901,(R u96 Z1650 96),Z2630,Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259⟩,⟨(R (R Z616 u80 80) u108 108),Z1496,(R u79 Z2421 79),Z3548⟩,⟨Z932,Z1712,(R u120 Z2684 120),Z3868⟩⟩,⟨⟨⟨Z155,Z4047,Z155,Z155⟩,Z1128,(R Z1983 u167 167),(R u121 Z3027 121)⟩,⟨⟨Z499,Z4165,Z499,Z499⟩,(R Z1338 u122 122),(R Z2299 u173 173),(R u120 Z3304 120)⟩,⟨(R u78 Z717 78),(R u78 Z1543 78),(R (R Z2484 u80 80) u108 108),Z3632⟩,⟨Z969,(R u100 Z1798 100),(R u101 (R u85 Z2745 85) 101),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u37 Z1873 37),Z2825⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4089,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1182,(R u100 Z2048 100),(R u57 Z3117 57)⟩,⟨Z542,Z1422,(R u106 (R u78 Z2368 78) 106),Z3412⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1596 79),(R Z2592 u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2898 120)⟩,⟨⟨(R Z403 u80 80),Z4128,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u120 (R u96 Z1226 96) 120),(R u121 (R u106 Z2100 106) 121),(R Z3206 u122 122)⟩,⟨Z566,Z1444,(R Z2404 u15 15),Z3503⟩,⟨Z920,(R u96 (R Z1656 u80 80) 96),Z2644,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,Z1282,(R Z2217 u108 108),Z3263⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1521 u14 14) u32 32),(R u79 Z2427 79),Z3598⟩,⟨Z941,(R u106 (R u100 Z1752 100) 106),(R u100 Z2689 100),Z3901⟩⟩,⟨⟨⟨Z172,Z4052,Z172,Z172⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u121 Z3037 121)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1352,(R u101 Z2317 101),(R u120 (R u96 Z3308 96) 120)⟩,⟨(R (R u78 Z721 78) u80 80),Z1553,Z2488,Z3641⟩,⟨Z980,Z1808,Z2771,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨⟨(R u78 Z290 78),Z4093,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R Z1206 u32 32) u56 56),Z2052,(R u121 Z3138 121)⟩,⟨Z546,(R u96 Z1426 96),(R u106 Z2372 106),Z3427⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1633 96),Z2610,Z3704⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3211⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1455 21),(R u79 Z2412 79),Z3519⟩,⟨Z924,(R u37 (R u1 Z1666 1) 37),Z2675,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u108 108),(R u120 Z3295 120)⟩,⟨(R u78 Z651 78),(R u96 Z1530 96),Z2439,Z3603⟩,⟨Z946,(R u106 Z1758 106),(R u100 Z2693 100),Z3908⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4058,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u121 Z3041 121)⟩,⟨Z515,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3318⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1577 u15 15) u32 32),Z2541,Z3649⟩,⟨Z985,(R u100 Z1847 100),(R u120 Z2791 120),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,Z995,(R u100 Z1860 100),Z2796⟩,⟨⟨(R u100 Z182 100),Z4064,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1159 85),(R (R Z2034 u36 36) u56 56),(R (R Z3101 u108 108) u122 122)⟩,⟨Z528,Z1388,Z2358,Z3325⟩,⟨Z795,(R u96 (R u79 Z1585 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u101 Z1891 101),Z2849⟩,⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1219 96),Z2064,Z3167⟩,⟨Z554,(R u96 Z1432 96),Z2383,Z3475⟩,⟨Z897,(R u96 Z1643 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z613 u80 80) u108 108),(R u85 Z1475 85),(R u79 Z2417 79),Z3545⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),Z3825⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z496 78),Z4159,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1331,(R u37 Z2284 37),(R u120 Z3301 120)⟩,⟨(R u78 Z705 78),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3611⟩,⟨Z959,(R Z1788 u36 36),(R u37 (R u21 Z2720 21) 37),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u100 Z1868 100) u108 108),Z2806⟩,⟨⟨(R u100 Z187 100),Z4086,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1169 85),(R u120 Z2045 120),(R u57 Z3106 57)⟩,⟨(R Z538 u15 15),Z1392,(R u78 Z2365 78),Z3352⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 (R u79 Z1589 79) 96),(R Z2588 u122 122),Z3690⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4005,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1045 21),(R u101 Z1896 101),(R u120 Z2890 120)⟩,⟨⟨(R Z376 u136 136),Z4125,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 (R u96 Z1223 96) 120),(R Z2086 u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z558,(R u96 Z1437 96),Z2390,Z3498⟩,⟨Z903,(R u96 (R Z1653 u80 80) 96),Z2641,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u121 Z1274 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260⟩,⟨(R (R Z617 u80 80) u108 108),Z1500,(R u79 Z2424 79),Z3550⟩,⟨Z933,(R (R Z1734 u36 36) u42 42),(R u120 (R u100 Z2685 100) 120),Z3898⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,Z1129,(R u101 Z1985 101),(R u121 Z3028 121)⟩,⟨⟨(R u106 Z500 106),Z4166,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1339 u122 122),(R u101 Z2304 101),(R u120 (R u96 Z3305 96) 120)⟩,⟨(R (R u78 Z718 78) u80 80),Z1544,(R Z2485 u80 80),Z3633⟩,⟨Z970,(R u100 Z1799 100),(R u101 (R u85 Z2746 85) 101),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u37 Z1874 37),(R Z2829 u56 56)⟩,⟨⟨(R u78 Z284 78),Z4090,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1188,(R u120 (R u100 Z2049 100) 120),(R u57 Z3118 57)⟩,⟨(R u79 Z543 79),Z1423,Z2369,Z3415⟩,⟨(R u85 (R u65 Z862 65) 85),Z1597,(R Z2593 u122 122),Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1053 21),Z1905,(R u120 Z2902 120)⟩,⟨⟨(R Z404 u80 80),Z4130,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨Z567,Z1447,(R Z2408 u15 15),Z3505⟩,⟨Z921,(R u96 (R Z1657 u80 80) 96),Z2645,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4148,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,Z1288,(R Z2218 u108 108),Z3291⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1524 u14 14) u32 32),(R u79 Z2428 79),Z3599⟩,⟨Z943,(R u106 (R u100 Z1753 100) 106),(R u120 (R u100 Z2690 100) 120),Z3902⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u121 Z3038 121)⟩,⟨(R u106 (R u78 Z504 78) 106),Z1353,(R u101 Z2320 101),(R u96 Z3309 96)⟩,⟨(R (R u78 Z723 78) u80 80),Z1566,(R u57 Z2490 57),Z3642⟩,⟨Z982,Z1811,(R Z2776 u56 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1029,(R u37 Z1882 37),(R u120 Z2839 120)⟩,⟨⟨(R u78 Z293 78),Z4094,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u96 Z1213 96),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨Z547,(R u96 Z1427 96),(R u106 (R u78 Z2373 78) 106),Z3443⟩,⟨Z883,(R u96 Z1634 96),Z2613,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3227⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2413,Z3521⟩,⟨Z925,(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100),Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z489 106),Z4153,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,(R u96 Z3297 96)⟩,⟨(R u79 Z656 79),(R u78 Z1536 78),Z2444,Z3606⟩,⟨Z953,Z1765,Z2700,Z3910⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4059,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1144 21),Z2009,Z3052⟩,⟨Z516,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3319⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 Z1580 96),Z2547,Z3651⟩,⟨Z988,(R u100 Z1848 100),(R u120 Z2792 120),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R (R u100 Z1865 100) u108 108),Z2797⟩,⟨⟨(R u100 Z183 100),Z4083,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R (R Z3102 u108 108) u122 122)⟩,⟨Z532,Z1389,(R u78 Z2359 78),Z3327⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 Z1586 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u101 Z1892 101),Z2850⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,Z1220,(R u57 Z2076 57),Z3178⟩,⟨(R u79 Z555 79),(R u96 Z1433 96),Z2385,Z3488⟩,⟨Z898,(R u96 Z1645 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z614 u80 80) u108 108),(R u85 Z1478 85),(R u79 Z2418 79),Z3546⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),Z2682,Z3854⟩⟩,⟨⟨⟨Z149,Z4044,Z149,Z149⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u78 Z497 78),Z4160,(R u78 Z497 78),(R u78 Z497 78)⟩,(R Z1336 u122 122),(R u37 Z2287 37),Z3302⟩,⟨(R u78 Z706 78),(R u96 Z1541 96),(R Z2482 u108 108),Z3612⟩,⟨Z962,(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R u100 Z1869 100) u108 108),Z2823⟩,⟨⟨Z188,Z4087,Z188,Z188⟩,(R u85 Z1170 85),Z2046,(R u57 Z3111 57)⟩,⟨(R u79 Z539 79),Z1393,(R u106 Z2366 106),Z3373⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1591 79),(R Z2589 u122 122),Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u101 Z1898 101),(R u120 Z2896 120)⟩,⟨⟨(R Z400 u80 80),Z4126,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 Z1224 120),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z562,(R u96 Z1438 96),Z2394,Z3500⟩,⟨Z904,(R u96 Z1654 96),Z2642,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1507,Z2425,Z3551⟩,⟨Z934,(R u106 (R u100 Z1749 100) 106),(R u120 Z2686 120),Z3899⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4049,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u121 Z3029 121)⟩,⟨⟨(R u106 Z501 106),Z4167,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1340 u122 122),(R u101 Z2307 101),(R u96 Z3306 96)⟩,⟨(R (R u78 Z719 78) u80 80),(R u78 Z1545 78),(R (R Z2486 u80 80) u108 108),Z3635⟩,⟨Z971,(R u100 Z1800 100),Z2753,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u37 Z1875 37),(R Z2830 u56 56)⟩,⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1194,(R u100 Z2050 100),(R u121 Z3132 121)⟩,⟨(R u79 Z544 79),Z1424,(R u78 Z2370 78),Z3417⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1598 79),Z2594,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R u120 Z2903 120)⟩,⟨⟨(R Z405 u80 80),Z4131,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u120 (R u96 Z1228 96) 120),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨Z570,(R u21 Z1449 21),Z2409,Z3506⟩,⟨Z922,(R u96 (R Z1658 u80 80) 96),Z2646,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),Z1957,(R u121 Z2937 121)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4149,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,Z1293,(R Z2219 u108 108),(R u120 Z3292 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1527 96),Z2429,Z3601⟩,⟨Z944,(R u106 Z1755 106),(R u120 Z2691 120),Z3904⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4056,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨(R u106 Z505 106),Z1358,Z2325,(R u120 (R u96 Z3310 96) 120)⟩,⟨(R u79 Z761 79),Z1571,Z2511,Z3644⟩,⟨Z983,Z1817,(R Z2777 u56 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1036,(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120)⟩,⟨⟨(R Z296 u69 69),Z4097,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1216 96),(R u120 (R u100 Z2054 100) 120),(R u121 Z3144 121)⟩,⟨Z548,Z1428,(R u106 (R u78 Z2374 78) 106),Z3445⟩,⟨Z894,(R u96 Z1637 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z415 1),Z4135,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3231⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2414,Z3522⟩,⟨Z926,(R u37 (R u1 Z1677 1) 37),Z2677,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨(R u78 Z491 78),Z4156,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R u120 Z3298 120)⟩,⟨(R u78 Z702 78),(R u96 Z1537 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨Z954,Z1782,(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,(R Z1154 u151 151),Z2011,Z3096⟩,⟨Z520,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2351 u14 14) u42 42),Z3321⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 (R u79 Z1582 79) 96),Z2548,Z3661⟩,⟨Z989,(R u100 Z1850 100),(R u120 Z2793 120),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
