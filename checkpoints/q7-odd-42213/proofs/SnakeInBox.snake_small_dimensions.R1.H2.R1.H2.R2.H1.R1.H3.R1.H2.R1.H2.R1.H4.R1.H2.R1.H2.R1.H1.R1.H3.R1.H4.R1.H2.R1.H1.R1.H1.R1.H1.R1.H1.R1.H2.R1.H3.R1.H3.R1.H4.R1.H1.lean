import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2691461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 7449468967) (lf 5839167571) (lf 1153058410315055288)) (node (node (lf 96217938927759) (lf 136353804124246) (lf 96217938927759) (lf 96217938927759)) (lf 20804255782) (lf 14832853147) (lf 3359007)) (node (lf 6241345557) (lf 106115691421857) (lf 9445746397716005126304) (lf 3359055)) (node (lf 127004935774343) (lf 1695949) (lf 7315497005) (lf 3408255))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 4362477615) (lf 1531270608053633044) (lf 141304224653501)) (node (node (lf 1204243) (lf 16913317990) (lf 1204243) (lf 1204243)) (lf 12685107355) (lf 139103322218715) (lf 3506473)) (node (lf 8191210140627843072142) (lf 581699) (lf 130307766132963) (lf 3375457)) (node (lf 101716168335497) (lf 7315628109) (lf 131407344877774) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 136352327729216) (lf 2617319431) (lf 2617319431)) (lf 797232803100295312) (lf 1761367) (lf 141304224751809)) (node (lf 3556941829) (lf 139101174472891) (lf 6376087639) (lf 3506485)) (node (lf 1859747) (lf 97926681115943859833552900) (lf 1612345298024710182) (lf 3408231)) (node (lf 1417379) (lf 7449731143) (lf 679987) (lf 15771877406))) (node (node (node (lf 73735) (lf 16644595832) (lf 73735) (lf 73735)) (lf 1387141674136010772) (lf 9076798002144061472918) (lf 3482023)) (node (lf 2293780) (lf 516155) (lf 1004422578034032798) (lf 3178821)) (node (lf 125906229502117) (lf 118211393151111) (lf 136355080093924) (lf 3391859)) (node (lf 11879686309) (lf 1712209) (lf 2039929) (lf 15033172003)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 5839151123) (lf 1007707)) (node (node (lf 113810124955783) (lf 15033262176) (lf 113810124955783) (lf 113810124955783)) (lf 136901614280873) (lf 14698569883) (lf 3178789)) (node (lf 1279072873453092876) (lf 106115557105825) (lf 6913040483) (lf 3473749)) (node (lf 26940786663461) (lf 1695939) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 4362477609) (lf 119311307530437) (lf 1153060609606779068)) (node (node (lf 10403111059) (lf 2064619) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 139103322218701) (lf 3244331)) (node (lf 123708011454623) (lf 1630403) (lf 128108474179749) (lf 3490145)) (node (lf 128105521225897) (lf 15906513101) (lf 7449747505) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 188022327492678) (lf 141304157438144)) (node (lf 46732801122309) (lf 139101174472877) (lf 52232641437727) (lf 3424567)) (node (lf 29139809902597) (lf 954875284410613892) (lf 128108608413863) (lf 3539303)) (node (lf 1532079) (lf 100949364644900102929432590) (lf 2023635) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 123159530176596) (lf 2751602697) (lf 2751602697)) (lf 103916265447573) (lf 136904298930391) (lf 3211535)) (node (lf 1269787) (lf 4228243487) (lf 1585320401457348688) (lf 3375433)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 1925227) (lf 3375481)) (node (lf 12684992677) (lf 6510223437) (lf 3080313) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 14698602707) (lf 16846119099)) (node (node (lf 10035389090457605750792) (lf 126459138850916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 136351858458792) (lf 53332555817045) (lf 3211559)) (node (lf 88521357615255) (lf 7121298999747529801888) (lf 1876069) (lf 3408215)) (node (lf 1333091880732508196) (lf 1925339) (lf 909415) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 106114751783081) (lf 121510599237781) (lf 8255168575)) (node (lf 1220629) (lf 35738222026805) (lf 1826911) (lf 3457327)) (node (lf 1335331) (lf 5704884293) (lf 1044961022799544484) (lf 3309923)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 1657385143260282928) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 122610110881991) (lf 3195139)) (node (lf 116558232961156) (lf 1564735) (lf 123710025195735) (lf 3350935)) (node (lf 55528894275589) (lf 6912860231) (lf 8781695141208057757862) (lf 3375473)) (node (lf 1053944579064430754) (lf 14027448463) (lf 2056371) (lf 12886237248))) (node (node (node (lf 92918464454791) (lf 15772319828) (lf 92918464454791) (lf 92918464454791)) (lf 846777897163571348) (lf 136354476007638) (lf 3408153)) (node (lf 102815008776339) (lf 1441187619047702576) (lf 123710025179297) (lf 3490121)) (node (lf 2751782919) (lf 5436383241) (lf 1007723) (lf 3473785)) (node (lf 15906218125) (lf 6510223377) (lf 136905775456441) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 51132995625029) (lf 141304224768189)) (node (node (lf 7674638247921714299016) (lf 16913301604) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124083) (lf 6510321749) (lf 3375401)) (node (lf 122606218076311) (lf 9445602264933327044768) (lf 1603340847750594596) (lf 3539287)) (node (lf 101716168335525) (lf 6241787981) (lf 909359) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 990910679573217428) (lf 210014908956734)) (node (lf 3556941843) (lf 4362575925) (lf 6510338135) (lf 3309873)) (node (lf 811043) (lf 5704818693) (lf 56631493189671) (lf 3457381)) (node (lf 385069) (lf 5436465223) (lf 1007699) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 876611) (lf 13356032135) (lf 13356032135)) (lf 33538661834789) (lf 9076798002144061571270) (lf 3326211)) (node (lf 86871553228934) (lf 532543) (lf 123710025097375) (lf 3473729)) (node (lf 125905692598437) (lf 56630687948871) (lf 136904835916005) (lf 3482023)) (node (lf 7315267629) (lf 16040845519) (lf 1126035161941164210) (lf 14227767331))) (node (node (node (lf 112161729912964) (lf 125358687682646) (lf 112161729912964) (lf 112161729912964)) (lf 4228276263) (lf 6376087635) (lf 3522841)) (node (lf 119857371898002) (lf 175926223028272) (lf 141302345441489) (lf 3244363)) (node (lf 6912532487) (lf 180324605132808) (lf 2056427) (lf 3219847)) (node (lf 4228259887) (lf 123709085556881) (lf 141303956054201) (lf 2064419))))) (node (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 4228243471) (lf 6107603027) (lf 1121531562716496056)) (node (node (lf 113810124972175) (lf 16913186902) (lf 113810124972175) (lf 113810124972175)) (lf 170428463464486) (lf 14967070931) (lf 3440927)) (node (lf 6241624091) (lf 141300197744817) (lf 9445746397715736690848) (lf 3375445)) (node (lf 127005338427527) (lf 1679555) (lf 13429720636300764741676) (lf 3441023))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 12544200348022960848916) (lf 141304224522429)) (node (node (lf 10134659219) (lf 16643981419) (lf 10134659219) (lf 10134659219)) (lf 16845873339) (lf 139103053766869) (lf 3522857)) (node (lf 8191210140077751713934) (lf 680003) (lf 130307497681061) (lf 3408225)) (node (lf 128105521160359) (lf 100344827939109294114897932) (lf 131407344681134) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 16913006656) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 52232641470535) (lf 141304224555201)) (node (lf 5704425477) (lf 139100906021045) (lf 52232909938719) (lf 3522869)) (node (lf 1351717) (lf 125908377247941) (lf 1612349146650951718) (lf 3424615)) (node (lf 1532077) (lf 5302181903) (lf 1666398938913718322) (lf 136350046027806))) (node (node (node (lf 2751537157) (lf 2064451) (lf 2751537157) (lf 2751537157)) (lf 101716973740197) (lf 9076798001593970114710) (lf 3514795)) (node (lf 18790645768) (lf 4228243487) (lf 1843297) (lf 3211591)) (node (lf 125906229436549) (lf 127007486173319) (lf 128108541542568) (lf 3506547)) (node (lf 12685025453) (lf 6510223439) (lf 3080313) (lf 15033720928)))) (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 14430150867) (lf 1007675)) (node (node (lf 113811198697607) (lf 15772418144) (lf 113811198697607) (lf 113811198697607)) (lf 136902151184553) (lf 16846119067) (lf 3227941)) (node (lf 1279072875734843412) (lf 141300197728433) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 22542605918217) (lf 1794255) (lf 1067481769849749676) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (lf 3288670225) (lf 121510330785989) (lf 1139548160517701820)) (node (node (lf 12013723795) (lf 16913465464) (lf 12013723795) (lf 12013723795)) (lf 16845856923) (lf 139103053717709) (lf 3260715)) (node (lf 123708011454609) (lf 1728707) (lf 130307497435301) (lf 3514795)) (node (lf 128105521160329) (lf 14832738501) (lf 7315529777) (lf 92369580261406))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 483379) (lf 188022797295686) (lf 141303889002688)) (node (lf 117110136283283) (lf 139100905971885) (lf 6376054815) (lf 3473719)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 127008828350631) (lf 3309933)) (node (lf 1925295) (lf 14027448519) (lf 2023603) (lf 12080021539))) (node (node (node (lf 139273) (lf 125358553464916) (lf 139273) (lf 139273)) (lf 101716973625493) (lf 136904298930389) (lf 3457297)) (node (lf 3959676955) (lf 106115691405471) (lf 193520556818512) (lf 3408201)) (node (lf 1368103) (lf 5436399685) (lf 893035) (lf 3408249)) (node (lf 15906218149) (lf 663629) (lf 3080313) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 14430134419) (lf 1135045110511911098)) (node (node (lf 97317584773263) (lf 15301697636) (lf 97317584773263) (lf 97317584773263)) (lf 136352328261800) (lf 6510321755) (lf 3227943)) (node (lf 105014166282391) (lf 9445602264933595545776) (lf 55531981545509) (lf 3424599)) (node (lf 1333088032240467976) (lf 1053962173398220994) (lf 7449927759) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (lf 97318524493969) (lf 119311307415701) (lf 7449862207)) (node (lf 172051) (lf 4362575931) (lf 53332690034775) (lf 3506479)) (node (lf 303139) (lf 6778626117) (lf 1062975421309026468) (lf 3342691)) (node (lf 8560118005452542083208) (lf 14832738445) (lf 202317522141232) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (lf 12550824083) (lf 119311441649815) (lf 3227907)) (node (lf 116560313360530) (lf 4362592315) (lf 123710025195679) (lf 3375425)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 9076843046387410583718) (lf 3408241)) (node (lf 1417261) (lf 14966972615) (lf 1859795) (lf 548899))) (node (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 828761849185206420) (lf 136354476007636) (lf 3424537)) (node (lf 120407194820755) (lf 1441187619047702576) (lf 141302345490593) (lf 3539273)) (node (lf 6912548903) (lf 180325276237892) (lf 1941739) (lf 3506553)) (node (lf 8707709976289488437388) (lf 663569) (lf 136905775325369) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 51132995510293) (lf 139105067180253)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254906427) (lf 6510321741) (lf 3408169)) (node (lf 7010483411371519295630) (lf 9445602263833815416992) (lf 13134568224772871192612) (lf 3211615)) (node (lf 128104447402149) (lf 5436448781) (lf 7449927759) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 972894631594852500) (lf 210014103650366)) (node (lf 172037) (lf 4362575917) (lf 53332690001951) (lf 3375413)) (node (lf 1351843) (lf 6778560517) (lf 61029808136231) (lf 3506533)) (node (lf 368675) (lf 6376005711) (lf 1007667) (lf 125354929586206))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125476) (lf 8191327264458147414166) (lf 3350935)) (node (lf 117657878806662) (lf 4362592303) (lf 122610245099679) (lf 3506497)) (node (lf 99517145063557) (lf 56630687883271) (lf 128108608659625) (lf 3506545)) (node (lf 4094009381) (lf 14966972559) (lf 16712130791) (lf 14228414548))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 170428463464486) (lf 8255168603) (lf 3293467)) (node (lf 119859250970779) (lf 175926223011888) (lf 9445746397716005191888) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 180325276237832) (lf 1941613) (lf 3416479)) (node (lf 7449485359) (lf 123159329751244) (lf 136904835801273) (lf 2064547))))) (node (node (node (node (node (lf 548871) (lf 116559507521576) (lf 548871) (lf 548871)) (lf 91277957943850287122137102) (lf 5704933395) (lf 1153058409375531192)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 106115288703145) (lf 16846151899) (lf 3490079)) (node (lf 4093812749) (lf 106115557171377) (lf 9445746396616225063072) (lf 3391829)) (node (lf 783718705347707014) (lf 1794253) (lf 139104127590605) (lf 3473791))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 10403094675) (lf 16644923512) (lf 10403094675) (lf 10403094675)) (lf 12819325107) (lf 123709890928845) (lf 3162411)) (node (lf 106113677910161) (lf 811075) (lf 130307766132933) (lf 3440993)) (node (lf 101716168319113) (lf 14027432133) (lf 7449976913) (lf 16912613392))) (node (node (node (lf 4764852231) (lf 14227767363) (lf 4764852231) (lf 4764852231)) (lf 434227) (lf 1540282755446358086) (lf 141303956119745)) (node (lf 5704687637) (lf 106115557138605) (lf 6376087583) (lf 3359031)) (node (lf 29140078370853) (lf 125907840311429) (lf 13208364209366475784230) (lf 3457383)) (node (lf 1925293) (lf 7449862223) (lf 2056439) (lf 16912728094))) (node (node (node (lf 73733) (lf 2064579) (lf 73733) (lf 73733)) (lf 101716973740181) (lf 123709622509781) (lf 3547567)) (node (lf 2293768) (lf 516143) (lf 1585320401457348688) (lf 3227975)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 136355080093864) (lf 3539315)) (node (lf 11879686285) (lf 663631) (lf 3080313) (lf 15301640227)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 14698586323) (lf 16980599003)) (node (node (lf 113811198828687) (lf 136354475212896) (lf 113811198828687) (lf 113811198828687)) (lf 105565532881064) (lf 9224371956933029675162) (lf 3309861)) (node (lf 1302559) (lf 141300197695665) (lf 15504023779) (lf 3539285)) (node (lf 26940786663433) (lf 1925327) (lf 1135037413930401964) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 16912908340) (lf 10000343173) (lf 10000343173)) (lf 4362477585) (lf 117112149942421) (lf 1153060608667254972)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3309867)) (node (lf 123158188531870) (lf 1859779) (lf 1062977070778040516) (lf 3539297)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 202317522370640) (lf 98966650126366))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 417811) (lf 1540282755446358086) (lf 3162371)) (node (lf 117110136283269) (lf 864795044787683500) (lf 6375989279) (lf 3506487)) (node (lf 55528088969221) (lf 1630279) (lf 9076870068535266394310) (lf 3342701)) (node (lf 1532067) (lf 14966989007) (lf 2056419) (lf 12080930868))) (node (node (node (lf 2751602697) (lf 126458065109076) (lf 2751602697) (lf 2751602697)) (lf 103915996881045) (lf 123159866687700) (lf 3522833)) (node (lf 6107160603) (lf 106115691307167) (lf 193520556802128) (lf 3424585)) (node (lf 3154452519) (lf 4765294601) (lf 909419) (lf 3424633)) (node (lf 12684992653) (lf 6510223437) (lf 3080313) (lf 876579)))) (node (node (node (node (lf 1597575) (lf 16912810024) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 8043744303020015894674) (lf 141304224768237)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1531963) (lf 6241869909) (lf 3309863)) (node (lf 122606352326799) (lf 9445602264933595545760) (lf 59930162274341) (lf 3473751)) (node (lf 1333091880732508168) (lf 1679437) (lf 7449927727) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 106114751783057) (lf 121510330671253) (lf 210014909087838)) (node (lf 3556941843) (lf 4094124085) (lf 6510338139) (lf 3178801)) (node (lf 319523) (lf 5167947781) (lf 1062977070777794724) (lf 3375461)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 202317387923504) (lf 116558836432926))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 837768498751226002) (lf 135804250415255) (lf 3252619)) (node (lf 118208171532435) (lf 4362592303) (lf 123710025162959) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 9076870068535266164902) (lf 3441009)) (node (lf 3288703013) (lf 16040714439) (lf 1859763) (lf 1335363))) (node (node (node (lf 92368171745412) (lf 16913170516) (lf 92368171745412) (lf 92368171745412)) (lf 846776247694688404) (lf 1794139) (lf 3473689)) (node (lf 120409073901723) (lf 175926223028284) (lf 123709890961617) (lf 3162443)) (node (lf 56627600613383) (lf 1477224662940811272) (lf 1958123) (lf 3539321)) (node (lf 1433647) (lf 6510223377) (lf 141303956185305) (lf 16643981347)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 1531274456545771588) (lf 139105067180221)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819341499) (lf 6241820749) (lf 3424553)) (node (lf 8191210140627843104918) (lf 1597507) (lf 1603336999258325028) (lf 3277151)) (node (lf 101716705222823) (lf 6241755205) (lf 7449927727) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 12885778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751733905) (lf 990909030104334484) (lf 1720442135247568958)) (node (lf 434197) (lf 4094074925) (lf 6510338127) (lf 3391797)) (node (lf 1368227) (lf 55531042086981) (lf 1612349146651181126) (lf 3539301)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 811091) (lf 126454441230366))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 1387141674136125460) (lf 9076798002144061571222) (lf 3416479)) (node (lf 18790645768) (lf 4362592287) (lf 122609976598687) (lf 3522881)) (node (lf 125906229469349) (lf 98531217821735768159698950) (lf 136904835915945) (lf 3539313)) (node (lf 7315234853) (lf 16040714383) (lf 16712130775) (lf 14362001443))) (node (node (node (lf 9961593105864873598982) (lf 14362173526) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 20804255794) (lf 14967087323) (lf 3391773)) (node (lf 119859250946194) (lf 106115691421881) (lf 8302034753247350751392) (lf 3342667)) (node (lf 96218610196615) (lf 180325276221448) (lf 7315693645) (lf 3359103)) (node (lf 4228243495) (lf 114912791199888) (lf 1153058410315186392) (lf 98967321215016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 6107619411) (lf 2056315)) (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 136902151184565) (lf 14967070875) (lf 3522847)) (node (lf 6241624085) (lf 106115557171361) (lf 1859683) (lf 3424597)) (node (lf 1384489) (lf 1925325) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 4362477613) (lf 121510599237843) (lf 1153060609606910140)) (node (node (lf 12013707411) (lf 2064491) (lf 12013707411) (lf 12013707411)) (lf 12819325083) (lf 139103322218709) (lf 3195179)) (node (lf 123705863954577) (lf 1614019) (lf 130307766132901) (lf 3473761)) (node (lf 128105521160357) (lf 14832771277) (lf 7449976881) (lf 10603487262))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 188022797295698) (lf 141304157634784)) (node (lf 5704687637) (lf 139101174472885) (lf 6376054863) (lf 3408183)) (node (lf 55528357437477) (lf 125908377182341) (lf 131407277777095) (lf 3506535)) (node (lf 1433763) (lf 7449731087) (lf 2023651) (lf 11274616867))) (node (node (node (lf 2751537157) (lf 117661971955796) (lf 2751537157) (lf 2751537157)) (lf 103916265447589) (lf 136903762043093) (lf 3383707)) (node (lf 18790645768) (lf 516127) (lf 193520556818524) (lf 3342663)) (node (lf 8412526040113757855906) (lf 963883583311200390) (lf 136355080077480) (lf 3252619)) (node (lf 15906250925) (lf 6510223439) (lf 3080313) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 14295916691) (lf 16980598971)) (node (node (lf 927837190414786694) (lf 16913268832) (lf 927837190414786694) (lf 927837190414786694)) (lf 136352328261812) (lf 1810525) (lf 3326245)) (node (lf 1288081174635470874) (lf 141300197630113) (lf 8634112179769926238370) (lf 3359063)) (node (lf 26940786647049) (lf 1794243) (lf 1957999) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 91880723694654925561987088) (lf 121510599237829) (lf 8255299679)) (node (lf 14161240211) (lf 1548349) (lf 1135030266232520908) (lf 3326251)) (node (lf 123158188531856) (lf 1613893) (lf 1062977070778040484) (lf 3195235)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 202317522370608) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 119311441748167) (lf 3187075)) (node (lf 98966046916740) (lf 1135012671898730668) (lf 105784551419033653416149022) (lf 3522871)) (node (lf 55528894341157) (lf 5839118407) (lf 9076870068535266394278) (lf 3285391)) (node (lf 1925307) (lf 16040730831) (lf 2056403) (lf 12885426211))) (node (node (node (lf 335881) (lf 14227955796) (lf 335881) (lf 335881)) (lf 846777897163571364) (lf 136354006221012) (lf 3375385)) (node (lf 10404369013426501148690) (lf 1581121) (lf 123710025212121) (lf 3457353)) (node (lf 56628003282983) (lf 5436399625) (lf 876643) (lf 3449251)) (node (lf 15906349229) (lf 794705) (lf 141303956299961) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 1744981) (lf 141304224768221)) (node (node (lf 7674566190327676371080) (lf 136354743648356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228358203) (lf 53332555767885) (lf 3326247)) (node (lf 122608365609119) (lf 9445602264933595480224) (lf 1603340847750594628) (lf 3490135)) (node (lf 1333091880732491784) (lf 5436448837) (lf 909391) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 106114751766697) (lf 990910679573217476) (lf 210014909087806)) (node (lf 5704425491) (lf 35738221977645) (lf 53332690001999) (lf 3211569)) (node (lf 417827) (lf 6778691653) (lf 1892455) (lf 3391845)) (node (lf 8560118009301034107016) (lf 1695823) (lf 1007715) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 118211661586583) (lf 3293443)) (node (lf 118208171532423) (lf 4362592287) (lf 123710025162911) (lf 3440961)) (node (lf 99517413531813) (lf 6912794631) (lf 9076870067985174806694) (lf 3457393)) (node (lf 4094042157) (lf 13893165199) (lf 1728691) (lf 1597603))) (node (node (node (lf 112709673787525) (lf 123159664394326) (lf 112709673787525) (lf 112709673787525)) (lf 846777897163456660) (lf 6376104027) (lf 3490073)) (node (lf 102265185853586) (lf 1441187619047702576) (lf 123709890961569) (lf 3195211)) (node (lf 6912598055) (lf 1477224662940811272) (lf 1925347) (lf 3187075)) (node (lf 3288719399) (lf 123709085573265) (lf 141303956185273) (lf 16644333688)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 1531274456545771540) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107379) (lf 123709890978005) (lf 3457321)) (node (lf 8191210140627843104910) (lf 565315) (lf 1603340847750348836) (lf 3318163)) (node (lf 128104984289447) (lf 7315497029) (lf 131407143362735) (lf 125353990062096))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 864788446912544936) (lf 990910679573102740) (lf 141304224751841)) (node (lf 696341) (lf 106115557187765) (lf 6510338079) (lf 3473717)) (node (lf 1466531) (lf 55531042021381) (lf 1612349146651181094) (lf 3359079)) (node (lf 1433773) (lf 6375989319) (lf 811059) (lf 10604077086))) (node (node (node (lf 2751537159) (lf 16643981379) (lf 2751537159) (lf 2751537159)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 3449251)) (node (lf 18790645768) (lf 4228341791) (lf 1008928926708908190) (lf 3547567)) (node (lf 125905424130181) (lf 127008023109831) (lf 136904835899561) (lf 3359091)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 16577781975) (lf 14362632278))) (node (node (node (lf 87420906365063) (lf 15772336214) (lf 87420906365063) (lf 87420906365063)) (lf 20804157478) (lf 16846135515) (lf 3522845)) (node (lf 981886983952621714) (lf 106115691421873) (lf 9445746397716005191840) (lf 3490125)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 7315693613) (lf 3383707)) (node (lf 3154436111) (lf 1728595) (lf 1153058410315186360) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c92456c2d705e9 0x111a457c6730ede 0x16e431c48b18802 0x22d63bd87369167) (w 0x16d428f88b78ea6 0x199c387844a9173 0x22f607288bb8cde 0x97225dc4bb0895)) (q (w 0x230612288bf818a 0x1ba4461c77f0e1d 0x15042df827e918b 0x198433187450d9a) (w 0x5cc22587150e2e 0x1dfc36248c786a6 0x9f4465c66f1193 0x314466c24501c2))) (q (q (w 0x17c0318006919f 0xb940b6827a91a3 0x1a243548155037a 0x1934329864f0caa) (w 0x17542a748d3800e 0x164431b48d58b96 0x236605280f691af 0x19ba46dc2a101fd)) (q (w 0x16ec13e48dd9186 0x1b34470c63911bf 0x1c5c32f86630f06 0x170422348e38e26) (w 0x18942e7843891cb 0x23a6122827c91cf 0x1df2475c401083d 0x238c22348ed8efe)))) (q (q (q (w 0x116c2e4846091df 0x118605f80dc88b7 0xae4478c0bd04b9 0x199c3be863a91e7) (w 0x190431f883691eb 0x223c322884291ef 0x171431248f991ee 0x210c09487c491f7)) (q (w 0xbb40e848fd911e 0x142429e48ff85d6 0x19f63bd867c9203 0x179c3be877f0ed1) (w 0xbc447a86d29207 0x197c3b685e8920b 0x1c0a484c725120f 0x2102485c70f0efe))) (q (q (w 0x243644687c30252 0x1bda487c77b0da9 0x1dfc39049118ef2 0x13ac48ac77d1227) (w 0x199c3af85c2922f 0x246639084ea8ebf 0x246e3a287590e29 0x1c1248ec5bd0a39)) (q (w 0x2486391891f8ef6 0x1ffc420855f1071 0x244e489870e9247 0x1ca247ac8f50e41) (w 0x249636d87298e56 0x13a2493c90f0d79 0x24ae3c389298e52 0x97a383c76f0e0d))))) (q (q (q (q (w 0x24b638586630d82 0x18d2497c4d708b9 0x24ce22289318b72 0x1c1432e872309d9) (w 0x24de48b8638926b 0x24e632e876b0bd1 0x18e249dc4210e0a 0x1dfc369493d85b2)) (q (w 0x241e48386d6927f 0x1b4c17c494185f2 0x25163be86671287 0x9ec4a3c8c90da5) (w 0x55c0e8494985f2 0x13a625c84e89297 0x7424a6c5cb04e1 0x24e435e494f846e))) (q (q (w 0x2546122825f1273 0x7fe10181ff04f5 0x241c4a9c2d905f1 0x255e362827a92ab) (w 0x18aa4acc24504bd 0x1d424adc48f0af6 0x257e39f895d8efe 0x2586249849b06fd)) (q (w 0x13aa4b1c5d10c4d 0x1c7c37d49099212 0x25960de837f0d5a 0x9c24b3c5dd0c01) (w 0x6a4b4c0cb04a2 0xf1c499496b8196 0xb1c31443c38786 0x123c1578628878f)))) (q (q (q (w 0x6f432d86ae9267 0x1daa4b6c6fd0d5f 0x11124b7c6bd0ef6 0x16fc28e49719166) (w 0x25d630781d092e7 0x13aa4bbc231046e 0x164431d49798972 0x25f636b895292f7)) (q (w 0x1af24bfc1e103a1 0x218400d49818ef6 0x1cac36048618fee 0x24b421049838e16) (w 0x1c224c2c245125b 0x10844c3c7390eb2 0x24fc3be49898a3a 0x25164a2863a927f))) (q (q (w 0x1c2a4c5c9350849 0xa242ff470b8e56 0x263e2bd862c931b 0x1b5c4c8c76f0ed9) (w 0x265648f876a9327 0x1cfa4cbc1e703a1 0x182431c49998efe 0x26762dd86389337)) (q (w 0x10824cfc60d0919 0x1ab40de49a18b82 0x25764ae877c8d5b 0x18ea4d1c1810369) (w 0x1cfc29e49a58b1e 0x269e28485910cce 0x1df44d4c8b3088d 0x1b1a4d5c6670e1e)))))) (q (q (q (q (q (w 0x1ecc00d49ad8cba 0x72412a47b38f52 0x4f41458287030a 0x251e4a382f4935f) (w 0xbd24b5c0cd12d5 0x190441a49b185b2 0x184a4d9c2b91106 0x26d60e581c9090a)) (q (w 0x26de33386c50501 0xb6417c89b98da6 0x26f616c827a9377 0x1aec4dfc6670d8a) (w 0x270e36982f49383 0x271616c894704f5 0x1a6a4e3c2b9048a 0x272e35e89c98ef6))) (q (q (w 0x273634e876f0dad 0x10e24e7c3ad0b19 0x1b4a4e8c5d90c2e 0x17624e9c953137e) (w 0x12e422246118c22 0x275e333870f13ab 0x9824ecc5c104b9 0x276e32e81430d7a)) (q (w 0x25c24eec32f06e5 0x197c33187830e2e 0x12e413d86c90d9a 0x1dbc38949df85b2) (w 0x11144f0c7830e27 0x16ec2e0893d13c7 0xbe24efc4b913be 0x1dbc37649e585ba)))) (q (q (q (w 0xdec4f4c72513cf 0x1dbc36449eb89d6 0x9ec4f6c7830d93 0x1d9c32949ef8c72) (w 0x27ce00386a913e3 0x14b429881eb0b19 0x79c0f581b693eb 0x10cc13b49f78b1a)) (q (w 0x57429785310c42 0x27ee16581d093f3 0x1d5434ec76f0d39 0x27fe247843c93fb) (w 0x1be24fdc2c313f5 0x27c61bf800713e2 0x1c0a4a5c94b04e5 0x1dec37549d793ae))) (q (q (w 0x199c4ab4a018e0a 0x126427649578dd2 0x281612781d09407 0x1762503c5850a5d) (w 0x282e1298a098c1e 0xd140ac801b03a2 0x28362c2852d0a5e 0x9ea507c5bf04f5)) (q (w 0x52c28e4a11848a 0x285648a86389427 0x24de16e84bf126d 0x196250bc8c90dd1) (w 0x79c4e746598cb6 0x57429781b70a62 0xa2c324465b8512 0x16f428b49cf93ee))))) (q (q (q (q (w 0x176424586129433 0x114c22b8603135e 0x16408f81210152 0x1c5e39587169437) (w 0x98c1464a1d8d9a 0x288605480da943f 0x1c3c333872109cd 0xb645084445888a)) (q (w 0x289630685d89447 0x289e24c80c7083d 0xbd2514c3ef09d5 0x28ae2738925924a) (w 0x139a516c3371071 0x249c17a4a2f9242 0xfbc276492784ba 0x28ce23385fc9463))) (q (q (w 0x61251ac22905f1 0x27aa51bc207033a 0x28e61a683ef00de 0x112c51dca1d04fd) (w 0x28fe25c8a3d848a 0x19943794a41869a 0x291625c8a389487 0x1ffa520ca410ffa)) (q (w 0x5ac1a689df1472 0x1cac3784a398972 0x6541bd86a1148f 0x205a524c22907de) (w 0x28f625c89df147a 0x39c33cc6650cf1 0x2936037837a9497 0x17fa527c3f509d5)))) (q (q (q (w 0xcdc2124a518bb6 0x295619b841c94a7 0x1a52bc0bf14a5 0x230252cc6550ca6) (w 0x19c40734a5b855e 0x10044eb841e94bb 0x64c4e4870493af 0x272641c8337084a)) (q (w 0x297e1078207062d 0x20e4524c06f1491 0x12e42224a619016 0x28d616c8a34888b) (w 0x298e25c84bf0f6d 0xde2308c4110c21 0xcdc4114a6580de 0x29a6197853114cf))) (q (q (w 0x1c9432f86ed06e5 0x1a8a536c4ed14d7 0x199436746a38cca 0x255e16c895694df) (w 0x742538c2510035 0x1c942764a7382fe 0xdec53ac6ed0cbe 0xdea53bc06f07de)) (q (w 0x29ee0378a7987de 0x9fa4acc0c512b1 0x19943614a7d8b82 0x1b0e38689590ccb) (w 0xd224f9c9f30379 0x14bc2988031075a 0x14c253fc15d0cb6 0xfbc1b94a81865e))))))) (q (q (q (q (q (q (w 0x1aa635481bc9507 0x23a37cc6f906fd 0xafc0e84a85824a 0x9c40ad8a70950f) (w 0xa8c4a54a7184ee 0x1d5a151c5790ba2 0x252e39387578eb2 0x29b61f7833714d9)) (q (w 0x3144c54a899016 0x2a2e44c882d066e 0x273a546c33706e5 0x14c41d683490062) (w 0x104c50549cf8a5e 0x57c0ac801b03a2 0x2a3e24c898a9417 0x19c2548c9af0bb1))) (q (q (w 0x592549c6bd0ef6 0xeac316826703d2 0x2a56296803b0692 0x1baa50fc199143d) (w 0x299454bc51f116a 0x2a6e2c28a949533 0x1e3c11683f51171 0xbc19b80991492)) (q (w 0x5a45308211040e 0x16241da83a903a2 0x50c0b5813d0af6 0xbe307857905de) (w 0xd342478a6d14c1 0x99c0f481669173 0xbc45c862d153b 0x18342bc83931536)))) (q (q (q (w 0xca41778a1f0bb2 0x105c0b5813d069a 0x2722017c5ff0332 0x22e63ff80bf00de) (w 0xa1c0b381bf0309 0x22e44e4c199027a 0x2a5454e862d091e 0x50c20b816b027a)) (q (w 0x2a643ff48b98332 0x50c4e48839145a 0x2c4d749c98332 0x17641318a1f02ca) (w 0x27242c283930c1a 0x22e42b9857b03d6 0x4f41a68329005e 0x113c2ff819900b2))) (q (q (w 0x152c2a485db0bfa 0x1a8c0c9402f86be 0x1ffc0378a790de6 0x1c144d0825e9173) (w 0x26be32e86bd8d7a 0xe941d780750131 0x292445c49c98076 0x29b254ac34d0286)) (q (w 0x14b45308a998932 0x26ec116878f1392 0x6141088207152a 0x17642bc860d0726) (w 0x16409e85db0652 0x287c1af854b0a92 0xbc32081991172 0x26ee1a6816b0286))))) (q (q (q (q (w 0x1dec38280bf083d 0x2a2411481910d36 0x2a74315848f069a 0x104c00d803b0a5a) (w 0xca44dd83ff0b9e 0x152c2a48059027a 0xbc32081991172 0x26ee1a6816b0286)) (q (w 0x2a3254ac8b50d35 0x29841f78337152e 0x176420883930b0a 0x26ec2b9857b0c2a) (w 0xd341948199143e 0xd7c2a5816b0bb6 0x26ee01786410286 0x9c2097c9c9025d))) (q (q (w 0x14b40b48167006e 0xe4c3d58121025e 0x185430c860d126e 0x190427185d90c0e) (w 0x1c84501412f9022 0x90c13d86c50cce 0x83c10382d9025e 0x4f40c281bf0422)) (q (w 0x26bc375412f82d6 0x4ba0b3ca8d018a 0x5ac1a688b91492 0xfbc22886410286) (w 0x176c3018453089e 0x152c1af802f1376 0x4be19480590a92 0x74245cc1e904e1)))) (q (q (q (w 0x24de0ab82511412 0x31450889ad0d79 0x14742df89bc8d7b 0x199c32e86c50e6e) (w 0x1cde54686e90dd6 0x1cdc41182d90d79 0x9144e089588d7b 0x1af60b586bd14ce)) (q (w 0x205c51681671071 0x14b20b3c3ef0d7a 0x282c1c385730692 0x24dc2bc85d88d7b) (w 0x6c35e816704a2 0x4f42ed834d0652 0x105c2a5854900b2 0x59a35ec17f0286))) (q (q (w 0x4bc35e815b02be 0x19044dd8603089e 0x176c1a68143005e 0x31412f402f8a92) (w 0x59e17388ce825f 0x1af6320828b0bfd 0x1cde13786190bb1 0x26b60b582af1389)) (q (w 0x1e4a4d7c16b13a5 0x20fc03581d10472 0x1740db821b135e 0x2a0441c49bb827a) (w 0xfbc54683751383 0x86c01681b69393 0x27244d689af14e2 0x39c33a86610dde)))))) (q (q (q (q (q (w 0x4f41a683291376 0x29b441c49af80b2 0x29c401c84990a62 0xca441f81d10596) (w 0x2c453849bb869a 0xca44dd89ad135e 0x93c00d8059027a 0xca439b824304a2)) (q (w 0x1bba4d6c059027a 0x26ee33a89af8eb2 0x4724e4c0e71392 0xaa415281230126) (w 0x8e40e8860f0bb2 0x17403581b70f26 0x59c06287af1392 0x280a049c83f102e))) (q (q (w 0x19cc32f872507de 0x282e05f8a0981ce 0x255a50fc0ad04a9 0x1e441f78a8d048a) (w 0x17450549578f3e 0x252211cc239036e 0x1cc0db82d90436 0x176412182530036)) (q (w 0xca411c81d10c1e 0x152c2a4816b027a 0x74211cc05902fe 0x161c24685d90552) (w 0x14bc1c9861f0c2a 0x8e44ab4a0d941a 0x164049816b141a 0x152c0bf89ad0652)))) (q (q (q (w 0x8e61a6813d0a92 0x5ac11c89c71051 0x152c0bf89ad0126 0x8e61a6813d0a92) (w 0x255e414824513a5 0x208c32f86ed1519 0x274c17c82450dae 0x26ec0734a6185b2)) (q (w 0x255c5068a609503 0x24c11c822d07ea 0x1144229844f135a 0x4f41a683290c06) (w 0xd7c2a5805902d6 0x176c2a486bd02fe 0xfbc5218a8c8127 0x233c14088230d9e))) (q (q (w 0x15cc506423985b2 0x285c13f49578a5e 0xfbc1228a8d135b 0x255c11c88171072) (w 0x262a11cc34d0652 0x34c24c803d065e 0x2724035879300ee 0x205c1f78393018a)) (q (w 0x6c20b834d107e 0x255e1948059027a 0xf2506c2d9119d 0x4f400d841701a6) (w 0x208a01ec32900b2 0x1dc01e83451532 0x16409e801b069a 0x281c530403d8652))))) (q (q (q (q (w 0xfbc01e8791045a 0xd3450688290726 0xf64ab832902d6 0xf203bca010841) (w 0x4f411c84130822 0x152c2a4805902d6 0x139201ec17f06be 0x208a069c4b10932)) (q (w 0x1bb454688391446 0x1c94333865f0d8a 0x34e1f780d30e42 0x26f411cc5bb1279) (w 0x197e33386c50efa 0x34a49ec4eb0e42 0x1eba069c16b069a 0x24f440b895782ce))) (q (q (w 0x15cc1c984db07de 0x12c4069852f140e 0x24c0d08289007a 0xd7c2a5816b0652) (w 0x176c2a486bd005e 0x271c5348a8e807b 0x262a049c3ef017e 0xfbc24c8a6d1382)) (q (w 0xf44c680bf0126 0x5ac2ed834d0d7a 0xf6017854b0a92 0xcbc32e87050849) (w 0x2a2427685310e46 0xfbc5248499017e 0x1bc05f89c88127 0xbe2049c0930ffe)))) (q (q (q (w 0x5ac04940d38dae 0xbc2a58549069a 0x19d4230402f807a 0x1bc53c86ef0cc2) (w 0x1ac3c740938ffa 0x494504866180de 0x59c3d546ef8242 0x1bc5408a789383)) (q (w 0x31437789c11393 0x614108820f0126 0x17fc2288453050e 0xd3401786410bfa) (w 0x152402c813d0bb6 0x194c468402f807a 0x161c297403d8caa 0x14c419784208127))) (q (q (w 0x195624c84e68ca7 0x392377c8cb01cd 0x19c2468c2811196 0x39c21089c1923e) (w 0x285e24b841c9413 0x1936327864d000d 0x286a327c4990849 0x2a6444c4a1b824a)) (q (w 0x105c1a6832914fe 0x12645454a439152 0x2a140914a6187de 0x74447f80f1023a) (w 0x273c0af81590036 0xca40b387c514c2 0x152402c813d09c6 0x22a41af84170a96)))))))) (q (q (q (q (q (q (q (w 0x152c521882d02fe 0x180c22984510bfe 0xa02229c5490bb6 0x286c3e289cf85ce) (w 0x1a840ca822b0f4a 0x1bc433386630d8a 0x724108820f0dd2 0x20540c2806f14f2)) (q (w 0xd34301845108a6 0x1640b5813d0bb6 0x846454854b0a92 0x114e33386c504fd) (w 0x1bc53c82451359 0xa1c40a882d0cc7 0x5ac1a682110516 0xa24467882c8423))) (q (q (w 0x292416c85ff102a 0xd3410888430c92 0x15240b584e30bb6 0x1bc06280e68423) (w 0xbe01782108d43 0x84632e8705083d 0x2fc07049ad8ce2 0x12641a689d69437)) (q (w 0x275e0178883017e 0x19d434fc7590d3d 0x298646e84489487 0x29b62008a6981c2) (w 0x112253cc40113a9 0x27040704a7f9476 0xc42544c41f150b 0x1c8432a4a8b824a)))) (q (q (q (w 0x12e44ea870f0cce 0xbc1a688350802 0x19ca4ebc9d70c82 0x2a3e36b86738ede) (w 0x2a6e17c8a9781c2 0x13b254ec0b101c1 0x1b5439182f90b52 0x107c31b87050cba)) (q (w 0x5ac16c89bd0b76 0x1b1405f849913ae 0x17044de465d8efa 0x1b144eb816b0cba) (w 0x10941b884ec8cbb 0x19bc381872101ce 0x126405f865d0cce 0x275e09e8a368cbb))) (q (q (w 0x17f2382c90f0e09 0x15242ed865d08da 0xbe2718417005e 0x20cc2338a391069) (w 0x243e19483668cbb 0xd7c51bca49100d 0x29244024a9f869a 0x2a7c4878a331543)) (q (w 0xbc02c816b069a 0x197451c85490bb6 0x176c2fe802f02fe 0x2f40734aa38a92) (w 0x2a9e3908a28954b 0x39c554ca9304bd 0x2ab603280e69557 0x164557c13d0309))))) (q (q (q (q (w 0x28f2559caa31563 0x5ac5598289069a 0x28f62a485db0bfe 0x20cc559c9c71039) (w 0x17fc144802f02d6 0x207a55ac5490bb6 0x2ad42338835138e 0xa242fe8a3d02d6)) (q (w 0x6142a485db0bfe 0x28f602c813d1546 0x2a8e4038663103d 0x2a8a55ac24504fd) (w 0x17f41a684671482 0x2014331881c9483 0x28f435e82871482 0x5ac2ed834d0bfe))) (q (q (w 0x271a35ec02f0a92 0x1af4320883302d6 0x2a8251ec02f103a 0x5ac1a68a3d0512) (w 0xbc35e86411066 0x2584159896c947b 0xbd427682270442 0x1f64369872105f2)) (q (w 0x6a4b0c86f108a 0x90c39b893702b6 0x258433386c5137a 0x201449e817f097a) (w 0x219c2278a4907de 0xd3419489df05b2 0x152c02c816b027a 0x1af4320883310e2)))) (q (q (q (w 0x176c51e8603005e 0x5ac4198ab30a92 0x199e35e8641005e 0x207c12289b31389) (w 0x1b1625c816b106a 0x1cde12a81cf0725 0x10e41d580ab0946 0x176249bc43b13a2)) (q (w 0x185c25584a30e6e 0x28c00d8039086e 0x119c205845d126e 0x4f42ed832906be) (w 0x1904362854b00b2 0x28dc41a46c58962 0xfbc53584ea8e6f 0x20fc4ef887e926f))) (q (q (w 0x25b62d484ea92c3 0x5ac36283ef1279 0x13ac22987209367 0x26cc40b824507de) (w 0x199c32086c502d6 0x27ec53846c58d7a 0x26ce09e817f0512 0x10e41d584a30725)) (q (w 0xd9c233840b0876 0x291439b49c58652 0x5ac1a689c506be 0x4f402c896b0c82) (w 0x1af433386c50652 0x292441f49d1830e 0x19040b5834d13a2 0x12e449e49d18d7a)))))) (q (q (q (q (q (w 0x27141f7835f0e6e 0x5ac1a687ff1022 0xca409e805912d6 0x180c23389608e6f) (w 0x274439b82891366 0x190433386c512d6 0x176c1a683290d7a 0x152402c816b027a)) (q (w 0x10f4018801a8ccf 0x9cc0db85d704a2 0x25ac538815703c6 0x56c207801a83c7) (w 0x28144b582730bb2 0xe2c1c684af03c6 0xa8c23383670702 0x5fc1448a710c06))) (q (q (w 0x25ac2a585490bb6 0x78e194813d00b2 0x2052151ca7d0891 0x152e271866703c6) (w 0x220a35ec3470a61 0x152e333854b148a 0x119c3018287059d 0x199c2a485db0a96)) (q (w 0x1922167c1c9037e 0x28cc2338603050e 0x199c2a484e30bb6 0x197451c8a9e8a97) (w 0xca41b3802f02d6 0xec00d465d80b2 0x10fc2eb840f04ea 0x16432e896b0872)))) (q (q (q (w 0x199c0f18329027a 0x12bc2a582cf09c6 0xe2c1c084e30cce 0x164194854b06ce) (w 0xec257843c8cbb 0x9dc2eb82510036 0xe2c32e828704e2 0xb3c2a583670702)) (q (w 0xca409e805912d6 0x392167c4e30cce 0x3921b3c2fb151e 0x1976337854b80de) (w 0x138c0f182cf0309 0x6163338059027a 0xbc0c2866710e9 0x78e0a58192830b))) (q (q (w 0xbe333802f10e9 0x210c14586631029 0x5ac4e3816b069a 0x15242ed84670c06) (w 0x220a017c02f0cce 0x5ac333802f147e 0x244c275402f869a 0x26ec07242cf8896)) (q (w 0x198e03780e68a93 0x12e440346c5817a 0x47c51081208e6f 0x24f6525872c9227) (w 0x614333802f1059 0x6163bf8698805f 0x199e15582a90bb1 0x24461bf89110e35))))) (q (q (q (q (w 0x25861418a1d0891 0x2a1a4b5c66701f9 0x232c07049b3858a 0x27161d6852e9377) (w 0x2fc53649c78a62 0x27f64fe819493a3 0xbea502c6a30321 0x1dfc39a4a1d952e)) (q (w 0x97c2df85189443 0x28e62338602946f 0x65451eca4301cd 0xd7c2364a3f80de) (w 0x291603781949483 0x29261a984cb0895 0x1124535c5bd0a79 0xc5411a89b294e3))) (q (q (w 0x172421b4a7d8632 0x2a1e23584a70c02 0x2a5e313852704dd 0x181430085c50b96) (w 0x259e2348966953f 0x189c2e881e104dd 0x237406f41e183ce 0x2a8e1f9837a9543)) (q (w 0x18d2559c0b101bd 0x3b44b24ab78b22 0x28843be40eb81d6 0x1df64e080de81db) (w 0x18f255cc76f0f05 0x180255dc8b113c2 0x14342a94abd88d6 0x282255fc5db0ab2)))) (q (q (q (w 0x19144b34a09817e 0x2b0e26a84589583 0x2b1620884d108b1 0x1082563c41308bd) (w 0x107a564c337123a 0x26ca565c8b11216 0x1d1a566c2c71152 0xcbc2994acf8e56)) (q (w 0x2b4e516842095a3 0x150c56ac91b0891 0x2b3e56786f095af 0x70c127816904dd) (w 0x2b6e540837a95b3 0x259256ec3d50b45 0xde256fc59b0b3a 0x1dbc3aa4ae1918a))) (q (q (w 0x242e485844895c7 0x2b96200835311d6 0x18f4573c5bb0505 0x1dbc3ac87830d96) (w 0x16ba31ec7430e8a 0x164429e4ae9916e 0x2bb62c885ae95d7 0x14f2577c12b0a01)) (q (w 0x1b3c1414af18b6e 0x1e2429f86df0b7e 0x1cac39d42838c7a 0x1b3e4c385168c7b) (w 0x1d1255ccab90e85 0x299c21047458eb2 0x135c2814af38802 0x6160c2873e95eb))))))) (q (q (q (q (q (q (w 0x147a39fc34d0aad 0x260c2114af786e2 0x1ce63ac873895f3 0x2bee2ed85590c05) (w 0x16d4376cae30dd9 0x2bf603683f306fa 0x26cc47f82070631 0x8ec47f4207858a)) (q (w 0x86257fc3150636 0x81c47f82350102 0x81e57f82c51366 0x1da2162c5d104e1) (w 0x178c2258b019186 0x2c042234b0386a6 0x27844584b058bc6 0x2c1e197851c93c3))) (q (q (w 0x107a584c58f0a99 0x21b24cac5e3132a 0x164429f4b0b8b22 0x1474510870e961b) (w 0x14241a983370892 0x25fe104897e8e1f 0x25fa510c04f0aa5 0xc6c1388277049e)) (q (w 0x2c3e043812092ff 0x1bc439587730bc5 0x2c0658085e28de3 0xdf2588c5d504dd) (w 0x17541394b1387e6 0x2c5e2ef8556962b 0x1e258cc3a90a09 0x19640034b1b876a)))) (q (q (q (w 0x2c760b9889e8cb3 0x2c7e15782d10629 0xdea482c5911209 0xfcc2c885b30dda) (w 0x2c8e284853e9643 0x9ca592c7690bc5 0x2b8c3b648b99172 0x2b8e03b83788edb)) (q (w 0x241626582dd1209 0x150236ec6df0db9 0x189a593c3530a12 0x181c3154b298c0e) (w 0x2b5a596c57b1657 0x1e9256bc59106a6 0x8ac3cc4b2f8456 0x19dc31e851c9663))) (q (q (w 0x18f650480df0b7a 0x282609488ff0631 0x2cce008800901a1 0x1d0a59acab90c75) (w 0x129c21c47438ede 0xb2416081d08edf 0x2b2e2008aca966f 0x1892343c6df0d0d)) (q (w 0x17342994b398a4a 0x189a59ec6251677 0x9c44bf85d10ae6 0x22624bfc2c7062a) (w 0x4fc12a4b3f866e 0x184e2bc861284ab 0xda22d0c5750b41 0xcb428743698652))))) (q (q (q (q (w 0x105619584148a1f 0xd2a1a4c3270691 0x15d42d1434b864e 0x162e2b9858a8b47) (w 0x5a22c6c5730b19 0x4ec0b241698276 0x28ce2ee8a3282cb 0x28e250fc2a9143d)) (q (w 0x15d456e4a398bba 0x160e2b5858295bb 0xd020bdc13502f5 0xc841ae4341863e) (w 0x54e099815286bb 0x552285c56f0a15 0x18fc54341558266 0x78616581e0950f))) (q (q (w 0x2b624fbc57313ed 0x49457f4ad9839a 0xf0e26383c295ff 0x2b7a57ec22b15f9) (w 0x4941034adf8ada 0x18f605f863c840f 0x1a469c13311a5 0x194400346578cae)) (q (w 0x194635281bc800f 0x6f2352c6a70379 0x1ac410241bd8d56 0x81635982048d4f) (w 0xdfa355c6f506fd 0x1bec1bf46b18dee 0xdfe37e837e8d67 0xf221d1c6ff0745)))) (q (q (q (w 0x1ccc28543c98e02 0x1bde397850a8deb 0x170a285c7310a15 0x1d942e146fb8ec2) (w 0x170e3b185c28dfb 0xf22340c77f0d01 0x1dec37d43c98efe 0x19ae3ac866a8df7)) (q (w 0x19da353c7590d4d 0x1cac34246778e56 0xe8e39583a28d0b 0x19b233fc6df0cfd) (w 0x1ddc328466d8dbe 0x1aae3bb86aa8ca3 0x1a92003c779000d 0x1de435846a58ef2))) (q (q (w 0x1b7e3bc86f68d63 0x1a4a345c7670d15 0x1d9c37246938ece 0x6f63a781bc8dcb) (w 0x195a33dc71f0cf5 0x1c7c35946578e3e 0x1a3e368868e8d67 0x6a34bc6d10d2d)) (q (w 0xcac00d43898712 0xc9e193801a8657 0x6a368c85d0035 0xca400d431d863a) (w 0xcb6196801a8653 0x6a1c1c3830035 0x200c00d438f871e 0x1bfe429801a8def)))))) (q (q (q (q (q (w 0x6a380c8470035 0x219400d471f9062 0x1cbe425801a8e57 0x6a398c8570035) (w 0x206c00d4733909e 0x6e3cb801a8e9f 0xe4a00cc0190725 0x3c1c947598fae)) (q (w 0x5600a8392801f 0x143a1c9c7f30eb1 0x4fc50f450f8282 0x1b463f886d08eb3) (w 0xcb218ec7d50639 0x4e437a432d8282 0x142e09c850a8deb 0x1bda36fc1390dbd))) (q (q (w 0x1f9c37f46f78f92 0x1c063ed87008dff 0x1caa38fc7d10e3d 0x1f7c397472b8ff6) (w 0x1cc63f587308e5f 0x1d3a399c7e30e65 0x1e3400d474f8f9a 0x196e2af865a8037)) (q (w 0xbea3b0c14b146d 0x91c4f94763920e 0x9740a487658492 0x64430476784c2) (w 0x1dde452800f002a 0x1e243bcca6f04f9 0x162c0f786288ef7 0x10fc1d685cf0eff)))) (q (q (q (w 0x1e3625388e70872 0x9723cbc2e711d1 0x9143ebc5e512de 0x57412882728fe7) (w 0x179c4c982f49007 0x20c61a988249037 0x112c204835514b1 0x130c3594847888e)) (q (w 0x164441244c38992 0x212e0ad82728993 0x22c23bfc77f0c49 0x1db42da484f91c6) (w 0x10f23b6c3f30bc6 0x163c31b4853865e 0x215e2e686070aae 0x29ea42ec24304f9))) (q (q (w 0xdc1374865869a 0x74456c824f120f 0xc6c18a81e10412 0x100c4f8496f92fe) (w 0xfbc1be497f880a 0x21d459f806f1327 0x126405f898a93e3 0x28de4e08424943f)) (q (w 0x126405f8ad981ce 0x29d653a837c9683 0x16f413b81430a39 0x2d0e212841d0162) (w 0x2d0a5a2c1eb0b15 0x2d125a1c91f116a 0x189c314826f0762 0x9725a3c5c50b96))))) (q (q (q (q (w 0x2d264c0891f1342 0x18b431481e712e9 0x1774233860092eb 0x5bc0ba89f29697) (w 0x1dd436e8a3493e7 0xb1c4b74b4d8bda 0xdc0f5816892df 0x18a42e8826f04e2)) (q (w 0x8d40e84b4f8c5a 0x5cc29f423b8476 0x152a5a8c5090b22 0x17b43ba8b538cf2) (w 0x266a5abc87316ab 0xfb41bf499b896a 0x182431a43e787ce 0x2d6e2be85ac96b3))) (q (q (w 0x18ea5aec5cf08bd 0x12d45ac4b5f8b52 0xdfa5acc5a907ce 0x12f425a863316b6) (w 0xb843578b5909d6 0x18dc30586ae96c3 0x16a64cd85a907ce 0x1ab45b1c24b04f9)) (q (w 0x13ac25e849b0d66 0x2d844cd85a909da 0x2c8a5b0c21f044a 0x256c2da4b6582e6) (w 0xb9c470495b89da 0x16cc31984ea96cf 0x2dae11482fa96d3 0x2db62b5856d0b5d)))) (q (q (q (w 0x2dbe09a81330321 0x1e8a5b8c6790eb9 0x2dce3fb88a50476 0x10825bac67901c9) (w 0xc8c18f8b77817e 0x1eec092879e96f3 0x1cb43ae8b688f3f 0x160a5becb7516f7)) (q (w 0x3823a5c6b30e96 0x17c32c4b7f816e 0x2dfc0728b8180c6 0x125c25e837e96ff) (w 0x2e0e1f384ed09d6 0x24542734b8596fe 0x2e1e24884b51336 0x51c0b68b630d5d))) (q (q (w 0x9f25b1c197032a 0x2e045b14b89849a 0x1a7c3b84b639712 0x139a2f6c5ed1703) (w 0x2e362488b8b896a 0x162a5c7c48f131d 0x22cc20f4b918762 0x1c8c390891f11da)) (q (w 0x170413e4b9389ce 0x247c464841f172b 0x2e5e07086710cde 0x2e0a5ccc60f0c51) (w 0x124c5c54b83971a 0x2e6e1d780789717 0x1aa25cec0b301c1 0x150201ecb75007a))))))))) (q (q (q (q (q (q (q (q (w 0x12fc31d4b9f82e6 0x33418e4ba185ce 0x1bc0cb4ba38196 0x29bc3518b62974b) (w 0x21942b3854c96c7 0xdfc2e68b630de6 0x61c5c5895b16d2 0x15f442f88a30fea)) (q (w 0x165c2c788970b6a 0x16cc2c8889f0bbe 0xf6170803c90cb 0xf44cd8b6306fd) (w 0x1c8433c88ed173a 0x16642cb88650e5a 0x16d42d9857f0afa 0x225c42f88a30fea))) (q (q (w 0xf45a9875c807b 0x33421c403d87de 0x137426d877690cb 0x2d5401e888092b7) (w 0x2d8e0598656807b 0x1c7a5b4c50915d5 0x2e7600780150032 0xdf40cb85150b69)) (q (w 0x291c5d3c06f07de 0x1a8c3b887571072 0x1dd436e82fb0ee6 0xf416382af0bd6) (w 0x1d5c5d388969753 0x1b5c36c869d13ce 0xb1c5d4884105f6 0x18d201ec03d055e)))) (q (q (q (w 0x2cb62cb85ad165a 0x2ea6037833706f9 0x16b25d5c17104fd 0xfb42764bad8af6) (w 0x106437d4baf8932 0x1f9413d851d0c62 0x4d409b81330272 0x1dac45a877514de)) (q (w 0x15ac2b685ac9763 0x13ac5d88b851767 0x1d5c3ba867909da 0x1dcc3948b8d0ee2) (w 0x14643f24bb18bd6 0x3925dac1330272 0x15bc4498519031e 0x2ec42d58bb5170a))) (q (q (w 0x22d43ba8679171a 0x17ac3b987290ed6 0x1dac48f8b79031f 0x2d5e5ab803d0bd6) (w 0x13b419780b113fd 0x1bc1f7837d01ce 0x16a417086ae93ff 0x102c4ff45a996b2)) (q (w 0x19e43b98a470e52 0x2d824ffc5eb0eea 0x1da4476877514de 0x1dc43ab87730e52) (w 0x21f442487dd0bd6 0x2d5c01e89ff10f2 0x2d6633c8a1a96af 0x2d4453d817106b9))))) (q (q (q (q (w 0x23244cc89af04f6 0x1bc072866f0cea 0x1b94356824b05c2 0x126c25e86f90d66) (w 0x228c3fa84ed09d6 0x392372cb8b10be 0x92c170827b031a 0x1e243578a6f0cf2)) (q (w 0x89410f85a907ce 0x89410f8b8b0dca 0x63642f88a30fea 0x6341f3cb530e59) (w 0x16a6476866e831b 0x23b447046e58c72 0x2386396872114de 0x2d5c01e818d112d))) (q (q (w 0x218c0c78874807b 0x12fc275418d807a 0x19e45bf8b82831f 0x2dbc43187730e52) (w 0x1d5c5b687750d46 0x63401e85eb0ee2 0x2d4c5d3886a96a7 0x1dcc52387750d46)) (q (w 0x17ac3b88757031a 0x63601e888313fe 0x21824ffc05d01b9 0x22aa5a9c0d501ae) (w 0x18da01ec03d031a 0x18ea0c6c1f903f6 0xdfa5abc1f903f6 0x15b431b4b6196fe)))) (q (q (q (w 0xa4c13b4b6d8ae2 0x7dc573818c96ff 0xc7c5324ae783f2 0x15bc28c4b838642) (w 0x15d410989fa970b 0x7dc1404b8d827a 0x4cc0c94bb183f2 0x30c0734bb7826a)) (q (w 0x1ce43b84bb980c6 0xefc1e2853c9777 0x2ef633c8774878b 0x9f25dfc5e901ca) (w 0x142428b4bc18b7e 0x2f164fd82749787 0x29625e3c3e30df1 0x18a25e4c6f90166))) (q (q (w 0xb1c5e5c2750ba2 0x15c42b68634979b 0x2f460378bb6979f 0x17aa5e9c60b0c71) (w 0x102c21e4bd5977a 0x2f6615782f497af 0x2e125edc57b0c49 0xec1934b858ad6)) (q (w 0x17e02f80e497bb 0x3c00c80150dfd 0x534031819697bf 0x2f860c5827e80c7) (w 0x3825f1c6dd12a5 0x3343954be58cee 0x2fa65ea80e097cf 0x2e040cb4beb8162)))))) (q (q (q (q (q (w 0x290c0cb4b818bd6 0x2fbe0a18bed81ce 0x2fc616387fb1599 0x2e725eec13b17b9) (w 0x50c28f4b9d907e 0x15ac2b7851697e7 0x2fde305863697eb 0x2fe621d83ab095d)) (q (w 0x17a45fdc7450ee1 0x3c00a872e97fb 0xdf25ffc87f0032 0x6524f4c4eb13d2) (w 0xbd24e6c2f9139a 0x2acc5eb4c018dba 0x27a4396832f0cf2 0x1b5c17a4ab389d6))) (q (q (w 0xe6c0844c038ce6 0xe6e33c84608213 0x2e4a602ca8f01cd 0x8e413e4b93817e) (w 0x1b4c11cc8c911da 0x15241be4c0785f2 0x2c762ab8b1c9813 0xde2605c1850329)) (q (w 0x5cc0c94c0d8676 0x304619b8b40981f 0x2d96140863316c9 0x273a609c125062d) (w 0xd2a60ac0e51196 0x305e21c843b0756 0x12ba60cc00b0196 0x183c31344af8716)))) (q (q (q (w 0x307652181929837 0x117422c805701b1 0x30861978378983f 0x10ec1d5800f0695) (w 0x29bc3a44c238872 0x1aca613c27b184b 0x1be2614c4bd096a 0x2b62615c4bd096a)) (q (w 0x12645c94c2d891e 0x30be48f84209727 0x4e45db8a950a39 0x26bc5324a958266) (w 0x64c4df8698976f 0x102c2338438937f 0x19d44d78a7a9863 0x119c22c834d01ca))) (q (q (w 0x392619c5dd0816 0x30d60ca8a439486 0x1a744f38757174d 0x2e9e4a986d70db2) (w 0x28c261bc22910d6 0x1ca4073837d0836 0x1b5c36d867313ce 0x8a461b895307de)) (q (w 0x302261bc03d1866 0x30dc4198a2d07de 0x30de01e806f1866 0x13ac61ccb750e59) (w 0x12c461ec3ef1877 0xfea61bc06f186e 0x2fc5cb4c3f8796 0x29f410a89b29883))))) (q (q (q (q (w 0x81e0928aff040e 0x9ba4d9c06f1821 0xd7253ec13f0276 0x19c407246e38dc6) (w 0x310e19b8b431823 0x13aa619c06f1865 0x21d2622c0e7115e 0x2d82623c03d0c82)) (q (w 0x27a437984bd0cf2 0x229c43183ef13e2 0x310c54a8491092e 0x13b24f8c06f066e) (w 0x27c444c4a959872 0x26ce4d9889893e3 0xf43208c33188e 0x30ac31a4b61986e))) (q (q (w 0x2d3c2478a949867 0xfbc037818710ea 0x30e601e82871696 0x2d2c61c82c710e9) (w 0x2a5261cc03d050e 0x2d3c2478a9587de 0x27c6037818713e2 0x30e44f882c71365)) (q (w 0x30dc1438b611696 0x1bc61e49b3807a 0x26ce4d984b113e3 0x21c43da82070f31) (w 0x232413e4b618fb6 0xe4a61cc6d3186f 0xcb4194813f144a 0x310e16c8238987b)))) (q (q (q (w 0x154c2a68213155d 0x312633980d2988f 0x116425888e109d5 0x301e16c8c069897) (w 0x313616c81731399 0x139c627c921083d 0x241e483827098a3 0x146459181890b5d)) (q (w 0x314e209832a8313 0x315627389150c69 0x26a085c67f0215 0x8a45d3467f8102) (w 0x2e9e4d9883510f2 0x1b5a62bc07f0129 0xb645a882f90e86 0x16440c44c598452))) (q (q (w 0x1ca451841898a12 0x31761e785a298b7 0x2a5262fc6e706b9 0x2d3c2478a9580de) (w 0xa1c4418641058e 0x61c01e89b3174e 0x1aa4349817a807b 0x318616b827c8d27)) (q (w 0xd2a631c34d08b1 0x1841ae4c65875a 0x9fa1aec37d06e6 0x1ab432b8c6782f2) (w 0xef41dc853c98d3 0xc8418f8372877b 0x274015809a98d7 0x31be0ee815298db))))))) (q (q (q (q (q (q (w 0x151e2a383d506d1 0x1e2638c7290ee5 0xae04d809d0056 0x1802639c6fb0f01) (w 0xecc03c4c758c7e 0x25c04e81e50066 0x7962658aca8067 0x1dfa63bc4a7087d)) (q (w 0xd4c5904c798a4a 0x31ee15080fc9643 0x111a510c04d1441 0x111a63ec7211186) (w 0x31f42734c7f8b72 0x32063a28b6898fb 0x2422641c57b0a2d 0x1904300490987de))) (q (q (w 0x321e1fa85b4990b 0x322622e83d306d1 0x322e2ee841308be 0x164e2c983510a79) (w 0x32362d9894b09d9 0x22e613988b902d1 0x153a647c5870c55 0x14b2648c54d005e)) (q (w 0x15ec649c5590a1a 0x325e205845e992b 0x326606680cb0ded 0x324264dca1509cd) (w 0x32762ed85590a1a 0x327e2ed85590bfd 0x18d2650c6411695 0xf0c1e44ca38b2e)))) (q (q (q (w 0x23b44618597069e 0xf2648d853c8787 0x246c2a04ca58896 0x25764ae85ac994f) (w 0x32a628483371311 0x32ae092823b0621 0x2c4a656c06b1641 0x26645384caf80d6)) (q (w 0x1ba41bd4a719186 0x32ce253862c9963 0x18da081c103021d 0x1b3c2104cb59572) (w 0x2b5e2008ad68d9f 0x146265bca190841 0x101c63e4cb98a12 0x11dc23c841e9977))) (q (q (w 0x4d409b827a88f3 0x32fe5808448997b 0x2dda660c3230642 0x179c3b58cc3923e) (w 0x331e18f8323198b 0x179c664c8c90ed1 0x914666c27d1997 0x334628685d8999f)) (q (w 0x9f2669c24504b9 0x2f943604cd585b2 0x2f466cc25d19af 0x2d0266dc2450572) (w 0x21344228cdd80de 0x117466fc46908ce 0x121c244831f0152 0x3145714ce18bba))))) (q (q (q (q (w 0xc84233884500de 0x382571c31f0646 0x2a142104ce38cf2 0x2f418f832319cb) (w 0x33a632284fe99cf 0x33ae21b80390871 0xc745718ce7108a 0x20bc145880119c2)) (q (w 0x339e240848919b6 0x118433a89af1705 0x2114144880100de 0x1b2c3a2854099db) (w 0x12244328cec99df 0x2004670831d0902 0x337c67388190512 0x339c40c82891002))) (q (q (w 0x2edc33a4cdf863e 0x28de51b80e0976f 0x339e05f8ce18932 0x339c4268c7510c5) (w 0x33ac4228cdf063e 0x121c22e80a9063a 0x337e24484810bba 0x2114676c31f19cd)) (q (w 0x337a678ccdf08ce 0x337e678884d08d2 0x9dc138825117b9 0x2c401834a97bb) (w 0x2041fd80989007 0x200c18e80f7006a 0x2f7415089fb0466 0xe141c5885b0faa)))) (q (q (q (w 0x10f405e88190512 0x1ac05888010f2a 0x394070805d00de 0x1c6433c84810912) (w 0x138c19083230892 0x200e05e80e087f7 0xa24072806f1001 0x21141fd886297bb)) (q (w 0x10e21fdc84919da 0xde2676c46b1746 0x2112678c31f0642 0x12242408ced1436) (w 0xc8c22487190cf2 0x10e2676c84d0642 0x2c4062884508d6 0x2134676881901c2))) (q (q (w 0x112438c867907f6 0x120424483230642 0x274442243fb9092 0x132c471844c99db) (w 0x193e05f864e99e7 0x33d625c82d911c5 0x2a0e18f83211505 0x337c1fd4cf7935e)) (q (w 0xc8c190844887f7 0x195625c865499bf 0x2d6666f8b590e31 0x211267cc641078d) (w 0x260c12e4cfb96b2 0x212267ec0c7144e 0x34062328cff9982 0x331c4228ba30872)))))) (q (q (q (q (q (w 0x200a681c4810912 0x179c3ba8d058cf2 0x340c684c8191a0f 0x23c2681c3fb10be) (w 0x291c54148f1855e 0x2134685c5e70ee6 0xfec42f8d031a1b 0x340e48f864e87f7)) (q (w 0x26c2687c5e70ed6 0x26c2688c6dd0572 0x179c3ba89b18dba 0x34565dd85169a27) (w 0x18a468bc2af1a25 0xc7c68a85e49a33 0xf846354d15864a 0x347604681209a37))) (q (q (w 0x347e127825101f9 0x33ca68acd1510a1 0xc72679c3230642 0x972690c019001e) (w 0x2eec28e4af995f2 0x177c22f4bbb8bd2 0xc9418f8a129a47 0x349e06384209a4b)) (q (w 0x2e7a694c31f0646 0x9da5cfc3250642 0x33c2695c15d050a 0x10f2378c06f0de2) (w 0x347c13a4cf18a56 0x2eea68fc2c707f6 0x50c5ddc325063e 0x136468e4d2d90a2)))) (q (q (q (w 0x34ac37888009a3b 0x347e1638d1f1a5a 0x218a5ddcbbb10a1 0x24ec4224d1f9a3e) (w 0xc8c68f80b11746 0x32fc424493b863e 0x347e5758854997f 0x1f5a49dc93b1a11)) (q (w 0x5745dd4d09817a 0x9c413a82930286 0x119466288449777 0x14f2662c31f0646) (w 0x177c42a859117fa 0x212426b8cc508ba 0x2ff619283211982 0x2eea695c7790e31))) (q (q (w 0x20bc2f082f5055e 0x179c3ba86dd05b2 0x2b4052893b105e 0x179c68887749777) (w 0x2eec697c8191a5b 0x33aa5ddc93b105e 0x102c67f4d319a02 0x33fe18e84a71a62)) (q (w 0x9c413a815b0525 0x33fc66388449a63 0x343a67fcbbb10c6 0x2e8c6984d0f863e) (w 0x3f415482a11a5e 0x211441785e107f6 0xc7467f884d1a1e 0x238a49dc93b1776))))) (q (q (q (q (w 0xc8c19089d50972 0x19bc1228c369777 0x2c45d180e11032 0xd7c28783470876) (w 0x3c33384dd08b2 0x33ac25580fd01f2 0x21242ee84670816 0xb6418e885b1776)) (q (w 0x2e8e63d86288ccf 0x11ac2538ceb0b9e 0x21325ddc31d0c7e 0xbd2333cbbb0cce) (w 0x31c15c84230e0a 0x2002382c31f0646 0x2064483828919ba 0x126415082d90e0a))) (q (q (w 0x1c16417831f01fa 0x2b640c5853d02f5 0x1a9434880c512b2 0x139c15b8ae70c5e) (w 0xbd417c8a110c16 0x2664476875f0e46 0x247c36e8a6f0cca 0xc8420e870d0e06)) (q (w 0x1442c87d30646 0x91416c8325063e 0xc8c303875e986f 0x17dc0d64cff864a) (w 0x62c10d88010362 0xb6451182f902d6 0x1741578cff0c52 0x19e433280e71182)))) (q (q (q (w 0x1c0c0a186dd14de 0x31421089850e1a 0x2616122831f0646 0x1e1c17c8b5f09d5) (w 0x230c38b86dd0e42 0x288e53c84b90e32 0x199c42287050639 0xfec49d885f105e)) (q (w 0xc7c05f8a368e0b 0x18a45afc48f14f3 0x18fc63d80fd0556 0x199c4228705109a) (w 0x20bc49d885f07f6 0x199c15480fc8ccf 0xa1c483466787f6 0x33fc38184208e0b))) (q (q (w 0x91418f8323018a 0x140a687c84518f7 0x11a41208d2f87ee 0x230c1458cdf1092) (w 0x13643818315062e 0x31c25684230252 0x190418f8323082e 0x162a211c3b1091e)) (q (w 0x34c614586050abe 0x97c699c6650e79 0x123c1908a769a6b 0xec469888010c52) (w 0x29de32086290c4e 0x2122698c8dd01c1 0x29dc2338d3794d2 0x21341918321017a)))))))) (q (q (q (q (q (q (q (w 0x3c21188451776 0x18a431388190762 0xa8415582a70e0a 0x3e40e181c90552) (w 0xc74333864101fa 0x24ec42f83fb10b6 0x2f469884ba8553 0x9c45a588191092)) (q (w 0xf4c22f42ab8642 0x1774233842388ba 0x19bc46184bb1092 0xa1c40c80bd01c2) (w 0xc84253884d0556 0x9c440c42ab8c82 0xaac53c88448977 0x2bc05280f10f62))) (q (q (w 0x6424780ad0152 0x265a155c85b0762 0x1f5418a831b0412 0x2d2c69b466790b6) (w 0x3ec05e8129095a 0xc8413886671032 0x1172333c3b10646 0x29a2382c5dd08ce)) (q (w 0x265e05e83230642 0x21242ee8ae30845 0xa2c40c8801132e 0x641558667050e) (w 0x190431486270762 0x2a405780a510b6 0x238427342ab815a 0x21343d8866785ae)))) (q (q (q (w 0x29a625884d509ba 0x11a44228c371099 0x1774534845d0e0a 0x30c44c2884494ef) (w 0x29de53b848f14f3 0x2b8e31585231689 0x189c4268523174d 0x29a422e85f908d2)) (q (w 0xa244008ae3091e 0x110453b881904ea 0x148e41785dd0bb2 0x117438284690959) (w 0x2a4057848f14d2 0x29e442d80190bba 0x29429182711032 0x20bc05680a9015e))) (q (q (w 0x2142291c85b0032 0x1614422884d1532 0x18a43158c310c7e 0x193a534c0a50642) (w 0x21142738a779242 0x123c25484ab109a 0x17e425d4a79863e 0x189c258845d186e)) (q (w 0xec453c884d108a 0x29a424784a90956 0x2bc05285dd0a46 0x12ee41780ad0152) (w 0x123c19183210889 0x21342538cec888b 0x2132222c321088a 0x10e431f88451446))))) (q (q (q (q (w 0x2bc19084450c52 0x9c2222c2d9014a 0x9f4122881917ba 0x275438c867914de) (w 0xb641918321109a 0x2112291c0a5015a 0x18fc235862916be 0x12ec42484450a46)) (q (w 0x33b2155c2ab105e 0x972222c32108d6 0xae4063875f0d76 0x12ee1928323048a) (w 0x11145ac876f1089 0x145a222c0a5015e 0x1614428863901da 0x64254862d0af6))) (q (q (w 0x11a422e84b109aa 0x216c31f84451092 0x2a40578325063e 0x8a4400444585b2) (w 0xae440c82710512 0x1e2436e82f505f2 0x2002291c4b10c72 0x206403782710512)) (q (w 0x1c1442284bb1682 0xb6418f88490a46 0x12e44f186388977 0xb64222884d0976) (w 0x2bc05283230642 0x1c52222c0ad0152 0xc8c19089d519ee 0x148e14382708977)))) (q (q (q (w 0x343a4eac46b1a1d 0x12ec42689d50ede 0x24ba4eac5231032 0x12ac618492f88d2) (w 0x6463d88451447 0x171442d845d09ba 0x29a42338d0e94d3 0x2bc07d89d51092)) (q (w 0x20bc29188190152 0x1714303860f088a 0x2b615580a5015a 0x2be2155c5db0bf9) (w 0x111618f8323018e 0xb6417a8d030da9 0x3ec497884d13ab 0x288c42285dd063e))) (q (q (w 0x117422f83d30032 0x2a405780a510b6 0x29a62ee82a1055e 0x193c24c810b0e19) (w 0x119c4268845017e 0x3a418f8a6908d2 0xabc4d8410b855e 0xc8c19084490e32)) (q (w 0x1dba085c10b1092 0x126422249b188d6 0x288c26e8018888b 0x213422288450e0a) (w 0x265c42485dd125e 0xb1c07d8819048a 0xabc150810b105e 0x29405780a9015a)))))) (q (q (q (q (q (w 0x217c1fd885b0552 0xeac21d40ad9276 0x2fe421c40fb8872 0xaa661c82f48217) (w 0x164446b8ab90a79 0x29921fdc3250642 0x20045cf8747148e 0x24be12286fa888b)) (q (w 0x21542c883c919bd 0x18044b385db1092 0xaaa1e4c3250642 0x1b7417c493b8ab2) (w 0x2b60568862932f 0x113619183210899 0x29a6692814b1a69 0x29e622c805708b9))) (q (q (w 0x25aa54cc4d701f1 0x29e424380110a1e 0x2b4233840b0bba 0x273c3d8450f90b6) (w 0x29ec426896b89ae 0x1d243a38a6f148e 0x157c4008b9f02e6 0x29e419088550a1e)) (q (w 0x2b4233840b0bba 0x117c08c80f88a1f 0x29e4243850f06ca 0x2b4008840b08ce) (w 0x9d440c41198bba 0x22d40718d250162 0xde437986eb0cf2 0x143e18f832100de)))) (q (q (q (w 0x2b8e056801101f1 0x33dc384849914a9 0xc8c57184d7109a 0x464422855910a2) (w 0x11a44d9884c95c7 0x70c0b449b38882 0x175c06b850f01fe 0x240088a7908b6)) (q (w 0x29a207fc8511002 0x26cc40c8245018a 0x35c46d416990a2 0x44571845b01fe) (w 0x5a405683650bba 0x21142ac855d1002 0x121c53c40ff8232 0x20040b480ff0912))) (q (q (w 0x1774056855d0ab2 0x116a07fc119108a 0x54287c0d706c2 0x236e00884a901f2) (w 0x216c46d8d1b09f5 0x18fc2348a790822 0x26ce2ee8a83109a 0x193a4b5c17312d5)) (q (w 0x26cc4b5884d063e 0x1d1c537891f148e 0x20045cf87490e82 0x32043848b7892d7) (w 0x25ac2af88510642 0x46442280ff10aa 0x206207fc0ad10c6 0xc7c191898d1a4e))))) (q (q (q (q (w 0x2a0c42641198bba 0x1d1c523863f12d7 0x14f43a0891f0232 0x26ce19283210b22) (w 0x1774205846714f1 0xc844d9844495c7 0x218c5718845063e 0x108467b87089367)) (q (w 0x119c4268845018a 0x2be618f832308d2 0x164416c8b350a79 0x17f45afc641105e) (w 0x1774192832115f2 0x2d7a57cc8190962 0x11125afc3250642 0xc8457c8b5f131a))) (q (q (w 0x218c25885dd063e 0x111607f80ad1366 0x15340c183d90b45 0x35c23149b38aa6) (w 0x50c58a881895f3 0x14742fc80b1018a 0x247c45a81190842 0x5a454188010dd6)) (q (w 0xc7c1918467108a 0x137a08cc851064a 0x154243855507b2 0x46422f8a7901ae) (w 0x174c1b285dd109a 0x18fc43141198a1a 0x46423485fd1507 0x26cc22d41198bba)))) (q (q (q (w 0x154c02a84691367 0x14c25afc5dd06ca 0x50c4318a070692 0x5a403786a30326) (w 0x119c63588450de6 0x2d7c42683ef1366 0x5ac02a81811002 0x21541b281190aa6)) (q (w 0x2b400480ff088a 0x15422f40ff8bba 0x119c0b488448233 0x145c45b85ac82d3) (w 0xde44628448888b 0xa2440088b780de 0x231618f83230642 0x26ce25d8a831099))) (q (q (w 0xec42c581c301f9 0xabc31486270902 0x1cd43328cff04b6 0x21440a58a130e7a) (w 0x17f42ae85591002 0x9142ed8325063e 0x1804462881910c6 0x2b400889b30bb6)) (q (w 0x21221d8c0ff1092 0x12ec42649b399f6 0x21244d9846b0977 0x2baa1d8c3b101fe) (w 0x1c543a283250642 0x12c427d4aeb99be 0x9fa5d3c3e116f3 0x440674bbb94de))))))) (q (q (q (q (q (q (w 0x14942fe4bf98012 0x30de4738c770b92 0x215263bc06b01c9 0x26f2575c84915d6) (w 0x15142dd874914de 0xc94190859107f6 0x2baa63dc2d902e6 0x310a07fc0ff0762)) (q (w 0x342c42f43b18962 0x16ec6664aeb81fe 0x23fc58781d0999b 0x118a587c85b0faa) (w 0x122c07e4ced86c2 0x69c13a448b8c1e 0x330442f41a784e2 0x121c54c4cc181fe))) (q (q (w 0x2a661508628890f 0x2e8e24586431745 0x3d458782c90c51 0x2c3e32180d70252) (w 0x2e8c5878a9901ed 0x44243848b0c86 0xa9c04481209533 0x3e407e801501ae)) (q (w 0x120446d84f70952 0x216c2438a990113 0x121c04442a78022 0x161468a40898022) (w 0x18ac1b0857b002a 0x35c1508cc508b6 0x121c24580f901fa 0x22642d80890022)))) (q (q (q (w 0x16ec3a48a6f18c1 0x21542c883fb0a7a 0x331416b8a790bbe 0xc9419080f50f62) (w 0x2242448011090e 0x2ff2153c2a7105e 0x3dc06b80890912 0x29e2044c011054e)) (q (w 0x2122153c5c50b9e 0x2bac4268cc10112 0x22605680ff10be 0x218a056cb190c59) (w 0x331423740898112 0x3fe2f08d0110be 0xd8642d80151a41 0x267a1fdc50d0a61))) (q (q (w 0x102c65f448189a2 0xc8466388450ede 0x3fe43180ff0646 0x3fa243c643078d) (w 0x13541b040ff97d6 0xb64179448b89a2 0x23ce479882e91b7 0x189254cc4a910c5)) (q (w 0xea421b8aeb8b9e 0x10344cf4b0f874a 0x1b2a58ccb0f06c2 0x23a442a88511902) (w 0x17742fe855d0abe 0x2e8e16c8a830642 0x2ff61228d2b0899 0x21244b38ba30519))))) (q (q (q (q (w 0x95c17782d917fa 0x12c407f885f1506 0x23a403486ee9747 0x2a0c4b3828b1002) (w 0x32045fe88489903 0x1ec405e82e70962 0x20bc09581290f2a 0x12a427d85051746)) (q (w 0x218c07f885f1506 0x4a44b384e097fb 0x129467d4c81850e 0x32044b385051092) (w 0x32061c28381050e 0x3ec2e48bdd0c01 0x2d6442280e10162 0x2d6622687190cf2))) (q (q (w 0xb5c11c866f17b9 0x212426b89670f62 0x12c4640882f16b2 0x8a434942d79506) (w 0x1442c87d3044e 0x1a4e0b58280800b 0x216607f8a8310bd 0xb5c42c8a9909f5)) (q (w 0x3fc42f8bfd1032 0x216618f842485af 0x2164386867917b9 0x218c2538845017e) (w 0x212424584fb091e 0x2f45344859918a 0x214442c8819048a 0x217c5cf88550ab2)))) (q (q (q (w 0xb5e4cc82d701fe 0x157c42a8b6910a1 0x180416b88010aba 0x266407f885f0642) (w 0xb5c2ed8d1e85af 0x3fc42f83250642 0x91466a42d79332 0xa2c40c882f10b3)) (q (w 0x15140b988010512 0xc842ed88550b22 0xb5c30285fd064a 0x3fc42f88c91332) (w 0x3fc155885e85af 0xc94190853c8a8b 0x20ba462c54510aa 0x9fa534c28b19aa))) (q (q (w 0x2d664008a9982e6 0x23143a48a6f14d2 0x3fc42f8605048a 0x23162a288550b22) (w 0xa1c4008c7b105d 0x2314534c8190512 0x215407f885f0c0a 0xa2c47945458a8a)) (q (w 0x3fc42f82d70d76 0x29bc1228b59048a 0xc842c8853d0e92 0x3fc42f8a69064a) (w 0x23ce1f985b2918b 0x23141e44a69845a 0x20021e4c0ff10be 0xf2442a855d1706)))))) (q (q (q (q (q (w 0x217c16b86e90a8a 0x7bc2c642d781fe 0x217c54182d68793 0x295442842d781fe) (w 0x2e7c0b58855157e 0x1a8c48f8999032a 0xddc37986eb0dd2 0xf2c3ca822b00da)) (q (w 0x1284422836107ee 0xc8c190848f094e 0x1dfa2a2c3e1063e 0x215455f85570b9a) (w 0x26640ca8b9f02d6 0xddc37986e90d46 0xf2c3ca822b00da 0xc841b083f7079e))) (q (q (w 0x231631f83e1063e 0x123458c84111365 0x1514462838b0c1a 0x218c31f82d70112) (w 0x16c22a2c0ff10be 0x8ac2c88b9f12be 0x15ec1b083f70f2a 0xf840448625091a)) (q (w 0x22607f885f0c7e 0x8ac5cf806d1815 0x12841b083f70f2a 0x176c42a81730112) (w 0x218c2a285c50b92 0x22616b80ff10be 0x134c3d882e719e5 0x122c1e6884906c2)))) (q (q (q (w 0x1dfa044c2d70112 0x218a245c8630942 0x17f42af848b0c1a 0x22440080ff10be) (w 0x15162ae86028917 0x3fc42f8a830915 0x1ec64d386e88917 0xc7c190806b06ee)) (q (w 0x157442a855f10a2 0x1e5454185fd118b 0x217c245836107ee 0x200416b83e101fe) (w 0x291c63540898112 0x14f4245c74706c3 0x257e2c883250642 0x2c662ed89a790aa))) (q (q (w 0x217c04482d707c2 0x2c64300408981fe 0x20645d1882e9633 0x217c58c82890516) (w 0x2c6616b83e101fe 0xa1c13c8239105d 0x2144509881919fe 0xc9418f8b3d0c4a)) (q (w 0x31d41d483a5074e 0x50c42a85db10c6 0x26640cb8195173e 0x1bac37486a3116a) (w 0x1b411583770de6 0xc842588b191002 0xf8407f885f063e 0xb5c04483f90f2a))))) (q (q (w 0x9e64f386d68473 0x8a403682fb06ee 0xc1c462882f1002 0x17141578c750bfa) (w 0xc7c19086250c5a 0x217c11c886309fe 0xea41d383e101fe 0xb5c04483f90f2a)) (w 0x22607f885f1506 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830080556644785939922983),(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,62871669684270893737582734),(23,1121523314164293729),(25,66800826099900788803485832),(30,1026920227353051177),(47,18790817799),(49,1333121018260430853),(59,1481731012152557588),(68,15101263939),(73,9335097462319832473764),(86,633901772974231069891986161824),(105,230901804417072),(117,2150128559605231334346751276736539),(118,3137893),(125,972894631594926228),(127,15100485699),(129,10551960999658288291871),(132,10478165009568131923988),(133,76170591758970140204089492),(140,74356907868128918665224327),(151,1387155418031472676),(169,10773132750418941878276),(170,10773348923201055662084),(178,810742502202318980),(179,5704687647),(180,9187505488733837746217),(189,10847144907794660253702),(194,2941225),(196,111234384876643507996762153),(198,210014908588079),(199,193520556703775),(211,8597029514596345782420),(222,14794766160564486242338),(240,9445872477612233072813),(241,10920927384338228887560),(242,414379000178401300),(255,170427658133519),(258,129359121261711106125381646),(259,633896029395834130855070261393),(264,1878051627853299732),(285,8633945523490613641361),(298,102266662445202),(316,2695489),(321,14130701413051684864038),(337,1540401502702059558),(339,1130525566757953671),(340,35738289143858),(341,1153058409375654104),(354,1130506872912519316),(359,436900846740570182),(398,80273342496835),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(416,11953940565911115702276),(420,116561924366468),(421,125358017388676),(430,99143944944950097314693188),(432,28790358083),(435,35738154827784),(436,126457663250566),(447,15053020595190753755202),(449,923326993851793540),(452,932334193106534532),(455,986377388634980484),(457,119860593524899),(461,29058834440),(465,129661279064764051601522700),(472,27717787713),(478,1612345298024800335),(481,1860038328989646927),(482,1612345298024915023),(483,9445872513898734166197),(484,138554371571901),(499,2891817),(509,1044962122512498852),(522,981902380739747986),(529,9076770979996205965462),(546,4058770140507771895876),(550,188022797295683),(553,27716370470),(557,999917878962077846),(560,18791178248),(572,1531276106215890964),(576,76472860116370793573269658),(579,9335178524913699397813),(581,24092737603),(599,1135030266232430796),(605,15033098307),(609,122407650373614628820762655),(612,126455917699124),(628,1585320401323090000),(645,1819510331262394434),(647,8191327264457945768071),(657,9187347846801680384148),(674,9187586561223779877033),(675,131407277514886),(676,2695176),(677,2293801),(705,1639370194458083372),(709,130307430383788),(710,138554371571884),(713,196819494387791),(720,16040902862),(721,16040706222),(724,3137817),(737,1927607717301207090),(758,2433145),(776,9076816018191838306482),(777,138555311210682),(798,454910296172298248),(806,14351864145614343290884),(807,186923486978116),(808,14352044302795457003554),(809,841869352861222924863956205588),(810,193520556761173),(811,14942159955973048942596),(812,15089733908562725355524),(813,623997044066210344282984095880),(814,3375145),(815,227055459901478),(816,11275468809),(817,18790817812),(818,3547445),(819,436900847075991583),(821,3481873),(822,3547409),(825,3449113),(827,3514649),(828,3547417),(829,3318043),(830,3416349),(831,62870636662092569238446220),(832,3383583),(834,3514655),(835,3547423),(837,3252517),(839,3350821),(841,20805115966),(843,3350823),(846,3449129),(847,3481897),(848,153937332576297),(849,3547433),(850,14499618255385133416482),(851,128452426897000134244352014),(852,14610298719827390726178),(853,14352044320389790793794),(854,14905446625006743552034),(855,15089914065743839068194),(856,14499618272979467206722),(857,14942340130748496445506),(862,8560320698775009263749),(865,187472437223460),(866,18790916137),(868,3449143),(871,32644723813297375276466196),(872,80273342496875),(878,3547457),(879,1769970735361318978),(881,14462706768234515324934),(882,154489571754046),(886,3023177),(887,20871020552),(888,8120721449),(890,1837524729771876418),(891,756685010740740136),(892,14610298737421724516418),(893,1878068121400131634),(894,1945622115810689074),(895,1026900988382969956),(896,954843394345042004),(898,9187478466036428849302),(899,3449173),(901,3514709),(903,3800484190580992786468),(905,3449175),(907,3514711),(911,864771401797632064),(916,3514721),(917,138548264091780),(919,963850593599782998),(920,1035908187637710950),(921,1008886589873487968),(923,963862685744357416),(924,3481957),(927,9076870067985174544455),(929,3449191),(930,3481959),(933,269902968788186869195566759980),(935,810728206269186100),(939,3481969),(940,12081062043),(943,1860053722890649650),(944,107605761626495690282967060),(945,66524816048176),(946,2150098842092411620113824656441348),(947,419245489656327939787882393942537349005318),(950,66527701630993),(951,9335065929974743187604),(955,1117012568181407864),(956,29058646066),(957,25703202866),(958,22884286472),(959,9445872513899271258316),(966,77380587534781988810170516),(971,20804182047),(975,8412584580857035210768),(984,180876575809606),(985,711649014467035166),(1003,544968543817842708),(1017,66524480446484),(1025,2293813),(1037,66524816064572),(1048,1035926876180766772),(1059,119998505593084561080991748),(1061,6789217068525546537093),(1063,51682885673022),(1065,990909030103941189),(1067,115461677146734603594416190),(1068,20804280373),(1070,20805214270),(1072,1116972980930379896),(1074,8117540287063797440645),(1110,175926223011871),(1111,2892057),(1112,188022797295701),(1113,210013029818430),(1114,3416421),(1115,391858252256149545),(1116,68915560935102388437680260),(1117,154487692648518),(1118,51682885550088),(1119,1387155418501259314),(1120,169330495422517),(1121,3383639),(1123,56631157776425),(1124,3383607),(1125,2547993),(1126,4161183764),(1127,5704761397),(1128,4161060872),(1129,421967749281312230811522458248172875595780),(1130,1071984270166614182),(1131,210014909030462),(1132,102265185853589),(1133,175926223011888),(1134,2810137),(1135,20804755518),(1136,23690199102),(1137,23019110462),(1138,188022797295667),(1139,77380587570808037050065044),(1140,20804255797),(1141,1531274456680013844),(1142,3383679),(1143,51682885648446),(1144,169337474687026),(1145,202317521879057),(1146,194071185047614),(1147,1157564209166024768),(1148,141303955062848),(1149,1153060609405583580),(1150,1134995623226376222),(1151,8633945526239057166495),(1152,1612349146651205702),(1153,3137657),(1154,3800421128089903693855),(1155,846777897163571333),(1156,8120967262),(1157,187472571678790),(1158,9150310206077084893214),(1159,117661570228358),(1160,12950091770787864870978),(1161,67103279050847367686373510),(1162,3137889),(1163,210562987049040),(1164,226505905651792),(1165,2941271),(1166,1603336998251692068),(1167,3416405),(1168,2892117),(1169,8597047495454515265576),(1170,194068164886588),(1171,2398355985748044693524),(1172,1932097572764876880),(1173,1724931989905834064),(1174,25692699239112873404039188),(1175,1878068121400131637),(1176,210014103650387),(1177,1153060609605738557),(1178,187473242849360),(1179,53332622753860),(1180,2531449),(1181,1153058409308528856),(1182,23689592840),(1183,3137857),(1184,66524816064560),(1185,226503757905968),(1186,495447640419844144),(1187,170978420703292),(1188,292768063995379750),(1189,3023201),(1190,1112492474403037332),(1191,70729281728435107755532450),(1192,66524010545172),(1193,21475369008),(1194,8120705072),(1195,864777995578507317),(1196,169330495365156),(1197,9150589481488032718968),(1198,210563859578960),(1199,6912868419),(1200,3210102802481974493222),(1201,1153060608666992819),(1202,2150158270771006118241827568320546),(1203,1153058408905760952),(1204,959370087072440467),(1205,22013542467),(1206,1585328098240086065),(1207,42540427894171886084087061399695802528),(1208,14094852755069543694398),(1209,1603336997244919844),(1210,633901773306272447823716139170),(1211,76473819410098725051506850),(1212,193520556761168),(1213,210013633888318),(1214,28186255408),(1215,2150145892881844370974053398265860),(1216,3416373),(1217,2793781),(1218,76473745560012654419386421),(1219,2924885),(1220,30528992889958886600376340),(1221,3579082728199984545812),(1222,9445854497302006636713),(1223,1153060607593250925),(1224,3449209),(1225,180326417072136),(1226,544986138151632916),(1227,238048629997616),(1228,3383655),(1229,210013231210558),(1230,210013029646387),(1231,9335052421375286984858),(1232,1531270607113969684),(1233,70126220762169645747732615),(1234,210022760693822),(1235,15435694147),(1236,1720563080452825150),(1237,227055460081726),(1238,1265562078530912276),(1239,3481929),(1240,9335174021313602404500),(1241,14363033667),(1242,138555311251631),(1243,27716468774),(1244,21542453286),(1245,2547732),(1246,170428664791078),(1247,2398301932106149036040),(1248,2793753),(1249,226503757905980),(1250,8560320698774472663204),(1251,1044961022799618212),(1252,53331011903508),(1253,2531625),(1254,2398355979150169522184),(1255,20804059167),(1256,5839167558),(1257,35737483739174),(1258,436895897663053884),(1259,101716705206406),(1260,1387154318989631508),(1261,1878091758349754388),(1262,180333128056902),(1263,436896997308899366),(1264,210562785665109),(1265,1724930340168548422),(1266,175926222913567),(1267,3449161),(1268,436900846270709768),(1269,436900846270726152),(1270,3137847),(1271,549490835746865190),(1272,6510329897),(1273,17614360195764927671581866039235985412),(1274,76170960756909156876255428),(1275,76171071437359852419358856),(1276,42706581388693543860147165085721600169),(1277,9335106447525834768546),(1278,1661854653530554376),(1279,18791604244),(1280,2793801),(1281,193520556744784),(1282,1950085029682266148),(1283,9335097462319832735908),(1284,5192876282482411811793592086970527),(1285,6510256136),(1286,5704785973),(1287,170430946590758),(1288,170428463489062),(1289,13134536697924198768681),(1290,194071990353982),(1291,12544222866021097775172),(1292,1603340847750471748),(1293,2293845),(1294,35738154827796),(1295,53332018856004),(1296,9076843046387410083975),(1297,9335174015816044224660),(1298,9335160511064878760114),(1299,1531277205324841013),(1300,23623114846),(1301,3579091739246523301948),(1302,1026926273861558336),(1303,187473242865756),(1304,23623114844),(1305,1153058409375523029),(1306,21475369001),(1307,50583239688212),(1308,1121523864994226360),(1309,23018749990),(1310,19931496456),(1311,26391030841364),(1312,8523404687681584226503),(1313,2433032),(1314,162730942472230),(1315,3514697),(1316,188023401275423),(1317,29058301960),(1318,180325276237865),(1319,193520556818449),(1320,1153058409375654072),(1321,1531279404817883156),(1322,1531279404817883218),(1323,186923755470933),(1324,14647012050793696116740),(1325,169337474949173),(1326,27917451272),(1327,9445602263833211363488),(1328,154487222845510),(1329,117658348167263),(1330,180324605132841),(1331,1026919676791791668),(1332,202317522018321),(1333,1612349146651058246),(1334,47834460635156),(1335,3547447),(1336,1860047126156468294),(1337,70730683680981960566825122),(1338,436899746759081992),(1339,194070312558660),(1340,9076798002144061571207),(1341,180326417088553),(1342,103366442524835),(1343,391858252256002086),(1344,22078980104),(1346,2793492),(1347,9335174021313602289848),(1348,50583239802900),(1349,58337681405931764137058449),(1350,1477236208819634246),(1351,2629913),(1352,41543425797404741679896662700199133318),(1353,2531609),(1354,6510313513),(1355,5192923331761166971029948466634930),(1356,170431214927913),(1357,35738289045524),(1358,2293909),(1359,633901773859715317825550090421),(1360,23018504200),(1361,180324604715016),(1362,18790916104),(1363,27649646686),(1364,1265540635704983572),(1365,238718270457413640),(1366,18790645765),(1367,95668787273862),(1368,109413085282471),(1369,66498853138076352968785928),(1370,20804182054),(1371,210014909030494),(1372,3137895),(1373,4501501001627027021886),(1374,9445854497301537136824),(1375,1121523316177813670),(1376,1121520016703365304),(1377,74357239914028594649227462),(1378,9076811514592278274246),(1379,9076770979995400192147),(1380,13135613059885548470292),(1381,423388948346871828),(1382,869298644079460514),(1383,2941257),(1384,1062975421308764229),(1385,102767107247278954608328724),(1386,197368176328774),(1387,56630687997990),(1388,414377899525832712),(1389,43985162895368),(1390,16040648878),(1391,274853821881965740856030101538),(1392,188570942341128),(1393,1121518367436087431),(1394,463921344993206292),(1395,210027525054511),(1396,196270208417840),(1397,1153060608667254995),(1398,202317388111920),(1399,77379554490089513994952849),(1400,1612356293946564678),(1401,102767107193236858792738836),(1402,77379554463065167451390111),(1403,13134568224771730079753),(1404,74357129229057803179778183),(1405,1121523316177961144),(1406,59378191638545),(1407,633896029395852146902847185041),(1408,2809977),(1409,66527366463575),(1410,66526762426450),(1411,1603389776018030628),(1412,9076843046387410583663),(1413,126458065182804),(1414,196819494387750),(1415,77380587498748243787522253),(1416,1022420481855627428),(1417,180324470497288),(1418,1022418282630906004),(1419,8781690634858913120422),(1421,130303671771268),(1422,5030646720144367759429915038261287),(1423,9445602261633180622909),(1424,463918593596334088),(1425,1612349146651205670),(1426,3375225),(1427,1612345298226176038),(1428,1153060608666992763),(1429,1139540462862303355),(1430,945897420524478472482460401743),(1431,138548129177641),(1432,954842291477291049),(1433,14228299911),(1434,197369719930942),(1435,9335106449725394895010),(1436,77380587633865579531305157),(1437,1130533264211607716),(1438,77380587570812985120686244),(1439,138553766617157),(1440,53332018757640),(1441,1032498819066746063026261762116),(1442,130307430383781),(1443,77380587620352029118365877),(1444,15384967400829514850324),(1445,1153058408234655928),(1446,8120705065),(1447,633901773084911518939671339176),(1448,196819494412329),(1449,9150553421901131186296),(1450,991273),(1451,210013029539887),(1453,1657385142790520909),(1454,9261373529272213880982),(1455,75264192600716641195188359),(1456,633889380303826250389373829136),(1457,14942159955973250269188),(1458,108210298300761304390246438),(1459,210027525423135),(1460,196819494412358),(1461,175926223011881),(1462,25636462654),(1463,162730942472227),(1464,3023129),(1465,9150454357554480742416),(1466,3547144),(1467,186922681647172),(1468,9445746396616225063007),(1469,1945608370707226672),(1470,436893148548300808),(1471,74960485212607560323203220),(1472,544961945942654984),(1474,195720251220004),(1475,53332421550142),(1476,20804255763),(1477,23623114843),(1478,1139542110049312935),(1479,1153060605445120093),(1480,130307430523052),(1481,53332622876734),(1482,20804427838),(1483,50583239639060),(1484,1153060607593251003),(1485,108313439215748),(1486,981897982156210240),(1487,196819494133801),(1488,210014103674911),(1490,162730942472228),(1491,9445746396616224137297),(1492,1477236208819634217),(1493,170427658084359),(1494,202326045212752),(1495,193520556744781),(1496,20804149295),(1497,24696938576),(1498,195728371449891),(1499,154486081880105),(1500,153937332477957),(1501,29058547750),(1502,3088665),(1503,991240),(1504,20804558910),(1505,1603340847884836932),(1506,626468388717372965990725599380),(1507,119687567288490562035482690),(1508,2150158270771006118228631750754308),(1509,77380587498732848476881044),(1510,77380587498735597255950484),(1511,25636462686),(1512,19864559651),(1513,210013029646395),(1514,2302073),(1515,990910129817288852),(1516,175934544551998),(1517,1153060609606778989),(1519,8634103167071704154212),(1520,1396143375027314697),(1521,29058670640),(1522,3514388),(1523,9298118379386046660742),(1524,991252),(1525,1220729),(1526,216195324518236168),(1527,743120329546825736),(1528,106115557138606),(1529,1603372184301772868),(1530,195720251220036),(1531,210014103388219),(1532,12080816263),(1533,3088743),(1535,981902380337037398),(1536,238048629997628),(1537,154485746286652),(1538,21542109192),(1539,6308765744),(1540,5369266184),(1542,1477236207812411397),(1543,1333122117302255624),(1544,3407880),(1545,77378373754336014173986961),(1546,2550390792),(1547,8412688192243149996164),(1548,8412688192243150266515),(1549,1153060608666992827),(1550,1265534037829910536),(1551,74357129233564152391516306),(1552,180333127974920),(1553,579424855201029313284707827860),(1554,2941239),(1555,197366498344998),(1556,14942340134597927993410),(1557,14610298741271156064322),(1558,995342251456626696),(1559,1878047779361161236),(1560,1121517267924459668),(1561,980563968031295383031058628674),(1562,26391030841352),(1563,42540427931310390674857142852433633428),(1564,21542453298),(1565,53332622835720),(1566,5132058759699407531524040141357188),(1567,123159329734855),(1568,6174711870),(1569,27716730945),(1570,436900846270316552),(1571,74357498236005667501834374),(1572,154485746286640),(1573,609131789255712101700819615806),(1574,463906498968625160),(1575,1589821251701587988),(1576,3579091739247865643028),(1577,968389929234120836),(1578,549499634189058140),(1579,53198639737299335484866695),(1580,56631627358249),(1581,28790497372),(1582,16040730798),(1583,15053002578593220976646),(1584,170428664791071),(1585,9076798002144061571143),(1586,130307430326404),(1587,170431214927879),(1588,421967749342159459622477478531063248732164),(1589,22012362819),(1590,7674638256168252850309),(1591,10773389459995748507652),(1592,3088737),(1593,1724945734069534770),(1594,9335174032859279851704),(1595,2293777),(1596,633901773896644844117984641221),(1598,436900847076171858),(1599,188024743510103),(1601,1603411766250586180),(1602,9335174032858675683512),(1603,1657384043010195473),(1604,609136020532996765652402487430),(1605,75264118746180299598749830),(1606,495449291499372592),(1607,9335178527112722612397),(1608,75264709141079201391853665),(1609,1121526065091354820),(1610,1121523316177797229),(1611,9076770979996407218326),(1612,7859128219301800099880),(1613,549492487162134590),(1614,1121527164602982497),(1615,1153058409308528824),(1616,9335174015816044126392),(1617,210014908956751),(1618,4058747620860099223622),(1619,1544791303614152742),(1620,3800484189481279455252),(1621,4746561749540568281227065086435473),(1622,56630687694865),(1623,22012264465),(1624,226504764604424),(1625,9445872506202488479932),(1626,197370525368382),(1627,107606942218116409841975316),(1628,1603340847884836900),(1629,436900847076204631),(1630,20804255779),(1633,229253879316548),(1636,3088695),(1637,2547833),(1638,8255381566),(1639,8120680501),(1640,9224480049372071608498),(1641,169328817643540),(1642,20804280370),(1643,2531348),(1644,32988906012692),(1645,532533),(1646,53332018757673),(1647,22951944259),(1648,53332018757652),(1649,3547156),(1650,46734747664404),(1651,6510256196),(1652,75263934305763913476087968),(1653,990910679573217413),(1654,74357129229057803783684231),(1655,1400676115538296870),(1656,71637304411861567680061588),(1658,188572754436161),(1660,9335178538107838931125),(1662,3579051201351983210546),(1666,3547189),(1667,991285),(1668,66524480446514),(1670,15033376835),(1672,29058670645),(1673,8120705084),(1675,12684566593),(1676,9445872513898733576257),(1678,68009715161149554038136982),(1681,8523368657784919343254),(1684,186922681524277),(1685,23018848306),(1686,8120705077),(1687,77379554490087314904318097),(1689,2924853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691461,get4 s2691461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224234846b1365 0x25ac044c0ff10be 0x337c01e40ff935e 0x3fc38a8089109a) (w 0x8e62458b9e81ff 0xfbc07f855910aa 0x8e207fc089109a 0x8e6044884d07de)) (q (w 0x214450983610e75 0x206411c88550ab2 0xfbc192831f01fe 0x31aa07fc089109a) (w 0x21341f783210f62 0x21542af88510112 0x3fe07f88010aba 0x16ca11cc0890975))) (q (q (w 0x20bc2c782d78452 0x206442a8287193a 0x26643ad8d29173e 0x1bac3748a47123e) (w 0xfbc1908a7b02d2 0x218a0b4c089109a 0x3144c5848f130a 0x26341458819105e)) (q (w 0x21141f781691002 0x177451985ff0bfa 0xc7c07f82391092 0x26f207fc089109a) (w 0x16cc2dd8221000a 0x1616c863717ee 0xc9418f85a70a2d 0x163c64e885117c6)))) (q (q (q (w 0x23b4523875b000a 0x22d43798a6f0dd2 0x257c42a8c6b0dd6 0x20bc044884d07de) (w 0x1607f88630c82 0xd24310803904ed 0x28e4298852f140e 0x18ea07fc28902ba)) (q (w 0x10cc1394169922e 0xa1c2ff42398a62 0xdde1228d0886c3 0x1442f80891a19) (w 0x2261b48458800b 0x10da245c41108b9 0xe1426f44bb894e 0x3c607882ac8f2b))) (q (q (w 0x3823d8c4330a61 0x239413f4851818a 0x3c00c8700918b 0x314a4afc871002a) (w 0x177c22d845d06ca 0x261610685a292d7 0x262e0ae824f04dd 0x289a4a7c231129d)) (q (w 0x243a4d9c499145e 0x284e2a785510bbe 0x28be1d0847706fd 0x2a0e17082e512c9) (w 0x59258cc46b0bf9 0x10442404b598076 0xa740e844818942 0xa76314862503de))))) (q (q (q (q (w 0x6b25c1ca6f0e19 0x9725cfc037005a 0x2eac0aa47658eca 0x1ab435486570d16) (w 0xb6425c89a89747 0x1fa41a989de9757 0x11224efc1350bb6 0x1b343ec87170802)) (q (w 0x1f844de835308d6 0x4d42ed89df0fd2 0x240c45949df826e 0x132c16e8b01088e) (w 0x1c3e200870e9603 0xd4c593891b0895 0x19525fec4b917bb 0x12e445888c30e42))) (q (q (w 0x15745ee87e89817 0x300c0704bdd826a 0x314e19b851c9807 0x2f42425c0cd1095) (w 0x4cc62945ed8bda 0x2fc5f44bd18272 0x17b62f687c698d7 0x16442f28bfb0a7d)) (q (w 0x31ee48f8a5697f7 0x2ef62f38bbd01cd 0x111a640c9991619 0x1a407349319262) (w 0x4dc09a8948997f 0x330666589bc9293 0x2dba662c137026a 0x175c1394cc78452)))) (q (q (q (w 0x17a4664827e99bf 0x189a679c137026a 0x1f3a67bc4a90b16 0x18fc32187f51982) (w 0x2582660c137026a 0xc5420082d106a6 0x1fa423584f70fb2 0x176c30283c70fba)) (q (w 0xd8414385c50bba 0x330409b8135058e 0x1f724b0ccf30fea 0x259c30285ff13be) (w 0x4dc09a89be93bf 0x277c14487c70266 0x1fd466089610f9e 0xa243e3806f19e6))) (q (q (w 0x33044b087cf13be 0x1a624b0ccf30fea 0x1bc0c989bf88a6 0x277e0998137026a) (w 0x14743ec832f150d 0x22d438b84490802 0x2c9c1a987410e8e 0x259c3f287e90fba)) (q (w 0x1f1c144855f0aba 0x33cc3fa896113be 0x4e409981351982 0x176c5fe87e892c3) (w 0x12e45ee4a87826a 0x11b2543ca870bfe 0x18142e385cb0472 0x1f942af815d0bfe)))))) (q (q (q (q (q (w 0x1f841448441150e 0x320439a423992c2 0x15743f287e917a2 0x2d2c2ff87d90abe) (w 0x4d411c87dd0bba 0x111a11cc2890272 0x5840494a3b9476 0x8e44ef87c6950f)) (q (w 0x86c609878a8473 0x1a8c0c98b6f00d2 0x4cc09a85eb0eea 0x1f3c16382850f8e) (w 0x8e43fa82d105b2 0x277e6658cbc8f17 0x1e2e11c87f50f16 0x12fc1738ccd13dd))) (q (q (w 0x4dc09a878b0f4e 0x8e43fa89610fc2 0x1e9e66287ce8f17 0x253c18982d113bd) (w 0x1e2c3f781311316 0x277e16382390fea 0x15ec18989770c4d 0x22d465e851905a2)) (q (w 0x179c3ba876b14de 0x1fbc09889df0fca 0x1fd43c581390266 0xc4a098c2c70472) (w 0x32f45b782d10436 0x179c3ba8a6f0d46 0x1e2c16381310f8e 0x1fd43d382390fea)))) (q (q (q (w 0x58c50341318472 0x1f3c66387c68473 0x17ac3fa86410512 0x1b2c464869f0ed2) (w 0xa142f6478b8262 0x26f43e782870fea 0x17b609a81370f16 0x4d43208bfb0fe9)) (q (w 0x1d14586478b8272 0x4dc09a89bd0d96 0x4e63c587cf0272 0x1e2e16c86cb1979) (w 0x2f4451884970e95 0x1f1c2ae8a390fb2 0xfbc2d985ad0452 0x266c25c84bd0fba))) (q (q (w 0x29bc39487890c76 0x1ce43ab89bd0d9a 0x6ec09b81350f16 0x25843f087ed0fa6) (w 0x4c432087cf05b2 0x1e2e46489428377 0x2ed42d382d91291 0x327409886410f9e)) (q (w 0x25843f081bb0b1e 0x1cf45378cbc8377 0x19043e782d90376 0x33cc3fa41bb8262) (w 0x17b409c87e90376 0x2cd429f41318262 0x6ee1d683488273 0x4c43fc45a78062))))) (q (q (q (q (w 0x17b62588ab68263 0x9fa3d3cbbb0e91 0x284a09ac137026a 0x262a3e3c5510796) (w 0x243a3e7c285057e 0x1f662a787d387aa 0x260409980bd04bd 0x4c609b81310f96)) (q (w 0x1b1a099c2af131d 0x1412098c1350262 0x2dec17c4135879a 0x1f2e01d8348826f) (w 0x1dba056c4a90159 0x142a3eec40b08ca 0xc9437a450b864a 0xc9619286de8deb))) (q (q (w 0x324236fc40b0e09 0xe9c58747058bb6 0x1f962ed8cd08fc3 0x322a3f4c56b145d) (w 0x15ac3a547ed8022 0x1fbe2e288568e97 0xf0a257c381095d 0x157c07f43c3898e)) (q (w 0x15442e3855481ff 0x15562078c188aa3 0x2b1a1e1c3e50785 0x52c4a847f58146) (w 0x124424b837e8ff3 0x4c405d8b6290af 0x2f2c2e78cf09287 0x2eea4a4c6290c5a)))) (q (q (q (w 0x26fa4b0c173048a 0x14724bbc173048a 0x64c4b0873d06da 0x5cc2a089770327) (w 0x15024c5c14b0a12 0x64e28481730326 0x97a37ac6f50ebd 0xeb431649df82a2)) (q (w 0x232446188c4945f 0xd4c53080e2918b 0x10242244ac780de 0x34cc28e4b0d86a6) (w 0x11bc27f4b0f84be 0x38446e88b0966b 0x2d8e2af81ae91bb 0x7e4507ca0f0a7d))) (q (q (w 0x14a41a541f983f6 0xd4c29e45298076 0x2f7a5bdc50916df 0x16f44ca4bb5912a) (w 0x178c63884ec932b 0x2f761a9844897a3 0xccc5efc57d0a2d 0x93413f4bfb8b7a)) (q (w 0x1794462876897fb 0x132c17389a89827 0x1da446188ed1833 0x6400d4c818bc6) (w 0x322e3d08015001e 0x16ca09ac13509fd 0x328a648c1f70402 0x119425d4ca38b72))))))) (q (q (q (q (q (q (w 0x16cc0ec874a997b 0x245c55b4cc18b5a 0x91461c82f2922f 0x16422d4c3985b2) (w 0x13c22d4cc580aa 0x15fc4b24cc78096 0x4c428e8519073e 0x1824260863499e7)) (q (w 0x33fe666863699f7 0x34061fc83f7001d 0x340e3bf85870c49 0x139a685c5d30879) (w 0x3aa1ccc4eb0732 0x4c456f40eb8262 0x1d9e098876695bf 0x19324f9c13113e5))) (q (q (w 0x4c4003464d8262 0x25fe098897e800f 0x296232cc1310cb1 0x4c432b4a598262) (w 0x1ab609886ac8caf 0x1aa2357c1310d5d 0x4c432846a98262 0x1a9609886a48ca3)) (q (w 0x211a0dec1310379 0x4c44b248478262 0x2f260988bc892cb 0x2a0a634c13118d1) (w 0x4c43b24a838262 0x4c60988ba28ecb 0x2e8e4b283330a2d 0xb7425f899d124d)))) (q (q (q (w 0x195c34a817a9a1b 0x139c080810e9a1f 0x1b6c39486d30d02 0x343416e84bf05ea) (w 0x1a0632b86ac8203 0x1e22686c3570a81 0xb740808d159802 0x14242c881388203)) (q (w 0x55432b868c8273 0x347e2348c749a37 0x2372690c3ef0b65 0x543994d25817e) (w 0x349e4458019001e 0xdca694c65906fd 0x14fa698c3e3069e 0x29bc4cc827f0b7e))) (q (q (w 0x28ba699c7750ed2 0x52c12f43ab8756 0x29ce09e8a72945f 0x34d64b5836908b5) (w 0x79e0f781e7062d 0x177c0c083650aa5 0x12dc25986f89a6f 0x22fe15c88be9a73)) (q (w 0x10f269dc3311a51 0x5ac39f4d3d819a 0x34fe01e8d268e7f 0x15cc2bc86271151) (w 0x23a217fc2ff0606 0xc0e168870d14de 0x35062b985790c4d 0x14b43e5c7cb0a5d))))) (q (q (q (q (w 0x350e2bb8573070e 0x153a6a2c2d111d1 0xfbc2724d4782d6 0x352e027890e9a93) (w 0x9ba6a6c14b032d 0x1642a6485d90ba 0x15dc2ba8d4f8a9e 0x354e0378bbc9aa3)) (q (w 0x2be26aac19f155d 0x28143ba4af986ca 0x2c8443f4a058bca 0x355e2c88d209643) (w 0x1a626acc17311a1 0x2b424dbca45136e 0x65c1be8ad18286 0x1dd43b986a3148e))) (q (q (w 0x356e2bb85730bd2 0x1a8c6aec1730329 0x20426afc5e90eea 0x1bc4084d61948a) (w 0x86c0b98d609ac7 0x355c6934d659022 0x1d742f588a50c8a 0x359434f86a30ee2)) (q (w 0xe441c683870436 0x359e51c8d429acb 0x1774571840b0111 0x14dc2b28d429ad3) (w 0x15942974d43912a 0x30ca6b5c5770ae6 0x2e42dd83ed14b2 0x98412d85b302ea)))) (q (q (q (w 0x199447687570322 0x1dd43b487710d46 0x129c00e8d270bca 0x1894157882902ca) (w 0x15e40e28d41058e 0x15a41c8838d070e 0x50c408885b0ae6 0x1d5c6ab40b98b22)) (q (w 0x35ac05c88a89867 0x14dc10d88a51a86 0x291205ccd65112a 0x61452249bf937e) (w 0x2dba6a1c5910a86 0x266412e8d6b8b7e 0x107c38687030cca 0x129c4388401018e))) (q (q (w 0x18942478d41055e 0x1d6a6b6c5790ae6 0x12e469083ef1252 0xe441c683871a4e) (w 0x18942c88d6d091e 0x12b26b7c5790ae6 0x2ffc6b8c9671696 0x189418288291ade)) (q (w 0x86c4548d41058e 0xe441c683870af2 0x2e605c8d650ae6 0x357a609c1731825) (w 0x357e408821b1ac6 0x5cc0a589770321 0x86c14381919052 0x262a4bbc8110172)))))) (q (q (q (q (q (w 0x35024c5c6991332 0x262c4084d638c82 0x86c0a58ba50172 0x22a26b2c8110172) (w 0x259c69f4d6f8c82 0xe445ff85111ade 0x20a26b9c387071a 0x2e44088d731aca)) (q (w 0x25de6af88a512ee 0x72c4548bf11a81 0x304a6b2cd6f1abf 0x29bc4cc817316ca) (w 0x20442f487750ed2 0x2e46b288a512ee 0x2d9633b880292ef 0x2e410d89770321))) (q (q (w 0x1d5c47940b99022 0x16440c8c5e50ee2 0x322c10d828b114a 0xe1c1c8838d047a) (w 0x11c52c49778172 0x322c10d81909827 0xe1c1c8838d047a 0xdea0c8c0b90b22)) (q (w 0x21fc1a988eb1402 0xe1c43884ad12ce 0x2c82500c48f0722 0xfcc0358a011696) (w 0x18946af8829017a 0x22a40c888a50c82 0x322c2b985790436 0xe1c1c8838d047a)))) (q (q (q (w 0xdca05cc0b912ee 0x275c302419186a6 0xc146b188a892ef 0x280464288a89403) (w 0x280605c889d0bb6 0x9140cb89cb04b5 0x358c41482af0296 0x28042fa88a91abe)) (q (w 0x15745da881100de 0xe341c3821b0ab2 0x280605c889d0722 0x222c322846912ed) (w 0x15346a88705121e 0xe342ba8a010a9e 0x2e444e85db0aee 0x8f4047891292ef))) (q (q (w 0xbfc1c681cb155e 0x14402a8120811f 0x12c43e08129011e 0x244e1a68550811f) (w 0x177c43f84b91189 0x15d42a8854d02d6 0x8f43d04a018aee 0x29341bd881100d6)) (q (w 0x2c841a68a009643 0xfbc3b48773148e 0xe341c38d270bc6 0x229405c889d0722) (w 0x1e404b4d6392ee 0x284c004804f00a6 0x4ac4088a4502d6 0xf841f987a1047a))))) (q (q (q (q (w 0x1dcc3518a471642 0x86c6b185e90eea 0x15dc1c68387038a 0x22942ba80b9113a) (w 0x222a509c34d12ee 0x280446289cf011e 0x17a43ba876914de 0x15340b585df10fe)) (q (w 0x22742bb8a130aa2 0x22942ba82ff0172 0x4a4090408f92ee 0x1f04258805500a2) (w 0x67c4e788c5155e 0xbfe17f81cb02d6 0x172c13a830504e5 0x2d417081309403))) (q (q (w 0x23a40a581450263 0x945008829048a 0x65c07181430162 0x8f4408816d00de) (w 0x29bc42d85690436 0x17a43ba86a30cf2 0x3f2500c977114a 0x322a509c11f0152)) (q (w 0xe341c88d6398ee 0x28046b04d65870e 0xbfc2ab8d65047a 0x29bc3b485770436) (w 0x17a43ba86a30cf2 0x23c2ba80b9113a 0x358217fc977114a 0x155c500c16b033e)))) (q (q (q (w 0x86c17f8bff0bbe 0x17a43ba86a30aee 0x23c2ba80b9113a 0xe341c88977114a) (w 0x86c50042ff870e 0x155c2ef84709403 0x1a8c2bb82ff1402 0x2e444e85e90eea)) (q (w 0x25dc452808f0aea 0x65c568837885ff 0x2044568c56700de 0x1e861f987a1047a) (w 0x86c17f834d1642 0x1dd435185770ae6 0x23c2f48773148e 0x1e8217fc977114a))) (q (q (w 0x1a8c2bb85730436 0x1dcc5238b210eea 0x25dc452808f0bd2 0x358625388a88f43) (w 0x273a3d0c34d0f41 0x135c2ab87c102d6 0x35962bb85750bbe 0x4a44388d610a09)) (q (w 0xe3425884e11162 0x17a43b488c30722 0x4ac6b144e18882 0x35861c8838d070e) (w 0x19e46b084e10a05 0x356a270c5e90eea 0x8f4408856700de 0x86c27083e107fa)))))))) (q (q (q (q (q (q (q (w 0x25dc452838d070e 0x155c6628d5489c3 0x13845ff85df1aca 0x29bc2bb81cb0f42) (w 0x2e444e85e90eea 0x25dc452808f0aea 0xbfc1c3838d0722 0xd341f78b2085ff)) (q (w 0x15dc2ba85df0aae 0x22a2270c0b9113a 0x1e86272848f0c4a 0x1dcc394857307de) (w 0x22942bc84b90bd2 0x2804270887f12ee 0x1a8c52382ff1a4e 0x22942f487750ee6))) (q (q (w 0xe1c1c6839112ee 0xfcc59042ff811e 0xe341c3823d1916 0x15cc56844e18722) (w 0x1fe2500c8110aee 0x5240984ad1817a 0x23a40718245028a 0x155c2e5826f1052)) (q (w 0x65c0a18a01069a 0x1bc288816b02da 0x86c4088567148a 0x216c2bb85690aea) (w 0x19e4537830d0616 0x1dcc52387750d46 0xbfc05c889d0bd6 0x293a098c977114a)))) (q (q (q (w 0x190c43f8d270972 0xd342ab88a90bbe 0x8f40cf84e11916 0x1dcc52387290262) (w 0xbfc2bb85750bd6 0xe341c88977114a 0x23c05c889d070e 0x15cc2bc8624811f)) (q (w 0x14bc5ac852c8173 0x15dc2b981c50263 0x20fc10d8954833f 0xc2e6a88aae85ff) (w 0x112a186c4b9180d 0x2992270c4b919ea 0x71411f4977866e 0x21fa11fc08f0396))) (q (q (w 0xabc6a04a018972 0x16cc31982f71152 0x1dd43b886dd0eae 0x229432583ef0bc6) (w 0x20fc11f821b0aba 0x229217bc88b011e 0xbdc4aac70512aa 0x20fc10d85770aea)) (q (w 0x1e8217bc88b011e 0x192c2f187730e52 0x15e42ae88a507de 0x222c11f808f0ae6) (w 0x15dc2ba895505ee 0x23c41f888b0436 0x1e865ca844885ef 0x1da4461877514de))))) (q (q (q (q (w 0xbfe04782fe92ab 0x180c590c469121d 0x153c6a8854d033a 0xbfc45285db0aba) (w 0x8fc2bb838d0aea 0x102c65e42f785ee 0x129c2058cea96b3 0x1a440ed86a4972b)) (q (w 0x235c2db8b6e980f 0x76c0ef85189917 0x9f42dd88d6997b 0x1c6438b8a6f0f0e) (w 0x10041a982d90892 0x11ac234887110fe 0xbfc452808f107e 0x1b626a8c2f7113a))) (q (q (w 0x227410d82f91866 0x23c41f82d905ee 0x22a2619cd511116 0x21fc186888b0c7e) (w 0x181430185dd1aa3 0x3556047883f0436 0xa246adc8cf1051 0xae461c4d559aaa)) (q (w 0x23c41f821b1052 0x181451c8d509873 0x35544388c390512 0x30cc41f821b05b2) (w 0x30ce04782ff114a 0xb6461cc06f1399 0x30cc11f4d5182e6 0x355653c80889867)))) (q (q (q (w 0x1aa26aec06f1ab9 0x265c3ae4d618d16 0x347c44589979a42 0x20fc0d4821b1152) (w 0x30cc11f8591011e 0xb642ee82f7113a 0x2952047c08f107e 0x358e25388710802)) (q (w 0x22a431f80b9091e 0x247c3a88d211116 0x86c5b787411332 0x16442af88950a12) (w 0xbdc44e8c33047e 0x8fc047887e847f 0x23c17f88a4811f 0x8fe2e5826e811f))) (q (q (w 0x46217bc9550bcd 0x1641b4411980b2 0x30ce0628b4885ff 0x35962bb85730a5d) (w 0x22742ed830b0a9d 0x98435d899916a2 0x204444a80bd0296 0x357c1458829033e)) (q (w 0xabc2ba85770396 0x21c20cfc8a91a82 0x28c444584a71436 0x1b5c36d86730e52) (w 0x123c6a082af05ea 0xb642bc85730c4a 0x67e454819f107e 0x30e2185c94711d1)))))) (q (q (q (q (q (w 0x19bc07049478452 0xd4c2c88a711437 0x22742ee80bd10fe 0x357c4148a510bfe) (w 0x28045154c39833e 0x17fc157848f0bba 0x15cc2bc8d410c4a 0x30e441f82d9033e)) (q (w 0xd4c4e84a019152 0x11ac4388a51113a 0x2804445846910fe 0x35bc0cfc19f0c0a) (w 0x16dc4cc8b6e9403 0xfbc27589170e42 0x30e625c8a2b8b22 0x33d4472877b0c75))) (q (q (w 0x22726b7c4b905b2 0x15dc2ba87051872 0x35ce0cf863f1116 0x287a6bac22712c9) (w 0xfbc44a8d77866e 0x21fc51c88711ace 0x67c31f888b1ae6 0x20446b2803c9acf)) (q (w 0x18fc445828904c6 0x35cc43f840b0bb2 0x359c2f785770af2 0x2f44934d65833e) (w 0x176415c824305b2 0x20a42f785790816 0x21fc500883f1aca 0x15dc0cf8d671ae6)))) (q (q (q (w 0x249e0b989468bdf 0x1c1444e82891022 0x15dc2ba863f1116 0x20fc0cf82d91ace) (w 0x20fc16c8d5b1402 0x67e2f788711402 0x1384472853b13dd 0xb646b784b919ea)) (q (w 0x67e0cf88a88aeb 0x21c22f7c48f1461 0x17bc445846b14ae 0x27be247870b0e52) (w 0x1b04500c6770cc5 0x22540a580bd04c2 0x67c2ae85591022 0x17641218cd89ab7))) (q (q (w 0x15e427184ad084e 0x2f42bb8391070e 0xc0c52b44278c02 0x11ac27b88710632) (w 0xabc04784271116 0x18041638829091e 0x15e42b986251a82 0x276c29944278c82)) (q (w 0x12b4073842f0ce2 0x15cc1c8838709c6 0xc0c47549db8aee 0x13dc438887f0632) (w 0x276c445846b08d2 0x22542af881100de 0x23c30080bd084e 0x189424782af033e))))) (q (q (q (q (w 0xb1c41485790ae6 0x1d1a181c6411a82 0xd4c5b483ef1252 0x1c2c47544278972) (w 0x21c4063825d0d82 0x123c213888b094e 0x18941578d5b113a 0x177443f85790ae6)) (q (w 0xb1c4148303048a 0x24a2213c6411a82 0x222c3a384b907de 0x16441a98d6d0a86) (w 0x67c2af881102e6 0x15e42b98625091e 0x24a421388949253 0x227418185dd10fe))) (q (q (w 0xb1c15788291ab6 0x2da2181c6411a82 0xc0c454442786a6 0x24a60b98ad68607) (w 0x13a24edc4bf122d 0x358c44544e987de 0x1d1c48f872909d2 0x16442478b7b0e82)) (q (w 0x33646b8887e99b3 0xe441c385790c4a 0x22542ae889d0ae6 0xe1e454819f0abe) (w 0x23b41c8c2d90c75 0x339a66cc4eb0e42 0x35a44388d5b866e 0x22541c68cd90962)))) (q (q (q (w 0x21fc1f785910abe 0xc0c41f85f51872 0x22741c3863f1116 0x22a40cf88110aba) (w 0xe36114830c870f 0x1a7c35186d9026d 0x20a41c6803c826f 0x4dc0cb85110296)) (q (w 0x3366114806f07de 0x16441be86ed1a41 0x1564299889d065e 0x65c0a18cd9112a) (w 0x15dc2b9806f026e 0x20fc1c38229033e 0x259209bc3ef0606 0x1b6a2bbc57f0afa))) (q (q (w 0x189415782fb13de 0x8a42b985791a82 0x17d41c38303107e 0x26645a845f5833e) (w 0x350415782fb0da6 0xc0c41f82290c7e 0x22a41c381371116 0x31d445446ed913a)) (q (w 0x4dc44586ed0bb6 0x347c45446ed912a 0x22a243fc87f0bba 0x17d644a86ed0bea) (w 0x350a376ca710cdd 0x20fc114835302e6 0x156444e83870606 0x222c43f819f0bea))))))) (q (q (q (q (q (q (w 0x23943bd4137826e 0xe1e4f18ab68607 0x1e0c2de874316dd 0xd4c2c88ab7070e) (w 0x21c463d86d4870f 0xabc24784a705f6 0x15cc2bc8d410c4a 0x17d60cf81370bee)) (q (w 0x123c12d8c5b0d81 0x15e46a08625055e 0x9140cf85f70ae6 0x20a414588110296) (w 0x21fe4548137050e 0x21c4360870b14ad 0xabc24784a704b6 0x15cc2bc8d410c4a))) (q (q (w 0x52c122819f0bee 0xa1c414828b1022 0x21fc44588a9026e 0x21fe49e8a3084b7) (w 0x15e4312848f017a 0xa1c41485f70ae6 0x4dc145881100de 0x2a6249ec8a9033e)) (q (w 0x21c446086bb1192 0x350431282af094e 0x67c2fb85730af2 0x20a4122828b1022) (w 0x222c4548137050e 0x22542ac889d127a 0xb3212dc19f04b6 0x96c0e781c50512)))) (q (q (q (w 0x67c09b85f71a82 0xbec62d86da838b 0x18942478d41055e 0x4dc2fb85790ae6) (w 0x7144088229033e 0x222a09bc25b107e 0x204411481370bea 0x4de12d883f038a)) (q (w 0x22542ac8d511139 0x7144088229026e 0x22a412d883f033e 0x67e0298368826f) (w 0x4dc45282af1a11 0x73e19b8420838b 0xc5c12dc2af04b9 0x204625c844a8beb))) (q (q (w 0x145a44ac4b91605 0x18d244ec51d18de 0x2d2249ec4bd0b36 0x13f24f1c0c5066e) (w 0x65a4f7c4d708ca 0x38a0a3c1470446 0xe6c3ba4a99816e 0x13b21cdc06f0bd6)) (q (w 0x2d461f4837d073a 0x11e262dc2d317ed 0x165c2d94c6f817e 0xdf266cc3bb18f7) (w 0x5c452c4d0980de 0xb845fb4d418d52 0x2e625380b89a87 0x1f041578129062d))))) (q (q (q (q (w 0x19943e0c2e71182 0x20a443885e70eea 0x20fc3218d5f0172 0x229404782d105b2) (w 0x22926a8c8a9026e 0x1aa26b1c1371282 0xabc3164d658b32 0x107c12e848f1acf)) (q (w 0x247c47688b3133a 0x1dd43b587690cca 0x20a443880c50bce 0x20fc3218d5f0172) (w 0x22942b98d511ac6 0x3546454888b026e 0x1da44768ccd0c71 0xb6409b88a50bce))) (q (q (w 0x23c16887c09ac7 0x23e32180b910e2 0x165c1ce81d712c9 0x107c304860b04ba) (w 0x18e44ce863b0842 0x23b45ab808f1166 0x1dac3b48665123e 0x21c406285e70eea)) (q (w 0x190c6af80b91052 0x15a46a88d63107e 0x222c09b88a510b6 0x4dc45289091152) (w 0x1f060ec85ac811f 0x31ac452499d8b66 0x344c41f4b57826e 0x2e43158643055e)))) (q (q (q (w 0x15e45ab8871094e 0x22a409b88a50ae6 0x192c31340b99116 0xbbc27185730af2) (w 0x21c616c82f5055e 0x216c2b48a8304f9 0xa8a2b4c08f097a 0x21c2151c0430082)) (q (w 0x17bc315485b826e 0x15e442d883f17e2 0x1dd436e85730396 0x22942f587730e52) (w 0x72e05c88a9026e 0x1fcc1f682bd0ad1 0x123c05e84b509da 0x20a412281c50c56))) (q (q (w 0x1dcc53787290396 0x15e405c85eb0eea 0x23c09b88a50ae6 0x1a94348408f9152) (w 0xeec1df83728173 0x71605c817a826f 0x72e16d82d30d59 0x16442b4caf111ad)) (q (w 0x15e6348817a8ae7 0x2adc2f7c5b70a7d 0x77c2da48298b22 0x216e19b8b42907f) (w 0x118a438c3371239 0x8a44a0488b809e 0x22a60348196914b 0x2d5e1638643169d)))))) (q (q (q (q (q (w 0x38a6a8c2d90c6d 0x10842248d5f86da 0x19e43314d638802 0x53c1304d6d8eea) (w 0x3140e74d71856e 0xce41a78d289ae7 0xb1c321831a9af3 0x2f2c2bd8bf29af7)) (q (w 0x15bc3af4bf38c5a 0xb845e94d7d8ae2 0x9140a288d297a7 0x35fe2c3853291a7) (w 0x16a469c14b11a5 0x1acc285405b80fe 0x1aa2285c34f06a6 0x1f26c0c225043e))) (q (q (w 0x2f14421407d8406 0x80e04788170fa2 0x2f1619883551af1 0x98212cc2590ebd) (w 0x1bd26bcc145057a 0x9fc13e81730c62 0x360e0b985428deb 0x9345c486310ebd)) (q (w 0x361e2c381649b0b 0x7426c4c10705e9 0x23c47f41d1811e 0x196e047865a91ff) (w 0x2bfa4fac08f13e9 0x23c5044aff811e 0x2cde0478b369413 0x3a4fdc08f13f5)))) (q (q (q (w 0x23c4b7400f811e 0x25d6047897492df 0x5211dc08f0475 0x23c00c4015811e) (w 0x308e0478c228033 0x32aa103c08f040d 0x23c14e4cab811e 0x253e047894e853b)) (q (w 0x29ca680c08f1a01 0x3c3a7408f811e 0x362e11485b494e7 0x1c726c6c0190e55) (w 0x5439841bd837a 0x29ca38ec00f0032 0x1bda539c019002a 0x16b26c7c00f0032))) (q (q (w 0x183c67b439f873e 0x7844a789750f9e 0x33de1638d7b0462 0xfea6c8c0430891) (w 0x546c64d938ab6 0xadc3564d8d801e 0x3144104d958562 0x36661aa84489b2f)) (q (w 0x2526cdc15d1b25 0x89c0aa4d9d8102 0x36860f4862c9b3f 0x363a6d1c3e106f9) (w 0xadc68d4d8f802a 0xcfc69442b78052 0x36962ca85b29a37 0x2ff45c481fd02f5))))) (q (q (q (q (w 0x33de3218cf697fb 0xf1a6d3c2d10241 0x23fa162c2c7058a 0x253c5044da9846e) (w 0x33da6d5c2c90582 0x7432c4dad94fa 0x34ee19c8d3a803b 0x36be05b80c30cb1)) (q (w 0xfea6d8c5990c6d 0x63417943fb82ba 0x36d62cc85ae9b67 0x2c9a6dbc1db02a9) (w 0x154a593cbdd1236 0x36e62ae87d98fb2 0x2f726ddcadd0a9d 0x209441889011236))) (q (q (w 0x36f64a585b29237 0x14726dfc3f51919 0x313a6e0c899167e 0x100432ac6550932) (w 0x352e6a581b4989f 0x24a6e1c55d14a1 0xfe43bb4dc582b2 0x10046724dc787ee)) (q (w 0x329e653844899cb 0x14026e4c4d90eed 0x304c1404dcb8752 0x1be446482d91712) (w 0x3841df833f0cde 0x2fc4e88d2519ca 0x304e002849d092a 0x304c692c0bf1511)))) (q (q (q (w 0x2fc6014dcd8802 0x278431c4dcf855e 0x121c30382e70996 0x278424781e493c3) (w 0x223467b890d017e 0x2b2a0f2c8410fee 0x7924f0c4b9017e 0x31ac6e688ab1816)) (q (w 0x19dc38b8d6283cb 0x33de36386cd123e 0x2bc2192c3250af1 0x373c42e45798b22) (w 0x217605f8cf705b2 0x161c5cf820f03a1 0x1744128862701a2 0x253c13b826f0626))) (q (q (w 0x210416387cf0c86 0x5743fb841710ba 0x83e63588ab112e 0x31ac1078c0b1119) (w 0xb6460141e583ca 0x21760dd852e841f 0x153a578c6dd0eb9 0x373631b8b9f8b1e)) (q (w 0x13a26e7c92114a9 0xd22274ca551242 0x2b545b44921940e 0x37464508ad586a6) (w 0xcdc1a9890b0841 0x374e450890b8802 0x374644c84011ba1 0x37560bf8233035d))))))))) (q (q (q (q (q (q (q (q (w 0x90c47c82d90551 0x375e13b8273055e 0xa0402e816b0365 0x19e447c82d901c6) (w 0xcdc210870d14de 0x7942ae8a510802 0x29442718dd70162 0x22640f28dd10aba)) (q (w 0x2b5656a88869ba3 0x14241a985911949 0x100456a84b91142 0x2b56301855d1132) (w 0x110420b8dd108da 0x176c6e94dd183ca 0x37442e582730162 0x5ea6e8c89903ca))) (q (q (w 0x29bc3a982811922 0xfac28f873d116a 0x130434a837f0afa 0x22c46d78657069e) (w 0xcdc2008d990892 0x147e06180b70e1e 0x22d413e85bf1b81 0x370638c871114de)) (q (w 0x262438685bf0ef1 0xb646e0851f0842 0x22842ae8a5111f2 0x61c20083370e1e) (w 0x37440a181e5000a 0x1664687451f89c6 0x370631b80650ef3 0x230c47680e31b32)))) (q (q (q (w 0x374e38687030cf2 0x228228fc51f1131 0x2b542ed81430e1e 0x147c2368dd103ca) (w 0x147e44c84170882 0x374a387c0bf19c9 0x2e2413e82810b76 0x2b563868a6f05b2)) (q (w 0x1512387c3370e1d 0x7542d745458bb6 0x20e4157820e9ba3 0x83e31f8cf90c52) (w 0x131c660837101c5 0x181c2c8838719f6 0x1d5c38c8679041e 0x2f7438b87870e2a))) (q (q (w 0xe7431f8dc31122 0x247c5728421091e 0x370c4488bdd0e22 0x83e05f84010c7e) (w 0xd4c1c385b71949 0x30e444843878b22 0x83c23688850a8a 0x110420b851f0e1e)) (q (w 0x14ba107c1e5000a 0x14341fd865b0b4e 0x16321fdc15d0abe 0x14c429781ef075a) (w 0x5742af8b1504ee 0x14bc01c81ba8a3f 0x27fc0d940398a62 0x19e43a2854102d6))))) (q (q (q (q (w 0xd4c22487190e2a 0x2c40ae84011142 0x157c28f80390a0e 0x6ee20b83fb02ba) (w 0x171c2e5803904e5 0x11b431f81ba87f7 0x5741fd8603131a 0x110420b820f0abe)) (q (w 0x31cc5fb41bb83ca 0x7420f2c60b0496 0x9c413b824f02ae 0x2f943668b88841f) (w 0x150602388d08a3f 0x169e2ca81770a7d 0x20b2387ca211b71 0x169428b48d18376))) (q (q (w 0x299c284891b06e6 0x20c441284011046 0x112466187108b4b 0x34ea48dc4011062) (w 0x33ec1b883e51532 0x2b5c2c881790b5a 0x246c197852d0af6 0x16942af85ff0b8e)) (q (w 0x22d44d787570f0e 0x1c4438a87170cf2 0x209441884490e32 0x14200863f1b86) (w 0x31ac0dd882b11a2 0xf0c3748d3086e3 0x324c2c78bac8b4b 0x302c4104831993a)))) (q (q (q (w 0x21020ddc1bb06e2 0x31ac44b82851826 0x100469281bb0512 0x33945e28a6c86e3) (w 0x246e2a8889e91a3 0x9d44ffc0b111b9 0x9f412182f5055e 0x22c438c8a6f0dba)) (q (w 0x2b5e62480e49533 0x272605c06b045a 0x23420d4c1ab0352 0x11dc0d5ccf71712) (w 0x3492468c0bf109e 0x88417c4c138802 0xaec36d86af1893 0xefc1bf86770566))) (q (q (w 0x274424e80e11806 0x2a6469280bf08ee 0xdc416c815d0802 0x1414282891082) (w 0x2b821b8cc6b0376 0x27d254ccd9906aa 0x144684ae18692 0x6ec145881705b2)) (q (w 0x304c63583711056 0x5741fd898c8377 0x9f21b8c2890abe 0x1c5453787451ad6) (w 0x29ca468cbdd0e32 0x23fa609c4a10952 0x31ce31383150b0e 0x5443b282db1b65)))))) (q (q (q (q (q (w 0x1c3433282611ae2 0x10845a486d50f02 0x339663588aa9987 0x38a698c2211b69) (w 0x163c2a84d6b80c2 0x262412c87029b67 0xd6465242598842 0x1c2c6b14359898e)) (q (w 0x1aec36088c30cee 0x29726dac8c11ac7 0x34a401480211692 0x1b1c4c088be94bb) (w 0x6ea6e9c2d904fa 0x171c2984dd7941a 0x2c8e65a8b229bb3 0x29fa627c0c7189d))) (q (q (w 0x32d61aa8a990082 0x9fa6edc4150fc9 0x29c46584ddd82d6 0x180a658c59106a6) (w 0x23e44554ddf8abe 0x32526f0cdd718d6 0x13b264ac5ad065e 0x313c6f04de387ea)) (q (w 0x10045444de18376 0x3146da4de5818a 0x379e54988c09b6b 0x210a108c48f0421) (w 0x157c2ff4de99bae 0x36e62ed8db89bd7 0x21426f6c55f0c09 0x4ba6f7c70d0cf2)))) (q (q (q (w 0x376412281431ac6 0xcbc59f855f0bfe 0x37842008def0842 0x3146728de90516) (w 0x10044d94de18376 0x37a655c897a9367 0x264a6d9c34d1b65 0xcf468d407780ee)) (q (w 0x34ae69588b09a37 0x22320aacd6102a9 0x37be42086430972 0x16fc2dd82591985) (w 0x10046e982491a36 0x38a12cc1bb018a 0x330e33887111b22 0x1acc15c81cb1805))) (q (q (w 0x247c6b88421067a 0x100412c8cc31302 0x6ec6f780c510be 0x31ac6f084c1098e) (w 0x92424e8a5c84b3 0xae445f8d2504c2 0x10046b180c510be 0x131c0dd8def018a)) (q (w 0x29766358de10982 0x31412e82b7025d 0x9846cf8a1c856f 0xe741bf82b90d1e) (w 0x358c48f8421083e 0x96452e80011986 0x61c20084c70982 0x37846f780c510be))))) (q (q (q (q (w 0x2372000c1bb18d6 0x40dd8259818a 0x128425487768003 0x287616e897a8d1f) (w 0x237252ec23112e9 0xaf44604cc38996 0x110420b8b349a37 0x2cd644681290962)) (q (w 0x100459a848f1511 0x346c3564b35818a 0x130c16f82e31302 0x200c24e88cf0ce2) (w 0x217c59a87c31bca 0x6ec062800111ba 0x19546358dd71082 0x60dd8401018a))) (q (q (w 0xb7e0008dd711f1 0x2b7464e42e38972 0xb7c17189b28987 0x24cc12e42df8376) (w 0x16b44a584ea85c7 0x24ce47f83148cab 0x296a4d9cda90629 0x123c38c86290cca)) (q (w 0x3142008acb088e 0x26ce4d9831a94b7 0x29b259ac1291b56 0x6ec0628a6d86a6) (w 0x26ce09489b29a37 0xabc4d984cb0f79 0x20ec44387eb1b6a 0x6ec62782591a36)))) (q (q (q (w 0x194a12cc2df1b86 0x256448f85cd0286 0x248c6b187110c52 0x242c5ee848f1072) (w 0xabc062840115ca 0xb7c2f081871b6a 0x194e0dd82590516 0xb841728c0702f5)) (q (w 0x1994474827f12b2 0x2b4c65a870d14de 0x3142008511066e 0xd22485cdb5048a) (w 0x364c5038db90012 0x256413f814302d6 0x20e46b18cf70a1a 0x194c41d855d1216))) (q (q (w 0x61c0628441082e 0x6ec12c828b048a 0x194e0a488d284b3 0x2b9220dc41b09c9) (w 0x8244ba42e385c6 0x52c19b892c8413 0x221c64f888491a7 0xf4c1e585009217)) (q (w 0x26ce6e784e49247 0x13a2572c06d1625 0x13a641088230802 0xb1c4b784f7169d) (w 0xc540f088fe92df 0x93c54b4b139af6 0x29f40f081d10c1e 0x1f4e3e98c4683c3))))))) (q (q (q (q (q (q (w 0x202a54bc7571a41 0x2564210818b0a26 0x19e4332891f01c6 0x1c6438887170b86) (w 0x296c4588a3b0c0e 0x144e0628401048a 0x2a6403b8daf10ad 0x299c03784e90b4a)) (q (w 0x156400285130ffa 0x11b464285fd050e 0x9642008441082e 0x1de25c84e30c82) (w 0x1802274c8ff062d 0x1ff22d2c28708da 0x105c2d28825118e 0x190425c84e30882))) (q (q (w 0x1de12c8077189e 0x914062840111a5 0x19bc35786f48b4b 0x1bc4ac80e3028a) (w 0xb942d28cf71ac6 0x100412288cf05c2 0x53c05c45a5818a 0x256417082e502f6)) (q (w 0x29bc33288e904fe 0xcdc2108cb50e1a 0x2e612280c50802 0x256433c818b01c5) (w 0x22c46b18a3b0e32 0x62e0628401048a 0x317237acaa11161 0x140455f854d0426)))) (q (q (q (w 0x23ac224848f069a 0x19c4337891f1186 0x1434062840101c6 0x62e2d2818a91a7) (w 0x10417283250b85 0x34ac28886070e2e 0x296c45886f51476 0x91406284010a26)) (q (w 0xb940ed8154864b 0x23a44ac806505c2 0x33dc6b1855911a6 0x4a46da80b91016) (w 0xc9425884cb0f56 0x314320818b1012 0x29b440640b98a6e 0x2e4062818b02ab))) (q (q (w 0xc9626586f48173 0x3492289c31f1a75 0xa1c64245a5891e 0x2bca2e1c82108da) (w 0x234e288806f0efa 0xb1c53e896f0c01 0x190428888d3050e 0x1446d3828091a7)) (q (w 0x2afc623816b00aa 0x23244618449069a 0x1eb4258866f0252 0x143419286f501c6) (w 0x1004411806f0ab2 0x18042ac896e80a3 0xa1c1638a7d06c2 0x190405f88d300a2))))) (q (q (q (q (w 0x20940b98b2680a3 0x23ae563882491a7 0x35ec18a82ed03c1 0x1ef20f0c2c70252) (w 0x1bc19281e11252 0x29f41b0860112de 0x2fc4758287058e 0x110420b85c300a2)) (q (w 0x14605c86410802 0x1eac2c882e711a1 0x25bc2ac81e1101a 0x202414383610c02) (w 0x100402887fd0f92 0x96403b80b90c82 0x12e4463882480a3 0x123c0588aca80ef))) (q (q (w 0x1dc16383c70a46 0x176c2e585c50c82 0x1de62780510972 0x1ff416389ff0a45) (w 0x96425c8c4f00ee 0xb8a03bc0510b96 0x62c40682451ac6 0x17143208259018a)) (q (w 0x2d1a05cc0510bb6 0x62e3208287058e 0x10040c588d31045 0x307407041e18bb6) (w 0x1ee4103879d00d2 0x2c40a18acb0996 0xf1c291826f091e 0x20840b98287058e)))) (q (q (q (w 0xb8e32087e3110e 0x2c463983250f79 0x148c0378a9f09ee 0x1fac14382c7078e) (w 0xb8c4948641104a 0x176c2e585c503c2 0x78605c807700a2 0x2c46398cc30f55)) (q (w 0x148c0c58a9f09ee 0x202414382c7078e 0x2e40f087fd0f92 0x1442e285cb00ee) (w 0x1d82028c64104b2 0x1df203bc2610266 0x2e62008ad300de 0xcc45e2850b1b09))) (q (q (w 0x247c46184210892 0x1bc07186710cde 0x130405c851119ee 0x2fc417840111ba) (w 0x14602882590ffe 0x224c05cc3370d9d 0x38c5f089588267 0x1bec33786bb0d8e)) (q (w 0xa2c40782451afa 0x786062856f0ae2 0x15644078ac71135 0x2e44498deb04b3) (w 0x15ac20081e10bfe 0x78606286410ade 0x2e4449837104b1 0x100420b8361017e)))))) (q (q (q (q (q (w 0x2e6320856f0ad6 0x20f405c81e1104d 0x1c4422340b980a2 0xa1c4ff894c83c3) (w 0x7844978827058e 0x15bc2b884010972 0x24bc3a08b6e83c3 0x15bc2b685710802)) (q (w 0xb8e094893284b3 0x1efc26582e71575 0x8fc31381eb05c6 0x9644138287058e) (w 0x176c44d81e11112 0x20f432080b90b8a 0x1443f885710ada 0x2e6329825e80a3))) (q (q (w 0x5920f0c1290f55 0x361c29841e983d2 0x1542a942598a5a 0xc9659b831685c7) (w 0x20a2285c7891051 0x204a2e1c99911da 0x36ec2a940018002 0x1b3e52e83168ca7)) (q (w 0x1bee4ac8db71181 0x1bd23b0ca9304c1 0x26b23bec06f017e 0x2fc27f80e3091e) (w 0x132c25c888d121a 0x11bc200877d0962 0x1bc0288441082e 0x1df602888a30002)))) (q (q (q (w 0x26bc390841b1a11 0x22c437a87151186 0x223400083ef00de 0x228c3be86431bde) (w 0x153a000cc6b00a2 0x2e740e8808f0b3e 0x1f442e2860d0c1e 0x463588408837)) (q (w 0x240b2400180a2 0x1c560b58db280a3 0x18e431a82d315bd 0x20a65748cb88efb) (w 0x231e31285cd0261 0x234e2c78c9d1045 0x1f4a46ec06f1889 0xea43bf48eb8012))) (q (q (w 0xfbc46e49298c4a 0x4ec490825891bb 0xd2412c4921801a 0x24a499c009125f) (w 0xbca4ffc5871b42 0xcbc12c4a3b95e2 0x29761108d9494b7 0x213a536c9ab0cdd)) (q (w 0x122420a484f85b2 0xd45cd40af815e 0x2a662ee8d1e8913 0x25fa550c4651729) (w 0x119c6b4497f8646 0x2b2e1428dac9577 0x2f12107ca7d041d 0x15ac2bb43218642))))) (q (q (q (q (w 0x7e60bb81f88aef 0x25ba001c00317f9 0xb840f2496f8c86 0x106e2e6841a83cb) (w 0x33ca0c9c14b0325 0x33ac1a54ad3970a 0x10dc1d686050a4a 0x129c312846b0b92)) (q (w 0x2ba631f8abd0b8a 0x2cd2565c2c71595 0x1bc5f64af38c86 0x1644141897a964f) (w 0x2cd61e5854c8507 0xc844498abf1135 0x11240b58421069a 0x230c0e782811712))) (q (q (w 0x19bc260891f1192 0x198c56386f50ce2 0x4200806f05b2 0x1bd661786d48643) (w 0x1a4a563c3f71b1d 0xd343378abf1192 0x73c40589d101c2 0xb64400840115aa)) (q (w 0x55419080010a6e 0x209c0dd41558642 0x15bc0994321941a 0x375a099cdd70ad6) (w 0x73c384873917ea 0x11b24e8c401066e 0x157c0994ad58c7e 0xc8400041338802)))) (q (q (q (w 0x2b54301432182aa 0xa240ae837107f6 0x27464e8800095ab 0x2b544e888931bad) (w 0x409984170882 0x3722099c1550642 0x198c409415589a6 0x213e42780008643)) (q (w 0x228c42784c10355 0x4cc00082d910be 0x116022807c8003 0x259203ec4530cdd) (w 0x2fc00041338c12 0x329c2df8a7e8003 0x114e2f788d68357 0x230c33982a301c9))) (q (q (w 0x213e36986d71192 0x274611382210d5d 0x13fa56ac9fb041d 0x25c2c4a109a6) (w 0x2e640e8400198d6 0x17343144b9593f6 0x2aae0a58aaa9733 0x22d403b4b9b80de)) (q (w 0x97a03bc14b1302 0x22ec0704bc599ae 0x2c6631f8b189177 0x2212593c14b164d) (w 0x2f8644b886b1632 0x204c4028b191011 0x2ff61a68c2097eb 0x301e25184ab1b1d)))))))) (q (q (q (q (q (q (q (w 0x25e260ecdbd09d5 0x3824bcc6790e5a 0xdc21f48af915e 0x308603b8896806f) (w 0x30be18b823512e9 0xcbc0a1857b1679 0xfcc5728bed0b6a 0xbe2572c06f0456)) (q (w 0x29760e582f514ba 0x311625084a912bd 0x313e2c283430a65 0x7760ee81d50b69) (w 0x82618a82090635 0xc5625184ab0eed 0x230c476858f1261 0x13ac1a687210aa2))) (q (q (w 0x28a2639c4b9059e 0x329e33c872d0972 0x32d662e83cb0aad 0x16b2661c2af1159) (w 0x157458c4cd787d6 0xfbc6394cf38bb6 0xa2c3208dc298e7 0x347e11381ca9a37)) (q (w 0x3496286815f0d79 0x34ae2e681410539 0xa746958dbb0fdd 0xaec356429d85a2) (w 0x347c17d47ef8566 0xfac1d14d1f85ea 0x335a1d1c57d0666 0x335e67d837f0afa)))) (q (q (q (w 0x34ae15a82bd0d59 0x5444ef833b12e5 0x101c5fd86f892e7 0xf0c423c447108e) (w 0xd2a69dc8c30972 0x6e46ca4d63874a 0x38a52eca5d1a3e 0xd541408b891b82)) (q (w 0x2554537867911da 0x142f187750ed2 0x244c4aa4d69999a 0x23b467f85e70b1e) (w 0x2c94489c8c90d26 0x35c62048d0e964b 0x1a442048d7d0d49 0x76c14b817b1a1e))) (q (q (w 0x334c0fe80210546 0x230c474827f01c6 0x1da453786790cca 0x9144a885e70eea) (w 0x1c544984021800a 0x20ca38ac811118a 0x2afa4a8c84119e6 0xb946b84cf39b76)) (q (w 0x230c4d588c5088e 0x232442c4d71800a 0x35f6070866f1af7 0x12e446188ed0e29) (w 0x20dc50dca1b0e2b 0x35f442089510aba 0x370a4a8c00117d2 0x96c3674d858516))))) (q (q (q (q (w 0x23a460c82d1121a 0x260446488c311da 0x91407086710cde 0x129c3fb84e305de) (w 0x43218d8510e6 0x225c4ef8d7084b7 0x2314408855b008e 0x19bc4c088c30e2a)) (q (w 0x223425c80e10ce2 0x96c12281870a6e 0x96e5f489511a36 0x157458c8a1b1041) (w 0x96c415881d0bb6 0x1b3212dc00117d2 0x21024a8c8131402 0x2c9c4354a019afa))) (q (q (w 0x201441985590452 0x286e31f8ae914a2 0xd3455f8a2f1071 0x26bc13f8a7b02d6) (w 0x19bc33a89811192 0x20dc12286630ce2 0x280450d8d7d0ffe 0x96c0008be9051a)) (q (w 0x26bc3ab8ae49403 0x38c33886751842 0xc641608b7300d2 0xb44173890d0412) (w 0x204c177895111d2 0x21cc253864309c6 0x2e24a8c7f70002 0x12e417084470812)))) (q (q (q (w 0x91413f8171000a 0x232446188e90173 0x228c338866f1302 0xa444a8888d01c2) (w 0x280412d8be91026 0x4d43f08d8e92a3 0x129c0948b850a0a 0x190440287ab08d6)) (q (w 0x4d43f08bb49437 0x1eec0948b850a0a 0x11ac253893b00ee 0x26142fa4a518c82) (w 0x156455f854f07aa 0x4a4517886b0a1a 0x306450d8a510f6a 0x280432085db0002))) (q (q (w 0x230c338898112a2 0x5ac47482d111da 0x96c33788c904fe 0x35c22fac0e1048a) (w 0x1564023880b12e6 0x230c38a88c51022 0x19c43378981116a 0x202429b84b901c2)) (q (w 0xde40048a5a92e7 0x153c1a683d5121e 0x22142868559157e 0x2f3c05c4a018bb6) (w 0x9fc0b58a010972 0x23b44d78a2f11d2 0x19d44c088c91186 0x198c03786710cde)))))) (q (q (q (q (q (w 0x91412d844112e6 0x208205cc5f512a2 0xa345748229061a 0x20745f4882b102e) (w 0x96c05c87fd0002 0x4d43f08a728beb 0x1eb40948b850a0a 0x207423584a71832)) (q (w 0x34ea4a8c6410002 0x209c00289930676 0x5ac1a68abf1046 0x208425c88c50896) (w 0x230c47689af12a2 0x19c43378675116a 0x1ff42fa866300de 0x2fa412d80b91056))) (q (q (w 0x96e023844a8173 0x37322fac9ff118d 0x231e2e285cd0c0e 0x153c1ea8015121d) (w 0x10f404783430aa6 0x17142e7860f0c1a 0xc9a4a8c55b0a1a 0xd0c1c980150032)) (q (w 0x1b841a04973868e 0x1b8605e80b88683 0x15dc01380250a35 0x16fc1258d0f1046) (w 0x2e246d884c10ab6 0xf0c1aa827d0502 0x22d44768c431226 0x1dac3b4895514de)))) (q (q (q (w 0x1429b85e30eea 0x960c382d9199a 0xb6401288a50ff9 0x2e405e882b102e) (w 0x35c40238810804b 0x146e25c88c3118a 0xbb448981a31969 0x1364367850105a2)) (q (w 0x23b460c87ad0252 0x29cc2f387691186 0x173c306843d0756 0x1f345cc86290b8a) (w 0x440e84a70c86 0xa046cc8d0e8d9f 0x29bc46189ab0886 0x143ba876912aa))) (q (q (w 0x18944a88822914b 0xf842d6857b0aee 0x12c426086330a02 0x440e84a70882) (w 0x231412d8d7092a3 0xb844a8425b9186 0xb2459b81f5114a 0x2bcc09484c70d9e)) (q (w 0x1d5c60c87ad04b6 0x1da43b888c311da 0x190c05980bb0bce 0x1f3400280b10a6e) (w 0x7c4c946cf830e 0x1dcc28d8a47004e 0x179c0c385370ed2 0x1ff2013c6cf1042))))) (q (q (q (q (w 0x179c3ba86790a96 0x94370882b004e 0x24ec3c640258172 0x24c2013c63f08d6) (w 0x20644138d3b11a6 0x22d447688c30972 0xfbc27587230e42 0x9c41080bb0972)) (q (w 0x940588001103a 0x343a012c6e10172 0x31c451840b980c2 0x12ac53946cf8bc6) (w 0x101c22346e18946 0x16cc2c08d64880f 0x1be46c083eb0b6a 0x102620484468b03))) (q (q (w 0xe642758b8b178d 0xb940b68a108733 0x8b43c748d39a56 0x1fc04b49518452) (w 0x28061a584ba812f 0x286e251840d086d 0x334a0c9c7450325 0x972528c0e11526)) (q (w 0x19bc4c088c311ca 0x1b3252dc8030ce2 0xb9c549c8e916ca 0x2c9e69985e895cb) (w 0x2d96142815704dd 0x37aa5b9c06b0f45 0x33c21e4b858516 0x6400780150656)))) (q (q (q (w 0x2f1e2c289730726 0x18946758c65086d 0x308605e8b9a979f 0x1d840734c719122) (w 0x17242f98bce8ec3 0x15241bd45f38b8a 0x9fc2de8cee8a93 0x37742a94a7f94fe)) (q (w 0x6ac2e08a7e979f 0x180454f818a8357 0x189a0c5c2c7050e 0x148c13b85d1168a) (w 0xa1c5a784ab0862 0x1b1253fc18b058e 0x1b162f487750cf2 0x2fca5a2c5cf086d))) (q (q (w 0xf1c2e782c710a6 0xb9c536832090a7 0xcec28e43218996 0xa14137451d829a) (w 0x29b609d813f058e 0x28062538ceb1401 0x6aa5f9c24b0d01 0x1da65ac17306a6)) (q (w 0x284c0904cd3817a 0x60c1b185569427 0x17441374cef8b3e 0xb1c14283c702ba) (w 0x34ce05180ce9a57 0xb1c5b2858b1965 0x3596253877f0ba2 0x35c618b89850a9d))))))) (q (q (q (w 0x2802554caa90cc5 0xc1c2824d7d8b9e 0x361e31489291b03 0x10dc3f08d810755) (w 0x129c6c385cf1402 0x361e2e784ba9b03 0x334659862918ca 0x364e2538d9184d2)) (q (w 0x129c49487e11af9 0x367e2e28b189b33 0x11ac2538c371361 0x183459c8a1a986f) (w 0x18a42928d869437 0x12ea59cc4a71966 0x129c4b98bc715d6 0x18a459c8d9e95d7))) (q (q (w 0x925e3c46b094e 0x2ec0704d8784ae 0x19e444a851b1b3f 0x22562f387750ed2) (w 0x22526d0c0251049 0x152c404489596aa 0x22542f187750cf2 0x36a60588d529b4f)) (q (w 0xfa61f4849b09d9 0x87616a821d05f1 0x26a26d5c2c7169d 0xc0e17388e30606) (w 0x7b604d81ed0055 0x6226d6c35314c9 0x1da44cc876b116a 0xc4c7710eae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1396277519539568659),(2,67),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,1842045369547112454),(16,4464571480832016187412),(18,139103724535895),(19,9335174024612942618772),(21,62871669684270893737582734),(23,1121523314164293729),(25,66800826099900788803485832),(27,8117540287062857785477),(28,8560320698774942154901),(30,1026920227353051177),(34,9961593119610983661583),(40,810742502202318983),(45,59847953106111429574983815),(47,18790817799),(49,1333121018260430853),(59,1032519373351505834276999733268),(62,18858000422),(68,609136020754362200886062203014),(71,1040433780048076967),(73,9335097462319832473764),(75,62870046294216368882516103),(86,77380587521266241387331744),(87,117661972979867),(92,252559716987521837668862337028),(105,230901804417072),(117,262466865186185465618499887131),(118,3137893),(120,75564874335441879278280851),(125,972894631594926228),(127,636377653938286083874718392489),(128,436884902009806879),(129,10551960999658288291871),(132,10478165009568131923988),(133,76170591758970140204089492),(140,9076770979996205637767),(151,1387155418031472676),(152,71335183677961894102401192),(153,304565289076457720656460890156),(154,9445746396616225054880),(155,180326282944580),(156,463926293265104934),(163,10920927390935567114248),(169,10773132750418941878276),(170,9150598493085333971064),(178,810742502202318980),(179,5704687647),(180,495449291633590334),(189,10847144907794660253702),(194,2941225),(196,1697916440059617321),(197,9445872513348709916853),(198,210014908588079),(199,193520556703775),(200,1477237308465479748),(201,15681065584774447800361),(207,126457663250575),(211,8597029514596345782420),(212,70427603671345663134802062),(213,56630687875110),(221,761166616981053492),(222,1580821747216007212),(226,262474118076930293647676858374),(229,1819512527936544812),(231,1531279404348096532),(232,102266259734690),(238,202315508588581),(240,8301904120267162320926),(241,10920927384338228887560),(242,60479716868155),(243,9445800424966601416864),(244,851279296895164548),(246,62871669742819887916654734),(252,1612459097813557295),(255,170427658133519),(257,58035007166108946034851892),(258,129359121261711106125381646),(259,77378373727310567179542673),(260,633901772789642016570379354272),(263,6936804533563708219540),(264,1878122546353291284),(270,175926222905385),(284,76473118411324069772697733),(285,869296994543485073),(287,1112492474403037348),(298,102266662445202),(300,626467786025566774630070681732),(301,15237470023728966729732),(316,2695489),(321,56631157571622),(334,519993997083117855829391270643054748680354),(337,1540401502701559815),(339,1130525566757953671),(340,35738289143858),(341,1153058409375654104),(347,419244493120719170420776521546878729469958),(354,77380587498735597457416340),(359,436900846740570182),(363,1657385141381111849),(367,1157518020081016917),(369,74357498236005667501695111),(379,66526292525118),(383,126457663250599),(385,6308945951),(389,35738289143861),(390,53332152950832),(394,9335169515514951745656),(398,80273342496835),(400,9150341731273872236564),(402,633901771793504319193440600224),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(416,14315123807345938309124),(420,116561924366468),(421,125358017388676),(428,495452590436966479),(430,99143944944950097314693188),(432,9445854497302006735029),(435,35738154827784),(436,126457663250566),(440,9445854487954815623337),(443,8120664117),(447,15053020595190753755202),(449,923326993851793540),(451,6912983127),(452,932334193106534532),(454,53332152950825),(455,986377388634980484),(456,210014103650369),(457,119860593524899),(460,14611406631727425896514),(461,8120868905),(463,1657385141381210181),(465,1932099771653791756),(469,1153060606586691772),(472,27717787713),(478,1612345298024800335),(481,27716673615),(482,1612345298024915023),(483,9445872513898734166197),(484,138554371571901),(499,2891817),(500,23623114829),(509,74659729681894428019957924),(515,188022797328471),(516,188022797295635),(522,981902380739747986),(525,5132071145749814730407088525484096),(529,9076770979996205965462),(531,196819494412375),(546,4058770140507771895876),(550,188022797295683),(553,14094924821460748320806),(557,999917878962077846),(560,18791178248),(572,1531276106215890964),(576,1139534415481462938),(579,9335178524913699397813),(580,13221855373),(581,9076798003793396162710),(599,138553499295951),(605,9335065929974743187652),(609,9187519006128716759137),(612,126455917699124),(624,53332152991809),(628,633883637721679606424112726175),(645,1945751858518409254),(647,8191327264457945768071),(649,32039855016569794759639046),(653,15237470025378234171396),(654,1603336999258103813),(655,4160913427),(657,9187347846801680384148),(660,128106796458149),(672,39036823601159),(674,1121523315305283753),(675,131407277514886),(676,5369282568),(677,2293801),(680,1071984270166769830),(682,1026939476591943827),(692,14094924821460748386366),(697,1720571877149687870),(698,549495785898303553),(699,32946955232168386186657838),(700,196820836606022),(704,980559736200540834082450784297),(705,1639370194458083372),(709,130307430383788),(710,138554371571884),(713,196819494387791),(720,16040902862),(721,16040706222),(722,14831755346),(723,196819494387759),(724,3137817),(737,227056064118822),(758,210021687181415),(759,1612356293946564646),(761,633901773859796389218060247225),(762,5192923327529889708911492072898728),(776,9076816018191838306482),(777,138555311210682),(798,454910296172298248),(806,1751936540138848260),(807,186923486978116),(808,1751958533056086060),(809,9076843046387410387110),(810,495455339148984400),(811,1823994134176776196),(812,1842008532686258180),(813,76171514145718916993065096),(814,3375145),(815,227055459901478),(816,11275468809),(817,18790817812),(818,3547445),(819,436900847075991583),(821,3481873),(822,3547409),(825,3449113),(827,3514649),(828,3547417),(829,3318043),(830,3416349),(831,62870636662092569238446220),(832,262463237744553761983627837444),(834,3514655),(835,3547423),(837,3252517),(839,9335169517714511872120),(841,20805115966),(843,3350823),(846,3449129),(847,3481897),(848,153937332576297),(849,3547433),(850,1769972931565568044),(851,128452426897000134244352014),(852,1783483730447679532),(853,14352044320389790793794),(854,1819512527466643500),(855,1842030525603495980),(856,14499618272979467206722),(857,14942340130748496445506),(862,8560320698775009263749),(865,187472437223460),(866,8120606761),(868,3449143),(871,8120967260),(872,80273342496875),(878,3547457),(879,1121518367436087446),(880,9335047913926496256052),(881,14462706768234515324934),(882,154489571754046),(886,1265571975343562822),(887,20871020552),(888,8120721449),(890,1445702215133593620),(891,756685010740740136),(892,14610298737421724516418),(893,93098061459272188368846852),(894,1945622115810689074),(895,1026900988382969956),(896,954843394345042004),(898,9187550532977523703905),(899,3449173),(901,3514709),(903,5050929127934815293999836757803145),(905,3449175),(906,1860114204955779159),(907,3514711),(910,1035947774888738918),(911,864771401797632064),(916,3514721),(917,138548264091780),(919,963850593599782998),(920,1035908187637710950),(921,1008886589873487968),(923,963862685744357416),(924,3481957),(927,9076870067985173766183),(929,3449191),(930,3481959),(933,32946918338680239438708780),(935,810728206269186100),(939,3481969),(940,12081062043),(943,1860053722890649650),(944,270245117116448776),(945,66524816048176),(946,51177427936563469212387987540404125700),(947,51177427936563469212387987541813526534),(950,66527701630993),(951,9335065929974743187604),(955,1117012568181407864),(956,274853518764904977228000968708),(957,25703202866),(958,7748182557097831983063236356874284),(959,9445872513899271258316),(965,170978420703280),(966,77380587534781988810170516),(970,1008928925903593630),(971,20804182047),(975,8412584580857035210768),(976,1540401502702059582),(979,24092491814),(984,70126147164367078200475797),(985,711649014467035166),(992,1657385141380980781),(995,71939646596776409890603142),(997,71335183677961896250147013),(999,1031430430090764457),(1001,609138741206458775317888958598),(1003,544968543817842708),(1004,74357498236005668575559814),(1006,1139534415213011092),(1008,9445872495206566863053),(1010,9224493560170953719986),(1012,15053034108739421585474),(1014,9187514495383337353363),(1015,1819512527936528430),(1017,66524480446484),(1018,9076770979995400183955),(1020,544991083806138388),(1025,2293813),(1032,188022998622278),(1037,66524816064572),(1044,4058770141607484588068),(1048,111230362923552012587769936),(1055,1657368647431487533),(1059,7221384601927126756510013881597956),(1061,7859141737249454235781),(1063,21542658055),(1064,18791178293),(1065,7221171720672784403016532962213989),(1067,123314344747336099095494722),(1068,20804280373),(1069,126037453499358650271760469),(1070,70126147164364328347664516),(1072,1116972980930379896),(1074,8117540287063797440645),(1080,1603336998386032676),(1087,53332488126472),(1093,74357129229057799958372487),(1098,8120967255),(1102,881501563282706316697627066372),(1106,933437620439589617611705565188),(1108,1333091880732491793),(1110,175926223011871),(1111,2891796),(1112,188022797295701),(1113,210013029818430),(1114,3416421),(1115,391858252256149545),(1116,68915560935102388437680260),(1117,51682885550100),(1118,51682885550088),(1119,1387155418836803634),(1120,169330495422517),(1121,3383639),(1122,227055460081702),(1123,14094443003379419758654),(1124,3383607),(1125,2547993),(1126,4161183764),(1127,5704761397),(1128,495452589698727998),(1129,14906365385720012906537),(1130,1071984270166614182),(1131,210014909030462),(1132,102265185853589),(1133,175926223011888),(1134,53332622516244),(1135,20804755518),(1136,23690199102),(1137,23019110462),(1138,188022797295667),(1139,77380587570808037050065044),(1140,20804255797),(1141,609138741206458775317888958597),(1142,3383679),(1143,51682885648446),(1144,169337474687026),(1145,202317521879057),(1146,194071185047614),(1147,1157564209166024768),(1148,141303955062848),(1149,1153060609405583580),(1150,1134995623226376222),(1151,869299742987010207),(1152,1612349146651205702),(1153,3137657),(1154,3800421128089903693855),(1155,846777897163571333),(1156,8120967262),(1157,77380439942792452984569952),(1158,9150310206077084893214),(1159,117661570228358),(1160,12950091770787864870978),(1161,15238055566999353483326),(1162,3137889),(1163,549495785898360912),(1164,226505905651792),(1165,74962182511230070920511590),(1166,1603336998251692068),(1167,3416405),(1168,626467786025566783426163703971),(1169,9445746396615621009568),(1170,194068164886588),(1171,56629211414569),(1172,9445872513899271258321),(1173,1724931989905834064),(1174,25692699239112873404039188),(1175,5132024103121443089840328007811204),(1176,1720563081526624343),(1177,5132024103121443089840328007811207),(1178,187473242849360),(1179,53332622753860),(1180,2531449),(1181,1153058409308528856),(1182,1720442134777831503),(1183,3137857),(1184,66524816064560),(1185,222655533981702),(1186,495447640419844144),(1187,35738288988198),(1188,633901773121805020831254225044),(1189,3023201),(1190,1112492474403037332),(1191,869296994543542434),(1192,92368640942129),(1193,21475369008),(1194,207263780880446),(1195,864777995578507317),(1196,169330495365156),(1197,9150589481488032718968),(1198,210563859578960),(1199,981901280825409620),(1200,238051180060713),(1201,1153060608666992819),(1202,262470492037476332793191841836),(1203,1153058408905760952),(1204,959370087072440467),(1205,69823657410009289765077124),(1206,1585328098240086065),(1207,5132014198391870860210784898973858),(1208,14094852755069543694398),(1209,1031444175731146949),(1210,77380587498732848208527522),(1211,1477236208819552297),(1212,154487893975120),(1213,210013633888318),(1214,28186255408),(1215,32039670540121858879045636),(1216,3416373),(1217,2793781),(1218,16040706225),(1219,2924885),(1220,30528992889958886600376340),(1221,1337625720956297257),(1222,9445854497302006636713),(1223,1153060607593250925),(1224,3449209),(1225,180326417072136),(1226,544989986912116756),(1227,495449289687285808),(1228,3383655),(1229,210013231210558),(1230,202317522141229),(1231,9335052421375286984858),(1232,1531270607113969684),(1233,70126220762169645747732615),(1234,210022760693822),(1235,15435694147),(1236,1720563080452825150),(1237,227055460081726),(1238,1265562078530912276),(1239,3481929),(1240,9335174021313602404500),(1241,30528956037008634526974032),(1242,138555311251631),(1243,34088082022438),(1244,21542453286),(1245,2547732),(1246,170428664791078),(1247,27491012255782),(1248,2793753),(1249,226503757905980),(1250,8560320698774472663204),(1251,1044961022799618212),(1252,53331011903508),(1253,2531625),(1254,2398355979150169522184),(1255,20804059167),(1256,1842030526073356337),(1257,35737483739174),(1258,436895897663053884),(1259,101716705206406),(1260,1387154318989631508),(1261,549495785898246175),(1262,180333128056902),(1263,11363649242107861958661),(1264,53332488675413),(1265,1878056575655444533),(1266,175926222913567),(1267,3449161),(1268,436900846270709768),(1269,436900846270726152),(1270,3137847),(1271,68010194889106355112902815),(1272,6510329897),(1273,2150190453584585897409895756611588),(1274,9298203974172413624516),(1275,76171071437359852419358856),(1276,42706581388693543860147165085721600169),(1277,1139514621721690274),(1278,1661854653530554376),(1279,77380587552798587014054061),(1280,76472970819351584565772492),(1281,193520556744784),(1282,544961945942671396),(1283,9335097462319832735908),(1284,633893309312739995191319216287),(1285,6510256136),(1286,5704785973),(1287,13209264933140576059430),(1288,170428463489062),(1289,67103426624814251081195662),(1290,194071990353982),(1291,12544222866021097775172),(1292,1603340847750471748),(1293,633901773269419509667948331221),(1294,1720431688813125663),(1295,53332018856004),(1296,9076843046387410083975),(1297,9335174015816044224660),(1298,9335160511064878760114),(1299,1531277205324841013),(1300,23623114846),(1301,56631359160407),(1302,1026926273861558336),(1303,11363649242107862130708),(1304,23623114844),(1305,1153058409375523029),(1306,21475369001),(1307,50583239688212),(1308,1121523864994226360),(1309,1661864000788856880),(1310,19931496456),(1311,26391030841364),(1312,8523404687681584226503),(1313,2433032),(1314,162730942472230),(1315,3514697),(1316,188023401275423),(1317,29058301960),(1318,180325276237865),(1319,193520556818449),(1320,4026966036),(1321,1531279404817883156),(1322,1531279404817883218),(1323,186923755470933),(1324,1787965337157812228),(1325,423386197755600916),(1326,1819630178432196661),(1327,9445602263833211363488),(1328,154487222845510),(1329,117658348167263),(1330,180324605132841),(1331,1026919676791791668),(1332,202317522018321),(1333,1612349146651058246),(1334,1139516820744904867),(1335,3547447),(1336,1860047126156468294),(1337,981897982156111924),(1338,436899746759081992),(1339,194070312558660),(1340,9076798002144061571207),(1341,180326417088553),(1342,103366442524835),(1343,633901773859710812576990797992),(1344,22078980104),(1345,32039854985043497655459884),(1346,2793492),(1347,9335097462319832539309),(1348,50583239802900),(1349,58337681405931764137058449),(1350,1477236208819634246),(1351,2629913),(1352,41543425797404741679896662700199133318),(1353,507957),(1354,6510313513),(1355,233653603672112),(1356,1139547610023649464),(1357,35738289045524),(1358,2293909),(1359,633901773859715317825550090421),(1360,1139534415213011077),(1361,180324604715016),(1362,18790916104),(1363,27649646686),(1364,238718270793089044),(1365,3726481021160122384392),(1366,18790645765),(1367,95668787273862),(1368,109413085282471),(1369,66498853138076352968785928),(1370,20804182054),(1371,210014909030494),(1372,3137895),(1373,9187514498681872752846),(1374,9445854497301537136824),(1375,1121523316177813670),(1376,1121520016703365304),(1377,74357239914028594649227462),(1378,9076811514592278274246),(1379,68010121075103512023670824),(1380,13135613059885548470292),(1381,9335065917328211648672),(1382,869298644079460514),(1383,2941257),(1384,66527231909929),(1385,7220787912409933663549492291813412),(1386,76471347307691621823561876),(1387,35738289045512),(1388,414377899525832712),(1389,43985162895368),(1390,16040648878),(1391,33551491928950896100589612),(1392,76170886956420412948971652),(1393,1121518367436087431),(1394,434207),(1395,210027525054511),(1396,1139547610023633080),(1397,5192923325414011220623765154676916),(1398,202317388111920),(1399,77379554490089513994952849),(1400,3023169),(1401,76472859994754359093379231),(1402,77379554463065167451390111),(1403,13134568224771730079753),(1404,74357461301979076927676551),(1405,1121523316177961144),(1406,59378191638545),(1407,77378373745326614956466321),(1408,66526292484127),(1409,66527366463575),(1410,66526762426450),(1411,1603389776018030628),(1412,9076843046387410583663),(1413,126458065182804),(1414,188023401275411),(1415,30528992813381748808515604),(1416,1022420481855627428),(1417,42540427871878387091561147708734701727),(1418,1022418282630906004),(1419,8781690634858913120422),(1420,9335174032859749687509),(1421,130303671771268),(1422,5030646720144367759429915038261287),(1423,9445602261633180622909),(1424,9187491977934352736390),(1425,4501501006575768682534),(1426,1044962115263848510),(1427,66527836299302),(1428,1153060608666992763),(1429,1139540462862303355),(1430,945897420524478472482460401743),(1431,138548129177641),(1432,954842291477291049),(1433,14228299911),(1434,74357719601440902302277839),(1435,1139516821281816738),(1436,633901773269419512416526049468),(1437,1130533264211607716),(1438,77380587570812985120686244),(1439,138553766617157),(1440,53332018757640),(1441,1032498819066746063026261762116),(1442,1130524467246309572),(1443,77380587620352029118365877),(1444,15384967400829514850324),(1445,1153058408234655928),(1446,8120705065),(1447,633901773084911518939671339176),(1448,1585447395251560456),(1449,9150553421901131186296),(1450,991273),(1451,626466576952146184164456439976),(1452,1139534415213011140),(1453,1657385142790520909),(1454,9261373529272213880982),(1455,75264192600716641195188359),(1456,633889380303826250389373829136),(1457,75264081708555524902273188),(1458,7121289988699581685929),(1459,210027525423135),(1460,196819494412358),(1461,175926223011881),(1462,25636462654),(1463,1612349146651181143),(1464,3023129),(1465,136349106503689),(1466,3547144),(1467,186922681647172),(1468,9445746396616225063007),(1469,1612349146651205719),(1470,436893148548300808),(1471,74960485212607560323203220),(1472,544961945942654984),(1473,2793783),(1474,9445854497301805408425),(1475,53332421550142),(1476,20804255763),(1477,23623114843),(1478,1139542110049312935),(1479,1153060605445120093),(1480,130307430523052),(1481,53332622876734),(1482,77380587498728999716487330),(1483,50583239639060),(1484,1153060608063275196),(1485,454892702778335252),(1486,981897982156210240),(1487,9076843046387410321519),(1488,210014103674911),(1489,484580037223544979833145699940831188074540),(1490,162730942472228),(1491,9445746396616224137297),(1492,1477236208819634217),(1493,1720563080654151745),(1494,202326045212752),(1495,193520556744781),(1496,20804149295),(1497,24696938576),(1498,1026940575633997924),(1499,154486081880105),(1500,153937332477957),(1501,29058547750),(1502,8120336392),(1503,991240),(1504,20804558910),(1505,1603340847884836932),(1506,29140413874196),(1507,77380587629359780612186300),(1508,262470492037476332790708486148),(1509,77380587498732848476881044),(1510,77380587498735597255950484),(1511,93700827863180148450312242),(1512,66526963794000),(1513,25636356155),(1514,2302073),(1515,990910129817288852),(1516,175934544551998),(1517,1153060609606778989),(1518,188023401275474),(1519,1603336999258398788),(1520,626472017376624855686883049556),(1521,29058670640),(1522,3514388),(1523,9298118379386046660742),(1524,991252),(1525,1220729),(1526,216195324518236168),(1527,743120329546825736),(1528,106115557138606),(1529,262463237486299344951694114820),(1530,626472017376354639708972285992),(1531,210014103388219),(1532,12080816263),(1533,195719848419405),(1534,180333263233032),(1535,981902380337037398),(1536,238048629997628),(1537,35738289143828),(1538,21542109192),(1539,9335047913926496157736),(1540,5369266184),(1541,4362584081),(1542,1477236207812411397),(1543,1333122117302255624),(1544,3407880),(1545,9335065932723052249140),(1546,2550390792),(1547,8412688192243149996164),(1548,210029672849439),(1549,1153060608666992827),(1550,495449291633590320),(1551,74357129233564152391516306),(1552,55528894382121),(1553,68916815471344631917691028),(1554,2941239),(1555,197366498344998),(1556,14942340134597927993410),(1557,14610298741271156064322),(1558,995342251456626696),(1559,5192923322692747408753945948192913),(1560,1121517267924459668),(1561,1878047778421571637),(1562,26391030841352),(1563,77380587629359780612186260),(1564,6913007703),(1565,53332622835720),(1566,5132058759699407531524040141357188),(1567,123159329734855),(1568,6174711870),(1569,27716730945),(1570,9335065932723455115348),(1571,74357498236005667501834374),(1572,175926223028271),(1573,609131789255712101700819615806),(1574,463906498968625160),(1575,9335083949870810767524),(1576,3579091739247865643028),(1577,1603336999258464292),(1578,549499634189058140),(1579,53198639737299335484866695),(1580,56631627358249),(1581,210014103412795),(1582,16040730798),(1583,15053002578593220976646),(1584,170428664791071),(1585,9076798002144061571143),(1586,130307430326404),(1587,170431214927879),(1588,51509735027119074660946957828498800644),(1589,991317),(1590,7674638256168252850309),(1591,186923352809557),(1592,8486529150700084412457),(1593,1044962118283829335),(1594,9335174032859279851704),(1595,2293777),(1596,633901773896644844117984641221),(1597,202315508867120),(1598,436900847076171858),(1599,188024743510103),(1600,8120885279),(1601,1603411766250586180),(1602,9335174032858675683512),(1603,1657384043010195473),(1604,609136020532996765652402487430),(1605,14094924821460748525630),(1606,495449291499372592),(1607,9335178527112722612397),(1608,202315508604967),(1609,1121526065091354820),(1610,111230362923552006816268357),(1611,9076770979996407218326),(1612,7859128219301800099880),(1613,549492487162134590),(1614,1121527164602982497),(1615,1153058409308528824),(1616,9335174015816044126392),(1617,210013029818447),(1618,4058747620860099223622),(1619,18858385495),(1620,3800484189481279455252),(1621,477902286077402023408285507729),(1622,56630687694865),(1623,22012264465),(1624,56630687957000),(1625,9445872506202488479932),(1626,6912925737),(1627,107606942218116409841975316),(1628,1603340847884836900),(1629,436900847076204631),(1630,1603336999258267693),(1631,153934379515921),(1632,911157118063833467322133741634),(1633,175934544551967),(1634,999917878961823879),(1635,999917878961578119),(1636,3088695),(1637,2547833),(1638,8255381566),(1639,8120680501),(1640,9224480049372071608498),(1641,126039962567322489535766569),(1642,20804280370),(1643,8276169015705129729179693307510850),(1644,202316515500080),(1645,532533),(1646,53332018757673),(1647,950360688592978068),(1648,53332018757652),(1649,3547156),(1650,16913465429),(1651,6510256196),(1652,75263934305763913476087968),(1653,990910679573217413),(1654,74357129229057803783684231),(1655,9076838540037728886919),(1656,71637304411861567680061588),(1657,616568497062355384218412236966),(1658,188572754436161),(1659,170979897286676),(1660,9335178538107838931125),(1661,210014103625815),(1662,3579051201351983210546),(1663,210014841978942),(1664,1013429776952729733),(1665,9445872513898734256301),(1666,3547189),(1667,991285),(1668,180325276221481),(1669,1022438075987951764),(1670,1612345298024448007),(1671,252559716987521837668862312452),(1672,29058670645),(1673,8120705084),(1674,210560839303228),(1675,12684566593),(1676,9445872513898733576257),(1677,1139547610426122409),(1678,68009715161149554038136982),(1679,1819630178432196668),(1680,202317522280496),(1681,8523368657784919343254),(1682,8560329707623531487365),(1683,1008926177124515936),(1684,262470492037476332790507159556),(1685,77380587539282838114705577),(1686,8120705077),(1687,77379554490087314904318097),(1688,202317387800623),(1689,98966181159044),(1690,549710667369995814319500083332),(1691,8560329705974398263431),(1692,119687567288493311217205314),(1693,1022646070758834469584167780356),(1694,8117526774614708363397),(1695,564568365803740094410720460841),(1696,2150098843603384418182525842767876),(1697,25636487227),(1698,20805312565),(1699,9076870068535266394151),(1700,193520556818524),(1701,574468863360720706075104714918),(1702,10920927384338698674184),(1703,9076870068535266394247),(1704,210014909087809),(1705,8120508436),(1706,74357424408491479600349390),(1707,202317052518448),(1708,56629009915912),(1709,6778789973),(1710,162734633517097),(1711,153936393183252),(1712,1319612968828518444),(1713,125358352932996),(1714,5192923325111779743195511311999145),(1715,1153060608667254845),(1716,4464571480832620167188),(1717,18790645767),(1718,25300377620),(1719,60479649800257),(1720,348490022194002397406834510204110974009504),(1721,1531279404348096565),(1722,2150158270771006118245676664365102),(1723,55531847458896),(1724,1387137825308483604),(1725,27716493365),(1726,76473819383094722090934476),(1727,9335083949869669654692),(1728,633901773084934052332917235897),(1729,1612349146650951721),(1730,1153058409308233897),(1731,139103723774005),(1732,1441203012411834389),(1733,1657384041869484073),(1734,138553096519884),(1735,981897982156013608),(1736,42540427879315699914566099890743976085),(1737,5192923325111779756711257459564693),(1738,14905446628856040955950),(1739,1008905279020638229),(1740,77380587534781988810170577),(1741,1040457421158785193),(1742,53199193144132843315757192),(1743,2293765),(1744,1139509668617052212),(1745,180333933264904),(1746,1657381293090275375),(1747,123156577591383),(1748,10000212009),(1749,633901773084911521688450408616),(1750,1477237308465381417),(1751,1842018981268070406),(1752,210014908694575),(1756,75264155684703894810968198),(1759,495449291499110417),(1760,63473111505261096012766156720611336198),(1761,1153058409308160169),(1762,9335097462319832473769),(1763,9150598490336890331256),(1765,77379997225459182223335584),(1768,1657385143259996197),(1770,70126220762169095992148113),(1772,1112516666678870180),(1773,5071218964876397398796687138766994),(1775,9187586560124268249257),(1777,193520556802065),(1779,154487088447541),(1780,197369250168894),(1781,9445854497301805334697),(1782,9445854487955084083369),(1783,77682819079699906169593920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fba6d9c1e70b15 0x181c5ed4db58442 0x36de2bd852c97b7 0x170a5a2cb450c51) (w 0x29f43e64dbb82e6 0x2c9e0b98b2694fb 0x363a6dec3871019 0x17143068c9919de)) (q (w 0x1f243148949172a 0x2f6c5764dc98a1a 0x1d5c3b488ed156e 0x2a744294bdb8ee2) (w 0xc0e2658302953b 0x198a593c591164d 0x88c17d4dcd8162 0xb5462442238576))) (q (q (w 0x312668f87ef05ab 0xd3c4234dcf8d66 0x375e3f78d1e9ba7 0x347a5e7c34d179d) (w 0x373a6cac6b31b2a 0xdbc2254ddd87d2 0x29641f48d3909d6 0x2eaa1b7c01f0166)) (q (w 0x14f25d5c8c311da 0xdba221c5bd0886 0x394070844b0086 0x23410c436f889a) (w 0x378601485169a73 0x238c337856d06dd 0xb6438a8d6f11c2 0xffc5ee436f8972)))) (q (q (q (w 0xde41978da90876 0x230c523847100de 0x17ac1a987690ee6 0x225440485e10882) (w 0x238e32b87ee88e3 0x11c644a8471110d 0x202a0f0c1e10ffd 0x178c3b48999084e)) (q (w 0x37c625883869bcb 0x141c1f08bad0be9 0x12c45b781e10a02 0x37941c385911492) (w 0x1dc446189990eae 0x1ffc2f186430ed2 0x129c2f08565101a 0x109c41c45f588e2))) (q (q (w 0x12c43cf85009be7 0xfcc1c384271492 0xd4c6f98a4d07c2 0x1da44cc88c3094e) (w 0x1e7e2f28773148e 0x1e7c4128cd31121 0x11c425385e50ed6 0x7412c479f8bea)) (q (w 0x15bc283817506fe 0xe5c1e18b6f0a86 0x36b45868a4d065e 0x266446186f106a6) (w 0x164467d8773148e 0x762f5876911da 0x1e7c00e86c51049 0x5d62fa85e10aca))))) (q (q (q (q (w 0x2664213801d1071 0x190c41d85eb0ed2 0x17842b285f502ea 0x2c9c6f2401d88e2) (w 0x1eac168811e82eb 0x22c31b84b103c2 0x2e542c883871492 0x129c3e48d8f1932)) (q (w 0x161c06580fd1b52 0x181c0ba89490b0a 0xb1c659860d0c1e 0x17ac3b488ed1186) (w 0x11c400e84a7090e 0x22446e688528117 0x1dac45a87750cf2 0x11c4253880d0bd6))) (q (q (w 0x5d46e6894882eb 0x1dd433c808b101a 0x11c425382c70bd6 0x49c280401d803a) (w 0xe1c52484b10f5e 0x29341f083f30f26 0x1da43b988c3148e 0x1ffc41d83530bd6)) (q (w 0x7623884a7003a 0x190c3ff8b271075 0x28ba00ec471003a 0xb6446b408b8162) (w 0x26642c88b6f0b6e 0x742f5876911da 0x745aa880c803b 0x5d64a187ee803b)))) (q (q (q (w 0x1d5c5ed8ba70b65 0x7862f585910ee2 0x2bb212cca6d0f99 0x1946064397844e) (w 0x3844a18dd688e3 0x26644768c8a8adf 0x190c69545f58b22 0x29c4319844a8d8b)) (q (w 0x17ac3b489551186 0x2f401046f186a6 0x2a744124021830e 0x129c00e86430042) (w 0x1dd433c8895110e 0x22442f1876b116a 0x4141d1479f8de2 0x130468f86f9020e))) (q (q (w 0x184423865714b2 0x384072801f0166 0x226c42a81058786 0x1e7c41d88c31122) (w 0x1dcc36e8679116a 0x178c3ba876b0ed2 0x8441243a38de2 0x221c1d184a70d8a)) (q (w 0x7600e88950de2 0xb642b78ccd1b61 0x226c42a80e500c2 0x1da436e867911da) (w 0x20ec010c5eb0eea 0x22a200ec6f1003a 0xf6408f43a38456 0x5ac168855707ba)))))) (q (q (q (q (q (w 0x93c13f827d01fa 0x172c12185d504a2 0x9f41218b648f3f 0x2a2a423c2d111fe) (w 0x31dc3ce4853847a 0x32043dc884710a6 0xa143ba8a6f0cf2 0x369c01285e3058e)) (q (w 0x22543f1801d106e 0x22a6012801c908f 0x2292524cdd30895 0x38417c80bb15ce) (w 0x7429b82d91712 0x19e453786dd030e 0x211c3b488ed0eea 0x244a423c5e51b4e))) (q (q (w 0x2a2e3b4891385b2 0x10f254ecc770f1d 0x7ac2e7858b0756 0xb1c5e684870c5a) (w 0x1ffa0f5c4a70c86 0x19e445481eb0a96 0x2d9642385eb0eea 0x297c67782ed1ae1)) (q (w 0x2d965f58b64974f 0x2ab64a18aad0cad 0x4144054bcd9892 0x1da45aa88c3101e) (w 0x1dd433c86dd0ee6 0x142f5876b116a 0x2c4671410596ca 0x18cc2cc88a496cb)))) (q (q (q (w 0xa8c12d865919ae 0x2fa4072801f0166 0x230c3ba867914de 0x1d5c3b483c311da) (w 0x7429b85e30ee2 0x7ac41c883d105e 0x211c4548105030e 0x1a5c0018658914b)) (q (w 0x19412d863319ae 0x29bc6b480e30546 0x23b446187750cf2 0x1dc43ab87690786) (w 0xd3417b40038bc6 0xc4c16882150aae 0x1624047894f172a 0x18b45cc8b470c1e))) (q (q (w 0xb1c14284871aca 0x129c00e864304b2 0x4144548257108e 0x20f400188388547) (w 0x229405882a3105e 0x4140c3801d0a6e 0xa8e53687d08007 0x6d234bca8b0bd5)) (q (w 0x1a92452c1b104ce 0xabc34888db044e 0x15b410081a702f6 0x33fc02382430496) (w 0xb6417b828104fa 0x22a400e85371226 0x29bc36e8105030e 0x17ac3b488ed0eea))))) (q (q (q (q (w 0x18aa001cbeb0006 0x4162e885d719e2 0x18ac0d3c52b04e9 0xbde5aa87fe8403) (w 0x22a42538949058e 0x9c2295c003108e 0xbda082cb7f020a 0xbde423852b0c86)) (q (w 0x3722295cd530ffd 0x16142c385eb1ada 0x14ac32182c70c5a 0x22a425382f70162) (w 0xbde00e8003108e 0xa4c08282af1a26 0xbbc45484a70bc2 0x2fac001884705ee))) (q (q (w 0x26c02e8da2820b 0x8cc0938081114a 0x23c2448c770f26 0xbde19782c313f6) (w 0x2354295c20d0361 0x1c7c04781d11442 0x1a462e58251049e 0x291c60c82f70f5d)) (q (w 0x1dcc33c88c311da 0x8042f187750ed2 0x366c286855b1b8a 0x1a445f582a30d8a) (w 0x371469282a30836 0x57462784a70d8a 0x414454855b0a1a 0x80600e8003108e)))) (q (q (q (w 0x414100855b0d2d 0xe1a001c01d0006 0x20ea00ec89f1bde 0x1904082c4b9070e) (w 0xe1a00ec01d11ee 0x1104404880d0e6e 0x91465a8c708403 0x32d43fe42f78402)) (q (w 0x1ad217bc2f7104a 0x6140cb441b8ca2 0x17cc2fe4185884e 0x2ba2348c46b15d2) (w 0x138c4098bf50be6 0x334c3a04697894e 0xc44b84a7084e 0xc00086970d22))) (q (q (w 0x1bc0c24691894e 0x225c40982290296 0x158c348863f003a 0x2c620c2c2f70006) (w 0x18fc57485f30ac6 0xc0c2889f0be7 0x20aa0c2c2f7094e 0xbdc25381850be6)) (q (w 0x309413e41858006 0x80217bc5c10886 0x1b6c6e74201996a 0x12dc25986770666) (w 0x20ec61d80e51812 0x6140378a7f07de 0x226c42a8003113e 0x8044068891110e))))))) (q (q (q (q (q (q (w 0x110c1c6801c8887 0xc1008887101a 0x15d467a8c7e803b 0xb4c4b242018972) (w 0x227c65a881285a7 0x364c3c6438d8006 0xe342358ae90887 0x2caa0c2c01d030a)) (q (w 0x72c1798637055e 0xf942bd857f0d66 0xb5c2d78cfb07d6 0x1d1436e87510f0a) (w 0x164421387491332 0x204c44f88410452 0x190c42f88a3112e 0x7425381850c7e))) (q (q (w 0x329c072401d8006 0x13ac38a8720830b 0xe3625c81cb87de 0xc446801d0ace) (w 0x1c8445a8d3a8aeb 0x27a4275833b0e46 0x1fbc17a469180de 0x362c28a81968d2f)) (q (w 0x1a7c1f782291326 0x2b5a28ac757135e 0x1bc11486b585b2 0x2462423c8090d8b) (w 0x1941f787370a36 0x14dc220818500de 0x1a420c2c847003a 0x20e441e84b907de)))) (q (q (q (w 0x190428dc7ff105e 0x146a348c1850aea 0x1a440c2802514fe 0x9228dc01d0aea) (w 0x146c47b883714fe 0x61600e8575030a 0x2ba40138d930049 0x61400e863f08d6)) (q (w 0xb44349829c804f 0x23244768b9503ce 0x1f0c486866f174e 0x1fdc42083210cc6) (w 0xc5cc80251026 0xa4a0f3c6290b8a 0x218465981e705de 0x2c406580cd04d2))) (q (q (w 0xc01284a709c6 0xa761d5858a83cf 0x6140f381eb0525 0x9c00e80250ace) (w 0x7ae33980e483cf 0x2104157822906cd 0x1bc0f38b57169e 0x614253801d004a)) (q (w 0x7601380031026 0x1bc00186b51081 0xc40988410452 0x614013801d0c86) (w 0x6161998964803b 0x26220f3c3ef1765 0x52c19b8b0f0b82 0x102c23284588527))))) (q (q (q (q (w 0x146e24c886e8643 0x33022bac9d9083d 0xae408046918eae 0x1a4e0b68d408203) (w 0x91405a80c104fe 0xb940bb8b22816b 0x153c558854c8183 0x2a415080f68d6b)) (q (w 0xe2c1fe41118222 0x49c27d8847870a 0x2ef242ac4a109fe 0x441b448a580d6) (w 0xa8408880f708b6 0x2a406c40f78c52 0x3dc2ef848b14f2 0xe2c054c4110902))) (q (q (w 0x128427f88550c1a 0x1b74661862881ef 0x20d43db85e30eea 0xff409580a90002) (w 0x13ec30683850716 0x2a642a84a109fe 0x16b43ae86dd1159 0x24ec41a887b0b22)) (q (w 0x7bc1fe858b0256 0x18a431282af0af6 0xe2c07b88810f6e 0xf8427f860d070a) (w 0x442a84a109f6 0xc41a40a98152 0xb0c46c41119066 0x10343b7881f091a)))) (q (q (q (w 0x22a6250860d0006 0x22a43da8b0110cd 0x4ac088860d0c52 0x13fc27d8855108e) (w 0x341c05480f70942 0x123415088d8908f 0x1284306840d0ede 0x201411489048543)) (q (w 0x20cc49d855f10da 0x17f463a83071252 0x18a415784ff09f6 0x1c4c3c389709153) (w 0xd4c08786830d0a 0x21b407482e70996 0x22a42e485db091a 0xa843da886710e6))) (q (q (w 0x183407b88470c52 0x2a605488550942 0x18a4074c2af0fe5 0x1284306881f017a) (w 0xa86683881c81ef 0x346207bc0f70006 0x121c088860d0942 0x3de30684a101ee)) (q (w 0x1a1607280610add 0x346441983c70541 0x128430680f708ca 0x32dc41140f78152) (w 0x5042ec42a194ce 0xb243164713827e 0x2074000881e908f 0x22a61158a3e90ab)))))) (q (q (q (q (q (w 0x1c0246ac06b0f31 0x18a246cc0030002 0x43ed48db860e 0x32c2489c7df120b) (w 0x33c3b7494987e6 0x25c620584651542 0x262600b87df0fb6 0x18b24f4c8b51785)) (q (w 0x23545de4a6d8b0a 0x2a2e19b8bc294ff 0x18b4210857b1431 0xa8250cc91f116a) (w 0x1de48f88b500ee 0xa865ff800112bd 0x177c22c85d30aad 0xf2c00a83689563))) (q (q (w 0xe4c1938b5895af 0x34044af80150032 0x13546974b0187f2 0x2cae26880a89647) (w 0x2d3e22f84d701b1 0x18945abc5c516b9 0x2dfe00480d896bb 0x2e9e25e85970c75)) (q (w 0x30c07380230849 0x1c8c48f872d0cf2 0x5e41ad81aa9767 0x2e246cf865886b7) (w 0x1b4c36b88c90ce6 0x14c401881b09787 0x4ac04e4bdb82be 0x14342ac854c813b)))) (q (q (q (w 0xb040784bf58bb6 0x72412040f18c1e 0x129421b4c0d8386 0x179c6648bb0984b) (w 0x10434049419282 0xa046cf80e50496 0x2e2433c894104fa 0x1a062f3877514de)) (q (w 0x1162481c90315cd 0x11624a0c5cb0bae 0x44261dc3290656 0x134c07b4c7198d6) (w 0x1abc3a6858281ef 0xfb61f68b5a89a7 0x3922c1c5590a61 0xc44fb474d91aa))) (q (q (w 0x2d6e1f9879c93ef 0x31de000800310d1 0x83e1428acd041d 0x73a63fc03d100d) (w 0x154a149c2930b7a 0x1eb2640c13d0282 0xc42a4c8b982a 0x2d5437b4ca7903e)) (q (w 0x2ba454c89129963 0x32de2c887309227 0x2c5e0a0813d162d 0x2afa661c55f0fcd) (w 0x130e0e3813d0986 0x33ca669c2290ded 0x4c3ec4ce38ab2 0x133a3ecc141027a))))) (q (q (q (q (w 0xfe427e49119222 0xef41a8837299df 0x33c62c28532877b 0x30ca679c4110725) (w 0xd5c52c4c338572 0x5e41ab854299f7 0x3466202841e9a03 0xda2631c4b118c5)) (q (w 0xb1c53e4d1f8796 0x330c3e44d2f8f9a 0x271a661cd831202 0x1d724e3c1410276) (w 0x2dd603782d716ea 0x2ae62c98ab9174d 0x34ee393899b1bb9 0x1fc43ea86d90f0a))) (q (q (w 0x157c3fb4d4185b2 0x1fa43f38bd10a5e 0x266c5fb86af0aee 0x1f540a0813b12f6) (w 0x35962bd85910fe2 0x36543e6828914f9 0xabc3fb83a108ee 0xbd42f18a3109d6)) (q (w 0x1e1c36e89910e52 0x89c6b287890f06 0x35043ab8d210b5a 0x1f2416c87f10faa) (w 0x29f61f7859116ea 0x2ae655c85b7122d 0x265c1108a7d097a 0x29f61f782d90b22)))) (q (q (q (w 0x271e29789c70b19 0x29ec13cc27905f1 0x1acc3f74b758452 0x12f424d87f10faa) (w 0x11dc36e82f90442 0x17ac48486cf0eea 0x33cc61e481b9036 0x177c61ec55706be)) (q (w 0x164425c87eb0e5e 0x4c00680170b1e 0x30f2679c141027a 0x4f4009800d002e) (w 0x334c4cb4c3d8282 0x3453e873099a7 0x1bda53ec013002e 0x155c2ae834d16ea))) (q (q (w 0x4c00680170a9e 0x334a5bac141027a 0x4c00680170aba 0x334c56e8c8099a7) (w 0x177453e8b750b1e 0x3400b84b90e5e 0x206c3fb81c70026 0x176c4d28b7494fb)) (q (w 0x26944bd8730934b 0x29f4275872111da 0xfbc009800d002e 0x206e16c881b0fee) (w 0x24224d2cc390e61 0x178c4304a7d897e 0x9e013890496eb 0x1fda482c8c3154d)))))))) (q (q (q (q (q (q (q (w 0x5c46c801d1b72 0x50409e8013001a 0xd4c3f587fb0882 0x2414458844b0e02) (w 0x4c00680170a22 0x130c51587309163 0x1f9c009800d002e 0x7044e348b19162)) (q (w 0x1fea482c1410276 0x22c44e3c86111b2 0x22c6009800d002e 0x16141a689dd0a65) (w 0x106e20d822e93bb 0x1f341438d2f0ff5 0x24243fb881b0fa2 0x2afc6dd87309457))) (q (q (w 0x3400b8a7b069a 0x1f22669c13d0026 0x19046698d41970a 0x1c8439289e70ff6) (w 0x206c3e883ef09ca 0x34458872f0bba 0x24243fb8013002e 0x1264618870099a7)) (q (w 0x22c4397848f019e 0x1fdc0098017001a 0x334c51582571212 0xfbc6bb87da99a7) (w 0x3400b8cd30dfe 0x33c6184d658026 0x35a6006801704ae 0x12ac1a580cf0875)))) (q (q (q (w 0x119c2058d690ff6 0x1cbc48487f71aca 0x334c51582571162 0x22c6009800d002e) (w 0x184a515ccb50ded 0x177455d87130716 0x32c2669c40b039a 0x30f456e8c810ab6)) (q (w 0x71c26185df10c2 0x1fec0a0813b189e 0x3445884b90e5e 0x28c2640c013002e) (w 0x1d5c66085ad0742 0x17ac3b987710e52 0x12d428883ef0faa 0x1cc42c888b1097a))) (q (q (w 0x4c00680171902 0x330c5678a7a9963 0x11642af834d0dee 0x177423386411466) (w 0x1cc42c88cb10fee 0x12e4397840b1902 0x1f44009800d002e 0x1fec45884b11036)) (q (w 0x2d2c14585629903 0x15da658c6411466 0x1d5c2d385ad1a86 0x1da43b8899911da) (w 0x164465888610bca 0xfbc3ea87310a12 0x12e439784bd096a 0x22c43fd8c810dfe))))) (q (q (q (q (w 0x3400b881b0fa2 0xb942bb4cb18026 0x330e31b85ad05c2 0x1a54508804102f5) (w 0x30a41bd818704b2 0x153c1ca834d0ace 0x16643198c3d0aae 0x291c3ab8cc30b1e)) (q (w 0x1dcc3b88a6f11da 0x17842f287750ed2 0x1fc43ea8141027a 0x1bfc25e84b507de) (w 0x1c4c30385371902 0x1cbc2058cb10bbe 0x22c440d87d10972 0x1fec0098017001a))) (q (q (w 0x30f42558d688083 0x11641438add0e9e 0x1fdc23386411696 0x102c65885df0082) (w 0x5c3fd84b90e5e 0x1f440e38013001a 0x10645884b11036 0x1bfa0bdc0c50525)) (q (w 0x343ed82939aee 0x1041f78013002e 0x17740378d408d2b 0x277461e4a118c82) (w 0x16443f585df0aae 0x291c3ab8cc10b1e 0x21842f487730ee2 0x439784bd1422)))) (q (q (q (w 0x5c23b84970ff6 0x4f409d8013001a 0x1f441f787d50282 0x1043ed88b11036) (w 0xfbc5e886950a22 0x2f46474874e93bb 0x3400b89dd10c1 0x157c3e449dd8026)) (q (w 0x2846508890500de 0x24142af806f0ded 0x277450887df0002 0x1f44009800d002e) (w 0x1a5402087db1036 0x1cc42af8a2a93bb 0x3400b84c3120a 0x31ac43044c38026))) (q (q (w 0x3400b80010986 0x1a5402087db0026 0x61c37d82588987 0x1a2c2c78b170aca) (w 0x12d429886f91982 0xce41a683bf0ff6 0xdf41bd832f0662 0x1dc43328a470eae)) (q (w 0x21842f487750ee6 0x1fc43ea81410276 0x22c440d87d107de 0x1a5428880410fb6) (w 0x34261872f13ba 0x38a12cc013002e 0x19e44cc8d011b5e 0x33cc2d6875d0ea2)))))) (q (q (q (q (q (w 0x4ec299857b0b0a 0x1f6c1f787d50282 0x22c434a89dd0082 0x1f6c1978b408987) (w 0xdf2345c9dd0082 0x1d541bf89e70662 0x1fc43ea85ad0986 0x277402087db07de)) (q (w 0x33cc2bd84bd096a 0x1cc445885330b0a 0x4ec34585310ab2 0x5c34a82590282) (w 0x1063fd8013001a 0x34ba12cc7f30e9d 0x2fb2261c257050e 0x1e2c13e468b8452))) (q (q (w 0x1e2e32482aa8d2b 0x1043f189130ff5 0x52c361817a8fe7 0x11ac6c087fa82f7) (w 0x1d3c37b817b0e02 0x1bfc3f982870516 0x1914009800d002e 0x37b2361c0410fc6)) (q (w 0x134430947f38516 0x102c38981cd19a6 0x2d2c14389890bba 0x1fcc37b8cb50e5e) (w 0x105c235893b0e62 0x1b0c02087e30c8a 0x73600b8013001a 0x2d5c2c284a90c49)))) (q (q (q (w 0x135406c83690726 0x2cac009801709ae 0x206e46d84fe8e27 0x347c458c12915e9) (w 0x236e22e845901b2 0x123c20f8bbb0e19 0x236c2e783ff1036 0x17ec2f881730e26)) (q (w 0x248439786f7048a 0x405f828b0e9e 0x19140a089130986 0x1b0c39880410fc6) (w 0x1f6c00b8013001a 0x2c820e6c7fb039a 0x2afc49d87d906be 0x1b0c0e685db0ab2))) (q (q (w 0x1f8c09e80130c8a 0x176c67141cd8082 0x50409e86528987 0x13fa2f8c5db038e) (w 0x9e453245fb874e 0x5c38f8229066e 0x33a13cc013001a 0x9e43808a230886)) (q (w 0x244c31f8c3d05b2 0x1c7c1a685470ff6 0x157437b85db039a 0x11a426186ff0be2) (w 0x5040e380410fc6 0x4c0068017027a 0x1f6c1ff85a484f3 0x1354190845909f6))))) (q (q (q (q (w 0x18fc0e385a318ba 0x5042ed855708d2 0x1f8c13c87fb027a 0x36e401342798082) (w 0x4f400984c30ff6 0x9e43ef81c70282 0x30dc1348bc6804f 0x9e6235863f0886)) (q (w 0x3400b80cf186d 0x1fec48982790c7e 0x1e32221c0410fc6 0x9e422180cf819e) (w 0x18fc489800d002e 0x1043f1846b0ff6 0x32cc14e8b4484f3 0x283438f429d894e))) (q (q (w 0x1d3c13c87db039a 0x110e00b800d0026 0x9d415789b905e1 0xb640b9822901a2) (w 0x9e422182890dee 0x9c39887fb1226 0x4fc00b81cd0e3e 0x1f8c09d8013001a)) (q (w 0x129c0f040278082 0xabc13a80d108ca 0x1f8c09d813f0ec6 0x218446c872f0082) (w 0x4c00b800d004e 0x1c4c1fb84fa839b 0x2d6414e8b2b12e6 0x9d40688465094e)))) (q (q (q (w 0x3409f80170382 0x344c43041e18276 0x6c68b81e084f3 0x1f8c29b81cd045a) (w 0x218446c872f0082 0x3400b8013004e 0x340138278839b 0x154a0f0c013002e)) (q (w 0x2cac59c897306be 0x3442328b59053a 0x177c0f082af04ea 0x4fc0e081cd0fd6) (w 0x1f8c0a0813d0276 0x218446c872f0082 0x4c00b800d004e 0x1bdc6d48274827b))) (q (q (w 0x4f43e882a317e2 0x21840e3813b027e 0x4c00b800d004e 0x9c5f48860827b) (w 0x2c40098017001a 0x345c09d813f04ea 0x1f8c09e86430e3e 0x4c01388610082)) (q (w 0x4f63fd800d002e 0x9f209fc3e512fd 0x9c4e341c185ce 0x7360098017001a) (w 0x33a0f0c923121d 0x263c28b427988ca 0xabc21285bd091e 0x23040628337039e))))))) (q (q (q (q (q (q (w 0x1d3c28882790fb6 0x9e600b8013001a 0x18b429984a90691 0xedc5418cce853b) (w 0x10941c984030662 0x1f5424784a1083e 0x3143b5891f0fe2 0x1994460895903b6)) (q (w 0x32da151c5e50eea 0x31742e285ad187a 0xa8c280862907c2 0xabc14e857b0b0a) (w 0x50409d87db1182 0x135c3b88757038e 0x1f9c53787970f52 0x1dac48f88b504f2))) (q (q (w 0x1cbc2f287750cca 0x9c430874f039a 0x4f40098017001a 0x190c4b880410fc6) (w 0x1e5c3d481290ff6 0x1dd453780410fc6 0x1cbc09e874f0bca 0x340138861039a)) (q (w 0x1c7a020c013002e 0x218409e874f1a5a 0x4c00b800d004e 0x11a422c400d8082) (w 0x155c39840178bba 0x163c2c8802782d6 0xca41968cff0502 0x163c0134041801a)))) (q (q (q (w 0xcb44a2865f12f6 0x1b4c476800d0652 0x2e2013c2d905f2 0x36c414080e51b3e) (w 0x2324476867311ae 0x1b4c36b85bb049a 0x2e616c82f90d2a 0x2e2413e806117e5)) (q (w 0x19cc36480e51b3e 0x1b5c3928ddc8277 0x2e411382210276 0x5c69384b5097a) (w 0xe3c18e86d10962 0xcac1c183890652 0x4f636282d9001a 0x163c398855d0a99))) (q (q (w 0xca4196863b12f6 0x4ec3c14141801a 0x9c11382210282 0xb6436286f7027a) (w 0x9e18e86d10bba 0x89c340413d96ea 0x1dd436e814185f2 0x1b4416c813d038f)) (q (w 0x9e0138861063a 0x76409ec59312c9 0x16b40fe85b70536 0x16442e185b3156e) (w 0x8ba0e6c8ed1332 0x1adc3f481871bc6 0x14b435286af0aca 0x16b45da857b03b2))))) (q (q (q (q (w 0xcb41f78d211986 0xc9c1c7831d0da2 0x164400683830712 0x1dcc394876911da) (w 0x1cc42f587710eae 0x7f625e84b510c2 0x29341bd806b045d 0x2a0c35283bf0d6e)) (q (w 0x16b42d983a103b2 0x291c2c882e505c2 0x17ac3b887570ee6 0xf94488427988ee) (w 0xb9c23b827907d6 0x2dc061865684f3 0x38c1b6853c8537 0xa7605f8425132a))) (q (q (w 0xa743808b590e55 0x9e433c891f1332 0x1dd43b587691a4e 0xc7436885e303fa) (w 0xe240138441064e 0xb941708383071e 0x1cc42c885dd10c2 0x7f600686310bbe)) (q (w 0x1d3c13cc0c517d1 0x4a45ac8acb0e02 0xe24193838f1a4e 0x139214ec72b0706) (w 0xfbc2d681cd0742 0x2adc37b8609053a 0x23b46dd87290eae 0x178c3b487730ee2)))) (q (q (q (w 0xb9c2c887b303fa 0x17742ef88610e62 0x9c5ce831d0da2 0x341c1838f0712) (w 0x378c25e87e8839b 0x2c9c11741fd949e 0x1a9435786b703fa 0xfbc69085ad03b2)) (q (w 0x1dc43ab87730e52 0x1bda151c5910bc6 0x1b441518b27053a 0xe240138b9d063a) (w 0xb840068383071e 0xa7617387b305ca 0x5ac18b89850aad 0x914460827f055e))) (q (q (w 0xcb43218acb0e9e 0x341c483290e56 0xa8e2f187750cca 0xa8c37b806f08c1) (w 0x135c19081290e02 0x9c5ce83291a4e 0x341c1838f0712 0x1dd433c81cd05a2)) (q (w 0xa8e17387b30bc6 0x156c37b8b5510c1 0x84c2d142f18ab2 0x159a190c5530a9a) (w 0x22a1b6c4d7002e 0x1a6c233843b1302 0x1bc0bd81e30e02 0x2d2045c2450dee)))))) (q (q (q (q (q (w 0x28143ba822514de 0x22c43085e50ff2 0x349c01e874f0296 0xb8417387b306da) (w 0xc74368817f0dee 0xcac1c18327071e 0xc8417886ff0882 0x341948389039a)) (q (w 0x9da045c16b065a 0x2c455a874f159a 0xe3c1c48027173a 0x6a05ac00d0706) (w 0x9621b6c853114a 0x2d41b682af159a 0x21842f1877514de 0x15740cd81a30f66))) (q (q (w 0x9c5ce8aaf05ce 0xc841688383071e 0x341948389039a 0x22e045816b065a) (w 0x8ba05ac4670875 0x1a9435786b703fa 0x34840cdc5ad03b2 0x61c15183ef0347)) (q (w 0x163c013831d0da2 0x22c2ab85a303ea 0x1ca43ba8a6f05c2 0x17943b887570ee6) (w 0x341948389039a 0x2b4437b41fd865a 0xbc437f886103fa 0xca41c481cd0642)))) (q (q (q (w 0x1bda0fec32d001a 0x9140fe855d1842 0xca419082f10dfe 0x341c4832d039a) (w 0x1bdc5608d3e83fb 0x966220855d050e 0xfbc69082e10335 0x1dc43948757007a)) (q (w 0xc7436885e50ee6 0x168c0fa858f0882 0x1d3c12c88610aae 0xc84178808b03fa) (w 0x2e740e6832d0652 0xe3c1c48383004e 0x3324151408b801a 0x1d3c12c88610bce))) (q (q (w 0xca419082f103fa 0x9c5ce81cd065a 0x341c783890706 0xa1c560408b8116) (w 0x9c5ce85650337 0x341c1838f0712 0xa7439841fd8116 0x19141b042598116)) (q (w 0x2e740fe82590eee 0xe0c1c78389004e 0x21820fec1cd001a 0x7f41428ac1053a) (w 0xe3c1c48027173a 0x22c398800d0706 0x12f40ec8a8283fb 0x16b42d984770742))))) (q (q (q (q (w 0x1ca43ab8de3149e 0x16442f587730ee2 0x35dc380429d87ea 0x1ddc6f58b4b0dfe) (w 0x81c00d83f5053a 0x1b4414282e70f66 0x7340138b9d063a 0x7f4693808b0e62)) (q (w 0x341c783830712 0xfbc1158b7c8547 0xa1c103801b00de 0x7f46938027173a) (w 0x341c783830712 0xb9c3d982a30dee 0xbc4593886085e3 0x22c39882a30dee))) (q (q (w 0xbc61f789da8547 0x32ac1428b270ded 0x6c163860f06db 0x1b442f0829d0c8e) (w 0xb440138b9d063a 0x7f4693808b0e62 0x341c783830712 0xe4e17387b30546)) (q (w 0x1ddc221c6410e55 0xcac19685d90726 0xe240e68027173a 0xa8c006838f0706) (w 0x9c2218b9c8727 0x341c783830712 0xdb400d44438546 0x2184323829d058e)))) (q (q (q (w 0x1ecc1c9824f0886 0xc7436882a305ce 0x1cc41688027173a 0xe240fe8d270116) (w 0x6e006838f0706 0x1bda0fec8510e01 0x189c2c58b851b76 0x176412a81c30582)) (q (w 0x1cac3208ab70c0e 0x2e74195832d0962 0x22c39881cd004e 0xe2412c87770036) (w 0x23b40068383071e 0x157c32089f48387 0xfbc37b8293170a 0x349c13f870102e6))) (q (q (w 0x70c61d801708ce 0xca4193832d1192 0x7340138b9d0656 0x9643bb808b0e62) (w 0x341c1838f0712 0x70e00d874f048a 0x3461d846703f9 0x7f42588aa683fb)) (q (w 0x2e741458ac11a4e 0x6c3a781cd004e 0xe3c1c482590eee 0x70c337800d0706) (w 0x29bc3a2850a83fb 0x1a8438042938d96 0xa4a14ecc3b08ce 0x5cc55a829d0962))))))))) (q (q (q (q (q (q (q (q (w 0x70c33781fd0dee 0x1d3c0458731039a 0xe2412c87770036 0x6e0068383071e) (w 0x2d3a045cb930e01 0xcac194801708d2 0x32120e1c5dd001a 0x1cac30385571522)) (q (w 0x18ec31c87310b1e 0xcac194832d12f6 0xa1c5e841cd801a 0x7f4642872a83fb) (w 0x2e740e6878914de 0xe242ee801b004e 0x736006838f0706 0x6c0e684670115))) (q (q (w 0xe0c1c481c31a4e 0x184a045c00d071e 0x148a0e6c2c7057e 0xcb42ec81cd01a2) (w 0x2e7423385dd0656 0xe0c1c78389004e 0x12b467c41cd801a 0x341c783830e56)) (q (w 0x233c3a781cd0ba2 0x12c461d84670e02 0x2e742ee81c30116 0xe0c1c78389004e) (w 0x18da045c01b001a 0x23b43ba8a6f11be 0x16442f581c38ed2 0x6c2ef8731039b)))) (q (q (q (w 0x1020fec08b10c2 0x1dd43b48a6f11da 0x218400d81fd0bd6 0x1574190401b8116) (w 0xe24194832d0bb6 0x6c5ff89a5001a 0x341c783830712 0x11ac25d872a8083)) (q (w 0x22e00683270656 0x176c00e85590641 0x27040e741fd8e56 0x1caa12cc4010cc6) (w 0xe2400d8bff0002 0xa4e006838f0706 0x104693846b0975 0xe24193838f0e56))) (q (q (w 0x1c04006832b0706 0x22c38040418526 0x7f4398408b8526 0x1c04194832d1872) (w 0x6c5ff80410526 0xe0c1c4808b1a4e 0x2dba020c00d071e 0x2364395408b8b22)) (q (w 0xe0c1c4801b17fe 0x104430800d071e 0x10626a8a788037 0x15ba0fec4d114f1) (w 0x10ea149c6dd0cf2 0x3ee13b80fb0a52 0xa762358c370f19 0x173c1d68c790bf9))))) (q (q (q (q (w 0x10e421f88e70b92 0x174430c82708547 0x22d4438841c857f 0x1c44d1431d923e) (w 0x65e52181968657 0xcb625b834f1179 0xda1b6c2451551 0x136c24540378076)) (q (w 0xe0e11489968077 0xb3e25b83e3059d 0x1840bc807d01c9 0x2d620580b4871f) (w 0x2b5a1c9c1bf0b45 0x13fc281849f094a 0x11f41e989728887 0x177c205896b08be))) (q (q (w 0x15341ec845888c3 0xf6422d44778bbe 0x1bc60744b787aa 0x130e03080e48977) (w 0x2b0a171c2e3188d 0x27a285c5df06be 0x2efa08ac099022a 0x2a84699452380c2)) (q (w 0x33a294c40b0ede 0x18fc519855d0fda 0x33e550828f051a 0x33c147c6431b01) (w 0x122e268848a819f 0x25ca2a3c50d0b05 0x32c21c458389b6 0xb1c1e4458b881e)))) (q (q (q (w 0x12241da85348b4b 0x30a4356407980f2 0xf9e1f384ea876b 0x12261fc83f714e5) (w 0x16ba09cc2d90271 0x30e46d045c395e2 0xa4c39645f1905a 0x1524518822100c2)) (q (w 0xca4675848f0172 0x11643d680d5069a 0x12c425f8a790dbe 0x209c40c87cd02d2) (w 0x207c20584670bba 0x321205cc3ef0be2 0x61c05c42938516 0xa4c40b85370992))) (q (q (w 0x17c440f85dd08ce 0xa4c40b82d9105a 0x207c2ee882d08ce 0xcc420e44c98be2) (w 0x235c5fb85b912ca 0x1c8c390891f11da 0x323427682270442 0x16440b484bd170e)) (q (w 0x206424c861987de 0xb64264881d104e 0x2e145338ce68c63 0x207431888170c82) (w 0x207c2ee882d0992 0x20c453344c98be2 0x247c3ab864f065e 0x126451887230e4e)))))) (q (q (q (q (q (w 0x18c61f784c9104a 0x1fd402a84dd01b1 0xd7c21184590aa2 0x20b405a84370dc2) (w 0x15620584670bba 0x26bc36e88ed1a75 0xd341b986f30dd2 0x165c02a832f1896)) (q (w 0x102c16c80b90b1e 0x2064318881d08ce 0x15740c385dd104e 0x13244128d1b102e) (w 0xfbc2f8881f105a 0x35c06a8c3a80ab 0x1bc50540b592d6 0x132602a87fd0173))) (q (q (w 0x177422c834d0a91 0xf9a318c40b08ce 0xfbc31886398962 0x1543fe863180de) (w 0x132440e85f1103e 0x13263ad8bac80ab 0x17c65378743141d 0x191e14681291915)) (q (w 0x14dc2ee85630bf9 0x21542348511030e 0x154410863f082e 0x2fc6164695905a) (w 0x2ba46c0828c8d6f 0x61c34a881d08d6 0x20b402a88210c7e 0x34cc14e46958a22)))) (q (q (q (w 0x11a431f8aa1019e 0x75c17a40cf9532 0xec427d46c385f2 0x2e5c070848f0cde) (w 0x1e4424482d9017e 0x33c40e82d91816 0x11a45958293102e 0x2084416863f0bba)) (q (w 0x1a543fe851100aa 0x36645bc83868763 0x215423584a70d2b 0x18fc28883b1103e) (w 0xec602a8821105a 0x1e4440b822d1959 0x13ec27f8489060e 0x2f1c1c384b10152))) (q (q (w 0x215423584a715d2 0x2084416863f103e 0x12261d8882300aa 0x102c57585290845) (w 0x135c64545299656 0x5cc3238c1319d2 0x157c3fe806f1532 0x20b431f85dd0bfa)) (q (w 0xec4411848908d2 0x22a2364c0551042 0x1b245918791017e 0x1ff403781730c8e) (w 0x17f42af8529103a 0x12242ee84691532 0x208431f83b11046 0x157c146882d00aa))))) (q (q (q (q (w 0x17742348a990bfa 0x18fc1d888230912 0xec641680551042 0x1b6c2bd8d6716d5) (w 0x39c338867700ee 0x299c41186b7017e 0x1de3fe806f103a 0x122628283e11811)) (q (w 0x4ac3c883f31811 0x207453386b70912 0x1ff4037893b019e 0x18fc23482ab0aba) (w 0xec44128025103e 0x122641680551042 0x15742448077102d 0x11a449d82ab019e))) (q (q (w 0xec44128025103e 0x20b402a88210c7e 0x1de1738b9680ab 0xf5c0cf43b1817e) (w 0xf5e1ab8378833f 0x15fc57681d51971 0x14c41d689f683ab 0xdf2244c15f0a5e)) (q (w 0x2b3c2a1464780ca 0x92c349454394f6 0x17c0b8807c8d6f 0x17c43c146c98b82) (w 0x25fa2f8c6370f12 0xfbc2d6451d8a3a 0x197638a865c8da3 0x2fd42a7805903c1)))) (q (q (q (w 0x1662ed85590a1a 0x29c22e84850bb1 0x2ac2ec40a78146 0x10e421d847f08c2) (w 0x14342ef840b014e 0x78645784ec814f 0x10ee032806114b1 0x116222ecc6b1039)) (q (w 0x11862ee84670816 0x11fe1c584d11575 0x16444cc88ed0ad1 0x49404081ec890b) (w 0xd3429e41ed846a 0x15a61ff85bd08b2 0x1e52370c8df1aa1 0xcc450b46ff8702))) (q (q (w 0x12f41f184e48e03 0x14342ad8d368e27 0x1d3e17381688e63 0x30e061897f0839) (w 0x27aa3b1c3651a45 0x1d4a3c8c34d0962 0x28c194479593d2 0x28e2308ae30dbe)) (q (w 0x1b3a194c6ff0695 0x208402a882b091e 0x20b2367c40b0872 0x1b3e367840b0ede) (w 0x1543d4cbe91055 0x1ea2367c6cf0162 0x5023d4c6cf08ce 0x30ac1cc414185b2))))))) (q (q (q (q (q (q (w 0x2cc1f48a590733 0x20646cf80e500c2 0x1ca43ba8679104e 0x20843d485eb0ee6) (w 0x1b3c233882b08ca 0xe642618a588d9f 0x28c61843998176 0x1ea6205846719d6)) (q (w 0x199406389d9144d 0x31e391891f0e5a 0x16ba10ac2150b45 0x37123cac5910f2a) (w 0xd223d6c50d0ab6 0x2e7a3d9c035075e 0x198407147cd82d6 0x1f5605e881e8fa3))) (q (q (w 0x21123f3c5bd161d 0x9d23f5c8630006 0x7be0b0852f03de 0x1fc629886bd064d) (w 0x1fc63f881630035 0x33c23fcc4111449 0x1ff60b1800f068a 0xb2e0b082cb04e9)) (q (w 0x201a40bc1c90b45 0x35fa40cc8050002 0x25cc296481d82c2 0x21cc00088808a5b) (w 0x2b740e48612903f 0x127c2528d8e9043 0x20960958b229047 0x4a416386431625)))) (q (q (q (w 0x9041058a12904f 0x1624423420b981a 0x9c4128801a8483 0x73a2c4c27702c6) (w 0x1a34326829b080a 0x193603080650d12 0x3112061c0c30849 0x156c692468d894e)) (q (w 0x214631f8c36908f 0x3c2429c63f178d 0x10440fe40f185d6 0xa7631f829c83fb) (w 0x2c0242ac4a31435 0x15ac269487187ee 0x11de1af847689a7 0xd6205ac5df0169))) (q (q (w 0xd3c16743598b36 0xc7619b831c859f 0xada1a7c6431035 0x113452442b7863e) (w 0x11361c5879e863f 0x6a294c4650a51 0x57442e459b801e 0x1d3a3cfc50d1b36)) (q (w 0x4435474f897e 0x10ec072481b90f2 0x38245ecc2b10bb 0x236607280611b5e) (w 0xa6614c829704f9 0x236e16c8d151aa1 0x2bd246fc2890a89 0x21b22fdc4d70bf6))))) (q (q (q (q (w 0x16b2473c0010006 0x135427e490589a6 0xa9c044492187ee 0x2262e785c50702) (w 0x248e40a80031009 0x91413e8b1f04b9 0xaec2c980ea928b 0xe540bb8509021e)) (q (w 0x36341418899115a 0x134426a855f0f8a 0x218c4538a3909ae 0x1e0c3a186870dba) (w 0x1514450897b0f12 0x3ae258846b05b2 0x220c13e85bf0115 0x1e0c537874301d6))) (q (q (w 0x1514450897b0f12 0x3ae258846b05b2 0x2282087c2b90615 0x226449d8b2f1aba) (w 0x140a185c4690296 0x1a821d3c4ff074e 0x2a0465746879382 0xf5a4b8c06b12d7)) (q (w 0xef437c897f0876 0x11221dec403080a 0x25621ebc8c3179e 0x157c6f58dd90286) (w 0x314210832f167e 0xb7c0dd8665123e 0x229c5ee87190e22 0xb7c6e141bb8802)))) (q (q (q (w 0x205445381bb1142 0x19620ddc88310ea 0x2c345fd837f06b6 0x1d1c260871717ba) (w 0x2dec2388359194a 0x18142af88990a12 0x1cd43748863114e 0x1644441835314e2)) (q (w 0x234216fc5451142 0xbde1c382d905ee 0x164444182df11f2 0x1b8216fc5451142) (w 0x1d243a28a6f0f0a 0x11ac16f435985b2 0x6ee40a84e30376 0x240216fc59105ed))) (q (q (w 0x5c17bc34d06b2 0x23e4205859101d6 0x151445084e312ce 0x1774301855f1132) (w 0x3ae40a81bb08d2 0x19344bf8d731139 0xde42be83e500c2 0x291c5458471151a)) (q (w 0x1d043a3891f116a 0x15da1acc5091202 0x35444bd8a8b08f6 0x266447687390b4e) (w 0x7940e787030e12 0x79616c85090b22 0x17042dc877b1aa1 0x2fc0f2444985b2)))))) (q (q (q (q (q (w 0x2cfc1ac83510892 0x218c45380eb10ea 0x1644271896711f2 0x1774301855f1132) (w 0x6ec23485451142 0x43c41640eb902a 0xa2c42182d90512 0x254a075c81501d6)) (q (w 0x96444c410f845a 0x1bc60441bb817e 0x18c0a3869283cb 0x2e2413e824b0452) (w 0x19dc2a580ea845b 0x96436d8a3484b3 0x30946c6425981d6 0x209423f840b12e6))) (q (q (w 0x1a84185889910ea 0x1a7c33b84bb03c6 0x91413f86cb0d9a 0x220c234819b105a) (w 0x23e4421806f196a 0x5cc29b84e304b2 0x64c36541e381d6 0x18020c9c98b04fe)) (q (w 0xdb2185c055050e 0xc2c44c814b017a 0x96447c88431276 0x78c45085db09c6) (w 0x14341eb435981d6 0x226467b866f0ab2 0x9140bd80c50d42 0x6ea1b6c4010bb6)))) (q (q (q (w 0xdb402a8287193e 0x11a4235888310ea 0x23e40f188a106b2 0x3ac27182591086) (w 0x247c45a8ac881d7 0x1f3c4a781ae8377 0x24c20f1c28502ba 0x156462342598a76)) (q (w 0x13aa1acc5d30b92 0x3ac672436d87c6 0xe040048ae087af 0x10062868321188e) (w 0x223a23dc90f188d 0x223c24c83d713c2 0x30e445043d787ae 0xece1d9809a88ff))) (q (q (w 0x107c20184050a25 0x126443a45c9884a 0x1ba64a18be88d27 0x1ca44cd8ba71bb9) (w 0x1da43b986dd11da 0x1416c85eb0eea 0x73c1d0897e8e23 0x14721d0c337084a)) (q (w 0x29942de86c90772 0x22d44d781cf1752 0x19c433a849d123e 0x1bc19b80e715b2) (w 0x147643e83b9817e 0x14523a2cdaf18bd 0x5bc29f477b80de 0x230c3d045958b2a))))) (q (q (q (q (w 0x2ff42a347a19192 0x2e940b58143157e 0x1bc4f3869d032a 0x2bc3ac85d88f9f) (w 0xb5c3e78754815f 0x8a41f78c9d0b1e 0x16d40ed8af685af 0x16d6113857f05f6)) (q (w 0x19432685bd1139 0x7ca468c0e7039e 0xa45c041f38f66 0x7c458d40238046) (w 0x247c6b585c883e3 0x17a43ba876b0cf2 0x19340a94901817e 0x16cc0ec841a82a7))) (q (q (w 0x1b3c22e441b8b5a 0x31ba22ec82d194e 0x117441546cf923e 0x1176566805580aa) (w 0x2ffa415cccb0f2d 0x152416c4a10952 0x14744334989858e 0x263e37888a09317)) (q (w 0x78e3fd81e30ab6 0x2fc4065817d0e55 0x90c13782731096 0x29bc0f1816b04fe) (w 0xa1400185e90eea 0x25a45f341e382ba 0xa143fd8acd041e 0x212e001898e8e57)))) (q (q (q (w 0x335a4c7c0b317d1 0x148c32c83c30c66 0x1da44768863114e 0x2ec2f487710eae) (w 0x3840018899131e 0x263e2f487750cf2 0x15dc687833b0a2d 0xd542df824b1b62)) (q (w 0x2554140827d199a 0x22644c784271712 0x22d44cc88ed03c6 0x1dd43b5876914de) (w 0x61c00188630bc6 0x1caa0f1c4c70982 0x83a213c18102fe 0x83e00187fb17d6))) (q (q (w 0x10240238d9f1a1d 0x61c431844b118a 0x7d40f188c30a6e 0x1dd43b48679041e) (w 0x11e42580030bd2 0x20520f1c0cb17cd 0x10400a420f96aa 0x12e44f8472b83fa)) (q (w 0x22ac075888f0ff7 0x1182425c815041e 0x5cc2a1834d0c72 0x156445083ef0b22) (w 0x212c441803d1472 0x22ac14380eb111e 0x9da31cc815041e 0x21aa3d8cb110f62)))))))) (q (q (q (q (q (q (w 0x2302425c00318d6 0x239415449399272 0x1722472ccf50972 0x249451849558e26) (w 0x22cc6518a82924b 0x15e62bc8ab69167 0x1c7a126c24d0d6d 0x2d1a35bc58b19d6)) (q (w 0x32141638641153e 0x220c1eb88748e3f 0x268e11e81b6931f 0x28ba0c9c1730325) (w 0x28cc40349a5817a 0x170454449b9900a 0x31f42dc8c9a9383 0x9140c949c78972))) (q (q (w 0x5dc0fc86a68327 0x1a9e17281ff0b3a 0x46e08e83db0235 0x15208ec80300a9) (w 0x11c10749d9817a 0x21ea023c883131e 0x31dc43b420f91ce 0x212e425887891cf)) (q (w 0x1ad24eec0111641 0x27a60df89e18b46 0x19041b049eb8b1a 0x27de12a87f893e3) (w 0xd2429781630261 0x243c1c089f50b1a 0x153c2a681bf0306 0x1e7a4fac50d0d6a)))) (q (q (q (w 0x32544c94a058ab2 0x1434382858f07de 0x283e3ab8a0b8ab2 0x28463c1878513ce) (w 0x2caa509ca4b0eb9 0x3a50bc63f08d2 0x18fc43b4345868a 0x3ac4474a1b804a)) (q (w 0x289600088769447 0x2862273c8f509cd 0x39c56c8671091e 0x116c2e982e291eb) (w 0x28661af84d50a16 0x363a3b1c0d70ec5 0x5ec4194a2b87f2 0x13742314a339072))) (q (q (w 0x318c2a44a3986be 0xfbc521c06f07ce 0x27645554a498816 0x293e01e8054949b) (w 0x2996000801d10d1 0x299e404817b1109 0x1eaa539c8b5160d 0x41eb4a8182f6)) (q (w 0x27de00589f69513 0x168c62383811265 0xaaa499c50d15ba 0xc432d4a918c7e) (w 0x26343cf8d9b01fe 0x196e2ac850d0bb6 0x1e7e12880cb04e9 0x1512203c4b3080d))))) (q (q (q (q (w 0x119c21b45458516 0x12245024a9f8816 0x112a244c55d0a1a 0x50c569435586aa) (w 0x27b442c4a059336 0xb6422c84b10c76 0x1d444768d5093db 0x2a9e22285ad0b6e)) (q (w 0x2aa630782530fc9 0x153a560c00b0691 0x14ae04781d10a56 0xa32512ca2510d1) (w 0xa74574893b1b22 0x2b0e235863f094e 0x1413e824d0501 0x2b262ac801c849b))) (q (q (w 0x1412566ccbd1745 0xa82567c4a71b32 0x3c00a8019004e 0x92007c4a9094e) (w 0x9e2ed864106c2 0x2b461af84dd08c1 0x2bb632082871b55 0x15642ed859f1265)) (q (w 0x27164e285469267 0x20121c9c3930261 0x23844b64af1866e 0x271e16c89c692db) (w 0x22de40488b710ed 0xa8c63f84e11085 0xf5445b87050bee 0x243c1978347050e)))) (q (q (q (w 0x174c205843f19be 0x2194066803707fe 0x162c46f834d0036 0x111c67a884289c3) (w 0x205401e87058972 0xa1c2fb82a31446 0x174c1ac8cdf188e 0x2194066803707fe)) (q (w 0x6c27088df0bb6 0x299451140378b16 0xd662ac82a390ee 0x138601e801d0e09) (w 0x201c16c873711dd 0x102c1ac84e10ffe 0xa1c2ac88df07fe 0x7961f781e486b3))) (q (q (w 0x38444c877b0ce9 0x10fc19781e489c3 0x210c40a84e10162 0x79400e8c7e83cb) (w 0x1d8c1948a9e83cb 0x24194c40b08c2 0x794576863889c3 0x1564151855911be)) (q (w 0xdc27081e591be 0x237c15144e18ab2 0x237c32e8c7e8547 0x237c63f801d102a) (w 0xca427082a30ba7 0x1922151c0370012 0x9ac3f2852f0c2a 0xa1c155843904ca)))))) (q (q (q (q (w 0x99628685db0c06 0x69e2eb842d034d 0x9ae21f826b0a8d 0x192416181a70c55) (w 0x9ac21681ef03a2 0x60c13285cf0bae 0xa1c151850d157e 0x176c27086030556)) (q (w 0x9aa009c0370026 0x22da0c1cafb12e6 0x10340c1832f0ba6 0xd3401b836506c6) (w 0xd6446f83ff0026 0x2446f842d1172 0xd8c20681830bae 0x7920f7c0370026))) (q (q (w 0x9ae01b801306ca 0x202443b8a610cc5 0x10fc058826b0ba6 0xffc206818303de) (w 0xd941b1834d11be 0x198a0c1c0370026 0x174a0f7c809176e 0xd3446f81ef03ca)) (q (w 0xcbc01b801306ca 0x60c21c80b1086e 0x4c2ac82648027 0x2b0c51140138306) (w 0x4c27188df050e 0x31d4511403780aa 0x176c00984e3006e 0x129c511401380aa)))) (q (q (w 0x542cd403789c6 0x60e63f8876802b 0x237c143871f0c71 0x1ffc1d1879283cb) (w 0x19bc33a8c430d3e 0x2c44330814301ba 0x12c09685570066 0xf6c1ec84dd0232)) (q (w 0x28c00d84b1079a 0xd7c21180b1019a 0x188c0c1801501f6 0x192400e84a30956) (w 0x155446f81e5006e 0x180c006860115f6 0xfb8bb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,139102516093015),(2,67),(3,1769950938648330244),(6,163),(7,9335065932723857768513),(9,9187519001182055604276),(10,119860593524882),(11,9187491980683735875782),(12,119860593524883),(13,9798992004),(14,1139536064345866327),(16,126451958202433),(17,544973491284549637),(18,139103724535895),(19,9335174025163100921943),(21,62871669684270893737582734),(23,1121523314164293729),(25,66800826099900788803485832),(27,136904298963157),(28,8560320698774942154901),(29,9076784491345179041942),(30,1026920227353051177),(32,74357239914028594649227399),(34,9961593119610983661583),(35,1135024766795030649),(40,810742502202318983),(42,1474612),(44,5192913424614001442187910292619424),(45,59847953106111429574983815),(47,18790817799),(49,1333121018260430853),(59,50583239385108),(60,8560320669084906791044),(62,18858000422),(68,9261301474976778084557),(69,196819494387799),(71,1040433780048076967),(73,9335097462319832473764),(75,62870046294216368882516103),(78,68009752068149049088393352),(81,75263823593770421912248452),(83,4685803661178187157829537433280644),(84,9445872500154973249752),(86,77380587521266241387331744),(87,75566940541929766276989083),(90,69823657410009289765150852),(92,6510256169),(96,549499634591768623),(97,841831266642862133021472489478),(99,1589824000480477237),(103,76473745596118427185619124),(105,230901804417072),(116,103911969431572),(117,16913473761),(118,3137893),(120,9334921798841399500947),(123,77380587521267887567216724),(125,616563963184635896945819713717),(127,636377653938286083874718392489),(128,53330676457503),(129,10551960999658288291871),(130,1035933473921753152),(132,10478165009568131923988),(133,76170591758970140204089492),(135,21475368977),(136,9335016377178527531072),(138,67405289081771194986889352),(141,7637807818416556556438),(142,2293940),(151,1387155418031472676),(152,71335183677961894102401192),(153,304565289076457720656460890156),(154,9445746396616225054880),(155,180326282944580),(156,463926293265129510),(157,15532635927911988576300),(158,59485103001838242485635442527357485100),(159,32039670540123508146487300),(160,1441218408326119489),(163,10920927390935567114248),(169,56494238554698649290322470890641629188),(170,9150598493085333971064),(178,810742502202318980),(179,5704687647),(180,495449291633590334),(186,32038969482772916761436166),(189,55531041890345),(193,8412724221587978780758),(194,2150185509078721655943255445323820),(196,1697916440059617321),(197,9445872513348709916853),(198,210014908588079),(199,193520556703775),(200,1477237308465479748),(201,56631627259945),(203,26391030824968),(205,1121520016703365301),(207,15436669071),(209,500954132370763483525910338882006084337704),(211,71637304380335269904613557),(212,70427603671345663134802062),(213,56630687875110),(221,1878056575655247892),(222,1580821747216007212),(224,20804157471),(225,25300942910),(226,262474118076930293647676858374),(227,13909390025410459738174),(229,1044962113653293143),(230,8121016382),(231,1531279404348096532),(232,102266259734690),(234,1657520382855127085),(238,202315508588581),(240,53332488618004),(241,1135024216233648262),(242,9187518998982830858421),(243,24696938593),(244,851279296895164548),(245,3448840),(246,62871669760841434258464913),(248,15905955972),(249,71334445664062866655125668),(252,1612459097813557295),(254,9076811514592278274183),(255,170427658133519),(256,56631359103041),(257,58035007166108946034851892),(258,129359121261711106125381646),(259,77378373727310567179542673),(260,633901772789642016570379354272),(261,4503234731298306613724630406652048),(263,1139537163924217958),(264,1878122546353291284),(266,16040706239),(270,175926222905385),(273,175926222889001),(278,51513588692381987110176885430571819016),(284,76473118411324069772697733),(285,869296994543485073),(287,1112492474403037348),(288,9445872497405053116589),(294,11437458741348236861444),(298,102266662445202),(300,115465033810065948022464551),(301,15237470023728966729732),(316,8120868917),(321,56631157571622),(327,76472970819351584565633209),(329,9335174032858675683497),(332,20804247611),(333,1824004582758588422),(334,1139547610023633044),(336,9335034403677772824780),(339,1130525566757953671),(340,35738289143858),(341,1153058409375654104),(347,51177306289150289321057413485004210182),(351,9482766002593493065876),(354,77380587498735597457416340),(357,9335083925129450070164),(359,6510272591),(361,2150158270771006118245676999884844),(362,21475369007),(363,9187519006121870762025),(367,6912925761),(369,74357498236005667501834391),(376,67077122301983),(379,896276805899296833),(383,126457663250599),(385,712735),(389,9445854497300932993076),(390,53332152950832),(394,9335169515514951745656),(398,1878056576125411364),(399,107607015996085506029576196),(400,9076843046387410649286),(402,633901771793504319193440600224),(403,887298196832829572),(405,70126220762169645747806343),(406,53332153065480),(416,14315123807345938309124),(418,1031444175261311109),(420,116561924366468),(421,125358017388676),(423,626473226044163086669726621881),(426,188022797295623),(429,6912925703),(430,99143944944950097314693188),(432,9445854497302006735029),(435,35738154827784),(436,126457663250566),(438,193520556818511),(439,1044962113653235777),(440,9445854487954815623337),(443,8120664117),(447,15053020595190753755202),(449,495449289687285801),(451,6912983127),(452,932334193106534532),(454,127558851764311),(455,6912622599),(456,210014103650369),(457,591806673962089733297628676264),(459,1657384043412987949),(460,871594416375427372147363979282),(461,8120868905),(463,1657385141381210181),(464,6896289168210393001981406527668228),(465,162730472669201),(467,9445746397715736666272),(469,1153060606586691772),(472,6174711839),(473,66800826302577616448790670),(474,262472608284849956900372332588),(476,58280894963753),(478,487338849928801524487330248098301910466564),(481,27716673615),(482,1612345298024915023),(483,9445872513898734166197),(484,138554371571901),(491,16912146517),(499,53332622835753),(500,23623114829),(502,1657385142790660173),(509,74659729681894428019957924),(512,623996137298067665866867654824),(515,188022998655063),(516,188022797295635),(522,981902380739747986),(525,7464199112991943486774798014808080),(529,9076770979996205965462),(531,76170849990856527469420711),(541,218257487446025),(545,633894821650777292974023303328),(546,4058770140507771895876),(548,7382655041),(550,767592647460862374032086139039),(553,14094924821460748320806),(557,999917878962077846),(558,869298643609600052),(560,1121518367436087494),(568,180326685523973),(571,70126220951342823417462991),(572,1531276106215890964),(573,609136625549358436973670629510),(575,138553900933207),(576,1139534415481462938),(578,227056063922238),(579,9335178524913699397813),(580,623997043955529872144346816681),(581,9076811514592278274198),(599,138553499295951),(603,1076479072627450006),(605,162734633459748),(609,2293767),(612,235311394046032),(617,4021840609816753848364),(627,495449291633688638),(628,633883637721679606424112726175),(645,8523409190731657134287),(647,8191327264457945768071),(649,32039855016569794759639046),(650,15680187379546159652872),(653,116555413987421),(654,963825851366547497),(655,4160913427),(657,991239),(660,633901773749034858332907282612),(661,40878466961410819600947843893285896328),(662,71335183677961896652873934),(672,39036823601159),(673,4058747620308732420134),(674,1121523315305357481),(675,1121523316177797284),(676,5369282568),(677,2293801),(680,1071984270166769830),(682,1026939476591943827),(692,886439425257565840973453123667),(695,96724396223269460072841222),(697,1720571877149687870),(698,102770058275970783923052564),(699,32946955232168386186657838),(700,1720571877149884486),(704,980559736200540834082450784297),(705,69219231389185426411004063),(708,8449455563656137965702),(709,990910679572979859),(710,138554371571884),(713,196819494387791),(714,1612345298024521769),(720,16040902862),(721,16040706222),(722,1067465274826399925),(723,196819494387759),(724,3137817),(730,111234310927533775731925001),(737,176478999117872),(740,102762605791365006471888902),(758,210021687181415),(759,1612356293946564646),(760,549499634591449126),(761,626472923997202648096340353192),(762,227056064061502),(765,77379554463065167250063519),(776,9076816018191838306482),(777,138555311210682),(780,262474421747438423178908016702),(792,1121514519010222121),(796,1135024217039216808),(798,454910296172298248),(803,180325276221445),(806,12545105580344356651017),(807,186923486978116),(808,1751958533056086060),(809,9076843046387410387110),(810,495455339148984400),(811,1823994134176776196),(812,1842008532686258180),(813,75264155698215246334697641),(815,227055459901478),(816,11275468809),(817,18790817812),(818,3547445),(819,436900847075991583),(821,3481873),(822,3547409),(825,3449113),(827,3514649),(828,3547417),(829,3318043),(830,3416349),(831,62870636662092569238446220),(832,4464589483686459064364),(834,11807177273348322762798),(835,187472437223465),(837,292756518183534600),(838,1139534415615606868),(839,9335169517714511872120),(840,1052282282542366818660633903170),(841,138552692973661),(842,5192923325111779774727307114897495),(843,14906410421716555120686),(846,3449129),(847,3481897),(848,153937332576297),(849,3547433),(850,1769972931565568044),(851,15681344921750932439087),(852,1783483730447679532),(853,14352044320389790793794),(854,1819512527466643500),(855,1842030525603495980),(856,14499618272979467206722),(857,14942340130748496445506),(858,74357719601440902301991080),(859,544758907139085347818329653312),(862,8560320698775009263749),(865,175926223028269),(866,532521),(868,5570371591),(871,229254550478933),(872,202317522370657),(878,3547457),(879,1121518367436087446),(880,1720545489340342334),(881,14462706768234515324934),(882,154489571754046),(884,222659225337862),(886,1265571975343562822),(887,20871020552),(888,8121016407),(890,1445702215133593620),(891,756685010740740136),(892,14610298737421724516418),(893,93098061459272188368846852),(894,1945622115810689074),(895,123160269267102),(896,1531277205324841037),(899,3449173),(901,3514709),(903,5050929127934815293999836757803145),(904,66527567814721),(905,193520556802127),(906,1860114204955779159),(907,3514711),(910,1035947774888738918),(911,9335174016364457689269),(916,3514721),(917,74357239914028594649202823),(919,963850593599782998),(920,1040457422433755271),(921,1008886589873487968),(924,3481957),(927,9076870067985173766183),(929,3449191),(930,252565763055637102945328340998),(933,32946918338680239438708780),(934,153945856147540),(935,60479649742879),(939,3481969),(940,12081062043),(943,1860053722890649650),(944,270245117116448776),(945,8523368657784919023751),(946,51177427936563469212387987540404125700),(947,51177427936563469212387987541813526534),(950,66527701630993),(951,9335065929974743187604),(955,1117012568181407864),(956,274853518764904977228000968708),(958,7748182557097831983063236356874284),(959,9445872513899271258316),(965,76171514159232467540312256),(966,77380587534781988810170516),(968,1004412124820799496),(970,486445391383396400),(971,20804182047),(975,959370086870974611),(976,227054990180414),(979,24092491814),(980,9187478468785342161058),(982,1139537714687090857),(984,574473397238435683150463410340),(985,14228693133),(992,1657385141380980781),(995,71939646596776409890603142),(997,71335183677961896250147013),(998,9076843046387409870887),(999,15533280033379619045417),(1000,153942903357460),(1001,609138741206458775317888958598),(1002,117659824472085),(1003,544968543817842708),(1004,1108013067185864867),(1006,1139534415213011092),(1008,9445872495206566863053),(1010,9224493560170953719986),(1011,30528439411059537521967124),(1012,15053034108739421585474),(1013,66526292639811),(1014,9187514495383337353363),(1015,1819512527936528430),(1016,574473397570477072627467960454),(1017,9445854487955084157097),(1018,9076770979995400183955),(1020,9335160511064878801074),(1021,6510272553),(1022,76473007717344430653874309),(1025,2293813),(1032,188022998622278),(1035,16040706235),(1036,1139528367697362984),(1037,1139536064413335652),(1038,9335083949869669720237),(1039,1139547059529613432),(1040,1135045110847455431),(1041,8302030245798761267240),(1042,77379554463065167384551569),(1043,76472859994754359898685599),(1044,4058770141607484588068),(1045,8120606751),(1046,9335065932723589333078),(1048,111230362923552012587769936),(1055,1657368647431487533),(1059,1040457422299537541),(1061,1139536064412590180),(1063,21542658055),(1064,9335174023513430990996),(1065,9335174023513430991036),(1066,77380587557302186171629781),(1067,123314344747336099095494722),(1068,20804280373),(1069,126037453499358650271760469),(1070,218271849136146),(1072,1116972980930379896),(1080,76472860107361394892087380),(1087,53332488126472),(1093,74357129229057799958372487),(1098,8120967255),(1102,881501563282706316697627066372),(1106,8120336401),(1108,22542538670097),(1110,175926223011871),(1111,2891796),(1112,77379554463065167451660447),(1113,945818230016643573154753036332),(1114,3416421),(1117,51682885550100),(1118,84628718519669064412446738),(1119,1387155418836803634),(1120,169330495422517),(1121,3383639),(1122,227055460081702),(1123,14094443003379419758654),(1124,3383607),(1125,2547993),(1126,4161183764),(1127,5704761397),(1128,59157542524970948425174553170742149140),(1129,14906365385720012906537),(1130,116557896908809),(1131,210014909030462),(1132,224868919058498),(1133,67077591801916),(1134,53332622516244),(1135,1121523315305259177),(1136,23690199102),(1137,262463238002875734109483745284),(1138,436896996973330492),(1139,1139533865389334624),(1140,20804255797),(1141,609138741206458775317888958597),(1142,3383679),(1144,169337474687026),(1145,202317521879057),(1146,633901771608636008054615343112),(1147,1157564209166024768),(1148,141303955062848),(1149,1153060609405583580),(1150,1134995623226376222),(1151,869299742987010207),(1152,544993835202814030),(1153,170432422879279),(1154,911157118063788429125494358060),(1155,846777897163571333),(1156,8120967262),(1157,77380439942792452984569952),(1158,9150310206077084893214),(1159,117661570228358),(1160,2150173131189928875084353894891550),(1161,1139547610023395491),(1162,3137889),(1163,549495785898360912),(1164,226505905651792),(1165,74962182511230070920511590),(1166,1603336998251692068),(1167,3416405),(1168,68010194893611054184792209),(1169,756671263690883112),(1170,436899745752399932),(1171,56629211414569),(1172,9445872513899271258321),(1173,1724931989905834064),(1174,25692699239112873404039188),(1175,5132024103121443089840328007811204),(1176,1720563081526624343),(1177,5132066196105277885812578134163624),(1178,187473242849360),(1179,53332622753860),(1180,66526158225461),(1181,1153058409308528856),(1182,1720442134777831503),(1183,3137857),(1184,999917878962077875),(1185,222655533981702),(1186,767615921090648358517089935380),(1187,35738288988198),(1188,56630687440904),(1189,3023201),(1190,1112492474403037332),(1191,869296994543542434),(1192,92368640942129),(1193,21475369008),(1194,871612550262721600382352654342),(1195,864777995578507317),(1196,169330495365156),(1197,9150589481488032718968),(1198,210563859578960),(1199,981901280825409620),(1200,238051180060713),(1201,1153060608666992819),(1202,262470492037476332793191841836),(1203,1153058408905760952),(1204,959370087072440467),(1205,37384737660936),(1206,499952891260813361),(1207,5132014198391870860210784898973858),(1208,4563566609),(1209,1031444175731146949),(1210,77380587498732848208527522),(1211,1477236208819552297),(1212,154487893975120),(1213,210013633888318),(1214,28186255408),(1215,32039670540121858879045636),(1216,3416373),(1217,2793781),(1218,16040706225),(1219,2924885),(1220,139101174472756),(1221,963886875268530217),(1222,9445854497302006636713),(1223,16913187028),(1224,3449209),(1225,180326417072136),(1226,544989986912116756),(1227,495449289687285808),(1228,3383655),(1229,210013231210558),(1230,202317522141229),(1231,9335052421375286984858),(1232,1531270607113969684),(1233,70124818809616195195641992),(1234,1387164214124494889),(1235,15435694147),(1236,1720563080452825150),(1237,227055460081726),(1238,1265562078530912276),(1239,3481929),(1240,9335174021313602404500),(1241,30528956037008634526974032),(1242,138555311251631),(1243,34088082022438),(1244,77380439978812452836638760),(1245,2547732),(1246,170428664791078),(1247,27491012255782),(1248,50583239548948),(1249,226503757905980),(1250,75264192600718290529656996),(1251,53332488675393),(1252,53331011903508),(1253,2531625),(1254,2398355979150169522184),(1255,20804059167),(1256,1842030526073356337),(1257,35737483739174),(1258,436895897663053884),(1259,101716705206406),(1260,1474581),(1261,549495785898246175),(1262,9187491977934352736403),(1263,11363649242107861958661),(1264,74357498236005668038754472),(1265,1878056575655444533),(1266,175926222913567),(1267,3449161),(1268,74357498236005668038746280),(1269,5111776358256964495802710089105576),(1270,609131789255712101701691908149),(1271,68010194889106355112902815),(1272,9335174032859749425333),(1273,2150190453584585897409895756611588),(1274,5111776358559195950708017187160232),(1275,626472017155223446638296465541),(1276,42706581388693543860147165085721600169),(1277,1139514621721690274),(1278,1661854653530554376),(1279,77380587552798587014054061),(1280,76472970819351584565772492),(1281,193520556744784),(1282,520010610647854079041103486562523800879150),(1283,9335097462319832735908),(1284,633893309312739995191319216287),(1285,111233277590181553715814408),(1286,5704785973),(1287,128460470519690019455377416),(1288,14131327483777693523976),(1289,24763334664),(1290,194071990353982),(1291,1139547610023682263),(1292,609136625549353934474159186088),(1293,77682819084264536679022688),(1294,1720431688813125663),(1295,53332018856004),(1296,9076843046387410083975),(1297,16913473632),(1298,1139533865390080096),(1299,1531277205324841013),(1300,23623114846),(1301,68010121075104611535298600),(1302,1026926273861558336),(1303,11363649242107862130708),(1304,23623114844),(1305,8412670166289969750057),(1306,21475369001),(1307,50583239688212),(1308,74357461270451130555687062),(1309,1661864000788856880),(1310,19931496456),(1311,26391030841364),(1312,8523404687681584226503),(1313,74356907868128911886516265),(1314,162730942472230),(1315,3514697),(1316,9076770979996406390825),(1317,29058301960),(1318,6641282759238216917000),(1319,1026874047126208553),(1320,4026966036),(1321,1531279404817883156),(1322,1531279404817883218),(1323,186923755470933),(1324,1787965337157812228),(1325,423386197755600916),(1326,1819630178432196661),(1327,9445602263833211363488),(1329,117658348167263),(1331,8412724196293506408501),(1332,202317522018321),(1333,1612349146651058246),(1334,9445872502353862172860),(1335,3547447),(1336,1860047126156468294),(1337,1878109353287630884),(1338,436899746759081992),(1339,194070312558660),(1340,9076798002144061571207),(1341,180326417088553),(1342,8120967199),(1343,954842293960605716),(1344,6198817633038575771678),(1345,32039854985043497655459884),(1346,2793492),(1347,9335097462319832539309),(1348,712789),(1349,1603340847884836949),(1350,1477236208819634246),(1351,2629913),(1352,9335174025163101184216),(1353,507957),(1354,6510313513),(1355,233653603672112),(1356,1139547610023649464),(1357,35738289045524),(1358,153942903357480),(1359,1121517267924459716),(1360,1139534415213011077),(1361,180324604715016),(1362,18790916104),(1363,4058770140506563838017),(1364,76473745609631424755228819),(1365,3726481021160122384392),(1366,1824111785142272006),(1367,95668787273862),(1368,71939609662750368669941926),(1369,66498853138076352968785928),(1370,20804182054),(1371,210014909030494),(1372,3800466180030438432830),(1373,9187514498681872752846),(1374,9445854497301537136824),(1375,1121523316177813670),(1376,116561924366483),(1378,9076811514592278274246),(1379,68010121075103512023670824),(1380,76473745618639723722768471),(1381,9335065917328211648672),(1382,484580037223544979833145699940831389499438),(1383,77380587534781988810170528),(1384,9187518998433075159199),(1385,7220787912409933663549492291813412),(1386,76471347307691621823561876),(1387,1035947775090065607),(1388,414377899525832712),(1389,43985162895368),(1390,16040648878),(1391,33551491928950896100589612),(1392,76170886956420412948971652),(1393,1121518367436087431),(1394,434207),(1395,210027525054511),(1396,1139547610023633080),(1397,5192923325414011220623765154676916),(1399,77379554490089513994952849),(1400,954855486757838888),(1401,76472859994754359093379231),(1404,74357461301979076927676551),(1405,1121523316177961144),(1406,59378191638545),(1407,77378373745326614956466321),(1409,66527366463575),(1410,66526762426450),(1412,9076843046387410583663),(1413,126458065182804),(1414,188023401275411),(1415,30528992813381748808515604),(1416,1022420481855627428),(1418,1022418282630906004),(1420,9335174032859749687509),(1422,5030646720144367759429915038261287),(1424,9187491977934352736390),(1425,77379554463065167384281233),(1426,1044962115263848510),(1428,1153060608666992763),(1429,9445872500154771898583),(1430,945897420524478472482460401743),(1432,954842291477291049),(1433,14228299911),(1434,74357719601440902302277839),(1435,1139516821281816738),(1436,633901773269419512416526049468),(1437,1130533264211607716),(1438,77380587570812985120686244),(1439,138553766617157),(1440,53332018757640),(1441,1032498819066746063026261762116),(1442,77380587498748243787415740),(1443,77380587620352029118365877),(1444,15384967400829514850324),(1445,1153058408234655928),(1446,8120705065),(1448,1585447395251560456),(1449,9150553421901131186296),(1450,991273),(1452,1139534415213011140),(1453,123154966773841),(1454,633901773380059439514267467926),(1455,75264192600716641195188359),(1456,633889380303826250389373829136),(1457,75264081708555524902273188),(1458,3547285),(1459,210027525423135),(1460,196819494412358),(1462,25636462654),(1464,3023129),(1465,136349106503689),(1467,186922681647172),(1471,86871553228933),(1472,544961945942654984),(1473,2793783),(1475,53332421550142),(1476,20804255763),(1477,23623114843),(1478,1139542110049312935),(1479,1153060605445120093),(1480,130307430523052),(1481,53332622876734),(1482,77380587498728999716487330),(1483,50583239639060),(1484,1153060608063275196),(1485,454892702778335252),(1486,981897982156210240),(1488,210014103674911),(1490,162730942472228),(1491,210013231112254),(1492,1477236208819634217),(1493,227055661408321),(1495,193520556744781),(1496,20804149295),(1497,194069977014277),(1500,153937332477957),(1502,8120336392),(1504,20804558910),(1505,1842148723640483846),(1506,29140413874196),(1508,262470492037476332790708486148),(1509,77380587498732848476881044),(1510,96724396223269460072611846),(1513,25636356155),(1514,2302073),(1515,990910129817288852),(1516,175934544551998),(1517,70126147164344535259332741),(1519,1603336999258398788),(1520,626472017376624855686883049556),(1521,29058670640),(1522,3514388),(1524,991252),(1525,1220729),(1527,743120329546825736),(1531,210014103388219),(1532,12080816263),(1533,195719848419405),(1535,981902380337037398),(1536,238048629997628),(1537,35738289143828),(1538,21542109192),(1539,9335047913926496157736),(1540,5369266184),(1541,4362584081),(1544,3407880),(1546,2550390792),(1547,8412688192243149996164),(1548,210029672849439),(1549,1153060608666992827),(1550,495449291633590320),(1551,74357129233564152391516306),(1553,68916815471344631917691028),(1555,197366498344998),(1556,14942340134597927993410),(1557,14610298741271156064322),(1559,5192923322692747408753945948192913),(1560,1121517267924459668),(1561,1878047778421612597),(1562,26391030841352),(1564,6913007703),(1567,123159329734855),(1568,6174711870),(1569,27716730945),(1572,222122824515649),(1574,463906498968625160),(1575,9335083949870810767524),(1576,3579091739247865643028),(1577,1603336999258464292),(1578,549499634189058140),(1579,53198639737299335484866695),(1580,56631627358249),(1581,210014103412795),(1584,170428664791071),(1585,9076770979996205047879),(1586,130307430326404),(1587,170431214927879),(1588,51509735027119074660946957828498800644),(1589,991317),(1590,7674638256168252850309),(1592,1139528366354800704),(1593,1044962118283829335),(1594,9335174032859279851704),(1595,1139533859148005463),(1597,202315508867120),(1599,8412679167448890220630),(1601,1603411766250586180),(1602,9335174032858675683512),(1603,1657384043010195473),(1604,609136020532996765652402487430),(1606,495449291499372592),(1607,9335178527112722612397),(1608,202315508604967),(1609,1121526065091354820),(1611,9076770979996407218326),(1612,7859128219301800099880),(1614,1121527164602982497),(1615,1153058409308528824),(1616,9335174015816044126392),(1617,210013029818447),(1620,3800484189481279455252),(1621,477902286077402023408285507729),(1623,22012264465),(1625,9445872506202488479932),(1626,6912925737),(1629,436900847076204631),(1631,153934379515921),(1632,911157118063833467322133741634),(1634,999917878961823879),(1635,999917878961578119),(1640,9224480049372071608498),(1642,20804280370),(1643,8276169015705129729179693307510850),(1644,202316515500080),(1645,532533),(1646,53332018757673),(1648,53332018757652),(1651,6510256196),(1652,75263934305763913476087968),(1653,990910679573217413),(1654,74357129229057803783684231),(1655,68010268698602297154076817),(1660,9335178538107838931125),(1661,14647178704324095262724),(1662,3579051201351983210546),(1664,196819964190727),(1665,9445872513898734256301),(1666,3547189),(1667,991285),(1668,180325276221481),(1669,1022438075987951764),(1670,1612345298024448007),(1671,252559716987521837668862312452),(1672,29058670645),(1673,8120705084),(1676,1531274456545263635),(1677,1139547610426122409),(1678,68009715161149554038136982),(1679,126457864577158),(1680,202317522280496),(1683,1008926177124515936),(1684,262470492037476332790507159556),(1685,77380587539282838114705577),(1688,202317387800623),(1689,98966181159044),(1690,549710667369995814319500083332),(1692,71938724074897649618436255),(1694,8117526774614708363397),(1697,25636487227),(1698,20805312565),(1699,9076870068535266394151),(1700,193520556818524),(1701,574468863360720706075104714918),(1702,10920927384338698674184),(1703,9076870068535266394247),(1704,210014909087809),(1705,8120508436),(1706,74357424408491479600349390),(1707,202317052518448),(1708,56629009915912),(1709,6778789973),(1711,153936393183252),(1712,1319612968828518444),(1713,125358352932996),(1717,18790645767),(1719,60479649800257),(1722,2150158270771006118245676664365102),(1723,55531847458896),(1724,1387137825308483604),(1725,27716493365),(1726,76473819383094722090934476),(1730,1153058409308233897),(1731,139103723774005),(1732,1441203012411834389),(1735,981897982156013608),(1739,1008905279020638229),(1742,53199193144132843315757192),(1743,2293765),(1746,1657381293090275375),(1752,210014908694575),(1753,77379997238960083688734880),(1754,1819512527936528433),(1755,1044961022799544429),(1756,75264155684703894810968198),(1758,1035920279580893224),(1759,495449291499110417),(1760,63473111505261096012766156720611336198),(1763,9150598490336890331256),(1765,77379997225459182223335584),(1767,96717976684280812919078977),(1768,1657385143259996197),(1770,70126220762169095992148113),(1773,5071218964876397398796687138766994),(1775,9187586560124268249257),(1776,13134568224772870938629),(1777,193520556802065),(1779,154487088447541),(1780,197369250168894),(1781,9445854497301805334697),(1784,14966120535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec00e840b0305 0x79401b88df0c92 0x1543008afb0026 0x2a5451140fb8bb6) (w 0x254454d4119902a 0x19ba0f7c7ff05b2 0x1bc41b80dd1886 0xcc05881ef007a)) (q (w 0x364004804b182e 0xf341ed84dd025a 0xd7c21184610962 0x12ac0c180150816) (w 0x155408c801d0946 0x79401b848f0bb6 0x98c66840d991be 0x187c649852f0856))) (q (q (w 0x156428685db0c2e 0xdc06c893b0c92 0x15400980fb03ca 0x110401e88148027) (w 0x20241dc8884806f 0x201206cc8691112 0x237c06c803d0932 0x54a06ec4410ab2)) (q (w 0x22d418e87570b6a 0x2ecc53a86dd123e 0xfbc39687230e4e 0x1ffc4028af11462) (w 0x2f8c37940fb9012 0x18c12641199752 0x1c3453786a3028e 0x4b616c822900de)))) (q (q (q (w 0x4b452a86c90185 0x8a408c83eb07ca 0x21a44448837066e 0x15400280fb007a) (w 0xf440540c38882 0x37406140fb910a 0x156422080fb0026 0x1d1206ec05511be)) (q (w 0x20641eb411987ca 0x145433a412d900a 0x2a24419886b01ca 0x2a24434414780de) (w 0x60c096814702a7 0x4c02a88df01ba 0x262c43c40dd8ab2 0x5600c8014825b))) (q (q (w 0x1b5c464869d0459 0x144a989cd0da6 0x21ac43782d900de 0x170c4a940198452) (w 0x7be0378c1083cb 0x30240a686c9027d 0x295c31e8421093a 0x1bc0f7891f017e)) (q (w 0x20f44198839145a 0x4fe2ac80130d8a 0x15ec16c8bd90c59 0x19dc31f85170db6) (w 0x2344511848f0b7a 0x247c45a84250842 0x1ffc06e84e3000a 0x20142ac880b15e2))))) (q (q (q (q (w 0x4c02a88df027e 0x37433880e081bb 0x4fc0098805017e 0x2b8206ec05511be) (w 0x4fe28689f511d6 0x206440283d7100d 0x7be06e878a829b 0x60e0c182d71069)) (q (w 0x40a382d71065 0x5340f78a250306 0x51e02a88df0026 0x51c0098a91131d) (w 0xb8c22d414781ba 0x58c1a28546829b 0x26bc1f783748307 0x1e720f7c0e50cea))) (q (q (w 0x19840f7880915fa 0x26d441086b483df 0x34d412884130fca 0x3424581830036) (w 0x2d7c2ed88df1432 0x72435a422d8a1a 0xe143f288210c26 0x143400d8ae104a2)) (q (w 0x27aa126c5db0802 0x58c0c1852f070a 0x2d7c1168457049a 0x143432484011432) (w 0x60e15588df0bb6 0xde46f80371445 0x15406e80130306 0x165c0b44183828e)))) (q (q (q (w 0x99661586f9045b 0x302421d80b70a3d 0x12441f78265000a 0x201416c8af1092e) (w 0x36401e880f0ffe 0x110407d80050186 0x51c46f801300aa 0x60c02a82ab0c7e)) (q (w 0x2ebc69440b781ba 0x244202fcbb900be 0x1f3c06940c38c12 0x34e16c80b70452) (w 0x1ecc018809903dd 0x261410b857b065e 0x2b742978547187e 0x58c11c834d06be))) (q (q (w 0x12c43d580b5029a 0x32742c781690e9e 0xb64069880907de 0x14340a3800d0bb6) (w 0xaac0c1863f016e 0x15446f801301ba 0x5362088a4281a7 0x7be1af82e3096d)) (q (w 0x1ff419087910169 0x2e843d7814d03de 0x1bc50883ef0b1e 0x34c41b87ff193a) (w 0x60c31f80b70a1a 0x176c06e82ab028e 0x2de006805511be 0xa1c57d871f006d)))))) (q (q (q (q (q (w 0x2dc143871f131e 0x2712009c01300aa 0x100201bc5590a1a 0xdc13187e51042) (w 0x4409f8385082a 0x156428682890fa6 0x99c31640b78bb6 0x34e50385850952)) (q (w 0x18a42cf860d0541 0x186c6ed40dd972a 0x98c13380dd0942 0x34c1a485471926) (w 0x4400480b7150e 0x176c3ec850d0fa6 0x251a05bc2890ab2 0x441a40d385b2))) (q (q (w 0x34c40c40dd9066 0x374286854f02d6 0x11b42fc80b713ea 0x1542ac82890026) (w 0x18fc51140b78bb6 0x11b405b8c9f01a7 0x1f3c4be40b78026 0x20dc404813f8452)) (q (w 0x15405b84690cb6 0x11a406c80b78026 0x1842a040d98026 0x464071414785b2) (w 0x2c246a8411986fa 0x193444e85b70a0e 0x19dc3c4811900ca 0x1b1c3668a6f116a)))) (q (q (q (w 0xcdc00285370502 0x536220834d05b2 0x15442c7844916ed 0xcdc2ed814d02d6) (w 0x51c1a6855d030e 0x4642dd8dc0829b 0x2e24002828104fa 0x1c0c537867911da)) (q (w 0x110429b814d0e1a 0x51c16c8187066e 0x51e05f88d08233 0x1bcc33c814d866e) (w 0x1437588b5123e 0x2ab46da4183830e 0x19e417c82f51712 0x73c38686dd14de))) (q (q (w 0x25fc4448005017e 0x11c403083eb07ca 0x60c08c8379151a 0x20dc44480d905b2) (w 0x11a44428869066e 0x263206cc0b70026 0xf5c43b41198aba 0x201a0c1c0d9144a)) (q (w 0x18fc000851d0232 0x46602a85db1446 0x60c08c8a8910f1 0x263206cc0d9016e) (w 0x64402855d01a6 0x2dc06c883310d2 0x20d200cc0550bb6 0x7205bc83708d2))))) (q (q (q (q (w 0x1541448809027e 0x11ac2338877106e 0x1ec2069c0130032 0x65c1b38143055e) (w 0x74564806f0452 0x34c23388771012 0x64235883700aa 0x14344fc40d98026)) (q (w 0x6c0c086528233 0x27ec06680cb1622 0x2b5209fcdd515aa 0x86c1198a9b0162) (w 0x141c53986d48307 0x188c2ec82f51a16 0x32c4b482bf055e 0xcac00d8251081e))) (q (q (w 0x4fc0a1815b0306 0x302c3ce811917c2 0x3642ae898d05b2 0x1542ed85e101a6) (w 0x11ac41b87e3082e 0x1a1200cc0130032 0x34e00286d50ce2 0x18e200cc0191445)) (q (w 0x642ae80d99592 0xbbc47c413f80aa 0x6409f85db06c2 0x11b4009413f80aa) (w 0x23d209fc441027e 0x20240378a23058e 0xcdc05f88f91b0a 0x21a402a801905de)))) (q (q (q (w 0x4c09f887708ce 0x14bc1e482768307 0x9340b18039006e 0x65e200844f06ca) (w 0x14342ac865b0c82 0x119c0c188851216 0x176c29b813f10ee 0x15400c82870026)) (q (w 0x36144b78a22827f 0xa1c3228c9f001a 0x4c09f80550032 0x176c0cb846c8033) (w 0x143400c84e30026 0xa1c64f86410ab2 0x190431c813f80aa 0x640c3803d193e))) (q (q (w 0x3ea0c1c055050e 0x119c09f88051ab6 0x642718013100e 0x6209fc18300aa) (w 0x122443a88991ab6 0x60e02a82871a36 0x346c0c184671105 0x31ca09fc013027e)) (q (w 0x1542ae8d1b084e 0x4c09f844108da 0x18e20c1c01909c6 0x11042368055004e) (w 0x642718013027e 0x110423680d90306 0x642718013027e 0x210a013c0550306))))))) (q (q (q (q (q (q (w 0x12cc6e740d9803a 0xf9c0f38b5101b2 0x11b400283ef1416 0x1bc19684e30026) (w 0x1b6c33a8757135e 0x152c33c872d0cee 0x6206cc019004e 0x4fe01387ff1756)) (q (w 0x38407280b30875 0x1437c813f0cde 0x124c65d413f901e 0x126c4e341838966) (w 0x1ffc1678183027e 0x36600c802701b2 0x31fc41a82d7100d 0x9c00c805501b2))) (q (q (w 0x110416b803c81b3 0x4fe00c805501b2 0x39c33a89af141d 0xf409f8833017e) (w 0x64013805500de 0x4c06c84670882 0x3ec1978830807b 0x247c3ab8a53084a)) (q (w 0xfbc51887230e4e 0x126422084e300aa 0xf440280bf0032 0xf600980d908ce) (w 0x20d206cc337146d 0x362407040fb871a 0x373a09fc6d30cde 0xfa42758b8b097a)))) (q (q (q (w 0x65e00286d30e42 0xccc354843b14e9 0x89c11082b30936 0x144a982f51b9e) (w 0x266c5d388c91712 0xb641f7819711da 0xfa442e86f883df 0x1b5c36d86730e52)) (q (w 0x2e245d3899b03de 0xfbc0cb88c911da 0x141b7887910fa 0x28c207dc0fb05b2) (w 0xfbc39081970a36 0x1b5c21d81ea832f 0x21bc43581ef0df2 0x1451883e90932))) (q (q (w 0x266c5d388c91712 0x7ae16c819711da 0x2db40f7c0050275 0x1b744a982270442) (w 0x23b40f5872d0e4a 0x3ec23382d9032e 0x64013803d0aba 0x28b467341978026)) (q (w 0x65c10bc83303d7 0x6400980fb08ce 0x3ee01e855d004e 0x143408c80ff08d9) (w 0x138c009864901f6 0x263414480270032 0xf42ae85db00aa 0x6600582548027))))) (q (q (q (q (w 0x2aaa013c9f7125d 0x1bc43c82450faa 0x95c0128d1b100e 0x336c41a403d8026) (w 0x95c012803d01f7 0x277412a40ff8026 0x18a43f28321053e 0xf64150860d0906)) (q (w 0x156428684f100b2 0x95c07f846d0c7e 0x1eda08cc5db0026 0x85409188c90f2e) (w 0x15c6a780530d76 0xc841578b211182 0xa8430680af0c52 0x18fc43385590a1a))) (q (q (w 0x95c01280ff08da 0x14e08c85db0026 0x15e1ea8d471569 0x15c55f816b1569) (w 0xabc46086bb1192 0x156428685db0c52 0x4c12b802510ce 0x59c09487b68233)) (q (w 0x153c02c817f051a 0x46430781d10b3e 0x327c43387df00a6 0x1564286863f13fe) (w 0x95c01280ff08da 0x231a029c5db0026 0x20d45a482d90f02 0x346c0cc832f055e)))) (q (q (q (w 0x4c4649862d0c4a 0x27fc0298585006e 0x219c06285590a1a 0x327c0098257004a) (w 0x14e07f846d0c7e 0x156428687cb1925 0x15340cc893280b3 0x1aec4648057157e)) (q (w 0x14342ed814312b2 0x95c01288670ab2 0x46c3db40578026 0x1f943cb8255054a) (w 0x1c3420a80db14de 0xd24212800b0012 0x2bc02b8547065e 0x13dc41680590c36))) (q (q (w 0x14c24784a10952 0x11b4062863f193e 0x95c01285db10ce 0x14e07f850d0026) (w 0x2afc0cc8051155d 0xf542cf8c9f00a3 0x151c5ff85870c3e 0x10bc25184ab1926)) (q (w 0x14c2358877193a 0x3fc0098257004a 0xf542cf805080af 0x11ea028c01304ae) (w 0x2be2868009108e 0x36e206860d19a1 0x36c296858517fd 0x168c0e4811984aa)))))) (q (q (q (q (q (w 0x5940cc8db90022 0x327c4ff8051015e 0x4c12b80250bb6 0x352a057c5590a1a) (w 0x168c4c283210426 0x48e2078aa88237 0x2afc0e881810712 0x57c08d83d50b3e)) (q (w 0x20d416b88070f5a 0x176c05785f90c82 0x32742ac850d0fbe 0x14c07f846b10ee) (w 0x15c0098257004a 0x26bc6848806815f 0x2ad419386cb0302 0x2afc0e8816b1552))) (q (q (w 0x32743ef83d50b3e 0x94235887707de 0x24c35e801304ae 0x10a4197850d0ab2) (w 0x14c07f80af0a8e 0x190416086288237 0xb5c008883504aa 0x942ed880708f6)) (q (w 0x1564286801304ae 0x23c387852a82cb 0x183406d8165102e 0xdc049811b17fe) (w 0x21dc64e8057015e 0x14342ac805308d6 0x942ed87df01fe 0x2afa029c01304ae)))) (q (q (q (w 0x24bc2288587011e 0x119c1c2899f00b2 0x175c2ac850d00a6 0x95c12a800b0eb2) (w 0x1eb416640578026 0x18941c9862b0c82 0x174402b80150b0a 0x1564286801304ae)) (q (w 0x35444194057993a 0x19bc4c088ed025e 0x20ca02cc2450ce2 0x712047c7af02ce) (w 0x75c15884c310de 0x254c17a89bd025e 0x1e2436e8a6f0cca 0x24e12282d91aa2))) (q (q (w 0x1640498ce71065 0x7d422787e50c0e 0x168c19081871a36 0x324c1c98143065e) (w 0x1fe400a8585006e 0x95c2ed853700ae 0x32742c784670026 0x15e02985590a1a)) (q (w 0x1bec15e82b51ac1 0x1cb45d980c70cca 0x123c41e88331462 0x1eb40e881f519b6) (w 0x3428881871a36 0x14c233801300ae 0x24bc00c87e48127 0x113c09885850c36))))) (q (q (q (q (w 0x176c2d18321037e 0x14c233801304ae 0x15c04985590a1a 0x336c41b4019993a) (w 0x64049cd1b00af 0x66009805308d2 0x4c2013c0270029 0x64013858513d2)) (q (w 0x119c00982570bb6 0x662ac850d00a6 0x156428685db13c1 0x327402b40278392) (w 0x72423480130b46 0x14c00c80271a36 0x9e5c184208033 0x9fc36686770239))) (q (q (w 0x645208abf02d6 0x11a4009824504ae 0x269200cc05308ce 0x20ca02bc69b1302) (w 0x4c23380af99b6 0x1bc52640db80a6 0x21ac06d8d1b100a 0x119c009824504ae)) (q (w 0x24b206dc01900a6 0x28340f5411b8fce 0x46e0a8811a823b 0x4be4058af119cd) (w 0x260446488d31181 0x2374338866f1852 0x224c66e833101ce 0x14097806f02f6)))) (q (q (q (w 0x36c08e8d1b018a 0x4c02984670032 0x5ec04988088263 0x4c06d8131110a) (w 0x6600c805308d2 0xaac300855d0519 0x6400982570bb6 0x128c255801480a7)) (q (w 0x1ea42588a288127 0x9743608729001a 0x2a7c632862d055e 0x1904288840b19d6) (w 0x24c61880b1048a 0x36e009801915a2 0xb9c098c8e1031d 0x290c3d58165897e))) (q (q (w 0x102c06d819787de 0x36e00c85450bb6 0x36c3ea8b9b100d 0x95c01282450a8a) (w 0x4a06dc0190026 0x2a4c009419999b6 0x7161a68936837f 0x12c4197801b0fea)) (q (w 0x30c43d48a9f19d6 0x1ebc3b18ad10126 0x102c0cc81bf05ce 0x942ed80db01f6) (w 0x4c00c800d04ae 0x15145cd880481b7 0x95c4ec8019048a 0x36c05780db0026)))))))) (q (q (q (q (q (q (q (w 0x1a3428240af8026 0x36e095882510e2 0x36c3cc80570745 0x157402988050296) (w 0x21a450b8a910c7e 0x95c012824510ce 0x15e05780190026 0xd2c03a83af0229)) (q (w 0x1ea454f8ceb1ac6 0x1e7456887630126 0x35341d187b90436 0x1afc464869f0f2e) (w 0x52c05e8a2f0d76 0x21dc404840b00de 0x176c2a28c85051e 0x4c12b8025048a))) (q (q (w 0x1d62888019001a 0x4563c48a6f0f2d 0x14c0dfccdb11f1 0x4c057805700ea) (w 0x1d6053897280af 0x1cc44238a9f0e66 0x2bec23b828d0126 0x2214205850d0ab2)) (q (w 0x95c029863f1436 0x29e00c800d0026 0x190449d828f1109 0x642ed80a7190a) (w 0x21e4524880a814f 0x176c2a286411276 0x640098257004a 0x66441c40af814e)))) (q (q (q (w 0x4408c41eb815e 0xc842d1890f0392 0x48c39740118a1a 0x167c32981d10302) (w 0x95c01285db0022 0x1564286800d0026 0x2a7a008c8470f5a 0x1cc4049801b00ea)) (q (w 0x211c008840b08ee 0x156457d8c9d051a 0x29c05781eb0a1a 0x64006801304ae) (w 0x12c405a87b48023 0x2f6c1f781690e9e 0x176c1908985005e 0x14340128867001a))) (q (q (w 0x2bec0098257051a 0x24ec320883305b2 0x2a444348c9d0b1e 0x4443580190ab2) (w 0x2643a6407580ae 0x1b3400d80350cee 0x104c2a381a1033a 0xf740288abf10b2)) (q (w 0x1d41af8477079e 0xa3464e87ad0e62 0x2a4432088691066 0x14342ac8afb1276) (w 0x15c008886710d6 0x640098257004a 0x9fc19780268023 0x2afc1ff854702d6))))) (q (q (q (q (w 0x9141af847700a2 0x15642868011018a 0x24ec320828d0f5a 0x6457d801304ae) (w 0x18d441e88bc804f 0x1aec02c88ed1aa2 0x50c49689590b72 0xcbc5608395006e)) (q (w 0x31420b8245000a 0x2f6c00d80a10b1e 0x9c190802f130a 0x15642ed8011193a) (w 0x190414687310a1a 0x2bec00982571276 0xe4404740358032 0x123401d88ed0962))) (q (q (w 0x25643ac80ab0d76 0x18540a180150fca 0x324c2a385850c3e 0x2f6c00d8413006a) (w 0x9c1908985005e 0x4420b85db0e62 0x156464e858f0a1a 0x95c49d8641051a)) (q (w 0x9e00c8afb0026 0x19040138a0d1069 0x6412b80251276 0x3fc013c0110026) (w 0xd646586a0805f 0x272c4ac403784fe 0xee1128145174a 0xffc2018c631165)))) (q (q (q (w 0x23b44d78a2714f6 0x19c43378675123e 0xcc401d80050d42 0x4bc0bd889319ba) (w 0x4c2ed811d0a8a 0x9c00884170032 0x26b43e84027805e 0xffc3bf848f005f)) (q (w 0x5428588250b9e 0x17ea01dcb2b018a 0x26ec3cb40518252 0x1e5a02bc0c51502) (w 0x1eec4058035806a 0x299c01d805100ae 0x1514320893b007a 0x9c00880190026))) (q (q (w 0x9c0df80128023 0x268a008c01100a6 0x20543d2855d0516 0x4402e806f00d6) (w 0xcbc2a38b3e8033 0x210c0a180191682 0x2f9436088bf12b2 0x2f4008824510ea)) (q (w 0x19dc55240138026 0x440098a228033 0x9e0088a228027 0x205201dc0111105) (w 0x66442185451486 0x102c23385db07de 0x4c013803b0022 0x1c5425c89188027)))))) (q (q (q (q (q (w 0xd02013c0130aba 0xfbc013403b8d56 0x2052013c0111446 0x288c00980270ff6) (w 0xa2402a40118022 0x9e37787968027 0x17f201ec63f0151 0x177456240538c7e)) (q (w 0x135c1c3880680af 0x1d242b940598962 0x34044aa40758f12 0x1d6c48f89990e52) (w 0xfbc2d687530ea2 0x23e406880f0b22 0x1bda050c28700a9 0x440a40a799d6))) (q (q (w 0x208c1fb8a9c8153 0x29c427f85030cde 0x11ac1a9812900b2 0x1914008880d0b22) (w 0x10da02cc0a9100a 0x2ae41180a992e6 0x11a4008844308c1 0xffc412802e815f)) (q (w 0x31402b84591b1e 0x1542ee864508d2 0x7f468f402f8336 0x2bc402802f15ae) (w 0x135c02884ff091e 0x201c2ee84691162 0x4a4322801100b2 0x158c2948814805f)))) (q (q (q (w 0x201c4dc85dd0336 0x1eac32280110606 0xc2a02cc417005e 0x177423482e7119e) (w 0x1eac32288151032 0xbe02c8805005e 0xa5c356818d1919 0xcc450f40598c6e)) (q (w 0xaf41f780590d66 0x12d449e880f1002 0x16440178809156e 0x28c202cc011101a) (w 0xbc4048059018e 0xc4c10d8c8c80b3 0x16402a8287058e 0x19042c8863705a2))) (q (q (w 0x119c40283ef102a 0xbc4048c39100e 0x23a057c011101a 0x15ec29382770162) (w 0xb1c1b086270ac6 0x201c2ee8641050e 0x203401788091872 0x24d420f408f8022)) (q (w 0x16e40478055018a 0xfbc40a80af0c0e 0x30e44038467100a 0x44406802f1012) (w 0x201c23388050932 0x203401788091872 0x1ca4501408f8022 0x119c402808f0f0e))))) (q (q (q (q (w 0x203461c83ef100e 0x23e01788090022 0x2be0bb87a70b4d 0x31e19f8151161d) (w 0x158a07fc1151741 0x23c2ee85fd0022 0x1d3a08ac8150c82 0x25cc54f41198b22)) (q (w 0x2f40f0411d8126 0x13743d4848f0247 0x17f43e48855023a 0x12b408ec5dd07de) (w 0x20342c880ff0f56 0xbc40481150022 0x23c320818b00aa 0x289a097c381102a))) (q (q (w 0x51638387430ad2 0x1264312860700b1 0x1d543c185ad0af6 0xfbc26e812f028a) (w 0x1eac08e88050bba 0x44406859101fe 0x19040c58055022a 0xbc404808f102a)) (q (w 0x139425a8cc080b3 0xfbc39287550e26 0x16f42c985c8825f 0x1c1c3a1841f1a02) (w 0x20041ca8499025e 0x20140628511101e 0x164407f87ab023a 0x202408a8011101a)))) (q (q (q (w 0x19040c58055005e 0x363a08ac815011e 0x355202cc11500b2 0x1641c5841109b6) (w 0x17742c880ff0f56 0xbc4048011101a 0x2054320818b00aa 0x30e44064059811e)) (q (w 0x201c01788090022 0x16e462a402f80b2 0x23e483805480b3 0x146208ac0bf1009) (w 0x2f2208ec57f1ba2 0xfa45f480bb0986 0x1dd433c880f1002 0x204c2f187730e52))) (q (q (w 0x4be25a84bd005e 0x13aa0a2cc6b1009 0x248a097c3ef025e 0x23b4370415198d6) (w 0xb643ba876914de 0x6662f388128317 0x1520cec4dd1b1d 0x6342d941a184a2)) (q (w 0xc43741bf8b32 0xf2c22641c9914e 0x50c26c82750a06 0x86c5c080b1002a) (w 0xc5c0378663015a 0x3dc09482c708de 0x178447380250c86 0x1dd433c8a6f0882))))))) (q (q (q (q (q (q (w 0x230c4768c190f6a 0x31ac00185eb0ed2 0x8c11288b283d7 0x29640338993066a) (w 0x101c49883c10b02 0x1fac0e48b050896 0x230c204835518d6 0x7ac47684b917a6)) (q (w 0x1dc43ab8773148e 0xb2a011c5eb0ed2 0x9f405885670486 0x23fc0128663164a) (w 0x30643da802305a2 0xc3ed85e1030e 0x1dd433c8a6f18d6 0x17ac3b488ed1186))) (q (q (w 0x1ed414288268047 0x239c3ed8c19004a 0x54444a80030882 0x23b44618c6b0046) (w 0x152011c5eb0ed2 0x9bc02a402582ae 0x55e139805480cf 0x1520f5c27100a9)) (q (w 0x9dc02a421384ea 0x32e0658054842b 0x15211cc26900a9 0xa1402a40cd819a) (w 0x56e0ad8054849b 0x152127c24f00a9 0x58402a415d82ba 0x58e0b1805482c3)))) (q (q (q (w 0xa32128c2570521 0x9b402a425584ae 0x99612b875884c7 0x152133c9fb00a9) (w 0x2c5402a42699622 0x9b65a3805484d7 0x152137cb4300a9 0x2f2c02a42718aaa)) (q (w 0x9d65c6805484e7 0x15213bcc9900a9 0x81c02a428596c2 0xa1e1e38054840f) (w 0x152144ccf900a9 0xd8402a428d890e 0xa7e69e80548523 0x365a11fc23f00a9))) (q (q (w 0x2b2c02a42a184ae 0xa9616280548547 0x152155c94d00a9 0xdc402a42b187f6) (w 0xafe5438054857b 0x152161cd2b00a9 0x2b5402a42c5972a 0xb2e12b8aea858f)) (q (w 0x152166c2571a65 0x169402a42d78b16 0x7a612b81e885c7 0x1520cdc19b00a9) (w 0x95c067430b92d2 0xc764138054819f 0x2fe2190c7f100a9 0x162402a425784ae))))) (q (q (q (q (w 0xcae40e80548653 0x152196c6b700a9 0x1ec402a4047808e 0xd063cf8054866b) (w 0x1520f1c1e300a9 0x216c02a43458e3e 0x69e0d3805486ab 0x1a5a02ac9f100a9)) (q (w 0xd6616c89531206 0xd8619f89a113bd 0x21b21b1cbe91101 0xd8a1b7c8730022) (w 0xdc643385e1017e 0xdea1bac4791221 0x2a921bcc1950e7e 0x2f41b1438980d6))) (q (q (w 0xe4e037887e871b 0x201a1d1c5bd0a7d 0x1b3433b828b0cc6 0x4443d8173156a) (w 0x2f414588070142 0xe8e1d1841e8773 0x9fa1dcc3b90141 0x6436643c18dde)) (q (w 0x5cc122827f00de 0x28c200cc01110f6 0x15ec24785ad1296 0x23c43138629078f) (w 0xee4574887707de 0x16442e28641048a 0x295a1e6c01110f6 0x15ec2478a8b130e)))) (q (q (q (w 0x145a1eac6270c52 0x1c2c63385930742 0x1b0436387410e72 0xabc4788b490d7e) (w 0xcdc28480c707aa 0x1eda1ebc24510fa 0x11b41eecaf302ce 0x219c1eb88790fe6)) (q (w 0xee4008887b0fbe 0xed21ebc5c50c82 0x350c1f484eb03b2 0x1a9c39485ad0b66) (w 0x23244cc88ed0eae 0x1aec35f86c107de 0x21f457483cd10ee 0x164412283b91092))) (q (q (w 0xf5a1e6c01110f6 0xf9e1dc80bd15d2 0x220c1f38019100d 0x2f41e683d687cf) (w 0xf364418019100e 0xee400c83dd100d 0x191455e88670fbe 0x190444143d78772)) (q (w 0x21e400c88071bd6 0x274a1e6c3cd0772 0x521eec1770442 0xfee32180ad026a) (w 0x10063da80010f6d 0x101e1b7800110f5 0x2a6232840b0151 0x15ba204c1ed08b9)))))) (q (q (q (q (q (w 0x19e4072806105aa 0xb56518872d0dba 0x13043198bc11599 0x8c43642998532) (w 0x2102206c86706de 0x10e2207c0111a0e 0x13445ce84a517d6 0x210420584650a16)) (q (w 0x127c5ce44118022 0x103c1964413894a 0x142c2088a790826 0xcb62ef840b08ca) (w 0x103e4c0891f0ae9 0xb6415485bb11b5 0x3bc08484ec8553 0x1fbc4b2867b0936))) (q (q (w 0x2ec45c484bf097a 0x19bc33e88c91886 0x38415d82b30ce2 0x2c4424887d1806) (w 0x2d943c4899b0e5a 0xb640588a9b05b2 0x4261148d5681df 0x4ca208c9110ef9)) (q (w 0xfac47688d717ee 0x1cd4110822707ca 0xcdc5458795088a 0x1862099c5910a12) (w 0x88c169441385b2 0x36fa10ec2f5043a 0x16fc2ca42238456 0xb4e6bc825d0ece)))) (q (q (q (w 0x96a20ac21f1b49 0x12e4462881104b2 0x246a12cc8ed1186 0x1f0a12dc16b02e6) (w 0x5ac03e44238606 0x2041d9407d81c2 0x49422e8409046a 0xf8409384fc846b)) (q (w 0x1dbc40a43b38f1e 0xca204c40b08ca 0x1022016c083005a 0x544403403397d6) (w 0x10c32c40338066 0x67626d819c82a3 0x179c3b98729025d 0x1ffa097c0331012))) (q (q (w 0x2024407812f0e22 0x301c05340338066 0x117c26e80d701aa 0x1774233840b08c2) (w 0x262053c0331026 0x29a4690878f0436 0x16445b489990ea2 0x44406802f0ffe)) (q (w 0xebc4b983a51016 0x301c1b48437009e 0x136c26e819d1012 0xd34233840b09ae) (w 0x204c00880a7033e 0xb5440440998066 0x2643d4848f094e 0x1ffc40087c9101e))))) (q (q (q (q (w 0x2660198813005e 0xbc3ff810104ed 0x2872053c0331026 0x30c424783ef1256) (w 0x4440684bf014e 0xcc409802f0ffe 0x1fb2053c0990f56 0x2a8413b86f7059a)) (q (w 0x119c20580111362 0x2022080c0331026 0x5a2053c101014e 0x164416e810187de) (w 0x29e42588011101a 0x102c2ee8467014e 0xcc409802f0ffe 0x2aa097c0990f56))) (q (q (w 0x4bc4048a170082 0x204c2ee84670816 0x2022020c0a70066 0x1042b18b19032e) (w 0x177423380990022 0x205420580331026 0xd4c33085488083 0xf843f08d8f07ee)) (q (w 0x203431f803d09f6 0xcc409846b0022 0x26640a8041100e 0x26604c84a71029) (w 0x201c00882011019 0xcc409802f0ffe 0x26604c88090082 0xcc40980111b79)))) (q (q (q (w 0x10440380990962 0x18a415789388067 0xbc4098643051a 0x1b42020c033100a) (w 0x33f44c440998b22 0x2642bd862b055e 0x181c2dc80411012 0x23b43ab8ab70b76)) (q (w 0x204c2f287690ee2 0x2660198805005e 0xbca053c5910721 0x2ae11385af03be) (w 0x2ac3c1880f03dd 0x1d5c16c828302ee 0x1e2436e85910f0a 0x205404c87ff014e))) (q (q (w 0x4be01981448133 0x10630380411029 0x44097c12f1025 0x26604c880d028b) (w 0x10920cbcaad06b1 0x1ab424b83310536 0x1b4469081d91982 0x247c4cc87571a02)) (q (w 0x6643b587690ee2 0x20342c88801101e 0x666019880507de 0x203c35788570825) (w 0x1ffc01988051002 0x28ec690419d805e 0x16440ce822703be 0x25920cec02f0ffe))))))))) (q (q (q (q (q (q (q (q (w 0x35442dc87010d86 0x1d4436e891f11da 0x6742d6875d0ea6 0x66401787ff05b2) (w 0xcc4028801101e 0x6661f7880d0b22 0x6620cecbaf1981 0x1a920f7c4b5097a)) (q (w 0x1c6c2d985ad03b2 0x9de48884cf07d6 0xa0e3ff864315dd 0xf841f9878f115a) (w 0x16440ef81d90b66 0x1dc43ab87750dba 0x101467d41df8bc6 0x10741be8373003e))) (q (q (w 0x1fa419883eb084a 0x77c35486af09a6 0x12c4400880f102a 0x1dcc523876b123e) (w 0x77e01988050bc6 0x25943c783970505 0x20541f083eb07e6 0x203c13b81df0b5a)) (q (w 0x164422084b11002 0x178c3b887571012 0x264367876a83bf 0xcc40288130bc6) (w 0x2640f781df04ef 0x51440688130a22 0x141c6db85ac83bf 0x4dc1e283e5065e)))) (q (q (q (w 0x2664523875703be 0x178c3b487730ee2 0x164404c88130aca 0xda20efc145101a) (w 0x1774234805703fa 0x7f616c848480af 0x29a43c7812719dd 0x15c6c781fd0ea2)) (q (w 0xedc1df84cd0f56 0x11a440685910962 0x28aa0fec02f0ffe 0x49c23a84fd1242) (w 0x110425887ab099e 0x2b1c27d42839012 0x20541ca863f142e 0x1c6c14184c512ca))) (q (q (w 0x16b43c781d90d4a 0x20044078a690b66 0x1ffc40484690962 0x2f643144283805e) (w 0x18dc40a86070c7e 0x1b7401787ff0b22 0xb643a888ed0eba 0x2052146c02f0ffe)) (q (w 0xbce27d82d58c7e 0x7f4146828307c2 0x7bc40481df08d2 0x164404c84b10a22) (w 0x363a0efc145101a 0xbcc1fc83f700ae 0x11a43ff8a690f1e 0x1d5c2f18813005e))))) (q (q (q (q (w 0x2fdc3c187851322 0x7be170880d0b22 0x179c3b488ed1a85 0x1ca40ce41fd9026) (w 0x316c3c287870eae 0x12f40fe802f0ffe 0x7bc40483ef096a 0x12c401988051002)) (q (w 0x265a0cec80d0b22 0xbc3ff82db0442 0x32442f741ef8b22 0x23b43ab81bf837e) (w 0x179c3b487711332 0x16441f781ef1026 0x16440df41fd901a 0x1d5c3b488ed1332))) (q (q (w 0x9dc48841bf8ee2 0x178c0df83bb07d6 0x1104400880f1026 0x6740ef81fd101a) (w 0x9de04c81450a22 0x88453483b30b65 0xbc23487ff051a 0x164425887ab04ee)) (q (w 0x77c0fe8809101a 0x2640a28511033a 0xa343a58d3084ef 0x1444400802f0ffe) (w 0xa0e0dc8145101a 0x34c431b80410ffd 0x1dc43a588ed0eae 0xa0c40985e30ed2)))) (q (q (q (w 0x20342c8880107d6 0x13140fe88090372 0x77c13b82e9099a 0x144404c8145033a) (w 0xa3411085b28083 0x178c409802f0ffe 0x7f44048041037e 0x14442c8819d03be)) (q (w 0x1060a2880d0132 0x116427d808915ad 0x13341bf40898b9e 0x7dc2f74099898a) (w 0x1f0466c4145831a 0x2a24403419d8776 0xcc40280410373 0x1f445b88a688083))) (q (q (w 0x1ffc6c78b230f1e 0x444068591005e 0x15a0efc469074e 0x77a02bc0110716) (w 0x20140dc805705aa 0xcc40280bf0066 0x20346f888068373 0x3c40a41df8022)) (q (w 0x10423e81df09aa 0x29a2007c02f0ffe 0x1e3c05f806b1426 0x77e0198805024e) (w 0xb740198c411009 0x77c3d5802f0ffe 0x1ffc008880d0b22 0x3c0dc848f005e)))))) (q (q (q (q (q (w 0x203c480400f8082 0xedc0dcc033100a 0x205425484a11b1e 0x104247800f1026) (w 0x316c0f78198801f 0x1ffc0538591096a 0x204c008802f101a 0x1c9447689910bc6)) (q (w 0x12f405341998e42 0x28c4390819911da 0x2034020848f0a22 0x4bc01787ff0022) (w 0x2752007c00f1012 0x15a2017c535065e 0x1062c885b90bda 0x18aa053c0c906c1))) (q (q (w 0x4be30385b71906 0x201208ac0330229 0x20520ccc0331512 0x3384404846900a6) (w 0x202c5788563022a 0x17740198805001e 0x4560088199100e 0x247c45a8c33028d)) (q (w 0x17ac3ba876b0cf2 0x3c405880115e2 0x4544098033100a 0x135c5b387aa83bf) (w 0x123c09585010962 0x20240dc878f0c86 0xf841f783e507e6 0x1dd45378199100e)))) (q (q (q (w 0x179440a876911da 0x45440981df0ffe 0x25fc09b8ca28333 0x295c03281cf093a) (w 0xcc402880f017e 0x1da4476876b123e 0x6641b9837d0086 0x202c2f28773148e)) (q (w 0x2bc408a8813001e 0x3e019800f1016 0x12842e483b70029 0x3a019c48f0952) (w 0x41b840439aa6 0x2c5bf4115882e 0x6661f383d68017 0x96a0dcc2af14a1))) (q (q (w 0x864118800f0bd2 0x23243b9827f02d6 0x2334337867705a2 0x340efc1d101c2) (w 0x2ce442985870c1e 0xf4c0dc8cb30c52 0x129c12283db07b2 0x183c0ef41ef8c86)) (q (w 0x18a459c88530b0e 0x129c12286431966 0x1f410c41df801a 0x77c1808309166e) (w 0xf3c1e5800d048a 0x4d40f784fb07a2 0x1f60588643094e 0x28042e781b90c51))))) (q (q (q (q (w 0x129c1c080b100fa 0x2f4528407d8c86 0x10e42e78629055e 0x1f632184a700fa) (w 0x23345f482e71219 0x11ac17784e3017a 0x2dcc56d413580fa 0x55428083e11b8e)) (q (w 0x227c1a98ae50f86 0xe2c1c088811b0e 0x11ac2328643094e 0x2f45f4813500fa) (w 0x2bcc181840080fb 0x244c1e68cb5001e 0x32d4007413580fa 0x207c09a83b90516))) (q (q (w 0x2cc44df413580fa 0x107a0aac173048a 0x123c00b83ff0d0e 0x4a44588ce90796) (w 0x5e062846909aa 0x2094122803702a9 0xa2c007817308d2 0x1bf201bc07d0c86)) (q (w 0x106431485390c0e 0xcc1bd8caf055e 0x247c4d788c10b92 0x19c433a86791302) (w 0xfcc0bc80c5048a 0x190c3d18b73154a 0x1f443988a3076e 0x6940f8853482ab)))) (q (q (q (w 0x2740d48c6d0f66 0xfdc041823d0136 0x1f0c48681550107 0x94403e82ef09c6) (w 0x19c448f8032813b 0x228c1228389071e 0x12545414033818a 0x9ec65781db073a)) (q (w 0x26bc46089590b92 0x19d44c0891f1192 0xe241c786710cde 0x5560628245000a) (w 0x1e8c45183b7013a 0xbbc271890d0106 0x94443981670f86 0x2cda01bc03700fa))) (q (q (w 0x1e8c1fb8aff03da 0x2bcc007817302aa 0x1fdc45181670f86 0x4d401b8a9910e6) (w 0x1f41db83810c86 0x5c01a87ba806f 0x225c54c828b001e 0x190c01b881b10d6)) (q (w 0x5c3de403780fa 0x11a4149800f006a 0x190c008887b0bba 0x23244a240178002) (w 0x1a84338866f1302 0x314321800f04a2 0x167c4eb8324806b 0x1eb42a6855311fe))))))) (q (q (q (q (q (q (w 0xd457987310ab6 0xd7c0b387c3121a 0x225c44f850d0bbe 0xdbc00b881f0fee) (w 0x190c17784e3006e 0x25c43d1401780fa 0x2fec4bf4035847a 0x19dc05384211ad6)) (q (w 0x1b344c0891f116a 0x31445183b70d8e 0x351418b4037866e 0x243401b8643166e) (w 0x1fdc01a82ef09c6 0x31419b817b001e 0x27600b807d10e6 0x167c0bf82ed1a71))) (q (q (w 0xcdc0628035013a 0x21cc0bd800f0f86 0x3f201ac01700fa 0x23468e811f01aa) (w 0x190c18b82c1166e 0x18b204ec4d50716 0xc146d987a30066 0xe04321809d047a)) (q (w 0x138c486881f0a22 0x1fdc3e18af305de 0x1f4439817b001e 0x351401a889f002e) (w 0x1f400b8873006e 0xce03e887302ce 0x3c1458a990331 0x3a01ac00102f6)))) (q (q (q (w 0xa2c57940378326 0xdbc3da8037014f 0xcc01a8ae50fb6 0x1e6200bc07d002e) (w 0x86c11e8b0b11e6 0x1f6c47482d1013a 0x1d5c3ba8a6f00fa 0x4a400b85e90ee2)) (q (w 0x1bc41b840338a6e 0xce00b807d0066 0x253c1828db31835 0x4a41c08643013a) (w 0xcc2068d4515e6 0x1dd453785110fb6 0x1f43da80170bd2 0xcc4d2800e8067))) (q (q (w 0x17a43ba8665048a 0x1dd45378797002e 0x5a019c0170bd2 0x20c12840359056) (w 0xde094864315fe 0xabc01b88d51549 0x2f43ed85e10fae 0x1ed42f487750cf2)) (q (w 0x914019886b006a 0x5c13c801700fa 0x120413287f8802f 0x1ddc008871c8067) (w 0x2f426588ba806b 0xde3fb8af30f86 0xe2203ec16710e5 0x1ed2041c2af1bce))))) (q (q (q (q (w 0x2764af80f70f2e 0x2c400a80e90755 0x102c232876f1656 0xe3400b864316b2) (w 0x13a206ac5e10006 0xc0c4a787c3121a 0x2d142358881003a 0x18a41d585850c1e)) (q (w 0x3417784e31966 0x190c253824101aa 0x38c6e38b7281d3 0x29c4258866f0a02) (w 0x227c2c88353070e 0x3de6c384a7017a 0x3dc23582cb159d 0x24341838ae881ef))) (q (q (w 0xbbc271830301ee 0xe1406a80170c86 0xee457440e981d2 0x35407480f79102) (w 0x2041fe850081d3 0x2b941c387c30962 0xc1c17e85a10432 0x227c1a981ab02d6)) (q (w 0xd4c007894f006e 0x3dc6c3889f196a 0x18a459b82c101aa 0x5c07480150c1a) (w 0xde0068643094e 0xf405884b114b5 0xabc01b829d08d6 0x3a400a860d0c52)))) (q (q (q (w 0x129c00b864301ee 0x2dcc013403781aa 0x4a457480b10f86 0x36c567828f0f1a) (w 0xdc2328b2b0596 0x5c321841701aa 0xc1c5368562804f 0x177454c82930bfa)) (q (w 0xde25486430022 0xda01ec07d1219 0xbbc271803d08d2 0x5402b803c81ab) (w 0x5c17784e301aa 0x9c03e87c2807b 0x2c1b48b5c80af 0xe9459e81e90012))) (q (q (w 0x12a405685850a0a 0xa4c2fe80150ac6 0x442ee8469142e 0xf400b864300ae) (w 0x14400a400b804e 0x1463218469142e 0xcc0b585210361 0x115413f815f00e6)) (q (w 0x1aec09088c916a6 0x2824460808104a2 0x18941578b3711fe 0x21cc12286291a06) (w 0xff411d860d09fe 0xf4028868f0a02 0x3d426b8643004e 0x2c00b80150902)))))) (q (q (q (q (q (w 0x54306877f001a 0x5c02886430d1e 0x20c31640338016 0xcc1fc83a90f46) (w 0x14434788730a02 0x190c01e800b09ae 0x18b2005c027002e 0x2a019c4a91b96)) (q (w 0xabc1bb403d84f2 0x1ed409484d70066 0x29bc01e809d0f2e 0x190c00585e90eea) (w 0x2202005c027002e 0x2c00081150332 0x207c05387b4802f 0x32d400786f10606))) (q (q (w 0x2c00b8867081a 0x2522005c00d004e 0xa8c095879911aa 0x219c2068cb5001e) (w 0x152c00740178016 0xa8c095874c8067 0x66c4398bd50066 0x2cd200bc00b002e)) (q (w 0x624280820f079e 0x2ffc44085e509b2 0x90400e88790ace 0x32cc2bd8b990b0e) (w 0x1194151800f0b8a 0x262409483fb08d6 0x2c25382870c1a 0x1db43cd40338c86)))) (q (q (q (w 0x542c2801d1102 0x30bc10d820b09b2 0x11ac01988ff062e 0x15ec00683fb08ca) (w 0xa1c30689891966 0x4a41518643094e 0x132c37240338016 0xc3e18b7301be)) (q (w 0xc4c05882d106c6 0x253c0958ae9054a 0x181c4c482a3049a 0x2c25382870c1e) (w 0x3400b80330c86 0x1465aa80f6807b 0xc00e88530845 0x262401e800f00a2))) (q (q (w 0xce00b80330016 0xeac16b872b064d 0xcc5ac8aa108ca 0xa1c2e285cf001a) (w 0x26243218017094e 0x142c04440178016 0xce2e785c509aa 0xf644b833711e9)) (q (w 0x2dcc05f833712d5 0x31ac028c8970f46 0xfec09580150b0a 0x2624321862d002e) (w 0x66c14380330016 0x15e3218b2b0016 0x5ac0b98ab1113d 0xe6c3d1822b186a))))) (q (q (q (q (w 0xf3c1e5800f00de 0x66c09488b10546 0x209426a80170016 0x15c2548b2b002a) (w 0xec43e1407d8c86 0x5c007839b0103 0x15c247800b0336 0xd344a0407d80fa)) (q (w 0xfcc0ae806715b6 0x1e8c5b980bf00a2 0x209403e8c6b049a 0x15c254801509aa) (w 0x66c4c486431656 0x18f2028c0170016 0x2fa45b98897066e 0x2c42e880670286))) (q (q (w 0x13dc15282870586 0x190c151824d0256 0x5c005819b1312 0x2fc01e405780a2) (w 0x1bc4c48643007b 0x2c7203ec00f0336 0x140451f83cf0796 0xb1426a822b14be)) (q (w 0x18342c38585002a 0xa1c3168b990b8a 0x15c00789890c86 0x20e005819b0fee) (w 0x14cc0b18b530101 0x17342e7861b08c6 0x163c1ef409d891e 0x8ac04885b100f6)))) (q (q (q (w 0x1ee313857b07e6 0x1bc03d85c50139 0xd34551407b8f46 0x1a3c212832f00f6) (w 0x20c24784ef09ea 0x247c33589af0eae 0x190c07386710cea 0x3c03780511312)) (q (w 0x15c0cd87a300fa 0x5c05f800b002e 0x2e240b8851280f7 0x30541db84951192) (w 0x2044b8866f05ce 0x39c3068585002a 0x243405f82870c5a 0x1f403d812909ee))) (q (q (w 0x262432182ef09c6 0x1bc4518051002e 0x66c3d18057001e 0x2140e8407b8016) (w 0xcaa015c3810056 0xac0b0807d83e6 0x189c2e6860f0476 0xb445cb402b9312)) (q (w 0x34401680f88103 0x84a016c38b014a 0x93c156802d17de 0x20418b821b0476) (w 0x123c05f802b0c36 0x190c26a83f70a02 0x1fdc00b84171312 0x1ec095800f00de)))))))) (q (q (q (q (w 0xae005819b00ae 0x1834016c5850029 0xac34782870c5a 0x2c0cd89890c86) (w 0x2624321806f007a 0x3c00b800b0336 0x2fc021402b80ae 0xae00b802b00ae)) (q (w 0x3c173806f1ab1 0x4443d8643057a 0x207c050831d0802 0x43ef800b022a) (w 0xf60158017082e 0x50c3cd806b0c79 0x174415180670256 0x4b419b83d5001e))) (q (q (w 0x28443d803d1036 0xac08a881f0022 0x262400b84170002 0xbd2005c6430016) (w 0x1b4c33780e102ea 0x443780050f42 0x6ac1ad817705b2 0xf54203401786a6)) (q (w 0x314a015c0110bc2 0x19c0a188d701da 0xb6401585d10c0e 0x2c06e801710ce) (w 0x4c57484070a12 0x2ba440d80110bc2 0x2ec4471402b8026 0x218454d8c03007e)))) (q (q (w 0x9cc1a0829f0162 0x145c0a18029065e 0x2e2413e85bf0a32 0x228c31485cf000a) (w 0x6340308174807b 0x38407282f512a6 0x29bc33b86d30f12 0xb6400286cd1192)) (q (w 0x130c57381748087 0x23b417a895301c2 0x1cf439a86dd0cf2 0x10c01e82d9000a) (w 0x228c420889705b2 0xf631486070006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,139102516093015),(2,67),(3,1769950938648330244),(5,16980385985),(6,163),(7,1376296),(8,2040039),(9,136901614182452),(10,14631420108),(11,1139527260870205505),(12,1121513960731222057),(13,9798992004),(14,1139536064345866327),(16,126451958202433),(17,1139537712270745687),(18,95119098552372),(19,1139534415078629429),(21,5192923331458751030685449487458356),(22,1139541013222342862),(23,584377824689584567674401726524),(25,633901168511321263677648855247),(26,981897982155620454),(27,626472923812681158665151455393),(28,8560320698774942154901),(29,2150183033198864486649485104529412),(30,348491185593009833413283836027179008450612),(32,115465624749958132241588307),(33,170982246268993),(34,9961593119610983661583),(35,1135024766794539060),(40,1139534415280136385),(41,9335174032859749687512),(42,9335174032859749425204),(44,495449291633688659),(45,59847953106111429574983815),(47,58491711151697928975909271040224993298),(49,1333121018260430853),(51,846777896962129972),(58,237501424386110),(59,50583239385108),(60,8560320669084906791044),(62,42041622582409276398581603036269150260),(68,42540387359063845367267926364443574487),(69,196819494387799),(71,846777896961876020),(73,139103053717710),(75,62870046294216368882516103),(76,15053020597939398524959),(80,136902151184436),(81,75263823593770421912248452),(84,69219305198682468769243342),(85,13578244850608490659885),(86,77380587521266241387331744),(87,56631425908783),(90,69823657410009289765150852),(91,9187455935386055524416),(92,6510256169),(96,549499634591768623),(97,2494998853555208902241349538431006),(99,30528992889942942473682949),(101,117107988783156),(102,117107988668468),(103,76473745596118427185618997),(105,228705532649518),(108,55531511914516),(110,1139528367697559616),(117,16913473761),(119,963852240383819841),(120,9334921798841399500947),(125,117660629778485),(127,60479649521695),(128,60479649857598),(129,10551960999658288291871),(130,1035933473921753152),(132,1657381294231265321),(133,76170591758970140204089492),(135,21475368977),(136,9335016377178527531072),(140,56631359045663),(141,30528513198035832360042501),(142,13578406980197492211757),(145,53332488618037),(150,1026938377012428841),(151,107603732989098573951705156),(152,436900846270660639),(153,267427088820346116531546497086),(155,180326282944580),(156,463926293265129510),(157,15532635927911988576300),(158,59485103001838242485635442527357485100),(159,226505636978750),(160,1441218408326119489),(162,14094924821460748214319),(163,7221379702755242727682440572600360),(166,881516076996489590781413589032),(168,15089756444153048276996),(169,123159530176599),(171,828760198978109492),(173,92919806599220),(174,125905424130100),(177,125905155432500),(178,6510215199),(179,5704687647),(180,495449291633590334),(186,32038969482772916761436166),(189,55531041890345),(193,6510305367),(194,2150185509078721655943255445323820),(197,25300942913),(199,193520556703775),(200,1477237308465479748),(203,6491138680622163433941286556680198),(206,1657385142387859501),(207,15436669071),(208,12013690932),(209,500954132370763483525910338882006084337704),(211,71637304380335269904613428),(213,56630687875110),(221,1878056575655247892),(222,1580821747216007212),(223,207264854704175),(224,20804157471),(225,25300942910),(226,109407917293636),(227,13909390025410459738174),(228,66527634841684),(229,1044962113653293143),(230,8121016382),(231,1531279404348096532),(232,102266259734690),(234,1657520382855127085),(238,202315508588581),(240,53332488618004),(241,1135024214086041652),(242,60480387817520),(243,24696938593),(245,846777896961998900),(252,1612459097813557295),(255,170427658133519),(256,56631359103041),(257,58035007166108946034851892),(258,129359121261711106125381646),(259,77378373727300121617637428),(260,633901772789642016570379354272),(263,1139537163924217958),(264,1878122546353291284),(265,846774597487591476),(266,846777896022474804),(267,1026937276158713920),(270,6490633543660572011995914073243689),(273,495449291499053073),(278,436900846270799934),(282,547232368628052524075070922804),(284,103916265185332),(285,869296994543485073),(287,1112492474402897972),(294,106115288604724),(295,12550823988),(298,105565532782645),(299,10000326709),(300,1860039978256760836),(305,103914923008052),(307,1139514621251829812),(308,1022420481855488052),(309,1022418281489924148),(310,77380587620352029118365748),(311,1032498819066385770107799896116),(312,1026939476591665204),(313,77380587498732847335899188),(314,1139542110049198132),(322,633889380303826197060912398352),(323,9445872513898734166068),(324,9335178538107838930996),(328,9445854497302006734900),(332,3969954613918662087114771764709850728230264878),(333,1824004582758588422),(336,1008859098793811989),(339,1130525566757953671),(340,7382507580),(341,1112492474402766900),(344,74659729681894428019818548),(347,51177306289150289321057413485004210182),(350,9445854487954815524916),(351,9335097462319832473652),(355,76471347276163675183022132),(358,83023128199221),(359,6510272591),(361,59489200056007330630532099527917338630),(367,6912925761),(369,1067465274826399796),(376,67077122301983),(379,896276805899296833),(383,126457663250599),(385,712735),(389,959370087072161844),(390,53332152950832),(394,9335169515514951745656),(399,107607015996085506029576196),(400,574473397570477062181033656372),(404,8449455563653923258420),(405,9335083949869669654580),(406,8523409190181766955072),(410,574473397238435683150463270964),(416,959370085729984564),(418,9335174016364457689140),(420,116561924366468),(421,125358017388676),(423,626473226044163086669726621881),(426,126037453499314669202612276),(429,6912925703),(430,99143944944950097314693188),(435,35738154827784),(436,126457663250566),(438,193520556818511),(439,116556286443604),(440,117661972242518),(442,462801633230767016998571444031535125348372),(444,54504352029562670621589363097424175112),(447,15053020595190753755202),(449,495449289687285801),(451,6912983127),(452,18790916113),(455,6912622599),(457,53332488298516),(460,871594416375427372147363979282),(461,8120868905),(463,1657385141381210181),(464,6896289168210393001981406527668228),(465,886467830881747137868582928404),(469,1153060606586691772),(474,262472608284849956900372332588),(476,1121513967912951894),(478,487338849928801524487330248098301910466564),(480,27490340995080),(481,27716673615),(483,1067474615104446544),(484,138554371571901),(490,77380587633840832062988373),(494,56629211316271),(500,23623114829),(502,1657385142790660173),(515,9335088446873300566118),(519,15384998935372755279892),(520,34894712081029256872382425512665243959611923726366),(522,1657381293090267177),(525,7464199112991943486774798014808080),(541,218257487446025),(546,4058770140507771895876),(553,14094924821460748320806),(557,999917878962077846),(558,869298643609600052),(568,180326685523973),(572,1531276106215890964),(575,138553900933207),(578,227056063922238),(599,138553499295951),(605,162734633459748),(612,235311394046032),(617,4021840609816753848364),(627,495449291633688638),(645,8523409190731657134287),(647,8191327264457945768071),(657,991239),(673,4058747620308732420134),(695,96724396223269460072841222),(699,32946955232168386186657838),(700,1720571877149884486),(705,69219231389185426411004063),(710,138554371571884),(713,196819494387791),(723,196819494387759),(724,3137817),(759,1612356293946564646),(760,549499634591449126),(761,626472923997202648096340353192),(762,227056064061502),(776,9076816018191838306482),(780,262474421747438423178908016702),(792,1121514519010222121),(798,454910296172298248),(803,180325276221445),(807,186923486978116),(808,1751958533056086060),(809,9076843046387410387110),(810,495455339148984400),(811,1823994134176776196),(812,1842008532686258180),(815,227055459901478),(817,18790817812),(818,3547445),(819,436900847075991583),(822,3547409),(825,3449113),(827,3514649),(828,3547417),(831,62870636662092569238446220),(832,4464589483686459064364),(834,11807177273348322762798),(837,292756518183534600),(840,1052282282542366818660633903170),(841,138552692973661),(842,5192923325111779774727307114897495),(846,3449129),(847,3481897),(851,15681344921750932439087),(854,1819512527466643500),(855,1842030525603495980),(856,14499618272979467206722),(857,14942340130748496445506),(862,8560320698775009263749),(878,3547457),(879,1121518367436087446),(881,14462706768234515324934),(884,222659225337862),(886,1265571975343562822),(887,20871020552),(890,1445702215133593620),(892,14610298737421724516418),(895,123160269267102),(901,3514709),(904,66527567814721),(907,3514711),(916,3514721),(917,74357239914028594649202823),(924,3481957),(929,3449191),(939,3481969),(943,1860053722890649650),(944,270245117116448776),(946,51177427936563469212387987540404125700),(951,9335065929974743187604),(956,274853518764904977228000968708),(976,227054990180414),(980,9187478468785342161058),(985,14228693133),(995,71939646596776409890603142),(998,9076843046387409870887),(1006,1139534415213011092),(1021,6510272553),(1025,2293813),(1037,1139536064413335652),(1039,1139547059529613432),(1044,4058770141607484588068),(1055,1657368647431487533),(1061,1139536064412590180),(1063,21542658055),(1064,9335174023513430990996),(1065,9335174023513430991036),(1068,20804280373),(1072,1116972980930379896),(1087,53332488126472),(1093,74357129229057799958372487),(1102,881501563282706316697627066372),(1106,8120336401),(1108,22542538670097),(1110,175926223011871),(1111,2891796),(1113,945818230016643573154753036332),(1114,3416421),(1120,169330495422517),(1121,3383639),(1124,3383607),(1128,59157542524970948425174553170742149140),(1131,210014909030462),(1132,224868919058498),(1133,67077591801916),(1134,53332622516244),(1138,436896996973330492),(1139,1139533865389334624),(1140,20804255797),(1142,3383679),(1144,169337474687026),(1147,1157564209166024768),(1148,141303955062848),(1149,1153060609405583580),(1150,1134995623226376222),(1151,869299742987010207),(1154,911157118063788429125494358060),(1156,8120967262),(1160,2150173131189928875084353894891550),(1162,3137889),(1163,549495785898360912),(1166,1603336998251692068),(1167,3416405),(1170,436899745752399932),(1171,56629211414569),(1172,9445872513899271258321),(1183,3137857),(1185,222655533981702),(1191,869296994543542434),(1193,21475369008),(1195,864777995578507317),(1197,9150589481488032718968),(1198,210563859578960),(1200,238051180060713),(1201,1153060608666992819),(1202,262470492037476332793191841836),(1203,1153058408905760952),(1206,499952891260813361),(1209,1031444175731146949),(1210,77380587498732848208527522),(1211,1477236208819552297),(1212,154487893975120),(1213,210013633888318),(1215,32039670540121858879045636),(1216,3416373),(1217,2793781),(1220,139101174472756),(1223,16913187028),(1225,180326417072136),(1226,544989986912116756),(1227,495449289687285808),(1228,3383655),(1229,210013231210558),(1230,202317522141229),(1231,9335052421375286984858),(1235,15435694147),(1236,1720563080452825150),(1237,227055460081726),(1239,3481929),(1241,30528956037008634526974032),(1243,34088082022438),(1248,50583239548948),(1249,226503757905980),(1251,53332488675393),(1252,53331011903508),(1255,20804059167),(1256,1842030526073356337),(1261,549495785898246175),(1265,1878056575655444533),(1266,175926222913567),(1267,3449161),(1270,609131789255712101701691908149),(1271,68010194889106355112902815),(1273,2150190453584585897409895756611588),(1278,1661854653530554376),(1282,520010610647854079041103486562523800879150),(1290,194071990353982),(1291,1139547610023682263),(1295,53332018856004),(1296,9076843046387410083975),(1297,16913473632),(1298,1139533865390080096),(1302,1026926273861558336),(1304,23623114844),(1305,8412670166289969750057),(1306,21475369001),(1308,74357461270451130555687062),(1310,19931496456),(1311,26391030841364),(1314,162730942472230),(1315,3514697),(1316,9076770979996406390825),(1317,29058301960),(1319,1026874047126208553),(1323,186923755470933),(1326,1819630178432196661),(1329,117658348167263),(1333,1612349146651058246),(1335,3547447),(1339,194070312558660),(1340,9076798002144061571207),(1341,180326417088553),(1342,8120967199),(1343,954842293960605716),(1345,32039854985043497655459884),(1346,2793492),(1348,712789),(1349,1603340847884836949),(1351,2629913),(1355,233653603672112),(1356,1139547610023649464),(1357,35738289045524),(1359,1121517267924459716),(1360,1139534415213011077),(1363,4058770140506563838017),(1369,66498853138076352968785928),(1370,20804182054),(1371,210014909030494),(1372,3800466180030438432830),(1373,9187514498681872752846),(1385,7220787912409933663549492291813412),(1388,414377899525832712),(1391,33551491928950896100589612),(1393,1121518367436087431),(1395,210027525054511),(1396,1139547610023633080),(1404,74357461301979076927676551),(1407,77378373745326614956466321),(1409,66527366463575),(1413,126458065182804),(1414,188023401275411),(1428,1153060608666992763),(1430,945897420524478472482460401743),(1433,14228299911),(1435,1139516821281816738),(1437,1130533264211607716),(1439,138553766617157),(1442,77380587498748243787415740),(1445,1153058408234655928),(1446,8120705065),(1449,9150553421901131186296),(1450,991273),(1452,1139534415213011140),(1453,123154966773841),(1457,75264081708555524902273188),(1459,210027525423135),(1460,196819494412358),(1464,3023129),(1465,136349106503689),(1475,53332421550142),(1476,20804255763),(1477,23623114843),(1479,1153060605445120093),(1480,130307430523052),(1481,53332622876734),(1491,210013231112254),(1502,8120336392),(1505,1842148723640483846),(1506,29140413874196),(1510,96724396223269460072611846),(1513,25636356155),(1515,990910129817288852),(1519,1603336999258398788),(1522,3514388),(1524,991252),(1531,210014103388219),(1536,238048629997628),(1538,21542109192),(1541,4362584081),(1546,2550390792),(1547,8412688192243149996164),(1550,495449291633590320),(1551,74357129233564152391516306),(1553,68916815471344631917691028),(1555,197366498344998),(1556,14942340134597927993410),(1560,1121517267924459668),(1564,6913007703),(1569,27716730945),(1572,222122824515649),(1574,463906498968625160),(1575,9335083949870810767524),(1576,3579091739247865643028),(1577,1603336999258464292),(1579,53198639737299335484866695),(1580,56631627358249),(1581,210014103412795),(1584,170428664791071),(1586,130307430326404),(1587,170431214927879),(1588,51509735027119074660946957828498800644),(1589,991317),(1592,1139528366354800704),(1594,9335174032859279851704),(1595,1139533859148005463),(1597,202315508867120),(1602,9335174032858675683512),(1603,1657384043010195473),(1604,609136020532996765652402487430),(1606,495449291499372592),(1607,9335178527112722612397),(1608,202315508604967),(1611,9076770979996407218326),(1616,9335174015816044126392),(1620,3800484189481279455252),(1621,477902286077402023408285507729),(1623,22012264465),(1625,9445872506202488479932),(1626,6912925737),(1631,153934379515921),(1632,911157118063833467322133741634),(1634,999917878961823879),(1635,999917878961578119),(1640,9224480049372071608498),(1642,20804280370),(1643,8276169015705129729179693307510850),(1645,532533),(1653,990910679573217413),(1654,74357129229057803783684231),(1664,196819964190727),(1666,3547189),(1670,1612345298024448007),(1671,252559716987521837668862312452),(1672,29058670645),(1673,8120705084),(1676,1531274456545263635),(1680,202317522280496),(1683,1008926177124515936),(1697,25636487227),(1700,193520556818524),(1704,210014909087809),(1709,6778789973),(1711,153936393183252),(1713,125358352932996),(1717,18790645767),(1719,60479649800257),(1722,2150158270771006118245676664365102),(1723,55531847458896),(1724,1387137825308483604),(1725,27716493365),(1726,76473819383094722090934476),(1731,139103723774005),(1742,53199193144132843315757192),(1743,2293765),(1752,210014908694575),(1775,9187586560124268249257),(1776,13134568224772870938629),(1777,193520556802065),(1780,197369250168894),(1781,9445854497301805334697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691461 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c02bc2d9038d 0x21f441a888100d7 0x32cc2bd803d00f7 0xac0058005094e) (w 0x140a68866807b 0x22d448f87750cf2 0x65a040c5e90ed6 0x72407085230166)) (q (w 0x29bc33c80810002 0x207c2f487750dba 0xac01e80dd1036 0xae0c3800b000a) (w 0x1400081c90281 0x1dd436e800b01ba 0xf631f881f0bc6 0x1dd433c8005028d))) (q (q (w 0x178c3b588b5123e 0x206c4338337103e 0xac31f8187007a 0x2c002807a807b) (w 0x1433c868480f7 0xa6431780428103 0x131c260857719ae 0x22d404087191352)) (q (w 0x1abc06987550f06 0xaec15982210276 0xb6400282f512a6 0x335c6cf87788087) (w 0x19cc3ab82811712 0x232447683c30bea 0x1b5c36c884f1786 0x20616c80050da6)))) (q (q (q (w 0x228c42088970086 0x18fc01e807b0006 0xae0c3800b0056 0x225c16c808105e9) (w 0x15a01ec8a31082 0x1408885e30392 0x2ba2021c0010016 0x2c01e80578026)) (q (w 0x5c1b7403d830e 0xabc0218001007a 0x15c42040178056 0x402180171066) (w 0x164c20840018016 0x23244cc88ed18c2 0x125433785c10b72 0x1452b88d1039e))) (q (q (w 0x2fc19b850910fa 0x21ec545857d0afe 0x5e05f8a850022 0x73c032849d0779) (w 0x291c38580e714ae 0x1cd439d86791332 0x2fc19b85090e7a 0x21ec4338017007b)) (q (w 0x138c002801100ae 0x2c41a887d030e 0x5c6898880802f 0x2c000883510f2) (w 0x20ea000c02b055e 0x11ac008863f0d2a 0x3744208835094e 0x5c66d8000802f))))) (q (q (q (q (w 0x216463840178016 0x17a43ba8a6f0016 0x35f200bc001002e 0x129c5a286290756) (w 0x220400885f28057 0x101a00ec4a7003a 0x207c0968011196a 0x2d5400b800f003a)) (q (w 0x18a200ec017001e 0x218202bc6271722 0x254007807300e2 0x114a03dc21b0452) (w 0x2062c8899911da 0x52416989f31a19 0x9842df82470492 0x7c0a8408384ba))) (q (q (w 0x335200fc37d06e6 0x38433788c91382 0x262406e8499017e 0x1b4c4a9408590ce) (w 0x4443d82290102 0x28f425d409585b2 0xe2c256409d80de 0x19a402240a58702)) (q (w 0x1ac4048863714f6 0x126c33688ed13ce 0x1d443aa84b5097a 0x276c48b8c8d0eba) (w 0x1a411583f5190e 0xbc43db40458b22 0x181c022879b15fe 0x21f431686290af6)))) (q (q (q (w 0x4443d87df1092 0xc62022c3b90c82 0x16ca034c23b024a 0x8ac1fa8cbf16e2) (w 0x298c47f80690f36 0x21ec3ef859111ba 0x2f41dc86410022 0x11416489890582)) (q (w 0x139a022c00f10ee 0x2463db8a6305ce 0x24410382230f35 0x3c3ef80190b22) (w 0xee4320801110f6 0x2c022848f10ee 0x11605e83928033 0x307202cc05918a1))) (q (q (w 0x2462c8822907de 0x39c29d8a970ce9 0x8a403789c9147e 0x20d40b98094814f) (w 0x4443d800f0032 0x21e40ae8b628033 0x16b42f7857702d6 0x1d5c31b8bf7028a)) (q (w 0x1c9c10d899911da 0x28c464684b50e42 0x21dc1db83ef02d2 0x16444248ae90126) (w 0x64009801110f6 0x186441a4095891e 0x212443e846d068a 0x64009801110f6)))))) (q (q (q (q (q (w 0x254247886710ee 0xaf400b40d385a2 0xb4400c809501a6 0xaf4099887881a7) (w 0x4443d884910fa 0x1d7206ac01910ce 0x21dc1f785ad1802 0x15ec15780d515d2)) (q (w 0xa1c3128629106a 0x4443d859101a6 0x34e16880190026 0xabc4c482f51069) (w 0x1d5c2d6857b0c5a 0x18dc3c487850dba 0x2ba404a887707de 0xb44008887b0b22))) (q (q (w 0x6406980130c0e 0x36c00b846c81b7 0x34c2e28deb0c02 0x11b200bc0190026) (w 0x4c6f586010002 0x57411f40018032 0x84447d40d384da 0x16e417a857b0daa)) (q (w 0x236c16c80d5017e 0x34c1578989106a 0x21ec2c888670002 0x600c80130022) (w 0x265c25e849b1ae9 0x404304860b124a 0x20d40fa88db05b2 0x21f4157898904ce)))) (q (q (q (w 0x21ec3ef85911092 0x457488770022 0x18da06ac0190026 0x181c2bd80db92ba) (w 0x164404a86290c5a 0x4574887707de 0x4443d80190026 0x183c02b400181aa)) (q (w 0x20d41898237129e 0x34c6f5800105b2 0x4c3ef801701aa 0x2fdc1da40018032) (w 0x1e241f680ab0c76 0x232453787570da6 0x90c43c827d0d96 0x8540f581f502ba))) (q (q (w 0x212443e80ef058e 0x4443d85910fbe 0x18fc43b82d90026 0x432088350032) (w 0x1d4c1f68964802f 0x2b4c41488b5044e 0x266c5fb8ba70aee 0x61202bc5090b22)) (q (w 0xfbc4cb8aa7044e 0x24fc02b40958aee 0x57443c82d905ea 0x21ec424887d0286) (w 0xabc43b88350022 0x157c297405783ea 0x34c04a887881a7 0x182c36988ed174e))))) (q (q (q (q (w 0xb6446d82f50c12 0x1644424887d04d6 0x356009801110f6 0x1b4c4768ba70129) (w 0x236c17a86090c16 0x377a04ac59105b2 0x34c29a85c70866 0x25443c855f010a)) (q (w 0x4443d884910fa 0x7d402b80d50026 0xabc31087df04ce 0x20d431f8877002e) (w 0x600c80010c82 0x5e00082ef01f5 0x12f44b2824711e1 0x13ac5c583e903b2))) (q (q (w 0x1d5c3968d210b5a 0x19c433a86791302 0x42c8884910fa 0x20d43ef8b3703ea) (w 0xfbc008887b002e 0x5e00080bd01c2 0x5c43b800b01f5 0x2e3c51840178002)) (q (w 0x19e43ab872d0b5a 0x1e6c1c483ef0cea 0x1f7c07f87b715fe 0x4008887b0b22) (w 0x21dc1dc8641002e 0x3ec00040178016 0x6dc0074001802e 0x664c481ea802f)))) (q (q (q (w 0x164a02bc15d001d 0x17440f540859332 0x34e6ef800e812b 0x2fda06ac1b3001d) (w 0x136c69340dd852e 0xb946d840df89ba 0x1be421d80e281cb 0x11e42c984050662)) (q (w 0x19e44ca841f084a 0x26643b5891f0eea 0x18aa071c5e30ed2 0x2a240e440e99676) (w 0x3be12980f081db 0x37a078c4dd0a1d 0x4455d40df89ae 0x3062ce80c081eb))) (q (q (w 0x239207bc00d0641 0x32406340f985b2 0x3260fd8144818f 0x22207dc56b0741) (w 0xc8c45940898b8a 0x45611b800e81ff 0x3a012c025001d 0x8f400741298462)) (q (w 0x4b62af800e8257 0x3a09ac55b001d 0x93400741418516 0x526119800e828b) (w 0x3a039c073001d 0x56c007407180e2 0x5460be800e829b 0x3a0aac17f001d))))))) (q (q (q (q (q (q (w 0x564007415b8302 0x5760af800e82b3 0x3a009c013001d 0x6b4007415f835e) (w 0x5f60da800e82c3 0x1592007c1b1001d 0x61c2b1417f830e 0x6160c382548303)) (q (w 0x14c20c3c1d70d01 0x8c107418980ae 0x239a011c44118e2 0x195a021c4410086) (w 0x226a0c6c29b1a32 0x199a0c9c8a30022 0x1d1c2bc4197897e 0x9145e241998f0e))) (q (q (w 0x6960a4867e8337 0x21040d4c00b1155 0x27c024809a835b 0x50c05e819a8093) (w 0x21d204dc1890a62 0xcb441d409f98d6 0x4b454588848337 0x6c66448c96835f)) (q (w 0x4d4286815d0d79 0x179417381c282bb 0x116c0cf81208367 0x12c46f48b688243) (w 0x177464b86df069a 0x6c620581b0833f 0x5a0dac07118ad 0x54402681d1004a)))) (q (q (q (w 0x6de0058832809b 0x5662c381590a5d 0x20fa0dcc9d106fd 0x15c2b041c383ae) (w 0x2f7a0e3c16102fa 0xb8c10a41c9867a 0x14bc2988039075a 0x514286813500ae)) (q (w 0x1c406b805a83af 0x241202dc36502b6 0x9a401c41d995be 0x77e127861083b7) (w 0x6a0f4c0d719d9 0x71a038c07100e6 0x13e1b482ff009e 0x2f5a039c5230dd1))) (q (q (w 0x15b46a841c792e6 0x12f411641eb8ae2 0x7be4ce81d883db 0x2ae208dc33f0235) (w 0x18aa0f8c4bd07c6 0xfc455941f38ba2 0x4c20fbc7a316e6 0x16c0fb4131897e)) (q (w 0xb3412b81b083ef 0x102c2338c3119d6 0x7ee09a852e8363 0x160a0fec12d0bfd) (w 0x440d8420789ba 0x82e24781b18bba 0x198a016c0330059 0x235a019c2f9151e))))) (q (q (q (q (w 0x1264419420f8b72 0x1a4c5114211906e 0x8b60a48d9c8447 0x39c25e86910ce9) (w 0x2f424d849311ba 0x2c2c03783ef108a 0x82c24c85110022 0x8c40a081fc8463)) (q (w 0x82c10886410bba 0x169c09e423199b6 0x1e1c3a3899d1a86 0x126c2498be50eb6) (w 0x21ac28483ef017a 0xdbc43788451616 0x164406d413d8022 0x8c424c813c81b7))) (q (q (w 0x1bbc55a413d8416 0x21a4150817300de 0x6ba118c011110e 0x1904316857b007a) (w 0x44443884d1112 0x6ba119c12d110a 0x1c2c633859301f6 0x1b0436387410e72)) (q (w 0xabc46089e30d7e 0x142412280c70466 0x5042ff812d110a 0x221c43482a10462) (w 0x82c1088641027a 0x17740088cdb091e 0x31c1058222818f 0x330431988e8818f)))) (q (q (q (w 0x22bc27540fb897a 0x1b343ad83ef01f6 0x144405e885f17ca 0x2234249849b111a) (w 0x7fc648820481f7 0x2594541859915ce 0x4f63c3875b0d9a 0xad409e84bd1659)) (q (w 0x97c12e814f055e 0x2f943ad87870d82 0x2f442f88a307de 0x126c2478245112e) (w 0x31c44680fb0926 0x4f62d48d4281f7 0x31e06380fb1155 0x6b207dc5df15f1))) (q (q (w 0x2a20a7c0c719b6 0x191a054c4d109aa 0xd4426741af8672 0x1a7c4d7837883ff) (w 0x19140a08966840b 0x24a2105c0c7029e 0x255a108c4fb0112 0x14c096821109ae)) (q (w 0x20cc51188f9142e 0x177400884e30362 0x336c105848f08d2 0xd3a105c0c7029e) (w 0x50c3b040898112 0xe9415785cd0a66 0x161428280ad0c4a 0x14c0c0803700de)))))) (q (q (q (q (q (w 0x22426a80150bba 0x4423486451532 0x82c07580bd142e 0xde063814f091e) (w 0xabc316802d0c51 0x26044cc8d790106 0x1bc07386710cde 0x2f4417883d1466)) (q (w 0x4441d84690362 0x138c5118a1711f2 0x53c66d820b006e 0x28c2016c48f018e) (w 0xde05e802d115e 0xe2420d4083911a 0x1d1c0fc86791a86 0x1cb4366875b0f0e))) (q (q (w 0x16445188be5191a 0x48a044c3ef017a 0x6a404140ad87de 0x340e840839082) (w 0x48e00688fe818f 0x2bfa0a7c00d08b9 0x3413341a9801a 0x74600689748363)) (q (w 0x8220fcc00d1955 0x3405a4209801a 0x28e00680a2816b 0x8d2105c00d0f51) (w 0x340344211801a 0x36006804c80d3 0x632026ccdb0105 0x89c11087651306)))) (q (q (q (w 0x103c36a8a5d05f6 0x19c4073806100ca 0x83c20f4083881e 0x19c4337891f11da) (w 0x5cc4fe8d20831b 0x1b4115820f8b22 0x8162c782048447 0x222118cc8d0e4e)) (q (w 0x2242119c86d10de 0x8ca044c8930112 0x22604480bd01b2 0x9743ce82af0351) (w 0x1c3433c86650712 0x224434888514ae 0x1ab206cc245017a 0x4406c42339a86))) (q (q (w 0x119c23486410282 0x5042ee864103fa 0x226008808881b3 0x22443481670f71) (w 0x50432081fd01b2 0x22623384690bba 0x1c9c25e84b50d21 0x13b402c83370662)) (q (w 0xfbc2c88059943e 0x2dc419883b01b3 0x110405e8089105e 0x20a044c4670022) (w 0x213444488690572 0xb404480bd015a 0x20e026846908ce 0x228202cc3ef00b1))))) (q (q (q (q (w 0xfbc4d3801101b2 0x2f40268011005a 0x20c026846710ea 0x20c0268469111e) (w 0x87c0b789fc8107 0x100c0ec4089882a 0x1d5c20f80dd0386 0x19d448f840f11da)) (q (w 0x39c19886710cde 0x2242c880c515b2 0x44443806f02f6 0x11a4426846710d2) (w 0x2664535841e815b 0xdac338866f123e 0x3140568ad901ce 0x1644233886900de))) (q (q (w 0x442348045110e 0x116026802d0106 0x15c441e82d901b5 0x4b42fe40838ad6) (w 0x3660a08c84815b 0x27b41a68d1100e9 0x23dc44382d90b22 0x4409680ad00a6)) (q (w 0x27b203ac40b0bba 0x164420585dd05ee 0x33c4428887106e 0x177406c801100ea) (w 0x107c20282b680eb 0x35ac35d8703084a 0xb64150818d1af6 0x23dc4438869048a)))) (q (q (q (w 0x144409680ad00a6 0x20ea056c5dd0022 0x33e06c801119b6 0xabc2bd8b290ebd) (w 0x164c0e48a8b12fe 0x266439c8d6b1182 0x1c0c38486790cca 0x1424212811b0e1a)) (q (w 0x20f441c8a2d018a 0x336c12288f71066 0x1d405680cf01b2 0x11401b802d0bba) (w 0x288c0264075809a 0xf0203ac075006e 0x44443824502e6 0x2a405140ad817a))) (q (q (w 0x1dbc051caa1094e 0x114511840b015a 0x1d4037804d006e 0x23e405e868a815b) (w 0x31603788850296 0x17f406286450309 0x177405681810c06 0x4403a8037008a)) (q (w 0x1d241d140ad809a 0xa844b081730e1a 0x4444388690b22 0x31d40288184818b) (w 0x1d405680c50bba 0x1340168045006e 0xb602680371446 0x2c44f8c391119)))))))) (q (q (q (q (q (q (q (w 0xde01688811b0e 0x2102022c2d101b5 0x64201bc8ab006e 0x26645238751073e) (w 0x227a026c3eb0e8e 0x22046c3805185be 0xde4558037005a 0x87c172816d136d)) (q (w 0x2b628681fa80eb 0xc3c094830903a1 0x33e08a80c6818b 0x1b411582311bc5) (w 0x2c420406d87de 0x4423f888281b3 0x14bc08a858c81b7 0x34143964017802e))) (q (q (w 0xb406d40dd89d6 0xfbc06e40db806e 0xdc01680010972 0x1644376880281bb) (w 0x4444380e786a6 0xdc01680010237 0x21da06dc0db01ba 0xdc01680db0236)) (q (w 0x376000888281b7 0x20ea016c037005a 0x2ba4008814101ce 0x288c0168a89036e) (w 0x39e01b80db09c6 0x2ba407380270309 0x288c0168a89036e 0x336c01b80db09c6)))) (q (q (q (w 0xb60828836804f 0xde1178c290d71 0x9e05e8be9004d 0x2f603280291325) (w 0xb04164812300d1 0x12c407d40698352 0x39e26e81e881b7 0x7e1ae801f0dcd)) (q (w 0x229c6a8800b1079 0x20d2082c5710ada 0xd3464b411b8016 0xfac061897a8283) (w 0x6fc17280e507ca 0x21d2061c76911da 0x18240ff40e5836e 0x23b416c8d51090a))) (q (q (w 0x46c441414b8b22 0x33e09480ce8237 0x223a0b3c0fb0035 0x444421416d98ee) (w 0x30a41b686b282df 0x21da0bdc3e91716 0x39443441858236 0x6a62de8ad28323)) (q (w 0x22220dbc0ed10f9 0xc0724105820a 0x616473818518d6 0x77a0d1cd430345) (w 0x3e20e1c0c7004e 0x3e618682d9030e 0x61e453886300d5 0x2e2c1f481bf03dd))))) (q (q (q (q (w 0x1d5c3b9872907de 0xca20e4c5910ee2 0x1e9406b821103c6 0xf841f9812113de) (w 0x11940e9899d0246 0x1ab2090c02709ae 0x23f406181210dd2 0x350c3e281c9111e)) (q (w 0x14dc2c881b31a02 0x266445388630a22 0x1dc43ab876911da 0x210c44181450bc6) (w 0x6a090c027030e 0xf2400b830b1442 0x2b40ae8189075a 0x15c2ef850d026a))) (q (q (w 0x228200bc027028a 0x61c42180170242 0x11a00bcb551106 0x210c00b80270882) (w 0x6fc0d14017830e 0x1ca43b488ed0b22 0xfbc3b887570ee6 0x61e21a82128243)) (q (w 0x6841a0861d19a1 0x9c0c3862a8343 0x23b40f5806a830f 0x68e00285eb0ed2) (w 0x7a0d0c0270341 0x2ec05984bd0076 0x2f940908b8b1212 0xc20b83ef07d2)))) (q (q (q (w 0x1dcc3948a47000a 0x2c45f2401f8bd6 0xee4c48145042a 0x1d5c28881e7003d) (w 0x31a00fc5eb0ee2 0x10cc027832b0252 0x35c53c81e908c6 0x16440d987b901be)) (q (w 0x8fc20585e1110e 0x19c1278269189e 0x51410a80cd0036 0x9c02b89890682) (w 0x56c51080d48177 0x6c05d80d5826a 0x9a411f8215019a 0x20dc4c481450682))) (q (q (w 0x27ba05dc02700ae 0x1ebc093841b07c2 0x6cc6a187930186 0x66c1978591195e) (w 0x2ec253800b16b2 0x14001801f020a 0x1dcc523876911da 0x5c2f587710eae)) (q (w 0x2124035401f8346 0xec08840bb8006 0x105c2f187730176 0x7c0db8057002e) (w 0x81c0b34017804e 0x29e200fc40b068e 0x6c2058433040e 0xee01380cb019a)))))) (q (q (q (q (q (w 0x6c049843101e1 0x2ee01380cb019a 0x222a00bcb55002d 0x19540b084b10096) (w 0x31c2bd812902a2 0x174411f8c8f03e6 0x15c4c48067049e 0x4c069404b804e)) (q (w 0x292451140c3804e 0x22ac23385dd0186 0x177406140d3802e 0x2ec31440df88ce) (w 0x9c2e585c50426 0x48615782a88223 0x177c44f85910222 0xfbc16c81310f86))) (q (q (w 0x9cc1e389628223 0x59e01383ef0426 0x2ec5f284c901d1 0xfbc0b380b10076) (w 0x1f0c44f85910242 0x4441f782d90262 0x37c42084e30c96 0x9c00b80d300ae)) (q (w 0x6240d0801e8077 0xec2868135015a 0x192c09887c30222 0x138c02b840b05b2) (w 0x37c06983ef1082 0x1f0a01dc027002e 0x164408c804b0176 0x21841f7840b113e)))) (q (q (q (w 0x37c0a28215019a 0x9c02b89890682 0x854066886101aa 0x5141a08269047e) (w 0x34c00b803b1312 0xee01380df00ae 0x1494007821b03c9 0x12e01380570af6)) (q (w 0x16440258121030d 0xa9c2e585df113e 0x33141a188410e56 0x32c43080a9198e) (w 0x129c2328b590016 0xec44687dd1542 0x102c00b805701be 0x1f7201dc02701a6))) (q (q (w 0x1b7410e404b8146 0x32343ae849b020e 0x164408484bd096a 0xfbc11480a70122) (w 0xe0c10286d88123 0x177c28682d912a6 0x217c4518091113e 0xfbc420822900de)) (q (w 0x227a048c03b002e 0x29e416c85df124e 0x119406588610152 0x22343ee8aa1094e) (w 0x102c00b88410122 0x246013803b01a6 0x28e03782291899 0x12c41b80a7910e))))) (q (q (q (q (w 0x34c04880110c62 0x23b4119404b8076 0x12ec04e86991286 0x35c4ad84628123) (w 0x172c2ea80f7189e 0x330204ec0270816 0x2f9425a849b0eb6 0x84c05888dd10fe)) (q (w 0x2440a18341013a 0x1f0c1a6835106ae 0x5cc08c82250a86 0x228c4c48511041e) (w 0x2242c8817f10be 0x223444f806f07de 0x34c01d804b0016 0x47a044c027002e))) (q (q (w 0x3f404687a3024a 0x24c09180c700da 0x10f4195848f0946 0x84c00f895b049e) (w 0x26242058341189e 0x14342ef800b111a 0xc540e3406d804e 0x2462ef8a38811b)) (q (w 0x136c4cf80f3003d 0x24418a808d17ae 0x102c036816316a6 0x36c430401f804e) (w 0x2c406580cd11ba 0x5943e1840b003e 0x9c005888d07de 0x34c025803b0112)))) (q (q (q (w 0x284650401f802e 0x9c069804b003e 0x227c09a81ca803f 0x25a01dc4b90402) (w 0x1c4430876f09f2 0x15c1a08273034e 0x12e0138127094e 0x6942c781b50f8d)) (q (w 0x6c415481550292 0x2b403c804b055e 0xafc0c4815d00ae 0x9c093850d026a) (w 0x218403f807a8097 0x2c40658a9b00f2 0xafc0ae80570096 0x1e8c093850d026a))) (q (q (w 0x1f0c01382d91816 0xec44680510606 0x5c455801f1102 0xd9a01dc0171082) (w 0x26dc0b88a9b02ea 0x217c45182d900ea 0x210401d822900de 0x25e4070403b802e)) (q (w 0x51410a80b107de 0x2c446898900ae 0x2c44687fb004e 0x5c45588810076) (w 0x30e406e4017803e 0x444508a23003e 0x8e4429403b802e 0x12e013885115d2))))))) (q (q (q (q (q (q (w 0x1c8433c8d9f04b1 0x12e41f784eb0e5a 0x262419a860480a3 0x221c16f883711f2) (w 0x15c009812d00a2 0x12c00f80dd0022 0x146013803b002e 0x1443fd8cb5110d)) (q (w 0x12c00f80dd0022 0x7f200bc03b002e 0x15200fc0270026 0xee0138989047e) (w 0x8fc0b08129029d 0x9c53c8cc7198a 0x1460cd88348097 0x202036c7a11385))) (q (q (w 0x21bc388407182d6 0x29fa03acc6b002e 0x2c400b812303f2 0x15c033824f042a) (w 0x1f203cc027028a 0x9a403c8587022a 0x15c0a288751312 0x9c00b8a7d0f6a)) (q (w 0x5c03a883316aa 0x1e60ee896480eb 0x78203acc6b00e9 0x5c43980bf0932) (w 0x85203ac07507de 0x4b4013801703b6 0x1ee01380570026 0x1ca45c48ba700bd)))) (q (q (q (w 0x1b6c46488ed0ce6 0x254c5c386d30dae 0x37202fc22905b2 0x1c40af407d9512) (w 0x265c17a821b0da6 0x5c00882d91616 0xabc096801300ae 0x1c6013807500f6)) (q (w 0x138c3248621005d 0x1c4017c2af05de 0x4b403d82b10bfe 0x5c03a80570026) (w 0x7a038c0a3004e 0x15c096807b005e 0x5c436807d0bba 0x21b402f80270022))) (q (q (w 0x1400b80710326 0xbe03a85e10022 0x14d4518832f14ed 0x4b401d887480bf) (w 0x9c050801700ae 0x88c08c828480e3 0xdbc1f780a10c82 0x9c00b80710bc2)) (q (w 0x1c600b883310ea 0x192424c862100bd 0x2fc02c405f89c6 0x17c01d86930b22) (w 0xac400f807b00e2 0x4c00b812d00ae 0xec4504059804e 0x4c09680591076))))) (q (q (q (q (w 0x1d4017801100ae 0x1c201dc027000a 0xbc03a803b0172 0xee0138066805f) (w 0x28202cc02702ad 0x9c109405f804e 0x1c6013821480cf 0x33203ac0270195)) (q (w 0x9c127407d804e 0x206013826280ff 0x9a2044c0271311 0x9c136408d804e) (w 0x25e013826e8123 0x9d204ec02704e1 0x9c52740a1804e 0x23e013808e8153))) (q (q (w 0xa22056c027050d 0x9c14840b9804e 0x336013823e8197 0xaaa069c0270405) (w 0x9c15840d5804e 0x37e013830a81b7 0xcaa079c0271139 0x9c0f140f7804e)) (q (w 0x426013835481fb 0x4a02ac02700a9 0x9c02b4013804e 0x446013814480af) (w 0x25200cc0270031 0x9c0a64095804e 0x960138024822b 0x11a08fc027028d)))) (q (q (q (w 0x9c0064047804e 0x48601381d6801b 0x1aa013c027009d 0x2c3d7404f800a) (w 0x11a406141318f8a 0x222402740c38bba 0x16e437a404f805e 0x14d446d82f5065e)) (q (w 0xabc3108591017e 0x4b400985ff110e 0x223400885dd00f6 0x5c43482d9009e) (w 0x16b2027c057005e 0x48c2bd81f916b6 0xcbc24780f701d2 0x1d5c0208421083e))) (q (q (w 0x1ee448f899911da 0x6cc3b587690ee2 0x223423985910bc6 0x1fc090807b110e) (w 0x1c4066803b0162 0x20dc0448111011a 0x5c4348057009e 0x13e5a68041805e)) (q (w 0x13c4468011014d 0xbc4478041005e 0x5c1cd8868809f 0x1ee017888f0082) (w 0x1e72053c06f1829 0x1ee403480bf1152 0x17c4438173014e 0x1ec446801111f2)))))) (q (q (q (q (q (w 0x223c020804f106e 0x106017801710d2 0x1040178a25131d 0x4c54c4041802e) (w 0x1a60ce81d8809f 0x14f405f8d5f0841 0x1ee2c885b70b72 0x12741ba83e500d1)) (q (w 0x2adc05f847901c6 0x247c3ba867900f6 0x1dc43ab89990ed6 0xb942c88d430366) (w 0x1da44768105039a 0x1428881910bd6 0x11040d18017005e 0x2282010c02100d3))) (q (q (w 0x1a4010883b0016 0x1b4c2b740218082 0xe3c36688c90cee 0x16ec4518c61015e) (w 0x210416c88d70b6e 0x15ba034c8ab0016 0x121403dc6d30cde 0xe3c24e891106a2)) (q (w 0x110405f841f07ba 0x16e42dd897b1146 0x210416c88d70c12 0x227c03488ab0016) (w 0x30c010801710e6 0x29e002802f0082 0x1d5c35380ab0379 0x1b7453789990296)))) (q (q (q (w 0x29c38687030e12 0x235c4bd85bb00d2 0x110401780051a86 0xb6444f85911146) (w 0x30c455800b1082 0x2f32034c0210082 0x19e43a18b891a02 0x1e243c186dd14de)) (q (w 0x2c42082d900d2 0x164445180051156 0x1040618021113e 0x31c03f806680d3) (w 0x6cc3e689ce80cf 0xfac23a8910814f 0x5ac1b980150cbe 0x15342a7834d06be))) (q (q (w 0x177c220858f0b2e 0x1dcc52387690316 0x31c03f80d2802b 0x1e4c0938159045a) (w 0x29c00a81311086 0x23b45238105195e 0x1dd43b4877314de 0x177c01780050bc6)) (q (w 0x1ecc19781210072 0x14bc1d683490062 0x26c020801700ae 0x56034850d026a) (w 0xd7c0aa81c30069 0x177c29b854d0a9e 0x2840aa8066806b 0x194c106800e80cf))))) (q (q (q (q (w 0x22ac0ac803500ce 0xe42ef80c3002a 0x14bc1d683490062 0x26c020801700ae) (w 0x3e034850d026a 0x30144a94015969a 0x28c43680bf00de 0xc600780170452)) (q (w 0x17ba01aca231155 0xe62f885bb184e 0x19e29f85bf0781 0x2fc0338a4b0e91) (w 0x20ec2c8806f02e6 0xc40c880350016 0x3c01780170042 0x2fc01940218082))) (q (q (w 0xb64114801510e6 0x84008800f002e 0xc61f28c7a802b 0x5c0c8839b001d) (w 0xd2007c02f002a 0x4400a800f01b2 0x3e020802f0042 0x27a00ac01706e2)) (q (w 0xbc00b80150086 0x5440f898e802b 0x263a00ac00f002e 0x4c06d801f0c7e) (w 0x5c02b8015025a 0x21b200fc00f0082 0x4406e8cb51512 0x3c00b801f002a)))) (q (q (q (w 0x23b40f58710801f 0xe6200ac5e70ed2 0x5e3948be507d2 0x1b6c46486731712) (w 0x5a00fc6d30dae 0x20f400bcbe50166 0x179c3b987750cf2 0x1d403e801a8043)) (q (w 0x1f408a8058805f 0x5ec09d87248067 0x254c62482270442 0x228c00fc2d9003e) (w 0x1aa00ac005002a 0x1400a888d1112 0x21040108836802b 0x5f200ac005002a))) (q (q (w 0x24545e9400d801a 0x454038402189d6 0x5a021c01b0083 0x1f402040578cf2) (w 0x79c00b40418036 0x1dcc3b886790eae 0x16600285eb0eea 0x62021c0df0085)) (q (w 0x7045f482430162 0x350c4ce86ac80cf 0x8641f9858f0dd2 0x4a40a880870f3a) (w 0x48c06381f903ea 0x64038807f004a 0x1da44768889109a 0x1ee404487710eae))))))))) (q (q (q (q (q (q (q (w 0x179c3ba8a6f00ce 0x32034c03f0222 0x16c188856105d6 0x1e7402e81250256) (w 0x3c08888a5177a 0x1ee404480690162 0x179c3ba8a6f00ce 0x22406f80410222)) (q (w 0x37c020400d8222 0x21a4006888e8083 0x122006c01500b2 0x241a58d63075e) (w 0x2d540064049801e 0x23c068400d98d6 0x22403f80ef0032 0x21f442480168033))) (q (q (w 0x1dcc3ba867910ee 0x22ac006c00d0bce 0x2b424789b2802f 0x23202cc6070b72) (w 0x22d44768507140a 0x177c1b2815b0aae 0x166444f87230e42 0x63c0f680210b1e)) (q (w 0xb9c1f781010232 0x22444b885f0082 0x22343e184bf0222 0xb9c5c9405b801e) (w 0x1f0c25f805b10e6 0x354073405b911a 0x17620580bb0126 0x14642cc859700f1)))) (q (q (q (w 0x18ac199857b0caa 0x181c2db8609025e 0x1c9c3ab8723116a 0x227a033c3ef09d6) (w 0x84033891703ee 0xfbc44b88a310be 0x19e007804100ba 0x19e44cc8d5f16d1)) (q (w 0x2f5c3ae87510162 0x15ec63284450b5a 0x14241f786070c56 0x118a034c00f0b22) (w 0x171406780e7004e 0x15ec2bb862b052a 0x3ec06b81110112 0x1d7402b875a804f))) (q (q (w 0x1a406080270b5a 0x12f407d889f0b22 0x17403384b1096a 0x102c020800907de) (w 0x22444b88a310be 0x21ca004c00f0222 0x225c02d80091ab6 0x5400b8881111a)) (q (w 0x2234054800f001a 0x2362004c00f001a 0x265c1bf81b9027a 0x16445c381f10afa) (w 0x226445082d90266 0x3c4218875114e 0x4c5a580050022 0x288c004864901ba))))) (q (q (q (q (w 0x224c00f400d8012 0x67a00ac00f000a 0xbc1a586ff01ae 0x30c46758a9f0416) (w 0x3c16c84670816 0x3c43df801e802f 0x188c04981970082 0x4c2338b4b091e)) (q (w 0x5c44d801e804f 0x10200bc011004e 0x2d2c571820b0c46 0x5441c40278026) (w 0x1400b4015801e 0x15da00bc0090002 0x182439082e5010a 0x13ac0b486550042))) (q (q (w 0x14242c883ef122e 0x12c400a80171076 0x40088005004e 0x193a00ac009001a) (w 0x316c2d684d30662 0x1c9c48f88ed0eae 0x88411387230e42 0xfbc24c8c8d09da)) (q (w 0x20e443588910b22 0x1e0200bc00f0022 0x235c05881430376 0x7cc30380950076) (w 0x269c00f40578c56 0xfbc041801107de 0x7c6bb886c803f 0x5400b801107de)))) (q (q (q (w 0x3c00a82170012 0x5e40bb807a802b 0x9c25881391886 0x444438889109a) (w 0x5e0078837110a 0x25c0c686d50add 0xaa41578057091e 0xe42bd817902ee)) (q (w 0xcdc2c882d90266 0x221c00b8869017e 0x221441b884d1112 0x440068001002a) (w 0x600780090026 0x3610584af01e9 0x1bfc06b81c5192d 0x2a7c017832f0696))) (q (q (w 0x102c2ee8c3119d6 0x3c00684b108ce 0x35c0a08198802b 0x137c08580fd0e52) (w 0x123c257847d1a92 0x119c20585dd002a 0x44450800d0962 0x2cfc50f400d8012)) (q (w 0x341f7800f10ea 0xc4a006c0091446 0x181c062857b008a 0x4c05c82090c5a) (w 0x1eea00ac6410112 0x1ed200bc00f0232 0x32401b401f8232 0x15fc6578d491a42)))))) (q (q (q (q (q (w 0x1d4c3c0856b0afa 0x111437587230e82 0x142400f83370212 0x164400a848f002e) (w 0x1404482ef0026 0x16450a401587de 0x1ef425f82e7031e 0x4400a889110da)) (q (w 0x5600783ef0c82 0x2b423180a506d1 0x1c42e885d71666 0x44c08b80250076) (w 0x33c189831b0246 0x2242ee80110032 0x5e0098ca10c82 0x164c4bf849d14ad))) (q (q (w 0x1d0403080650e16 0x6ec654863d0e76 0x174401d814318a6 0x142419b80bf07aa) (w 0x2214444888710d2 0x19046508017002a 0x4c008800d0112 0x37400780010012)) (q (w 0x3605480018012 0x60402a4013801e 0x5600785dd0022 0x221c4428c590001) (w 0x3c00480110026 0x20dc00a8a22802f 0x40048013002e 0x400688768003)))) (q (q (q (w 0x3e40b74001801e 0x2a24002844101da 0x271c16c813e8013 0x12e400488411886) (w 0x11c45540098002 0xbbc5818022801b 0x35ba009c441131e 0x425c830d12da)) (q (w 0x212c44c401785b2 0xb200cc00f112e 0x240088001002e 0x5e61c836e8013) (w 0x111c05e833b1239 0x22d446189e7063e 0x13ac39187210e4a 0xc45184b907de))) (q (q (w 0x42208019001a 0x2f40d440038012 0x279c18f844705ca 0x1c9445a88c31356) (w 0x13ac01087230e42 0x226c0c183ef059e 0x12e40028c391122 0x4001800f0022)) (q (w 0x5c25c80128007 0xc00480011512 0x5dc0ba80e08007 0x6ac036835b0cde) (w 0x213416c83530f42 0x223400888871112 0x26001800102da 0xdfc2388b0d0cb1))))) (q (q (q (q (w 0x13401f8a470e2e 0x10426384c10e8e 0x6041c3808b06a6 0x22402f80910196) (w 0x1644004883711f2 0x223400888870a12 0x4442816d111e 0x3c0018889109a)) (q (w 0x6000800302a6 0x307a001c4b116cd 0x26007840b013a 0x1ca006c337023d) (w 0x1444194013800a 0x33ac24f8c22802f 0x3ec05a850b005e 0x3c232840b09ae))) (q (q (w 0x1c0b986e28033 0x1e0028063032a 0x12a00fc18100a5 0xcc60b801b0102) (w 0x2742058c1f0b96 0x3c00e401b801e 0x107408384208043 0x18ac27982a68047)) (q (w 0xbc632802b0092 0x129c5508b5908ca 0x6ba012c00f0fba 0x16ac0798675135e) (w 0xcdc099803d0ade 0x86c012868910e6 0xacc4a982af0ca2 0x43c3d182f50576)))) (q (q (q (w 0x138c01a88a3000a 0x5dc44b85090002 0xb642c8803902f2 0x37846344027801e) (w 0x182408e8ad30aee 0x164c46b8c5b0b76 0x23b445a87571712 0x1b5436c88c91332)) (q (w 0xe40bb80270da6 0x225c00285910a12 0x9e00782d91146 0x1abc24e80990205) (w 0x1a0c15980bf00ee 0xabc01288730276 0x22b410d8221044e 0xd4451800513ca))) (q (q (w 0x1e8c16c800109c6 0x26bc09b4025821e 0x125433a80ff1222 0x295c08f8023093a) (w 0xcdc15d800109c6 0xae6b5856e8047 0x247c45a88ed0045 0x88401586710cde)) (q (w 0x21cc17a80bf12a6 0x1401287c30032 0xb6400088a3112e 0x3c0d18027113e) (w 0x2400187c28047 0x177c00084650032 0xc00688728007 0x23b448f88b50ce6))))))) (q (q (q (q (w 0x1b4c36a86d71192 0x14013889f0046 0x2600781a3112e 0x21cc0b8800712ed) (w 0x2e240018a450062 0x23b44f3869d0eae 0x1b4c36b86d91192 0x28c44f806f146a)) (q (w 0x225c16c80090452 0x13a001c00f0346 0x177400880eb003e 0xc007800108d2) (w 0x401088828007 0x2c41c40038006 0x1ab2003c00f1132 0x75428485a70026))) (q (q (w 0x350c0008003000e 0x1dc43ab876b116a 0x266427188ed020a 0x164400085e50ed2) (w 0x3fc09b83748013 0x73c2de85170afe 0x295c05f8495093a 0xc6358016801b)) (q (w 0x3f402140138002 0x5e08884650036 0xfc00b8b3f01c9 0x15dc28b80291a1e) (w 0x92c25884c515a6 0x2e242cc85970b7e 0x6cc0e089cf16ce 0x29bc002810d05ce)))) (q (q (q (w 0x23b43b588b50eea 0x2c00385e50ed2 0x3200bc00f0002 0x4c400c80e5167e) (w 0x4c00588a1002e 0x247c00480050236 0x1dcc523876b116a 0x17943b488ed020a)) (q (w 0x42718003000e 0x400181ad001e 0x1402780ea800b 0x1600080030236) (w 0x6042fe400796aa 0x5400880b70bba 0x1c01a81ad11ee 0xc002811b09c6))) (q (w 0x210a001c00f0002 0x11040d18185008e 0x16001800109c6 0x400184410039) (w 0x138c0028035001e 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h62 h63 h64 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R Z3101 u122 122)⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u101 Z2311 101),Z3460⟩,⟨(R u14 Z678 14),Z1635,Z2485,Z3680⟩,⟨Z972,(R u101 Z1889 101),(R u56 Z2769 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1191 56),(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨⟨Z406,(R Z4152 u62 62),Z406,Z406⟩,(R u85 Z1481 85),Z2358,Z3514⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2568,Z3758⟩,⟨Z1023,(R u37 Z1913 37),(R (R Z2853 u120 120) u127 127),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1231 u120 120),Z2170,Z3303⟩,⟨(R u12 Z473 12),Z1530,(R u63 Z2394 63),Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),Z1737,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),(R u57 Z2928 57),Z3976⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4098,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R Z1314 u28 28) u58 58),Z2221,Z3335⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u63 (R u27 Z1566 27) 63),(R Z2434 u127 127),Z3632⟩,⟨Z927,Z1809,(R (R Z2694 u100 100) u120 120),Z3835⟩,⟨(R u85 Z1103 85),Z2011,Z3052,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,Z1435,(R u101 Z2320 101),Z3488⟩,⟨(R (R u14 Z693 14) u16 16),Z1646,(R u57 Z2490 57),Z3712⟩,⟨Z990,(R u101 Z1894 101),Z2799,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1200 56),Z2145,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z443 65),(R Z4159 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1490 85),Z2369,Z3521⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),Z2583,Z3762⟩,⟨Z1033,(R u101 Z1934 101),(R u56 Z2869 56),Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R Z3314 u120 120) u127 127)⟩,⟨Z479,Z1541,Z2400,Z3575⟩,⟨Z897,(R Z1760 u100 100),Z2630,Z3792⟩,⟨(R u85 Z1066 85),Z1983,(R u121 Z2937 121),Z3982⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4115,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1326,Z2255,Z3384⟩,⟨Z618,(R u63 Z1573 63),(R (R Z2459 u16 16) u64 64),Z3652⟩,⟨Z932,(R Z1814 u100 100),Z2700,Z3858⟩,⟨(R u85 Z1107 85),(R u36 Z2022 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨⟨(R Z378 u16 16),Z4141,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1444 u76 76) u91 91),Z2330,Z3500⟩,⟨Z751,Z1653,Z2541,Z3718⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1901 101),(R u63 (R u56 Z2811 56) 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1213,Z2156,(R u63 Z3227 63)⟩,⟨Z459,Z1501,Z2382,Z3540⟩,⟨Z830,(R u36 Z1723 36),(R Z2591 u122 122),Z3773⟩,⟨Z1038,(R u101 Z1939 101),(R u56 (R Z2882 u52 52) 56),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),Z2201,Z3319⟩,⟨(R (R Z507 u76 76) u78 78),Z1553,Z2409,Z3613⟩,⟨Z903,(R u36 Z1771 36),Z2643,Z3826⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u121 Z2941 121),Z3988⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,(R Z1337 u122 122),(R (R Z2274 u76 76) u100 100),Z3433⟩,⟨Z656,(R (R Z1627 u16 16) u28 28),Z2468,Z3658⟩,⟨(R u27 Z944 27),(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37),Z3862⟩,⟨(R u85 Z1112 85),(R u36 Z2029 36),Z3087,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2122,Z3188⟩,⟨⟨Z402,(R Z4146 u62 62),Z402,Z402⟩,(R u21 Z1452 21),(R u14 Z2342 14),Z3508⟩,⟨Z763,Z1657,(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z1017,(R u37 Z1907 37),(R u63 (R u56 Z2815 56) 63),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,(R Z2166 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u14 Z465 14),(R u14 Z1512 14),(R u63 Z2388 63),Z3550⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1727 36),Z2610,Z3780⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R u57 Z2924 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1293,Z2217,Z3327⟩,⟨(R (R Z559 u76 76) u91 91),(R u63 (R u27 Z1560 27) 63),Z2417,Z3617⟩,⟨Z922,Z1782,Z2675,Z3830⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z3995⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4125,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u27 Z1352 27),(R u37 Z2287 37),Z3439⟩,⟨(R (R Z666 u69 69) u78 78),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2478,Z3665⟩,⟨(R u27 Z956 27),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R u21 Z1131 21),Z2052,Z3097,(R Z4013 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1143 21),(R u57 Z2070 57),(R Z3102 u122 122)⟩,⟨⟨Z335,(R Z4131 u62 62),Z335,Z335⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u101 Z2313 101),Z3463⟩,⟨(R u14 Z681 14),Z1641,Z2486,Z3707⟩,⟨Z981,(R u101 Z1890 101),(R Z2778 u62 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,(R Z2142 u58 58),Z3200⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1482 85),Z2361,Z3515⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2574,Z3759⟩,⟨Z1024,Z1931,(R (R Z2856 u120 120) u127 127),Z3915⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4077 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2181,Z3306⟩,⟨(R u12 Z474 12),Z1533,Z2395,Z3570⟩,⟨Z883,Z1755,(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3978⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4099 u62 62),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1316,Z2222,Z3337⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u27 Z1570 27),Z2435,Z3644⟩,⟨Z929,Z1810,(R (R Z2696 u100 100) u120 120),Z3840⟩,⟨(R u85 Z1104 85),(R u36 Z2016 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z345,Z4136,Z345,Z345⟩,Z1438,(R u101 Z2322 101),Z3491⟩,⟨(R (R u14 Z694 14) u16 16),Z1647,Z2511,Z3713⟩,⟨Z992,(R u101 Z1895 101),(R Z2802 u120 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u56 Z1201 56),Z2148,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z446 65),(R Z4165 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1493 85),Z2372,Z3522⟩,⟨Z823,(R u101 (R u65 Z1703 65) 101),Z2586,Z3763⟩,⟨Z1035,(R u101 Z1936 101),(R u56 Z2875 56),Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3315 u120 120) u127 127)⟩,⟨Z495,Z1544,(R u63 Z2401 63),Z3577⟩,⟨Z898,(R Z1761 u100 100),Z2636,Z3816⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z2938 121),Z3983⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4116,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1328,Z2261,Z3395⟩,⟨(R u14 Z621 14),Z1582,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3653⟩,⟨Z936,(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37),Z3859⟩,⟨(R u85 Z1109 85),(R u56 (R u36 Z2023 36) 56),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R Z3155 u127 127)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R (R Z1445 u76 76) u91 91),(R u14 Z2333 14),Z3501⟩,⟨Z756,Z1654,Z2551,Z3719⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u56 Z2812 56),Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1214,Z2158,(R u63 Z3231 63)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1503 14),Z2383,Z3542⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),(R Z2592 u122 122),Z3774⟩,⟨Z1039,(R u101 Z1940 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1280 121),Z2205,Z3321⟩,⟨(R (R Z508 u76 76) u78 78),(R u63 Z1557 63),Z2412,Z3614⟩,⟨Z904,(R u36 Z1773 36),Z2644,Z3827⟩,⟨Z1076,(R u101 Z1995 101),(R u121 Z2942 121),Z3989⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,(R Z1338 u122 122),(R (R Z2275 u76 76) u100 100),Z3434⟩,⟨Z657,(R (R Z1628 u28 28) u64 64),Z2471,Z3660⟩,⟨(R u27 Z945 27),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3863⟩,⟨Z1128,(R u56 (R u36 Z2030 36) 56),Z3088,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,Z2135,Z3192⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u21 Z1462 21),(R u14 Z2344 14),Z3509⟩,⟨Z771,Z1658,(R Z2564 u52 52),Z3752⟩,⟨Z1019,(R u37 Z1909 37),(R u63 Z2823 63),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R Z2167 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1514 14),Z2389,Z3563⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),Z2613,Z3782⟩,⟨(R u21 Z1045 21),(R u37 Z1960 37),(R u57 Z2925 57),Z3973⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R (R Z1310 u28 28) u58 58),Z2218,Z3328⟩,⟨(R (R Z562 u76 76) u91 91),(R u63 Z1562 63),Z2421,Z3618⟩,⟨Z923,Z1785,Z2677,Z3831⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z3027 121),Z3996⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2290 37),Z3447⟩,⟨(R (R Z668 u69 69) u78 78),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2482,Z3668⟩,⟨Z959,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2753,Z3875⟩,⟨(R u21 Z1133 21),(R (R Z2058 u100 100) u120 120),Z3098,(R Z4014 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4023,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1154,(R u57 Z2074 57),(R Z3104 u122 122)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1431,(R u101 Z2316 101),Z3465⟩,⟨(R u14 Z688 14),Z1643,Z2487,Z3708⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),Z2796,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 Z1195 56),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1484 85),Z2366,Z3517⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2579,Z3760⟩,⟨Z1029,(R u101 Z1932 101),(R u56 Z2862 56),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4081,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2191 u44 44) u59 59),Z3309⟩,⟨(R u12 Z475 12),Z1537,(R u63 Z2398 63),Z3572⟩,⟨Z894,Z1757,(R Z2620 u59 59),Z3789⟩,⟨(R u85 Z1064 85),(R u37 Z1972 37),(R u121 Z2935 121),(R Z3979 u62 62)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4100 u62 62),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1317,Z2250,Z3339⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u63 (R u27 Z1571 27) 63),(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨Z930,Z1811,(R (R Z2698 u100 100) u120 120),Z3841⟩,⟨(R u85 Z1105 85),(R u56 (R u36 Z2017 36) 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z346,Z4138,Z346,Z346⟩,(R (R Z1441 u76 76) u91 91),Z2325,Z3495⟩,⟨Z724,Z1650,(R u121 Z2516 121),Z3715⟩,⟨Z995,(R u101 Z1896 101),(R Z2803 u120 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 Z1202 56),Z2152,(R Z3210 u122 122)⟩,⟨(R u65 Z449 65),Z1496,(R Z2377 u78 78),Z3524⟩,⟨(R (R Z826 u76 76) u78 78),(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3764⟩,⟨Z1036,(R u101 Z1937 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2196 u11 11) u59 59),Z3317⟩,⟨Z505,(R Z1547 u78 78),(R u63 Z2402 63),Z3578⟩,⟨Z899,Z1765,Z2641,Z3817⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R u121 Z2939 121),Z3984⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4117,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1331,(R (R Z2271 u76 76) u100 100),Z3399⟩,⟨(R u14 Z622 14),Z1587,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u27 Z941 27),(R u36 Z1822 36),(R u37 (R u21 Z2716 21) 37),Z3860⟩,⟨(R u85 Z1110 85),(R u56 Z2025 56),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1170 85),Z2112,Z3186⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,Z1447,(R u14 Z2336 14),Z3505⟩,⟨Z759,Z1655,Z2560,Z3721⟩,⟨(R (R Z1014 u28 28) u52 52),Z1905,(R u56 Z2813 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1216,Z2161,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u12 Z462 12),(R u14 Z1506 14),(R u63 Z2385 63),Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1725 36),(R Z2593 u122 122),Z3775⟩,⟨Z1040,(R u101 Z1941 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1282 u91 91),Z2206,Z3322⟩,⟨Z551,(R u27 Z1558 27),Z2413,Z3615⟩,⟨Z906,(R u36 Z1774 36),Z2645,Z3828⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4122 u62 62),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1339 u122 122),Z2276,Z3436⟩,⟨Z660,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2472,Z3661⟩,⟨Z946,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨Z1129,(R u56 Z2031 56),Z3095,Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,Z1187,(R (R Z2138 u44 44) u58 58),Z3193⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u85 Z1475 85),(R u14 Z2347 14),Z3510⟩,⟨Z773,Z1659,(R (R Z2565 u52 52) u58 58),Z3754⟩,⟨Z1020,(R u37 Z1910 37),(R u63 Z2824 63),Z3909⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,Z1225,(R Z2168 u122 122),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1517 14),(R u63 Z2390 63),Z3564⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,(R (R Z2615 u52 52) u59 59),Z3783⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u57 Z2926 57),Z3974⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R (R Z1311 u28 28) u58 58),Z2219,Z3331⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u63 Z1563 63),Z2426,Z3619⟩,⟨Z924,Z1791,Z2682,Z3832⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R u121 Z3028 121),Z3997⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4127,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u101 Z2304 101),Z3452⟩,⟨(R (R Z669 u69 69) u78 78),Z1633,Z2483,Z3670⟩,⟨Z968,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2765 56),Z3880⟩,⟨(R u21 Z1140 21),(R (R Z2060 u100 100) u120 120),(R Z3099 u122 122),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3105⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,Z1433,(R u101 Z2317 101),Z3467⟩,⟨(R u14 Z690 14),Z1644,Z2488,Z3710⟩,⟨Z989,(R u101 Z1892 101),Z2797,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 Z1197 56),Z2144,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z440 65),(R Z4158 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1487 85),Z2367,Z3519⟩,⟨Z812,(R u101 (R u65 Z1692 65) 101),Z2580,Z3761⟩,⟨Z1030,(R u101 Z1933 101),(R u56 Z2863 56),Z3961⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R Z3311 u120 120) u127 127)⟩,⟨(R u14 Z478 14),Z1539,(R u63 Z2399 63),Z3574⟩,⟨Z896,Z1758,Z2626,Z3791⟩,⟨(R u85 Z1065 85),(R u37 Z1974 37),(R u121 Z2936 121),Z3981⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4114,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1325,Z2252,Z3341⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u63 (R u27 Z1572 27) 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3651⟩,⟨Z931,(R Z1813 u100 100),(R (R Z2699 u100 100) u120 120),Z3854⟩,⟨(R u85 Z1106 85),(R u56 Z2019 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R Z349 u69 69),(R Z4139 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1443 u76 76) u91 91),Z2329,Z3496⟩,⟨(R (R Z747 u11 11) u16 16),Z1652,Z2537,Z3716⟩,⟨Z1001,(R u101 Z1898 101),Z2806,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1203,Z2154,(R u63 Z3225 63)⟩,⟨(R u65 Z450 65),Z1500,(R Z2379 u78 78),Z3525⟩,⟨(R (R Z829 u76 76) u78 78),Z1712,(R Z2589 u122 122),Z3767⟩,⟨Z1037,(R u101 Z1938 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2198,Z3318⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1550 u78 78),Z2404,Z3579⟩,⟨Z901,(R u36 Z1770 36),Z2642,Z3823⟩,⟨(R u85 Z1073 85),(R u101 Z1987 101),(R u121 Z2940 121),Z3987⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4118,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1336 u122 122),(R (R Z2273 u76 76) u100 100),Z3432⟩,⟨(R Z644 u5 5),Z1606,Z2462,Z3656⟩,⟨Z943,(R u36 Z1825 36),(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨(R u85 Z1111 85),(R u56 (R u36 Z2028 36) 56),Z3085,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1171 85),Z2117,Z3187⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R u21 Z1449 21),Z2340,Z3506⟩,⟨Z760,Z1656,(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1906 37),(R u63 (R u56 Z2814 56) 63),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1219,(R Z2164 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u12 Z463 12),Z1511,Z2387,Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1726 36),Z2594,Z3776⟩,⟨Z1041,Z1958,(R u57 Z2923 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2211,Z3325⟩,⟨Z556,(R u27 Z1559 27),Z2415,Z3616⟩,⟨Z920,(R u36 Z1775 36),Z2646,Z3829⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨Z286,Z4124,Z286,Z286⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3437⟩,⟨(R (R Z665 u69 69) u78 78),(R (R Z1630 u16 16) u64 64),Z2474,Z3663⟩,⟨(R u27 Z954 27),(R (R u36 Z1841 36) u52 52),(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R u21 Z1130 21),Z2046,Z3096,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 Z1189 56),(R (R Z2140 u44 44) u58 58),Z3198⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,(R u85 Z1478 85),Z2356,Z3512⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨Z1022,(R u37 Z1911 37),Z2851,Z3910⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R Z1230 u120 120),(R Z2169 u122 122),Z3302⟩,⟨(R u14 (R u12 Z472 12) 14),Z1527,(R u63 Z2392 63),Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z2927 57),Z3975⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4097,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1312 u28 28) u58 58),Z2220,Z3333⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u27 Z1565 27),(R Z2432 u127 127),Z3620⟩,⟨Z925,Z1808,Z2688,Z3833⟩,⟨(R u21 Z1085 21),Z2009,(R u121 Z3039 121),Z3998⟩⟩,⟨⟨⟨Z331,Z4128,Z331,Z331⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u101 Z2310 101),Z3458⟩,⟨(R Z670 u69 69),Z1634,Z2484,Z3677⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z3881⟩,⟨(R u21 Z1141 21),Z2064,(R Z3100 u122 122),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
