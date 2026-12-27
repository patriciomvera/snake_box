import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 11611185293) (lf 7449731143) (lf 68726792364093)) (node (node (lf 43432789811215) (lf 138552827412566) (lf 43432789811215) (lf 43432789811215)) (lf 1482805) (lf 6510321755) (lf 3195163)) (node (lf 981886983952621714) (lf 106115557187741) (lf 131407143297191) (lf 3424597)) (node (lf 8412490009117514285188) (lf 1613893) (lf 62129856946257) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 12396716465226540220432) (lf 25636585534)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 139103322218701) (lf 3424553)) (node (lf 1288063580369010710) (lf 35738356244535) (lf 1621361844068073572) (lf 3539297)) (node (lf 26940786663461) (lf 15503777927) (lf 1007715) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 6107619411) (lf 1157561459784024256)) (node (lf 2080563219) (lf 4094124083) (lf 193520556802128) (lf 3359031)) (node (lf 106113677910161) (lf 106115691307167) (lf 68726792429613) (lf 3482023)) (node (lf 828755251310133384) (lf 1695949) (lf 2056419) (lf 138549069316126))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751733905) (lf 14430134423) (lf 3178761)) (node (lf 18790662152) (lf 68723570860085) (lf 7315693637) (lf 3522881)) (node (lf 1351717) (lf 141300197728433) (lf 7584211047) (lf 3416479)) (node (lf 1532067) (lf 7315497029) (lf 16577781975) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 14966972615) (lf 14020088513050138345532)) (node (node (lf 96216999387271) (lf 15772418144) (lf 96216999387271) (lf 96216999387271)) (lf 169328347856932) (lf 6510321741) (lf 3440925)) (node (lf 1279072875734867980) (lf 139100906021021) (lf 1108012517094375590) (lf 3408215)) (node (lf 30239321546759) (lf 11953940561512599404548) (lf 7583965233) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 12885426230) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 132506252353743) (lf 141304224751841)) (node (node (lf 5570224147) (lf 16643981419) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 1008927827197264028) (lf 3260715)) (node (lf 122606352326811) (lf 35738356211743) (lf 909419) (lf 3391845)) (node (lf 3288670247) (lf 14027382981) (lf 811059) (lf 98966650126366))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 981902380672499858) (lf 3227907)) (node (lf 3691241495) (lf 4228341787) (lf 15101321437) (lf 3522871)) (node (lf 123708011454621) (lf 35738356260913) (lf 132507057823949) (lf 3252619)) (node (lf 483373) (lf 1695939) (lf 1859763) (lf 12080930868))) (node (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320616) (lf 2040023) (lf 3293455)) (node (lf 2293768) (lf 68723839311925) (lf 1099008066820260036) (lf 3293509)) (node (lf 29140078338053) (lf 9445602264933595480224) (lf 7449927727) (lf 3359103)) (node (lf 3288703013) (lf 15906513101) (lf 1153058410315284664) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 12080037940) (lf 1597575) (lf 1597575)) (lf 3288719375) (lf 16040714383) (lf 9445872513900345131228)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 101716973625493) (lf 53332555702301) (lf 3522847)) (node (lf 121506840682645) (lf 106115557073053) (lf 6913040425) (lf 3359067)) (node (lf 88859811084653856798556166) (lf 1026932878448541828) (lf 141303419363505) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 15033172022) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 132506252353741) (lf 141304224555201)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 136902151184565) (lf 123710025162911) (lf 3178801)) (node (lf 8191075032088930599054) (lf 4362592287) (lf 1958123) (lf 3178861)) (node (lf 3288670217) (lf 1712325) (lf 2056437) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 22817685572) (lf 3318163)) (node (lf 5838921751) (lf 12550824091) (lf 9445746397716005126304) (lf 3309885)) (node (lf 303139) (lf 175926223028272) (lf 132507057627309) (lf 3449251)) (node (lf 10994736881380318609442) (lf 1925339) (lf 16712114405) (lf 12886237248))) (node (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 12765696388745191374874) (lf 3277079)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 9003074083391570215076) (lf 3162443)) (node (lf 99517413531813) (lf 565315) (lf 132507192058031) (lf 3506559)) (node (lf 7315234853) (lf 15906611405) (lf 1007707) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 53331750412305) (lf 9335178535360133824700)) (node (node (lf 10035389090457605734408) (lf 136354743648356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 9002839869819446395028) (lf 8389369885) (lf 3162407)) (node (lf 8117414157133615939724) (lf 139100905971885) (lf 8121098341) (lf 3440993)) (node (lf 127005338427527) (lf 14430101703) (lf 1085498367919390896) (lf 126454307012636))) (node (node (node (lf 2617319431) (lf 1925174) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 1728595) (lf 141303419248833)) (node (lf 99516339626117) (lf 136351858458792) (lf 1008928926708973774) (lf 3424565)) (node (lf 8191210140077751713934) (lf 4228309023) (lf 68727060930661) (lf 3285391)) (node (lf 101716705222823) (lf 647245) (lf 2056439) (lf 10604077086))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 132503030833321) (lf 188022327492678) (lf 3449251)) (node (lf 84023517546408279781031942) (lf 35738222026805) (lf 15504023779) (lf 3375425)) (node (lf 1351843) (lf 141300197744825) (lf 8855504637150434525356) (lf 3187075)) (node (lf 1925293) (lf 6241787981) (lf 16443547829) (lf 15033172003))) (node (node (node (lf 112711552966797) (lf 14362173526) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 14967070875) (lf 3424537)) (node (lf 120407194837147) (lf 95507501207548606221221916) (lf 7449927719) (lf 3342667)) (node (lf 125905424130181) (lf 1614019) (lf 1080995317913600174) (lf 9664118800)) (node (lf 12685025453) (lf 1695823) (lf 16980598971) (lf 105564391079976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 7449731087) (lf 1711436586065690716)) (node (node (lf 9961593105863934074886) (lf 125359358771296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1387141674136125476) (lf 68725987057755) (lf 3244315)) (node (lf 1286173) (lf 139101174472891) (lf 1108016365720846534) (lf 3490133)) (node (lf 8412526040113556504708) (lf 6778626117) (lf 7584211025) (lf 136349106503696))) (node (node (node (lf 10000343173) (lf 131953475846196) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 15101206735) (lf 25636487230)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 123709890863261) (lf 3162411)) (node (lf 1288063580369010702) (lf 35738356244511) (lf 1621361843396968488) (lf 3195235)) (node (lf 22542605918217) (lf 127008023109831) (lf 1007699) (lf 10603487262))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (lf 62126769446953) (lf 5839151123) (lf 3162371)) (node (lf 3691175955) (lf 4094124059) (lf 23623114844) (lf 3408183)) (node (lf 123705863954577) (lf 105565935583406) (lf 110016382146554406048989228) (lf 3359091)) (node (lf 828759099802173576) (lf 1679555) (lf 2056403) (lf 11274616867))) (node (node (node (lf 9731907719) (lf 15436636262) (lf 9731907719) (lf 9731907719)) (lf 132504104607913) (lf 9076798001593970114710) (lf 3293449)) (node (lf 2293782) (lf 68723570860061) (lf 6778560549) (lf 3547567)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 7584211023) (lf 3441021)) (node (lf 1925307) (lf 5167947789) (lf 2039929) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 169328817643556) (lf 8389402717) (lf 3490077)) (node (lf 88521223397525) (lf 106115557138605) (lf 1108016365720617126) (lf 3424599)) (node (lf 56628540153895) (lf 15369609413) (lf 13577312605488510795824) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 548918) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 132505178595473) (lf 141304224751809)) (node (node (lf 10109185075051814371347) (lf 16644923512) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1396149973036613654) (lf 1135030266232520860) (lf 3309867)) (node (lf 88521357582479) (lf 4362592311) (lf 876643) (lf 3228009)) (node (lf 2751782921) (lf 1630405) (lf 679987) (lf 10603642910))) (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 97318524493969) (lf 186923151409220) (lf 3252619)) (node (lf 5838725143) (lf 8254873627) (lf 17248821471) (lf 3178813)) (node (lf 123708011454609) (lf 1441187619047702576) (lf 132507057823917) (lf 3375481)) (node (lf 876589) (lf 1794255) (lf 1728691) (lf 442403))) (node (node (node (lf 11342585993) (lf 16643981379) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 2040033) (lf 3326223)) (node (lf 17044376608787) (lf 35738221912093) (lf 1099008066820260004) (lf 3211591)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 7449731119) (lf 3383707)) (node (lf 4094042157) (lf 14832738501) (lf 2056315) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 8781650092566125265038) (lf 9445872513900345131196)) (node (node (lf 44531361882121) (lf 15301697636) (lf 44531361882121) (lf 44531361882121)) (lf 6936804533563976614036) (lf 68725987057693) (lf 3178789)) (node (lf 121506572181645) (lf 139101174472877) (lf 8121098343) (lf 3318163)) (node (lf 96218610196615) (lf 1630279) (lf 141303419347121) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 15301640246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 132505178579089) (lf 141303956250849)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 136901614280873) (lf 123710025097375) (lf 3309875)) (node (lf 8191210140627843104918) (lf 4228341815) (lf 1925347) (lf 3309933)) (node (lf 10920688686960707141640) (lf 1613961) (lf 2007267) (lf 123155906297886))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 186923151409220) (lf 3326211)) (node (lf 47832446984211) (lf 16845856923) (lf 1859683) (lf 3211583)) (node (lf 319523) (lf 175926223011888) (lf 139104127590605) (lf 3473785)) (node (lf 1433773) (lf 1053962173398220994) (lf 16712114357) (lf 1335363))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 14967087323) (lf 3293463)) (node (lf 10404369013426501148690) (lf 68723570810925) (lf 1099008066820014244) (lf 3195211)) (node (lf 125905692598437) (lf 581699) (lf 132507191861423) (lf 3539327)) (node (lf 4094009357) (lf 14832738445) (lf 1007675) (lf 16912769148)))) (node (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (lf 4228243471) (lf 62128917192781) (lf 9445872510601273245884)) (node (node (lf 6493974569610265067656) (lf 138553766936676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857884217955877012) (lf 139103322218715) (lf 3211559)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 7584129065) (lf 3473761)) (node (lf 783718705347707014) (lf 15503843527) (lf 9445818464107209818288) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 16107044918) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 712787) (lf 1157563659344281824)) (node (lf 85771907383428) (lf 136352328261800) (lf 1004422578034032798) (lf 3473717)) (node (lf 88521357631633) (lf 4228243487) (lf 68727060930637) (lf 3309935)) (node (lf 101716705222821) (lf 745549) (lf 2023651) (lf 15771877406))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 106114751766673) (lf 188022327492630) (lf 3514795)) (node (lf 118208171532435) (lf 35738222026781) (lf 1876069) (lf 3408193)) (node (lf 1368227) (lf 141300197744817) (lf 9298240007368015970476) (lf 3219847)) (node (lf 1433763) (lf 7315529805) (lf 1135043461982748852) (lf 15033720928))) (node (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 14698569883) (lf 3490073)) (node (lf 102815008776339) (lf 95509714830349899919622172) (lf 6912794663) (lf 3178833)) (node (lf 125906229502117) (lf 1630403) (lf 1076488969238724782) (lf 105562780467216)) (node (lf 11879686285) (lf 5436465223) (lf 16846119099) (lf 11274838056))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 14966989007) (lf 1711436586065690684)) (node (node (lf 9961593105864873598982) (lf 126458870415456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387141674136125476) (lf 8389369947) (lf 3277083)) (node (lf 1279072873654468620) (lf 103916399665309) (lf 1108016365720846502) (lf 3539285)) (node (lf 1368103) (lf 5167947781) (lf 7584210993) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 16174948559) (lf 210014909087806)) (node (node (lf 7674638256168252833928) (lf 16107044971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711974) (lf 139103322218653) (lf 3195179)) (node (lf 1288063580368977934) (lf 4362592315) (lf 1621361844068073512) (lf 3228003)) (node (lf 2751782949) (lf 127008023044231) (lf 1007667) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (lf 62126769446929) (lf 14698602707) (lf 3187075)) (node (lf 5838659603) (lf 8254890043) (lf 23623114832) (lf 3424567)) (node (lf 123708011454623) (lf 105015844126878) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 828759099802157192) (lf 1794253) (lf 2056371) (lf 11275624488))) (node (node (node (lf 11342520455) (lf 1925187) (lf 11342520455) (lf 11342520455)) (lf 132503030800529) (lf 1843415) (lf 3178765)) (node (lf 18790662152) (lf 35738221977645) (lf 59930162274341) (lf 3178821)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 7584210991) (lf 3506557)) (node (lf 1053944579064430754) (lf 7315628109) (lf 3080313) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 16040845519) (lf 141304224768189)) (node (node (lf 96217938927759) (lf 136354475212896) (lf 96217938927759) (lf 96217938927759)) (lf 99517816152213) (lf 6510321693) (lf 3522845)) (node (lf 86322065875085) (lf 106115557138589) (lf 7584145509) (lf 3490135)) (node (lf 56628540203047) (lf 13758931077) (lf 141303419363565) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 1597494) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 16174948557) (lf 141304224686305)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 11437260579116744491030) (lf 1135030266232406172) (lf 3326251)) (node (lf 105014032031887) (lf 35738356146207) (lf 1007723) (lf 3309929)) (node (lf 26940786647049) (lf 1712327) (lf 1666398938913718322) (lf 105563719991326))) (node (node (node (lf 11208351879) (lf 12885778496) (lf 11208351879) (lf 11208351879)) (lf 132503030849705) (lf 186923151409220) (lf 3260675)) (node (lf 3691175943) (lf 12819341499) (lf 15101305041) (lf 3244349)) (node (lf 1008894837821505680) (lf 1441187619047702576) (lf 139104396091597) (lf 3408249)) (node (lf 483375) (lf 1925327) (lf 9224480056518695862450) (lf 1335350))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 3691421747) (lf 16644833494) (lf 3522833)) (node (lf 10404224882845128286226) (lf 68723839311917) (lf 1062975421309026468) (lf 3227975)) (node (lf 55528894275589) (lf 9445602263833815416992) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 7315267629) (lf 15906480325) (lf 1024123) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 1712209) (lf 9445872513900345000124)) (node (node (lf 44533509398537) (lf 15772450916) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424759972) (lf 8389369933) (lf 3227941)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 7584145449) (lf 3375457)) (node (lf 127005338443943) (lf 56630687948871) (lf 1153054011731837136) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 15435874358) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 16175079633) (lf 141303956250817)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184553) (lf 122610245099679) (lf 3375413)) (node (lf 8191210140627843104910) (lf 4228341791) (lf 2056427) (lf 3342701)) (node (lf 97318121824421) (lf 1712265) (lf 2007251) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 22817767492) (lf 3350935)) (node (lf 47832447049751) (lf 9224227824150620029082) (lf 6913040483) (lf 3309887)) (node (lf 417827) (lf 106115691421881) (lf 139104127590573) (lf 3506553)) (node (lf 1417379) (lf 1679437) (lf 16980549861) (lf 14362001443))) (node (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 3691405331) (lf 14832853147) (lf 3375385)) (node (lf 87421711769747) (lf 68723570810909) (lf 1892455) (lf 3244363)) (node (lf 99517145063557) (lf 680003) (lf 131407143362735) (lf 85771570872336)) (node (lf 7315365933) (lf 15906480269) (lf 8255135803) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 53331750395921) (lf 25636585582)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424645268) (lf 123709890977949) (lf 3309863)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 8120999977) (lf 3490145)) (node (lf 1035923583015338118) (lf 15503909063) (lf 1153054011731607728) (lf 131951865233436))) (node (node (node (lf 2617368583) (lf 16643981366) (lf 2617368583) (lf 2617368583)) (lf 35737416605713) (lf 745555) (lf 1157563659344150720)) (node (lf 98966046916740) (lf 1531963) (lf 1843297) (lf 3506485)) (node (lf 106113677910173) (lf 96111964126363120197550110) (lf 68727060930605) (lf 3342703)) (node (lf 828759099802173604) (lf 745551) (lf 2023635) (lf 131951999451166))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 132504104607917) (lf 1540278906820018198) (lf 3547567)) (node (lf 118208171532423) (lf 68723839311931) (lf 59930162520101) (lf 3440961)) (node (lf 1466531) (lf 106115557171377) (lf 9298226494919463764140) (lf 3375485)) (node (lf 1532079) (lf 5436448781) (lf 16712130791) (lf 15301640227))) (node (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 9224371956933029675162) (lf 3522841)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 61029808136231) (lf 3375445)) (node (lf 125906229436549) (lf 1728707) (lf 1974385) (lf 117657408552976)) (node (lf 15906250925) (lf 7449747535) (lf 1135045110511911098) (lf 13087604776))))) (node (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 16040730831) (lf 1711436586065559612)) (node (node (lf 87420906365063) (lf 15033262176) (lf 87420906365063) (lf 87420906365063)) (lf 169328817643570) (lf 6241869853) (lf 3375389)) (node (lf 1279072875734867994) (lf 139100906021045) (lf 1071983720075411622) (lf 3359063)) (node (lf 30239724216359) (lf 6778560517) (lf 62129856716849) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 138550545711156) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 14027448465) (lf 141304224751857)) (node (node (lf 1812127763) (lf 16108052592) (lf 1812127763) (lf 1812127763)) (lf 1396149973036711958) (lf 139103053652125) (lf 3244331)) (node (lf 88521357615247) (lf 35738356211759) (lf 893035) (lf 3309923)) (node (lf 26940786663433) (lf 8486466157489704943750) (lf 811091) (lf 92369580261406))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 14430134419) (lf 3195139)) (node (lf 2080563207) (lf 4228341811) (lf 193520556802128) (lf 3506487)) (node (lf 106113677893777) (lf 1581121) (lf 139104396091621) (lf 3506547)) (node (lf 385069) (lf 1925325) (lf 1859795) (lf 12080021539))) (node (node (node (lf 9731907717) (lf 16107044931) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 16711950551) (lf 3244301)) (node (lf 18790662152) (lf 35738221977629) (lf 13134568224772871192612) (lf 3227973)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 7449927759) (lf 3539325)) (node (lf 1417261) (lf 14027432133) (lf 17249018103) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 14966972559) (lf 139105067180253)) (node (node (lf 113810124972175) (lf 138553498501216) (lf 113810124972175) (lf 113810124972175)) (lf 103916265447589) (lf 68725987057741) (lf 3359007)) (node (lf 88521223348365) (lf 139101174472885) (lf 8121016421) (lf 3539287)) (node (lf 56628540137479) (lf 15369543813) (lf 132507192107185) (lf 10469425180))) (node (node (node (lf 13221666949) (lf 14362001462) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 14027432081) (lf 141304224686273)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 106115288703145) (lf 123710025195679) (lf 3457327)) (node (lf 7010483411371519295630) (lf 4362592303) (lf 1941739) (lf 3342697)) (node (lf 2751766537) (lf 1630345) (lf 2023669) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 22817767506) (lf 3293443)) (node (lf 5838659591) (lf 12819325083) (lf 15101304993) (lf 3277117)) (node (lf 1335331) (lf 175926223028284) (lf 139104396091565) (lf 3424633)) (node (lf 876591) (lf 1794243) (lf 16980582645) (lf 12885426211))) (node (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 8255135771) (lf 3522835)) (node (lf 10404369013426501156891) (lf 68723839311901) (lf 1099004218327990436) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 132507192058063) (lf 3441023)) (node (lf 4094009381) (lf 13758931085) (lf 8389615675) (lf 16644333688)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 62128917192783) (lf 9445872513899808129212)) (node (node (lf 10035389090457605750796) (lf 131956697071716) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 9002857885867424759956) (lf 6241755165) (lf 3309861)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 8121016361) (lf 3408225)) (node (lf 127004935774343) (lf 12027736546106338197510) (lf 1153054011731837104) (lf 125354795368476))) (node (node (node (lf 1543577607) (lf 876598) (lf 1543577607) (lf 1543577607)) (lf 35737416622097) (lf 16174948497) (lf 141303956119745)) (node (lf 99516339626131) (lf 105565532881064) (lf 122609976598687) (lf 3391797)) (node (lf 8191210140627843072142) (lf 4228309039) (lf 1941613) (lf 3211631)) (node (lf 101716168335525) (lf 114362498449544) (lf 2007219) (lf 126454441230366))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 1761367) (lf 3416479)) (node (lf 47832446984199) (lf 1548349) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 811043) (lf 106115691389105) (lf 139104127393965) (lf 3539321)) (node (lf 1532077) (lf 5436448837) (lf 16980549813) (lf 14362632278))) (node (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 92484965266054652776169490) (lf 14967070931) (lf 3408153)) (node (lf 102815008792731) (lf 68723570745373) (lf 7449927751) (lf 3293515)) (node (lf 125906229469349) (lf 811075) (lf 1080995317913796814) (lf 92368640737296)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 16980599003) (lf 11274731560)))) (node (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 91277957943850287122137102) (lf 62128917192721) (lf 210014909087806)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307680295) (lf 139103053766813) (lf 3326247)) (node (lf 1302559) (lf 1564735) (lf 8121098281) (lf 3514795)) (node (lf 1384489) (lf 14430036103) (lf 1153054011597390000) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 16912449590) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 679955) (lf 1157563658807279808)) (node (lf 1237015) (lf 4228358203) (lf 193520556802128) (lf 3522869)) (node (lf 123705863954589) (lf 106115691405471) (lf 68726792429645) (lf 3457393)) (node (lf 792726454291169416) (lf 12175328519692063703106) (lf 2023603) (lf 136350046027806))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 132503030833297) (lf 188022327394326) (lf 3383707)) (node (lf 86871553228934) (lf 33539064504349) (lf 55531981545509) (lf 3506497)) (node (lf 1859747) (lf 106115557171361) (lf 1957999) (lf 3391869)) (node (lf 1925295) (lf 6241755205) (lf 16712130775) (lf 15302156388))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 837768498751226002) (lf 1810525) (lf 3162395)) (node (lf 981886983818403986) (lf 106115557187765) (lf 127008828350631) (lf 3391829)) (node (lf 6641602578041397330052) (lf 1859779) (lf 7584211053) (lf 123154966773776)) (node (lf 12684992677) (lf 5436465167) (lf 2072701) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ea45bc39508b1 0x1c6245cc8350a26 0x130c45dc6790ea2 0x22fe24580e3117b) (w 0xa4e14985b70539 0x188214ec0b902ea 0x230e19c88c18bda 0x112a462c43b08b5)) (q (w 0x1882463c6030b46 0x1d8439448c98b46 0x186c2d886168e53 0x186e13682868c2f) (w 0x1b02465c76b0e0d 0x233e33a88cd8ed6 0x234613680e3054e 0x1c5c469c7610ebd))) (q (q (w 0x235e261860311ab 0x236602c805d0005 0x13b627685b309e5 0x13ce2df85c90a09) (w 0x187a46dc0d101c5 0x169415348dd8ac2 0x1dbc36388df8c42 0x1c2c38686590cb6)) (q (w 0x238e2d5845a91c3 0x113a472c26d054d 0x1dac3b448e78876 0x452475c75d11d3) (w 0x116a476c0f5016e 0x23be21d80d511c2 0x206a478c0cb08bd 0x23ce41188270a8e)))) (q (q (q (w 0x23d62e985d71169 0x23de3158629108d 0x79247cc5b90c21 0x1d2a47dc33f0682) (w 0x23f62f287690ed6 0x23fe383876b0df9 0x22343df814510a5 0x1ae43a886889203)) (q (w 0xa0e14181091207 0x1d8436d490585e2 0x1bce3ad86f2920f 0x24263b4876b0e29) (w 0x23fc228490b898a 0x16b2486c43b08b2 0x1882487c65f0e86 0x1b64488c65f0ed2))) (q (q (w 0x24563a886b89227 0x1ad2029c39f00a5 0x1d8437f4917919a 0x179248dc7171233) (w 0x142248ec6590e9e 0x1c7c38e491f873a 0x1314491c6df1243 0x249e48386b6924b)) (q (w 0xb2e23782cb01e5 0x181a237c5ed0c39 0x1d4438049298eca 0x42422986891257) (w 0x196c35e828888a7 0x168c30e492d8e06 0x24c632d8770925f 0x1bfc32b8717098d))))) (q (q (q (q (w 0x24d648e87189267 0x113249bc5ed0c3d 0x22540f2444d8876 0x24e60ac817102ee) (w 0x17b449dc32b0c41 0x195c3a685e4927b 0x1b724a0c6ff127f 0x250e1a8891d923a)) (q (w 0x1a024a2c50f1105 0x1b641a846818eb6 0x1b624a3c7690cbe 0xd441528949919a) (w 0x1b7448a828a9297 0x253e2df8296929b 0x1ada4a8c25503c9 0x9b4144893f927e))) (q (q (w 0x86c10b82a492a7 0x255e195835092ab 0xa224acc26306d9 0x151c30b495b84da) (w 0x1946328867292bb 0x19ce2db85c50c25 0xa92345c65b0d15 0x98c2cb495f830a)) (q (w 0x258e0bb829492c3 0x1bda4b2c9350989 0x7441df86ab0e26 0x25a613d829692cf) (w 0xa4a4b5c39f002d 0xc3c30a496d82e2 0x1ab24b8c5d712df 0x1d32356c1d10caa)))) (q (q (q (w 0x11624b9c6b70ec2 0x175c30a49759192 0x17e40f249778636 0x25ee36d895692f3) (w 0x1ada4bec5610c45 0x21b400b497f8ec2 0x16d430a486d8fde 0x260e2a686169303)) (q (w 0x1c7c35e4985894e 0x24b422849878e06 0x188a4c5c26d1313 0x249c1a94947928e) (w 0x263e4998454931b 0x264612a81710389 0x17a24c9c71f0e05 0xdec4b549958566))) (q (q (w 0x265e13181c492d7 0x26660ac815b0381 0x1b744cdc7510e9d 0x114448c874c933b) (w 0x268621d899f8bca 0x18824d1c5f10c41 0x151c2cb49a58b4a 0x26a624f83d2934f)) (q (w 0x7424d5c5ab08a1 0x65c0e146ab8d56 0x26be2af8622935b 0x26c62a782590b3d) (w 0x5a4d9c8c908b5 0x70a3d2c7a50f5e 0xcac15547af84c6 0x25264a4834e936b)))))) (q (q (q (q (q (w 0xa1c4dbc9150ec5 0x17b424982f50c0e 0x26ee3a887629373 0xa2a4dec9b70c0d) (w 0x26360b38243131a 0x1b6c4dfc32b069d 0x9b414386b70cae 0x270e2cc863e9383)) (q (w 0x21f419582431295 0x13ac43a494b8c4e 0x182c0b081670a6e 0x195c35b875f050a) (w 0x122c17489bf0db6 0x2716136894b1102 0x18124e3c5ed0c0d 0x23ac30249c98bda))) (q (q (w 0x272e19582a491d7 0xd8a4e6c65f0d82 0xa924e7c2270442 0x1d7a4a4c32b1292) (w 0x274e1a789d1920e 0x12e24eac3ed0ab5 0x4bc204847988f2 0x273436c4409826e)) (q (w 0x17ec2e649cd92ae 0x197c383845893af 0x276e2d5828693b3 0x15b41df86f30e6d) (w 0x1dbc38689748de7 0x1b1436386590cb6 0x1c2a39bc32b054a 0x27763b789758ea2)))) (q (q (q (w 0x16ac49d89df88b2 0xd4239bc7370b4a 0x1d4436249e18662 0xa944f1c76f0d8b) (w 0x1d2432449e58c42 0x27a600186a713cf 0x13a427782030ab5 0xc1c18c81e493d7)) (q (w 0xc4f386f493db 0x1a840d949e7877e 0x235646a860693df 0x1bd24f8c26d0509) (w 0x276437e49f38e92 0x3e424f847c93b3 0x27de2a984e893eb 0x27e613e85f90b99))) (q (q (w 0x7924fdc26d0549 0x26a2184c309063a 0x242431049a9894e 0x4c4167834293fb) (w 0x19543294343826e 0x7f42c989d48ca7 0x5dc27581c509de 0xe0427445938566)) (q (w 0x275638f870c8cab 0x2dc4b449ff8d8e 0x280614e801712d3 0x280e18f85eb0c41) (w 0x281632f87150985 0x10ec503c4590e0e 0x180a505c48b1413 0xcac4fd4a0d8bda))))) (q (q (q (q (w 0x11dc2fb85cc941f 0x123422744b98972 0xf4c2ab81e49423 0x185c30a85f70bf2) (w 0x2792509c9a90612 0xd3a50ac5ed0672 0x211250bc4c31246 0x20ea504c48b1412)) (q (w 0x116250cc8330a72 0x249c1a74a1b8876 0x9b41748a1d850e 0x27ea50fc81b1092) (w 0x28863ae865f0d82 0x2884511c39d102d 0x14e42758a1e944b 0x122c51286030a6e))) (q (q (w 0x235646a84c2943f 0x66a512c24306a1 0x2522513c2210372 0x2114514c26d05d2) (w 0x66c15982b5102e 0x28ae0c2815b105e 0x117c516c9ff0551 0x204c517c0d104da)) (q (w 0x197433e4a319052 0x1652519c0e90cfb 0xc4447d4a35875a 0x28de09e836d06d6) (w 0x79447d830106cd 0x28e609e8a3704aa 0x131251dc0bf01cd 0xe744174a3d883e)))) (q (q (q (w 0x286251fc44f0876 0x25844114a4192c2 0x288a4b0c5370a72 0x208a511c44f0876) (w 0x290e29b85390b2e 0x255a522c39d1455 0x258452188130466 0x17b436e87630c06)) (q (w 0x19643808a2292c3 0x14042e9881112c2 0x105426349618916 0x208c32b859d0e2e) (w 0x287e3018a1f0ebe 0x290c2f687370656 0x6dc0dc88111026 0x25842f482b3056a))) (q (q (w 0x14040c285dd0726 0x287a4b0c48b09fe 0x13ac39b832b0a6e 0xad40db81b91026) (w 0x206c2f685d10bd2 0x6142ee83931022 0x258424584ff0a02 0x26562e9899492c3)) (q (w 0x115450fc92b0ec5 0x13bc29b83810c06 0x3445224a2389d6 0x1d7432f86c10552) (w 0x2142521c051030a 0x180c29b85390b2e 0x28a451188491486 0x13fc28081850bda))))))) (q (q (q (q (q (q (w 0x9b42ee85e90916 0x29162d1844e9487 0x196c3b187030c0e 0x291e35c86bd0cb2) (w 0x26544b081951485 0x17a40dc81b7056a 0x264c51f41b98bba 0xba4521c6070eca)) (q (w 0xad40dc88290bda 0x26544b0848b0bd2 0x28a452141b98bba 0x28a62f6848b05d2) (w 0x1a9c0e8839d10f1 0x33400186490c96 0x28fc51082a9066e 0xbcc17081510042))) (q (q (w 0x10ec21f82870512 0x115422783710b56 0x196436086b90e02 0x28863ae87630cbe) (w 0x1e4c3d8813d06cd 0xc7c1ce8a2b108a 0x1ad432f86c1054a 0x65402884e50512)) (q (w 0x11540c2826d142a 0x28ae245844f0876 0x22543cb82b51471 0xa51cc8490f6a) (w 0x290e3258a3f8c92 0x7442d686a706ea 0x3340a884dd02da 0xaa414483370186)))) (q (q (q (w 0x1b043a186bd054a 0x1bf4381865f0cb6 0x9b450a8a391456 0xb5c514819502b6) (w 0x181c17a82e105e6 0x61451086030a4e 0x20a226ec5ed0916 0x180c29b84dd1482)) (q (w 0x6142f68a291442 0x186a26ec48b0a02 0x174426e474385ae 0x17744ca89610372) (w 0x13762e88a228373 0x16ac32c8701089d 0x291c30382870ec6 0x28a62e884e892c3))) (q (q (w 0x197c3838459105d 0x16ac136844f0dfa 0x21d2515c48b0726 0x14e40b084ed08b2) (w 0x1af430182890a6e 0x196432d87070ec6 0x1bf438087030cbe 0x28e62f6848b089e)) (q (w 0x14dc29c8a2910e9 0x59c26e88749483 0x1ae41448a4982c2 0x290430187630cb2) (w 0x17b42458a390876 0x10ec4ec844e9473 0x28d451c887c93b3 0x180c22a85370702))))) (q (q (q (q (w 0x196432d87630e06 0x292414486b90d7a 0x13fc280839d1456 0x122c2f6839313b2) (w 0x89c11083648d73 0x28ae2d5844e8e07 0x1adc37f8a358512 0x89c11083689473)) (q (w 0x292e27688969493 0x1ffa526c4150b29 0xe4c4ec86b9073a 0x157235cc1b90916) (w 0xfa62cb859d07d2 0x293e22584e10c05 0x1c1c32f86fd0eba 0x17b440b843b08b2))) (q (q (w 0x174c2e8881b073a 0x205a528c48b0726 0x294e1c9839d1416 0x282252aca4110f9) (w 0xe4c1d58a550e6e 0x13fc0c28a19073a 0x77c11083e90562 0x17a4529819b03a6)) (q (w 0x6e42ee86b914a2 0x14042ff805102b6 0xcac51287fe8373 0x1c5c2614a098e6e) (w 0x235a529c6571433 0x6e624585ed0372 0x235a52bc05f01cd 0x122c1d584e90a6e)))) (q (q (q (w 0x1ae452881b90bda 0x11144eb41b989fe 0x275e17489608d73 0x166239ec6ad0e79) (w 0x131c30184150a6e 0x196438b876314a3 0x122c37f87010cae 0x1d8e05f80e28e03)) (q (w 0x122c38a875d14a1 0x29661f0860294a3 0x1b64528823306a1 0x1b2632e86c894a3) (w 0x46252dc19503c9 0x197435f4a5d81ee 0x1afe4f481d08cbb 0x28a44f4c5370c05))) (q (q (w 0x297e32b83810ebe 0x11540b0838109dd 0xa1a530c6ff1472 0x298e2d28a47948e) (w 0x7424ebc9d705d2 0x287c2274a658d4e 0x168c3014a678c06 0x29a637e875d089e)) (q (w 0x29ae2d285ab14cd 0x792536c6f5077d 0xc140f24a6f85fe 0x1d0439f4a71862e) (w 0x29ce02a80e88e7f 0x19da4fcc44713f1 0xa2235bc6b70ec2 0xce44684a759356)))))) (q (q (q (q (q (w 0xad42f44a778192 0x9fa53cc5cf0c56 0x169449d40b18162 0x1b043b489cb14f7) (w 0x1bfc22a4a7d8cbe 0x1b741a84a7f8cae 0x2a0e2aa84ea9503 0xaaa542c38108a1)) (q (w 0x233c0744a878192 0x233c0734a8993f6 0x246433b4a8b8556 0x19143218002951b) (w 0x28061598a00951f 0x113a548c339150d 0x19dc549c6570dfe 0x197c33a80e2952b))) (q (q (w 0x34422e8a978e0e 0x10ec1c9883f1533 0x197c33a80e69537 0x2a6c4404a9d8e0e) (w 0x232c35a4a9b873a 0x2a6621d8a98953f 0xff438689310c39 0xa2426285a508b2)) (q (w 0x1bd41c483bf02ce 0x1924322864b0dca 0x17406280030c86 0x3a4071845100b2) (w 0x19d435a86fd0e2a 0x24c624084890876 0x1172550c48d0985 0xe4c5054aa3945a)))) (q (q (q (w 0x28865108602954b 0x18d443e85ed0a72 0x205c43a89d7108a 0x17442e9848b030a) (w 0x38a553c3931416 0xa22554c44f151a 0x2882555c15102aa 0x18d42f683ab14aa)) (q (w 0x13fc0c289d7108a 0xe740dc8aa50916 0x50420f877c9443 0x23ec38b8363098e) (w 0xa543d88657036a 0xbfc13c8a150ebe 0x7942f68a6b0c06 0x18d44c8887d14aa))) (q (q (w 0x21ec245818502b6 0x233452849918566 0x12f431f832b1396 0x8cc4bd4a51908a) (w 0x295437f85990cae 0x16ac535844f0a6e 0x264442285ed14a2 0x6541d583ad075e)) (q (w 0x122c27f8501030a 0x2a945108817154e 0xebe1ce8a9b0372 0x90c07182a106a1) (w 0x195c43e86770db6 0x16ac22786ff0e02 0x2942150c48b0b4a 0xa8642282a10bda))))) (q (q (q (q (w 0x504074805f0ef9 0xaa433b80bf0812 0x1d7c36087b10cae 0x29ac301865f142a) (w 0x17b41d58a4114d2 0x884150863510fa 0x66c3ff8229044e 0x56c25e882f075e)) (q (w 0x13fc2808051030a 0x2a6c0dc8aa50916 0x1d7c4e341b9873a 0x26fc36d82a18cae) (w 0x1c061c0844a875f 0x12fa4bdc0cd01cd 0x1c1c32f87150b06 0x34415485a50c3a))) (q (q (w 0x1c3432d86c7030a 0x1c2c32c876f1052 0x160e1c9843b08b2 0x1fe432488d901cd) (w 0xc6c37a8a010c96 0x12242408791077e 0x18742b18583091a 0x34415485a504ea)) (q (w 0x56c1bd88291462 0x1f3c2e78051030a 0x189c428884d1082 0x1dbc383865f0cea) (w 0x196c363870b0cb2 0x211421d84590e1a 0xe4c0dc862b073a 0x28e40b388748e17)))) (q (q (q (w 0x182420ca5314c2 0x1a8c00e86450cc2 0x8e432b81d11472 0x33416c82e5048a) (w 0x23444a489cd0d86 0x9b44e289cb1512 0x21e443e882f0656 0x6141c989d90faa)) (q (w 0x236631385cf09fe 0xe24498851b1149 0xc32186450dca 0x31406786b51556) (w 0x7c244837101c6 0x1bf4228867501d2 0x22941df49318876 0x24c4030841f0832))) (q (q (w 0x191432586610dea 0xdc400186430c92 0x131406280cf003e 0x38c0748aab08a2) (w 0x19d435a86fd0e2a 0x10ec22c87070cbe 0x120424486270726 0x7451f464391b2)) (q (w 0x1ad4353895b0c96 0xb9411c865f03a2 0x1b0406180cd05b2 0x2a244688949139a) (w 0x1916195826d1396 0x1b74324c7510cf1 0x20ba33cc0e30c97 0x1f5443c887d0c8a)))))))) (q (q (q (q (q (q (q (w 0x189c0c2864310ae 0x205c39b88108c87 0x1e3a353c1850726 0x15451d46f58e6e) (w 0x1de409d80a30812 0x1c542628415083e 0x1eac383865f0cea 0xe4c39b84591076)) (q (w 0xca41554751897a 0x1fdc1988a2491b3 0x1b6436388d91076 0x1c1c386865f0cb6) (w 0x1c363a888f10196 0x66c11482270442 0xdec37a831b1402 0x1440c2815b0726))) (q (q (w 0x189c38586430d4e 0x10ec1ce81b90b9e 0x1d442468a068ea3 0x1b6a3a8c3930876) (w 0x161c26348d99526 0x195c36d871706a2 0x1694227861f0dfe 0x614417832b1396)) (q (w 0xe743a8887d0e16 0x1b0424681b90c4e 0x272c41747698ed2 0x1c2c0c287690b56) (w 0x1da6360839d0ea2 0x1da20d9c1610365 0x6ca3b4c48d140a 0x42c3be829b00be)))) (q (q (q (w 0x1ec409b81390276 0x1a841558a87017e 0x197c32c84b90d82 0x1b6436e839b04d6) (w 0x90c4a58229044e 0xcac3ff819b1412 0x1e4c18d882f1402 0x1a9c3a8887d0ed2)) (q (w 0xdec313870b0c86 0x56c25e85dd0726 0x173c27f8051030a 0x27ba0d9c39d0372) (w 0xa6c32c805f02c2 0x4ec08586dd0efa 0x12e420481391412 0xc6c4d486150b8a))) (q (q (w 0x21ec25e839306f6 0x2362085c7ff0486 0x272c50484b98b56 0x89c0858793091a) (w 0xe4c4ca819b0452 0x173c028818502b6 0x42c32288168217 0x215c3ea88790f62)) (q (w 0x13fc0c280d10192 0x17740dc81b30736 0x20ba085c0bf073a 0xe741c9810b1436) (w 0x289a085c7070d82 0x34441d464382b6 0x42c321859d10fa 0xeb42f4850100a2))))) (q (q (q (q (w 0x17740dc85cf0366 0x241c37f410b873a 0x286c4da882e8cb3 0x1c1c08581850726) (w 0x1e3a085c39d0d82 0x65438646a1891a 0x1bd45098229044e 0x167421d8a07091a)) (q (w 0xdec321882f1072 0x1440c2815b0726 0xe6c1d685e90a02 0x17740dc85cf0366) (w 0xacc40b46a7873a 0x21e443e86451412 0x167439b88570faa 0x197c36c86a70c86))) (q (q (w 0x1440c283930216 0x6cc1d685e90a02 0xe742ee81b90b9e 0x191606587aa8217) (w 0xc54524813d01c6 0x29e40cd8a110f1e 0x197c33a86fd1052 0x20bc21d8a1b0e0e)) (q (w 0xe4c2ee805102b6 0xc5409e8a488d4f 0x1bd4508878c8deb 0x1bf447083390f52) (w 0x286c51787070cbe 0x1bfe0c2843b01a2 0x1ec2383c48d1081 0x1e4c37a870b94ee)))) (q (q (q (w 0x1bfc3ff88170e0e 0x56c53c82b10336 0x212237ac5cf0bd2 0x185c1e985530a36) (w 0x1e444bb831b0bee 0x265423f848d0ff2 0x213c4288a310b06 0x190c2ce86f5108a)) (q (w 0xeb41cd810b0d4e 0x6e42e781b30bd2 0x17741c9837b073a 0x13fc2808051030a) (w 0x15b4192873c8217 0x6ce30e8621043a 0x6e607486b70511 0x22521d6c26d0551))) (q (q (w 0x161c26244ff8a36 0x11742d582a88a03 0x196c38e84c28b07 0x180a32dc6df0b0f) (w 0xaa232bc6570ebe 0x1de232fc65f0d82 0x1cc05046a78276 0x19fe3ac867e8d83)) (q (w 0xa1a304c5ed0c11 0x248c26346f58b4a 0x1c1e313859c8dff 0x291a386c33911dd) (w 0xbd446a471d85ea 0x1cf629c86028e6f 0xb4e16982d10b99 0x1d4629e82f30c09)))))) (q (q (q (q (q (w 0x29ba3afc24106a5 0xfb427547698616 0x19e41a9484189de 0x1c7624c871c8cf3) (w 0x236617a849912c1 0x1da2477ca1f0c0d 0x241e1b58367049e 0xa52491c49911cd)) (q (w 0x7f430985c503ee 0x1264477844e9263 0x23405148ef8bda 0x26462b0861c9297) (w 0x14224d4c499089d 0x113a4dac5dd09b2 0x7924dfc8c511fe 0x13c24e2c3010622))) (q (q (w 0x2a5407049ef8702 0x9e40c082949403 0x102c2bc4a0583ae 0x159c2b489668817) (w 0xdb412e88fa940f 0x14e43024a0986ce 0x23ec110836a9427 0x23ea50ac30b0ed2)) (q (w 0x287e1b3836d04b6 0x23ec127808d0461 0x287c1858769142a 0x6141c98508942b) (w 0x1d3e4dd874e9443 0x232c3a549bb8c0e 0x289e07b82d4944b 0xa4a4eec9dd1189)))) (q (q (q (w 0x184a517c023004a 0x10ec43b4a318a8e 0x3544ee88c29473 0x12602485089477) (w 0xa521b0c3611295 0x13ac51fc5b30b92 0x16cc2e482989483 0x294621a859c948f)) (q (w 0x1422329c6530005 0x295626c8a538bc2 0x298616b831f06cd 0x29ae28f851d112d) (w 0xa62537c0870145 0x1b8253cc5d902fa 0xa408e46e18dc6 0x2a5604784129513))) (q (q (w 0x2a6e023804d0135 0xdaa552c43b11dd 0x13a2553c14511f6 0x792556c5490716) (w 0x2282557c3130606 0x13642814ab18a2a 0x26fe21d89be9567 0x2302348c6e30d21)) (q (w 0x27cc37348eb91d6 0xdb2373c389077e 0x13c24f9c30b04ba 0x2ade3088ab58b82) (w 0x2ae63db80d51069 0x2aee3ce89a91165 0x56401482010301 0x9fe0ae827e957b))))) (q (q (q (q (w 0x15ea2fec5350bf9 0x14c42bb457b8a62 0xe9e1bd83a68aef 0xe42224c37d0891) (w 0x56c0cd439186f2 0x6760ad819c8337 0x15622bcc5310af1 0x14bc2ad45598a5e)) (q (w 0x1576297855c8ab7 0x5fa0c0c1590301 0x5640c1417f82b2 0x2c616880b08307) (w 0x1512168c5310815 0x149c2a1440b8a4e 0x6460a981908a87 0xe2213bc15504ed))) (q (q (w 0xdcc1cb438986e2 0x1516294856c872f 0x5ba26bc52b09ad 0x1944d6415182a2) (w 0x15b62ea8a8282df 0x24c24d6c5d5156d 0x78450249318632 0x28160a08a1e83c3)) (q (w 0x281a39bc4930e6d 0x50450a4a078a52 0x164e2e98592942b 0xa327c64f0005) (w 0x193400146478c8e 0x2ae33780aa8007 0x742326c6a303a1 0x1aa40e8466f8d4a)))) (q (q (q (w 0x87e357821e83a3 0xefa13bc6b304ed 0x1bdc1df46a38de2 0xefe37c83be8d4b) (w 0x135a238c71108e1 0x1c8c26b46a98e4a 0x135e39384d68d5f 0x16b2359c7450b59)) (q (w 0x1dac34745ad8e8e 0x11c63b584708d1f 0x87a359c7610d65 0x1c7c33d421f8e82) (w 0x1a36371868c8cf7 0x2aa336c6e30cd9 0x1d6434c40ab8dc6 0x19363ac864c8d33))) (q (q (w 0x191a351c7590d45 0x1d6c33746478eb6 0x1abe3ad86ae8cdf 0x1bb234ac7490d29) (w 0x1d2439546e38e92 0x1aa63a486a88ddb 0x742001c7390005 0x1c4c33141d18e72)) (q (w 0x19a638986688cc7 0x193a374c7130dd1 0x1c4c352464f8e26 0x19ae36b866a8d4b) (w 0x5a34fc6d70d3d 0xdf400b43c98792 0xde61bc801686fb 0x5a1b7c36f002d))))))) (q (q (q (q (q (q (w 0xdfc00b437b86f6 0xf0e1e1801686ff 0x5a1e7c3cf002d 0x218400b46d78ffa) (w 0x1bde42180168de3 0x5a37cc871002d 0x216400b471190d2 0x1c7e41680168e27)) (q (w 0x5a391c863002d 0x205400b472590ba 0x5600a83d2802f 0xf4a005c00b07a5) (w 0x57405840118022 0xdbe3e9836e8163 0x135a1bfc15f06fd 0x55c35743d382ae))) (q (q (w 0x55e0ab86a889af 0x1bc2354c7c50dad 0x1f4437b46af8fbe 0x1bc63f986f88daf) (w 0x1c4a37bc7eb0e21 0x1f3438f46f98fae 0x1c4e3f187228e23 0x5a38fc7db0e49)) (q (w 0x175c49840178f92 0x9c413786be8e47 0xa2c14381650d7f 0x4400a886c8e4b) (w 0xa9a393c8ab0016 0x1ce63b9872b8d92 0x1d062a484310b29 0x1d160bb827b0531)))) (q (q (q (w 0xcc42f2899d069d 0x208c28c881a8e8f 0x20cc28c883a8e93 0x226c28c88b28eb3) (w 0x143c28c889e8eb7 0x1dae47088c48ec3 0x9e43e9c02d0529 0x10f44f341e183c2)) (q (w 0x12344c747fd887e 0x20b65468454902b 0x80c2ac484381d2 0x184c30a829507e2) (w 0xa1a42cc5b90b7e 0x21764bf89191356 0x185c30a81fd12f1 0x218e531896090c3))) (q (q (w 0xa5c01682030301 0x185c30a85c5052a 0x9e40f0829690d3 0x96c12781e483c3) (w 0x24c60618a4290e3 0x258620b841b077d 0x25e619c80c911bd 0x27d24c7c24306a5)) (q (w 0x26762fb84b5088a 0x2d622380db0169 0x27d605b80f504f6 0x1e0a50fc10d1535) (w 0x298e3f788ab10e2 0x19c606c80030ce1 0x2a0e3bc81470f1d 0x38a546c3e108a9))))) (q (q (q (q (w 0x1643294a9b8186 0x2ade54d80e900ba 0x268c55fc9090985 0x9d41534ac18902) (w 0x146c44c4ac38186 0x12042254ac58a3e 0x2b2624084c2958f 0x1562565c0c101c5)) (q (w 0x23242274acd87e2 0x1c5c38a891911d2 0x16ac1534acf8986 0x2464466844f15a3) (w 0x32407186770cea 0x2b562fc861495a7 0xbf617e81d10d9d 0x2b5e3bd813b0f21))) (q (q (w 0x1c9a56cc3390c45 0x1b5a56dc4b7096a 0x2b760058011002a 0x29256fc5a50549) (w 0x29ba570c07100ce 0x1cc04d4a6f80c6 0x2b9620d84c695c7 0x39a573c3350c41)) (q (w 0x24c2574c059018e 0x3241534931819a 0x2bb6474867495d7 0x1c5436488e911bd) (w 0x122c26348df8e42 0x2bc62f68a1295df 0x181a17cc6cb05f1 0xb8e17185ef8bde)))) (q (q (q (w 0x2bce5708a6f10d9 0x283257ac8d31419 0x3744364af78a72 0x84c30f4af981b6) (w 0xdc42254afb841e 0x84c3114afd86ea 0x2b7c57d4aff841e 0x1bea107c20f041a)) (q (w 0x182a210c4210d46 0xb742f746fb83d6 0x2b7e02e80e88bdf 0x113c22a83830ff9) (w 0xc343d04afd95fa 0xe745294b01861e 0x3c6078812294a7 0x20fc414862f1075))) (q (q (w 0x2c162a788fa9607 0x2c1e14d85c50c29 0x1872584c5d7061e 0x1882585c52d0a52) (w 0x2c3e1928b0d8be6 0x140a583c5d7160d 0xb0c0914b11873a 0x290c5328323069e)) (q (w 0x10dc1db412395d2 0x2c4e16b834e8647 0x2c5626283fd0c39 0x131258bc325069d) (w 0xc41bc4b1987fe 0x3c610880f09637 0x113a108c05912f5 0x44357497b8152)))))) (q (q (q (q (q (w 0x1bea58ec00b002a 0x19ec07146fb83da 0xedc1f78390963f 0x1c09e810087df) (w 0x2af40c0811b023a 0x2c242a785f90bee 0x406317861712ee 0x2b7255ec1591635)) (q (w 0x99c3bc4add909e 0xcb41a84b099076 0x2c6e2f9861e865b 0x792590c0c90551) (w 0xe8c2094b2383c2 0x12dc047842b0ade 0x2c9600a837a8747 0xf6e1eb83db118d))) (q (q (w 0x2c9e35287330a85 0x167a594c7210985 0x1d5a595c6030a6e 0x6c4519c5e51466) (w 0x250c1958832965b 0x2cb628e8849165a 0x161e2f285870ea9 0x6640f24b2f88fe)) (q (w 0x17e42a786af0a12 0x185c05c80b70b82 0x1e5c317810112ee 0x122c246889b1602) (w 0x67c2c388950fbe 0x167a080c39d0bc2 0x402582c369160a 0x22445358b2d165e)))) (q (q (q (w 0x2c5a080c51d0a2e 0x8ec3554b1785ba 0x4437c4b2d846a 0x2cc643d80150016) (w 0x406080851d10e9 0x27d4579c13b15e5 0x2c5a59ac7bf1667 0x24ea2f7c5ef13a2)) (q (w 0x14dc52649d1957e 0x17b44e84a4d8abe 0x214c245883d13a3 0x1b841a74b378202) (w 0x2cee58789669673 0x2ada591c9ed1645 0x2cec1df87730cfa 0x1fb4240823b046a))) (q (q (w 0x3a259ec86b1152 0x2c6c17e464b8c96 0x2b2c091834f0806 0x1a4433e86e10662) (w 0x8d438a88e90e42 0xa041198b350476 0x1e7c43588a90fda 0x100c33e8ade8807)) (q (w 0x100e12087830e42 0x1a4456f8acb0245 0x188c3b986e10cfa 0xffc59987bf0662) (w 0x10dc20184c507fa 0x90411a823b0f06 0x21ac45487ed0466 0x17e430c41238f3e))))) (q (q (q (q (w 0x2cce080883c8807 0x122445881231679 0xff41df4123891a 0x19244908ab7098a) (w 0xd444a386dd0dbe 0x22a43f684890246 0x2b3c1958ac110d6 0x2b1459b8b330656)) (q (w 0x48e080885310fe 0x23344748a7b054d 0x2cce1a886d914f7 0x1894334873b0a89) (w 0x62c0c385a50106 0x49454882a7007a 0x19d434788cd11d2 0xf619c80c901ce))) (q (q (w 0x20e133814106d1 0x99c21b81411609 0xcdc35546698c5e 0x188432785410666) (w 0x23a454d8b058c06 0x1c5c38a867d11a6 0x17b424584c30e42 0x22a43f6862f116a)) (q (w 0x157c30e4b3590d6 0xbc018829a966f 0x15340f2839104f2 0x167c1db85710a9e) (w 0x27a59ec39d0b3a 0x118c06f80a50256 0x111400380050056 0x15bc1f687270722)))) (q (q (q (w 0xedc59a859d0b3e 0x144445085e1073a 0x17c3c18267086e 0x226402a805d00b2) (w 0x21fc091883d1162 0x22d2015cac50202 0x18bc26180df8916 0x2cfe24584c28257)) (q (w 0x2d0607388cf1521 0x19f41088adf1669 0x2c12095c12b0e42 0x23a41088a9b15be) (w 0x1c5c38a867d11a6 0x17b42458b3f0e42 0x2c1643588a90fda 0x1424281822b03c9))) (q (q (w 0x18542a785c10bf2 0x2b4c3df4b358c2e 0x9e416a831f11f6 0x15c439381e508ea) (w 0x153c2a6860f0ade 0x22ac3f7859f0b3a 0x2d025a1c47f061e 0x1340cd4b418192)) (q (w 0x163c393850b0826 0xb5430984750a9a 0x7941ab85f904f2 0x2d0c12e82511646) (w 0x192438c84c1082a 0xc3c59a847f01d2 0x4ac58288b511ea 0x144445085e1073a))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc0cf883d0056 0x22c443f88991156 0xae0918ac50202 0x22d447a830f1679) (w 0x1444450812b160a 0x17c3c18267086e 0x226445587ef00aa 0x2b144588123107a)) (q (w 0x1c9a23ac10110fe 0x2d02591c425085a 0x2b6c28587bf030a 0x17e4309854d0b1e) (w 0x2d0c12e825103ca 0xc3c59a84731646 0x4ac58288b511ea 0x22ac3f785e1073a))) (q (q (w 0x163e28888a08257 0x20f444c84750256 0x2b1445881230056 0x230a015c10110fe) (w 0x48e548810193c6 0x184a095c9d3138d 0x69c54844758bf2 0x230e37086c906a2)) (q (w 0x16ac48c88d3149d 0x6ac1a889cd0db6 0x6ae2f6832b0362 0x6aa4e6cabf1181) (w 0x233c56141ab8916 0x274e2b8850a919f 0x184a325c64b06a1 0x293e0f289ed0a9e)))) (q (q (q (w 0x2ba45658adf1485 0x2ba62f688d4957f 0x39a582c0111579 0x233e4988a43119e) (w 0x29942f9827313c9 0x2a2c0668387119e 0x1c6458c8124919f 0x39c33a86490d1e)) (q (w 0x1234567468f8192 0x19241208a809517 0x32434780e7007a 0x1a3e21e8ac6807b) (w 0x2612563c7730c45 0x1da258cc6270636 0x281450a8907045a 0x122c56749078282))) (q (q (w 0x122420e84c6942b 0x2d0624984c2967b 0x2d0e12e825103c9 0x2d160ae81590529) (w 0xd925a3c1110175 0x22ec2624b499686 0x171c2844b4b81d2 0x122c41f4b4d88c6)) (q (w 0x2d4615885e8969f 0xe7e1cc839f1649 0x1c82592c51b1075 0xce401e84c31186) (w 0x230e288889e807b 0x29ea5a9c6271649 0x8ac0cd4a7b8656 0x2a025aac5090a06))))) (q (q (q (q (w 0x144441a4a818c92 0x2cce1958b3296af 0x251a461c51b1185 0x246c2274b598662) (w 0xa5a5adc4c31237 0x11a401547d38fa6 0x12344bb878e96bb 0x242430e4b5f88fe)) (q (w 0x2d862b089098986 0x2d8e129808d0141 0x21f25b2cb5d105d 0x144443b4b678a36) (w 0x6a4467884296d3 0x6a619582350476 0x6ac0d4891306a1 0x1f5419585ed0916))) (q (q (w 0x21145b2887910ae 0x6a65ae88751102 0x1c1c55b82331501 0xfe42128573077e) (w 0x17dc2a78b3103ca 0xc6c4bb86170bf2 0x12043c9832b1632 0x21ec23f848d0912)) (q (w 0x21e442b87d50fae 0x17745b441ab8c4e 0x2cc42b98a4e919f 0xa6c307849f04f2) (w 0x15343eb887b160e 0x29bc37c460f8636 0x2b840c0860f016e 0x183e2a784370276)))) (q (q (q (w 0x1c1c3078a8b0f25 0x9043be84370b3e 0x189c2e9819f0466 0x6ac01e87b10656) (w 0x2d942be802b0352 0xd4201ecb5d108a 0x6ac195803d0cb6 0x2d945ae88450056)) (q (w 0x2d7443a8b670352 0x174c46785e8807b 0xf41588b5d10ea 0x3243d841a98056) (w 0x183e0f08b488357 0xac01e86350351 0xf620385788057 0x2d7443a802b16cd))) (q (q (w 0x6a611b832c8057 0x150c1c486e90e65 0x14fc1c188c6865b 0x49229fc8d31232) (w 0xa9232dc0c90652 0xaa2383c327031a 0x29943278931031e 0x12f431e418f8d56)) (q (w 0x1cce1c384548c7b 0x12aa463c2e90c09 0x1f2255c4ad078a 0x7ec01383f30226) (w 0x1842013c09d0146 0x11c02444ad8a8e 0x233e2a4859e8093 0x244e38a88cb08b5)))))) (q (q (q (q (q (w 0x130a527c5a308b5 0x146440549139226 0x17b439b4a819006 0x2ade52384ee8e6f) (w 0x2c6654786e50711 0x18625a4c3150f15 0x17cc4b34b658aaa 0x188c31084010aca)) (q (w 0x2d9e46588e908b2 0x2da62a5817b09d5 0x23125b5c5dd0bd1 0x42c2824b6d9196) (w 0x1364275410b8a06 0x2dc626c8a2896df 0x189c2f44b738a6e 0xc044388a3696eb))) (q (q (w 0x27f64fe84c28603 0x2dde2ee84d90215 0x2dd25bcc5630c39 0x23e62e8854711f2) (w 0xd8a180c3011409 0x167a5bdc14110e2 0x2e453c4b7d886a 0xbb437d835294f3)) (q (w 0x17b447e861e8df7 0x54c0aa82a496ff 0x2e0e068845c9703 0x112a512ca250bc9) (w 0xdd44cf4b859282 0xabc4ac499f86e2 0x2e1e48c845092b3 0x2e262f288cd0e95)))) (q (q (q (w 0x13642e64b8b854e 0xcac1534b8d8ba2 0xa1c58f86bc971f 0x20b641680e2963f) (w 0x23825c8c48d08a9 0x157c5bb4b938656 0xdd41b98b82972b 0x2e66315896e972f)) (q (w 0x17925cdc987050d 0x119442b4b9d8e96 0x2e861cd8502973f 0x1364588c5e11621) (w 0xa86150874c9747 0x17923a2c5d90e89 0xa842f24ba58eaa 0x2e9e0a380a28543))) (q (q (w 0x215a395c72b0e1d 0xac43e94ba988d2 0x2eb62dc85e89757 0x1bf44658b971751) (w 0x20ac1b8837508a2 0x130a415c99f10d6 0xca619480c911be 0x2e5e48786b5050d)) (q (w 0x1aca5d4c26d15d5 0xce45d44baf84da 0x2ec60a484d09753 0x140c0cc840d0af1) (w 0x3742314bb38a12 0x2ede2a384ea976b 0x2ee61b8837508a1 0x1162147c28f09d5))))) (q (q (q (q (w 0x16725ddc37506e6 0x16945c54bbd84ca 0x2efe47e86211717 0x12b24c0c5c31301) (w 0x19ec5d244ad8baa 0x2f06131859e974b 0x2f0e2f688fd1275 0xdaa5e2c5f91685)) (q (w 0xd4a5e3c1bd044e 0x151c23a491d923a 0x2f2626c84ee88eb 0xd32518c5d51461) (w 0xe742854bcb8656 0x9b45c74bcd8bc2 0x23662f688d8979f 0x162a5e8c5ed14cd))) (q (q (w 0x1b24563458b8e7e 0x2b1e48586228e7f 0x10ce21980750149 0x16725a8c5d316a1) (w 0x165a5e9c573084a 0x13a25eac59f080e 0x5842764bd789b2 0x2f6e2b9859697b3)) (q (w 0x13ba5eec1970381 0x25725efc4d902f2 0x173c5ba4be18c5a 0x2f8e11681e496eb) (w 0x5fa5f2c47f0c31 0x3ec16a4be78402 0x2fa647182a885ab 0xa525f5c2250af1)))) (q (q (q (w 0x25425f6c17704f2 0x9342cb49518492 0x2fbe30b83090ae2 0x259a017c02f0721) (w 0x235a5f8c333066e 0x5fa5f9c48b0bda 0x28a40ff80318062 0x257430885c109d6)) (q (w 0x1e425fac6270a8e 0x109c54a4bf78636 0x122c2f68908952b 0x794184840297f3) (w 0x3fe16780fe8807 0x233406888e3054d 0x1afc14342cf9196 0xa140f8860a8d7f))) (q (q (w 0x182e469897f05e6 0x26ca5fdc3fb072d 0x275446249b38656 0x2a5c4624bfd8d8e) (w 0x2ffe23f89be952f 0x2d42600c4690fa9 0x9043254c038c56 0x43c04f464b80be)) (q (w 0x2e94071410f8146 0x301621a8598974b 0x11ba52ac39d14a9 0x24bc22d4c078abe) (w 0x302602f80e8925f 0x54c605cb891395 0x303e3e58c0d82aa 0x30460aa81531395))))))) (q (q (q (q (q (q (w 0x304e25085590c25 0x18c43f68c0b0f9d 0x1f2c0aa81530c52 0x1f0c15789629817) (w 0xd945f1859c982b 0xabc4a884350a9e 0x147428c87c30fd2 0xc3c30b87e5029e)) (q (w 0x302c2eb896f0bf2 0x30525f1cc0f0f9e 0x1f742a387e90a3e 0x25bc30b85c517c6) (w 0x1f3c1878c0b0bae 0x6540de496f981e 0x5dc5f681e512a2 0x144c3e187e1055e))) (q (q (w 0x151c2aa87e90a3e 0xc3c2eb87e5029e 0x1fa41288b7c97c7 0x5dc0f287c30a3e) (w 0x17042fc84eb02f6 0x1f940a78be30c26 0x1f3c1878c0b0bae 0x2b4c3d14c15981e)) (q (w 0x25641b28145063e 0x1f0c3f482af04c6 0x30543ee851d0a32 0x1f3c187896f08fe) (w 0x1e8e60587cb181e 0x1e8e3d1846b0fd9 0x116a4b7c0d10551 0x3444624a2d945a)))) (q (q (q (w 0x1b1c4ea87cb15a7 0x5540a980d10552 0x13a2600cc010f96 0x13645a1859f0762) (w 0x2f8c3f487e108ea 0x1f0c5ae851f0a2e 0xcac3e7830f055e 0x175c3e587e5029e)) (q (w 0x1fb43d187d90faa 0x2e245c047a39802 0x30043f687cb0f46 0x3445c482a88f47) (w 0x5540a987a30fc3 0x1e8e3e58c010fda 0xd9451882630c1d 0x175c3f2814f061e))) (q (q (w 0x17943f6460f8f46 0xd925c4cc0116bb 0x1f940a7860f178a 0x2e020a7c30f0f46) (w 0x30443e7814f063e 0x1f2c5c487570d92 0x183e60687ce829f 0xa542e28be30c25)) (q (w 0x1fb43d185d702ee 0x1f723d1c30f1802 0x53c3f487a30a32 0x1f0a3d1cc010fda) (w 0x53c3f487a30a3e 0x1f2c3078c010fda 0x29020a7cc010fda 0x3444d9460f82ee))))) (q (q (q (q (w 0x1b1c4ea84690faa 0x5544e586c90ee6 0x1d2c5ae87cb02a6 0x5540a989cb119a) (w 0x2f8c30747a38f96 0x14643e187dd055e 0x18ac3f487ed0a3e 0x53c2eb830f0c5e)) (q (w 0x53c3d187ce829f 0x183e4f1861e829f 0x239a3d1c5c308c5 0x6544e947c38916) (w 0x1f7649a8b3e8f9f 0x53c3f884650fb2 0x25ba0a7cc010fda 0x5540a987570d92))) (q (q (w 0x2e240a787d50f96 0x176417f8bec829f 0xe842844153855e 0x6c40744155832e) (w 0x17442f441b186a6 0x1f1c49f8aaa8f97 0x11fc380414f829e 0xfd410385588e03)) (q (w 0xfd62448ae4840f 0xd3a0a7c14f0fd9 0x105426247c78662 0x1f6624588628fab) (w 0x165c2cf84070af5 0x1534218859e8fcb 0x53e600814e8fd3 0x17323f6c3151309)))) (q (q (q (w 0xb4c05880f90bfa 0xf4e1bb83d281f3 0x135a0abc37702ad 0xfac017437786ee) (w 0x135e31787ec805f 0x11d2085c5dd0215 0x174c5d544758baa 0x1fb62ee8b8c8bfb)) (q (w 0x2e623f8c62711f1 0x17645f648f98ba6 0x14fe24a853e92df 0x21a242cc5af10b1) (w 0x9245e348698bae 0x29062e88bf493a7 0x141e28385bb0a15 0x22421edc49507b5))) (q (q (w 0x1e0a285c5170a3a 0x21b2555c80d00d6 0x254a572c80d00ca 0x345a34b5d82ce) (w 0x12241df4b47800a 0x545824b818902 0x2e260b68288960b 0x26fa58cc14f1631)) (q (w 0x34454b4b8d81a2 0x21145d5c8291733 0x127c4bb4bc588d2 0x232c5f44bc78bee) (w 0xb041524be3919a 0x3440724be9857e 0x2c7644a8b1c97db 0xc662a783190c2d)))))) (q (q (q (q (q (w 0x279a5fac0c508b5 0x231422c80c5072a 0x121422549e7829e 0x53c3298b19077e) (w 0x125452c844a9803 0x2ba2605c8d31232 0x168c5bc4c0d8926 0x242e485899096f3)) (q (w 0xaaa4ddc9bb0bc9 0x4c2607c33901aa 0x32c4974c118286 0x305e065845a982b) (w 0xe5a5c5cb8b0c3d 0x9bc14346ef8dde 0x13141ec84c29833 0x6ce0a781b287b3))) (q (q (w 0x1c92503c14f140d 0x53c5474725829e 0xe0a78002951f 0x1ff2323c14f0c8d) (w 0x53c32947fd829e 0x290e0a78a428ca7 0x1aaa327c14f0c9d 0x53c35646ab829e)) (q (w 0x29960a78a648d5b 0x19ba326c14f0c99 0x53c0e8466f829e 0x2bf60a78afc83a3) (w 0x2cea338c14f0ce1 0x53c4b34b3b829e 0x2cb60a78b2c92cf 0x2afa17ec14f05f9)))) (q (q (q (w 0x53c4984abf829e 0x63e0a7818e9263 0x2fc25b3c14f16cd 0x53c35f4bf1829e) (w 0x158c2b3889e829f 0xcc44d28a1c8d7f 0x193c34e81909837 0x20cc28788348d3b)) (q (w 0x307e32786aa983b 0x3086210823d12cd 0x308e43a81670ffd 0x1dca612c57b0b31) (w 0xcc460d8b399672 0x18454786609837 0xa245c481670cc3 0x5443278696984f))) (q (q (w 0xa2461381ad003a 0x1aac34180f0835b 0x2d6a078c64f1486 0x4438f4c278902) (w 0x30a644480150016 0x2cb2615c653077d 0x30b61a783530642 0x15a419b860f13f5)) (q (w 0x151c2cf460f831a 0x472618c435185f 0x12a2094c11b0252 0x30ce30986170bee) (w 0x6f261ac1670511 0x296a012c1c3004a 0x7f41b44a5b82b6 0x32c54b4c37840a))))) (q (q (q (q (w 0x65c1d285089873 0x84c2a243a58bc2 0x151617382868427 0x30ee13680d1054d) (w 0x30f629985310215 0x30f461fc46b1111 0x197448c8a34987b 0x230251ac7570e9a)) (q (w 0xe4c2834c41863e 0x141402885029887 0xe5a622c5330a62 0x2c721cbca6d0dc6) (w 0xf441e683c70a1e 0x98c28988a68dc7 0x22aa623c5171012 0x173c3094c498a2e))) (q (q (w 0x31360c589fa9897 0x22aa627ca070c3d 0x62c5434c51988e 0x314e2f688dc950f) (w 0x312e29785351895 0x18d42ca83b11451 0x3144299852f0a62 0x315428a88a698ab)) (q (w 0x20242888809112a 0x315e3158c4a98ab 0xf441e3846b0951 0x315e62b8611062a) (w 0x311c45585cf0c56 0x311e2978535115e 0xf1c2358bf91851 0x31442b083d1079a)))) (q (q (q (w 0x311c62a8263114e 0xf1c61e889c878f 0x117c0c28c42879b 0x17943a588cb17c6) (w 0x2c4443d883901a2 0x22741e688ab0a66 0x2f8a1e3c531078e 0x34422f43cd81a2)) (q (w 0x1bbe32986ee87a3 0x1d2c36488cb0b05 0x20e406885e50eae 0x141428181850726) (w 0x14c42998b1110f6 0x14d42e78610987b 0xc42744c478a5e 0x14bc0ec8c5189d6))) (q (q (w 0x34459941d98a66 0x31565c9845e9667 0x2f2a62cc5ab1395 0x24e42754c5b8466) (w 0x14bc0f181df112a 0xcac4a141e38a66 0x42c45588391273 0x222411985330a62)) (q (w 0xa9262ec3c7109e 0x1d2c36488e9134a 0x213c0c2832b0eae 0x2b445c14c5f878e) (w 0x232c3ab86c901a2 0x21ec1958ad18e96 0x141428385e10726 0x213c299853118be)))))))) (q (q (q (q (q (q (q (w 0x22aa62fc5e5078e 0x20e462e8c5f08d6 0xa14136883898bb 0xe0442e4c5f82c2) (w 0x317e2978c5f09da 0x18641c0847f08a9 0xba445785d509d2 0x14bc29a8c5f05ae)) (q (w 0x24643ab865d0a66 0xf1c42785e50e9a 0x1b8e62e889d0dc6 0x143c44a85d903c5) (w 0x317444e86e31042 0x1b8e234887a83c7 0xf1c42782331666 0xb6417286ac878f))) (q (q (w 0xf1e1e388389667 0xd320f1c1e31156 0x311c4574927924e 0x317e24589d6988f) (w 0x318624589d71041 0x3122631c3811341 0x202462e889d078e 0x122c62341e383c6)) (q (w 0x1a5453243c788fe 0x311e11989428d2b 0x31262d785bf0529 0x2d6a62ec32b159d) (w 0x145444e4c658876 0x7662e881d898cf 0x17742828c450335 0x202428a889d188b)))) (q (q (q (w 0x229c29981df056a 0x14bc29881e30b2e 0x42c4be889c98d3 0x78c2cb88a70a66) (w 0x21ea635c52f0a62 0x222446d846788ce 0x1b74474864918d6 0x312c16b834f0db2)) (q (w 0x20e4634884f0656 0x14c46224c69915e 0x13fa0efc53303be 0xac415a880903b2) (w 0x213c1598c6083b3 0x165c4538c6903b2 0x13fe297853103c6 0x2084174861b1071))) (q (q (w 0x31a40ec884f0566 0x14c40f18597114e 0x30ec2334c458a5e 0x222462286b5119a) (w 0xcac159882109fe 0x165c45381d9109e 0x20e4297853103c6 0x20240ef8c6683b3)) (q (w 0x78c2cb88a703b2 0x315a0ecc52f0a62 0x14bc29a88af0b9e 0x119e4ee846e83bf) (w 0x177c43d856101a2 0xc7c57587ba89ff 0x23341b68365027a 0x1e6c4318a6905ae))))) (q (q (q (q (w 0x225438e8539078e 0x17a441085d104da 0x42c44e84ff16a2 0x78c2cb88a70a66) (w 0x77c0ec852f0a62 0x11fc50b41df987e 0x173c625861105ae 0x213c195852f0a6a)) (q (w 0x174c63043c783be 0xf1c45784ff0bd2 0x229c299810b113a 0x14bc29881e30b2e) (w 0x30fc0ef884f03b2 0x2fe445741d99072 0x42c44e85610c56 0x14cc29886371112))) (q (q (w 0x77e0ec8635114e 0x2e4c47187390c45 0x20e41e3c0d10656 0x14c4085889d0ac2) (w 0x213c31388a70a66 0x764314888903be 0x2b0462744ff8dc6 0x14d419588388a6b)) (q (w 0x234c29f88e90df6 0x1c8438b87150dc2 0x17bc2cc8415098e 0x42c245863f113a) (w 0x14cc2978531097a 0x213c0ec81e310ca 0x13fc45785ed03be 0xec44e14535987e)))) (q (q (q (w 0x14d444a8a2908d6 0x78c299852f0a62 0x76627f81df03b2 0x315447184fd13c9) (w 0x34419583c71726 0xf1e0b0828a83bf 0x1ce227fc2110c9d 0x24f429ac8e111c6)) (q (w 0x26422f7c32b01a2 0x59c14246e393be 0x1c764988a648df7 0x78c29785310b2d) (w 0x25944554739914e 0x78c2cc841503b2 0x18e4444852f0a62 0x1aca3cdc8a7109e))) (q (q (w 0x9cc15247bb8152 0x20862b3861c9013 0x18f239cc79b0e71 0x1cc231ec5ff068e) (w 0x76431e479b8c9a 0x18f460288888c7b 0x229c0f1852f0a62 0x14bc29885970e72)) (q (w 0x259231ec8a703c6 0x14bc2988599082a 0x22bc316888903c6 0x76445588a70c7a) (w 0x78c29785310b2e 0x1b9c22841e3914e 0x1ce64bd86708c7b 0x20e653281891485)))))) (q (q (q (q (q (w 0x213e06280cf0ca5 0x2272431c41712cd 0x14cc29885131622 0x1312298c1d91156) (w 0xe42c1486592c2 0x1a6a2c1c0d10076 0x1aaa444c1910cde 0x1952453c32f064a)) (q (w 0x21ec61e89a10b5e 0x146444e88950a62 0x78c299852f0a26 0x302a0ecc1d91156) (w 0x1a6c0c841e38876 0x14c60c282aa8a5f 0xa12299c3fd12cd 0x19741a689fb0342))) (q (q (w 0x259a0d0c6e10d92 0xcdc32646558832 0x39243dc2fb0d96 0x229a44ac059019e) (w 0xb041a6489d8c9e 0x11ba163c277058e 0x11b2455c4590802 0x29cc457c3b7086a)) (q (w 0x1162470c4570726 0x1504302493d97f6 0x26461878bf68a83 0x18724e1c84f1701) (w 0x1eca4eec6190bd6 0x187a4efc13d0292 0x7c58c49e58656 0x2fde00f80e895d7)))) (q (q (q (w 0xa2a5fdc0f7025d 0x231c4264c058c02 0x1b3a605c5270a5a 0xa2a0e8c2fb03a2) (w 0x1502367c2e502d6 0x26bc283454185da 0xc3c318836c935f 0x30fe2008396987b)) (q (w 0x280e30a8a0306cd 0x3116296852b121d 0x312e2938a0d1159 0x313e0b182e50515) (w 0xefa573c5f315cd 0x188c31084010be2 0x31561998b0c8be3 0x17ce2f982bf0c41))) (q (q (w 0xf4a62bc3fb0989 0xc544144c618d4a 0xf942054c678f1e 0x12542428a6c8817) (w 0x220c252879698d3 0x29942fa890e98d7 0x11441ef8b188beb 0x86c042490f889e)) (q (w 0xc3c518883a810b 0xb5c1e389ac8437 0x211a4d6c54712ba 0x2f9a636c62d0c5e) (w 0xbc414540298052 0x1ba434b4be782c6 0x17042744c6f8712 0x31ce2aa817e98e3))))) (q (q (q (q (w 0x23ea0f2c1d903c9 0x76451b48fb83b2 0x164e0ec8592946f 0xc221f4c1d907d1) (w 0x764538430983b2 0x27ae0ec89ea94e3 0x27123b4c1d90ed1 0x76450449c583b2)) (q (w 0x28160ec8a049413 0x2aba553c1d9154d 0x7644f64aaf83b2 0x2e0ec800a93db) (w 0x21c2430c1d910c1 0x764008487183b2 0x560ec80148023 0x2cd2334c1d90cd1))) (q (q (w 0x7644834b3583b2 0x2d0e0ec8b42920f 0x2dea1cfc1d9073d 0x7641804b7b83b2) (w 0x25460ec89508603 0x100a5f7c1d917dd 0x764582440383b2 0x7660ec8a5a960b)) (q (w 0x5a52dc3d7098d 0xc9c3554c758016 0xbe632682f898ef 0x31e600580150e21) (w 0x31ee428813d0f39 0x2b5c0a0813d0ee9 0x1e540a287868eeb 0x4463a4ad793be)))) (q (q (q (w 0x274c3b44c75802a 0x25441b149d382ee 0x543544c7d91f6 0x17e46094c7f8016) (w 0x1c8c4a8886102a6 0xc3c61e89590492 0x16bc4a74c138bae 0xce0388032929f)) (q (w 0x320616c82e50d55 0x5760ae81590531 0x2f2214cc95f037d 0x7924afc5d902ee) (w 0x792641c24d04b2 0x45c0398c8581ee 0x1eaa643c309023a 0x16dc5134c89828a))) (q (q (w 0x323624f8adc9917 0x243a55bc177156d 0x5ac1424c8f8042 0x4463f4c9185ca) (w 0x324e0088c7898ff 0x4ca64ac2150321 0x31f264bc1350096 0x23ec64b4c7d81ee)) (q (w 0x31f408b4c9798fa 0xfcc130807a9933 0x23ec64c811506c6 0x322441843f398fa) (w 0x304e3188c129913 0x32663a588cb15a5 0x71264dc31f026d 0x32760bb815312a2))))))) (q (q (q (q (q (q (w 0x23ea64fc5f903c9 0x2d146094ca184aa 0x8640c84ca38bae 0x1a7e34f8190994b) (w 0xa12653c5650c3d 0x10a42684ca983e2 0x2bec1a64cab8c5a 0x151c2ea8c70869b)) (q (w 0x7bc0a84afb895a 0x188a657c287195b 0x2712652c9fb194a 0xb442824cb18492) (w 0x32d61c083b69967 0x246a65bc1f505f1 0x10ec48dcaa1091a 0x32ee0b9856c9973))) (q (q (w 0xc3414e896d07e5 0x32f62b8850492db 0x1c9a65fc49d0e4d 0x12cc6554cc18966) (w 0x330e5c988c49957 0x1a7c5c04cc581a2 0x331e05187828d3f 0x12b21bbc3770a5d)) (q (w 0x15540f2452f8c5a 0x28fc2b681e49993 0x71411089ed12de 0x157c282496f8382) (w 0x5dc4cc896e9997 0x26660328bdc92df 0xf045eec391076d 0x141c1128beb007a)))) (q (q (q (w 0x1940cb816f0742 0x9e40b881e4999b 0x29c653882970526 0x5bc1d085910a0d) (w 0x2eb447c4591832e 0x164a47cc5d30c56 0x1d141bc45938766 0x1e3a3a2c15d156e)) (q (w 0x331455bc711016e 0x12742518014999f 0x1e3418a881299a3 0x344661881299a7) (w 0x86430f4cd59022 0x336628388a099af 0x1daa66dc23906a1 0x2046154cdd81a2))) (q (q (w 0x49402d805701d6 0x19f434880e10242 0x26fc3878487092e 0x3444158339118a) (w 0x3862518cbe8103 0x3ae2a4838b09d9 0xc8a090c4990f29 0xf2c0a683a700d6)) (q (w 0x2d1c01784a911f6 0x28c408883f10a9e 0xd943098b45129e 0x23e42dc830f06da) (w 0x2dac5ba8bc504c6 0x2aa2017c2b30ba6 0x5b44c54323891a 0x121e38488c4874f))))) (q (q (q (q (w 0x53c1a6c32f0699 0x197414586cf02da 0x217436d876d0e0a 0x157c283414f88a2) (w 0x253e5fe8c3a892f 0x2db435a4b4781a2 0x21725e2c61b16db 0x2fc430f4cbf8042)) (q (w 0x33862b1896699bf 0x338e24a848512cd 0x150a672c4df08a1 0x1604533479b8f36) (w 0x122c21d85ed08de 0x24644748717097e 0x122c21d844f0dfa 0x2dce1c08b728b03))) (q (q (w 0x12fa673c41f098d 0x24cc227493d927a 0x33a6216859e9267 0x6f2675c47f1525) (w 0x20c2676c15902b6 0xe4c24b4cef88d6 0x243c0108450892f 0x33c64bf89190512)) (q (w 0x28a679c24506a1 0xb940a84cf5811e 0xe9a67bc2870512 0x92c0f243a7870e) (w 0x1cac4624cf984ae 0x24964928cf28e57 0x24f426a818d0be9 0x232c38b82a51922)))) (q (q (q (w 0x1bf448c86c90cba 0x249226ac26d0e0a 0x13f465245f5883e 0x232c4748a1b0c46) (w 0x1b243238a0f0d36 0x262c38286fd02da 0x35c195843b08a2 0x113a0b6ccc301a6)) (q (w 0x309c43244d589aa 0x13f621d82e50d5a 0x270a0a8c69502a1 0x10ec228844f070e) (w 0x2e244e184c28d2b 0x1c1448c865d0e2e 0x7bc43d49258d2a 0x115c25e846c90f7))) (q (q (w 0x33c0628aea88db 0xc861908c76927b 0x3a24c5cc390f7d 0x323c14549c380b6) (w 0x31de4bf891910ba 0x1842647c3530db6 0x17542a9838b18e2 0x31c623f8b5a8c23)) (q (w 0x74235bc6b711b5 0x329615f8c9183de 0x13f267dc06b0389 0xc2459a4cfd865e) (w 0x11ac4454cff8f9e 0x2c5416b86f49a03 0x1c543b886150d2a 0x27542fb865d1232)))))) (q (q (q (q (q (w 0x31e438787091196 0xe4c1d0839b08b2 0x151c2a6883319fe 0x2a5c2e785dd17de) (w 0x1f3421d8b5b08fe 0x2e0426a83be8deb 0x194c52183830dd6 0x10ec1d3816d0c8e)) (q (w 0x330c06980d70656 0x1bae06580e289ab 0x1faa5f7c4a71919 0xd9a63cc159176e) (w 0x5840e04c8d91f6 0x3944ad818500aa 0x1b2433e865d0552 0x9b421d845b0e1e))) (q (q (w 0x32841b34cff81a2 0x340e09e8a371943 0x341606587ab0f9a 0x26fc23f8bad0c29) (w 0x32e43c783151a0a 0x2eb667f88290b9e 0x1c3c30a865d0e85 0x10ec4df845b08fe)) (q (w 0x33fe59b810a8e87 0x32860a28ca106d9 0x2842496c92d089d 0xd0a682c6bd1326) (w 0xd0e2ba840d0822 0x8b411784091369 0x23ea204c5790456 0x1c8e61e83670e46)))) (q (q (q (w 0x167a1a1c3430811 0x13ac1d8803104ba 0x173c2a384d91452 0x13464d44098c56) (w 0x26d45aa86231766 0x276437e839311d2 0x157c26c843b089e 0xc8c3c6404d96ee)) (q (w 0x2ece5cc881093b3 0x11440d184df1005 0x197448c80e512b6 0x1c244ea85ad0cfa) (w 0x231451685eb0e1e 0x10ec068826d0e86 0x30f621b859e89bf 0x326e51e88bb1811))) (q (q (w 0x122448788ff13cd 0x10ec6138b5b15be 0x341e47d836891ff 0x256c33e81a301c9) (w 0x23145b68a2d0e1e 0x68e21d80d104da 0x16b254eca9d1189 0x275401c833706ee)) (q (w 0x28b439584db0bd6 0x137c3a188c5153a 0xdde13680d10876 0x28a427583130061) (w 0x34262a385ad9462 0x1c92685cb991069 0x157c0854be797ce 0xb0c33f80ee9a1b))))) (q (q (q (q (w 0x9c405586e5050e 0x2464228890f0712 0x1c3c384805d00b2 0x2a745b684890902) (w 0x30e421d89bf08b6 0x3be32e828a8157 0x141a161c1451919 0x2f7233fc39b0ade)) (q (w 0x11fc59a46e5808e 0x232c22784590726 0x302433b86751232 0x1f3421d86690ef2) (w 0xa2a59acc390f56 0x2cd416b8c671a0a 0x20cc0b3851b1076 0x10ec26f87f7106a))) (q (q (w 0x173c31585e9056a 0xdde0d1837689bf 0x1554649857503c9 0x185c30885f70bf2) (w 0x2fc026847f0c2a 0x246c3ba8c670156 0x2ddc204883b1936 0x1fdc3e687ab106a)) (q (w 0x10ec26f84db06ee 0x30e441582b516a2 0x1362e7862b0bd2 0x30243bc8b091879) (w 0x11fc22787050cfa 0x20cc41d85471482 0x2e643fb85110a2a 0xad45a8843b009a)))) (q (q (q (w 0x2ecc2e7862b0bd2 0x1142026c62b16a2 0x24644ad837789c6 0x231438787090cba) (w 0x2eaa204c43b01a2 0x11ac400404d809a 0x2cd6235881889bf 0x2cd25b6c51109bd)) (q (w 0x2d4426f8cef0346 0x13447b85e9056a 0x11ac42348f78b9e 0x60a026c04d11ee) (w 0xd940de80250626 0x1cac516831f030a 0x153c47d472b8876 0x216247bc61306ca))) (q (q (w 0x1774685402f805e 0x1fda646c04d187b 0x342e15a8d059732 0xc7c54884f90c49) (w 0xc5451b83650f52 0x1cac2d289d90f92 0x1dc438786c90876 0x98c06888c513aa)) (q (w 0x143426d862b1046 0x18ac187802e8e57 0xbc3958810805f 0x115c25e8d05175a) (w 0x144468584db0c56 0xba395c04d191a 0x23e442c8959099e 0x33bc2048b35061e)))))))))) (q (q (q (w 0x1444685872b16da 0x13422b84db191a 0x342441d402f8c56 0x16e42e784cf9066) (w 0xad4158862b0b76 0x208c47985ac8e57 0x145439581a31036 0x16ec2dc85cf0bfe)) (q (w 0xad41588c3d0c56 0x1fd406887428b5b 0xac415a85ad0fee 0x16b631585b90b9e) (w 0x173c14081a3099d 0x20ca267c19f0c56 0x133c5cc88110436 0x18ac2dd85b90a2a))) (q (q (w 0x13ec54c421b987a 0x3441368bfd0552 0x1fdc5d68cee899f 0x18ac2d68c3d099e) (w 0x133e026802f0436 0x2044419830f12c5 0x86c2678b990fee 0x16fc2e7802f0b5a)) (w 0x1672017cbab009a 0x289c5a1404d8ade 0x2440f2421b86d2 0x99f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,810728206269186100),(18,828759099802173573),(19,66800826099900788803485832),(20,98967322140813),(21,1026920227353051177),(23,139104931733568),(24,887308094182588581),(25,59243416400319521383055493),(30,131957436063918),(36,1108012517093875847),(38,9445818460257040064688),(41,7932847631706153353351),(64,3911101587032656551953),(65,77380144655278989489987729),(66,9961593115210722435078),(85,247617327518232445277989732374),(88,12081062043),(90,7932901679850289528979),(111,1135043453593067613),(112,9150598491985956544632),(117,132506520756388),(119,238048294379556),(120,26125523829298031266073451462563738204488008253444),(124,5111776360372363224598542533501083),(127,981889732597473426),(128,170982447177759),(133,1121527164602957921),(135,62870636581021727692275848),(144,1008892086827352157),(145,68723168034847),(148,67405731857672160349945996),(149,563000535318773820),(167,20272877121226627562851378843676483590),(168,262473513614020486333089488900),(169,1031430430090764457),(170,1108012517094137991),(171,218259904036963),(174,1098979476296196244),(182,250090184581277901051897749544),(183,1040432680804884615),(191,810742502202318980),(192,1026915284316102788),(193,1026919682631049348),(199,421967749342159459622661963987299036446724),(200,10847144907794660253702),(205,95668787273862),(206,126455515504774),(208,1072075721353374567144484126761),(209,47832447229993),(212,1441187618040832017),(213,963857187447693335),(214,51176616607989859662019131847187963910),(216,1441305816749015081),(217,945823066384076886364528320556),(220,29140413874184),(232,307041168638452088749129302044),(236,1040433780048076967),(239,549495785227034679),(240,73752887558569537844977832),(241,1878069772278227021),(242,102266259734690),(259,131957302001805),(263,1720545485649223727),(264,153935319212039),(265,13503521126143398363185),(269,348490686990447881973653780134568473649309),(271,128452426897000134244352014),(315,14905230450026009223186),(319,102266662445202),(321,27807507699143586621923340),(327,73753182891143742732312757),(329,846777897163456660),(332,767576023328736976144813187122),(334,6936804533563372576901),(336,68727597662268),(353,633893309312758013987875209375),(355,1000352268206476385005313851410),(357,1270082716897075218),(359,227054990114871),(360,131957435981998),(361,9076897086833086128283),(362,75564874335441879278280851),(369,1711436584052023325),(380,262462633392378466706752110620),(382,307041168527758110209454997532),(384,77378373727300121617735825),(388,1139514621251829917),(396,9445872508950931742893),(400,14905446628856175190060),(401,53331817111574),(404,436899745752342559),(406,33853944789819434383802372),(417,338961119141196149875875578382672245022870),(422,14094753691269427855407),(432,5213094309532466471032427897823368),(439,80273342496835),(443,186923755388965),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(452,1459221259950268420),(456,125358017388676),(459,262474119257666047147430658054),(463,8043748802220791185540),(465,8892371093253319286929),(466,1040455773166313607),(467,454908646032580613),(470,1396146124611698710),(471,563000535318757431),(479,15053020595190753755202),(481,923326993851793540),(483,169335864131637),(484,932334193106534532),(486,227054990057510),(487,986377388634980484),(488,188022327394359),(489,222108194734179),(492,23623114829),(493,1711554783766782029),(500,77380550699847784177467564),(503,8412652155195163213956),(505,262729227853254708845253309685427799752836),(506,193521630584909),(513,626471413061253001856599474333),(516,55531176124469),(517,13429788191944442880044),(528,277330608654923736974124138512),(537,72845344589573134576918664),(548,119861130453138),(550,186923151450180),(553,3394570242119423991820),(563,68726859423766),(566,16643792983),(567,25636610158),(568,15237560094622271291418),(570,9445872508951535780027),(572,1008928926440472731),(579,27918000150),(587,127004733988935),(597,138553499295900),(598,9445872513900143747292),(604,21542699059),(615,6862963503626974257287),(618,17614319707706768770618002547990241320),(619,1139543210634780829),(622,75264081897700109228916828),(623,136900472733736),(630,129757741613220),(633,130857387319462),(638,479136350120297423144406481853824155164718),(639,122414069709930296015732740),(640,1585329198691262513),(643,130857387475110),(645,126459139006505),(663,9335178533710396661980),(664,1396207697866973206),(665,2251609936497483573855380341899308),(666,1724926490199908374),(671,229256563826765),(672,14020088513049668362285),(673,13429734148748914294828),(674,1387144422915194909),(684,1080994217999302828),(685,1135039063399170220),(686,1135037413527748780),(694,1139536614974136484),(699,131957436235982),(700,131957436039342),(701,131407076245678),(704,68727060832343),(705,12618969110134265028615),(707,8120967260),(709,15680241429891399680048),(711,1117019159478968361),(712,9482711948402848243847),(713,636377351706831180216216756393),(759,68725315739703),(760,123324527390587836625862718),(761,25636085819),(762,508960088569397265),(766,9187347846801680384133),(772,1711436585126035516),(773,15385147558008279416877),(775,549495783079452719),(776,1153060608197492941),(779,1153060608667254972),(781,169328817659957),(798,6896281738756362718397396637204484),(801,101716705206406),(802,86867257507863),(803,1769950938648330244),(804,3449113),(805,35738288988177),(806,1751958533056086060),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,17614238560735380151424580822902341649),(811,1878069772278399068),(812,2793793),(813,1288065231247106062),(814,3547445),(815,1860016886029533206),(816,19948751844240868136501252),(817,3318025),(820,76473450290566916352499857),(821,3350799),(822,3547409),(823,1769972931565568044),(824,212945636025492529259076435972),(825,1153060608666992819),(828,35738154827798),(829,3514649),(830,3547417),(831,132506654990502),(832,3219739),(837,3514653),(838,3547421),(839,186923487027268),(840,3547423),(842,841831266974957574491709390871),(844,3186983),(846,252559716987521837668862312452),(847,17614339990118185811017837992636375046),(848,85768417288246),(849,14352044320389790793794),(850,14942340130748496445506),(851,725166961717592080),(852,756685010740740136),(853,1819512527466643500),(854,1842030525603495980),(855,1026900988382969956),(857,1878068121400131634),(859,20737351735),(860,74357940935341591244529842),(863,131956831281231),(864,62870636653085369849487502),(866,3449143),(868,3547447),(871,1387164214929825837),(875,864771401797632064),(880,3547457),(881,4501514517373711433798),(882,68916446482411712974741636),(883,262473514794756239832709087236),(884,3318085),(885,18791194655),(886,3252585),(887,30830486412040401280090116),(888,1134987379439861884),(889,2271904730338006202848682145497134),(890,23386847580523345947369181423078247501507034791989),(891,1080944183911415920),(892,963850593599782998),(893,11363649245956354228265),(895,176478126571600),(896,186931809394770),(897,9445602263833815408807),(899,11437445232199360462895),(901,963857187447693365),(902,5838921759),(904,80273342496822),(905,1035908187637710950),(910,262463237744594295481530769412),(911,1008886589873487968),(913,42540427871878387091561147708734701727),(914,6247244621162532862840330510475270),(915,1117012568181407864),(916,3416421),(921,186923755470853),(923,68725986730013),(924,6896247072203136789255777889075204),(926,14020088513050473963612),(927,20871757886),(928,9445818464106740195533),(930,604183956963655575247359361156),(931,66524816048159),(932,1080989266975072308),(935,3121529),(936,14020088513050473570349),(940,131956697145398),(941,1135039062794535033),(943,1441187618913329169),(944,131956831363173),(945,2293911),(948,869298644079460514),(949,47832917008406),(954,725166955476254736),(973,277331515939669825596911108140),(977,9261373532570748764310),(978,711649014467035166),(983,8892199939422498898056),(989,15385134050507730640915),(993,186925366124631),(995,175926223011871),(997,1153058410315161784),(999,9076883578782177681577),(1001,9002857885867424759941),(1002,23624032353),(1004,68725986787381),(1006,8389599329),(1008,544983387359035430),(1010,9445818463007295275182),(1012,9445872508951267483824),(1014,9224493560170953719986),(1016,9335174030110769250488),(1022,32039596730626465721270276),(1028,1396149973305188390),(1034,53331683213341),(1040,210014909030479),(1045,67),(1046,6174572566),(1052,17613609726801645310645872814238875652),(1056,1099004218328064164),(1057,6174572552),(1063,1842020080779714564),(1068,633901773785977887723682726069),(1070,229252738285621),(1072,633901773675207329297907171490),(1073,18777495616067495222851165422361100332),(1074,123323420617485105863802946),(1076,633901773084911518939671339176),(1078,1116972980930379896),(1080,869296994543485073),(1085,2515281253486273311526558770700316),(1092,262474118076930293647676858374),(1098,153937466695687),(1102,262463238002884740209226858500),(1107,1819512527936544812),(1109,14094852772111974023247),(1111,9150670545731167223944),(1115,1540287703248683087),(1116,131956831363126),(1117,2892057),(1118,18858385500),(1119,8389402646),(1120,25636610110),(1121,131956831199273),(1122,22951944214),(1123,14020088513050138124341),(1124,25636266046),(1125,3383639),(1126,3383607),(1127,9445818459157528420528),(1128,34088551882774),(1129,3416445),(1130,563017030140919868),(1131,563017030879158364),(1132,8389042205),(1133,18791194679),(1134,1720442135448969278),(1135,194067963502614),(1136,10331293706489241985095),(1137,188022327238678),(1138,1396149973036736534),(1139,22817767511),(1140,3383679),(1141,563017030878871612),(1142,56826191963905616159858828),(1143,68724980154397),(1144,188022327394335),(1146,134702322122872),(1147,348491185633614273047966974241132099420319),(1148,9335174018563480944821),(1149,869299742987010207),(1150,3137657),(1151,46525130042935917446037087630905196550),(1152,9150310206077084893214),(1153,2531613),(1154,27807249431213007027019788),(1155,77378373727310567179542673),(1156,67077592064092),(1157,549501283859177552),(1158,5839044676),(1159,102762384385389676296454148),(1160,27716960318),(1161,436899747228958742),(1162,3449141),(1163,2548021),(1164,3416405),(1165,6510231581),(1166,66524816048176),(1167,1108012517094514854),(1168,3514721),(1169,186925366042653),(1170,2150185511194673922194579583811607),(1171,1391648023146627120),(1172,1927609368179343420),(1173,3449173),(1174,414376249252003876),(1175,1720563081526566934),(1176,1787965339640979460),(1177,53332488634448),(1178,2891897),(1179,210015110414398),(1180,66524816007216),(1181,210014908719159),(1182,30226355566146064090325001),(1183,2531449),(1184,2793593),(1185,66524816064560),(1186,1026943868463800416),(1187,60477502111792),(1188,292766964819312678),(1189,62870636662092569238446216),(1190,176475643224100),(1191,391847256133115926),(1192,869296994543542434),(1193,66524144902180),(1194,1396146124410445839),(1195,175926222970928),(1196,77380144655277889508679840),(1197,169328482099236),(1198,9445872508951536042172),(1199,1040457421158785193),(1200,123314603042287727034376258),(1202,8120967248),(1203,262470492037476332793191841836),(1204,9002857885867424587923),(1205,968383332164452484),(1206,3914960670149358478492977595654292),(1207,9335083926778918805640),(1208,9445872513898734166197),(1209,3088693),(1210,3449175),(1211,9445872513898734067869),(1212,210027525103647),(1213,186923150925843),(1214,210014305050686),(1215,3416373),(1216,1153060607593439420),(1217,9445872508950931939516),(1218,9445872508949925167261),(1219,2793781),(1220,369332556396904484),(1221,136350046027863),(1222,4169419059958877954089),(1223,1441214007528095785),(1224,1139514621720789020),(1225,3514709),(1226,1153058410314768553),(1227,8892199939422498881672),(1228,1040432680335081607),(1229,3449209),(1230,1139531116677685405),(1231,991299),(1232,8120885316),(1233,25636331582),(1234,25636094003),(1235,9445872508952140095664),(1236,186925366001693),(1237,22817570867),(1238,762648444787387580321118060597),(1239,1720502064537452606),(1240,9445872508950126370985),(1241,14094852751219776479254),(1242,1121523316177813670),(1243,3121461),(1244,563003283292438557),(1245,563017031751532604),(1246,1391681012522254396),(1247,6174728214),(1248,35738154885173),(1249,18790621189),(1250,869298643609600157),(1251,208915598639164),(1252,208915598770236),(1253,1396151622304153638),(1254,68725987049534),(1255,7121289990348647751840),(1256,563003285909807159),(1257,5192863893410464827123968599408800),(1258,3514711),(1259,68725651284021),(1261,169330361204789),(1262,115461750924706449433526382),(1263,869283249305419806),(1264,175926222913567),(1265,3137847),(1266,1720442135247331383),(1267,56826647010265992777535161802048978948),(1268,1711498158918287452),(1269,76171329727819428086251716),(1270,1139514621721690274),(1271,9003074083391569952837),(1272,1387141674270367780),(1273,77380144655275690485457056),(1274,968373436358566035),(1275,9335151505515361181892),(1276,76473634987712128721838227),(1277,1396149973036736550),(1278,67076719607870),(1279,2810167),(1280,50583037984776),(1281,7748514370368613309279897415778464),(1282,77378373745326614956466321),(1283,33551491928950896100589612),(1284,633898145016036472503902929055),(1285,68725987008582),(1286,208915598770268),(1287,1396151622304178214),(1288,186923486953501),(1289,14020088513050473963580),(1290,8389402686),(1291,436899745752399932),(1292,27918082140),(1293,22951944262),(1294,292768064666509362),(1295,435805372385088021483240956039),(1296,1108012517093335079),(1297,73752924623181822760534108),(1298,2809977),(1299,75564874335441879278280861),(1300,1121526064957112516),(1301,22817767475),(1302,3210102794234831880214),(1303,846777897163235461),(1304,9445872513900143747260),(1305,991240),(1306,207264116285476),(1307,77378373727307818400473245),(1308,126458199326803),(1309,68725315657759),(1310,193521630584849),(1311,1022420481855627428),(1312,76473745654667421699965096),(1313,1787965337157812228),(1314,22818021468),(1315,1022418282630906004),(1316,9445602263833211363488),(1317,8855500112655790506084),(1318,1153054003207970897),(1319,188024743452694),(1320,1153054011731746992),(1321,127008761372838),(1322,127008962699430),(1323,153934379532305),(1324,14020088513049064480837),(1325,1585320401323008069),(1326,66497856896837421320347788),(1327,1032517256845904827934420205637),(1328,9445602261633180622909),(1329,9150454357554480742416),(1330,1783483730447679532),(1331,563017030879117394),(1332,226507784814684),(1333,131956697145385),(1334,14610298737421724516418),(1335,7674638256169192398983),(1336,604170356437472921030434726036),(1337,2293897),(1338,1531393202660483108),(1339,3691421727),(1340,8449437547608159789189),(1341,227053513662486),(1342,227053513662502),(1343,27985150020),(1344,1080989266169765928),(1345,869283242392649744),(1346,22818627666),(1347,11437445230550092947487),(1348,66497856797758229383905413),(1349,6510067741),(1350,186924292341837),(1351,1751936540138848260),(1353,27985150034),(1354,8781650092015765151889),(1355,712726),(1357,18790932499),(1358,5838651400),(1359,2810165),(1360,23623114781),(1361,26297162157928486757777430),(1362,68725315698717),(1363,633893309312739995191319216287),(1364,6174687254),(1365,1116968032187777040),(1366,1099010815599329485),(1367,1139516821281816738),(1368,1117019159479066665),(1369,1108016365720871110),(1370,9261364533069014925476),(1371,6678392464703473762332),(1372,1035914782559625239),(1373,12544921009180457697362),(1374,108312969494662),(1375,1788082988123496479),(1376,6510305342),(1377,170428463505427),(1378,136354743590953),(1379,60479649742910),(1380,23623114843),(1381,18790735891),(1382,1080994217999442092),(1383,6510313534),(1384,1697904892972613687),(1385,22951944247),(1386,9445872510600199241915),(1387,869283245211238428),(1388,210014103330847),(1389,9150589481488032718968),(1390,981897982156210240),(1391,18790817797),(1392,7674638256169058181253),(1393,53199119357155448965939336),(1394,9150242661430939549736),(1395,25636069407),(1396,68725987049532),(1397,30225949706249592599814150),(1398,3137817),(1399,193522435891280),(1400,1711436585461653564),(1401,614081130122138649675026276472),(1402,229256563884124),(1403,1711436585461653596),(1404,9150553421901131186296),(1405,9445872508951536042180),(1406,102762605831901251408805892),(1407,25635987503),(1408,869298644079050780),(1409,1157493281471856694),(1410,981897982156251301),(1411,77380587498732848476881044),(1412,869292042378199056),(1413,3129451),(1414,25636094011),(1415,25636118587),(1416,130857387704535),(1417,175934544551998),(1418,1720568579890094159),(1419,175930249584699),(1420,30225949706249592599789572),(1421,210014103388219),(1422,1026940575633997924),(1423,32988906012694),(1424,1396146124410372127),(1425,1117025213370474616),(1426,131948173770793),(1427,2271899778577775274351287710793772),(1428,28991823964),(1429,940911810001611834206425399388),(1430,14905446628855839596585),(1431,14832050273),(1432,981902380337037398),(1433,15089914069593136472110),(1434,136901278040116),(1435,25637544058),(1436,210560839303228),(1437,7748142939086975578280643652861996),(1438,193520556679185),(1439,23623344225),(1440,193522435891229),(1441,1085473625552068770),(1442,1098981675520925859),(1443,47832917008437),(1444,9334921799940239065116),(1445,6510215176),(1446,74357461301979076122427542),(1447,138544975421494),(1448,1153058410314866869),(1449,9482766001488410361897),(1450,9076838540037124849798),(1451,126450615631913),(1452,60477501997087),(1453,6510313554),(1454,544991083940454441),(1455,77380587633836983369572406),(1456,549501283859177564),(1457,72845455265533977341075596),(1458,76473782561666368001245357),(1459,68623687457151986946961698742191243308),(1460,9003096601389706944685),(1461,1153058410180960440),(1463,1099008066954502308),(1464,1121526065091354820),(1465,1121523316177084485),(1466,1139547611433148600),(1467,1121527164602982497),(1468,210014304886863),(1469,477902286077402023408285507729),(1470,1153054011597529264),(1471,68727597809726),(1472,15053020599040051101762),(1473,1540278906820018231),(1474,66526628167748),(1475,27985068100),(1476,1387164214124494853),(1477,14093857468346309992470),(1478,6174728247),(1479,1396151622304153622),(1480,186923486838813),(1481,188570606690326),(1482,1121523316177100897),(1483,4501446951832616607794),(1484,712759),(1485,187470759501874),(1486,3375225),(1487,15100198979),(1488,1108016365720846543),(1489,130857387729111),(1490,991254),(1491,62871263855893024783581320),(1492,170427993727007),(1495,15385134050509878386741),(1496,77379554490089513994952861),(1497,12080308276),(1498,74357129229057803179778183),(1499,9335151512112632447140),(1500,2785347),(1501,22951944259),(1502,9445818464105330450577),(1503,66524614680598),(1504,9445818463005819019433),(1505,68727597441079),(1506,391846156621488150),(1507,1153060607526084765),(1508,1099005318040944804),(1509,1441187618913443888),(1510,130857387614374),(1511,1396151622304178198),(1512,68726725247058),(1513,1153054009650970799),(1514,1153054011597381808),(1515,1099008066954502340),(1516,129757741613093),(1517,9445818463005751771311),(1518,8412652158497523302532),(1519,9003051565391419875461),(1520,9335137994716412084412),(1521,1860034478551121942),(1522,9335178535360133562461),(1523,6247244621162532862840330309050374),(1524,1396149423549374502),(1525,131957436039345),(1526,153937466810376),(1527,9335047910077265846336),(1528,262470492037476332793527459884),(1529,8389492833),(1530,188022327492627),(1531,18791047173),(1532,8389509217),(1533,57430876234641815261855886),(1534,20871569430),(1535,14831771670),(1536,462804790350093480401495065571163652538372),(1537,1139547611432755381),(1538,11363757359288130379812),(1539,25637544061),(1540,18790817809),(1541,1711473419906539573),(1542,68725986787357),(1543,1396163716931960863),(1544,68010268423848631332905102),(1545,626465669077027716290502213792),(1546,1720563081526566943),(1547,188022327492639),(1548,169328817692725),(1549,35738154868767),(1550,126459139006518),(1551,262463237744553761983627837444),(1552,152464114477142015958780054190553332850734),(1553,8412679160296561352741),(1554,72846488530926476014780590),(1555,6510305362),(1556,1008926177124515936),(1557,262470492037476332790507159556),(1558,122113314174702019414515753),(1559,9445872508951535943856),(1560,9445872508951536083120),(1561,633901773675279406684966453404),(1562,1387164214124494889),(1563,9445800424966601416864),(1564,712735),(1565,1396163717401862197),(1567,274854729019115365490154291206),(1568,25637150845),(1569,130857387212871),(1570,227056332455986),(1571,97314899763262),(1572,1112492474403037348),(1573,208924121587804),(1574,11437445230550093045801),(1575,1387144422915153961),(1576,73753182891143742128226472),(1577,1720443784716410942),(1578,25636069431),(1579,193520556695623),(1580,1396161518579933222),(1581,1441249191900184631),(1582,53332488495159),(1583,68725986828341),(1584,262474119626695511910847709250),(1585,13221437527),(1586,6510313559),(1587,1139514613868970012),(1588,14610384314611744227394),(1589,9335079443514820132892),(1590,1157564208629153856),(1591,1319609671501783044),(1592,14831853650),(1593,76473302878739515617616004),(1594,981897982156111924),(1595,1032472218935060813647915925510),(1596,9335151505515360837744),(1597,8855162322339282550812),(1598,32071438946930506450836585654959448219),(1599,981897982156013608),(1600,14905446628856040955950),(1601,1085469776657326242),(1602,6420241645857945133211),(1603,5131994375935408803559223275454609),(1604,869283245211435038),(1605,75566903486297736943493277),(1607,2028444002481284215375890131075078),(1608,307041168638452088749129244700),(1609,119860593524790),(1610,10847144917140509089798),(1611,302202813264740286061927487985065131221127),(1612,25300754487),(1613,62128916865041),(1614,69218124444911820720062600),(1615,1139548706112372898),(1616,633893309312758013987673882783),(1617,626465669077045732339084501152),(1618,307041168638461097597651427356),(1619,1720442135448633391),(1620,11363685274753373192237),(1621,76473450434699699634307231),(1622,10773348932546904498180),(1623,762659319474213650280250384388),(1624,7121294490099581730973),(1625,74357793383910846921818278),(1626,114362497957957),(1627,269902967459890680502558244892),(1628,6510272541),(1629,1139536614974136489),(1630,9076883578784056729766),(1631,1878034033519403013),(1632,74961702855362755492569208),(1633,47833118334998),(1634,5839003703),(1635,614081130122143145027645145104),(1636,9335119980315284979874),(1637,1108012517094113391),(1638,72544072599561685747949700),(1639,54709391070850859275919388),(1640,1013431426018943123),(1641,9334903780586948034588),(1642,105565196574772),(1643,1720442132025958439),(1644,9150657026134043983974),(1645,1441214007528112175),(1646,5838979127),(1647,63473111525080226932717212668506071084),(1648,2292187139941215088357867306467372),(1649,309517049787010571166598676524),(1650,1531279405287620645),(1651,1585329197751697425),(1652,1153054011597365424),(1653,27986206802),(1654,101166882300067),(1655,16710893622),(1656,1032472218935060809799423901702),(1657,1441214007528112145),(1658,62871780364728738858016904),(1659,762659319474267695125717385220),(1660,837766848812695697),(1661,828759099802157201),(1662,479136350120297423144406481854923868160053),(1663,14094433995630073299041),(1664,136905304703072),(1665,633883637721715633571864240285),(1666,11275001896),(1667,633883637721679606424112726175),(1670,1121523315975774305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ee06b81891459 0x13ba2d6c38b1865 0x1cae2ea84e918e6 0x1d0e1c7817d09dd) (w 0x2182027c04f0a11 0x6ec1248bc90e02 0xe5a0ddc5d506d2 0x239c244848118ae)) (q (w 0x248422c88c50082 0x1d2c3aa89191196 0x1c0621d85e50e9a 0x2d0c1c58bd51609) (w 0x239e27584e90bee 0x2abc3cb8571134d 0xc543c587890a3a 0x23ce4a08a108f13))) (q (q (w 0x20044b1c51d1105 0x16742cb84350a8e 0x27662ea8bb6934f 0x57c3e2851d0fbe) (w 0x29ac5404a9182b2 0x19741e384ee94d7 0x239a1e3c7570702 0x175451884750b82)) (q (w 0x23cc44248e78a8e 0xc545a1879916fa 0x227c2a388e70606 0x1f8c402850b0a3e) (w 0x222c28c88829503 0x206c28e87f49533 0x208c28f87f4960b 0x25440ec81bc8feb)))) (q (q (q (w 0x13640a981771976 0x10ec549874c96db 0x227a5bec5e5091a 0x2f7a5d5c8050a3e) (w 0x28944624bad871e 0x2ede2b88a50944b 0x23cc45288871686 0x1f9e3f388070a3e)) (q (w 0x200a479c5c10e55 0x2f563e2880b11ce 0x30225efccb30a11 0xa0415c4c3d8cfa) (w 0x20f2639c19f0573 0x34260178c8d9732 0x20f2685c05f1539 0x175444c4d0f81a2))) (q (q (w 0x344e28a88b09a23 0x243a236c46d1119 0xa2468acbb904e2 0x1640d7865d1232) (w 0x2a74387870900ba 0x345e28e843b118a 0x1f3441d88e71065 0x120461f861c9a33)) (q (w 0x113c2d28459070a 0x33c446588e9121e 0x26843a6874b1232 0xe1621d899f0bca) (w 0x24361b983711219 0x147c0cf8a910fd5 0x30fe0688d189523 0x231268dc0d11449))))) (q (q (q (q (w 0x17943a588cb187e 0x1e2261fc51f0a3a 0xc0c3ce87991686 0x15c44d34789862a) (w 0x17545e449a79686 0x5fc4d388971a3b 0x114448783810032 0x3145f386bd1326)) (q (w 0x345c54087e7019e 0x147c28e819f0876 0x24345be820b1522 0x269c41147e78a2e) (w 0x67c5be87e7103a 0x1e2454885170a3e 0xc4c181830f155e 0x145c5488c3f05ae))) (q (q (w 0x34623c4c19f0a3e 0x3444cf87010a1e 0x232c47488c51616 0x2042380c5e50e96) (w 0x17943a588cb15a6 0x269e2a68c7e8fcf 0x1e245ea84090fed 0x10d44d888fa9503)) (q (w 0x322441887ab06d2 0x102454b80cb04c6 0x10245cc8d188813 0x2e6441d44099502) (w 0x1c045d984091363 0x232c56987f68813 0x3192380c5e50e96 0x2ae44624a8188fe)))) (q (q (q (w 0x1dbc3818975197a 0x17e447d8621068a 0xc642dc85c10bd6 0x10ec5ad847f12e2) (w 0x98c1578365063e 0x143c66e8d188633 0x98c1b2831f0632 0x20ea18cc701055e)) (q (w 0x269a18cc3191a36 0x25c430b839b0bee 0x15423f8381115e 0x24645f689bf08a2) (w 0x231438787090cfa 0x1fdc21d845701a2 0x10245ea850f100a 0x32c64447018f12))) (q (q (w 0x269e54b88af81a2 0x102418c870112b2 0x20441d47018f12 0x5243de87810f3a) (w 0xabc6098ca10296 0x1c04452880b1116 0x2063c484090632 0x1543e680d11539)) (q (w 0x1f143f58263037e 0x1e24040815902b6 0x31400c8b188103 0x231439583df019e) (w 0x24644658381089e 0x13643a6874b1342 0x1fec4018bab0bca 0x19f45fb414b8876)))))) (q (q (q (q (q (w 0x17944d087571632 0x2a5c18cc0cf018a 0x243421d8b5b0912 0x23ec0dd44098a32) (w 0x32c45787ab1406 0x23a422788c508fe 0x1d343a589191196 0x13642ea85e51976)) (q (w 0x346c21d88b90eb2 0x144c2be814b0812 0x2db43ac414b8a32 0x1fdc0ddc2af1172) (w 0x1f3468d857d0296 0x2063c480811a36 0x52e4ad8cad0c35 0x2ebc40f44098d26))) (q (q (w 0xbc0408d088e03 0x138c07787568103 0x3be3f389a10bca 0x26842f284d9078d) (w 0x1d346758afa878f 0x10ec4d085e50702 0x22e23c4cd1b1066 0x20cc2ea8811078e)) (q (w 0xb5c07787891a36 0x2066848081061e 0x1464077cd1b1605 0x13dc1c28830878f) (w 0x31467885a50c3a 0x231422c8b0b019e 0x232c3a6899f0876 0x20442f2874b11d2)))) (q (q (q (w 0x34242ff83c71a36 0x3ba1c2c0810c62 0x144c44840ef8a3e 0x2d140dd43c7912e) (w 0x3bc68d87f7055e 0x34242ff83850bae 0xe1418780810c5e 0x3be23f89ac8103)) (q (w 0x20a20ddc4751685 0x20401788531a36 0x2174271828a805f 0x20638787090cba) (w 0x27da1c2c0bf0271 0x109402647898716 0x1f9e15b8b6a809b 0x18522f8c5f108b1))) (q (q (w 0xd1c3f3481f98e2 0x26b6646802f0fcf 0x1a524fbc54f03c9 0x11645858bb918ae) (w 0x232c47489931242 0xa2c54b86b50d7a 0x1162501c43b02ce 0x252a470c38111c2)) (q (w 0x23a42f8494b84a6 0xa2432986b51196 0x34c136843b074e 0x11b21d3c32b0ed6) (w 0x11b64d686270c5a 0x32322f8c56f1741 0x8842cb476b8b9e 0x11b63b5846c935b))))) (q (q (q (q (w 0x11ac44185111109 0x24b41368b568ed7 0x10ec40f492d82ce 0x17a240fc6270b9e) (w 0x207c2dc82b7856e 0x189c2e7802f068e 0x185423f892c903f 0x3132496c6270b9e)) (q (w 0x9b41958545122e 0x24b4448883318d6 0x207c15b85b90c2a 0x11b401783470876) (w 0x207215bc6270b9e 0xadc40fc81b0a22 0x8ac4d642b788da 0x24b616b8a02922f))) (q (q (w 0x31463b867711fd 0x224c42f80ab019e 0x10ec65c892d1122 0xadc236876b05ae) (w 0x226215bc46d103e 0xade23682b70b1e 0x13ac1d881f70b3d 0x7fc27543b198a2)) (q (w 0x16e42dd8a3118a2 0x11b631385470baa 0x28a22c7ca811481 0xcbc1a543b18762) (w 0x28c416b8725046a 0x216c44383b10b82 0x1754313854708d6 0x19742c78895189e)))) (q (q (q (w 0x113c38286e10cfa 0xbc520847f0876 0x2a0440c434b856e 0xadc520834b08d6) (w 0x17dc24f8618856f 0x163e0c284968697 0x22da15bc2b71919 0x10ec4928287153e)) (q (w 0xe1c04089e68ed7 0x309c3b585a5029e 0x53e15b8d048103 0x188430e8325140d) (w 0x319428d888a856f 0x207e5ad88828ed7 0x22423b5c43b0ed6 0x221245bc8970a2a))) (q (q (w 0x109c04e48ff8a2a 0x53c23f876a924b 0x207e21d881e8ed7 0x243a496cb991649) (w 0x1db433e891915be 0x17ac67f49ad8ee6 0xb5c64749e78b82 0x3144d689e70c2a)) (q (w 0x220c12180ab019e 0x10ec496885f112e 0x40c01785cf029e 0x230c45b40ab8ed6) (w 0x207a055c14f0156 0x24b44418797091a 0x2ae23580ab029e 0x1f9a3b5c4170989))))))) (q (q (q (q (q (q (w 0x20123f3c02f0b9e 0x200c3f3881f8a1a 0x2ae0a780ab1016 0x259c3f3c4190989) (w 0x26c428d8832912f 0x197436748b79732 0x24b63278c809187 0x229a45bc14f116d)) (q (w 0x13144a387211186 0x193c5c089610ac6 0x10ec6138b5b109e 0x213e54b80c5019e) (w 0xd441a9832519f9 0x1c1448c86e10e2e 0x10ec427838708a2 0xee427183a6909f))) (q (q (w 0x330c26a816d01ae 0x1fec403802f0fee 0x18a445b88011006 0x82c4b340ab8156) (w 0x1b6a06bc1e507f2 0x323c1a9837110ba 0xe9e2fc8cc882db 0x5b21dcc6771811)) (q (w 0x10ec33c80cf018a 0x279c15b889e82db 0xb5c17286150bd6 0x116215bc8670b9e) (w 0x1c2438b8b3b18ae 0x5b463b82350476 0x229443389ad056e 0x2d6c244847f184e)))) (q (q (q (w 0x2a5c06280cf0876 0x1a9445342b7805e 0x279c30e86210d7e 0x18542f589ad1616) (w 0x90c0b682d705ca 0x11fc24480cf018a 0x2d6c54b82b7184e 0x243401785cf0876)) (q (w 0x35c63f42b789b6 0x185c2fb85f90aaa 0xb5c17282d90c2a 0x218a06bc7c5100e) (w 0x1c5c1a784c5064a 0x31dc11c823f0db6 0x31430880d702da 0x309c23f8489019e))) (q (q (w 0x136c21d8b5b152e 0x202c403890d005e 0x227206bc5cf056e 0x1b84121835115be) (w 0x216c38282b78cfa 0x23cc30a44d5910e 0x243c23f83810032 0x10ec26a844f08a2)) (q (w 0x216c16b84db005e 0x33c02c8a9c8cf3 0x173c23586788d7f 0x31454b46798d7e) (w 0xbc172867910c7 0xbc12184db02da 0x53c05580d71a02 0x2ac0a780d709be))))) (q (q (q (q (w 0x188c5ca889e81af 0x33c4361876d189a 0xcac66184fb01a6 0xbc21d883b04da) (w 0xe5a069c90d09b6 0x116426284170a2a 0x2c2c15b870f0e42 0x122406282e5135a)) (q (w 0x1afc6138a9702da 0x90c486843b16b6 0x1c6c205858a856f 0x309c5ad873112c2) (w 0xcbc32686ad09fa 0xb9448685ff0876 0x2dda205c02f05b2 0xadc06943438686))) (q (q (w 0x1142069c02f09b6 0x19d437e80e9127a 0x287215bca970876 0x23a45b389a505ca) (w 0xd24670840a89f7 0xcbc192890d05ca 0x1ab44324349805e 0x5b463b823f0e2e)) (q (w 0x13ec192832f0692 0x122406780c5056e 0x10ec5ad8c27152e 0x202c15bc90d005e) (w 0x34e26d80d3100e 0x243c1c080190e55 0xbc21d84d508a2 0x200435f885b09b6)))) (q (q (q (w 0xd2426c88fe8693 0x218c017880105ca 0xbc12184db02da 0x18a4069888b1002) (w 0x2ae0a780ab01ae 0x3352069c9ff08b5 0x2ae055802f068e 0xc2430a83a70c2d)) (q (w 0x53e11c8c8081af 0x129c217807507ed 0xa120b6c5530716 0x11ec224428582c6) (w 0x18b43f440b38166 0xe9e15888f88693 0x1d0a205c15f18f1 0x18b461844498bb2))) (q (q (w 0x13561ba87fc88f7 0x2c6227dc441182d 0x17845a644fd86e2 0x19e61b986ee8b17) (w 0x3272377c37315d5 0xabc6514743855e 0x1ff60ae8a708fd3 0x1b9a06bc5d501ad)) (q (w 0xdcc1cb437186e2 0xe5e157896c86e7 0x31f2373c5d90e89 0xabc4e94745827a) (w 0x21960078c9690c7 0xec21f9c13d07e5 0x2c2c0d943b18ba2 0x227626a8c008367)))))) (q (q (q (q (q (w 0x227e2eb831b12d1 0x1bba205c5d50815 0xc3c3f446ef8076 0xe5e09e83968fd3) (w 0x219245bc0cb1225 0x17745ba4865827a 0x13141fd86789187 0x25d44908adf1436)) (q (w 0x1dcc3b787710cfa 0x2d6c5a98b5e91e7 0x326c35348f98876 0x1e3c313883b0686) (w 0x20cc5ad848d16be 0x31447989e711f2 0x1afc54b87ab017e 0x13d423588311872))) (q (q (w 0xbc1a3843b08ae 0x189c638895c8687 0x145441d46a78636 0x1444419843b0d4e) (w 0x1a9c48d878e8d4f 0xd0e1a188350876 0x1a9e2a3828f1461 0xba1a1c34319dd)) (q (w 0x2ac1a186bf998a 0xbc66287f68157 0x16940d640ab8156 0x197447480e90c3a) (w 0x131439087150cfa 0x91411f85890b0a 0x33c06282b7109e 0x27da0d6c02f152e)))) (q (q (q (w 0xc2430a86170bf2 0xd0e2fb8c92856f 0x2022c2c615130a 0x33c21d8b5b0912) (w 0x18441a14081952e 0xb5c0408833095a 0xadc1268bd30b0a 0x20ec31386f5106a)) (q (w 0x2d6c3c7847f035a 0x20ac2e7843b1972 0x33bc01788370f9a 0x12f467740819022) (w 0x1afc04080aa835b 0x16e45af8b5a8103 0xacc21d862716ea 0x33322c2c83b0687))) (q (q (w 0xa74388806512de 0x1e3a308c31b113e 0xd0c15986111972 0x1a466786e68687) (w 0x20cc246896f00ca 0xd0c41a850d16b6 0xbc159843b0b0a 0x2ac04081ad1062)) (q (w 0x3302017cc8d0d7e 0x170430c4081895e 0x19d21a1c47f0157 0x59414445858cbe) (w 0x134110819a8c23 0x14005865f8cfe 0xe840cc89b48d7f 0x1bd602a83b68333))))) (q (q (q (q (w 0x1bfe20f86ff19e5 0x303a427c08f1249 0x1342069c0d501a6 0x15944a348f3827e) (w 0x15a439f870691f3 0x331441e473f8656 0x246e1958622921f 0x142c401850f1009)) (q (w 0x144c28b880a8a17 0x1fdc28f883a924b 0x10ec47089a0927b 0x232c3ab867d0bc6) (w 0x238601785e50e96 0x11f24b6cd1b1279 0x143c40e40fd81fa 0x2514442447d9036))) (q (q (w 0x251619582ce9037 0x1a5227bc4f708b1 0x2c2c26286ef07f6 0x23a449080e908b2) (w 0x122433e89191196 0x1d343a58755018a 0x268454b8b5b0eae 0xfee486843b0bca)) (q (w 0x175c4f68ad503c9 0x1f7c28787e28d2b 0xf1e3b083c68ddf 0x1d862e085b30c29) (w 0x1d6218cc3191189 0xbc470890d9a36 0x1e5c28c879c91c3 0x1ed428c87bc930b)))) (q (q (q (w 0x1fac28c87de935b 0x208c289881c9363 0x238426d8318903b 0xf7c3a588cb133e) (w 0x17943a68919089e 0xbe01789a10876 0x6c218ccc6312bd 0x1af44bf867b0db6)) (q (w 0x59c0dc41b18516 0x208e16885088373 0x136431385470761 0x238645d80e28763) (w 0xda24e9c62b16d5 0xade18a82b704a2 0x2142200c4010cf1 0x53c1a846798a3e))) (q (q (w 0x4da0a7c8a7069e 0x28a4f3c4b3011e 0x10160478137080a 0x6f401282030305) (w 0x88e11181e4804b 0x229a4e9c2b513a5 0x7fc0f249f7847e 0x280e28c884893ff)) (q (w 0xbae16d82eb0d55 0x27de1a789f706a5 0x286e16f82f10d55 0x53c4fb81c71901) (w 0x157c6218ad0829f 0x3444748b8b0bca 0x71e06888cd0a62 0x31143374531973a)))))))) (q (q (q (q (q (q (q (w 0x64434e869b0886 0x742c181ef057e 0xaa45f6861b042a 0x19f432e88cb1876) (w 0x17943ab874b0d92 0x344415826d12a6 0x2f8c2c7892e8b07 0xf4646588e907a2)) (q (w 0xb9414581e906a5 0xf4606883d08b1f 0x26ca497cc850269 0x1b1c36489d50ee6) (w 0xc9459649b3979e 0x19124fbc353069e 0x109c209464581a2 0x116a50ec08f0736))) (q (q (w 0x4ec6434a718882 0x2a46221845a9503 0x2a5e19b818713f5 0x27233cc6790ff1) (w 0x14dc4f74a9d810e 0x2ae62ea8b6e93df 0x224a37dc9270df5 0x11e409b49278a1e)) (q (w 0x10160468405025e 0x11e613182af06c9 0x2b4615781710529 0x11e447b88fb0b8a) (w 0x23de1878263055e 0x12b23e5c2b50f95 0x2f6c0f24ad58bee 0x17042fc8cbb1906)))) (q (q (q (w 0x2f6c5574aeb8a8e 0x17041474afb84c6 0x12b43f8895d1482 0xbac616428f8a8e) (w 0x124624884c68fe3 0xc9c520c23506a1 0x16c32947f18fe2 0x2c6604780269607)) (q (w 0x2902434c30f10d1 0x94c0f24a41865e 0x26464c88cd2964b 0xd4c1a7823f0641) (w 0x106e20d8490847f 0x116422d804106e5 0x1fe4317880a8083 0x124619d862286e7))) (q (q (w 0x8fc175832719b5 0x18bc5e0423f8d4a 0xc9e2138cf485d7 0x1eba47bc62f11ed) (w 0x25143a54917922e 0x143c42449458bca 0x144c3ce4b3b9096 0x144c4254b4d8f32)) (q (w 0x280c4284b5390a2 0x2d5e2218bf49407 0x5520e3c32b038d 0x1d2a0aac5c70b7a) (w 0x18bc42945bd9222 0x3444d949118c4e 0x91c32686b09367 0x77c5c98a4e96bf))))) (q (q (q (q (w 0xcac3fb41df81a2 0x2d9e2328878949f 0x2ec2559c56f1565 0x23a45854b6d8c72) (w 0x21e25bec5e50e96 0x2df44544b8b88d2 0x276c2274b7d9716 0x2e5629c8bf29727)) (q (w 0x2e761778493075d 0x231a0c3c1871071 0xf842a148398a6e 0x2ebe2d88c8a9743) (w 0x141428180510335 0x16e42df8a269763 0xbfe17f8b429767 0x2a9e4f98a09154e))) (q (q (w 0x27aa4d4cb9b1351 0x21f25cdc5af0b76 0x17542ac4bc18a32 0x304063865297ab) (w 0x9c463b4bdb877e 0x147c43e4be38b56 0xc4e189861697cf 0xbc40b4bf58a9e)) (q (w 0x300601787d697ef 0x21fa607c46b10fd 0x304e3ff88750a3a 0x1c4a613c02f1661) (w 0x30c62f08c2d8a26 0x115261fc5630c45 0x1c8433e80e9003e 0x1162621c7171232)))) (q (q (q (w 0x2bf222cc46f092e 0x1ccc07180e9006e 0x31363208616892f 0xb562fc830305a9) (w 0x31462f0839b1565 0x1352142c2f30509 0x11542278037003e 0x108262bc0e301d2)) (q (w 0x83a635c2370472 0xbc41748fd91fa 0x31de1738c1a98e3 0x5842d2883909d9) (w 0x20e6174828b050e 0xf9e1e083e71849 0x1ffa63cc499137d 0x57c2844c7d8056))) (q (q (w 0x17841ce8c8582b6 0xc3405d4c878fae 0x322e1318cec9913 0x1aa2646cc870fc5) (w 0x151c55c46a98a2a 0x17542a384f09573 0x113a647c15f02b2 0x14343574c97887e)) (q (w 0x57c0ac8840993b 0x5640ea84eb0ab6 0xccc58d41d582be 0x21062e881d48ab7) (w 0x21b401785131919 0x323600780130012 0x2bd62f28af50e99 0x328622a838109d9)))))) (q (q (q (q (q (w 0x14dc0ac874d1232 0x21b43ef848b15ea 0x1fcc00780130012 0x2443685e5191a) (w 0x2bd23efc00f0026 0x14643ef4c8d8916 0x3c004801310da 0x328e23486f88fbf)) (q (w 0x3c0048013005e 0x208c08548419082 0x1abc28687e30bba 0x4c2be87df1082) (w 0x57c0ad800f0012 0x2a7c5c147df83b6 0x1f7c23587da9047 0x7560ea89b08fb7))) (q (q (w 0x56c2898a530fc5 0x243ed886d02be 0x32123efc00f0026 0x7543f185af1966) (w 0x57c0ad857d0a26 0x243ed886d03b6 0x57e017800f0026 0x3c0af87df0df1)) (q (w 0x21b20afc0130012 0x7562ef85e1185a 0x1c4a2efc9eb1639 0xdec1bf85130a12) (w 0x179443647db82be 0x140461447df88d2 0x118a258c4b10c46 0x3243d284b11862)))) (q (q (q (w 0x24841a88ba5017e 0x1d2c3aa86e111d2 0xf3c19587df0eae 0xdf41e183c906f6) (w 0x1c44234886d02be 0x140c115857886fb 0xdfc2be84b18a12 0x7540af83c906f6)) (q (w 0x32723d2cc2d0a03 0xf3c3d287270ba2 0x1c4c0af83c30792 0x18ac4f547df8a02) (w 0xdfc2be8c9d0f96 0x7541be8add06f2 0x1c9c3ef85010e26 0xf0c1e783c90f4a))) (q (q (w 0x140438986a902be 0x15f428c85de83ab 0xdf42ec8b1c86fb 0x17444f545018a32) (w 0x1c4413687e08bbf 0x2e6c43687db030a 0xdfc2be8b1d0bbe 0x7546138b3106f2)) (q (w 0x57c1e483c3079e 0x21b42ed837c8d53 0x754613837906fe 0x57c1e483c3079e) (w 0x30a42458bd086fb 0x136c29c837d08d6 0x2cc421d82810d52 0xf3c0ea8c270de2))))) (q (q (q (q (w 0xdf60af83c90786 0x143438985dd0961 0x15f461385df0d5e 0x7541bd837906fe) (w 0x57c1e183c9079e 0x21b401785008bb7 0x2cc41bc837f0bb6 0xf0c1e483cf03aa)) (q (w 0x7561be801702be 0x11ba1bec5dd16a9 0x18c54e45018ac6 0x10ec411861a8bb7) (w 0x1aa617a89a88bbf 0x175c2e2860d052d 0x7dc10187e48c1b 0x62c1d641f783a6))) (q (q (w 0xdac0ff88fa8d5f 0x7fe0a08a0504c2 0x1c4651b8cb11a05 0xd8a027c04f16a9) (w 0xbd414547a591f6 0x139e2d084e68f97 0x1144227838101dd 0x16862e88bc881df)) (q (w 0x1d3432e88d31071 0xf8c27e47db8eae 0x42422a897b00b2 0x264c0718adf01d2) (w 0x344202cc67b0d16 0x24643e1468b8b9e 0x1f8649a84c68fbf 0x33a21edc48b07b6)))) (q (q (q (w 0xe6400547e38aa2 0x27e40ec4399873e 0x178465d891f002e 0x175426c8bad074a) (w 0x7663a487f5103a 0xe7e5638589128d 0x232c1e68a2108bd 0x158c67143a581a2)) (q (w 0x117e11681e4879b 0x1626413846917ed 0xd3a2acc3c10ab1 0x81422f474983d6) (w 0x117e166859f0b3a 0xda23fac48b18c9 0x2cc169481d938a 0x9ce13981869047))) (q (q (w 0x84406681890b09 0xcdc17c41898b56 0x10ec45b42f98666 0x1fd440b45858916) (w 0x20e6412858908d2 0x2714188857107d1 0x14d629a88c08623 0x4f450482511389)) (q (w 0x34429a4841946e 0x209441c8b34916f 0x247e2e88b6a9073 0x140c28280510c85) (w 0x3e605980f880a3 0x6ea321c42d119d 0x2f5a0ddc251155e 0x10543f042518a92))))))) (q (q (q (q (q (q (w 0x248a3f0c81908fe 0x13343f049a99282 0xbe619582f88fc3 0xe223f0c7e11071) (w 0x3245df49b18dd2 0x259441249eb8672 0x239a4b2c5ff0b12 0x20624fcc62f155e)) (q (w 0x1d5449084651542 0x1f3c184878d0bca 0x11f41ce8b050bc2 0x16244128bf703b2) (w 0x18523c6c7c90bfe 0xeda504c6190b1a 0x31d4504806907d6 0x5542f88b11002e))) (q (q (w 0x16d42e38447088a 0x178458281d90b86 0x20945fb847d073a 0x209200bc5ff0b12) (w 0x5562ff85890b0e 0x111e0c28a7d1021 0x282428345b58a12 0x16d42d984470b82)) (q (w 0x17840ec815508fe 0x17943a5878d073a 0x1624412847d17ee 0x119440c41558bfe) (w 0x118a0aacbf702aa 0x2b643d484b50ec6 0x1534408855f18ea 0x2abc17580170b3a)))) (q (q (q (w 0x1342f087cf0f92 0x23a43ab867d0c5e 0x204c13185e50e96 0xe740ec8b0502aa) (w 0x1624412847d17ee 0x1d5449087d50bfe 0x2fdc23288190bca 0x5e2ff8589104a)) (q (w 0x2f4c3f08ad518e9 0x6ec4fc86430b3e 0x5c2a387c90c5e 0x16244128bf703b2) (w 0x10544b241558bfe 0x5c0ec847b1032 0x17fc2c4882517ee 0x111e198862285d7))) (q (q (w 0x1d2c474891b1021 0xbac2cc855f0bca 0x2fdc0ec80170a8e 0x204c2ff8589104a) (w 0x24e4408401782aa 0x8cc2ff8589104a 0x5e0aa8813002e 0x14220aac62f0375)) (q (w 0x17841ce84d90456 0xfda0ddc5770af2 0x2ef20ecc38d00ee 0x3ec05a42eb886e) (w 0x259c176833c816b 0x1884237821d0be6 0x3ee35286d50bda 0x93c43889c514b9))))) (q (q (q (q (w 0xe364ed8a10849f 0x1c5c48c87210cba 0x15de116857888fb 0x162635a88e908dd) (w 0x88e16681f90445 0x16ce074801d12a5 0x2fea2dac42f0bb5 0x170e09d8871067e)) (q (w 0x176e06080c71485 0x5640af8ab90fd5 0x17645b445f18fe6 0x1b560ea86f68c87) (w 0x1b5237bc15f0fd5 0x1ffa3c6c0b70172 0x10ec35447a9805e 0x1f26017887e8d53))) (q (q (w 0x32da2dec5ed0b79 0xe6c37247cf857e 0x197c47386bf0cfe 0xc3c31887228cbf) (w 0x155c18946bf828a 0xa5c13d81d48627 0x155e14985d902fa 0xaa20afc15f0815)) (q (w 0x11ba205c2a7192a 0x4d210ec8c1043a 0x323c37b46e581ee 0x1f564928baa8e47) (w 0x1bda3f0c5cf13a5 0x9f405a47eb9916 0x1e262ea8788816b 0x279a409c30b15a1)))) (q (q (q (w 0xad44cb49258286 0xb5619f82d49273 0x2baa473c62f11cd 0x1744147496582be) (w 0x5660ac81fe851f 0x1f3a0ffc22308bd 0x18e455342238a4e 0xf9e1f683e688bf)) (q (w 0x1a9a127c147049d 0x18bc57d46a78baa 0xade31782b68f9f 0x73e61081cf18d5) (w 0x1ed207dcb0b01f5 0x26824cbc7b70a1e 0x1b54032803d196a 0x65c0b785070492))) (q (q (w 0x1943a183c70742 0x274e15786f70daa 0xc7c4c2814906c5 0x1b2448c82ab1246) (w 0xbc3ad87570e9a 0xa4c0da85e501a2 0x1bdc0c281950ed2 0x276e15783c70eb2)) (q (w 0x248c4c283971359 0x179451d874d1232 0xbc373875b0eb2 0x274c00682af0dee) (w 0x1d6c4d489848dcf 0x144c451475b805e 0x19dc48c89231576 0x65445c8b4d17da)))))) (q (q (q (q (q (w 0x25440f28055037a 0x5dc0a987431026 0x1b9c05b875b0bb2 0x10ec01789d304f6) (w 0x276a373c2af0dee 0x7043a1875b0f1a 0x1b9c002817500d2 0x20da373c6f7055e)) (q (w 0x14ae296852b0e02 0xf7c3a588cb0081 0x14ac4d08919089e 0x14b621d85e50e9a) (w 0x20ec3a588e90a01 0xbc41f84850a5a 0x17943a68919089e 0x326445c84f50876))) (q (q (w 0x20fa296c6e70bca 0x121a373c02f1932 0x6942c1448781a2 0xaa4243897f12b6) (w 0x696068826d17fa 0x1f6a243c52d12d9 0x24f2296c5e518c6 0x1f542f2874b038e)) (q (w 0x179233cc4870cf2 0x69441447018dce 0x121c38084f50a5a 0x6942968b52834b) (w 0x28920d2c4870e02 0x26842718be3019e 0x280c174828b050e 0x1d5c32e899f034a)))) (q (q (q (w 0x121c38085e50e9a 0x34418c88b8834b 0x344408890d0cf2 0x29420d2c1a5144a) (w 0x94218cc55f04ce 0xdc44d042518716 0x2c2c02044878002 0x10ec242844e8a5b)) (q (w 0x19e62f2874d1232 0x166428282211761 0x127425788f28b33 0x23a427b846e8e03) (w 0x7c27e44f79196 0x3a406280cf07be 0x10ec071844f08a2 0x1d5c3a6867d1232))) (q (q (w 0x30723a1c4db0bca 0x1d0c3a588cb15a6 0xe0437a475b8bca 0x226c28e880e8deb) (w 0xda447d84ba8fb7 0xf140a4831116da 0xc462cf83f10aa2 0x1d3448c89230dcd)) (q (w 0x2dfc41f43c58bca 0xfc661b831f0a62 0x1574188846f0f41 0x1d0c017845707e2) (w 0x1d6c02684350b3e 0x157c60a83c515ae 0x69431c826314a2 0x17943a588e91196))))) (q (q (q (q (w 0x11643f94311897a 0x10ec017831102b6 0x1d2c47488cb0eb6 0x78c296415b8bca) (w 0x1f6c33c85ed1156 0x1d0c21d802f02b6 0x232c3a6875b09ea 0x56e2f2874b11d2)) (q (w 0x272446382dd04ed 0xa2c16342778bda 0x18042a181ed03e2 0x1cc4359848704ee) (w 0x31a435186a502ae 0x1b8442488931a36 0x2a4c46987570cba 0x232c45585ed03c6))) (q (q (w 0x1d3433c874b11d2 0x14b213bc43b0bca 0x10ec33c88ab0a7e 0x232c3a6875b09ea) (w 0xb1e2f2874b11d2 0x17943a581c7107d 0xbc1638855005e 0x9da163c15b0eb6)) (q (w 0x56c163889b10be 0x1d0c0d2857d005e 0x1b520d2c75b09ea 0x318435942778016) (w 0x122c4dd42c7988a 0xf1631a8b508623 0x1e603c855107ed 0xfc642981a51089)))) (q (q (q (w 0x13ba1fbc2f5050d 0xafc1534459871e 0x1d42da42c18582 0x27140398118890f) (w 0x279225dc34111f6 0x1662296c32b1672 0x178428181770752 0x17645eb8b6f09b2)) (q (w 0x140e068845a8753 0x21da02ec05d01c9 0x15462328543805e 0x33ea2aec3fd08dd) (w 0x2984143459984c2 0x255a2dac26d054e 0x2e6441f4601848a 0x179461e87568d47))) (q (q (w 0x1cc63908b3e8dcf 0x2c923a1c5e31071 0x10f45ad425f84be 0x2fe416e82ed140e) (w 0x113216ec5ed11aa 0x2c42e6444d8916 0x157c5fc40b18166 0x173611186068167)) (q (w 0x6ca3adc5ed141a 0x2afc53645418a82 0x1fce197864c8fb7 0x1862408c5d516c9) (w 0x10dc53748138b6e 0x1f74412483984ce 0x206400b88270e86 0x20660c28a54802f))))))))) (q (q (q (q (q (q (q (q (w 0x5c0d28465102d 0x67200bc743104a 0x10c44674743808e 0xbc41fe8bf08863) (w 0x23a430d88c90c3a 0xf5c3ab874b0cba 0x11542d1843d0bca 0x248425f89931422)) (q (w 0xd843b443d7891a 0xd9c17f836a86c3 0x7845a142ff8c6a 0x98c18785d702aa) (w 0x98c43183e883c3 0x7ac299430b8616 0x268c57383d9098a 0x24843e3844715fe))) (q (q (w 0x1d2c3aa86e111d2 0xfa619889430eae 0xaa0aac15508f5 0x14ba299c30f1462) (w 0x1f3c598849b0bee 0xc0c5a185470862 0x2edc43b44318fae 0x2abc21888750a1e)) (q (w 0x10c63eb83031686 0x1f5c21881551825 0x1f5c0aa44318bc6 0x1c2a0aac5e31826) (w 0x1f5c30b854f11f6 0x10c41318369105e 0x15bc43b452f82aa 0x28c22b7c50f0b3a)))) (q (q (q (w 0x10a42b7887512ca 0x14bc24d84a1184e 0x5560aa843104c6 0x10c62f187e91825) (w 0x2cc20a9c153002d 0x5a297c49b0942 0xf7c52c456f861e 0x1f1e24c82a08e17)) (q (w 0x190a3e7c0c3031d 0x24fc30d481789b2 0x23245bc8bf0904b 0x217e09d8486904f) (w 0x21c412d88fb0dc9 0x9ce13a827290c7 0x2562020c8ab0081 0x1894400855f0616))) (q (q (w 0x27543648771150e 0x3542f688c50e1e 0x21cc44287b3111e 0xc2e351888081ab) (w 0xdb206ac0d5142a 0x3520f0c30f03c2 0x23ec18f85d316d6 0x18d40f089f305fe)) (q (w 0x161441740d58562 0x23ec06a88310f56 0x78418589f305fe 0x11ac23482b10c6a) (w 0x2d14644815c81ab 0xac406a80130012 0x122c5c640d58ba6 0x78601786a302bb))))) (q (q (q (q (w 0x11ac234888b10fa 0x5c06a82ff9076 0x161606885b481ab 0x21f22dac48b089d) (w 0x89c4ff489388d2 0x7fc1da87af1272 0x1fac1b5836d059a 0x1fae31a82b504c6)) (q (w 0x233e3d88a77105d 0xc2a46ac5ed11d5 0x14dc46788d5005e 0x79447d822d0b2e) (w 0xb3616b82cd063e 0x165c2af831f158d 0x7fc20a82cd040a 0x11a431a836b06da))) (q (q (w 0x253c61c87aa83ff 0xc7c19f88cf0c8a 0xc0c3ec830a840b 0x2d0c102836705ae) (w 0x7fe234863503fe 0x1b2432e85850f99 0xbc35187c30e0a 0x18d423481ff0fae)) (q (w 0x10dc603859c83ff 0x1fdc60487791612 0x1bf433e88e902ba 0x1152102c7c30e0a) (w 0x233448c8a691742 0x24c439a82a90d86 0x62c3078a650d5a 0x17b451184d910ee)))) (q (q (q (w 0x58461181650ba2 0x256c61a828505c2 0x1ffc43c848b0c36 0x2caa166c26d0fd6) (w 0x1df42d18267086e 0x264c3b38c09089e 0xb3435e865d0cf6 0x122c10287ff105e)) (q (w 0x81641587eb0c6a 0x30243d886690ef9 0x1af4466867b1752 0x239c611895b0d6a) (w 0x1df2166c02f0fae 0x2fc3d88055080a 0x38c53b80e91812 0x2abc14386bd0cf6))) (q (q (w 0xb3416b835d06aa 0xbc3d4826d0fae 0x12f4102830b18e2 0x35417f81ff0fd6) (w 0x16dc2d8821a81ab 0x35623480d483ff 0x23ec1a0854b0fc9 0x354677420586ae)) (q (w 0xc0e5cc88728437 0x35410d846b08d2 0x86e113819c81ab 0x2aa2080c1011751) (w 0xd7c16642278b56 0x21d428888771186 0x11a40178c710f52 0x239c1af8b74859b)))))) (q (q (q (q (q (w 0xa04166815f08da 0x1ffc0ae87f6859b 0x5043bc43559002 0x2aa433e86451812) (w 0x122c3e1843b0e0a 0x2e64418435d82ba 0x1ec21aec46b06ba 0x10fc0c3813d1642)) (q (w 0x113c17081650f26 0x186c4ad83f7050a 0x19d44bf8919119a 0x61e13688790cee) (w 0x3243be81410f61 0x122c0c380e31812 0xd541ae882f10e6 0x20ac23584690616))) (q (q (w 0x31e20c3c0d5059a 0xbd46068873115e 0x29dc09e87b0850b 0x2b5a166c82f0f26) (w 0x33ba1aac15d14ee 0xa1416683550fea 0x24e2142c46908d6 0xd5600280650306)) (q (w 0x2994246806d1209 0x24c443c88730efa 0xa9415488db0666 0x1ad435e88cd0cf6) (w 0xb32036c26d0516 0x60c00c806d005e 0x16741da893902c2 0x1c0c11582d705d6)))) (q (q (q (w 0x6141aa819d0416 0x11ac14080250a9e 0x11a463887e104c6 0x245a012c2b50c6a) (w 0x98c2cf87e5076a 0x1b42a3802480db 0xa14185882b0fc2 0x61c15a846901aa)) (q (w 0x1fd44d340258c6a 0x27f20c1c4570616 0x60a0c3c9130b46 0x19da0c1c0d5005e) (w 0x17c604884314be 0x48c3d889070efa 0xac18585ed0916 0x21dc3eb818b0a66))) (q (q (w 0x20bc15885d316d6 0x18d45a885bb0b72 0x23dc5f9830a8247 0x8b42bd420b8fae) (w 0x53425482eb0796 0x153423c82970222 0x2fcc185830f074e 0x1ffc03685370416)) (q (w 0x2d4443985bf0246 0x2dac0c1846908d6 0x9400b82b10ba6 0xbfc012c0d50c6a) (w 0x634107821e80db 0x35619b89550ad2 0x11541c084e51495 0x1d340b085371232))))) (q (q (q (q (w 0x122c2f2895315ea 0x56c43e41119166 0x854648412388ca 0x53615482a70582) (w 0x24c43668c5505f5 0x28442288021029a 0x23220c1c1ef04da 0x60c62a83d710f6)) (q (w 0x22942ff895b0c36 0x1974364875510ce 0x23a43a689190eae 0xd1c08885e50e96) (w 0x22c4091888b1162 0xf84196411180da 0x84272832c8247 0x24644a98af508aa))) (q (q (w 0x21f20c1c5e50e9a 0x1b44588465034a 0xbc3ee88b28417 0x22c4105888b10fa) (w 0x2484550421f80da 0xa962f282858eaa 0x106400884870f01 0x2c0c5c042c187f2)) (q (w 0x219c45282c10842 0x13142448481006a 0x130c24588b3133a 0x1e3407180e90186) (w 0x1d5c33e86f7072e 0x31ec2f287551242 0x222c152879d068e 0x5c03688b10416)))) (q (q (q (w 0x4ba160c21f0222 0x26c089810d0976 0x1e0403180870b86 0x1bdc3c68c0901ba) (w 0x4425a8136821b 0x28c039842711f6 0x21c24385c30136 0xca04dc0dd00c6)) (q (w 0x1b541c7817d00ce 0xce4fa86f70136 0x4340198c090f01 0x31ec160880b0056) (w 0x1d5c33e82a50f3a 0x1b445883470bca 0x82c4458111002e 0x1ef2019c21f08ae))) (q (q (w 0x1b4458803313d6 0x1d5c33e86ea8067 0xcc41d409b8bca 0x4cc207812e8067) (w 0x44612e87e2821b 0x44e3ff86e70ef9 0x1e4a105c38117b1 0x7c4145421f834a)) (q (w 0x118a0f8c2f31392 0xbc43942c18732 0xbfe017887485d7 0xc3e33786d30679) (w 0x3451483ab16a9 0xb40bf80bd0406 0x20ba006c4d90bba 0x16436f402d88d2))))))) (q (q (q (q (q (q (w 0x11a4638432d931e 0x13642c9895e86ab 0x11bc3ef876c86bb 0x20fc234882f06bf) (w 0x33bc085855f06aa 0xb6460c410b89b2 0x290464089f686d7 0xe9e234830a86db)) (q (w 0x21121ebcc5f1165 0x1694463435f86be 0x1016235887287c3 0x2e5441f440f805e) (w 0x20c441d810b1066 0xa1a0d6c1ad06aa 0xbc3c943e187c2 0x11e6019885088db))) (q (q (w 0x1bea015c02b002d 0x121e13782d9064a 0x2632254c43b14cd 0x146c400453385ce) (w 0x164e4a6875e8b0b 0x23a43b288ab0a81 0x112c37e89931196 0x112e2f6848b0876)) (q (w 0x2fe406280cf0801 0x282c2258913070e 0x1b4414848b0876 0x15f4085883309ea) (w 0xb60168cef035a 0xb60168355107d 0x2e02062cc5f06bd 0x29345f9410b8d5a)))) (q (q (q (w 0x122c21d80c51266 0x23a410e40c588ae 0xd5662f802a835b 0x10ec22883a50df9) (w 0xf162ee83c486bf 0xaaa200c58d09d5 0x9ce41582a704e6 0x27f20d0c26d0341)) (q (w 0x134c686444b8672 0x18ac158886889a7 0x165e1d589b48a83 0x17322cfc4d90f11) (w 0xcdc24586031682 0xf4429a875d0e2a 0x14d606885ed0bde 0x2a922dbc49914cd))) (q (q (w 0x3440d542ef85de 0x61e19581868357 0x28c04e81fb00f9 0x276008827680fb) (w 0x61a0fdca7b0ce9 0x127404e418781a2 0x27213bc4a319a2 0x158c563409d802a)) (q (w 0x30aa2e6ca6d093b 0xbc422464587ea 0x17741ae89948cdf 0x2b7c60f435d802e) (w 0x2c5c5208ac30422 0x20ac37086c90cfa 0x17bc35146cd8656 0x211c1758873005a))))) (q (q (q (q (w 0x602373c46b08d2 0x13cc51f85fd0492 0xd8c4e782250a0a 0x16dc3ca8ad7061a) (w 0x222c15884db0a72 0x74c2f6843b078a 0x1a8c51d87b30682 0x177422b802d05d6)) (q (w 0x25a20c0c6e7002e 0x16dc302879505ae 0x2dc4384853711a6 0xe4c1d586d508ba) (w 0xd740cc837d0892 0x174c0c0888309b2 0xb406883c50562 0x1a8c00b85ed0876))) (q (q (w 0x60622b82eb0dce 0x1241db838106bd 0x2ec40cd82d1007a 0x220c26c835d17be) (w 0x115c01682eb078a 0x60400b85dd0dce 0x6662c2888a807b 0xd6c4a885c1144d)) (q (w 0x26640b78bdf051a 0x6643fe878d032e 0xf429c85b70f2a 0x28ec3d981810ed2) (w 0x1a8c21d8b510bda 0xb42ee845705d6 0x222c37b82b10ba6 0xf600b86e7078a)))) (q (q (q (w 0xf40c0c46910e5 0x18dc2ee8b50807b 0xf600b86e7007a 0x13640bb840116ed) (w 0x5c4ca803d0ba6 0x2e7442241998bba 0x31f2146c8810f26 0xb4601e801708d2)) (q (w 0x205c3538571193d 0xb4426c8b770be2 0x224c46186270566 0xf400b85ff005e) (w 0xbb4366877286bf 0xcac2f683af0c3e 0x2ddc0cc855f0ffe 0xd7c1d3802d0916))) (q (q (w 0x66643c8893007a 0xa744b485910df1 0x26541d7828d05ae 0x224c0cc8c7d0566) (w 0x1b400b85d30bba 0xb41af83a70916 0xb20ccc469007a 0xe9a0ccc199198a)) (q (w 0x211401e835f0a6a 0xb4036819908d2 0xb429a803c8333 0xd840b887a4851b) (w 0x166403582610282 0x339c263877d082a 0x112c3b287b11242 0xb4234887515ee)))))) (q (q (q (q (q (w 0xd74159828d0dee 0x5c4ca863f0bda 0x15f401e84bd0bba 0xf424585ff0332) (w 0x16602c892886bb 0xd7416880b316ed 0x1ffa059c03d051a 0x3174016428d88d2)) (q (w 0x177400b8c03108a 0x11a405983a7005e 0x247c2a0435d807a 0x5c15887e10c56) (w 0x251a158c35d08fe 0x21142af832b0486 0xb44146846916ee 0xf40cc802d005e))) (q (q (w 0xecc4af42b18562 0x156430c42d192de 0x142428385c117d6 0x26640b783a102e2) (w 0x227c14e86d5032e 0x1774234846d0636 0x11fc0cc857d0ba6 0xb441ae803d091a)) (q (w 0xe9c15880170566 0x146c146403d8166 0x23a448d88448167 0x256c39586b50fc2) (w 0x168413f8161000e 0x12c42bc83ab03ba 0x1fb42af802d0bba 0x103459884770bee)))) (q (q (q (w 0x1e24017840f16ee 0xf4140846909b2 0x1c31384ac800f 0x103459885f708e6) (w 0x1e242078b77005e 0x165a003c46909b2 0x151c55c8b71036e 0xf414088c30762)) (q (w 0x1ec43b1813882df 0x1af4466867b1752 0x16840b0895b0d6a 0x15e42bb83ab045e) (w 0x2cc42fb80b10962 0xbc2e7802d0bba 0x13643c4840f16ee 0xa04234816f000e))) (q (q (w 0x123462b40b1807a 0x2fc09b82cd07ea 0xaa43d88845063e 0x24845d48a0f13f6) (w 0x1af4466867b1326 0xe120ccc26d0d6a 0x27ec15487b1063e 0x337a117c26d1752)) (q (w 0x115422884890b46 0x1b2448c87730d1e 0x794411822f0d86 0x5842d0856d0702) (w 0x66430d828903de 0x10442ba89b5030a 0x224c05883f90736 0x2ddc2af800702de))))) (q (q (q (q (w 0x9b441585dd09b2 0x1f5c0168b8b0b9e 0xf4234840f005e 0x198411b8a64800f) (w 0x3a406180cd1262 0x2114071895705b2 0x2e240f78c230fc2 0x1b6430d8289186a)) (q (w 0x1b1c466897f0cf6 0xb4136882b0d86 0x2c601e802f10ea 0x1a741068219128d) (w 0x2f3c4e58ac3019a 0x308c3f088450656 0x13d41448c351712 0x21d4016826d1056))) (q (q (w 0x22220b7c03d005e 0x3a4172820f034e 0x272c1a782d912ae 0x2ca0ccc26d0656) (w 0x664422806d0fc2 0x21d401684f5019a 0x1af433d86b511d2 0x2c40b7897f0db6)) (q (w 0xbc5c58469000e 0x1af433d80e3007a 0x11a400380b102de 0x1ec2003c02f1716) (w 0x129c04e40b19752 0x237c26240b3893e 0x2ea20b7c0c90672 0x22220ccc7730d92)))) (q (q (q (w 0x39461a82150072 0x1b2433e865d11ca 0x2a8c17982e10e1e 0x34421d85df08ba) (w 0x9b443988871106 0x186c1d286b4834f 0x168c39e806c8433 0xd5424585b5108a)) (q (w 0x264c3b381a310e6 0xb44ad86bd0cba 0x1c1d3846908d6 0x8be01e816709b6) (w 0x222213fc5030059 0xa2430d816b05c2 0x1b2432e8c3b042a 0x9b427a827f0e1e))) (q (q (w 0x8bc01e8007074e 0x134c359429d805a 0x27543b885ed08de 0x13d40d38b830e12) (w 0xe9c234846b04da 0xb426d803d000e 0xa742958708834f 0xa040d3804304fe)) (q (w 0x16643be4043807a 0x69e4ad8ce702c2 0x1b415a865d0e2e 0x16d442287051232) (w 0x21cc3ff848b18be 0xe9c234846b005a 0x28b213fc03d000e 0x9b413f80d10086)))))))) (q (q (q (q (q (q (q (w 0x10e117802d007a 0x1d9432e8921034d 0x1b415a873d0ece 0x1ffc2458c5f108a) (w 0x11ac01e802d10e6 0x8bc00383a708d2 0x10c21d80430b46 0x299437685228087)) (q (w 0x85410c82f305c2 0x2ff45a384d90552 0x3440ae88871106 0x9b42ee84f50bc6) (w 0x1c1d3846b005a 0x2faa0aec043007a 0x2f40568363021a 0x1ec41f988fb0e8a))) (q (q (w 0x29dc16682d702e6 0xad42be87d91446 0x2eb42d1884500da 0x122c62f85d109b2) (w 0x1ffc3c9827f16ee 0x574643887310ea 0x11ac016803d0502 0x10c00383a708d2)) (q (w 0x3407c8114815b 0xb3451187b10052 0xa042ee85ed14ee 0x122c3c980ad033e) (w 0x10c43a84d90ba2 0x317c42287d905ae 0x1c1d3846b10e6 0x36234802d007a)))) (q (q (q (w 0x1d9c22a8b730c05 0xa2435e865d1326 0xb41368a2302c2 0x21d426c85d10916) (w 0x11ac439803d0086 0xa600383a708d2 0x2b401681a30079 0x1adc1fb400d801a)) (q (w 0x1c1d3826d001a 0x16d2021c02d007a 0x10c43980290b46 0x341fb86bd1326) (w 0x9b42358469074e 0x1e003802d007a 0x339a006c8e115dd 0x186a014cc091176))) (q (q (w 0x1812016c605136e 0x5a01ec2f31952 0x37436b40438566 0x143444240ad81b6) (w 0x376286887681b7 0x3e62f6848b16c1 0x3f622284b501f9 0x43630b8bd50c29)) (q (w 0x9208ac30d002d 0x3e4402415d8afa 0x202c2358801000e 0x2d2430b41a782ba) (w 0xa3210ac47f091a 0x69c4078219805e 0x9e419f8a26834f 0x1b244fd422f861a))))) (q (q (q (q (w 0x6660cc8ad884ff 0x5a14ec5a31211 0xac616b830d104a 0x1ffa159c7d3002d) (w 0x11940d3880d02b6 0x20344f587f682b7 0x296c62b42cd834e 0x201c3c58b91091a)) (q (w 0x1ddc18a866885a3 0x1f141ed841d101e 0x17943a688d31232 0x69c406815b1002) (w 0x19f440384c718ae 0x24843a689190eae 0x69c40685e50eaa 0x142a186c15b1002))) (q (q (w 0x203c18a88e70cbe 0x1f14168830d0916 0x10941fc83cb0782 0x1d3448c87570cfa) (w 0x20042f287551242 0xb460d3880d02b6 0xb4616882cd0f4d 0xb4431787dd101d)) (q (w 0x56c40081a7101a 0xc362458a9285a3 0x1e2c2a6899d18fd 0xd1c1b9848d042a) (w 0x1d5449084c30afa 0x8560d3880d0bca 0xb4410a8b3f101d 0x1d5449082cd0f4e)))) (q (q (q (w 0x20340ad88010bca 0x139422a4215834e 0x10ec186880e859b 0x1d3410a87ff0f52) (w 0x20340ad88010bca 0x2fc407d415b834e 0xe045c340fb9182 0x10e42f283b70e9a)) (q (w 0x13c5aa82c10092 0x13642f0839d0f8a 0xf2c1e08407081a 0x29ac3ea8ba30376) (w 0x1260ad81a7101a 0x16a42d38ce50511 0x1d3448c87570cba 0x11ac0d2880c809f))) (q (q (w 0x9ee13d8016842b 0x1c5a168c48b101d 0x17b416e84c303c6 0x1fe400388050ff6) (w 0x11a416887ff034e 0x16c455a41a7901e 0xc363178bf485a3 0xcfe03a8b630611)) (q (w 0x96c360812d0975 0xc5c00b425b91f6 0x5c60b88016862f 0x5a14ac295002d) (w 0xa6c00b4297852e 0xa4e14980168537 0x2f21aac8ed002d 0x2e400b40bd8502)))))) (q (q (q (q (q (w 0x2de05b80168173 0x5a148c291002d 0x176400b435d8bae 0xabe157801686bf) (w 0x5a0bac175002d 0xc1400b427984f2 0xc1e1838016860b 0x5a0bbc177002d)) (q (w 0x5f400b417b82f6 0x5fe140817e82fb 0x5a18dc31b002d 0x25dc00b436191ea) (w 0xdf64ca801686e7 0x5a1c2ca2f002d 0x28fc00b439393da 0xe9652380168737))) (q (q (w 0x5a1d3c9f5002d 0x2c0400b43b190b2 0xf2e5838016878b 0x5a1edc907002d) (w 0x29e400b43f392e2 0x101e5e380168803 0x5a018c2810061 0x1fa400b42819892)) (q (w 0xe5e1cb8016881f 0x5a20ecab7002d 0x25bc00b444592d2 0x11ce44f801688bb) (w 0x5a224c449002d 0x117c00b44778d2a 0x12ee306801688bf 0x5a269c6bf002d)))) (q (q (q (w 0x1e3400b44f38c86 0x14162ab80168a07 0x5a1d4c3a9002d 0x205c00b44318862) (w 0x5e11780168a0f 0x8be1c389ab1711 0xe1e00f801d14e9 0x142641781ab1749)) (q (w 0x262c43f450b90fe 0x15458c81128a37 0x17943ab867d01d2 0x80413d829a8a47) (w 0xd5c47d80ff0142 0x3fe492808f1822 0x5f4100c4d908b1 0x2bf403e887710ea))) (q (q (w 0xaa402e80550316 0x23c07f80bf01ca 0x16ac10885230226 0x1ffc285844f09a6) (w 0x178c207835d0ade 0x19f436487d710f2 0x17943a689190eae 0x128424d847f18e2)) (q (w 0x132429783f9094a 0xe0c413407d899a 0x55443e8bc905fe 0x23a4318885710f2) (w 0x28d40f781610e96 0xe043ab865d0c36 0x1f4227843d08aa 0x17943a6891908fe))))) (q (q (q (q (w 0x183c0c740ff98e2 0x215c43c80ff10ee 0x840f7826d0d92 0x186c16f8455146a) (w 0x10fc2d187570cba 0x129410f807d089e 0x17943a6891908fe 0x33415340ff98e2)) (q (w 0xbfc1c18afd17e2 0x8421e80ff0baa 0x186c22a844f03de 0xfe403e826d146a) (w 0x215c43c847f0a5e 0x24643ab865d0d92 0x1f663885e50e9a 0x108c26884b30161))) (q (q (w 0x21dc2d780508163 0x9245f5851310c2 0x23ec1618c2306d2 0x21f43eb83130aa6) (w 0x3fe31886170ec2 0xed4611831f0531 0x13442ea8c3703fa 0x17dc2578615021a)) (q (w 0x1ec430b80ff184e 0x256c5d482d702c2 0x2c4136865d104a 0x17943ab86c900fa) (w 0x2c6318815518e2 0x3fe2b78be10861 0x11dc5248ccb0c39 0x17ac2dc856f0ec2)))) (q (q (q (w 0x1342086c63107e6 0xd1461384b30846 0x4340e98313186e 0x3fc43e851510ee) (w 0x1ffc30b85f70bf2 0x2c4207856f07e6 0x1d2c47486310fae 0x142a03ec07d0bca)) (q (w 0x1f62f1807d028a 0xda2058c1450a11 0x3fe31c82631882 0x329c62980cd1111) (w 0x4362f688e513f6 0x115421e8495104d 0x2e94498802108a2 0x21f4086833714ca))) (q (q (w 0x2c442b887901fe 0x23a43a689190d92 0xb8416b819f0e96 0x1f4185882505e6) (w 0x17943ab865d12b6 0x16f42f240ff905e 0x2192086c07d0616 0xe6c27841558996)) (q (w 0x14dc1c0835f02ee 0x283422a82d710ea 0x246424c87c70a32 0x74e2f2874d11a6) (w 0x340c17c81e702a9 0x23a446083970a06 0xac443c85e50e96 0x117c43e81d3043e))))))) (q (q (w 0x1f418587d70162 0xabc4178ba50356 0x54c43a8a1301fe 0x230418f836312a2) (w 0x21f40e9821f0562 0x17b45d281ab08be 0xc2c3eb80ff055e 0x234c41780b100fa)) (w 0x17943a588e90e9a 0x1ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(3,2040039),(5,119860593524869),(6,68725986951190),(8,119860593524871),(10,119860593524883),(11,9224241334397867106356),(18,136905372475504),(19,66800826099900788803485832),(20,508960090381164561),(21,1026874047126208553),(22,4612235516959581986869),(23,2072663),(24,887303695867617333),(25,16107708528),(30,114859316620756203868667949),(32,7748727257364652334173314980921420),(33,136901614182452),(36,118210453372968),(38,1153054011261837488),(39,207264720642101),(40,9076870067985174700209),(41,7932847631706153353351),(44,37783433318921691138957341),(46,153934379532293),(54,16711688304),(60,72845898136035275568423069),(62,9335065928873888653398),(64,9150598493085333971064),(65,77380144655278989489987729),(66,9961593115210722435078),(77,8120885279),(78,131956026753228),(85,9335151509363719110844),(86,7932964730244871258176),(88,8301998709603233112150),(89,1139542661952815261),(90,968376734893375635),(91,86321663205428),(92,86321663090740),(94,81923415244853),(98,77380144650739649627217973),(105,391858251249270815),(106,128462463042699176935047215),(107,77380587539282836839481501),(109,1035951067181654112),(110,1035945569623515222),(111,1135043453593067613),(112,9150598491985956544632),(117,132506520756388),(119,841892323448041422329391759413),(120,26125523829298031266073451462563738204488008253444),(124,68727060881505),(125,63473172362400681427436113328190357534),(126,9224362949183750496415),(127,8301998709603769983062),(128,68723168157727),(133,262472608211071987804788867116),(134,8301998709600548470846),(135,62870636581021727692275848),(136,1153054009516892333),(137,963862688898687062),(138,106115556941876),(144,1008892086827352157),(145,4132561619850535206916),(148,67405731857672160349945996),(149,563000535318773820),(165,93098061459255695694430212),(166,51510100117918976274520047852777078806),(167,14906410425567597305909),(168,262473513614020486333089488900),(171,218259904036963),(172,77378373727303970311102609),(173,132504104534056),(174,16712081601),(175,16980418723),(182,1139536613564719249),(183,53331683106847),(184,95119098552372),(186,92919806599220),(187,125905424130100),(189,125905692565556),(190,125905155432500),(191,774711505958502453),(192,136904230830166),(193,309521583959873456719106842668),(195,436899747228819511),(196,45633423876103),(199,421967749342159459622661963987299036446724),(200,10847144907794660253702),(204,60476830949407),(205,95668787273862),(206,126455515504774),(208,130868618329269356340879401),(209,47832447229993),(210,15100485719),(211,1135044006570106920),(212,1441187618040832017),(214,27716984879),(216,292766964685021220),(217,115456917283210309908570156),(220,454892702778335240),(221,1080995317578129614),(227,15238051002924304703543),(231,18611342099260499994968268333807779889),(232,307041168638452088749129302044),(234,80273342496881),(236,8707854109071897763973),(239,56630687834167),(240,6510272567),(241,1878069772278227021),(242,102266259734690),(248,1711537191580508205),(251,1153054011194450085),(253,154485746229270),(255,42540265652215639209134905175349387421),(256,1099005318040682629),(258,5192893615155447287749678086766751),(259,131957302001805),(261,129757740572709),(263,1720545485649223727),(264,153935319212039),(265,13503521126143398363185),(266,123706333126696),(268,139104932397096),(269,126456656355462),(270,25636610095),(271,1013427574372507676),(273,32945590051500394952376348),(275,6174433302),(279,1531393204875075589),(287,53171412006152339592386521244270780445),(295,544751954487240799467821211788),(296,1099010815733571789),(301,4462645154197428393775879282729105),(303,1085469776657268881),(313,767554863178799545422083964932),(315,1080987620459790493),(316,12550823988),(317,12013690932),(319,1950092727203307558),(320,1112492474402897972),(321,27807507699143586621923340),(322,25300836381),(326,136900472651816),(327,77380587629366377950445736),(328,101715899752500),(329,846777896022474804),(330,9002857885867223318580),(331,9002857885867223187508),(333,9002857882567748780084),(334,60479649841235),(336,68727597662268),(338,8120967197),(343,106115288604724),(345,9002857885867223064628),(347,5132053817308941951305837886832797),(348,136351858360373),(352,609133602755144512689226924182),(355,567659611894114294978831787170373013356594),(357,1270082716897075218),(358,1531283803468431397),(359,227054990114871),(360,1130533264211607716),(361,9076897086833086128283),(362,9334921798841399500947),(366,37782732329136092367831105),(369,1711436584052023325),(373,139103255052384),(375,68725315739677),(380,32038858784290777862602780),(382,307041168527758110209454997532),(384,77378373727300121617735825),(385,123159664394295),(386,103916399468596),(387,139100906020916),(388,1139514621251829917),(389,16913186940),(390,1139543211641413805),(391,262462633466165444101101944862),(392,563017031751573564),(395,103915459944500),(396,9445818456957498040431),(397,139100905775156),(400,14905446628856175190060),(401,53331817111574),(403,7637744768021773295752),(404,436899745752342559),(406,34155844167294919968628765),(415,42041723942457465297727444645611544721),(417,9335151509363718848605),(420,1139543211977056432),(421,9335151509363181977757),(422,14094753691269427855407),(426,56825417196149820548546612),(430,16980549684),(431,16443547700),(432,134698496884788),(437,169329153237045),(438,14906410421716555046953),(439,80273342496835),(440,32040223973969267557703684),(441,9445872513898733871156),(443,186923755388965),(444,887298196832829572),(445,896305396087570564),(446,1153058410314670132),(447,124804368744580),(450,846777894210412596),(451,1531393201653489669),(452,1459221259950268420),(454,12545173132138066124829),(456,125358017388676),(457,1139514621251829812),(460,981902929958592674),(461,1022420481855488052),(463,508967237542486078),(465,8892371093253319286929),(466,1022418281489924148),(467,968361341596360756),(468,72846562344937014544752692),(470,1396146124611698710),(471,563000535318757431),(472,633901773785977887723682725940),(476,27917623313),(479,15053020595190753755202),(481,923326993851793540),(482,869298640253255708),(483,131956832239737),(484,932334193106534532),(485,77380587498732847335899188),(486,2535581008456939921856172757729324),(487,986377388634980484),(488,227064653996087),(489,222108194734179),(491,9298239938639344181301),(492,23623114829),(493,77378373727300121617637428),(496,114859316620748508092661813),(499,8892366584155462828206),(500,113945723088179528672485407),(503,8412652155195163213956),(504,1117016417008877632),(506,193521630584909),(507,1387177408264028189),(509,8120967255),(512,8449437545957482864692),(513,626471413061253001856599474333),(514,136903559741526),(515,1153060607525888052),(516,117277168147358637894205444),(517,767611684168060962188527058950),(525,1585329197751574557),(526,5497733288886905765916),(528,277330608654923736974124138512),(537,72845344589573134576918664),(546,9002857885865813893172),(547,210014103412767),(548,125909249073204),(549,549492487027613727),(550,1531292599292977220),(553,3394570242119423991820),(558,9335083926778113228852),(559,596755108134178579246958764084),(563,68726859423766),(566,139102583488540),(567,25636610158),(568,15237560094622271291418),(569,1139511871331786804),(570,9445872508951535780027),(572,16107044928),(573,1139543212245655728),(574,1589823998802698269),(579,3726535069304258691113),(584,210014103265311),(587,12545047036299053858894),(590,508960089576169534),(596,563017030879117399),(597,138553499295900),(598,9445872513900143747292),(600,9076879075184429613254),(604,21542699059),(605,9482766002593492795444),(615,6862963503626974257287),(618,3911083585281550499844),(619,1139543210634780829),(622,75264081897700109228916828),(623,136900472733736),(627,13134635782615773773860),(630,129757741613220),(633,1085493419445690420),(635,1860055372493676626),(637,188022595969055),(638,3689691126247949647876),(639,122414069709930296015732740),(640,210015110438991),(641,1080950232232017972),(642,69217939977452939333476404),(643,1085494519158644788),(645,136353804435542),(653,136353804435576),(662,549499632041295927),(663,9335065932723589333078),(664,1040398040215044151),(665,4169419059958408093725),(671,229256563826765),(673,139103657705574),(674,1387144422915194909),(680,139103657795686),(685,210014103363639),(686,210015110176847),(694,1139536614974136484),(695,139101174472756),(701,131407076245678),(704,68727060832343),(705,4464571480832150511656),(707,8120967260),(708,20737663086),(709,8523395679381877997718),(711,1441321209911746605),(713,2398346974699693834257),(716,869295894495002769),(719,139103724937421),(726,5192923329947888922092239043657884),(729,1261074419808641029),(730,186925366124626),(731,563017030879035421),(737,477898356109135971996419629198),(742,8032114009535053277331163523334206),(749,1787965338030366724),(759,68725315739703),(761,25636085819),(762,508960088569397265),(768,1441214007528054801),(772,1711436585126035516),(773,15385147558008279416877),(775,549495783079452719),(776,1387137825644027909),(779,1153060608667254972),(781,169328817659957),(798,6896281738756362718397396637204484),(802,58488323989294119146916940051577356292),(803,1769950938648330244),(804,3449113),(805,35738288988177),(806,1751958533056086060),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,17614238560735380151424580822902341649),(811,1878069772278399068),(812,2793793),(813,1288065231247106062),(814,3547445),(816,19948751844240868136501252),(817,3318025),(821,3350799),(822,3547409),(823,139102583783488),(824,212945636025492529259076435972),(825,1153060608666992819),(828,68727597654103),(829,3514649),(830,3547417),(831,132506654990502),(832,3219739),(837,139104663568484),(838,3547421),(839,186923487027268),(840,3547423),(844,3186983),(847,17614339990118185811017837992636375046),(848,85768417288246),(849,16912449623),(850,14942340130748496445506),(852,562997785734299677),(853,1819512527466643500),(854,1842030525603495980),(855,11437445226701668032534),(857,1878068121400131634),(860,74357940935341591244529842),(864,62870636653085369849487502),(866,3449143),(868,3547447),(870,130870832136719333870370857),(871,1387164214929825837),(874,131951194325124),(880,3547457),(881,4501514517373711433798),(882,67102393593621030745907342),(884,3318085),(886,3252585),(887,126459139350649),(888,1134987379439861884),(889,2271904730338006202848682145497134),(890,114362497409033),(892,963850593599782998),(895,4169401060404111065105),(896,9445746396065931976861),(899,11437445232199360462895),(901,1711436586065436741),(902,5838921759),(904,77378373727303970109776029),(905,1035908187637710950),(910,262463237744594295481530769412),(911,1008886589873487968),(913,139103590449315),(914,6247244621162532862840330510475270),(915,1117012568181407864),(916,3416421),(920,28992053345),(921,186923755470853),(923,68725986730013),(924,6896247072203136789255777889075204),(927,463906499438460975),(928,9445818464106740195533),(929,126455515504777),(931,66524816048159),(932,1441187619047612461),(935,3121529),(936,14020088513050473570349),(940,131956697145398),(941,940872212183241140661859500060),(944,1153060608063275196),(949,193521630584911),(954,725166955476254736),(964,139103590695117),(973,277331515939669825596911108140),(977,9261373532570748764310),(978,477901681466873220910678278303),(980,139102583586856),(983,8892199939422498898056),(989,15385134050507730640915),(993,186925366124631),(996,139104865665144),(997,1387177408263913501),(999,421967749342159459622661963987299036487684),(1004,68725986787381),(1005,693278461854797997441164845087),(1006,8389599329),(1009,1153054009516753069),(1010,9445818463007295275182),(1011,193520556695569),(1016,122113314174702019078856733),(1017,14352044306644888666156),(1018,8389402711),(1028,1396149973305188390),(1032,9335178527112722612397),(1033,9335178530961013309619),(1034,53331683213341),(1036,127008962699303),(1037,1035953273654157408),(1038,633883637795466583818462560413),(1039,1035920280856076328),(1040,210014909030479),(1042,66524480462901),(1043,7748160275083671605451472985579564),(1045,67),(1046,6174572566),(1052,8892199926227688104071),(1056,77380144655275689210273949),(1057,6174572552),(1063,7637672709877039988872),(1070,229252738285621),(1071,923325345322639495),(1073,4503172830366779974592985813885070),(1078,1116972980930379896),(1080,869296994543485073),(1092,262474118076930293647676858374),(1098,153937466695687),(1099,58488181990141856741339920216015339537),(1102,56494725384532895409240162831769321476),(1107,1819512527936544812),(1109,14094852772111974023247),(1115,68725315715127),(1116,131956831363126),(1118,18858385500),(1119,8389402646),(1120,25636610110),(1122,22951944214),(1123,14020088513050138124341),(1124,25636266046),(1125,3383639),(1126,3383607),(1128,34088551882774),(1129,3416445),(1131,563017030879158364),(1132,8389042205),(1134,1720442135448969278),(1135,194067963502614),(1137,188022327238678),(1138,1396149973036736534),(1139,9335137994714264338594),(1140,3383679),(1143,68724980154397),(1144,188022327394335),(1148,508942496181911599),(1149,869299742987010207),(1150,1396182408629723183),(1151,1035951067181613097),(1152,9150310206077084893214),(1153,2531613),(1157,549501283859177552),(1159,136347495620673),(1160,1157564208629350464),(1162,3449141),(1164,3416405),(1166,66524816048176),(1168,3514721),(1169,186925366042653),(1171,125352446615655),(1173,3449173),(1174,2150098845719558045365482201071620),(1175,4503165401820218841489587874013326),(1176,1787965339640979460),(1177,53332488634448),(1178,2891897),(1179,210015110414398),(1181,210014908719159),(1184,2793593),(1185,66524816064560),(1186,66526292484151),(1187,60477502111792),(1188,292766964819312678),(1189,72845455265533977341075592),(1193,66524144902180),(1195,175926222970928),(1197,169328482099236),(1198,9445872508951536042172),(1200,123314603042287727034376258),(1201,1026943868463743017),(1202,77380587638373577205080233),(1203,262470492037476332793191841836),(1205,968383332164452484),(1209,3088693),(1210,3449175),(1212,210027525103647),(1213,186923150925843),(1214,210014305050686),(1215,3416373),(1216,1153060607593439420),(1217,9445872508950931939516),(1219,2793781),(1220,369332556396904484),(1221,136350046027863),(1224,1139514613868953628),(1225,3514709),(1227,1035953269224972318),(1229,3449209),(1230,1139531116677685405),(1231,991299),(1234,25636094003),(1239,1720502064537452606),(1240,1824012829767278596),(1241,47833118335029),(1244,563003283292438557),(1245,563017031751532604),(1246,1391681012522254396),(1247,6174728214),(1248,35738154885173),(1249,18790621189),(1250,869298643609600157),(1251,208915598639164),(1252,208915598770236),(1253,1396151622304153638),(1254,68725987049534),(1256,563003285909807159),(1258,3514711),(1259,68725651284021),(1260,1139543212245663908),(1262,115461750924706449433526382),(1263,869283249305419806),(1264,175926222913567),(1265,3137847),(1268,1711498158918287452),(1269,8120623135),(1271,9003042556540749717573),(1272,1387141674270367780),(1277,1396149973036736550),(1278,67076719607870),(1280,50583037984776),(1282,77378373745326614956466321),(1283,33551491928950896100589612),(1286,208915598770268),(1287,1396151622304178214),(1288,186923486953501),(1291,436899745752399932),(1292,27918082140),(1293,14905446626656480772125),(1294,8781690632659352674449),(1295,435805372385088021483240956039),(1297,73752924623181822760534108),(1300,1121526064957112516),(1301,22817767475),(1302,3210102794234831880214),(1304,9445872513900143747260),(1305,991240),(1306,207264116285476),(1307,77378373727307818400473245),(1308,126458199326803),(1310,193521630584849),(1312,175926222905385),(1313,1787965337157812228),(1314,22818021468),(1319,92363339325480),(1322,127008962699430),(1323,153934379532305),(1329,9150454357554480742416),(1330,1783483730447679532),(1333,131956697530489),(1334,14610298737421724516418),(1336,188022595969046),(1337,2293897),(1338,1531393202660483108),(1339,3691421727),(1341,227053513662486),(1342,227053513662502),(1343,27985150020),(1344,626464157218677831915835392145),(1345,869283242392649744),(1346,22818627666),(1348,66497856797758229383905413),(1349,6510067741),(1350,186924292341837),(1351,1751936540138848260),(1352,188022327001107),(1354,8781650092015765151889),(1355,1396146124611772457),(1356,1080989269927862368),(1357,18790932499),(1360,23623114781),(1362,68725315698717),(1364,6174687254),(1365,1116968032187777040),(1366,1099010815599329485),(1368,1117019159479066665),(1369,9076883578784258318534),(1374,108312969494662),(1375,1788082988123496479),(1376,6510305342),(1377,170428463505427),(1378,136354743590953),(1379,60479649742910),(1380,23623114843),(1381,18790735891),(1382,1080994217999442092),(1383,6510313534),(1389,9150589481488032718968),(1391,18790817797),(1392,7674638256169058181253),(1393,53199119357155448965939336),(1394,9150242661430939549736),(1395,25636069407),(1396,68725987049532),(1398,3137817),(1399,193522435891280),(1400,1711436585461653564),(1401,614081130122138649675026276472),(1402,68727597793372),(1403,1711436585461653596),(1404,9150553421901131186296),(1406,102762605831901251408805892),(1413,3129451),(1414,25636094011),(1415,25636118587),(1416,130857387704535),(1417,175934544551998),(1418,1720568579890094159),(1419,175930249584699),(1421,210014103388219),(1423,32988906012694),(1425,1117025213370474616),(1427,2271899778577775274351287710793772),(1428,28991823964),(1430,14905446628855839596585),(1431,14832050273),(1432,981902380337037398),(1433,15089914069593136472110),(1435,25637544058),(1437,1035953271506673728),(1438,193520556679185),(1439,23623344225),(1440,193522435891229),(1441,1085473625552068770),(1443,47832917008437),(1445,6510215176),(1447,138544975421494),(1451,22951944211),(1452,60477501997087),(1453,6510313554),(1454,544991083940454441),(1455,277330607474187983474303238160),(1459,15100371030),(1468,210014304886863),(1469,477902286077402023408285507729),(1470,876630),(1471,68727597809726),(1472,15053020599040051101762),(1474,66526628167748),(1476,1387164214124494853),(1478,6174728247),(1479,1396151622304153622),(1480,186923486838813),(1481,1531393204271153205),(1483,4501446951832616607794),(1484,712759),(1487,15100198979),(1489,130857387729111),(1490,991254),(1491,62871263855893024783581320),(1492,170427993727007),(1495,9039760383413524357277),(1497,9113547359708362563741),(1498,74357129229057803179778183),(1500,2785347),(1501,22951944259),(1504,1080981566434091094),(1505,68727597441079),(1506,391846156621488150),(1509,1441187618913443888),(1510,130857387614374),(1511,1396151622304178198),(1513,1153054009650970799),(1515,1099008066954502340),(1517,262470492037476332791379714052),(1518,8412652158497523302532),(1519,9076879075184429351078),(1520,9335137994716412084412),(1522,9335178535360133562461),(1523,1080981566433968169),(1524,1396149423549374502),(1526,153937466810376),(1527,9335047910077265846336),(1528,262470492037476332793527459884),(1532,8389509217),(1535,14831771670),(1536,16980295843),(1538,11363757359288130379812),(1540,18790817809),(1541,1711473419906539573),(1543,123709420404822),(1547,188022327492639),(1548,169328817692725),(1549,35738154868767),(1550,126459139006518),(1551,262463237744553761983627837444),(1553,8412679160296561352741),(1554,72846488530926476014780590),(1555,1139530566855147724),(1559,9445872508951535943856),(1561,633901773675279406684966453404),(1562,1387164214124494889),(1565,1396163717401862197),(1567,210014304854078),(1569,23690182661),(1571,97314899763262),(1573,208924121587804),(1574,626472622134718654160500687036),(1575,1387144422915153961),(1576,1085494519158989007),(1578,25636069431),(1579,12545047036298449764428),(1580,1396161518579933222),(1581,1441249191900184631),(1582,53332488495159),(1583,68725986828341),(1587,1139514613868970012),(1588,14610384314611744227394),(1590,1157564208629153856),(1591,1319609671501783044),(1592,16980295734),(1593,136351857418281),(1595,35737684926493),(1596,68725315444758),(1599,981897982156013608),(1601,1085469776657326242),(1603,15503482966),(1606,68727597793377),(1608,307041168638452088749129244700),(1609,119860593524790),(1611,22817767443),(1613,62128916865041),(1616,1531353631047319644),(1617,1121476580557750358),(1618,307041168638461097597651427356),(1621,76473450434699699634307231),(1623,762659319474213650280250384388),(1631,1878034033519403013),(1634,5839003703),(1635,614081130122143145027645145104),(1643,1720442132025958439),(1644,9150657026134043983974),(1649,309517049787010571166598676524),(1651,1585329197751697425),(1655,16710893622),(1659,762659319474267695125717385220),(1660,837766848812695697),(1666,11275001896),(1667,633883637721679606424112726175),(1669,47831507451921),(1671,136347495620631),(1673,1117024657037123625),(1674,102762384385382531685466116),(1678,1139537714687279268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c43eb845f17cd 0xce43d880ff0ffe 0x17040284153905e 0x21dc00b8bb30abe) (w 0xda428b8b4308de 0x54c28f887d0c72 0x23a405887d7022a 0x3fc3ff85e50e96)) (q (w 0x1f41858499043e 0x20bc19c87b1063e 0x18e415c884080a3 0x87c07f87d70bc6) (w 0x2f9c03e830b0932 0x20bc19c87b100a2 0xc2c46080ff0ffe 0x17943a588e900fa))) (q (q (w 0xda4133811280a3 0x21f431c810d063e 0x181c16b80ff0162 0x1f418585ed00a2) (w 0x1462f2874d11a6 0x14203ec93101c9 0x14607f87ff0a3e 0x19743a68cbf0515)) (q (w 0x2a5c38e40b18eae 0x1b207fc26d0552 0x43600388770a2a 0x55615a81538ffe) (w 0x28a20d5c51510f9 0x74e51885470b82 0x58c4fd833301fd 0x1c440a940ff82ca)))) (q (q (q (w 0x1f5c2f381990f62 0x21dc036856102aa 0x26e44394153800e 0x58e31586371102) (w 0x63a0acc1590b31 0x35416f82f11886 0x1c6c23e86c911d2 0x1df467387210e2a)) (q (w 0x215c43c848d02b2 0x54c3c9816302aa 0x1ec408687ff04da 0x1c43b85610332) (w 0x10fc191410d80da 0x54c3c9810d0186 0xbc3d8410d880a 0x9e4182829a82a7))) (q (q (w 0x58e1d284ee82b3 0x63e20a841f198d 0x6664bf88d307c1 0x239a14cc50d1141) (w 0x119441742a98ade 0xad601786a28563 0x60a15cc1bb1745 0x60e48c8af5151a)) (q (w 0x2b8a161c21f0f3d 0xbfe0eb878314c6 0xc4e4bf89191725 0x259a191c51110e9) (w 0x1c06e4345962a 0x17921abc87d01bb 0x51422f439787d2 0xf862f7887e876b))))) (q (q (q (q (w 0xfce0c2818b19b1 0x35a202c9b91169 0x5ec14d440f8c82 0x7b458b83448847) (w 0xd3448e848f0906 0x17b417489c7118e 0x1d2c47487570dc2 0x7b62f287551242)) (q (w 0x20321a2c4651001 0x1d9c3a8443188d2 0x117e0d384de88b3 0x11de2ff8513101a) (w 0xad43ff85130861 0x189c147443188ee 0x1794406845f051f 0x117e218880b1336))) (q (q (w 0x1ffc15a8a4f1181 0x119459f880088ef 0x1dbc23b8719101e 0xa1c18d449b88be) (w 0x18744ee85a505ae 0x293c3a48942895f 0xf643c584af140e 0x1b743fd8aa11592)) (q (w 0x2c3c2a385d50e32 0x1d5c32e845f0ede 0x126c147880d0bca 0x11dc1a284311016) (w 0x202a22fc45f0ede 0x117c3fc843102b6 0x117e2c3880c8863 0x27c223bc48b000e)))) (q (q (q (w 0x1243d441e983d2 0x23a42bf861c8937 0x1794245874b15ea 0x1243ff81a51002) (w 0x202c24d880f0bda 0x126003880d02b6 0xad40d284771001 0x126e003880d0ffe)) (q (w 0x1f1406b80070c81 0x126c52a8ba30456 0x12621888050092 0x31442c6834b18fd) (w 0x1e2c06b83090092 0x8ac3e288011542 0x175424d8a551746 0x10c440284d90f12))) (q (q (w 0x203423b880f126a 0x126c2328801000e 0x28d2024c431100a 0x35e3ab865d180a) (w 0x13ac1c0816114e9 0x27bc22a430989d2 0x15142d580ee8863 0xbbe17782b481df)) (q (w 0xfe4fd803f11c9 0x69a024cb2f0091 0x126024880d0432 0x86602482151001) (w 0x86423bc4650ffd 0x29ac024c0491002 0x126e003881e8433 0x73e45381cf1285)))))) (q (q (q (q (q (w 0x13262348b2f1019 0x1fda22fc46908bd 0x1fec4038a6d1262 0x153425744cb8912) (w 0x13361fc83fd18fe 0x1334210805b0995 0x201c1ae80e301d2 0x197433e857d0ff6)) (q (w 0x1d544908ac90eae 0x23a4245880f0912 0x132e40685e50e96 0x229a0e7c6a5039d) (w 0x106431180610cc6 0x8bc01b81cf07fa 0x132c0718a330d9e 0x200c3fd8807161e))) (q (q (w 0x197433e857d0092 0x23a43a689190eae 0x1d544908ac90e96 0x12243fc880d0bca) (w 0x122c407899d098a 0x17943aa892108be 0x1324234880d02b6 0x11a440683970f4e)) (q (w 0x56c3fc87fb100e 0x73e10c815b868a 0x200c0e7849b1019 0x56e0ad880b0092) (w 0x1ffa0e7c5f9002d 0x10210ac15b042a 0x19e429f88cb11d2 0x1794287874d0e96)))) (q (q (q (w 0x85440081a7101a 0x1ffc3d482b50876 0x124401880702b6 0x12648c84968083) (w 0x11da0adcd050519 0xa143c541a79a0a 0x17940d388010082 0x11e2020c15b101a)) (q (w 0xb44309415b8a3e 0x23ec1ae855502f6 0x260a0d3c56f0e46 0xbc02842158942) (w 0x11ac3e4421988ca 0x21fa10cc4650432 0x2b3430a428580a2 0x335c4fd428d8c26))) (q (q (w 0xd1646682d191d2 0x193c1b6445f866e 0x334547447795be 0xe420544978186) (w 0x1a6424b83ad01ca 0x1e82205c14b0d26 0x102224dc48b091a 0x3439084970cba)) (q (w 0x1d32006c82b098e 0x2e142f285a30cae 0x20c40d2882e8813 0x102e136840a8943) (w 0x2e3a264c02f0ef9 0x38c33a88cd044e 0x1bfc2644227891a 0x6f46418cf910fa))))) (q (q (q (q (w 0x62c151804102ee 0x123418387d7030a 0x11b42b7866f044e 0x89e00385430636) (w 0xb5c4a484b9069d 0x17ac4fe42a38656 0x189c1478a3108fe 0x1c2a1851510fa)) (q (w 0x184a236c19f0656 0x151c31384eb0b82 0x74c0fb80308973 0x189c2e780070972) (w 0x1c43b82d70646 0x210a018c1b1033e 0x13b423f8381035e 0x5846118547051e))) (q (q (w 0x11b2018c19f0062 0xac147847f0546 0x62c0cf846b10e6 0x1c43b8031105e) (w 0x2cc45e981e48063 0x17e42a6854f1906 0x1f5c30a86170bee 0xc402086270b9e)) (q (w 0x21cc62e882e8063 0xc40d8c47f08d6 0x123462e41d385ae 0x7de2358873105e) (w 0x7dc3c989c10635 0x20bc0e981b10062 0x436086882e8063 0x15f401880251089)))) (q (q (q (w 0xc60ae8844804b 0x1c43b80250355 0xa745ad41ab8082 0x74e1be81aa8363) (w 0xa061d881770501 0xc6c42281f70f25 0x940e982810ade 0x13ba0e9c1ab0086)) (q (w 0x5dc22e839b0766 0x942e7835710ea 0x25220fbc1ab0086 0x14342d28875044e) (w 0x1c43b85610a5a 0x21cc0fb82d70086 0x74c31588450c52 0x20bc012887d0356))) (q (q (w 0x55408685e88357 0x4360d585cf0c56 0x21cc1958561073d 0x21f4086884508d6) (w 0x20bc0038877004a 0x4363488772804b 0x1ec465587411661 0x188430e83310abe)) (q (w 0x23a425685eb0bee 0x211431685e50e96 0x556012887f0432 0x166c07785730725) (w 0x1d34119865d1232 0x10a42f2891d0eae 0x1f5c252852f0f26 0x18b42a38219108a))))))) (q (q (q (q (q (q (w 0x3be012887f05ae 0xb5c3a3415582aa 0x9443f8219108a 0x320c1a48b308357) (w 0x1ec40a1811312ca 0x12b42fb85f90356 0x18b43eb815501de 0x11ea077c02510fe)) (q (w 0x11d43eb811304be 0x28c45f0852f12ca 0x9443f80ef0c5a 0x44e0e2804081df) (w 0xad20a1c1770081 0x124c2254155889a 0x17b441e87bf0f3e 0x223400388fe82ef))) (q (q (w 0x1020e2c51f0357 0x1ebc02041c18382 0x7de05c829a83a7 0x1ab2113c2bf1635) (w 0xd3c1a983250476 0x21da140ca411666 0x6943c1428f800e 0x11ac3f7429d8efa)) (q (w 0x3d405b81168547 0x8563168214822f 0xafe253849f1925 0x1652191cc870ddd) (w 0x69415143538af6 0xa8e1bc84650df2 0x1c36a81db06a5 0x122c16e41db86f2)))) (q (q (q (w 0x1f440ed86270de2 0x754003806d0e26 0xa8c38f837906de 0xf541e086d5085a) (w 0xde20eac39107da 0x76e0ea886d0646 0x1c7c1c0894102a9 0x76c0ea886d0546)) (q (w 0x122c2f684dc82ab 0x276437882a30e3e 0x1b541bf8abd02aa 0x179453f874c83ab) (w 0xe0424581d510da 0x276437882a30e3e 0x1b541bf8abd02aa 0x11a4191886c82ab))) (q (q (w 0x1bc422b81550e46 0xeda0eac6f11802 0x28cc02a84c5082a 0xdec2f287551242) (w 0x309c234886d02aa 0xf241e186f1079e 0x119438f415583aa 0xf243788c2702aa)) (q (w 0x5560ea83cf0786 0x3f20eac27d05a9 0x248c15a40fd8bf6 0x57e0af88e683b7) (w 0xad213ec1411071 0x1fd415a42a38f86 0xb7655282b485ab 0xad20f1c1e30569))))) (q (q (q (q (w 0x149c3cd43238b02 0x58e1af816286a7 0x2c9a1abc5290de5 0x4f4431436f8a4e) (w 0x666174819886f3 0x7fa1a6c5ed0699 0xdd441341ff827a 0x95612a804086f7)) (q (w 0x10212bc2570081 0x5c4020425984b2 0x926124804082e3 0x102130c2610081) (w 0xabc020426384c6 0x9961328040855f 0x1020dac1b50081 0x92c020424d849a))) (q (q (w 0x1ae03580408497 0x102032c0650081 0x64c020417582ea 0x6560ca80408327) (w 0x1020cbc1970081 0x5e4020417382e6 0x1a6034804082f3 0x1020dbc1b70081)) (q (w 0x6f402040438086 0x70e0e18040837b 0x66a020c1bf0081 0x67c0bf419b833e) (w 0x6fe0cf82ba82ff 0x3ea0cfc19f04d1 0x50c27740fb9616 0x23ec0ff426986be)))) (q (q (q (w 0x17943a781ec8577 0x6941fd871e83db 0x11ac16a871e86fb 0xdfe4368ca310da) (w 0xdfc23287dd0e3d 0xdf41bf415582aa 0xa220aac1550df2 0x223a072c0e5003a)) (q (w 0x16ac68a437d88ca 0x11441ef83888727 0xec664b864e873f 0x2b6c1d5c3ab08c5) (w 0x13b4275838b0b76 0x2b6c2d783aa8783 0xe2c1c78af90782 0x2bf427e438f89da))) (q (q (w 0xc34280f3077a 0x1ba001c0a7006e 0xc0e484c10832 0x2e4450883e309aa) (w 0x186c33286bd1326 0x3a401b8671151e 0x29c23e83130cee 0x424481861a8007)) (q (w 0x3a401b80030ce2 0xe05383130cee 0x6c14185ab08a5 0xe3200dc01d003e) (w 0x41c344892b122a 0x19dc074801b0006 0xd1434340038626 0x614020401b866e)))))) (q (q (q (q (q (w 0x29e54b89fb04c6 0x193c50d83370d8a 0x41e0b082e710a6 0xf8c62b856b0c49) (w 0x1b2405341099722 0x41c3b781090e0a 0xcdc074805502c2 0xb9c429864f1436)) (q (w 0x23a44c98108814f 0x1732083c6b50d7a 0x22c44b0881507c6 0x41c1448653014e) (w 0x290c3278a1b066e 0x24643b98108814f 0x21da083c6c30d92 0x29a084c00708d2))) (q (q (w 0x27ec0c681091582 0x9b417a82b5020e 0xbc45328337054a 0x1b2416840a785be) (w 0xeec62b87050dfa 0x29c08280f3077a 0x299419b86830036 0x130200dc2df05e2)) (q (w 0x1be333806f0126 0x41403783dd098d 0x1c1448c868d0e2e 0x6c2d182cb089e) (w 0x6e34182f101d2 0x28444fd85a319ad 0x19d448c88cd11d2 0x299419b801b0cee)))) (q (q (q (w 0xb7c06180cd1262 0x261c399401b85e2 0xa037c26d1712 0x2c5200dc0c90036) (w 0x2fc42d188e90e42 0xe0c33a867d05e2 0x38c58f88d11552 0x9b4037801b105a)) (q (w 0x29e15783648127 0x3ce12c824d03c9 0x3c2082c91112b9 0x2b2407180c70182) (w 0x246449089e1045e 0x1b8433e86910cba 0x22a43b9876d0ee2 0xb9416c833110d6))) (q (q (w 0x282060cc771836 0xa22022c0a5008a 0x96408940a184e2 0x3dc267837e81e3) (w 0x41e099813701ea 0x70a084c5610b11 0x844ad413384aa 0x7261708c18831b)) (q (w 0x8ec59683211011 0xcbc2b4893684b3 0x7940b881128507 0x2072023c193008e) (w 0x11c0de41498292 0x440058154808f 0x95c104400b802a 0x13aa008c17300e6))))) (q (q (q (q (w 0x562ea855502e6 0x5ce0fe82030225 0x28c03a808b0139 0x23c005408b808a) (w 0x9b43058182813b 0x29920c1c5e50e9a 0x31c2ed86610352 0x31bc67b41a99596)) (q (w 0x113c22884890042 0x7241a9819883fb 0x462aa80108407 0x1e1a078c17101e1) (w 0x14dc65042cb854a 0x24007815485a3 0xa943d040098026 0x2b245ed400f911e))) (q (q (w 0x1d5c33e80e30ed6 0x2212009c7551242 0xe1c00942f58a26 0x98403581128027) (w 0x7f61bb81fc8643 0x13bc29b83810811 0x13640a1835f09d6 0xa5c159841c868b)) (q (w 0xe0e13c829486cb 0x2921c6c4d904d1 0x29609d807304ae 0x1974144820b08a9) (w 0x82e3a689190eae 0xfd43b58ac90fb5 0x1b544b58bb48757 0x122c2188c8c8777)))) (q (q (q (w 0x2e4544829a877b 0xeee00483ba8783 0xc5e1af83170845 0x1ae21e1c5030a09) (w 0x4541e143c984f2 0xe261c48450879f 0xb3624582cd1919 0x180a1eec67d157d)) (q (w 0x29921efc9bb03ea 0x2a6c32743e3957e 0x1f453243ed9056 0x5fe0ec817e80fb) (w 0x44a204c1430081 0xeb20bcc06902f2 0x274051441d9262 0x99404ec13b0866))) (q (q (w 0x274215800a8847 0x3062132c2650866 0x136418444298be6 0x2762215c5d50a8e) (w 0x89c0e840ab8156 0x89e4d8845083a3 0xcac0d0803f1259 0xa220d0c6c9152e)) (q (w 0x2d7a216c287194a 0x2b1c39f89470832 0x19742c744318656 0x4ec13244338dc2) (w 0x1dcc106827e84cb 0xcac2b58623128e 0x9fe5038430841b 0x2f32218c5c51025)))))))) (q (q (q (q (q (q (q (w 0x9fc292444b8abe 0x120459989670e5e 0x15f443588a90912 0x270416c82e504da) (w 0x1cb439f852484ff 0x9b413f820d0d4a 0x22a42448481107a 0x1e0a106c57d10d6)) (q (w 0x9fe5918aab0846 0x19740718b891261 0x1272211c26d0cfa 0x1204599896712c2) (w 0xb64172832b0912 0x113411c88f8889b 0x21ac454832b1382 0x11a410688b1107a))) (q (q (w 0x1e603c817e841b 0x2e8c52a822b081d 0x12f41a388b1158a 0x22d4450848d0f3e) (w 0x2423f820d0916 0x6e637a81b882ff 0x76408c80f506fd 0x1c9c2a6807510be)) (q (w 0x1d621b899d0276 0x23244d281b91311 0x30619881670182 0x151c128834b0015) (w 0x2264559868b0373 0x192c3c184370182 0x178460d833105ae 0xcbc32a40c1873a)))) (q (q (q (w 0x192c24382e51696 0x59c120859300be 0x4ec19f800a83b3 0x267459183a300ea) (w 0x1bb453640758012 0x7645a585210832 0x1efc03a878300be 0x15f443588a90182)) (q (w 0x1224240817f1142 0x122c45a848d0f3e 0x83202fc47f041a 0x299203ac05f1a26) (w 0x111c11a877307ba 0xb9416c8a0716b2 0x1e407540c19836 0x281c25740798716))) (q (q (w 0x23a44bf8429189e 0x2e0414086d90db6 0x151c03c872707f2 0x11fc28888990d16) (w 0x3043df899d1646 0x22a443584810912 0x22d402f848d0f3e 0x11a403a820d0916)) (q (w 0x1d62a8888480bf 0x4203cc4651105 0x11944464011863a 0x215202fc46900be) (w 0xada060c8470916 0x24186813d11f6 0x19f449083aa82ff 0x10b20ecc7730ee2))))) (q (q (q (q (w 0x1c8419b820d8cba 0x8ae13684c5158e 0x186c0e482f312cd 0x4f41a08368846b) (w 0x90653b87be8473 0x792140c5610455 0x156a046c08d03aa 0x7417d80e915da)) (q (w 0x186c4ad814b03de 0x41a00ec6d10d2e 0x24c40f3801911f6 0x156c07186ab017e) (w 0x2334474867b01aa 0x7435a86bb0d7a 0x2409e826d0ac2 0x640b68ada8033))) (q (q (w 0x107c3528a6d0f06 0x22a44298281082e 0x22c43cf85ff10d6 0x6653b87bf09b6) (w 0x2b6c0ca88fb125d 0x29540dd8411002a 0x4f45d184d90b3e 0x64450401d8012)) (q (w 0x214c53b87bf003a 0x1e7c244848100be 0x20f4234888d091a 0x108c536401988d2) (w 0x8ac26285630e42 0x63c052808c803b 0x1e0c555826115e6 0x2409e8415083e)))) (q (q (q (w 0x29dc3df801d011b 0x12042ff886b1152 0x214c246879f0912 0x226444688b100be) (w 0x662348019107a 0x93c54080710179 0x2dec1b181dd03aa 0x76004813d062a)) (q (w 0x4b405e802305fd 0x2a04039811901ea 0x1e0c00e834111f6 0x31cc3df813d1936) (w 0x1e7c18a847f14ee 0x20f40048853091a 0x223402f88b10032 0x29dc41e401988d2))) (q (q (w 0xaec0bf40238f7e 0x1c6004830d062a 0x11fc00c89110046 0x214c446848d0f3e) (w 0x223406f805f08d2 0xbcc5f8401988d2 0x6623280188047 0x2ac202fc5650799)) (q (w 0x6a05ec1bb1746 0x19f407480e300b6 0x5043c18ce70e42 0x6422b8a770f7e) (w 0x38a06fc86b1152 0x1c84621867d0036 0x1e7c06f88b081eb 0x4d423082d281bf)))))) (q (q (q (q (q (w 0x104447d81e5026e 0x542588adb032a 0x13642cf8a551746 0xe742f088990d16) (w 0x10f455441198012 0x6e03780930036 0x37c53b87bf0232 0x21ac454801908ae)) (q (w 0x22d2037c88d0f3e 0x1e7c446806f0e6e 0x15840d8406f907a 0x223445880190127) (w 0x2322037c06f1142 0x117c32e88e9085a 0x12fc2d187210e2a 0xd1c081826d1266))) (q (q (w 0x1efc04680191152 0x22342ff88b114ee 0x3206fc83d00de 0x1c5c62188d315ee) (w 0x294683400d95de 0x107c3c18aab04c2 0x1efc09e800d082a 0x243ec82d70202)) (q (w 0x22d403780190c76 0x20f444688b101be 0x226420a8c2e801b 0x21ac07a801b098e) (w 0x98c22b80191152 0x10141a389110f3e 0x223441e826d0f3e 0x1343f2401b801a)))) (q (q (q (w 0xda439388fb0a9e 0x98c09e899d0472 0x135c1a38911062a 0x904004801b001a) (w 0x26f430d400d907a 0x130c62189308037 0x2732037ca65117e 0x21ac454806f066e)) (q (w 0x17b400d82f305c2 0x3445a8019111a 0xb841798a64801b 0x36006883c8037) (w 0x214c037c01918b9 0x339a052c88d001a 0x25ec03089190e2e 0x198c32880d90002))) (q (q (w 0xe1c39c4001806e 0x53c36d897f1232 0x3a407180370002 0xcc45674001917a) (w 0x1ce2000c00101b3 0x37e38b8c431232 0x115c45880a50001 0x214c43588a90032)) (q (w 0x130a000c88d001a 0x296173801908fa 0x37c26140f590a6 0x22f407180e900ae) (w 0x115c08f899d04fe 0x317c45a886b0032 0x3643df406f80de 0x214c00c806f01b3))))) (q (q (q (q (w 0x223400080f50f3e 0x19dc0714001801a 0x2ac2001c3130006 0xa2444c81611a3a) (w 0x11542d58381186a 0x22d44bf8919089e 0x3600c8a1911b2 0x25fc48c8a2b1869)) (q (w 0x223400688b080df 0xde436087a4801b 0x2b6c639808f084e 0x267418a81470e4e) (w 0x31cc00e40df8012 0x37c253842f04b6 0x37e0048783028e 0x1c8419d85ab0419))) (q (q (w 0x1efc2618acf16b6 0x6401488a901be 0x343cf888d1162 0x37e2ff800110a6) (w 0x3d60048c730601 0x10fc06389191139 0x1c5c6218b790a76 0x76446b8b5b117e)) (q (w 0x136c07a87bf0986 0x22d431d85ed158a 0x1e0c43588a901be 0x223445880190052) (w 0x4429800d0f3e 0xb9c299832c801b 0x1cc116819e818f 0x104c42781370146)))) (q (q (q (w 0x2b6c1cc808f084e 0x1ce004813b0e4e 0x1ca051c16d1589 0x15405180d9133a) (w 0x22f407180e9017e 0x1e0c62f88b5068e 0x2234063879f0052 0x3400080191162)) (q (w 0x246398a04801b 0x1e0c03783b880e7 0xb5c0af80731132 0x22a422b811f0006) (w 0x2444429801910d6 0x444688d9116a 0xbc41f14003801a 0x11f419a833b0cfa))) (q (q (w 0x1efc2618a8b0e42 0x21ac45480190006 0x22340528001111a 0x1ce33e87308007) (w 0x180c2d586110245 0x2464469844f08aa 0x1bc50c40a392fe 0x6418a815f1132)) (q (w 0x1c5c03780a2814b 0x1f6417984c30bda 0x246452280a2818f 0x29406388b48147) (w 0x15f4000801910a6 0xc3cf888d001a 0x2964e0883c8007 0x10e41448161071d))))))) (q (q (q (q (q (q (w 0x25fc48c844f0b56 0x24c441e40c78032 0x290456f80e314ca 0x21ac45486db0cee) (w 0x37e05282d905ca 0x1bc44c8547018d 0x6462f88b501be 0x64006800301b2)) (q (w 0x62328001111a 0x23ea001c00903c9 0x2451b400d8012 0x31e00489c48033) (w 0x2d0a06cc00910e1 0x241cc40df8012 0x4060048b7a81eb 0x170a08cc0090805))) (q (q (w 0x2412f412d8012 0x52e0048204826b 0xb020bfc0091081 0x240ff418f8012) (w 0x756004825a833f 0xed20eec00907b5 0x2415441e58012 0x816004896a83ff)) (q (w 0x522083c009020d 0x2407941498012 0x26004804681e7 0x4f412a800d06cd) (w 0x11a400040478032 0x6f43a181128003 0x8ae3e488b4841b 0x197422c422d8002)))) (q (q (q (w 0x183c5a3823517e2 0x22a4435883d0bda 0x121424a800110fe 0x8e61ca86e2846b) (w 0x443f843b046a 0x8c5cb42358bda 0x10ec2f6826d168e 0x21ac5368157107a)) (q (w 0x443f84db1152 0x25d4687845a8047 0x8c2b1846f0ede 0x443f843b092a) (w 0x278c49b40239162 0xbcc02f8bf11876 0x12542f6802d05c2 0x443f88a910d6))) (q (q (w 0xb645888990a72 0x344016856308cd 0x443f8023107a 0x1214458822d046a) (w 0xf4443f4023845a 0x2ea428080fa805b 0x1d94303883d05e6 0x1bf44c986c911d2)) (q (w 0x21ac21d844f0e0a 0x22c4011800110fe 0x12a202fc22d0bda 0x443f805f0a76) (w 0x8b42f688b10046 0x3b40b487ca80bf 0xc3c36986810c8e 0xb2406880cf067a))))) (q (q (q (q (w 0x13ec5ab88c1043a 0x232c474847114e2 0x21ac3b3875d0cba 0x21fc22085ed1152) (w 0x87418740cf8002 0x232c47484fb1182 0x17b4067860681db 0x34407686fc819f)) (q (w 0xb8417989bf089e 0x22a402f8441019e 0x8b4011800110fe 0x8e011822d13ae) (w 0x20f202fc70908b5 0x33e000887f03c2 0x3441b482d71789 0x21fc01182630c72))) (q (q (w 0xc7c5a340ed8002 0x441e887f01da 0x25fc1fb879e81db 0x1abc63986c302fe) (w 0x86431c88b501da 0x2284067888d1202 0x9b408f88530046 0x443f883d01a2)) (q (w 0x524088800c81db 0x167402685710e4e 0x1c040bf8c7304c6 0x10d431c86a90f3e) (w 0xbc45a80cf111a 0x21fc41e826d01da 0x262c42980230002 0x292011c00110fe)))) (q (q (q (w 0x8e011822d05d2 0x640238249018d 0x29612a80028033 0x4b2063c00d020d) (w 0x8a409c40cf810e 0x9b4084828681db 0x41e235802281f7 0x2a012c0251101)) (q (w 0xad40124109884e 0x47e00080230223 0x1a6034806502a9 0x21ca096c6e50005) (w 0x3e408f413998be 0x8c000800710ee 0xc8c0a4c00110e6 0x10ec11c8ce282af))) (q (q (w 0xb8417989bf0bda 0x3442f680fb0c1e 0x1c442888710b6 0x8c0a481571062) (w 0xf5c23c80fb823e 0x3ec08f85ff1116 0x401840fb820e 0x4e2018c02301f6)) (q (w 0x8c012803108d6 0x57407d40018002 0x31442340318046 0xc400082b501f6) (w 0x7844144031820e 0xc43198635108e 0xc600080fb0046 0x317c0118b9919dd)))))) (q (q (q (q (q (w 0x60188001056a 0x1c92011c03502a9 0x160c0004031869a 0x7340c88be8818b) (w 0x1b2c32382fb0d36 0x20ac0a684970186 0x222420e40fb83de 0x2083c82b14ca)) (q (w 0xfc444411f904a 0x2df44ab820f007f 0x1b844d9832b141e 0x1d2c47487570d92) (w 0x228a09cc0010bca 0x86442241498a86 0x2f3c06181a082af 0x72403e415d8d92))) (q (q (w 0xa2a03ec65d0cfa 0x22020a8cc1902a2 0x924052415782ae 0x223c2158882814b) (w 0x5fe062883e82d3 0x7c40e4830f1181 0x234c3ab865d0323 0x17943a588e90e9a)) (q (w 0x14a423741a18002 0x786655800a839b 0x8a613687070f9d 0x7a617281e91795) (w 0x4b203ac0751145 0x4f426c8015001a 0x20fc3c787ab1066 0x9bc16f8286845b)))) (q (q (q (w 0x55e0ab8872846b 0x283a11cc55f03a1 0x3ea01fc32b007e 0x33423f88910e66) (w 0xb5c0a6807102be 0xa94412895b0f32 0x93e03582648483 0xdea12ac99f0001)) (q (w 0x1a3c22884550912 0x19f4364840b031a 0x1d3448c87570cba 0x42f2874b11d2) (w 0x97e152800084b7 0x146412a825b1069 0x212c10c88850002 0x2ea412087b684cb))) (q (q (w 0x11e441a862f04da 0x212c10c888504ca 0x24643ab865d0d92 0x228c00085e50e9a) (w 0x28405481fc8483 0xdc1c3867104e2 0x38c074813903fb 0x1d409cc3e906d6)) (q (w 0x197433e82550482 0x17943a689190eae 0x146412d40758002 0x124408542418002) (w 0xc11682bd0986 0x157c20883f9081a 0x6ec4148015032a 0x1d6426c8a551746))))) (q (q (q (q (w 0x23a412a825f0482 0x17943aa89210e96 0x5600085190afa 0x146400a825b107d) (w 0x2a00ac00104aa 0x11fc038410b809a 0x1e5c3da84550c5e 0x3ec117818d1092)) (q (w 0x20944ad814d019a 0x1b241368ba904be 0x19743a689190856 0x6ee00085e50eae) (w 0x188c24885a50859 0x1eac588855f0c3a 0x13415f80710ec2 0x98c317878f18ce))) (q (q (w 0x1d2c47487570cba 0x97c414804d88f2 0x11e400085e50376 0x2e8c2d18b3680e3) (w 0x8bc0c6889b08a2 0x256c0a680cd01f6 0x20fc136825f104a 0x1974364801500e2)) (q (w 0x23a43a689190eae 0x1d400085e50e96 0x38c0fe80e8802b 0x95409c801480e3) (w 0x24643ab865d0cfa 0x5600085e50e9a 0x19f436485b30815 0x42f287570cba)))) (q (q (q (w 0x6ee2328830831b 0x412a8519031a 0x5a410c8848831b 0x38c066810682d3) (w 0x1d845888239046a 0x11542d1847f08be 0x5a411784e308a2 0x10ac412895b05ae)) (q (w 0x1d5c32e867d0d92 0x1d2c474874d1232 0x6ec63680010bca 0x5a61be818d08f2) (w 0xcac5078185135d 0x1d2c47487570d92 0x1a4c3f98350831b 0x1841c98cf7048a))) (q (q (w 0x3a43318037070e 0x19f4370814f01c6 0x19741b5874d1232 0x18600085e50eae) (w 0xdda0a7c0010a32 0x6a433880a10152 0xdac07180e9006e 0x10ac03c80a1845e)) (q (w 0x53c41f82551076 0x541ce8169031a 0x197433e86e100ea 0x17943a689190eae) (w 0x11e200acb7d0002 0x8bc43a825b0856 0x256c0a680cd01f6 0x20bc136811f054a))))))))) (q (q (q (q (q (q (q (q (w 0x220443b887904aa 0x1d5c32e86c9002a 0x42f2874d1232 0x19f432e89190272) (w 0x9542f287570e9a 0x1d6000801510f2 0xcac01f820f06a1 0x21f201fc36b10f2)) (q (w 0x21e426d80ef00c2 0x184050887480c3 0x197448c88e9007e 0x1d2c37086c90cfa) (w 0x9542f287570e9a 0x55c439800110f2 0x5600a888100ea 0x5600a802f02fd))) (q (q (w 0x44a981ef0c35 0xfe00085e512e6 0x10340964061906a 0x2e8c25881950822) (w 0xe742f084d914aa 0x1e601f801480eb 0x21741c08d1d1065 0xbc4145816102d6)) (q (w 0x17943ab865d0e9a 0x1d43ac40a18002 0x134006813d0afa 0x72c0f388290f56) (w 0x13203ac78f0002 0x1d5c32e88290026 0xf64519874d1232 0x42f287551242)))) (q (q (q (w 0x42f281cb00ea 0x6ec12a80610142 0x179421987568027 0x1e400a80130002) (w 0x4c01f883e8027 0x1e46384013802a 0x5fc44040158026 0x572009c013002a)) (q (w 0x20ac136865d0c22 0x254c0d78a32802b 0x20d4026c0130002 0x1d628f800080c3) (w 0x7203cc42f0211 0xe0468e401d83aa 0x28d422a883302c2 0x1be3a6891900de))) (q (q (w 0x764ce80790039 0x10841fe849114c9 0x2b9c26283ab157e 0x1224240801d0f56) (w 0x1de4541806f08fe 0x31cc414878f1812 0x19f422b8b7d0bc6 0x24843a588e90eae)) (q (w 0x1d3448c8bb90eaa 0x4da00ec0010bca 0x2e8c15c8411096e 0x6ec12f801c80df) (w 0x30d41ec8388803b 0xdc23b82710152 0x246432e8ba51466 0x2b7c3aa89210e9a))))) (q (q (q (q (w 0x1b841b686e90cfa 0x28600085e50eae 0x3ee2ea8c510371 0x2ee422b8b7d0141) (w 0x1340308013003a 0x42f2874d1232 0x20ca00ec04d0376 0x1d423c842b0a3a)) (q (w 0x247203ac0011232 0x197403a82e50476 0x179403087570e9a 0x7402680130002) (w 0x3fc40c889a803b 0x22b4437895b16ba 0x17943ab865d0d92 0x4c451883f0002))) (q (q (w 0x15b4006401d803a 0x1df415e84d90202 0xb5c648816110ea 0x256c1528b5d1812) (w 0x21140ab87b1104a 0x5454b8ba918e6 0xbc43c80130bc6 0x19f4364801d0292)) (q (w 0x42f287570cba 0x4c00e8c708027 0x4c00e830a8027 0x5628980008027) (w 0x33406185b3183d 0x40718235007e 0x54009401d9056 0x74427c89fa809b)))) (q (q (q (w 0x74412803f085a 0x23a406a865d0cfa 0x1b2413687530e96 0x4c00085e50eae) (w 0xb5c0af8926803b 0x11e400e884d104a 0x760098001002a 0x13d4633815f1839)) (q (w 0x27201fc4790002 0xb5c1a14061933a 0x151c143820b0612 0x143c59d83930baa) (w 0x38c0748387006e 0x13423c825f007e 0x1d5c32e867d09ea 0x4c2f2874d1232))) (q (q (w 0x2df200ec01d0002 0xb64114403f856a 0xcac5e781e9069e 0x77c2d9882b16fa) (w 0x197433e86c90dc2 0x13600085e50eae 0xe5c15a8bb900e1 0x1d5c32e867d1772)) (q (w 0x1342f2874d1232 0xfc0008013003a 0x7428b8012803b 0x32bc144401d8002) (w 0x2a41cf403f8726 0x1a5c54786e90762 0xe1c01b803f0d26 0x246401fc0e301d2)))))) (q (q (q (q (q (w 0x1d5c3a6867d0cba 0x4c000850f0bca 0xad45cf885a809b 0x1c428b804c80e3) (w 0x760008013003a 0x132038cae102a9 0x4c28b801d10de 0x9f403840138002)) (q (w 0x22a00ec14104ce 0x136570815500c6 0xeb2038c07901b2 0x41c03e89310072) (w 0x186c00d81c90d92 0x2de4091401b8cba 0xb34385802106e2 0x323406b843d08aa))) (q (q (w 0x7c45be85b50916 0x24643ab865d0bda 0x1d2c474874d11a6 0x8600080130bca) (w 0x23a40e6821d0321 0x19743a688d30e96 0x31400085e50eae 0x400980210136)) (q (w 0x302c12a81ec8043 0x1d344698021068e 0x8600080130bca 0x7201cc9311749) (w 0x1c2c1b7401d886e 0x35c1668455087a 0x234c24585b5191a 0x43a689191772)))) (q (q (q (w 0x1d5c32e81f1002a 0x1d2c474882111a6 0x17943a680130bda 0x7c2010c0010042) (w 0x1d3446987570cba 0x1f647180e480eb 0x17b42d9845f0035 0x1d5c33e80750e96)) (q (w 0x1eea00dc0010bca 0xe1c027867104e2 0x28cc01b801b007e 0x19f42f68255174a) (w 0x1d3448c87570cba 0x6e00080130bca 0xde43982851089 0x60c671856708dd))) (q (q (w 0x1d43a9826d01aa 0x7243a588e90d92 0x24645dc87570cba 0x5400085e50e9a) (w 0x42f180370376 0x5601080130036 0x42f281ad0e95 0x4c00085830342)) (q (w 0x10ec27b401b802a 0x6c00085e50e96 0x2d9a00ac013002a 0x400a8887034a) (w 0xac441840158042 0x6e00a802114ee 0x1aac327803b01cd 0x2c2c478807d007a))))) (q (q (q (q (w 0xdd422183350676 0x17b460b88c10b56 0x1d34469865d0196 0x232c3ab867d11d2) (w 0x6c00085e50e96 0x54200ac013002a 0xd3457887510162 0x197437082e90bda)) (q (w 0x302c3a588e90eae 0xd1c2f2874d11a6 0x22ac0d9401b8002 0x197403a82870b56) (w 0x1d2c47485ed1196 0x417485e50eae 0x8600980150036 0xdac03a850f06a5))) (q (q (w 0x1d5c47482830cba 0x234c4e483e50e96 0xba415085e50e9a 0x54010801b0002) (w 0xd340a8401b8026 0x2174474828b09ca 0x2df4370865d0332 0x1d5c3a6874b00ea)) (q (w 0x417485e50162 0x5600d8013002a 0xd340b3851f0405 0x1b8432e88e90516) (w 0x1d5c3a6874b00ea 0x42f289d7092a 0x144422401b85d2 0x5400d84650043)))) (q (q (q (w 0x200dc0010026 0x302421040378a3a 0x281c5d188848077 0x121424a846f0abe) (w 0xf62f2874b11d2 0x59421e8b7906e1 0x113c22a80a30a76 0x220c01e8a0d146a)) (q (w 0x21cc01b80750392 0x23a446987570cba 0x1d3448c8bb90e96 0xde5be80010bca) (w 0x123c241855d0075 0xdc2c384c50a3e 0x19f400a8bb916fa 0x23a43a689190eae))) (q (q (w 0x17943aa89210e96 0x6e00080130036 0x225403a82e90061 0x1d5c32e867d0dc2) (w 0x42f2874b11d2 0xc410e81a08063 0x1d2c47481cd0346 0x305a018c0010bca)) (q (w 0x1d2c46580310876 0x232c5dd80010bca 0x6c00085e50e96 0x132000c0150026) (w 0xb5c62d401380f2 0xca00ac2150692 0x41e4401b8a32 0xa019c0030063))))))) (q (q (q (q (q (q (w 0x56400140378492 0xf61cd84ea8077 0x98c089805517d9 0xfe00082af0286) (w 0x3444158a911485 0xd7c5f28ca0809b 0x1704589804f8002 0xb4457a407593b2)) (q (w 0x7e40b9803c80fb 0x40a1811306be 0x6145398408807b 0xa945e182fd17d2) (w 0xd3c11988fd03d6 0x1b84195895716fa 0x17943ab867d0d92 0x1704027408b8002))) (q (q (w 0x50c2a389d90636 0x1a845a7804f8002 0x1d5448c89210986 0x22e04585e50e9a) (w 0x2a04dc063021d 0x2e8c12885710066 0x62c58a82128067 0x2cb412c82c50ab6)) (q (w 0xcac5be8957069e 0x84456f83ed0e76 0x1b2433e88e91242 0x1d5c3a587550dc2) (w 0xfec045857d0bca 0xd426a863c813b 0x10c42f58365162a 0x122418d85470c32)))) (q (q (q (w 0x11fc3508b4f091a 0x20dc415835f09b6 0x2b7c26180011592 0x19f448c88e91242) (w 0x1d5c3a6874b0eaa 0x22c0df809d0bca 0xeea045c3fb068e 0x154c05c800b096e)) (q (w 0x31344c083cb0b72 0xe9c4ce831b06e6 0x89401d409d8002 0x2a540478327004e) (w 0x4409d80f500f2 0xd7c4ce80b3094e 0x46000806b0286 0x7ac2458c5505f9))) (q (q (w 0xa9447e85870002 0xcac5be8957069e 0x23a43ab86c90dc2 0x2d3a013c5e50e96) (w 0x12f423f86a1013a 0xd1c32081430986 0xe5c3d584bd105e 0x17943aa8921106e)) (q (w 0x20ac1fd808b004e 0x9c41d851f0002 0x3201dc3fb0116 0x4f41b1839b09e6) (w 0x1f041578263078a 0x40a18855001e 0x7fc02787908117 0x12f4245848d0116))))) (q (q (q (q (w 0xec2f2874d1232 0x246403e40a18002 0x22a03ec5e50e9a 0x1e42045c4bd054a) (w 0x22c0ff804f054a 0x24640a180a100fa 0x27ac01d85e50e9a 0x743c2404f8002)) (q (w 0x122c4f587c11812 0x126c18587c1074e 0x122c4f584bd0182 0x287c097401d8002) (w 0x18842af831f0462 0x1dec3ba8135095e 0x55408c8c090122 0xacc1d3817b015a))) (q (q (w 0x6fc3c88295052e 0x17e431788450f5a 0x1864218895d0bd6 0x123400e85471322) (w 0x197433e835f08fe 0x23a415189eb0eae 0x17943a689190e96 0x161c000804f0076)) (q (w 0x13e17c8620803b 0x50c157839b0779 0x55203ec00106be 0x408a8445070a) (w 0x745a785868117 0xec00e882903fe 0x40e7401d8002 0xbe42bf8b7e8123)))) (q (q (q (w 0xa941508af50a7a 0x2134060885510a2 0x1f02050c001097a 0xabc08a801900fa) (w 0xb5c03e40a38002 0x28c00785ed0622 0x17943a6891913d6 0x7405084bd0c76)) (q (w 0x740ad407d8076 0x1e4203ec07d0076 0x19bc32087ad013a 0x40a180088143) (w 0x28c0bc81548147 0x9e440880030492 0xabc14a85c504f6 0x11fc24689910142))) (q (q (w 0x40a184bd06be 0x2fbc25b80108147 0x339c05087910ef6 0x19bc42887ad054a) (w 0x2860008143097a 0xe6c22a838104d1 0x28c050856f055e 0x2464000814313d6)) (q (w 0x17943aa89210e9a 0xec00e807d02b6 0x44c01e803680fb 0xf3c14a806504f2) (w 0xabc0a1835f022a 0xe3445c40a18002 0x2843c788150702 0xabc1908779083e)))))) (q (q (q (q (q (w 0x20a400e883b0286 0xee000807d0076 0xe9c4ce809100e1 0xea051c001027a) (w 0x7403e883b0a3e 0x151c18d80aa803b 0xd7c23f848b116a 0x328201dc0010286)) (q (w 0x1f648c88d313d2 0xabc054c39b1445 0x17b44e88853022a 0x22c401d814306be) (w 0x19404540ab8002 0xd7c13182af0226 0x1efa045c0010286 0x27642e38329071e))) (q (q (w 0xad445a887f0a8e 0xec04588530156 0xee00088b10286 0x94c0448b230135) (w 0x55432581190f06 0x12ec14a840102f6 0x185c30c84310656 0x151c18d84730696)) (q (w 0xd7c23f848b116a 0x1b3459440898002 0x2a204dc3af05da 0x26a054c00106be) (w 0xd1c0df80891152 0x7441e88b10076 0x8441f682588137 0x1b84364867d12ae)))) (q (q (q (w 0x62c26187211886 0xc6c45480fb1142 0xad445a887f0002 0xd1c0df80890136) (w 0x7441e803b1162 0x122c08288b48077 0x454261808988fe 0x26e00088b110a6)) (q (w 0x180c30381f5009d 0x22408188a90bda 0x22d44588853022a 0x1c54474871711a6) (w 0x7441e803b0136 0x4540af404f8002 0xec429804f0002 0xe3a01dc01d1162))) (q (q (w 0x22d42a389d90b8e 0x61c43f814313a2 0x13fa027c0011162 0x1b2433e87f11586) (w 0x2a843908c430dc2 0x1efc19588a9009e 0x7fa027c48d0652 0x2bc07640898002)) (q (w 0x1a410d819d15f2 0x2b6c26c83a500ca 0x288c08981bd02f2 0x50c13182af01d6) (w 0x404488b506be 0x2c07e80028137 0x295461285490a96 0x10dc193894b0336))))) (q (q (q (q (w 0x1e0c133814104fa 0x12ac0748c0900aa 0x1e7c02788530112 0x74458882b107a) (w 0x26c03984bd0076 0x22445a81770bda 0x13c429848d1162 0xb5443f882b107a)) (q (w 0xee00e803b0f3e 0x38a027cb9910fd 0x2743df80c903f6 0x190423f848b116a) (w 0x214c662887f097a 0x5b456d801080e7 0x460008143013a 0x17242e381f70775))) (q (q (w 0x41d3835f0b76 0x444e688b48137 0xca437f87bf0f06 0x15f4320814300e6) (w 0xcac662887f097a 0x8fa008c00110a6 0x7c1fa8b910cb2 0x30c06686611886)) (q (w 0x1ce24680e301d2 0x1b7c39083f5047d 0x1ce039867b0cfa 0x1bfc03984170939) (w 0x2b04008879f091a 0x4645488530656 0xb5c2b786091169 0x9a4276839b0a6e)))) (q (q (q (w 0x24644698b910702 0x12343c18ce70e2e 0x284157879f0642 0x4400081430afa) (w 0xec00e883d1056 0x30fc56f86448023 0x23a432489211586 0x1b7436f8035119a)) (q (w 0x255c56083c30db2 0xd1c121832b037e 0xec2be88a91056 0x1ce000801d107a) (w 0x76433a88cd12f1 0x1e0a04ec0c901c6 0x2743df80a31936 0x1cc429857d1152))) (q (q (w 0xad445a887f0636 0x4401d883d1056 0x4aa051c001003a 0x20f4195807305ae) (w 0xda2039c01d0916 0x340aa8af9019e 0xe9c08a817b02fa 0x1c2055c0010276)) (q (w 0x170404d8017096a 0x409d83a7022a 0x21fc3c180ab1446 0x2742c080290f7e) (w 0x20f4454882b06be 0x17fc31d85ed0916 0x214c25e803b0afa 0x7400880a300e6)))))))) (q (q (q (q (q (q (w 0x2b6c1dd40718002 0xd7c27784490716 0x242c45040738002 0x276454809c8137) (w 0x2e4456f841b06e1 0x24643248921187e 0x1b6c36e86df11d2 0xcac4ab8ac10db2)) (q (w 0x136c42980a38486 0x44038879f1152 0x2ae00e883d0076 0x17242e5827b00e5) (w 0x1ce000857d0b7e 0x41af82011561 0x15542d681a6815b 0x15bc1af800d06b2))) (q (q (w 0x24c45040b18002 0x2be4058806f80de 0xd7c0398295015a 0x5042b7857d097a) (w 0x1efc43f80290f06 0x43cf848d013a 0x3457c806e8127 0x504049817b02fa)) (q (w 0xad445a887f0156 0x1efc01487830afa 0x1c43cf848d013a 0x20ac41e803b0022) (w 0x2f2037c001003a 0x23e2be8131011e 0x310c2b1818909a9 0x2d045fc8b5b07aa)))) (q (q (q (w 0x24e24688a915b6 0x2be405d80af011d 0xd7c03980ad0536 0x2743df80290f06) (w 0x1ce000879f091a 0x36404380b502a9 0x3457c8369026e 0x1cc0bd817d0522)) (q (w 0xa43c181dd0282 0x1e7c246809d0f7e 0xb5c02c40298002 0x17b431d80930052) (w 0x2743df857d097a 0x28c42985ff091a 0x1bc26d88a90f3e 0x44038882b107a))) (q (q (w 0x20f4027801d0076 0x11a40124011803a 0xe0a00ec011056a 0x2742014c001060a) (w 0x2e34422403b8916 0x1b401d848b08d2 0x16616b80a8809f 0x20ba037c4690021)) (q (w 0x44027806f05aa 0x1641d7401d803a 0x50c054404f8bda 0x140c0b1406f8002) (w 0x40a180650766 0x94245804e80e3 0x884001404f998a 0x1c4089803d0382))))) (q (q (q (q (w 0x40a1835f0052 0x50c021804e807b 0x13e000801108d2 0x18e031806702a9) (w 0x13e00e8515009d 0x11a40278cc510ed 0x442027c011000e 0x74033c46901f2)) (q (w 0x440278007106a 0x4544778798809f 0x1bc4258a3905ae 0x44424585ed00ce) (w 0x74027800708d2 0x13e00080110086 0x11a4088858110ed 0x4402780070a2a))) (q (q (w 0x414a4011803a 0x13e000829a803b 0xd52033c0010525 0x414840718002) (w 0x21e000827a80e7 0xd7a047c00106b9 0x418340938002 0x28e000856e813b)) (q (w 0xd82054c0010635 0x41b940ab8002 0x2be000839a815b 0xbf2058c001074d) (w 0x401540b38002 0x2d600082b28057 0x11ca05ec001080d 0x422440c38002)))) (q (q (q (w 0x32e00082f8818b 0xea2067c0010445 0x43ad40d58002 0x366000850681af) (w 0x5a05bc001016d 0x408a40178002 0x3ae000850281cb 0x79205cc0010171)) (q (w 0x413440ed8002 0x10e000804281f3 0xaba07dc0010285 0x40ba40fd8002) (w 0x406000811681ff 0x29a082c00102e1 0x407840a78002 0x26000800881e3))) (q (q (w 0xc5a083c0010689 0x41e041098002 0x3542b880028003 0x3ec03a40d581b2) (w 0x1d3448c87570dc2 0x145c19585470bca 0x1d4044884680eb 0x2f0c44740758022)) (q (w 0x226008888b00ea 0x1e5424c80590c0d 0x145c07d80fd0116 0x223c2f68089108e) (w 0x1d34469888b00ea 0x2a02cc0110bca 0x17e4018861907d6 0x17845eb80d5013a)))))) (q (q (q (q (w 0x223c439854718a2 0x13640088093056a 0x136404980328063 0x22142f08c5101b2) (w 0xce008888b00b2 0x40400080230099 0x39423f826b00ba 0x35c1638a6d007e)) (q (w 0x1e543d989df066e 0x14c40f18a71108e 0x76c21d870d1156 0xcc43980d1038e) (w 0x16444280310bda 0x246446988cb11d2 0x1d5c3a6874b0cfa 0x20ac04984db0bca))) (q (q (w 0x8e008888b110e 0x8c018c4691119 0x8e00883030022 0x17b403e403388ca) (w 0x13605c8154807f 0xc2a017c02f01dd 0xcc011802f1786 0xbe017830a80b3)) (q (w 0x164017846b07c1 0x3b2017c0230066 0x694010405981fa 0x1f623583f080eb) (w 0x15602a84991401 0x34408982c30876 0x3f4131808b10fe 0x86418580fb08d6)))) (w 0x113 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,73752592410659409079017605),(1,12483674284),(3,2040039),(4,6863017554519419576360),(5,14631420108),(6,106115691282591),(7,1135030261869674617),(8,1876065),(9,72543592750015393731592337),(10,96723400707162850021875767),(11,1126006022265364637),(12,9445602261633114284072),(13,131954348335205),(14,1098981675520901284),(16,1013427572023410752),(17,125909114683447),(18,136903559970902),(19,544988886997671991),(20,1098981125764972701),(21,125350835830825),(22,15238127624599632805943),(23,1085493411794395191),(24,123159731699808),(25,125908510703671),(27,869296994543566888),(28,1787995576949202948),(29,68725986828343),(30,1080989816999616552),(31,1878126949701754972),(32,792724804889280552),(33,16711622696),(34,7674638256168252833927),(35,77378373745326614755123240),(36,15385845623650324807758),(38,86321663197318),(39,1098981675118133396),(40,1013427576855535702),(41,7932847631706153353351),(42,617061873929658390),(44,1085491218207727656),(46,153934379532293),(47,228704257720342),(48,5132046381810245613093093396062344),(49,9799082121),(50,9195020328),(51,103366442385556),(52,9799016488),(53,9731907624),(54,16711688304),(55,69217939977440294144278568),(56,6936696435076882391180),(57,12416491669),(58,123709420412992),(60,14631444625),(62,123709420994624),(64,9150598493085333971064),(65,77380144655278989489987729),(66,9961593115210722435078),(67,1466515),(68,596756318240724939622110912552),(69,1085493417230966824),(70,42041865882172585853152638049442209832),(71,2072821),(72,1139516821147476125),(73,2007269),(77,74961886867886048046489680),(80,8855468585808661717032),(81,16980123837),(82,106115355779112),(83,9445602264933595480104),(84,16980091037),(85,16442687608),(86,1153060609606779037),(87,124807187726500),(88,118208171581587),(89,37480611392548597035008028),(90,1098981675520901253),(91,10537312403),(92,10537312389),(94,140754468692125),(96,1135030264285339712),(97,139100570230931),(98,15369781381),(99,4503172828855548908593704898429048),(101,3910993503941745279004),(103,4021678473083544256540),(105,391858251249270815),(109,1035951067181654112),(110,1121513962543554646),(111,132504104681649),(112,9150598491985956544632),(114,12953559197),(117,131951932645510),(118,1085491218207932575),(120,1085468676876992552),(121,132503634845736),(122,119861197504711),(124,125909249589288),(125,15369281576),(126,12953526312),(127,11074052136),(128,8117414157133750182035),(130,11611185192),(131,8523427155096078352424),(132,1031422182813835412),(133,9445818460257711128752),(134,3137823),(136,16711860348),(137,828759099466383400),(140,76473561164703735578198173),(144,1008892086827352157),(148,67405731857672160349945996),(153,7121271969902220083240),(165,633898146381280186492880625823),(169,139102583504926),(170,9798992004),(183,53331683106847),(192,136904230830166),(199,74357129242571351646634134),(201,96218475716648),(203,127004801294376),(207,633899355712766039507611148445),(210,15100485719),(213,1008872294812745769),(216,7382769756),(218,97317987590184),(219,101716034101288),(221,14429192246),(225,828759099600601128),(226,123152886399017),(227,15238051002924304703543),(233,8892199939422297325608),(237,22817726493),(240,626470505961059945454511587487),(241,229256362385485),(258,118210855846020),(259,131957302001805),(262,8486331033006531444776),(263,1720545485649223727),(268,16980385985),(271,1013427574372507676),(275,14943393978559127715844),(277,136353804157048),(292,106114751782952),(293,97318524297256),(294,132503030849576),(295,8892312515668482334760),(296,1099010815733571789),(299,97318390079528),(304,106114751537192),(305,132504104607784),(313,767554863178799545422083964932),(315,1080987620459790493),(319,614091105309676972555574247440),(326,633901773896676373164203671724),(327,136903559790678),(332,1117019159479066725),(334,1117016417008484368),(336,68727597662268),(338,8120967197),(346,1015895),(353,1117016417008582684),(357,711654511152472094),(359,227054990114871),(362,794711),(366,5838962717),(369,1711436584052023325),(373,139103255052384),(375,5839003677),(378,1035951067718623328),(389,16913186940),(392,563017031751573564),(396,9445818456957498040431),(404,436899745752342559),(427,277332120254960645426268094510),(456,125358017388676),(479,15053020595190753755202),(483,131956832239737),(489,222108194734179),(495,14020088513051010760749),(499,8892366584155462828206),(500,113945723088179528672485407),(503,8412652155195163213956),(504,1117016417008877632),(505,74962182358064795186700327),(528,277330608654923736974124138512),(536,1139540462862303411),(549,127008022773871),(572,16107044928),(589,138548934877277),(592,117655865131062),(612,139102583390224),(619,1139543210634780829),(627,13134635782615773773860),(645,136353804435542),(653,136353804435576),(685,210014103363639),(709,8523395679381877997718),(731,563017030879035421),(759,68725315739703),(762,508960088569397265),(768,1441214007528054801),(779,1153060608667254972),(806,1751958533056086060),(807,1823994134176776196),(813,1288065231247106062),(816,19948751844240868136501252),(821,3350799),(822,3547409),(825,1153060608666992819),(830,3547417),(831,132506654990502),(840,3547423),(847,17614339990118185811017837992636375046),(848,85768417288246),(853,1819512527466643500),(857,1878068121400131634),(868,3547447),(880,3547457),(882,67102393593621030745907342),(895,4169401060404111065105),(902,5838921759),(916,3416421),(921,186923755470853),(940,131956697145398),(954,725166955476254736),(977,9261373532570748764310),(996,139104865665144),(1009,1153054009516753069),(1011,193520556695569),(1037,1035953273654157408),(1045,67),(1092,262474118076930293647676858374),(1099,58488181990141856741339920216015339537),(1115,68725315715127),(1120,25636610110),(1122,22951944214),(1129,3416445),(1131,563017030879158364),(1134,1720442135448969278),(1135,194067963502614),(1140,3383679),(1150,1396182408629723183),(1152,9150310206077084893214),(1159,136347495620673),(1164,3416405),(1166,66524816048176),(1168,3514721),(1176,1787965339640979460),(1181,210014908719159),(1185,66524816064560),(1186,66526292484151),(1195,175926222970928),(1201,1026943868463743017),(1214,210014305050686),(1221,136350046027863),(1227,1035953269224972318),(1230,1139531116677685405),(1249,18790621189),(1253,1396151622304153638),(1254,68725987049534),(1258,3514711),(1269,8120623135),(1278,67076719607870),(1291,436899745752399932),(1294,8781690632659352674449),(1302,3210102794234831880214),(1310,193521630584849),(1313,1787965337157812228),(1323,153934379532305),(1330,1783483730447679532),(1334,14610298737421724516418),(1341,227053513662486),(1342,227053513662502),(1343,27985150020),(1346,22818627666),(1349,6510067741),(1356,1080989269927862368),(1360,23623114781),(1365,1116968032187777040),(1366,1099010815599329485),(1376,6510305342),(1377,170428463505427),(1378,136354743590953),(1380,23623114843),(1383,6510313534),(1389,9150589481488032718968),(1394,9150242661430939549736),(1396,68725987049532),(1414,25636094011),(1425,1117025213370474616),(1438,193520556679185),(1439,23623344225),(1447,138544975421494),(1453,6510313554),(1470,876630),(1490,991254),(1491,62871263855893024783581320),(1495,9039760383413524357277),(1497,9113547359708362563741),(1504,1080981566434091094),(1505,68727597441079),(1518,8412652158497523302532),(1519,9076879075184429351078),(1524,1396149423549374502),(1535,14831771670),(1543,123709420404822),(1547,188022327492639),(1550,126459139006518),(1561,633901773675279406684966453404),(1567,210014304854078),(1571,97314899763262),(1573,208924121587804),(1580,1396161518579933222),(1582,53332488495159),(1588,14610384314611744227394),(1596,68725315444758),(1655,16710893622),(1669,47831507451921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x31c372804b02a9 0x2ab403d808100e2 0x97400b85c1018a 0x3941b4808301be) (w 0xb0a025c6390126 0x52c025809d98f2 0x34c3df890101da 0x1b443f80d10876)) (q (w 0x864185863900ea 0x13d403e80890316 0xbc01980750022 0x1c1f8404b8046) (w 0x154161407d9096 0x3f4131808b0226 0x15643f843b01f6 0x295c31283190f05))) (q (q (w 0xb3c4ea86750ee2 0x34431c8339182e 0x2045ff84d08113 0x15404487bf1202) (w 0x2284068843b04a2 0x24c21a806d10fe 0x86418585ed0c72 0x44025807500fa)) (q (w 0xbe011802f0066 0x21f40d2846b1161 0x8e011802f0066 0x8c017c0110375) (w 0x1284677883c8067 0x4401180330097 0x61462c84508047 0x8cc3308041003e)))) (q (q (q (w 0x38c4ab80e9019a 0x1804561877f00d6 0x1b84364867d1232 0x20ac2f287570e9a) (w 0x44195802301f6 0x2ea00fc0110062 0x21c2be80a1018a 0x3f40578067003a)) (q (w 0x3ec00f88470146 0x7e00880230126 0x7c019c51f0045 0x8c00f80110356) (w 0xfa00fc011111e 0x211c3a680a10242 0x442be8bc30bca 0xc407d8023003e))) (q (q (w 0x6ac019801f8022 0x7e0088023003e 0x71c3ca80a1108d 0x1794083874b0932) (w 0xbac185887305ea 0x44011857d003e 0xbbc01e87948063 0x44011857d108e)) (q (w 0xb5c037403d8086 0x2843ca849905ba 0xc44468043007a 0x17b4011857d10e6) (w 0x7c00882eb0616 0x7e0118011038a 0x14f4301403188ca 0x193c52186ab18d2))))) (q (q (q (q (w 0x3ec6238040807b 0x1804264806b0656 0x842f287570dc2 0x2a1407c403f834a) (w 0x16ac46e887709b2 0xfc0c289cb0b4a 0xc2c364891911d2 0x2f0c3ab874d0e96)) (q (w 0x694010832b0bca 0x86018801f0046 0xfe18581110f91 0x10e2be80a10139) (w 0x34402185ef10a5 0x84018803f10fe 0x7c2358023003e 0x21fa019c0330043))) (q (q (w 0x14542f78043851e 0xc40108033007e 0x4040aa40558046 0xfc45b887e80d7) (w 0xb2037c0310066 0xb601988a10062 0x78c359822707a5 0x17b414f805f0876)) (q (w 0x287202fc0d10876 0x9dc251807b0966 0x3ac08080710212 0x158c01e803502aa) (w 0x9d43b8861d0abe 0x231451689d504d6 0x17b400f857d1056 0x314068843b0046)))) (q (q (q (w 0xb0c072805f09b2 0x19d437e805d03b6 0xccc19b802d0eba 0x51428a88a100de) (w 0x22a41f880d10a36 0xcc01f84db10fe 0x8c00f80310042 0x7e00f846b00aa)) (q (w 0x7c008804b005e 0xa8418881208023 0x2a2c3cf401f8bda 0x2c403180608043) (w 0x27ac45a4023886e 0x1eb2016c7c1107e 0xbe414885313d6 0x24c435889c3048d))) (q (q (w 0xb6c5d28a650c9a 0xd3c1078b7d03d6 0x1b2433e88e912ae 0xcac3ab874b0dc2) (w 0xa342fc80028063 0x4404782570496 0xcbc11e88968007 0x2c340594033864a)) (q (w 0x20fc0118779046e 0x7ac119878f1076 0x1b844a1834f1182 0xfa43d5874b11d2) (w 0x24843ab8aa11056 0x212011c5e50eaa 0xf604c809700ae 0xedc30e838109cd)))))) (q (q (q (q (q (w 0xefc335803d082a 0x7bc0f987e706ae 0xcc48e80b303ea 0x26741278779167a) (w 0x23a4394866d107e 0x1a441d8ac90e96 0x20cc550878f0162 0x1d5449087570e9a)) (q (w 0x20ac2f283e90f56 0x440118325065e 0x3074287839d167e 0x17945be87551242) (w 0x4401580271066 0x156c0c2844a8047 0x222453e403397d2 0x23f40f580cd0066))) (q (q (w 0x1b244ab834f174a 0x2df43ab86e10656 0x14742f2874b11d2 0x20c4441881b0a1e) (w 0x1d62011c0110046 0xce008857d004e 0x2c409d899d0025 0x15f40198a98807b)) (q (w 0x196a011c0110046 0x8141f74033821a 0x2b6c0c7403f8022 0x1dc2df85cb0097) (w 0x2c408e803f0002 0x14c0c983e680ab 0xe4407b812701e6 0x55401f83b70236)))) (q (q (q (w 0x440588069040a 0x10c42a6804a80a7 0x162a025c5bf0b96 0x81401f80530252) (w 0x15402781b701fe 0x13e59180b100d2 0x10410481930231 0x153430c85f901e6)) (q (w 0x55401f83b70722 0x2a403980b9040a 0x13a01fc01100d2 0x2c8c01f80a90096) (w 0x39a01fc0b1133a 0x19d42628351012a 0xcac53d88df0db2 0x9340c981c28083))) (q (q (w 0x16e43d1404f8232 0xedc1c8854d0c32 0x12c01f80b5040a 0x2c8c05880690152) (w 0x188a029c011133a 0x10841fe83ff0066 0xcac064816f0082 0x153402781548067)) (q (w 0x12c56d80f1016a 0x10405f8053007e 0x2c44ce806904fe 0x22c445480330f7e) (w 0x122445a80ab0152 0x2b04415847f0916 0x223462e883d0656 0x1fc32d4033907a))))) (q (q (q (q (w 0x1a4401e809f0f7e 0x2aac3b9800300f2 0xcac2fa893b0f06 0x17ac05e80a90afa) (w 0x2a430b80ad040e 0x15f423f848b116a 0xc01e403f8022 0x285c4e682d7116a)) (q (w 0xca437f87bf0f06 0xcc2be8641007e 0x8441e832b111a 0x20f4446832b0056) (w 0xa010c0110046 0x1dd412780130c82 0xe3c880a90ef6 0x29b4074805b0071))) (q (q (w 0x12044ce80030fce 0x1e4405880c10912 0x19f44268847054a 0x17943aa89210eae) (w 0x130c423400390a6 0x17943aa89210006 0x211c017802b10a6 0x4441580211052)) (q (w 0x21fc01388728007 0xc4178003108a 0x4f400683628007 0x3f40e9401381ca) (w 0x8e07e81328043 0x28c131862f014d 0x55407f8066804f 0x34082820c805f)))) (q (q (q (w 0x3ac01740338682 0xf6008802a805f 0x18ec13180f10025 0x3f4058801900d2) (w 0x1940cb8020807f 0x1c5c2708a7e8043 0x9a020c4c311ae 0xce07e82630066)) (q (w 0xc441ef80cb1181 0x1d3446985ed0916 0x12e2f2874b11d2 0x18bc26b80bd0215) (w 0x265c3de804f84c6 0x40c025802d0a32 0x27ac16587b50f72 0xa94025402d8022))) (q (q (w 0xfc24d800f1896 0x3e2f2874d11a6 0x14e00882a50f2d 0xce0088033078d) (w 0x65c01180370385 0x2440278069005e 0x8e05180fd0162 0x342a787e31865)) (q (w 0x23c131862f004e 0x8c029801b0146 0xc016800f0066 0x153c339801c801f) (w 0x18bc013800d020a 0x6e051808f01fa 0x2ba446b833b019d 0x2d3c3d585ed13fa))))))) (q (q (q (q (q (q (w 0x761a38103107e 0x20fc016c5ed0081 0x74008849b1066 0xce05b804c803b) (w 0x2c07f842517b9 0x135c05e811301ea 0x30c03482630c5e 0x1d64005c01101fa)) (q (w 0x9c3ac40378022 0xdc3508acf063e 0x20ca00ec011003a 0x20fc5a78011005a) (w 0xb400d8758805b 0x44001800f003a 0x27ac01f87b2801f 0x299200ec00f0006))) (q (q (w 0x1ccc46083370072 0x7c24c82e305ee 0x220c447801d0f2a 0x234c48c888710b6) (w 0x17943a588e90e9a 0x2a6200ec011001e 0x27ac3d9801d0036 0x20c40088003001e)) (q (w 0xf44b1400f801e 0x2f02007c011001e 0x12c00c830b0c5e 0x21d428582a50f26) (w 0x21cc01580fd10f2 0x20bc0088003001e 0x122c020400f801e 0x223445a88990bda)))) (q (q (q (w 0x11200cc00f0022 0x10543c18261028e 0x1a7a00dc4c5147a 0x49461f897d042e) (w 0x1b2434888e9055a 0xce400d87210e2a 0xd4454886b0192 0x1efc01182988037)) (q (w 0x11fc30c82070036 0x22c4047883d1132 0x3f405180c3005e 0x2d6c00885eb0b4a) (w 0x21fc005888d0b46 0x6e0018019001e 0x10543c18261174d 0x4942628a3d00fe))) (q (q (w 0x1dcc3b886911242 0x7606483390c42 0x1efc04680230135 0x22c441e8ae5003a) (w 0x28c061802f000a 0x16005888d01fa 0x12004c1050011 0xc007887f0036)) (q (w 0xc7c54540058032 0x2e3cf888d004e 0x1c5c2b1867d0091 0x22a426181b10e42) (w 0x22c4008848d1132 0xc00c888d0016 0xac00780050f3e 0xe008800f111a))))) (q (q (q (q (w 0xec012400588d2 0x14422882f0006 0x2c0c080028017 0x21d4286800300da) (w 0xc2f180050086 0x1616a80038022 0xcc009810500cd 0x211a005c0fd01ca)) (q (w 0x3e0018005128a 0x1e446800701b5 0x840ed800b0f29 0x1d343d982631232) (w 0x3c386881b0a3a 0x222c00188830bca 0x211a007c011000a 0x3c446806d0bde))) (q (q (w 0x20c40018005056a 0x14640034003800a 0x4400180051106 0x21d4002c4650007) (w 0x69400140078022 0xa003c007001f 0x1c44c801988d6 0x4fc0f0401b8022)) (q (w 0x5410f84a5017a 0x54c31688570062 0x17943ab86e113d6 0x147400288810006) (w 0x144228bc30036 0x20bc002800300a2 0x1443e4015800a 0x146074015802a)))) (q (q (q (w 0x3c00ac0150006 0x17bc22b822a801f 0x3c41e8015001e 0x214c02c898a803b) (w 0x54001800f003a 0x3c28e801a801f 0x6c4c580148037 0x5400d890e803f)) (q (w 0x41d0806a8043 0x19fc0cf83f301c2 0x79c2af88a1001a 0x189413581850316) (w 0x1dc415382ab04e6 0x1c3c4ea805d0d92 0x22a416788c50cea 0x22d42f6863901a2))) (q (q (w 0x39400181450432 0x214c41e800f002a 0x600d801f0042 0x115c0418d0b0539) (w 0x2006c0e50c72 0x344007800d063e 0x84429801f107a 0x600a801b0006)) (q (w 0x22d40008c790f3d 0x34401088530432 0x6c00a8003107a 0x11e2000c00308d6) (w 0x600c8001003a 0x146443f400d8a1a 0x4400288750002 0x1443a800101ba)))))) (q (q (w 0x146400340058022 0x243c00240078002 0x12007c019000e 0x75c0044015856a) (w 0x2607e80130016 0xa42e081b517bd 0xd6c00b8bb3175e 0x22840048249014a)) (q (w 0xb0c0728047001a 0x14e421d851b0b6e 0xc429889901fa 0x1c00284570afa) (w 0x400780150bda 0x2b14001846b0022 0xc23580110002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h16 h28 h42 h44 h47 h52 h58 h59 h63 h64 h91 h100 h108
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3178⟩,⟨⟨Z309,Z4131,Z309,Z309⟩,Z1288,(R u42 Z2330 42),Z3443⟩,⟨(R Z670 u69 69),Z1529,Z2639,Z3710⟩,⟨Z932,Z1712,Z2862,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R Z2034 u36 36),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z403,Z4151,Z403,Z403⟩,Z1353,Z2369,Z3510⟩,⟨(R (R Z747 u16 16) u47 47),Z1554,(R u52 (R Z2668 u36 36) 52),Z3764⟩,⟨Z990,(R u100 Z1801 100),(R u57 Z2923 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4065,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,(R u57 Z2076 57),(R Z3315 u127 127)⟩,⟨(R u12 Z513 12),(R u21 Z1452 21),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3572⟩,⟨Z811,Z1587,Z2771,Z3830⟩,⟨(R Z1039 u116 116),(R u101 Z1889 101),(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4088,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1225,(R u108 Z2200 108),Z3351⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z1507,(R u52 Z2553 52),Z3619⟩,⟨Z883,Z1647,(R u63 Z2811 63),Z3875⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),(R u121 Z3039 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R u101 Z1995 101),(R Z3182 u64 64)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u42 Z2340 42),Z3454⟩,⟨(R (R Z697 u10 10) u16 16),Z1536,(R Z2644 u116 116),Z3718⟩,⟨Z944,(R Z1735 u36 36),(R u52 Z2878 52),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2045,Z3302⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1365 u28 28) u59 59),(R Z2377 u106 106),Z3522⟩,⟨Z754,Z1559,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u52 Z996 52),(R u100 Z1845 100),(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,(R Z2112 u106 106),Z3321⟩,⟨(R u12 Z518 12),(R u21 Z1461 21),(R u108 Z2462 108),Z3579⟩,⟨Z819,Z1608,Z2791,Z3854⟩,⟨(R u21 Z1046 21),(R u101 Z1894 101),(R u121 Z2943 121),Z3984⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1230,(R u108 (R u100 Z2257 100) 108),Z3388⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z1513,(R Z2588 u116 116),Z3639⟩,⟨Z900,Z1656,(R u63 Z2824 63),Z3880⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R Z3100 u116 116),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1132 21),(R u101 Z2000 101),Z3205⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,Z1328,Z2344,Z3467⟩,⟨Z710,Z1540,(R u52 Z2651 52),Z3733⟩,⟨Z959,(R Z1763 u106 106),Z2894,Z3946⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4056 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,Z2051,Z3306⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1433,Z2415,Z3545⟩,⟨Z772,(R u63 Z1563 63),(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨(R u52 Z1008 52),(R u108 (R u100 Z1855 100) 108),(R u121 Z2931 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3326⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),Z2485,Z3603⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2795,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2974 121),Z3988⟩⟩,⟨⟨⟨Z284,Z4100,Z284,Z284⟩,(R u57 Z1245 57),(R Z2299 u47 47),Z3427⟩,⟨(R Z643 u5 5),Z1517,Z2592,Z3661⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),Z2839,Z3885⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R u21 Z1142 21),Z2020,Z3209⟩,⟨⟨(R Z379 u16 16),Z4145,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1338,(R u42 Z2348 42),Z3498⟩,⟨Z721,Z1544,(R u52 Z2658 52),Z3760⟩,⟨Z981,(R u100 Z1796 100),(R Z2908 u116 116),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4060 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,Z2064,Z3310⟩,⟨Z502,(R (R Z1444 u76 76) u91 91),(R Z2429 u127 127),Z3566⟩,⟨Z776,(R u63 Z1572 63),Z2764,Z3823⟩,⟨Z1020,(R u37 Z1873 37),(R u121 Z2935 121),Z3975⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4084,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1221,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3333⟩,⟨Z538,Z1501,(R u121 Z2516 121),Z3614⟩,⟨(R u85 (R u65 Z862 65) 85),Z1639,Z2802,Z3866⟩,⟨(R u85 Z1064 85),(R u37 Z1907 37),(R u121 Z2981 121),Z3999⟩⟩,⟨⟨⟨Z293,Z4127,Z293,Z293⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3434⟩,⟨Z648,Z1521,(R u52 Z2601 52),Z3670⟩,⟨Z925,(R u101 (R u65 Z1692 65) 101),(R Z2856 u127 127),(R Z3902 u91 91)⟩,⟨(R u85 Z1104 85),Z1958,(R u121 Z3138 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4133,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1309 u10 10) u28 28),Z2332,Z3445⟩,⟨Z671,Z1530,(R Z2641 u116 116),Z3713⟩,⟨Z934,(R u42 Z1729 42),(R u52 Z2865 52),Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u100 Z2042 100),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,Z1358,Z2370,Z3517⟩,⟨(R (R Z748 u16 16) u47 47),Z1556,(R u52 (R Z2671 u36 36) 52),Z3767⟩,⟨Z992,Z1808,(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1200,(R u57 Z2080 57),Z3317⟩,⟨(R u12 Z515 12),(R u21 Z1455 21),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3574⟩,⟨Z812,(R (R Z1601 u91 91) u127 127),Z2776,Z3833⟩,⟨(R Z1040 u116 116),(R u101 Z1890 101),(R u121 Z2940 121),Z3981⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4090,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1226,Z2222,Z3357⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1510,(R u52 Z2557 52),Z3620⟩,⟨Z894,Z1653,(R u63 Z2814 63),Z3876⟩,⟨(R u85 Z1073 85),(R u37 Z1912 37),Z3052,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u42 Z2341 42),Z3456⟩,⟨Z698,Z1537,(R Z2645 u116 116),Z3719⟩,⟨Z945,(R u100 Z1750 100),(R Z2883 u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z2047,Z3303⟩,⟨⟨(R Z429 u10 10),Z4157,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1366 u28 28) u59 59),(R Z2378 u106 106),Z3524⟩,⟨Z755,(R u63 Z1560 63),(R u37 (R u21 Z2719 21) 37),Z3795⟩,⟨(R u52 Z999 52),(R u108 (R u100 Z1846 100) 108),(R u57 Z2928 57),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1214,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3322⟩,⟨(R u12 Z519 12),(R u21 Z1467 21),(R u108 Z2467 108),Z3598⟩,⟨Z823,(R (R Z1627 u16 16) u28 28),Z2792,Z3858⟩,⟨(R u21 Z1048 21),(R u101 Z1895 101),(R u121 Z2944 121),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4097,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1235,(R u108 (R u100 Z2266 100) 108),Z3390⟩,⟨Z619,Z1514,(R Z2589 u116 116),Z3644⟩,⟨Z901,Z1657,(R u63 Z2826 63),Z3881⟩,⟨(R u21 Z1078 21),(R u101 Z1936 101),Z3105,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2009,Z3206⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,Z1335,Z2345,Z3488⟩,⟨Z715,Z1541,(R u52 Z2652 52),Z3756⟩,⟨Z968,Z1765,Z2900,Z3951⟩⟩,⟨⟨⟨Z87,(R Z4057 u91 91),Z87,Z87⟩,Z1182,Z2053,Z3307⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1435,Z2417,Z3560⟩,⟨Z773,(R u63 Z1566 63),(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨(R Z1010 u28 28),(R u108 (R u100 Z1859 100) 108),(R u121 Z2932 121),Z3972⟩⟩,⟨⟨⟨Z139,Z4076,Z139,Z139⟩,Z1218,(R (R u42 (R Z2142 u10 10) 42) u58 58),Z3327⟩,⟨Z528,(R u85 Z1493 85),Z2488,Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2796,Z3862⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2976 121),Z3991⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3428⟩,⟨(R Z644 u5 5),Z1518,(R Z2593 u116 116),Z3663⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),Z2842,Z3886⟩,⟨(R u21 Z1084 21),(R u101 Z1940 101),(R u63 (R u57 Z3118 57) 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1143 21),Z2025,Z3210⟩,⟨⟨Z400,Z4146,Z400,Z400⟩,Z1339,Z2358,Z3500⟩,⟨Z722,Z1545,(R u52 Z2660 52),Z3761⟩,⟨(R Z983 u91 91),(R u100 Z1797 100),Z2909,Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4061 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,(R u57 (R u42 Z2067 42) 57),(R Z3311 u127 127)⟩,⟨(R (R Z507 u76 76) u106 106),(R (R Z1445 u76 76) u91 91),(R Z2434 u127 127),Z3568⟩,⟨Z805,(R u63 Z1573 63),Z2767,Z3824⟩,⟨Z1026,(R u37 Z1875 37),(R u121 Z2936 121),Z3976⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4085,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1222,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3337⟩,⟨Z551,Z1503,Z2541,Z3615⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,Z2803,Z3868⟩,⟨(R u85 Z1065 85),(R u37 Z1908 37),(R Z2998 u106 106),Z4000⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3437⟩,⟨Z656,Z1524,(R u52 Z2604 52),Z3689⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z3903⟩,⟨(R u85 Z1105 85),(R u37 Z1959 37),(R u121 Z3150 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4134,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2335 42),Z3446⟩,⟨(R (R Z693 u10 10) u16 16),Z1532,(R Z2642 u116 116),Z3715⟩,⟨Z936,(R u42 Z1730 42),(R u52 Z2866 52),Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4047,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u100 Z2043 100),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,(R (R Z1363 u28 28) u59 59),Z2371,Z3519⟩,⟨(R (R Z749 u16 16) u47 47),(R u63 Z1557 63),(R u52 (R Z2672 u36 36) 52),Z3769⟩,⟨(R u52 Z993 52),Z1811,(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4069,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1202,(R u121 Z2102 121),Z3318⟩,⟨(R u12 Z516 12),(R u21 Z1456 21),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3575⟩,⟨Z813,(R (R Z1605 u91 91) u127 127),Z2778,Z3835⟩,⟨(R Z1041 u116 116),(R u101 Z1891 101),(R u121 Z2941 121),Z3982⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4092,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1227,(R u108 (R u100 Z2254 100) 108),Z3372⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1511,Z2560,Z3632⟩,⟨Z897,Z1654,(R u63 Z2815 63),Z3878⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u101 Z1998 101),Z3188⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,Z1322,(R u42 Z2342 42),Z3458⟩,⟨Z702,Z1538,(R u52 Z2648 52),Z3722⟩,⟨Z954,(R u100 Z1751 100),Z2887,Z3944⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R u100 Z2049 100),Z3304⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1367 u59 59),(R Z2381 u106 106),Z3525⟩,⟨Z764,Z1561,(R u37 (R u21 Z2720 21) 37),Z3799⟩,⟨Z1001,(R u108 (R u100 Z1849 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1215,(R (R u42 (R Z2139 u10 10) 42) u44 44),Z3323⟩,⟨(R u12 Z520 12),(R u85 Z1475 85),(R u108 Z2472 108),Z3601⟩,⟨(R Z825 u76 76),(R (R Z1628 u28 28) u64 64),Z2793,Z3859⟩,⟨(R u21 Z1050 21),(R u101 Z1896 101),(R u121 Z2945 121),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z261,Z4098,Z261,Z261⟩,(R u57 Z1239 57),(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3399⟩,⟨(R Z639 u5 5),Z1515,(R Z2590 u116 116),Z3645⟩,⟨Z903,Z1658,Z2829,Z3882⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R u63 (R u57 Z3106 57) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2011,Z3207⟩,⟨⟨Z372,Z4143,Z372,Z372⟩,Z1336,(R u42 Z2346 42),Z3491⟩,⟨Z718,Z1542,(R u52 Z2654 52),Z3758⟩,⟨Z969,Z1782,(R Z2906 u116 116),Z3952⟩⟩,⟨⟨⟨Z88,(R Z4058 u91 91),Z88,Z88⟩,Z1187,(R u100 Z2054 100),Z3308⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,Z1438,Z2421,Z3563⟩,⟨Z774,(R u63 Z1569 63),(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨Z1016,(R u108 (R u100 Z1862 100) 108),(R u121 Z2933 121),Z3973⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1219,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3328⟩,⟨Z531,Z1496,(R u57 Z2490 57),Z3611⟩,⟨(R u21 (R u1 Z847 1) 21),Z1633,Z2797,Z3863⟩,⟨(R u85 Z1061 85),Z1905,(R u121 Z2977 121),Z3997⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3432⟩,⟨Z645,Z1519,Z2594,Z3665⟩,⟨Z923,(R u37 (R u1 Z1677 1) 37),Z2851,Z3896⟩,⟨(R u21 Z1085 21),(R u101 Z1941 101),(R u57 Z3124 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2026,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,Z1340,Z2359,Z3505⟩,⟨Z723,Z1546,(R u52 Z2662 52),Z3762⟩,⟨(R Z988 u91 91),(R u100 Z1799 100),(R Z2910 u116 116),Z3957⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4062 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1196,(R u57 (R u42 Z2070 42) 57),(R Z3313 u127 127)⟩,⟨(R (R Z509 u76 76) u106 106),Z1447,Z2435,Z3569⟩,⟨Z806,Z1574,Z2768,Z3825⟩,⟨(R Z1037 u116 116),(R u37 Z1879 37),(R u121 Z2937 121),Z3977⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4086,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1223,(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z556,Z1504,Z2548,Z3616⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,Z2804,Z3873⟩,⟨(R u85 Z1066 85),(R u37 Z1909 37),(R u121 Z3027 121),Z4001⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2325,Z3439⟩,⟨Z660,Z1525,Z2613,Z3707⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),Z2859,Z3908⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R Z3155 u127 127),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u42 Z2336 42),Z3451⟩,⟨(R (R Z694 u10 10) u16 16),Z1533,(R Z2643 u116 116),Z3716⟩,⟨Z941,(R u42 Z1732 42),Z2869,Z3940⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),(R u100 Z2044 100),Z3301⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u28 28) u59 59),Z2375,Z3521⟩,⟨Z752,Z1558,(R u37 (R u21 Z2710 21) 37),Z3773⟩,⟨Z995,Z1817,(R u57 Z2926 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R u121 Z2106 121),Z3319⟩,⟨(R u12 Z517 12),(R u21 Z1458 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3578⟩,⟨Z817,Z1606,Z2790,Z3840⟩,⟨(R u21 Z1044 21),(R u101 Z1892 101),(R u121 Z2942 121),Z3983⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4095,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1228,(R u108 Z2255 108),Z3375⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1512,(R Z2566 u58 58),Z3635⟩,⟨Z898,Z1655,(R u63 Z2823 63),Z3879⟩,⟨Z1076,(R u101 Z1932 101),(R u108 Z3084 108),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R u101 Z1999 101),Z3192⟩,⟨⟨Z335,Z4139,Z335,Z335⟩,Z1325,Z2343,Z3460⟩,⟨Z708,Z1539,(R u52 Z2649 52),Z3724⟩,⟨Z956,(R u100 Z1754 100),Z2889,(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4055 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u100 Z2050 100),Z3305⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1431,Z2412,Z3540⟩,⟨Z771,(R u63 Z1562 63),(R u101 (R u85 Z2736 85) 101),Z3800⟩,⟨(R u52 Z1005 52),(R u108 (R u100 Z1853 100) 108),(R u121 Z2930 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3325⟩,⟨(R u12 Z521 12),(R u85 Z1487 85),(R u108 Z2474 108),Z3602⟩,⟨Z830,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2794,Z3860⟩,⟨(R u21 Z1052 21),(R u101 Z1898 101),(R u121 Z2973 121),Z3987⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R u37 Z2296 37),Z3410⟩,⟨(R Z642 u5 5),Z1516,(R Z2591 u116 116),Z3651⟩,⟨Z906,Z1659,Z2838,Z3883⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u57 Z3112 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2019,Z3208⟩,⟨⟨(R Z377 u16 16),Z4144,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1337,(R u42 Z2347 42),Z3495⟩,⟨Z720,Z1543,(R u52 Z2656 52),Z3759⟩,⟨Z972,(R Z1788 u36 36),(R Z2907 u116 116),Z3953⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4059 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1190,(R u100 Z2056 100),Z3309⟩,⟨Z491,(R (R Z1441 u76 76) u91 91),Z2426,Z3564⟩,⟨Z775,(R u63 Z1571 63),Z2753,Z3820⟩,⟨Z1017,(R (R u100 Z1867 100) u116 116),(R u121 Z2934 121),Z3974⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4083,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1220,Z2170,Z3331⟩,⟨Z532,Z1500,Z2511,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),Z1637,Z2799,Z3864⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),(R u121 Z2979 121),Z3998⟩⟩,⟨⟨⟨Z291,Z4126,Z291,Z291⟩,Z1256,(R u101 Z2313 101),Z3433⟩,⟨Z647,Z1520,(R u52 Z2600 52),Z3668⟩,⟨Z924,(R u37 (R u1 Z1678 1) 37),(R Z2853 u127 127),Z3900⟩,⟨(R u85 Z1103 85),Z1957,(R u121 Z3137 121),(R Z4018 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1154,Z2031,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,Z1352,Z2365,Z3506⟩,⟨Z724,Z1553,(R u52 Z2665 52),Z3763⟩,⟨Z989,(R u100 Z1800 100),(R Z2911 u116 116),Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4063 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,(R u57 (R u42 Z2074 42) 57),(R Z3314 u127 127)⟩,⟨Z512,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3570⟩,⟨Z807,Z1582,Z2770,Z3829⟩,⟨(R Z1038 u116 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3978⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4087,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1224,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3341⟩,⟨(R (R Z559 u76 76) u91 91),Z1506,Z2551,Z3618⟩,⟨(R u85 (R u65 Z875 65) 85),Z1644,Z2806,Z3874⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R u121 Z3028 121),Z4002⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,(R Z1282 u91 91),Z2329,Z3441⟩,⟨(R Z669 u69 69),Z1527,Z2636,Z3708⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),(R u52 Z2860 52),Z3909⟩,⟨(R u85 Z1107 85),(R u37 Z1962 37),Z3158,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
