import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2696161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (lf 55528357437477) (lf 141300197744829) (lf 202317388120112)) (node (node (lf 10268844169) (lf 16644333688) (lf 10268844169) (lf 10268844169)) (lf 1433763) (lf 1053962173398220994) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 16912449643) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 122609976533143) (lf 3162411)) (node (lf 981871590655615122) (lf 35738221912093) (lf 1876069) (lf 3424613))) (node (node (node (lf 4630814725) (lf 10469269532) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 1728707) (lf 2007219)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 15906480269) (lf 141304224751809)) (node (lf 47832446984211) (lf 1387137825643986964) (lf 14832853147) (lf 3473719)) (node (lf 846763051944411276) (lf 106115557138589) (lf 7047241767) (lf 3482023))) (node (node (node (lf 2617434119) (lf 92369580261406) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 12027664488512300269574) (lf 16980549813)) (node (node (lf 936828446616682632) (lf 138550679928886) (lf 936828446616682632) (lf 936828446616682632)) (lf 16040468655) (lf 1712209) (lf 3514795)) (node (lf 118209782145171) (lf 11437260579116744491030) (lf 16980353229) (lf 3227973)) (node (lf 87421577519247) (lf 35738356211743) (lf 8121032805) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 12214255651) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 127557309087880) (lf 1024123)) (node (node (lf 29138736029715) (lf 1925315) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 14430134419) (lf 3440925)) (node (lf 84122707067016) (lf 12819325107) (lf 14966972575) (lf 3391829)) (node (lf 35736342749209) (lf 105015911309471) (lf 1941613) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 1153027620231151792) (lf 1657384043480219696)) (node (node (lf 24740957921293) (lf 100066832859176) (lf 24740957921293) (lf 24740957921293)) (lf 1925307) (lf 7315529805) (lf 9445872513900345131228)) (node (lf 810733705035423890) (lf 12550840499) (lf 1108003719927611542) (lf 3309867)) (node (lf 1286173) (lf 68723570810925) (lf 13134568226422340206628) (lf 3359079))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 5167947781) (lf 2023603)) (node (node (lf 96217938911367) (lf 12080472116) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 6376005711) (lf 3162371)) (node (lf 84023517438318590189256710) (lf 1098981675319574692) (lf 1810525) (lf 3391803)) (node (lf 990895282651824268) (lf 139101174472861) (lf 196819561496614) (lf 3424627))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 22542605918217) (lf 118211393151111) (lf 16577650871)) (node (node (lf 1204243) (lf 125357211287616) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 1712335) (lf 3457297)) (node (lf 118209782145159) (lf 855784546461073558) (lf 1135028616763637916) (lf 3227975)) (node (lf 105014031999119) (lf 4362592287) (lf 16712016101) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 548899) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 745551) (lf 1007675)) (node (node (lf 3556941843) (lf 16913031292) (lf 3556941843) (lf 3556941843)) (lf 106114751783081) (lf 761925) (lf 3408159)) (node (lf 17044376608787) (lf 16845856923) (lf 17248805085) (lf 3359063)) (node (lf 35736342700049) (lf 860289795624386718) (lf 8389501005) (lf 92368640737296)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 88255274414894044026257412) (lf 140750441906352) (lf 811091)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 7315628109) (lf 9335178535360133824700)) (node (lf 1237015) (lf 12550824083) (lf 712729) (lf 3391797)) (node (lf 51131384602653) (lf 95509714816837451367415836) (lf 130307766132901) (lf 3539303))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 3691323431) (lf 13758931077) (lf 1859795)) (node (node (lf 927837191354310790) (lf 105565330604086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 14027448519) (lf 3252619)) (node (lf 87421443301511) (lf 1098981675319459988) (lf 8389369933) (lf 3211583)) (node (lf 34636831121431) (lf 139100905906333) (lf 196819158614054) (lf 3252619))) (node (node (node (lf 11208351879) (lf 10604077086) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929636) (lf 15638077639) (lf 141303956283625)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 14027432081) (lf 3375385)) (node (lf 1253401) (lf 1107989974220062870) (lf 6376054863) (lf 3244363)) (node (lf 999886538786652302) (lf 4228309023) (lf 136355080077480) (lf 3359103))) (node (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (lf 1044931881915957384) (lf 1679555) (lf 1135045110511911098)) (node (node (lf 3556974613) (lf 136353804124246) (lf 3556974613) (lf 3556974613)) (lf 97318390276241) (lf 1531274456344330260) (lf 3227941)) (node (lf 10404369013426366930962) (lf 35738222026781) (lf 14899970256) (lf 3391835)) (node (lf 417827) (lf 35738356162593) (lf 110016824868412175078228012) (lf 9664225296)))) (node (node (node (node (lf 873787397950718084) (lf 15771828248) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 680003) (lf 2023669)) (node (node (lf 918828891648401540) (lf 136350717116456) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307602444) (lf 14832738501) (lf 210014908956734)) (node (lf 30238247673863) (lf 33538661834773) (lf 6376104027) (lf 3522869)) (node (lf 121506572230805) (lf 103916399665309) (lf 8707908163813707907236) (lf 3375473))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 1630279) (lf 16980582645)) (node (node (lf 82209907429036952849055752) (lf 125356540198966) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154436111) (lf 14966972615) (lf 3350935)) (node (lf 118207768879239) (lf 1396149973036711974) (lf 12839492372788972978204) (lf 3473729)) (node (lf 52231030431771) (lf 1564735) (lf 7047258153) (lf 3449251))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 97318121824421) (lf 15638077577) (lf 136905708437736)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 712787) (lf 3490073)) (node (lf 84122774184073) (lf 94905178124558541550665754) (lf 14967070935) (lf 3178833)) (node (lf 18144022470681) (lf 106115691405471) (lf 1007723) (lf 3473791))) (node (node (node (lf 92919001325701) (lf 1925155) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 1794255) (lf 1711436586065690684)) (node (node (lf 86321931657363) (lf 136354743648356) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544912) (lf 5839052823) (lf 3408169)) (node (lf 102814874558611) (lf 68723570860061) (lf 17181671632) (lf 3318163)) (node (lf 1466531) (lf 11806208975238779502624) (lf 1067481769849749676) (lf 15771762704))))) (node (node (node (node (node (lf 548883) (lf 10200834072) (lf 548883) (lf 548883)) (lf 29139809902597) (lf 141300197744817) (lf 1657384043480219696)) (node (node (lf 11342585993) (lf 16912449571) (lf 11342585993) (lf 11342585993)) (lf 1532079) (lf 1679437) (lf 141304224653501)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 1108007568553951430) (lf 3195179)) (node (lf 981886983952629915) (lf 68723839311917) (lf 55531981545509) (lf 3457381))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 1859779) (lf 2056439)) (node (node (lf 113809185431687) (lf 13087703092) (lf 113809185431687) (lf 113809185431687)) (lf 12684992677) (lf 8707854109071898083468) (lf 17249050817)) (node (lf 30238650327047) (lf 11363464594523139899412) (lf 14967070875) (lf 3506487)) (node (lf 990878240020267148) (lf 139101174472885) (lf 7047012391) (lf 3539313))) (node (node (node (lf 4764917767) (lf 98966650126366) (lf 4764917767) (lf 4764917767)) (lf 819750800901554310) (lf 14430101703) (lf 16443547829)) (node (node (lf 936845489248256140) (lf 12885450816) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819226791) (lf 5436465169) (lf 3547567)) (node (lf 100615985488007) (lf 105015642742935) (lf 14832738461) (lf 3342661)) (node (lf 105014032031895) (lf 4362592311) (lf 7047258153) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 127557309071496) (lf 8389615707)) (node (node (lf 1677893651) (lf 16643981379) (lf 1677893651) (lf 1677893651)) (lf 4362477609) (lf 14698569875) (lf 3490077)) (node (lf 10268885128) (lf 12819325083) (lf 122610245099679) (lf 3424597)) (node (lf 35736342749201) (lf 105015642808479) (lf 8389501029) (lf 86871082516496)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 140750441922748) (lf 1007715)) (node (node (lf 42333143965709) (lf 105564391079976) (lf 42333143965709) (lf 42333143965709)) (lf 1053944579064430754) (lf 6241755205) (lf 9445872513900345131196)) (node (lf 810731505810817156) (lf 12148170899) (lf 1108007568553853078) (lf 3326251)) (node (lf 51131384569883) (lf 68723570810909) (lf 13134550210374361710628) (lf 3408231))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 6778560517) (lf 2056419)) (node (node (lf 113810124955783) (lf 15772057652) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 6375989319) (lf 3187075)) (node (lf 87421443301523) (lf 1098981675319574676) (lf 8389369947) (lf 3522875)) (node (lf 1302559) (lf 103915996946589) (lf 1612345847780524070) (lf 3473779))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 26940786663433) (lf 963883583311200390) (lf 2039929)) (node (node (lf 1543675923) (lf 12885778496) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 14027448465) (lf 3358995)) (node (lf 6715326495144419672198) (lf 1107989974220161190) (lf 1826911) (lf 3293511)) (node (lf 122606218043535) (lf 4228341815) (lf 136904835899561) (lf 3473789))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 1044931881915957412) (lf 745539) (lf 16980599003)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 761877) (lf 3490079)) (node (lf 32437673631771) (lf 9224227824150620029082) (lf 17248805073) (lf 3424599)) (node (lf 1335331) (lf 1581121) (lf 8389500973) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 117657945423896) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 1597507) (lf 811059)) (node (node (lf 112710479126669) (lf 125355600674856) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 14027432133) (lf 9445872510601273245884)) (node (lf 17044108140563) (lf 6863008549520194945170) (lf 8120885273) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 128108474179749) (lf 3309933))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (lf 2751782919) (lf 15369543813) (lf 1859763)) (node (node (lf 44532435656713) (lf 12214362166) (lf 44532435656713) (lf 44532435656713)) (lf 3288719399) (lf 14966989007) (lf 3260675)) (node (lf 100615985504407) (lf 1499191) (lf 6241755165) (lf 3375425)) (node (lf 52229017165847) (lf 7084401006900703232156) (lf 1908841) (lf 3375481))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 10920940888539839889416) (lf 14027382921) (lf 1153058410315284712)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 14027432081) (lf 3408153)) (node (lf 18143619768329) (lf 9076653868811560468630) (lf 6376054815) (lf 3260747)) (node (lf 999903581552459926) (lf 4228243487) (lf 1925227) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 14362632278) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 1794253) (lf 2072701)) (node (node (lf 29139004465157) (lf 138552827412566) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 1761367) (lf 3309861)) (node (lf 87421711769747) (lf 68723839311931) (lf 17181688028) (lf 3277149)) (node (lf 811043) (lf 11806208975238779502624) (lf 139104127590605) (lf 13087408144)))) (node (node (node (node (lf 1089541) (lf 136349643374616) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 811075) (lf 2056437)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686309) (lf 15906480325) (lf 25636356158)) (node (lf 47832447000599) (lf 33538661720085) (lf 8255168603) (lf 3359031)) (node (lf 103914386186381) (lf 139100906021045) (lf 9003056068993060733092) (lf 3408241))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 5839118407) (lf 16712114405)) (node (node (lf 114908697059465) (lf 12214689846) (lf 114908697059465) (lf 114908697059465)) (lf 11879702695) (lf 13893165199) (lf 3416479)) (node (lf 118209782161559) (lf 1396149973036711958) (lf 16980353243) (lf 3522881)) (node (lf 86441664234464075638292494) (lf 35738356244511) (lf 991337) (lf 3473785))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 127557309087940) (lf 140754200477928)) (node (node (lf 14161240211) (lf 876611) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 745555) (lf 3522841)) (node (lf 84122707067016) (lf 12819341499) (lf 14967070879) (lf 3211601)) (node (lf 18144022470673) (lf 106115691372719) (lf 1941739) (lf 3506559))) (node (node (node (lf 10268778629) (lf 1335403) (lf 10268778629) (lf 10268778629)) (lf 1417379) (lf 1925327) (lf 1711436586065559612)) (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 52232641470535) (lf 3424553)) (node (lf 120407060603027) (lf 35738221977645) (lf 1859683) (lf 3514795)) (node (lf 1859747) (lf 1441187619047604256) (lf 1135037413930401964) (lf 136349106503696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 141300197728433) (lf 202317387923504)) (node (node (lf 11342651529) (lf 16912769148) (lf 11342651529) (lf 11342651529)) (lf 1925295) (lf 5436448837) (lf 139104664395965)) (node (node (lf 99516339626117) (lf 138555109113976) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 999917328870719638) (lf 3244331)) (node (lf 981886983818403986) (lf 68723839311901) (lf 59930162274341) (lf 3506533))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 1613893) (lf 2023651)) (node (node (lf 96217938927759) (lf 117659824472116) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 1695823) (lf 17249018049)) (node (lf 47832447049751) (lf 1387141674136010772) (lf 14698569883) (lf 3522871)) (node (lf 990895282651873428) (lf 106115557073053) (lf 6644359207) (lf 3359091))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 13893165191) (lf 16712130775)) (node (node (lf 936845489248256136) (lf 13087801408) (lf 936845489248256136) (lf 936845489248256136)) (lf 11745419407) (lf 5436448785) (lf 3383707)) (node (lf 118208171532423) (lf 135802505322663) (lf 16980353181) (lf 3162439)) (node (lf 122606218076311) (lf 35738356146207) (lf 66527500738601) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 12885426211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128104984289445) (lf 647245) (lf 8389615675)) (node (node (lf 29139004465171) (lf 16644595832) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 680005) (lf 3522845)) (node (lf 10268868744) (lf 16845889723) (lf 122609976598687) (lf 3490133)) (node (lf 35736342732825) (lf 864796144299327662) (lf 7315693645) (lf 9663963152)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 1153027620231151792) (lf 1007699)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 7315497029) (lf 9445872513900345000124)) (node (lf 810733704834072708) (lf 12550856883) (lf 9076798001593970114710) (lf 3440941)) (node (lf 33537319477269) (lf 68723570745373) (lf 13134568226422339960868) (lf 3424615))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 3154452519) (lf 11953940561512599404548) (lf 2056403)) (node (node (lf 927828394321764486) (lf 136351522422836) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906218125) (lf 5302181903) (lf 3195139)) (node (lf 100615582834835) (lf 1098977826827436180) (lf 6241869853) (lf 3178813)) (node (lf 18144022454295) (lf 139100905971885) (lf 1612345847780524070) (lf 3506547))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 57727112241161) (lf 15637995717) (lf 25233924200)) (node (node (lf 82814444134824463330082835) (lf 15772155968) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 14027448465) (lf 3490067)) (node (lf 7895918115861830975622) (lf 1107989974220161174) (lf 6376087639) (lf 3342663)) (node (lf 122608365592727) (lf 4228341791) (lf 15638241449) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 16980598971)) (node (node (lf 1946361877) (lf 14362173526) (lf 1946361877) (lf 1946361877)) (lf 106114751783057) (lf 565269) (lf 3522847)) (node (lf 50029859676187) (lf 1548349) (lf 17248788689) (lf 3473751)) (node (lf 303139) (lf 35738356260913) (lf 68726792429645) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 125354526933016) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 565315) (lf 679987)) (node (node (lf 112710479093893) (lf 11275165736) (lf 112710479093893) (lf 112710479093893)) (lf 7315234853) (lf 14832771277) (lf 25636585566)) (node (lf 30238247673875) (lf 1482805) (lf 991257) (lf 3473717)) (node (lf 85837127663781805736230924) (lf 106115557187741) (lf 9003074085041039229124) (lf 3342701))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 3691372583) (lf 125907840311429) (lf 1728691)) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (lf 4228259887) (lf 16040730831) (lf 3293443)) (node (lf 118208171548823) (lf 34638307680295) (lf 8389369885) (lf 3408193)) (node (lf 34636696870935) (lf 9298023808194401697964) (lf 860261) (lf 3408249))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929608) (lf 15637995657) (lf 1153058410315284712)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 1712273) (lf 3424537)) (node (lf 1677910025) (lf 4228358203) (lf 6375989279) (lf 3293515)) (node (lf 999903581552459918) (lf 96111964126363120197550110) (lf 893035) (lf 3408255))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 1925325) (lf 68726792364093)) (node (node (lf 3557007381) (lf 15301697636) (lf 3557007381) (lf 3557007381)) (lf 864788446912544936) (lf 6376054855) (lf 3227943)) (node (lf 102815008792731) (lf 33539064504349) (lf 140752388325584) (lf 3293533)) (node (lf 1351843) (lf 1441187619047702576) (lf 139104127590573) (lf 117657408552976)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 1614019) (lf 2007267)) (node (node (lf 17043571204103) (lf 100067638165556) (lf 17043571204103) (lf 17043571204103)) (lf 12685025453) (lf 15906611405) (lf 210014908956734)) (node (lf 30238650327059) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 121506572181645) (lf 139100906021021) (lf 9003074083391570215076) (lf 3441009))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 47834057990151) (lf 16712114357)) (node (node (lf 114908697043081) (lf 15772074038) (lf 114908697043081) (lf 114908697043081)) (lf 12819243183) (lf 14966972559) (lf 3449251)) (node (lf 100615985488019) (lf 1396146124410372118) (lf 14832853149) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 4362592315) (lf 860201) (lf 3539321))) (node (node (node (lf 22541666164743) (lf 12080021539) (lf 22541666164743) (lf 22541666164743)) (lf 128104447402149) (lf 114362498449544) (lf 140754200461544)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288703017) (lf 679955) (lf 3293467)) (node (lf 84122707067016) (lf 12685107355) (lf 14967038159) (lf 3293521)) (node (lf 35736342749213) (lf 106115691372703) (lf 1925347) (lf 3539327))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 1532077) (lf 1794243) (lf 14020088513050138345532)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 52232641372183) (lf 3457321)) (node (lf 120409073885339) (lf 35738221977629) (lf 827491) (lf 3375461)) (node (lf 1351717) (lf 1441187618913386528) (lf 7315529777) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 106115624304816) (lf 202317119488048)) (node (node (lf 1155085) (lf 98967321215016) (lf 1155085) (lf 1155085)) (lf 1532067) (lf 6241787981) (lf 139104127525053)) (node (lf 702645114753925252) (lf 12282405043) (lf 1108007568553951382) (lf 3260715)) (node (lf 981886983952621714) (lf 33538661785629) (lf 13134568226422340206660) (lf 3539301))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 6778626117) (lf 2023635)) (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 5436465223) (lf 141304157634752)) (node (lf 47832446984199) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3359035)) (node (lf 990895282651873420) (lf 139101174472877) (lf 196819561496646) (lf 3391859))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 26940786663461) (lf 14430036103) (lf 16712130743)) (node (node (lf 936845489248239752) (lf 117660629778496) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819226767) (lf 1513254010252525584) (lf 3178761)) (node (lf 118209782210711) (lf 135802505322647) (lf 139103053652125) (lf 3211591)) (node (lf 105014032031887) (lf 4362592303) (lf 8121032745) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 12886237248) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289417) (lf 745549) (lf 1007707)) (node (node (lf 1946329107) (lf 16912449603) (lf 1946329107) (lf 1946329107)) (lf 4362477585) (lf 6241804357) (lf 3359007)) (node (lf 1269787) (lf 12550824091) (lf 1004422578034032798) (lf 3539285)) (node (lf 35736342732817) (lf 864796144299262110) (lf 7315693613) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 140750441922736) (lf 1007667)) (node (node (lf 95117487743109) (lf 13087604776) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 5167947789) (lf 9445872513899808129212)) (node (lf 810733705035423876) (lf 12282388627) (lf 991319) (lf 3375413)) (node (lf 51129505521685) (lf 95507501207548606221221916) (lf 130307766132933) (lf 3457383))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 15369609413) (lf 2056371)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 6375989263) (lf 3227907)) (node (lf 118207768879251) (lf 9002857884217955877012) (lf 68725718605853) (lf 3277117)) (node (lf 52229017165851) (lf 139100905971869) (lf 196819561267238) (lf 3539315))) (node (node (node (lf 10134610055) (lf 125354929586206) (lf 10134610055) (lf 10134610055)) (lf 10920688686960707141640) (lf 13356277897) (lf 141303956300009)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 1712333) (lf 3277079)) (node (lf 7896026205551422750854) (lf 1107986125593821334) (lf 6376087583) (lf 3195211)) (node (lf 855771350710796430) (lf 4228309039) (lf 16712016041) (lf 3539325))) (node (node (node (lf 10268778631) (lf 1597603) (lf 10268778631) (lf 10268778631)) (lf 1044928033423917192) (lf 1695949) (lf 16846119099)) (node (node (lf 1677893637) (lf 15772336214) (lf 1677893637) (lf 1677893637)) (lf 106114751766697) (lf 6241689621) (lf 3178789)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 140752388325584) (lf 3490135)) (node (lf 319523) (lf 35738356260897) (lf 68726792429613) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 10201423896) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 581699) (lf 1666398938913718322)) (node (node (lf 112711552966797) (lf 15771959336) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 15906513101) (lf 25636585534)) (node (lf 30238650343447) (lf 33538661834789) (lf 1794139) (lf 3506485)) (node (lf 86322065875085) (lf 139101174472891) (lf 9003074085041039229092) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 15771861020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691307015) (lf 1026932878448541828) (lf 9224480056518695862450)) (node (node (lf 82209907429036952849072136) (lf 117659958689846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243495) (lf 14027448463) (lf 3326211)) (node (lf 100615582834823) (lf 30239992635415) (lf 68725718491165) (lf 3440961)) (node (lf 52228882915351) (lf 9298023808194401632412) (lf 8121032805) (lf 3424633))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331913224) (lf 15637979273) (lf 140754200477940)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 4362477615) (lf 1728595) (lf 3473689)) (node (lf 10330320810210796666888) (lf 4094124083) (lf 12913148743045081579550) (lf 3342667)) (node (lf 999903581552427150) (lf 106115691405495) (lf 876643) (lf 3441023))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609442) (lf 1695939) (lf 1711436586065690716)) (node (node (lf 3556941829) (lf 15772450916) (lf 3556941829) (lf 3556941829)) (lf 797232803100295312) (lf 6376054807) (lf 3375401)) (node (lf 120407194837147) (lf 68723570860085) (lf 17181688016) (lf 3211615)) (node (lf 1368227) (lf 1441187619047702560) (lf 130307497500845) (lf 125353990062096)))) (node (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 1630403) (lf 2007251)) (node (node (lf 25840603766799) (lf 105565196386356) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 14832738445) (lf 17249050873)) (node (lf 47830836371475) (lf 1387141674136125460) (lf 14967087323) (lf 3424567)) (node (lf 121508719730829) (lf 106115557138605) (lf 9003074085041038983332) (lf 3457393))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 5839052807) (lf 16980549861)) (node (node (lf 792713258540826760) (lf 136351656640566) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702671) (lf 8781650092566125265038) (lf 3482023)) (node (lf 118208171532435) (lf 1396149973036613654) (lf 139103053766813) (lf 3178821)) (node (lf 86441664369572614550765582) (lf 35738356211759) (lf 8121032745) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 12080930868) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824393) (lf 127556637982856) (lf 2056315)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 4362477613) (lf 14698602707) (lf 3391773)) (node (lf 10268885140) (lf 16845873339) (lf 14967038111) (lf 3375445)) (node (lf 18144022437905) (lf 106115691307167) (lf 2056427) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 1925293) (lf 1925339) (lf 14020088513050138345532)) (node (node (lf 86321931657349) (lf 16644923512) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 12617996332616565440534) (lf 3522857)) (node (lf 120407194820755) (lf 68723839311925) (lf 1053967672365564066) (lf 3391845)) (node (lf 29140078370853) (lf 106115691421873) (lf 202317388120144) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e0ee83c107ed 0xd261a4862906a1 0xc9e19386210661 0x876082821d0756) (w 0xc9a1a8c3070699 0x1a62484c105042e 0x24361e8890b8cc2 0x15840eb8057097d)) (q (w 0xa0c15e82c1030e 0x1dfe3e3877e8583 0x186c347490f8f36 0x3c418f468f8d26) (w 0x1da2488c2fd0d27 0x1f4c38d47698fa6 0x24563e387c49227 0x16662cc861d0b3d))) (q (q (w 0x9dc1e7822b0671 0x1ac43778705041e 0x1435486af0d56 0x245e12f84068b3f) (w 0x68c0d4835d030d 0x246e307833a9233 0x1f5c391891d8d32 0x1dac3b786bd0d82)) (q (w 0x15842ad84808d7b 0x248617e833a923f 0x1f4c3e84923824a 0x1a64493c7c3124b) (w 0x24a633085530cf6 0x24ae09581310031 0x141628286270a15 0x55a285c55d0886)))) (q (q (q (w 0x1e6a496c1e501da 0x17fc33b892f922a 0x24ce075831e9263 0x24d636287d10d35) (w 0x24de31e86411209 0x24e634f86a511a1 0x24ee1ec83df0515 0x1eca49ec57d0b4d)) (q (w 0x197249fc7d10fa6 0x250634f85cf0c72 0x250e4568887115e 0xfce1f989350e65) (w 0x251638987b90dc1 0x1b7c4a3c7c70e69 0x197430c865a8dbf 0x19763e0874e8cb7))) (q (q (w 0x1d3e36287a50c2d 0x181a389c7b90e25 0x244c38747a58b76 0x252e2e7865a9293) (w 0x1d824a6c8551082 0x251c388494f8f8e 0x254e330869492a3 0x1d8a4aac6390cad)) (q (w 0x13c437087638f72 0x157c2834957832a 0x256e330869692b3 0x84c10c88f70515) (w 0x111c282495d83ea 0x25861e1869892bf 0x1f4c39949638cc2 0x259e39983fa92cb))))) (q (q (q (q (w 0x1a5c4b4c7d10d8a 0x25b63e987c292d7 0xa2a4b7c6290655 0xf0c1fd497185de) (w 0x25d617e832092e7 0x1e244bbc7d30f31 0x22ba4bdc60712f3 0x19624bec63d0c72)) (q (w 0x26062e7897f8c8e 0x1d52360c6c10dc5 0x9dc23687090ef2 0x260e32286568dc7) (w 0x261632086391159 0x195a4c3c23f069d 0xc2c19549898c8e 0x26362e786589317))) (q (q (w 0x1a324c7c4470031 0x1c2a4c8c6410746 0x1ed2385c2770d72 0xd324c9c7110f8e) (w 0x184c2c54995861e 0xebc320868c932f 0x266e336828a9333 0x124e22f849308c1)) (q (w 0x1c424cec29b0515 0x239400c499f8f8e 0x1dec38b48e59102 0x170440a49a18eca) (w 0x26961d7832a9347 0x1f424d3c23b0691 0x25a434d496592ca 0x26ae4a883fc9353)))) (q (q (q (w 0x19842f185b51261 0x1d963bd8764935b 0x9ba4c7c41f131d 0x1eda4d7c1f503ee) (w 0x26ce39b89b18f72 0x26de1fd89b58c9a 0xa2a4dcc55912bd 0xf7c1ec89bb8542)) (q (w 0x26f62af850487b3 0x1df44dfc7d30f11 0x189c31a834e9383 0x271630786989387) (w 0x9da4e3c0d1039d 0x25dc3e847098e12 0x2726290857292ef 0x1eea4e5c9770d2d))) (q (q (w 0x1e943cf864d0d7e 0x26662a289988d7f 0x5ee271817b0a4d 0x273634c860f0641) (w 0x1b1435d87d10e22 0x1b143c485a6939f 0xcec35d871c93a3 0x274e4ba82fd0e22)) (q (w 0x212e41f884b0031 0x275609a8139025e 0x21cc46a892b1099 0x19241a7492b93aa) (w 0x7dc0fc886313af 0xc1c32089a493b3 0x276e1d48410934b 0x1f224eec7130f91)))))) (q (q (q (q (q (w 0x277433d49df8f72 0xc924f1c32513c3 0x26ae10282e31356 0x1cd44f2c3c307ed) (w 0xbf418f87110d76 0x27a6040815c93cf 0x58a4f5c6610cf5 0x198433c49ed8102)) (q (w 0x27c648987c293df 0x1c6c4f9c3c30671 0x251c3e246c58d8a 0x1be24fbc3f713eb) (w 0x9444fcc7110f8e 0x27f607f816493f7 0x27fe37d87b90e6d 0x1cca500c49b0bf5))) (q (q (w 0x1daa501c9730d8a 0x1ee438f476b8f72 0x1ec4357471f8fae 0x17ea502c0050e0a) (w 0x281e2ca859b054e 0x17ec15082a704e5 0x282e1d6828a9413 0x1e7437dc7b90df5)) (q (w 0xe6e1cd8a0a941b 0x282e35d87c50cf5 0x1d42507c2fd0639 0xc1c1964a118f62) (w 0x5dc29f85269427 0x285630983388a7f 0xa2a50bc2fd0671 0x162a1cec39d0762)))) (q (q (q (w 0xd8c1f243b1840a 0x1ada50cc1d703a2 0xa8450046b78d72 0x8642cb82730b36) (w 0xf84151828a8d73 0xc1c1a8832d0656 0x41407e80189403 0x20243ff83070656)) (q (w 0x286e1b6837f070a 0x262a3b7c77b0edd 0x814128498b81fa 0xa2a50fc5c3143b) (w 0x4144d24a21861a 0x289633086769447 0x22e2513c3c3142d 0x25441fb4a298bc6))) (q (q (w 0x27d433c4a2b863e 0x28be1bf83fd145b 0x1b6a518c5eb0cf1 0x178c51746db8d86) (w 0xe9449d4a3385c6 0x209a51ac411081e 0x18f432a4a3781da 0x1ac435780049473)) (q (w 0x1ac624686768d5f 0x1bfa51dc3070651 0x1b0c39246ff8d86 0x1a5a51fc339147b) (w 0x290e2038a418772 0x3c44ba4a45859a 0x1b0e3618718948f 0x28ea502ca0504ed))))) (q (q (q (q (w 0x1c1413b4a49843e 0x292e30585868e0b 0xa2a3a8c75108d9 0xe641454a4d8726) (w 0x1e843cf43998756 0x293e317832e8f3f 0x287a528c2f10515 0xc41954a1f85c6)) (q (w 0x2956151832a94a7 0x28da52bc0f10641 0x3641894a3781e2 0x296630789608627) (w 0x165a52dc08d0351 0x45c19f4a5d8bea 0x1aac354800494bf 0x25f410288fa8d53))) (q (q (w 0x1da438746ab8c76 0x1bf63d086fc94c3 0x298e0f681f114ad 0x299635d87c513d5) (w 0x23224f2c9e50e6a 0x299e0fe82050b36 0x1b52534c1770901 0xc341b546d58f72)) (q (w 0x29b61e0833e94d7 0xcf23b0c9470ec1 0xf44494494785fa 0x1aec3e2867694df) (w 0x30a539c5e314e3 0x183c33d4a758122 0x1f1453cc31f14ef 0x37235dc6bb0e22)))) (q (q (q (w 0x198433e471182e6 0x1f16307831e8cfb 0x1f363e6871714f1 0x1bda53dc0730181) (w 0x1c6e38d8a7d8fa6 0x285a53fc0d103a1 0x178c33b4a818782 0x17ac1c486789507)) (q (w 0x11b432e8776950b 0x2a1e16280ae8cbb 0x1962544c08502c9 0xe7c5264a8b8c7a) (w 0xa8e15183b6949b 0x2a3634a89770c01 0x2a3e40485111149 0x29a2548c949063d))) (q (q (w 0x247c0eb81d30976 0x157c2b8491f883e 0x166c24d859694d3 0x2a4e25885708937) (w 0x118a54ac6ff04a1 0x7941fe4a97804e 0x138431b4a99870a 0x2a763e9877c9537)) (q (w 0x2a7e2a983c90d31 0x1622550c1330699 0x2a961908aa38c26 0x1cf43dc87190f02) (w 0xc8238cc7cf0f92 0x16242c6861309de 0x1f0c387877d0cee 0x2a9e2f185c3040a))))))) (q (q (q (q (q (q (w 0x29324e5c9cb0c01 0x2aa6207840b05da 0x18a434585910651 0x18f432d86570c46) (w 0x2aae319859c8b23 0x1a2c317829b0651 0x2940624aad8542 0x2ac626a845c955f)) (q (w 0x2ace0b5816d0dc5 0x181a3e8ca9d0fa1 0x2ad634a8a9d92ee 0xf9a55bc7b90fad) (w 0x260a55cc27904fa 0x2af631e8abb8d4a 0x19e455fc9df0f01 0xc1c5298a3a9583))) (q (q (w 0x137c2ac850294a7 0x50427085089587 0x5044724ac58c92 0xe8c4818a4c958f) (w 0xe541d2828a9593 0xe962e488c8872b 0x16a433c896d0f11 0xca24b6c57d0bc6)) (q (w 0x2b2e13e8309044e 0x2b3602b8059069d 0x28ec067803111c9 0x169a567c3070656) (w 0x2b46300897992f2 0x1e3430087b90f39 0x2b4e16182408f3b 0x2b5631a89c3069a)))) (q (q (q (w 0xf2c1e7854d0dc5 0x1a5425484890bd6 0x1f5c30386010d2e 0x1e343e987b90f32) (w 0x198411885af0f12 0x1e763ce85a895af 0x12c0b14ad98bc6 0xd345668ad295b7)) (q (w 0x2b4e09d8509069e 0xd341618adb0481 0x19844b64add869e 0x2b662be8ad895bf) (w 0x40c0b280270659 0x2b8e2a9890c95c3 0x1db41a0861509fd 0x183c1a0476d8e42))) (q (q (w 0x1e843eb87210d3a 0x2b963c6878f0f72 0x2b942d4857d0749 0x16cc1e881250aa6) (w 0x2b9e4878600874b 0x103c20883db0729 0x2bae30585a695d3 0xf4409285530ed9)) (q (w 0x184c39283408edb 0x2b943ee85a90e7a 0xf44092855315c6 0x73c2ad81848e4b) (w 0x1504267857895db 0x2bc657285a895df 0x1e323c0c7b90f01 0x198455a4ab7956e))))) (q (q (q (q (w 0x1e3e3d0878e956b 0x2762579c55f0aed 0x2b4e56989d98276 0x156457ac53d0ae5) (w 0x1e2653e878895ef 0x7dc15d81370481 0x27f253ec34b069a 0x27c5024af980f6)) (q (w 0x6fc0b58169013a 0x19e204ec1db037a 0x154c42b409f8bc6 0x26842784afb91e6) (w 0x2bf630586989343 0x57a3c1c7a10f05 0x196257fc163004a 0xd6c1514b018c76))) (q (q (w 0xc9a151c32d0656 0xaec2074b038202 0xe7c526893b160b 0x1044179893a960f) (w 0x2941654b098816 0x2934583893b05da 0xcaa583cb09073e 0x277c3db4b0b8c5e)) (q (w 0x277e1eb828a8f6f 0xc9a1b5c17506d5 0x2672586c025004e 0xcc4184899d857a) (w 0xca2198c4110656 0xcb2587c61d0c66 0x15e230ec61d0c66 0x1adc0024b11892e)))) (q (q (q (w 0x6540448ab28d6f 0x29ba559c1db0326 0xee42054b138a6a 0x2c141a54b1586da) (w 0x143c4774b1787b6 0xf9a58dc13b1633 0xf244944b1d86b6 0x2c7e29a867a9253)) (q (w 0xcb2590c283076d 0x15da591c6430446 0xb0c1a74b258982 0xa2c593c30706a2) (w 0x16a2594c6230cda 0x2c9c58e4b2b8afa 0x29541964b1d86a2 0x24003814e94ab))) (q (q (w 0x1f6c3b784fe965b 0xa9c2a085f8965f 0x188c345868d0b22 0x18f432b86290652) (w 0x154c1e483f29663 0x2cd61dc83489667 0x14d44944b378452 0x1cf439d4929870a)) (q (w 0x2ce63ee83f90e77 0x75a59dc3c907f1 0x2cf61f18349058a 0xbd259fc2bb0691) (w 0x280458e4b418536 0x2806183832b164e 0x26225a1c5531569 0x2d1e31e8b458d4a)))))) (q (q (q (q (q (w 0x2fa5a4c2e50ff9 0x1fda5a5c04b00a2 0x24ec2074b4d85ca 0x3c0038106969f) (w 0x2d4e02a834a96a3 0x1e325aacab70d35 0xccc4ec478d8f72 0xe9c1cb828a93b3)) (q (w 0xf6c59f840e96af 0x2d6604580b8967f 0x1bb23f7c2e50fdd 0x198454f46ed8e7a) (w 0x23041c2882896b7 0x11b4508874096bb 0x1d062f185e9085a 0x25a2508c73b07f5))) (q (q (w 0x1a2a4b4cb5b0792 0xcac198862f0bb6 0x53a198c3a30816 0x242a5afc3070616) (w 0xa941134b618aa6 0x1445434b63805a 0x2d8e0fa8b62950f 0x112a338c5df0ce1)) (q (w 0x108c2bf444b883e 0x10de20e84368aff 0x902121c1f70485 0x176c2fc424183ee) (w 0x17ee2ed85fa8bf3 0x892113c1f5044d 0x18f451d422583ea 0x2d9e323835096cb)))) (q (q (q (w 0x284a355c6390d55 0xd9c1894a138c7a 0x26760fa899c8627 0x8e22f8c5d50be1) (w 0x1054216423983de 0x110620b8440885b 0x83a106c1ed0419 0x7b4108420f83da)) (q (w 0x297631f8a5c8423 0x2ab2550c6471541 0x176c5044aad875a 0x2b2e1438aca9413) (w 0x2b7a56cc5b515b1 0x189c56a4adf8b6a 0x1d062ea874095ab 0x1ae2160c2bf0581))) (q (q (w 0x204450d46b98c7a 0x25b62da896c9437 0x2b5a569c33315a5 0x7b42cf4ad78b7a) (w 0x1ad635a80048b3f 0x12356c6ad0009 0x1b2c06640058d66 0x33636680cc8d67)) (q (w 0x9da365c70104ed 0x1c1c13b46cd8e06 0xa66386829884ef 0xd62380c72706b1) (w 0x1cac1ac47038e52 0x1c1e3a9846c86b3 0x11b2386c75508d9 0x1dc428e446d8eae))))) (q (q (q (q (w 0x1c9e3d386168a3b 0x185a394c7a90c2d 0x1eb430b472b8f5e 0x185e3d586168ea7) (w 0x1aca373c7d30dcd 0x1f4c38046b38fa6 0x1c0e3e387028e03 0x1c9a28ec7c70a39)) (q (w 0x1e8436447278f8e 0x1ca63dc87288d93 0x1baa36cc77b0db1 0x1dec06646eb8ef6) (w 0x1b9639e86e4819b 0x1d121acc73d06b1 0x1efc365473d8f7e 0x1ab63e086ac8d97))) (q (q (w 0x1bc2366c7c10d99 0x1ec437a46f18f62 0x1d163d887488deb 0x9da002c7970009) (w 0x1e5c38342778f2e 0x1b763bc86dc8e0f 0x1d723a4c7790e95 0x1de43ba474b8ef2)) (q (w 0x1ad63bc86b48eab 0x62386c7790e19 0x11dc00c475791c2 0x1086210801888ef) (w 0x6220ec41d0031 0x237c00c475d90d6 0x104e20980188ee3 0x6220fc41f0031)))) (q (q (q (w 0x11c400c44238846 0x11f623e801888e3 0x623bac88f0031 0x231400c477991b2) (w 0x1e5e47480188ef7 0x623d0c8d50031 0x204400c47a7916a 0x1eae45180188f53)) (q (w 0x623d6c7f30031 0x5c2404019905e 0x1ebe4378480802f 0x1202006c00d0901) (w 0x21f43d740138026 0x1d5e43e87568903 0xc4a2bfc1fb0afd 0x7ac3ae431383f2))) (q (q (w 0x1dc643d87708ebb 0x108a209c86d0825 0x18f4529442383f6 0x1dd642d87748f5f) (w 0x1dea3bcc8770ef1 0x22143cb477b90ce 0x1e8643987a08f2f 0x1ea23d3c8630f4d)) (q (w 0x217c3d547a9900a 0x1eb63f387ac8f57 0x2ab200cc8230031 0x10543a047b18c82) (w 0xb0600782c08e83 0x286a35cc5cb0d71 0x192456947b9900a 0x1f061028aa48f7f)))))))) (q (q (q (q (q (q (q (w 0x1f1e09b812d0ef5 0x16323e9c9b507f9 0x265c18e458d840a 0xf244db47e7840a) (w 0xdf41bf883a8fe7 0xc0417f8a049023 0xc9418f8203105f 0x2954013822690d7)) (q (w 0x1dfc3f3486f865a 0x5c47247e7933e 0x21f647f800d0026 0x182c39a877f0b11) (w 0x8142f18a3307fa 0x4b420e488f8b86 0x1aec39a48a3826e 0xdf429a83fd116b))) (q (q (w 0x4b447248c581ea 0x2a8c18e48d5826e 0x1f3c3e486c30f02 0x8142e185e30cf2) (w 0xf04092833a91b3 0x1f7451e833a91bf 0xbf41e88ae311c3 0xaac34648e9824a)) (q (w 0x62c33b49978bf2 0x1bb448a81bd013e 0xf4457187dd0faa 0x286e2f186610aa6) (w 0xbf43268993063d 0x26ce4d983f69327 0x1932519c37d0fa5 0x294e1e489b39366)))) (q (q (q (w 0x26da46fc2fd11bd 0x26d448349b785ce 0xc1c10b832c9547 0xdfc1c28826954b) (w 0x265e4cb8688955b 0x1ace18081690d65 0x2b4e17e8a911245 0x4b43d54b698782)) (q (w 0x28343044b6b826e 0x1c543c18588941b 0x236418e8b6d8c16 0x2dbe2f182050b86) (w 0x102c17682f313bd 0xf6c20749df8822 0x277c5ab82ed16e3 0xb8c1bf888e93bf))) (q (q (w 0x23643078b6e911f 0x2dbe018832891b3 0xa2c5b9cacb0612 0x104420587b1057a) (w 0x2d8c0d44b758662 0x127415385f896ef 0x1a2c3468329093b 0x266a5bcc6230c52)) (q (w 0x266e347868d0542 0x281611682331409 0x2dd61d1864116e9 0xcaa5bdc22904a1) (w 0xa2a5b9c30916e6 0x1aba179c2f305da 0x8c42d44b7d822a 0x18bc3484b7f8afa))))) (q (q (q (q (w 0x2e0e17183fc9703 0x9425c2c5d50c01 0x14fa5c3c1ef03da 0x14fe335856309be) (w 0xc2c270813f01b9 0x17c25c4c0fd02e6 0xcea5c5c70d0f26 0x45608a8b8d860a)) (q (w 0x51c5c7c3dd0699 0x21545c8c649060e 0x170c47c4b93917e 0x16c12b4b958b8e) (w 0xe4413b872e972f 0xe4614d822684ef 0x2472397c2310b59 0x140c284854b0222))) (q (q (w 0x15942b1887c923b 0x2dfa5cdc5071733 0x10e449e497b92f6 0x4c00b877a973b) (w 0x183c19c4b9f801a 0x2e8e117833c9743 0x2e960468077018d 0x2e9e0508091017d)) (q (w 0x1c9a5d4c3cd0d31 0x162443a4bab89ce 0x2df25d6c1ed03e6 0x51c4234b7d8232) (w 0x2ec608b833a975f 0x161a4afc14512bd 0x235c4738bb38bc6 0x24025dac4150836)))) (q (q (q (w 0x2ede2ea85d90cf2 0xe3a5dcc661013d 0x1594282438f8e5a 0x1cb62f18a248acb) (w 0x23925ddc92512a5 0x2b1a5dec13f028a 0xad434b4ac78292 0x2f060a38508977f)) (q (w 0x2f0e18183cb0671 0x16b25e2c5d70b11 0x5043cb4bc78c26 0xad419c4bc98292) (w 0x10e02185ac856b 0x1eea5e5c2b31655 0x1040214bcd8f06 0x2f3e2be85868087))) (q (q (w 0x2f4632083a31475 0x2f4e197862f0d19 0x1a625eac5d90d29 0x2f4a5ebc3bd0cd2) (w 0x15f40214bd38c82 0x2f162ea8bc497b3 0x2f6e2f782910cf1 0xfda5eeca4b0cf1)) (q (w 0x1de21ddc3730776 0x2f7e00680170026 0x2b261d188851591 0xd4a5f0c1110a09) (w 0x152c2824be3828e 0x2e7e4668b9e97cb 0x4445f3c43917c9 0xf161e283fa97d3)))))) (q (q (q (q (q (w 0x1eea5f5c6690d2d 0x5c20f4bed8f1e 0x2fc63a2875097df 0x5c00680130f41) (w 0x28f419f4bf391de 0x111c0a4850897eb 0x1cec1fb4bf78c92 0x2fee336869097f3)) (q (w 0xcea5fec14710a9 0x2966489892514b2 0x161a5ffc66b10f9 0x17b42428677157e) (w 0x300621c85048bdb 0xd7c5b94c038222 0x27dc4f5435f8ce2 0x28ec3d782268ce3))) (q (q (w 0x2d9c58e8ab90c7a 0x2c7651e879093ef 0x28b41fb4b738672 0x1b1636286f6945b) (w 0x2932602c7dd0d35 0x2c245838aa90592 0x7e40fa83289553 0x110c2238bee960f)) (q (w 0x1ccc489833a9613 0x1344218846297df 0x30264fa83fc980f 0x117a605c309065d) (w 0x2962606c493086e 0x1dc6034a598786 0x15fe2ee857e980f 0x303e230802908b5)))) (q (q (q (w 0x25aa5b7cb6f0655 0x2c7419f4c118cc2 0x2cac12386009827 0x141260ac79f0b12) (w 0x1cda60bc4470292 0x1a8432b4c198f1a 0xb5616a83c49837 0xfea1e2c0a710f9)) (q (w 0xf0419d4c1d9796 0x1102610c117183f 0xf040df4c23808a 0x8d419c4c25822e) (w 0x8dc19e4c27877e 0x1c2438286b516fa 0x30a625385a696fb 0x30ae06280230185))) (q (q (w 0x19e2536c11714d9 0x3540c34c2d86fe 0x196c22c8578985f 0x30ce26485769863) (w 0x19844984c358ac2 0x74416380ae986f 0x11e42ad8c3983a6 0x30f639387d49877)) (q (w 0x178c546c6611519 0x310634f8954987f 0x310e3ea8915013d 0x286a622c08102c9) (w 0x13c0584a1b824a 0x67404d44bd897a 0x31414f802b093e 0x12e4225449f8182))))) (q (q (q (q (w 0x178c33089ca988f 0x3126596810c9397 0x58c07d806f0ee9 0x40c0b24c4b82be) (w 0x312c627c07b189b 0xcc632083309897 0x4c43ba4c518d46 0x221c6278c4b0256)) (q (w 0x314e02587749897 0x59262ac6471881 0x1e7c3034c5790de 0x316e09d815e98b3) (w 0x58262ec13512b1 0x141a62fc34f0096 0x282c3ea4c618276 0x1cc0b24a0b8cc2))) (q (q (w 0x306a632c0ff18c7 0x270c2844c1b8c72 0x314c0b14c678276 0xf643454c5395fe) (w 0xf6651a83a90816 0x2c02634c06f0841 0x11542844c6b8b92 0x31be098816298db)) (q (w 0x4ac3ba4c7180ce 0x164c1134c73989e 0x1240b24c75806a 0x112c22e4c7782be) (w 0x1aa439f842c98f3 0xcb452a82268e7f 0x3e407f877498f7 0x31fe1f18aa098fb)))) (q (q (q (w 0x320609e81430ee9 0x2d9a641c0fd0ee9 0x2d4e183864716a6 0x2eca642c0550481) (w 0x25dc2ff4bb38afa 0x902643c69512ef 0x62c0de4c898576 0x322e55b86968317)) (q (w 0x2c8a646c3ab1491 0x157c4fb4c8f820a 0xc1c56681490a0a 0x16d42c449f78c8e) (w 0x4146414c918afa 0x7bc0f883389907 0x1c2436e81709927 0x1a8c33088e682e3))) (q (q (w 0x244c3d94c958ae6 0x32661e1833a992f 0x15ca64dc37f11b1 0x1a7c2b94c9d8d4a) (w 0x14d40f289e4993f 0x239c4618ca1870a 0x5dc4168c41193a 0x35445981510296)) (q (w 0x148432285230a0e 0xe143384ca38a4a 0x329629a81dd0782 0x2be44164ca79092) (w 0x32744618ca71953 0x14842918c4111ce 0x32ae03c89fc994f 0x328c4078c5d194d))))))) (q (q (q (q (q (q (w 0x22cc28380d50826 0x149632285230a4a 0x328e41681771091 0x13fa653c3c107f5) (w 0x234a656c5530d7a 0x1f5434b4caf8a22 0x106c20c82fd0e4e 0x2cba658c3c30cc2)) (q (w 0x105c0928b5b0aa6 0x249434b4b2f8832 0x27ac65ac7c31967 0x20b465bc535070a) (w 0x1984597884902ee 0x327c4734cb98786 0x32e629085231972 0x234c65c8c9d1185))) (q (q (w 0x148429188b30a4a 0x32e608184128a4b 0x34465dc0d502bd 0x32fe6278413197b) (w 0x1ecc660c5bb0c99 0x32fc45082fd0e9e 0x148c64a841b0832 0x22cc29288e30a42)) (q (w 0x2aae555832e992b 0x203c292851511c5 0x2f342c34c95992a 0x106c20a85c10c9a) (w 0x32fe26a8570979b 0x1fc2661c5210a46 0x148c1e189b7197e 0x328a662c5bb0a42)))) (q (q (q (w 0x1fc2651c1e303ce 0x22cc6628ca31986 0x3254461852511c6 0x32562f18bcc8a4b) (w 0x328e1c285350ce1 0x203a661c6a70ae5 0xe144f54cc58a2a 0x33262e2858a998f)) (q (w 0x15c2665c219064d 0x15745494ccd8982 0x333e04a89189527 0x23742098181001a) (w 0x15c4267800c99a3 0x334e09a855f0a16 0x157466ac4c90ae1 0x60407f8cd099af))) (q (q (w 0x335c46e841319a6 0x78c2df87f299a3 0x1fc42af82e11092 0x2140408571111a) (w 0x35400b815d099e 0x237466b8cd101a2 0x106420b8cac99a3 0x143c4694cad824a)) (q (w 0x230c2928cd119b3 0x5c006841299a3 0x26864d0831e99b7 0x106417e80f506fa) (w 0x110c6074cdd882a 0x193428785b311a6 0x20b266fc77f0f6a 0x15042a188e7198e))))) (q (q (q (q (w 0x143c469850b002e 0x331e29488dd122a 0x2234670c08502b9 0x1ed2671c64d0b8e) (w 0x331e06a8ce3198e 0x235c671c43308b9 0x3464a84c90886 0x6042a2854311ce)) (q (w 0x234c03d815d026a 0x325620988dd0a1e 0x29943da4cc7998e 0x331c6684a658c9a) (w 0x2282663c5251186 0x104c416810319ba 0x14a466380d10332 0x331e45988c319a2))) (q (q (w 0x102a668c4b703ad 0xc7c1c588e70d46 0xd8c36188a105fa 0x20b43b3810306ba) (w 0x6642788413030a 0x105420c80df01a2 0x13342bb47678a52 0x339e330874e99cb)) (q (w 0x234a64ac7671929 0xc7a674c50f0a16 0x32ec64a4ceb81ea 0x22cc2928cc70ece) (w 0x10541028cc88ecf 0x16fc4464c958836 0x1dfc3da864c9977 0xea43474c95992a)))) (q (q (q (w 0x104c03d8164998f 0x1cba664c15f01aa 0x602676c41b082e 0x143c07f88d319a6) (w 0x237466480d10826 0x32e23b3c7670a4a 0x17dc1574cb981a2 0x1d9c66245f7812e)) (q (w 0x13c43b083f68ecf 0x105420c80f506fa 0x1d845b788a08ec3 0x106c20a83b08ec3) (w 0x334e54a87869993 0x3fc0d4802302b9 0x33c64c188d299df 0x32679c73b07f9))) (q (q (w 0x33d62bc8561092e 0x327c2b08aef0019 0xd740c381850a8a 0x15ca67bc69f11ba) (w 0x1a34336818719ea 0x18e446e85450d1e 0x1d8267accf70d3e 0x15dc26687f103ce)) (q (w 0x3429485610786 0x6041b4868d0a82 0x33dc67a882d030a 0x149445988dd0d3e) (w 0x104c3b388e30c72 0x1a7c4cc43699186 0xc4c1b381850c5e 0x1d9c471852506d2)))))) (q (q (q (q (q (w 0xda63118c1a8627 0x102c1b1818707b2 0x1a8431c88dd10da 0x238c18985250752) (w 0x1a8420543d98ece 0x266636187868ec3 0xd743b0c3630ec1 0x149418983d9030a)) (q (w 0x26ea189c76711c6 0x21b42058411057a 0x1a84345876111ba 0x1a7c34643d98c72) (w 0x26ee2a086390ec3 0x21243f8856119c9 0x64a67ac1dd03ce 0xdf407a831f128a))) (q (q (w 0x33d419588a105fa 0x14a434f8545105a 0x18e406880d902ce 0x26ec00b86390ec2) (w 0xf6646e83d91186 0x3d43a7870f063d 0x106c20c82fd06fa 0x1d8419588a08ec3)) (q (w 0x32b442447618c72 0x3643b0882d02e6 0x161a06cc3c301a2 0x235c34c87618fa2) (w 0x150434785e10be6 0x152c2ae85b3002e 0x36446985070ca6 0x106c20a88dd0d3e)))) (q (q (q (w 0xf0c06a80db0c72 0x3641b488c281b3 0x2ec206cc6230cbe 0x18e44c1436985fa) (w 0xf624ddc6a1128b 0x1fc0ad40d981b2 0x33d629484f087b3 0x105420c80f51341)) (q (w 0x19144ac81829343 0x6f4375871699ef 0xf0408b81e11222 0x5cc1d788491142) (w 0x59c283854b19ee 0xd741b680d501b6 0x256267bccaf0c8a 0x14444698cf98c8a))) (q (q (w 0x33dc46183a90306 0x3641ae8cbd101e 0x22cc18980db01aa 0x3663b388e30a4a) (w 0xfea06dcbef07ed 0x18f4195418385c2 0x16f4544888c8627 0x239c65888a11972)) (q (w 0x32e6352865a8a4b 0x16cc65c85251185 0x32f655b85a68a4b 0x33de20d84170d2e) (w 0x239c29286610786 0x22cc3b388e301b2 0x239c3308cf68a4b 0x33f61bf809e99f7))))) (q (q (q (q (w 0x1a5c16683b9081d 0x1e3c3cc87d90c0e 0x15dc26085a7137e 0x16cc352841b082e) (w 0x33fe47386611972 0x106c20b8cbd0d29 0x32e42d98d018cc2 0x14944618cff0a96)) (q (w 0x364473876711c6 0xb344bd88d68a4b 0x103c2e4888d0982 0x1a9432d894b0aee) (w 0x1a5c1dc83c31186 0x105c2d3878f0fb2 0x36447386610836 0x25ee459876711c6))) (q (q (w 0x195a67fc11b09fd 0x152c6804d038d4a 0x25ee06c88e712f6 0x32ba680c5b30cb5) (w 0x32be31e86590c8a 0x33fe20c841719fd 0x2124682c3d106d1 0x28f467f88d30abe)) (q (w 0xbf43a9872b0ede 0x152c330841b0832 0x106417e87528e57 0x32ba3a9c6610836) (w 0x1494407897b0b66 0x230a292c76711c6 0x14944508cb11972 0x238c459897b0b66)))) (q (q (q (w 0x36606c88e70ece 0x22345da89c119d9 0x140c02b85068a4b 0x25ee03781628ecf) (w 0x17242d985cf0a49 0x2b2a657c8b30a4b 0x1a42565c63906ba 0x6141d7832f0332)) (q (w 0x18b431a84df1596 0x1d9c45081fd0bc2 0x235c664858b0b0e 0x1c007841b082a) (w 0x223431c85b30c8a 0x2b2e22485048ecf 0x31023b3c5c90ecd 0xf0c34d4cc98c8a))) (q (q (w 0x191460d88c31a0f 0x1dfc3ec87670a96 0x2234676878b0f1e 0x22cc65785cf0b66) (w 0x1914329476781b2 0x34263228658995f 0x1a94685ccb11185 0x343e2de8cf69a1b)) (q (w 0x196431e8d0d1141 0x1962686c6450cb6 0x34344738d118c72 0x1d9e3b386451166) (w 0x1422686c1450a19 0x243c2ff4d1380aa 0x12cc2b3490f8b0e 0x34562b985790a46))))))))) (q (q (q (q (q (q (q (q (w 0x2282597cb2f1185 0x13fc3b787530626 0x4c26485770a96 0x15140cc854311ce) (w 0x61c0c0836706ba 0x237420b8d150a42 0x2124092800f0832 0x2cbc473418191a6)) (q (w 0x21240c0869f0d4a 0x189435c418191a6 0x16d403888d70cb2 0x33dc31e888d0b66) (w 0x32c41e188a11a1e 0x1a9447388c30cc2 0x22321b3c8dd0d3e 0xf0c330894b1a1e))) (q (q (w 0x1e3c68085a68ea7 0x106420b82fd0c2e 0x235a30bc6610836 0x172411882e515b2) (w 0x2aa432d888d0fe2 0x230c30b88a11296 0x185e46e886d0ea6 0x1d4e3c88a3d13e5)) (q (w 0x105c68785b10c1e 0x1fc61e182310836 0x22cc06c83670cb5 0x148c2908c9c9553) (w 0x2cbe61a8aef0026 0x2aa42e787f11119 0x185c4738b2f1186 0x1d9c1b3818111ba)))) (q (q (q (w 0xc7a0c0c8b301b2 0xdf418f436785fa 0x1d9e1c5831e8c2f 0x169a3f8c3d10675) (w 0x1a3a554c64d17da 0xbf43934b2f9622 0x34062af895e97db 0x33624e4c5231391)) (q (w 0x331403781630272 0x3660c088e301b2 0x11720c0c4cf0ae1 0x345e2678d15885e) (w 0xf0468cc1e107ed 0x34763d9864c9a37 0x138406e4d1f937e 0x348609780fb0616))) (q (q (w 0x26e628589b90025 0x336e46e801319b5 0x2b2a691c38514c9 0x1172565c55d0272) (w 0x345c4dc4d25899e 0x345e0378139088e 0x3362693c2ad0bf5 0x348603d84131a42)) (q (w 0x58a694c5610ae1 0x34b60378d2b8272 0x3ec6624d2f998a 0x34be0198d2f0826) (w 0x4e42238d251371 0x40c07d841300de 0x203c69789b991ba 0x349628788d30a2a))))) (q (q (q (q (w 0x3640b2806f1a41 0x336a662ccc51a4a 0xfd2690c5590aba 0x267c18f4d258786) (w 0x15842ad8cda9a5f 0x26861c589a09a63 0x150c4738d33905a 0x2ed269ac5290a82)) (q (w 0x1ec2d9845d0866 0x4bc2098cdf181e 0x336c67484430272 0x239c4d0882d0a7a) (w 0x1454407850f11a6 0x337e17e8d350a52 0x157446186a30aed 0x14ec4168cdb19ba))) (q (q (w 0x234c69a8cdf0a8a 0x337629482fd0a1e 0x14ec66fc4c919b5 0x336a69bc49519d3) (w 0x268441684c90a7a 0x34dc47384950a52 0x11824d0c2fd19ba 0x1c743f84cdd810a)) (q (w 0x141c39388490222 0x149c311865f18ba 0x36420d841909be 0x331445089a105fa) (w 0x203c28788d31166 0x335c66d4d378a2a 0x331445089a11a6e 0x348428788d31166)))) (q (q (q (w 0x117269bc50f11a6 0x104c2188d3980f6 0x58c09c812f0a02 0x34dc267850f11a6) (w 0x33b269dc515101e 0x32ec32687b3137e 0x22cc69d8085111a 0x133c2b88515101e)) (q (w 0x331445089a11a6e 0x1bc22549a19166 0x2a2c231845b0c8a 0xbf469a4cbb8a4a) (w 0x150424c8cbb1142 0x10bc65d4cc588de 0x11bc67d85b511ae 0x15e435288c30786))) (q (q (w 0x33142bc869f198a 0x1a9468588e69977 0x22842bc8ced8d3e 0x15e265dccc51976) (w 0x26844718ced0a82 0x1cac4594cc59166 0x331469a856f11ce 0x32ec40782fd19da)) (q (w 0x1cae45989a111c6 0x203c662c51119e1 0x5c2678c63d1976 0x6f41c283830572) (w 0x346c1dd8a6d184a 0x157c424811703c2 0x1bb43b58cff11a6 0x1f743eb873b147a)))))) (q (q (q (q (q (w 0x239c46183c312c6 0x152c678869f0d4a 0x11ac00188db10d2 0x28c2001ccbb101e) (w 0x150c2b841718706 0xae629a89e4837b 0x230c0de8ca11059 0x203c34f86a511ce)) (q (w 0x1cac45080031976 0x331445989a111c6 0x203c39588a10c7a 0x268447188b31976) (w 0x105c2d985a68007 0x32621ddc9bf0836 0x1cae08d846b85fa 0x34ca434c5b51279))) (q (q (w 0x196a46dc5290a7a 0xeee4d088e30776 0x28c64d0865b11c5 0x18ec5da85b511ad) (w 0x34c42bb4c258c72 0x105c118876d1092 0x1db44a5888c8edb 0x169c3c7898311a6)) (q (w 0x22cc20d8417184a 0x1df400189a111c6 0xeee51885b30776 0x17ea3b6c63d0cad) (w 0x165c1948a318556 0x86432c86250c52 0x16cc2da888d11ae 0x239c3308cf71a1e)))) (q (q (q (w 0x33b445083c30c7a 0x22cc00186a51186 0x268447183bb0d3e 0x22cc29286588007) (w 0xeee33989a111c6 0x149c2b685250cb5 0x36445986230c4e 0x19cc00189a111c6)) (q (w 0x228417e88da8a4b 0x186c30f863d0a4e 0x22cc66f85250776 0xc4d088e301b2) (w 0xaac2e485f88777 0x337c335868d0d12 0x18e4001865319d2 0x238c1dd88e70d3e))) (q (q (w 0x149c66f42ab9342 0x188c3138ce901b2 0xc1dd88e70556 0x21241e88cac81b3) (w 0x12cc4698cdb0ab6 0xc45980d91a42 0x181a001c003099e 0xdfc18e40d985c6)) (q (w 0xeee1dc81d28557 0x149646b85c31769 0x57a459ca3d1809 0x31a46dc82d0202) (w 0x8a413549a18126 0x30960378476980b 0x117a650c06f02b9 0x2c2466d8ac5184a))))) (q (q (q (q (w 0x309600188dd10da 0x141a656c0850f7d 0x309465dc4df1a42 0x3096001813b0c92) (w 0x309661284cf08c5 0x1efa662c1e30fe5 0x104c66fc30f09c2 0xc612808500de)) (q (w 0x33a626f8506984b 0x19242678cbb19b5 0x118c22f84b10006 0xc09d8c2500f6) (w 0x25ee09b897a984b 0x2c02612cc2519b1 0x30944718cbb8c8e 0x4dc62f4c258006))) (q (q (w 0x336e2e48c2498bf 0x16cc20d84171551 0x2aa666d88e3184a 0x30962a584c10ae9) (w 0x58a66dc64906a5 0x4ec310861f195a 0x4045004cad8006 0xdfc1c288a1105a)) (q (w 0x2ed43c187cb013e 0x1a942d988c30cc2 0x4ec65686570cb2 0x2aa446b88dd10da) (w 0xc62a88e70c8e 0x4cc46d88a0905b 0x27c424837f070a 0x1e0c49287cb16b6)))) (q (q (q (w 0x230c3308bb50efa 0x195c32c86a50b66 0x239c3238aa911ae 0x20b4469800318aa) (w 0x14a4618816291b7 0x30c620a841909e2 0x57a5dac5b31769 0x13c2618cc3101be)) (q (w 0x105420c80f50a6a 0x4dc09684131952 0x2ed43c287651862 0xc62a88e70ca2) (w 0x236c31e88a11552 0x194604281628833 0x212444687858266 0x24943c08b5b0a4a))) (q (q (w 0x198404f87c30f92 0x106465c88c306fe 0x234c46d863d1142 0xc62a88e7105a) (w 0x235a20ccaa911ae 0x10644718aa90b82 0x21464a888c8a4b 0x2aa446b841911c6)) (q (w 0x236e31a834c905b 0x58a554c37d14a5 0xc09d8525105a 0x149620c88e319b2) (w 0x234c09d89b919c1 0x228420c88e30a1e 0x902416c0030a4a 0x26e462f834f164e))))))) (q (q (q (q (q (q (w 0x143c46986490276 0x2284183841911c6 0x106641680030a4a 0x1496014803302c1) (w 0x104c562844f02c5 0x1064001813b0a4a 0x20b609d81628827 0x13463349b98006)) (q (w 0x26e45dac6490096 0x3364209c0030826 0x8fc22584929373 0x21b456e85cf010a) (w 0x191c310834f0826 0x149431d843708de 0x106400189b911c6 0x196422b81628827))) (q (q (w 0x238c32384190826 0x592209c0031372 0x104c45180290066 0xa6001841910da) (w 0x31aa209c54b0ae1 0x190c19644198c8e 0x3ec1964525860e 0x169a4dcc6430432)) (q (w 0xca220dc41b082e 0x25c256ec2190612 0xcc21b497185d2 0xf2c1e786e29863) (w 0xd601a822498bf 0x2fea633c63d1305 0x1ea25fdc28b073a 0x20640068013002e)))) (q (q (q (w 0x29fe0678a7e992b 0x4a654c3630309 0xa2a656c4c9099e 0x4cc0564cd986b6) (w 0x2b65438349009e 0x742417c82f063d 0xe2433d4ced9952 0x33de09d850499e3)) (q (w 0xaae0f681f10555 0x216267dca2710c9 0xb9c17187e500fe 0x28f43ee869699ff) (w 0x27cc687c3c31a17 0x7bc20c88611a43 0x7bc56c4d3183e2 0x34c63308d3110ea))) (q (q (w 0x33fc698869f1105 0x2e1a67fc6a510ca 0x27fe17183fb13fe 0x33fe06f8cff02c9) (w 0x9c2698c6471835 0x1a7c32b4d338b9e 0x21c269ac6470c7a 0x4143ae81490a22)) (q (w 0x2b7c43a4d37819e 0xe1432c8d3b8b92 0x18f40f78d371042 0x34de69a88830c8e) (w 0x191c32c81ef1a75 0x34dc1958d3b86da 0x34d4441863d060e 0x34d469d88829a6f))))) (q (q (q (q (w 0x2d1c4324d3b8c7a 0x16cc4ff4d379a6e 0x1d741528b4a93ff 0xf8407e828b133a) (w 0x7a441e88210fca 0x21e40f581e103ca 0x9744ff88589043 0xd3c1dc88210cb2)) (q (w 0x34ec19587af0652 0x191c593863d060e 0x219212ecd3716ce 0x262412e88218d4a) (w 0x178c2c4425d8c7a 0x20f41dc8aa093ff 0x1e3c3ec8b5b0d2e 0x19840f981ef0b52))) (q (q (w 0x1f645208b669697 0x16a4438878f0276 0x2d1c2d988651696 0xc1c0f981ef1516) (w 0x198412e88030c8e 0x142212ecd351106 0x143c4384a418276 0x34d628a887e9697)) (q (w 0x5244c34d379006 0x1bf43dd864c930f 0x34f62d9864c9a77 0x34d269fc5151005) (w 0x35064018d3584ba 0x16a44df87b31a79 0x21fc2d981f303de 0x143c43f4d4384ba)))) (q (q (q (w 0x1924438825d1a8b 0x352609d8b4a9a8f 0x33626a5c25d10fe 0x1e41938273053a) (w 0x353643c81eb042e 0xa746a7c08504e5 0x29341cc835b076e 0x7ac19683270c82)) (q (w 0xd445938d4310f2 0x35466a383071a96 0x28046a9c61f01b9 0x84c14583d706c6) (w 0x7ac6a6875d1aa2 0xd445938d4310f2 0xc1c6a5834f047e 0x40c3ae4d4d9a8e))) (q (q (w 0x8fc6a68d5181f6 0xc1c6a38d4b069e 0x352e12e887f1a7e 0x200a6a6c1dd07ed) (w 0x2c9c12e887f1a92 0xd3a6a3cd351a8e 0x4ec0378d498482 0x351c6a583071a82)) (q (w 0x2b346064d418c92 0x4ec0b08d510206 0x34fc3248d43060e 0x350e12e887f1a82) (w 0x5846a3cd171aa1 0x21e469a88030276 0x21fc5a58d411a86 0x2ed40b1416184ba)))))) (q (q (q (q (q (w 0x1b403382f684bb 0x1ec415e813902c6 0xcc4208840b1aa2 0x7ae0f583a30d46) (w 0x1f9417086c5049d 0x16c036806710b2 0x1b160f681f103de 0x34d643f869f1305)) (q (w 0x7ac43286c51a55 0x2162362c16110c2 0x35445444d2b8b7e 0x27ca362c6c51a56) (w 0x3472695c1f103de 0x1b146958d419226 0x58443081eb10ca 0x16a20f5c6411a6a))) (q (q (w 0x16cc362c1f303de 0xe8c4f988649a6b 0x34d43c88a3d1662 0x7c40f7869f0cb6) (w 0x2cc60b0886110f2 0x2cc443f81eb1695 0x325e64b833c83d7 0x34d62a085f90d15)) (q (w 0x21fa0f5c1eb1a7d 0x16a20f5c1eb1662 0x19846904b3196aa 0x58443081f103de) (w 0x1a525aac1eb1106 0x2aec4324d218a96 0x1d3a5aac63d16aa 0x34fe0f981f109b2)))) (q (q (q (w 0x178c69f877d1921 0x172465c4d3f83da 0x21d43308d3e9a87 0x21c40f588831a86) (w 0x34ac4304b5596aa 0x34fe5aa886502c2 0x19846a5c3c30d2d 0x34fc51e87dd1aa3)) (q (w 0x5844308b5510ca 0x1c9a0b0c1eb1106 0x19840f981f109b2 0x2d560b08d3683d7) (w 0x1d760978c4f0eb9 0x2eb643a85e31759 0xe4e321839315b9 0x19343d989bf0d89))) (q (q (w 0x345c3ae815e9a6f 0x2d2c43c8d4710f2 0x1d765aa816110fe 0x1d7443a85b70c99) (w 0x16a243cc16110fe 0x21e43d98b4b937e 0x1d7443a85b703e6 0x5860f7816110fe)) (q (w 0x1c8437e82e5049d 0x16c040833d0fca 0x7bc0af81650222 0x1932127c1ed03e2) (w 0x2d8441e475d8b8e 0x16523f2c3b907ba 0x32e4432483d892e 0x37c12748799a56))))) (q (q (q (q (w 0x21643c386c30642 0x7c42e485cf175a 0x217443c85b303da 0x1c72127cd4502c2) (w 0x21fa0f5c24f03d6 0x32e2127c50f1972 0x143c43f88798b9e 0x24943f2840a96ab)) (q (w 0x2eb446c877d06da 0x218435285c910ea 0x16cc5aa885903d6 0x2174287887f049e) (w 0x1f0c04f424f82c2 0x7cc0f886610e9e 0x58442e837f09b2 0x21d2127c24f10ca))) (q (q (w 0x143c43f824f0832 0x298a0f5c1eb10c2 0x339c0b0885d0e1e 0x200c26c81f303e2) (w 0xab42fc41eb83d6 0x1022156c4a1049f 0xc741dc82cd06da 0x1bfc3618c93170e)) (q (w 0x21740f681f1147a 0x130422d440982c2 0x200a3f2c4250872 0x7c4531832119fe) (w 0x200e0b0885d03da 0x1e4451e840919f5 0x252c2d988590d8a 0x58442e81ef0cb6)))) (q (q (q (w 0x1b162a2868c8813 0x1a7c62a840910c1 0x7ac4418d450813 0xbae1758aae83d7) (w 0xfda531c4b30af1 0xc341b54aaf8792 0x2d5615085f8861b 0x7cc0f78b4b0e1d)) (q (w 0x16f45c341f38b66 0x2d2e38a86fd05c6 0x7bc4bf8a2710c1 0x27ba430c16110ba) (w 0x21d444185e306fe 0x2174430863b0c72 0x1f3c387891302c2 0x2d2c42c85cf0d86))) (q (q (w 0x218443c886490c3 0x208643088209697 0x21d444185c31759 0x1c543c1863b0c72) (w 0x194a430cb4b10b2 0x7ac43886451042 0x200c0f9c1f310c2 0xaae15588829007)) (q (w 0x7cc0b0885d0812 0xdb416684108813 0x216418e82511043 0x2eb43c386ff0b9e) (w 0x260c60d863b1106 0x19140f681f103de 0x58442e81eb10e2 0x219440185b303e6)))))))) (q (q (q (q (q (q (q (w 0x7be65c81ed8812 0x200c32986390555 0x7cc0f681ef10ca 0x21c40b0885d0c8a) (w 0x93c347416183d6 0x34da0f5cb2f0352 0x5860b0887f0b76 0x2ac20f6c8db0a0d)) (q (w 0xdb420841ef884a 0x7ce55b869483e3 0x12f2014c029101d 0x128469341cb8396) (w 0xaae24c8c30849f 0x2f62204c5b71655 0x190c64644a18b6e 0x16de3248986897b))) (q (q (w 0x1aca401c64315b9 0x16f45bf46b381ca 0xb560f182d4901f 0x2de2160c4790581) (w 0x17545c548598c32 0x17b624385ec90bb 0x27da430c6a313bd 0x240874865968e)) (q (w 0xc2c4dc41098212 0x117c0198c0c821f 0x226404187fa90e3 0x226403888e490eb) (w 0xec62be83b090ff 0x6a2441cbaf1161 0x58439f42ad855a 0x236e32386548e7f)))) (q (q (q (w 0x1e4a4c3c57f0c6d 0x13542bc474b8e96 0x26e6288880c8f27 0x277e19089990b15) (w 0x29424fbc5cb04d5 0x200c13782730576 0x28542d44a518432 0x2b762a9884e942b)) (q (w 0x8e2597c8f717bd 0x125c2fc4b4b8076 0x3c003810c96f3 0x161e2f2858696ff) (w 0x318a108c28f0421 0x3ec0af4b878206 0x5c3d64b8b825e 0x2eb63fc8013001a))) (q (q (w 0x1a42531ca630ae5 0xacc3034baf8a8a 0x1f063bf87c097b3 0xf0c17e8bef07e9) (w 0xb1c1548cd897bf 0x74c0e881a3034a 0xce402081288347 0x13428241298676)) (q (w 0x24fc32642c78092 0x1a6a5f7c90d127f 0x179c3714a9d953a 0x5842c58589091a) (w 0x199c2a686949863 0x15342a886e298c7 0x1cec1fa4c8d82c2 0xbfc3494c938f9e))))) (q (q (q (q (w 0x134c266800c8d27 0x2760b0809c99b3 0x2b5a559c1611565 0x5844354ad782c2) (w 0x28160b08a0490d7 0x12354c1610d51 0x584356400582c2 0x1ade0b086b68d5b)) (q (w 0x1ad2357c1610d5d 0x58438446b582c2 0x1c2e0b0870a8e13 0x1b2a382c1610e09) (w 0x58436646cb82c2 0x1b8e0b086e28d9b 0x2df213bc16104ed 0x58462f4b7d82c2))) (q (q (w 0x5860b0882e98bf 0x2392417c3c91a31 0x28aa673c0f901fe 0x8144484cfb81e2) (w 0x173c6a74cff91d6 0x349e03f82689a33 0x2caa695c22904d1 0x2fe43ee4d378452)) (q (w 0x15f42da8b3097f3 0x1aa635486c69a7f 0x1b1e10786b50de5 0x8e638286f50471) (w 0x11b2379c5cb1975 0x184c2d446b78d6e 0x351e4df833d1a8b 0x342c50b4d4f947a)))) (q (q (q (w 0x141a6aac235079e 0x355e27086490282 0x18d4313813b0699 0xc7c00f86c69ab3) (w 0x8842cc401f863a 0x1b1e25485fe8443 0x1e7c3d989250d2a 0xa0c1d94d5b8f76)) (q (w 0x8ec51043b384f2 0x28863238349069a 0x267c29a80f514f1 0x40c5914a79922a) (w 0x33ae1be8cea9abb 0x1a5c12886fb0fad 0x1bee33085bd0462 0x1bec0fe85c90b2d))) (q (q (w 0xcea37dc5dd0bb6 0x1a2a6afc2fd0236 0x35862ed85df0c7e 0x25d26b1c38b106d) (w 0x2d844294d6581be 0x144c4774d6787ba 0x35ae28a8c949ad3 0x1a2a626cb0d1899)) (q (w 0x35b62ed85df0c82 0x57c19580d70ead 0x31c417b40d798ee 0xca41f4875704ca) (w 0x35c314864701f6 0x9fc31e865b0cae 0xffc6268289050a 0x34b43ab40d78806)))))) (q (q (q (q (q (w 0x23fc2878bf31716 0x11ec23a8c4d01ae 0x2c6206bc3ff08fe 0x95402d81630272) (w 0x8c419c87210dfa 0x22f2132c5bf05fa 0x9961dc826512f6 0xbf4626cd410675)) (q (w 0x16ec0888137117a 0x99444b806d02c6 0x35c45583b9059a 0x2fcc097865084cb) (w 0x11fc23d84750a1e 0x2c626a0c2650eae 0x4b418789c30f7e 0x58c06781648f7f))) (q (q (w 0x1bf412a805b1adf 0x22f41188a170e42 0x225c12085bf0f7e 0xb3413287571a82) (w 0x35c45583b9050a 0x1efe38d825484cb 0x99c44b8231142e 0x35062d982cd00b6)) (q (w 0xbf411887bf0675 0x35c64a483208f7f 0x35bc3ab813107d1 0xa141998d4102c6) (w 0x35c45583b90512 0x100c13288ff0cb6 0x4b409b87569ae7 0x12c13382409aeb)))) (q (q (q (w 0x18846ba8163069e 0x35cc45e86470cae 0xa1413288ff0cb6 0x30fc59742658806) (w 0x195c60d863b1206 0x16cc23f847b08ea 0x30fe28788fe84cf 0x196c61f426784ce)) (q (w 0x214c477855304ce 0xb341ee813b068e 0x99e1328aff0806 0x23fa1a3c6390d15) (w 0x9bc2d9894b189a 0xee403c81650062 0x90c57f81110806 0xbf41328007050a))) (q (q (w 0x99c45e80d71156 0x35843b389029ae7 0x37c07f88f7106e 0x35041288165040a) (w 0x267c11882cd0b66 0xcec39086fd0e3a 0x1d9e57f811105fa 0x59447b80330b31)) (q (w 0x94402d81fd040a 0x196c47f85bf0f7e 0xcec39086fd0ece 0xbf46b988970462) (w 0x2bfc0888267117a 0xee42ed82cd04ca 0x35c45583ff0806 0x8c44fd832081af))))) (q (q (q (q (w 0x8c450b426585fa 0x1d9e1188a5e84cf 0x18da3dfc92512b5 0x35c6b549fb860e) (w 0x297e23a847b08fe 0x35061dc82cd1395 0xd1e2ed85df068d 0x23fc1a38d411205)) (q (w 0x16d420183ff14be 0x19846858d5e9a83 0x257432288ab11de 0x236c2cb8655117a) (w 0x176c14482850b96 0x35c64a83b90bba 0x240c23a847b08fe 0x18ec20183ff068e))) (q (q (w 0x297c47f8d4111ee 0x240c1dc86fa81af 0x195237dc63b068e 0x22f432386558b92) (w 0x35c44b863b0df6 0x297c47f8d4111ee 0x35e166840307fe 0x1d5a1ffcd3b04ad)) (q (w 0xd2c45e46fb958a 0x256a46dc2290462 0x214c45e8a5f87a2 0x20645f98c5d14fa) (w 0x1ecc49285150a1e 0x18fc47f89030c9a 0x186430f86210c76 0x35c23f847b08ea)))) (q (q (q (w 0x29f647b88970b7a 0x35bc0b181390ead 0x143c5f98d6b1a17 0x16c23f847b08ea) (w 0x172447f4d418866 0x7f42cb859d1a82 0x17742ed825104aa 0x1bea6a0c8970b7a)) (q (w 0x23fc2878bf30292 0x1bee2e4844d0866 0x357e23f847b08ea 0x19243238c3f11dd) (w 0x165c01a830711b6 0x17742ed827f1abe 0x225c11888bd0692 0x19246b440358452))) (q (q (w 0x35d41838c9511b6 0x11ec23a827f044a 0x8c445e834908fe 0x32526afc229112e) (w 0x11fc23d84750a26 0x3ac1904d6191de 0x236c0d082fb106e 0x35840a38649185e)) (q (w 0x1ef43618165192a 0x88c01688ab0c9a 0x172447f8d5f0062 0x11fc23d84750512) (w 0x8c445e83490b7a 0x16542ce8229112e 0x176c02d8249006a 0x1672016c8970bba))))))) (q (q (q (q (q (q (w 0x95c0fe85970df6 0x8c445e8349005a 0xb3453e8d410452 0x176c23f847b08ea) (w 0x23dc2de80d70bba 0x31aa016c405112e 0x1a9447f40358c8a 0x1bf43dd864d0b2b)) (q (w 0xb644b85bd005a 0x16a237dcc010b5d 0xc7c17d861311b6 0x22f436189bf0c92) (w 0x264c3de87b317e6 0x22ac07a864d0a1e 0x11d41d483a3106e 0xdb42de847f08f6))) (q (q (w 0xdb429489ea94fb 0x1a52600c9030816 0x30043308607184a 0x1eec48a89250f3e) (w 0x240c3ae87b50f66 0x23fc2de840b14fa 0xb444b80d7059a 0x30062f586e294fb)) (q (w 0xb4612c5c90cb5 0xd2a016c8f714fa 0x8c412a4a7d8482 0x357e21c88689a83) (w 0x1fe426a85d108c2 0x160444b805b00c6 0xc1c46d4d61805a 0x350445e4d698c92)))) (q (q (q (w 0x95410288ab1ad2 0x35826b5c5b904ae 0xb432585b91a3e 0x8141324d61912e) (w 0x37c08188bd1156 0x58c0b28d0b0276 0xb3402d8d611032 0x99601688970b72)) (q (w 0xb341328d3b1ad5 0x2fcc44b85b901ae 0xb423a847b08fe 0x34ee4df880e84cb) (w 0x1a841a34d618dee 0x35ac2f189029ad7 0x32141a64d6b86da 0xc7417d8c858696))) (q (q (w 0x16246b088bd1ad6 0xa1437c899f0efe 0x19142dc857d01ae 0x11d423d847f17e6) (w 0x225c102826511fe 0x188455d4d6b805a 0x8146b5825111b6 0xb42dc80d7059a)) (q (w 0x11fc5f98645112e 0x99447f847508f6 0x8c46b488bc91b7 0x334e66985889ad3) (w 0x1a846b5cad91205 0x18f46b489831ae7 0x11d423d847f17e6 0x35a446d88aa9ad3))))) (q (q (q (q (w 0xb444b80d7059a 0x29f2132c26511fe 0x236e3238b53060e 0xa144818ac9068d) (w 0x22f41188d7315b2 0x225c14280d711b6 0x99253ec02d059a 0x29f447f82658a1e)) (q (w 0x32143108d0294fb 0xa1413288ff0c8e 0x3584128426581ae 0x99445e82311ad3) (w 0xb3453e88ab040a 0xb644b802d0b72 0x130420586850af1 0x2c6c45e42658d7e))) (q (q (w 0x21406f81631326 0xdb456488ab1512 0x177c16682650d16 0x240c06b85db050a) (w 0x145440c802d0b76 0xd2448b816284cb 0x1a8c13249179636 0x21e447f42659206)) (q (w 0x2c92132c02d04ca 0x1e7c34a87a50a96 0x19843d987bb124a 0x252c47f85bb0c9a) (w 0x29f613282cd005a 0x214c646813517e5 0xf2c1e785e90bd6 0x1a5434b860107a2)))) (q (q (q (w 0x1ecc3dd89250f3e 0x22f404281630c9a 0x23742e982cd122e 0x11d423f847b01ae) (w 0x101401682650cc2 0xb653e859514fa 0x29f401685bb0b29 0x325428a8594805b)) (q (w 0x11ec23a8a7d005a 0x2b246b6402d88fe 0x265206bc903050a 0x1d5a132c7571aea) (w 0x2b6a202c0fb0206 0x7743f9459580aa 0x29f649f890a922f 0x14e02b80531431))) (q (q (w 0x57407f80f9083d 0x23dc4ae85969593 0x17742ed8289050a 0x24944e2833892bb) (w 0x2b6e3de87b3147a 0xdf44818baf106d 0xfea592c8ab06fe 0x141a6b6c3c903c2)) (q (w 0x4cc0b149c39386 0x30a461386e29ae7 0x182c3338489052e 0x18043038beb0c1e) (w 0x23742e985bb0d2e 0x24944df8913059a 0x35de01688cd0786 0x118a6bcc0570895)))))) (q (q (q (q (q (w 0x9fc17c84d50106 0x25726bdc02d050a 0xcfa4aec8f70c86 0xf0c46644fd89fa) (w 0x2e2c3ab4d7d805a 0x145440c4d7f80da 0x2c626c1c0851b03 0x206413782171a16)) (q (w 0xd226c1cd830a2a 0xee46be88bd0276 0xb446682cd07ea 0xbc01989189afb) (w 0x18fc62e84370012 0x2ebc2a286190c3e 0xdfc41b89031af6 0x11d42ef836d06fa))) (q (q (w 0xb446685db08fe 0x36164d88cc09af7 0x20646bd8d7d0e6e 0x360c4558b190a2a) (w 0x35ee0a383489633 0x35f60d3802b0349 0x272a4a8c95107e9 0x1a7c4818d838b6a)) (q (w 0xfd465987329b0f 0xdfc6c4c6610786 0xcb408083b69b17 0xf0c6c343b78652) (w 0x257432d897f117a 0xb446682cd0c7a 0x196a6c3cb1911fe 0x360c4818d8d8d3e)))) (q (q (q (w 0x363e58c88ff059a 0x25fc6c8c6210695 0xee41e188bd0c8e 0x362c34f89029b27) (w 0x18ec4bf88bd0cb6 0x22ac6c98d8f11ee 0xb3458c88ff1b0e 0x35a258cc02d119a)) (q (w 0x35a62dc8231040a 0x28126c3c08108c1 0xbd26c5c2ff0602 0xa14016827f1632) (w 0x363e1e488529633 0x28f41188bc713e5 0x2f1e3d989bf0f7a 0x22f26cac27f05e9))) (q (q (w 0x1aa40324d7b9af6 0x1aa6080883680cb 0x365e331852b0ced 0x173c142802d1b29) (w 0x35ec4294d959632 0x35ee1dc83c90786 0xca26cccbc70c99 0x34926cdc6190c52)) (q (w 0x1eec39d879f1aee 0x23fc16687bd0f66 0x193401688cd1b2a 0x365447f8b190b66) (w 0x270e32489c29aef 0x177c31083071649 0xdb401688cd0bb6 0xd2c0a383e6964b))))) (q (q (q (q (w 0x35ec1fa8b25069e 0xa2414287bd0e76 0x192401688cd059a 0x16cc3268d77117a) (w 0x2c666ca88ff1632 0x2c644778d95187d 0x2c9650282509633 0x112a27eca3d09f9)) (q (w 0x206426a84610b2a 0xbe423d84f30a26 0x9fc17a825f04c2 0x35de58c8285005a) (w 0x58c2ca813b0485 0x2c6412f82851af7 0xbd46bb88ef1b02 0x35de016828504fe))) (q (q (w 0x97e025825f0481 0x165a689c0591a25 0x17742ed826104b2 0x363c48542599632) (w 0x90a6c7c54b0abe 0x2c6414283330b2a 0x1bcc43881649b2b 0xa1412f847b0896)) (q (w 0x9846ca88bd047e 0x35ec6bb88ff1632 0x97e58c828504be 0x35dc47f863b04b1) (w 0x191428888ee84b3 0x35dc47f8d7b8cb2 0x97c40c8b1904c2 0x97c31c8d6a84bf)))) (q (q (q (w 0x8a4166825911ee 0xbd46bb88ff1632 0xb6142802d04fe 0x96650e87891655) (w 0x81464889c1101d 0x225a130c5e304bf 0x32c00f478985c6 0xbf4133831f0676)) (q (w 0x289c0b8809f046e 0x1b0c51e866106fe 0x256c3ea89150fba 0x25743c440cb8786) (w 0xc4a0b8c09f07ea 0x18a41b683850d52 0x191c45e80cb1156 0x32e44668d8d1206))) (q (q (w 0x32c455817111ba 0x1f743ea873b122a 0x191c45e83c312b6 0x198465c88cd11ba) (w 0x364a0b8cd8d1206 0x249456f895b0452 0xdfc330809f0f86 0x23340b88a8b1156)) (q (w 0x1aa66c689031972 0x5c43548b0111ed 0x5c46bd881882e3 0x7f46028ade8d53) (w 0x225c3e786c3064a 0x178c46c86610cf2 0x22ac47b837f01e2 0xb4354863d0c76)))))))))) (q (q (q (w 0x36344818cb9119a 0x1c3a0b8c1711032 0x81418e86a99a76 0x1e2617e894b112e) (w 0x1e2240cc94b112d 0x306c32388bd06da 0x1a841a383a31156 0x1e263508c2511ee)) (q (w 0x1f2c4df87811829 0x25762be87c30f92 0x225a4e0c3b912b5 0x24944e04a1d8b9e) (w 0x2c66016840e9383 0x324460ac7bf0ef9 0xee42e78897040a 0x18f445585e31632))) (w 0x240c0b886a51a06 0xb198f12 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,51177306242105847302383458256748167174),(20,548888),(22,1925297),(26,16711983319),(33,1612345847780139015),(41,67102725657544451289243783),(50,19948161548430509430849540),(78,389300641935207681905832873525591345864708),(79,1711436586065633340),(86,7600914342913118437519),(101,562986241667555381),(102,129660319644891343849947155),(107,1153050710176604284),(108,1657381842846228521),(109,19647332235249081641074710),(132,98966516727957),(135,1031423831812808851),(138,1396149973036507155),(148,6288235297788053268561628361850898),(176,51177427936563469212387987540404125700),(184,16712032488),(189,9224371956933029240979),(192,14899970253),(193,11806208975237504303121),(197,5801001907481576369783034735730710),(209,4746633559128831128088861266329748),(222,122059751006365),(229,122607224676495),(245,77380587534779238151594132),(246,9076798001592627814550),(247,108861383049285),(248,140750441807933),(249,24093081694),(262,10773132750418941878276),(263,10773348923201055662084),(264,10773348927599706152964),(270,99517413433477),(272,8707908163811694452869),(274,810742502202318980),(275,1026915284316102788),(284,262460819745340580137078677510),(288,95668787273862),(289,100067236438150),(295,16913375373),(300,3837377660034230853670),(302,968374535467483271),(303,486444288784637993),(304,563005482449936425),(306,74357608731798882516779140),(307,1396149973036736553),(315,307041168527758110209454997532),(332,126941195826498353548787724),(337,623995531359238162279860240532),(341,125359158239381),(342,8744783632612264747156),(346,11437229051170506792998),(348,4611978785392207069213),(352,7674777877104563544199),(355,122060220211335),(362,1441187618040832017),(373,7674633757517367353480),(377,8633945523490613641361),(390,75564874335441879613825181),(393,1121499673456427156),(403,103366241058964),(408,9445872482560035274900),(419,1153060609539793084),(420,104465886920854),(424,1107989974220185750),(428,130870721258093759498174490),(431,76171588000250308236583080),(435,1387141674270367764),(436,11437260579116945760281),(437,75564874335441879278280861),(455,117268165960611931365933084),(456,1026918033095172228),(457,1031430430090764457),(458,8633945525139679756445),(460,8633927506343123763357),(461,9335106447525834768546),(462,9335106447525364908189),(466,616564566577053501709302939679),(472,13134550210372348321833),(473,864795044384989340),(475,5111771392894694557955879068795033),(477,999886538786652223),(482,74961444515344891086233720),(492,761192459732680849),(505,3468280653922062172192),(511,4464580466589988847624),(514,1058445428503257222),(516,196820702371878),(521,14765654111),(524,16711983287),(525,24025825347),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(534,1459221259950268420),(539,125358017388676),(544,1468220762757849094),(549,117661570228358),(565,1396151622304178198),(566,15053020595190753755202),(568,923326993851793540),(571,932334193106534532),(574,986377388634980484),(576,119860593524899),(585,127557107761288),(589,9003056068993060806820),(590,130307430523045),(591,8154397711225463095432),(592,1612355193830301703),(606,1031424932129906845),(638,130869725246509817381969958),(642,122060220711062),(645,14430101654),(654,126035018123768025208995866),(658,1031424932129833108),(671,1139531116677685405),(690,968387732626989206),(703,1868003),(707,13134550210374361784388),(710,107598382910851808959569961),(712,9445872513349582291125),(714,11208433799),(716,1062977070777794724),(719,3456759802112509794809503356636015011421011972),(731,968374537145360519),(758,37783433336941040001228877),(760,13429788191944442740780),(763,69218567184781239748165789),(764,130307430383788),(765,138554371571884),(779,11363487112521276694548),(782,124806717800596),(808,11342651542),(810,1153058410315284709),(813,17181909224),(814,12950091770787864870978),(824,4612100385331395133472),(830,1711436585126035516),(839,1153060608667254972),(841,1387141674538803225),(852,169881324937257),(853,1121531005711491109),(854,1769950938648330244),(855,1787965337157812228),(856,14020088513049064480837),(857,124824616379946375282081811),(858,1823994134176776196),(859,262470492037476332790507159556),(860,623997044066210344282984095880),(861,15385147558008749203476),(862,1544786353395785750),(863,66527433457712),(864,3514653),(865,3547445),(866,9445872513900344737949),(867,1657384043480342607),(868,3481873),(869,1751958533056086060),(870,1769972931565568044),(874,3449113),(876,3514649),(877,3547417),(878,3318043),(879,2629917),(881,262470492037476332793191841836),(882,3547421),(883,3383583),(885,3514655),(886,3547423),(888,3252517),(889,136904567087273),(890,3252519),(893,13208868674100882374694),(894,3481897),(895,3547433),(896,124826092160020613624643610),(897,126035017979635242799349786),(898,1783483730447679532),(899,14794766178158820032578),(900,1819512527466643500),(901,1842030525603495980),(902,14942340130748496445506),(904,63475173286816934754680979),(905,3449141),(908,115154169283443240294711316),(909,2548009),(911,3137847),(914,4612154440621081542687),(915,1878068121400131634),(916,1896082519909613618),(917,11437373174605322559513),(918,208915598712924),(919,13208337185018053320745),(925,3547457),(926,3187015),(927,30225949706249592599789572),(928,4612176960270029594628),(930,3252551),(932,3318087),(933,2990417),(935,1860053722890649650),(936,14610298737421724516418),(937,1616828004045307942),(938,3318109),(939,129202415255684),(942,25233924137),(944,14130692406402655993924),(945,3449173),(946,3514709),(947,11437260579116140453913),(948,3383639),(949,3449175),(950,140754200477877),(951,3514711),(952,80273342496875),(954,756685010740740136),(956,1026900988382969956),(957,864771401797632064),(959,3416421),(960,3449189),(961,3481957),(962,100616656642201),(964,139104932946113),(966,3449191),(967,3481959),(969,17181671569),(971,1134987379439861884),(974,486445940937719846),(975,3481969),(976,963850593599782998),(978,202318260338736),(979,819735405523927094),(980,684627416702812184),(981,810728206269186100),(982,657604719426961424),(983,1121499673590669445),(984,1153060604975915181),(987,3121529),(988,604170053135926692917126078488),(991,27716984894),(992,1032535084037082625523725967380),(994,1387176309222187028),(995,7084373967159050666048),(998,15790975927630359339028),(1000,3137893),(1001,4464580475937112850464),(1010,127548785221701),(1011,126034354072493372836585513),(1015,864770297587703849),(1016,1396146124410314774),(1017,4464580475936307413023),(1025,1031427681311695017),(1031,196819359817769),(1032,1134992872366907445),(1036,140754200387624),(1040,140750440865841),(1046,118209782161544),(1047,1441187618913247257),(1054,73753035317191154398240964),(1061,711649014467035166),(1068,9445872512250003554485),(1070,307042076661112988414421516332),(1072,9335106449724992143505),(1074,75264044954682815027675271),(1076,24025800774),(1077,51177427936563469212387987541813526534),(1079,73752887527039391577047177),(1080,1044960471164297352),(1082,1116968032187777040),(1084,16711688361),(1086,1117012568181407864),(1087,9150242661430939549736),(1089,7932964725840985636894),(1095,4612140917727437332512),(1105,7268841412844082880644),(1113,20871626814),(1114,11843372695856515293204),(1122,4611978781543446609949),(1130,9150409303414520447096),(1132,563005482785480745),(1133,9187334333254019170472),(1135,11437373174605322559519),(1136,1724912745834758166),(1138,1116972980930379896),(1140,562997785868541983),(1155,11806208974138932191261),(1156,846776247090651269),(1157,210015110283326),(1158,1720443783440949279),(1159,3984965149814424207428),(1160,1387141674270367769),(1161,3383607),(1162,3416445),(1163,4464580475936307404829),(1164,66498963570875804693971084),(1165,1396183508611162134),(1166,945879890841817137430963666999),(1167,70729687615358670340333718),(1168,1396149973036736534),(1169,11437373172956055117855),(1170,3383679),(1171,3137917),(1172,562997786539450397),(1173,689133764974657566),(1174,10330469431197724491784),(1175,3121521),(1176,4612235516962535080016),(1177,11363464594523139842073),(1178,27716730942),(1179,134702322122872),(1180,141303955292224),(1181,8633945526239057166495),(1182,196819561521222),(1183,25703686248),(1184,16980582569),(1185,810716110701101096),(1186,140754468937943),(1187,1396146124611698710),(1188,2548021),(1189,17181909161),(1190,1153008374078832670),(1191,3416405),(1192,1391648023146627120),(1193,25636610142),(1194,140754468937974),(1195,227805752716839498075793948684),(1196,1108003719927292054),(1197,25636610110),(1198,1715930838636208169),(1199,122060220391559),(1200,1720442134173589559),(1201,1720443783441031223),(1202,3137857),(1203,1855518784765689888),(1204,4612077867332318527519),(1205,549474892828246048),(1206,563017030409093158),(1207,1112523260997050516),(1208,8633945523490613698722),(1209,1441187618577842208),(1210,1387138925356941332),(1211,210563725328464),(1212,202866875449414),(1213,12282175623),(1214,136905640345652),(1215,136905574121655),(1216,136905573720233),(1217,140754200461527),(1218,139104663568436),(1219,9224480056518830080178),(1220,140754200461495),(1221,1098981675319402643),(1222,136905708437673),(1223,968383332164452484),(1224,9445872513898734166197),(1225,4464580473187998277652),(1226,1107989974219931795),(1227,77380587633871626778149068),(1228,2924853),(1229,5192923329947815094563755007525026),(1230,1053947328648847525),(1231,3416373),(1232,7674768869354344947848),(1233,1026904286045216792),(1234,1139511323186667668),(1235,855784546259771542),(1236,423374103261872160),(1237,30527775292244086355132436),(1238,68726255485008),(1239,127554691555464),(1240,3449209),(1241,4464580475937247166496),(1242,21542936680),(1243,4464580475937246937105),(1244,105563317526592),(1245,139104932782273),(1246,118210788843670),(1247,3383655),(1248,27717525629),(1249,999917327058518166),(1250,210013029646387),(1251,7010478902823754031246),(1252,17181663387),(1253,563007134804459568),(1254,115463779390918944658587668),(1255,126045754128802428943106068),(1256,227056131260486),(1257,2287643992258964013076),(1258,968358042658701342),(1259,968374537145335958),(1260,118209782243481),(1261,1153060605781213341),(1262,3121461),(1263,257522057164172478927826354196),(1264,1391681012522254396),(1265,37783433282875301464145940),(1266,4612100385331260874784),(1267,2398346975800010735636),(1268,84122707067025),(1269,208915598639164),(1270,10268885137),(1271,208915598770236),(1272,3121463),(1273,1396151622304153638),(1274,3121473),(1275,9187509969790390550692),(1276,2531625),(1277,75566940623001156505231541),(1278,86321931550853),(1279,13134644787616005505060),(1280,4990076947966727011303534261092500),(1281,2398324455052759318560),(1282,262463237744544753136515039236),(1283,623995532908949338447685451972),(1284,9298226493818341236872),(1285,210564866080828),(1286,1337628469936914480),(1287,1387141674270367780),(1288,1950094376940470304),(1289,1121496924677243028),(1290,13209264929839289655334),(1291,1396149973036736550),(1292,67102467358087024028598414),(1293,37782658497103457337729053),(1294,136904970149928),(1295,10920927390936103985190),(1296,616564868735153834017265303702),(1297,1139511323186667653),(1298,208915598770268),(1299,1396151622304178214),(1300,1026920778988101686),(1301,19647332235247982129446932),(1302,37783433354935644885319712),(1303,37783433354935644281241632),(1304,138554371571901),(1305,36573843258872980180303901),(1306,77379886400854259230040221),(1307,98966515687445),(1308,1153058410315186357),(1309,1098981675453816996),(1310,3547447),(1311,1950092727203282982),(1312,9076766473646994022553),(1313,1720481173145518202),(1314,1720481173145075761),(1315,1387138925356941337),(1316,9003042535651304448173),(1317,13134635782615975370820),(1318,8633945525140149616802),(1319,9261364506677514371220),(1320,4746658320650659259604897197334664),(1321,4464580475937112719391),(1322,1098977826827509908),(1323,1387137825643986969),(1324,1860038327513047062),(1325,8117414155483744444549),(1326,9335097462319832473764),(1327,210015109963807),(1328,2810165),(1329,17181671631),(1330,563016480854868028),(1331,4949482415780776796520441406890021),(1332,120960709165215),(1333,9224227824150620070042),(1334,11437274089914821238809),(1335,4612100397425888780319),(1336,1878069772278399068),(1337,1878069772278341724),(1338,7674638263315883761806),(1339,1711436584052031539),(1340,1878069768117198877),(1341,7674534665130284777605),(1342,563016480854884414),(1343,999886538451083406),(1344,11437274089915827929119),(1345,1711436586065633372),(1346,1711436586065240109),(1347,113260906021007),(1348,11342651540),(1349,136905708339381),(1350,563009334029303856),(1351,117659825012788),(1352,1400652473018236948),(1353,120960709157063),(1354,15975348768584749072420),(1355,1044949475913932933),(1356,11806479192864883712025),(1357,75566940623001156840734867),(1358,468426043662254128),(1359,1720442133703827487),(1360,9187334333253817720985),(1361,36573843258876828940754973),(1362,9002835366219214913669),(1363,15200680133767079567401),(1364,36573843258872979106553885),(1365,604186074244114431924260602004),(1366,810733703222796349),(1367,1441187618913255455),(1368,108864805675144),(1369,3166850113202627131669033295454382120826470417),(1370,563007134334844976),(1371,3137895),(1372,105565935476894),(1373,136905573982401),(1374,136903627645109),(1375,3121509),(1376,1607853794636169276),(1377,135254628819142),(1378,118210789040275),(1379,9150553435095270719608),(1380,60150036978056947540492422),(1381,118211392774279),(1382,1107994922022486151),(1383,614092010897345138692159750264),(1384,486445940937900080),(1385,26296424243129542303277076),(1386,7785350250207089180806),(1387,309517049565613613484863782953),(1388,68726255124518),(1389,1697908740726382630),(1390,1026907583170732119),(1391,68726255222822),(1392,1098977826827346053),(1393,1720443782971187231),(1394,13245185617376982646806),(1395,196270074167344),(1396,77379886400858108460286109),(1397,196820836614214),(1398,552178688360616251023487549582),(1399,17181941965),(1400,31435687295191259139063830),(1401,140751918465183),(1402,140752388317341),(1403,140752186957981),(1404,10537345157),(1405,1135024764445753439),(1406,210013365452862),(1407,10268885125),(1408,136905708339429),(1409,846776246755106969),(1410,1153027620231045287),(1411,134153036538019),(1412,70730204196258027511496836),(1413,1130537659506532500),(1414,103366240837765),(1415,124807187701924),(1416,140753394958541),(1417,4612077864584009211933),(1418,140750440882237),(1419,9445840957362778030255),(1420,1121531562917634149),(1421,1058446528014901369),(1422,2941239),(1423,1711436586065297437),(1424,9298023808193663434908),(1425,1031423832416747653),(1426,402911936814869315272106374953688254005252),(1427,1107986125795221654),(1428,626473528607483721824894992534),(1429,196819561521190),(1430,963870386419851397),(1431,1026940575633997924),(1432,468428243625033766),(1433,3210026235789811384351),(1434,100616455241791),(1435,100615380787239),(1436,14130498728526183006240),(1437,11806208974138462437407),(1438,999899734335545494),(1439,1153027619761283222),(1440,864788446912512165),(1441,4612154440622759346207),(1442,136905573802167),(1443,136902151168181),(1444,1134986279256465449),(1445,10846928735012546469897),(1446,1026899886588960809),(1447,77379886400854259901153439),(1448,85772108734599),(1449,1121500773102297223),(1450,130307430383793),(1451,9335106449725394895010),(1452,673463562728653939856134774792),(1453,1720443782971269151),(1454,9297978754048064987190),(1455,7896021713497137275014),(1456,1720443782971244575),(1457,125355601207437),(1458,1121499673590669476),(1459,1121500773102297238),(1460,26296534923593984560586772),(1461,6752319063033396625460),(1462,11400641839687277518884),(1463,1098981675319574661),(1464,1153027619761291439),(1465,1616826354777866278),(1466,633901773306308479369782558882),(1467,68916889132195395157598356),(1468,130307430424748),(1469,10921224649951651635236),(1470,421967748591690496340042742049644080152580),(1471,98966516703367),(1472,9335151509363249086643),(1473,1441187618913329184),(1474,202317321011248),(1475,99516071157893),(1476,968373436358566035),(1477,118209647943827),(1478,1396149973036482579),(1479,9076667379610442522774),(1480,968380035039142047),(1481,74961333785352945877303326),(1482,136354743525417),(1483,10921089541962830520356),(1484,9150589481488032718968),(1485,614092616356500735821922615416),(1486,196825936887909),(1487,981897982156210240),(1488,1396183508611162150),(1489,11437229051169969717255),(1490,936845490053587077),(1491,53199119352651849338519687),(1492,1720442134173540383),(1493,15385134050510616698930),(1494,981897982155816976),(1495,9335178535360133562525),(1496,11437260579116744433689),(1497,1603350193800781892),(1498,968374535467376775),(1499,208924121587772),(1500,208915598712892),(1501,27716984926),(1502,9150553421901131186296),(1503,210014908588079),(1504,9076766473646994022559),(1505,170428262178854),(1506,1603340298196131876),(1507,13909313444425517948969),(1508,9298127387684947132540),(1509,1612345847981678639),(1510,66527702065219),(1511,1603340847951945796),(1512,1139516820879220900),(1513,77380587498732848476881044),(1514,25636462686),(1515,210013029670971),(1516,1657381842846081063),(1517,14020088513049668231213),(1518,940942028867007175288410374204),(1519,2398346975800010866710),(1520,122060220710935),(1521,74356870862035935812698271),(1522,118210788769887),(1523,118207567093831),(1524,118203875909655),(1525,25636094011),(1526,15385134050509878386741),(1527,4612231011163213062175),(1528,12064648055249806393410),(1529,981902380337037398),(1530,1950092727203184662),(1531,118211594346631),(1532,1724914395572043808),(1533,5132053815798301307210009802981533),(1534,9150553435095270621214),(1535,9335183041156771053688),(1536,2535571103424878000936832075251758),(1537,122060219670551),(1538,1044931881915940903),(1539,127557107327109),(1540,1715907196182986784),(1541,9002857887516692086932),(1542,1044960471164190852),(1543,127557309087877),(1544,562985691710357536),(1545,1616826354777767958),(1546,23958888510),(1547,122060220588167),(1548,2941249),(1549,139104933036225),(1550,886461786031279113793989632032),(1551,11437274089915626545174),(1552,11437274089915626545177),(1553,1468220762757849127),(1554,17181909221),(1555,1396151622304153647),(1556,1612345847780614223),(1557,936845489248256133),(1558,14020088513050138124341),(1559,981886983952621719),(1560,484579704875981214396874133141171615416356),(1561,17181688015),(1562,17181565087),(1563,563009334029287504),(1564,67102983763327300746215558),(1565,8080390061297998364806),(1566,1724945734069534770),(1567,16644923479),(1568,16980582646),(1569,1724947384947744828),(1570,10268868753),(1571,122609909424262),(1572,529893349580474744332879044754),(1573,756692158840733736),(1574,4464580474287509880854),(1575,12147957893),(1576,1139516820744847508),(1577,6198858194026887266344),(1578,16980582583),(1579,73752887527039391577088148),(1580,233653200879664),(1581,118209782161556),(1582,1108003719927292057),(1583,262470492037476332793527459884),(1584,9076798001593969991833),(1585,25636331607),(1586,86321931624581),(1587,140754200223925),(1588,7785255666367503343748),(1589,16712122597),(1590,9076847541189870796937),(1591,87421443178631),(1592,87421443252359),(1593,54710092159727200090767400),(1594,1049447026616762533),(1595,10268868743),(1596,7896143325533033267334),(1597,73752887527039391577047172),(1598,6198813158030546354216),(1599,9187302805307445731481),(1600,6752265023136403062824),(1601,6678478045741919027240),(1602,9076653868811560534184),(1603,549498535147192400),(1604,97318054715526),(1605,24093081662),(1606,262472003526792244406432153644),(1607,1031423832416821381),(1608,195720318328868),(1609,1715907196317302832),(1610,981897982155882520),(1611,1697887299444195350),(1612,1396151622304153622),(1613,563005483121025065),(1614,136904097628353),(1615,139104932839644),(1616,84122707067015),(1617,562985691710226461),(1618,562985691240456221),(1619,11806208971389683367967),(1620,981889732597473426),(1621,92919269892229),(1622,128657491894407),(1623,1153058410180968663),(1624,562986791423369269),(1625,27716960318),(1626,25569476670),(1627,563017027993190429),(1628,16712007873),(1629,136904768790711),(1630,210563456843846),(1631,14899970193),(1632,3080313),(1633,1135043460439179456),(1634,4464580475936307404817),(1635,9445872506202152771741),(1636,16980582615),(1637,1031427680908943508),(1638,14899970129),(1639,544759511306613043529272934533),(1640,8191295734861366812822),(1641,267426484283635801780595769380),(1642,14899970255),(1643,14765711567),(1644,1053962173599064197),(1645,7932955736241568268438),(1646,1044949476048183449),(1647,968374536474140819),(1648,92919001432212),(1649,1031438677165801605),(1650,140752388219025),(1651,9150292209824074612856),(1652,1108007568822427798),(1653,1387144422915194909),(1654,549711270947250233615007760526),(1655,8117414155484080029829),(1656,14020088513049064284205),(1657,1950094376806252576),(1658,1531345374844321812),(1659,999917328065290393),(1660,1121514518809403542),(1661,19647332235247982129446937),(1662,14020088513049668362293),(1663,8412679160296561352741),(1664,14429708423),(1666,1396146124611641369),(1667,210013029670967),(1668,136905574121687),(1669,1058464120200822916),(1670,74357129229057803179778183),(1671,170982245933111),(1672,139104933036264),(1673,1108003719927357575),(1674,1031438677636071560),(1675,1053968221315735687),(1676,1121493075581239449),(1677,11806208974138932191257),(1678,27649843304),(1679,24093073512),(1680,25637412986),(1681,4612231011163078926365),(1682,1441187618913443888),(1683,6494015113553259995281),(1684,120960239394975),(1685,792726454156722215),(1686,14429659271),(1687,1878034033519509524),(1688,139104932602039),(1689,1121493075581255816),(1690,633901773896676366566664143020),(1691,196823789404261),(1692,936857587298803845),(1693,227055929581609),(1694,25234841721),(1695,55531645943846),(1696,10920940896237092413448),(1697,16711983297),(1698,196819561111590),(1699,15238406777946870431766),(1700,74355690216367074399404166),(1701,210014908719159),(1702,11806208975238779363357),(1703,15976740411656871657494),(1704,210015110045751),(1705,9039706321523815121043),(1706,67073900716079),(1707,122060220588179),(1708,968389931113570457),(1709,1697924136976580687),(1710,1031423832416788613),(1711,24026603621),(1712,163284255170601),(1713,1058431682728140853),(1714,1387190602537803812),(1715,945857221527236390081362845758),(1716,454893802491346985),(1718,1441187618107940889),(1719,10268860552),(1720,1400648624526098452),(1721,100615985504392),(1722,1058446528014901380),(1724,117661570228375),(1726,990895282651873413),(1727,71032324817555610676568196),(1728,15771828345),(1729,68726255239216),(1730,3448953),(1731,1044949476048052369),(1732,562985691576197168),(1733,262463237560108839246212947972),(1734,16980582632),(1735,14094370940836505428033),(1736,1108020211259728038),(1739,208915598770267),(1740,4464580478686227521577),(1741,135802303979684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696161,get4 s2696161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c601681f115bd 0x22f40f882311031 0x5c458c864f0c8e 0x23da0f8c7891206) (w 0x7c60b881f10b92 0x27c30083ed0d2d 0x1e3c48a87990fb2 0x19842f1878b137e)) (q (w 0x206603f87f88f13 0x22aa50eca1d02e1 0x1b8a46dc8bd11b6 0x1cca58cc5e70bca) (w 0x191c1fe88bd1a76 0x1a7c1a38c4106da 0x28740f888cd05c6 0x203c1dc88da868f))) (q (q (w 0x240c3c48d83111e 0x5c42d98285068e 0x7c446682e3048a 0xfbc04f4347943a) (w 0xd1e1a38d8312ba 0x1cec447c36d07e9 0x22ac3c8890310b2 0xf0c6b4880f1b06)) (q (w 0x5c43278647117a 0x28740f888cd05c6 0x19841a3464f91ee 0x193c62089030bc6) (w 0xb8c0b885b311ee 0x7c650e81f1119a 0x58c57f8bb50ead 0x5c42e481f0868f)))) (q (q (q (w 0x7c638f895a82e3 0x256c327c96507e9 0x15f410289fe91b7 0x28761b6831e93ff) (w 0x162a681ca050b59 0x23fa103c2070856 0x2faa6b5c1711b02 0xebc5d74d77877a)) (q (w 0x35ee2ed85df0c82 0x1aba6c0c4a90c0d 0xfd26c9c705045e 0x146433b4d9585c6) (w 0x8c419f4d9d8cc6 0x19941bb86789b3f 0x26d64da83f49b43 0xfd26d1c2910dc5))) (q (q (w 0xb5c3714da585be 0x36a624386089b4f 0x17a433b84870bfd 0x1eec3cf87b5122a) (w 0xf1c1de87089b57 0x25ec202815e9b5b 0x2bac34b44059ad6 0x30fe0b88c3e9b5f)) (q (w 0x138457085950ead 0x192409d8637069e 0x17742ef8c3f11de 0x36c61838d6b0c82) (w 0x35e48186a301ad 0x14c07d89e9015d 0x28640e98505030a 0x11fc23d81350abe))))) (q (q (q (q (w 0xa241f289031af6 0x11ee6b580d7050a 0x225c03f8b871a15 0x23fc4db82e30ff2) (w 0x7741fd8d6b02e2 0x1ef439d847b10a6 0xf0c61f88ef0c9a 0x5c447f8db1117a)) (q (w 0x23344818d7b106e 0x4040c240d781ae 0x14402581d102b6 0xa241428241001e) (w 0x2bfc6bf8d6b08fe 0xd3c1f3855f02c6 0x23bc324813b06a2 0xa241428307187e))) (q (q (w 0x352c45e41859ad6 0x1984466818508f7 0x35c32687b3124a 0x359a0c2c17111fe) (w 0x357447b447f8772 0x10141b68d75013e 0x1984016847f080e 0xd1a202c3071ad6)) (q (w 0x1014477813b1716 0x243442943479ad6 0x1d5a202c54b0abe 0x35ac0b18aff058e) (w 0x4e46278756858f 0x23bc5c58405058e 0x6141a388bd187e 0x1ed43d98915124a)))) (q (q (q (w 0x23fc6b580d70c9a 0x7fc50240d782e2 0x174c12b82550406 0x20640ae418591ba) (w 0x264c69280df05ce 0xcec088873b1ad6 0x19343de8a3d0786 0xd1e17e817111fe)) (q (w 0x9940698c5d07cd 0x2bfc0af8bb50eae 0x1924144828502c6 0x23da069cd6b0276) (w 0x187c31f891d1abe 0xdf441b8baf0c32 0x176c2ef834706da 0xf0c3d98925137e))) (q (q (w 0x23fc32687bd147a 0x99606b88ab02e2 0xf0c1328267112d 0x233432687bd147a) (w 0x34c45e817111fe 0x30fc47780d71156 0x2640d440d39206 0x3e453c883684cb)) (q (w 0xef40c243479ad6 0x1ef437f873b07ea 0x6160b888ff0c9a 0x61417089e90ff1) (w 0x3241a3815d00b6 0x4cc3da837f0eae 0x1ecc4928b5b10a6 0x23fc06b88ab0c9a)))))) (q (q (q (q (q (w 0x61644b8d6b02e2 0x174c19281ff10d5 0x19c13245d391ba 0x37c0c7815d106e) (w 0xff41fa83c70ba6 0x14a46b5847504fe 0x2efc2e9418f8072 0x61406f8039031e)) (q (w 0x1b0c44b8aff02be 0x214c09989eb0cc2 0x24941bf8d6b16b6 0x1cec3da89150f66) (w 0x23fc455864d0f7a 0xa2433983b502e2 0x233406980d704fe 0x63e1a38756830b))) (q (q (w 0x58c57f815f00da 0x2d6c4298133030a 0x1ecc49287b51ad6 0xdfc0b888ff0c9a) (w 0x35c06988ab119a 0x363c6ab82c6830b 0x35ac0c288ef0276 0x23fc32687b3124a)) (q (w 0x11ec06988cd02e2 0x1ecc49280d30cc2 0x5c447f88cd0c9a 0x1a14229857881a7) (w 0x13841878ac50c6e 0x58c57f815f021a 0x30fc47786490276 0x17742ef89db0822)))) (q (q (q (w 0x1a8c6b580d7005a 0x1a8c2a28cc6830b 0x5c44c988fe84cb 0x317213fc0d71156) (w 0xfa430c84758c3e 0x9fc1b6840d0d16 0x20dc07a8c3f11de 0x1a8c0c288bd04ca)) (q (w 0x176c14482850bbe 0x35ac06b88ab005a 0x57c2ca818e830b 0x2c6c6b5834915fe) (w 0xb423f840706da 0x19343d989250f6a 0x35c45581851206 0xb66b5817111fe))) (q (q (w 0x1d5c1a380f91ac5 0x58c57f815f176a 0x35ac01688ef0276 0x614481864d0f6a) (w 0x5c447f80d71156 0xcec1e88852805b 0x63e6b58111026a 0x37c2b8845302b9)) (q (w 0x23fc33d89930a52 0x9fe6b5850502e2 0x20dc0af80f9058d 0x10140c7827f0716) (w 0x22f417e8c3f11de 0x28f448a8925005a 0x19343de87b50f66 0x34c0c289030cc2))))) (q (q (q (q (w 0x23fc6b580d71156 0x8a42d7402d82e2 0x5c42dd88fe81a7 0xb84519402d805a) (w 0x5c630585a881af 0x49c35741858d2a 0x9fe15b85a8831f 0xfd450b82470639)) (q (w 0xa1639d8a3d0d86 0x1609480050d9d 0x1c42094c3c304cd 0x3dc3574289861e) (w 0x8061008708858f 0xfd21a3c3e303a5 0xe1458f418d831a 0x1c1c3b98538880b))) (q (q (w 0x11a62348538881b 0x2e7a23dc5ef0cf1 0x95a23fc53d0a86 0x197c34a453980c6) (w 0x199433c45d38d22 0x177617182548bb7 0x846129821104a9 0x177e102837d0649)) (q (w 0x19961bd82090649 0x2caa23dc38308f5 0x1bc3cb4685848e 0x1c1e08089a48d9f) (w 0x1042388c3730bb5 0x1b8a3abc3a30d46 0x1a6a3b9c43b045a 0x2ca23fcc185166e)))) (q (q (q (w 0x7dc1454819805a 0xd341a783d707b6 0x129c2ff4837805a 0xb46168870490a7) (w 0x225e0ff837b0649 0x95a455c6691751 0xf7420548bd8526 0xbf40ff859e919b)) (q (w 0xea4458459f840a 0x12442f848dd9052 0x14c4295875091df 0xb4616d82d091ef) (w 0xb6e1bd836f1649 0xb44159806504a5 0x23fe01486af0e0a 0x1c02234c46508d1))) (q (q (w 0x9420d6c1b1035a 0x6c60148a0511fe 0x1a1e31f86870b39 0x146420684911b51) (w 0x28142d447019b02 0x23fe309830105fe 0x7dc1a5490383fe 0xe1c192491d83f2)) (q (w 0xbfc0d84a3383fe 0x2c6e11885ae8363 0x3360b4811f0199 0x2e320b4c1370f2d) (w 0xb41454b258242 0x24ee016893a8517 0x1ae251ac02d1469 0xb41ce46b9805a))))))) (q (q (q (q (q (q (w 0xe660168398873b 0x2932503c02d140d 0xb41ca4a4d805a 0x247e016891e872b) (w 0x2672574c02d15d1 0xb45a7499d805a 0x2cde0168b569653 0x28021cdc02d0735)) (q (w 0xb40064a01805a 0x2d3e0168b74801b 0xbca4cdc02d1335 0xb400942f3805a) (w 0x5e01680168027 0x345a584c02d1611 0xb44304b57805a 0x25c6016897090c3))) (q (q (w 0x2fea5bac02d1959 0xb45284b8d805a 0x2ea60168cd894a3 0x28820d1c02d0345) (w 0x2f0c168402d805a 0xa435780650496 0xb4652683268497 0x1eaa510c2cd080d)) (q (w 0x50c1a44bc3801a 0x1826171860897f7 0x2d3a1c7c6cb071d 0xe8c3208b4f960e) (w 0x32b607d877a987f 0x331e00680170f4d 0x5c3cb4cd996ea 0x13245ba800d1a17)))) (q (q (q (w 0x1ad41004d17899e 0x358e041845c8403 0x2f0e00b80131785 0x359e00680170ee9) (w 0x266c1c9866d1a69 0x1d5c17487b112e2 0x25c2336c6410746 0x34d6208840b07ae)) (q (w 0xe5c59b897116e1 0x15f42c44b719a6a 0x35d624b86889ad7 0x4c40558ced03ad) (w 0x25be30c896e8157 0x342a676c0f11015 0x1c22685c00d0026 0x20926bdc36f06f6))) (q (q (w 0x7a43f04d7f870a 0x7e40fa832c9b1f 0x1ffc07a88089b53 0x5d41454a37946e) (w 0x190c10c8a3a9b63 0xf8c1f0828a9b67 0x6ec0b6846c87c3 0x57a01fc03f087a)) (q (w 0x4c00c41bb81f2 0x68a21ec00d002e 0x4143d441a382e6 0x14726dac7ff01fa) (w 0x5a44604db78cc6 0x11742e68b7882d3 0x1c225bcc08508be 0x359a6dcc01f06de))))) (q (q (q (q (w 0x36ee5778d678026 0xa2a663c013198d 0x1a8c3364dbd87ae 0x7d45e888848cdb) (w 0x2fee11f8bfa9b7f 0x26426e0c0d103a5 0x264632083a31616 0xe4c2e6897104e5)) (q (w 0x4ac0d143938432 0x1044177893a8347 0x25c45944b0b8816 0x1a8c58583a7072e) (w 0xe9e1ed8dbc872f 0x25c63208b070cd9 0x2c2e0af8c7718e5 0x269a0d1c5450345))) (q (q (w 0x15845e149a787c6 0xa5418e4b298ab6 0x31ce5df83f4852b 0x36f62eb82290b51) (w 0xe526e1c1011511 0x34d669a8ae905d2 0x22026e2c13302bd 0x371e0fa885f1426)) (q (w 0x37260a1813d11c9 0x372e41c80ed1035 0xda655ccab16d5 0x373e2cc8dcd849e) (w 0x1e5a6e8c13d0031 0x374e09b812d18aa 0x3756267843108b9 0xc1c52a88371401)))) (q (q (q (w 0x34d63528d349baf 0x14cc213808b12ad 0x1c09b810692af 0xe6c1514107819e) (w 0x1a7c36242a38656 0x58c62788d48d8b 0x3766287881b010a 0x191c6edc63d1319)) (q (w 0x58a6ecc5111bb2 0x227c49488271956 0x1e142e788431972 0x22b454780851286) (w 0x91428784f31bb2 0x3766497809e9957 0x3776095813111c9 0x21f26efc53d10f9))) (q (q (w 0xcaa6f0c4cd09a6 0xc2c07e81731aa6 0x206c6278ddc9aa7 0x158443e4de38ca2) (w 0x5fe0bf8c3a9bcb 0x23926f1c1511bc5 0x379e07d81030156 0x2c0a5d3c069174d)) (q (w 0x29741454b03875e 0x29ce53987d49bd3 0x22fc6f5c66115c6 0x20e429a8de310aa) (w 0x37b6288881b1b86 0x244c48a8a770681 0x7741fc87330e6a 0x8a416683850782)))))) (q (q (q (q (q (w 0xe4c1378273119e 0x37b447c82190b9a 0x20e404288810a6a 0x378c42a81251b86) (w 0xfe645f85111036 0x8f413482cd07e5 0x8f6440836d0736 0x1d862be87610d35)) (q (w 0x1d8419485e11701 0x14a42748553047a 0x21546e1883903ba 0x2a2407d810311ca) (w 0x144440d80851bc6 0x12b435b47618a1e 0x199c27f84270856 0x1dac06681bf09e2))) (q (q (w 0xbec376894f0e4e 0x1f743ea87d70fb6 0x154c11e869b0652 0x15f401c81dd09b2) (w 0x40c472876101be 0xc1e08a8901f6 0x4946e18839010a 0x144440d8de310aa)) (q (w 0xfe44828937117e 0x13c06240cd8a1e 0xb9c3fd84d50ca2 0x23944d48085059a) (w 0xf042a98a8901f6 0x19b446781dd117e 0x21546e188391102 0x19b446780cd042e)))) (q (q (q (w 0x378c44083f9120a 0x33628785111036 0x2c3c5288a5d05f1 0x9bc13982bb0736) (w 0x33447c82190b9a 0x2141fc89050cda 0x220465585111036 0x2c3c6f440cd8a1e)) (q (w 0x9cc15d839b1006 0x2142e681bf84de 0x4ac3d3423d8432 0x12b60368c6e87f3) (w 0x213a3b0ca4b1505 0x1f0a401c7790256 0x10dc2314a4b8f7e 0x21c402c824294a3))) (q (q (w 0x3464137832d0576 0x263431480850b9e 0x12c452840598c7a 0x1a22528cc0d08de) (w 0x1e8a344c9971622 0x26bc0df4a778e76 0x15c0b141bf8432 0x85c6068a510896)) (q (w 0x21431286b900b2 0x18f427985cf131a 0x1660668cab1282 0x1a5a588cbbf0c01) (w 0x24943a785a9066a 0x15f4648877d137e 0x303614786009703 0x301616681fd1809))))) (q (q (q (q (w 0xf0c4e58b810b52 0x19842be85e30f12 0x202c40a881d101a 0xc0c61e8bea9703) (w 0x2dd42b84c3d8cd2 0x378e2988c8c9a33 0x28c2178c2f1174d 0x166c518c597085e)) (q (w 0x18f44c686251b36 0x16a25d3c2190b9e 0x17a46004de9846a 0x1a945d38b809803) (w 0x14444a589410b9e 0x32ac26c80cd00b2 0x14f42a1801680b3 0x2be46b787aa819b))) (q (q (w 0x37b62608a9c9703 0x210c23082cd0aa6 0x1654098805704e2 0x37be0428b810ca2) (w 0x37bc4138aad163d 0xf0c4ad87d5122a 0x173c65c889f0cc2 0x22b444e8a8f1286)) (q (w 0x91428784f300b2 0x144440d40599956 0x37be2a285729957 0x377a6f8c0fb11c9) (w 0x15045e14ddf8a86 0x17d449d4df38a76 0x31ca6fac68b0816 0xb5c3004c73878e)))) (q (q (q (w 0x118c258844a9bef 0x10cc2cc4df988be 0x23926fdc5cd0436 0x133c43e4dfd82e6) (w 0x10cc6e68dfa9bff 0xf840164dcd8436 0x4dc2198df8805b 0x380604285cd11aa)) (q (w 0x6640bb8d1911c9 0x166a68cc0d101fe 0x10cc701c6190c4a 0x4c41fc4e058436) (w 0x381e6458b2a87f3 0x382638789130e55 0x90a705cacd083d 0x9cc13782438576))) (q (q (w 0x14c429586e29c1b 0x2c062e58b009c1f 0x33aa708c5431929 0x4dc3bc4e13933e) (w 0x1ffa70ac1631ade 0x172c32d4e178a6a 0x10fc21d86b69c33 0x384e709871c8d6f)) (q (w 0x180270dc0a70189 0x4cc42a45858b0a 0x14ec2a0887c9c3b 0x30d429d887c9c3f) (w 0x21f2710caef0ae6 0x1a6a711cc350ab6 0xb9c1f94e258792 0x38845778e2287e7)))))))) (q (q (q (q (q (q (q (w 0xea4174899a9c43 0x6440c54e2393b6 0x38162e68e048317 0x1a5a679ccf30f45) (w 0x4c43bd4e278c1e 0x1aa41904e298256 0x38b617e8e2b840a 0x92a2cfc2030b3d)) (q (w 0x3584129880f163a 0x92e11882051ad2 0x1b126b0c2bd1335 0x188c323882911ba) (w 0x172445c46c58c72 0x1a2c2e4849c91bb 0xc4c4b7862f1472 0x20241d18991064e))) (q (q (w 0x1bc65643138c72 0x313c714816302be 0x264626a87ec893b 0x15dc61a853b19b1) (w 0x14ec6b34a398ae6 0x33662ad8cc6995b 0x38be35083a310b1 0x2ca461a8df31939)) (q (w 0x21aa718c6a115de 0x2d8c5274e339466 0x16462c88b4e949f 0xe8c35086390cda) (w 0x2d3e15280c28cdb 0x23925b1c5451c45 0x88c2cd4e2380de 0x2144d74e358866)))) (q (q (q (w 0x203a71bc805135f 0x61271cc7210f1e 0x24940c24e3b8fba 0x4cc59f4185937e) (w 0x6540458ab29c7b 0x3906264887c9c7f 0x2e7a721cbed1151 0x2032722c53b0a82)) (q (w 0x219e4458867047a 0x2732723c07b1c45 0xc3414547db8fb6 0xf0c71c8266861b) (w 0x33ac4a48266939b 0x35aa4a4c2fd0786 0x25944e24d6b8b72 0x32b65778cac9c93))) (q (q (w 0x1e6c3004e4b986a 0x2b9e5738c909c9b 0x2bbc531855b1acd 0x1e72727c5451bde) (w 0xafc17a4e518452 0x2f12729c0c70182 0x35ea3e8cbd50fa2 0xc040d84e558d6a)) (q (w 0x6c637b870f0642 0x8ac50f871b142d 0xf8418643bf877e 0x1812186c6910bea) (w 0x9f41f2471b8bc2 0x28e44224e578132 0x39661e488449473 0x28e272dc8b304cd))))) (q (q (q (q (w 0x39441a94a3995de 0x3976244885c9ca3 0x37cc2b98aef1651 0xb5c6bd4b29986a) (w 0x3643b989789cbf 0xb8c1bd836f04b2 0x24c25149798afa 0x10bc2a384d11cc3)) (q (w 0x15143c945478be6 0x7740f188390ff6 0x398e0ff831c8f27 0x296a16dc31b05b5) (w 0x2544192431b81fe 0x574018859a94b7 0x2ffa732c07b0866 0x1514577868d14c6))) (q (q (w 0x39267248a2a97ff 0x2ebc1f185e11ca1 0x18ac319857b061a 0x39462a2863f0c4a) (w 0x1e8c2a58ccd01b1 0x281437b86ff030a 0xb8c1bd836f05b6 0x148c0c342db8b7a)) (q (w 0x267c4e2831e999b 0xfd43998735124a 0xf0c4a8831e938b 0xc1c6ae495185fa) (w 0xfe609983f89abb 0x19521d8c5b90761 0x190c71a46558c76 0x399e2dd86009c6b)))) (q (q (q (w 0x350220ac4150e7d 0x16d43c4473f8b7e 0x19601480648f13 0x5fa4ffc5b513fd) (w 0x25045d3417f801e 0x350603e8dcc974f 0x68a055c00f0155 0x175460041a3802a)) (q (w 0x2c662ea8b189803 0x280235bc4170d6d 0x16e412c4a019b52 0xa8e6d482a284b3) (w 0x2b9a61ec3cb1879 0x16f44ae4ae78b6a 0x105e20b877292bb 0x37d23b9c4791bcd))) (q (q (w 0x18fc1864dcd8c7e 0x1c065c28700861b 0x262a618cbc51861 0x25c26f3c641075e) (w 0xe2c53c49718746 0x2ae23c80aa94f3 0x2d8a0d1c0f90345 0x4043b94b638d46)) (q (w 0xc361ce830c8ee7 0xe761d7810112dd 0x2cca6fac78f1635 0x184c51f4e6983ba) (w 0x28fe34d8b310fba 0x1a22735cc551111 0x309432b86231c96 0x1bfc5bd4e4b8c72)))))) (q (q (q (q (q (w 0x39b62da805896f7 0x6c63bf82070361 0x15f410287d5124a 0x39c62a98e249cdf) (w 0x296e1be83b914b5 0x36ea67ac42519e9 0x336451c4dbb986a 0x211451ccc3515de)) (q (w 0x179c1198e6f1ce2 0x22ec1718ae704b2 0x315434f8205139a 0x19ac29d868899b3) (w 0x248c38f8e709ce7 0xf0c6dd88411ceb 0x39cc62a8cd91112 0x336631c869f0b02))) (q (q (w 0x28fc3c884f717e9 0xf0c5fac231101e 0x16cc66c8887113a 0x336662a85111b1a) (w 0x28e273bcc251029 0x13d46fa4a398356 0x229c1338e5b0e42 0x23742e483c31126)) (q (w 0x336462a8d8d0b66 0xcf427c8b1a99b3 0x37d6118871d0f16 0x31544058e2d1ced) (w 0x1a7c2798a8f100e 0x2d542084e798a22 0x2043f64b558d16 0x1094213845d1566)))) (q (q (q (w 0x1c5c3c186c10762 0x2cdc19282b10e2a 0x15dc25c8b5506da 0x14a466384a50992) (w 0x188c36289971ce6 0x81460d884515de 0x22c443188bb1472 0x315434f86391112)) (q (w 0xdb454843b18b02 0x188c1e88b551246 0x36ec60d894d15de 0xbf47398e2d1116) (w 0x160473c80290762 0x18e42888cd90d3e 0x154c1e88af08763 0x15f42dc8231024a))) (q (q (w 0x38c4443889d1086 0x336462a83b1113e 0x22c446e8cb88763 0x2d544cf8a1c8d8b) (w 0xbf457786231bea 0x232444988a71836 0x1b146c685b30b92 0xec431c869f18aa)) (q (w 0x16e45fa43b199b2 0x262440587178786 0x39dc28886390d3e 0x2162431c5110d3e) (w 0x20341d18c41184a 0x1444403869f10c6 0xb8c73448638762 0x1a7c51c8829108a))))) (q (q (q (q (w 0x2b7451f48dd98aa 0x8c438b8b2f186a 0x196c2d988dd0786 0x18e434485411ce6) (w 0x1a7c6128c410c46 0x39c44b2890691bb 0x392c73588251082 0x309442c836d11ba)) (q (w 0xe76620839d0d3e 0x211a42cc9bf1635 0x22c461a8231074a 0x1a247178e451116) (w 0x196c62a8639184a 0xe7462086230d3e 0x39d21cec3b110c6 0x25041ce43a58786))) (q (q (w 0x188c3178352873b 0x1a262ad8de48763 0x180204cc099034d 0x25ec6f84863852e) (w 0x23760998dc515fe 0x33bc6508dfd0349 0x25360808545075e 0x32fc14182bd15d9)) (q (w 0x127c060829f05ea 0x40c47280a1018a 0x2044f484d501f6 0x25466a800c92cb) (w 0x6946ee81c502ee 0x15141d7894d0352 0x26fc43441c58202 0x253610283250e1e)))) (q (q (q (w 0x1e2c4df80410361 0xdec434857d04b2 0x23f410285c3129a 0x6c644c82e3115a) (w 0xd4c0cd82c5039d 0x167431286331ca2 0x25c11283e1171a 0x17cc21784a3012a)) (q (w 0x18fc440856b0d12 0x253644c85bd0a8a 0xee450ec17703a5 0x133c2648a9d10fa) (w 0x16f44a685710982 0x16ba4a6c8990a8a 0xec43eb82290f1a 0x38ca1d8c6910ba6))) (q (q (w 0x1cd40c2899f0082 0x31e2548c5bd0e66 0xa2c1ae81cf0142 0x128c1d883b30552) (w 0x1a242b085f3085e 0x18fc44085690ad6 0x14ec2a083c486bb 0x2041ae8cbf03ae)) (q (w 0x2a441fe81e70ff6 0x27141dc83c70b7a 0x23e44a6883906fa 0x238c47e8e210362) (w 0x22b408883eb1036 0x6c645f889905c6 0x184c50282030641 0x1b0c3c685a70b5e))))))) (q (q (q (q (q (q (w 0x16f471287dd0fae 0x47c4e2836f06f6 0x13cc0d888550792 0x13dc27c88e311fa) (w 0x226428882e3115a 0x339c0af411f873a 0xdf40b1883900de 0x22b4171811f12a2)) (q (w 0xe7444c85111036 0x804618411f8222 0x26a20d8c5c3040e 0x20e43fd83c303ce) (w 0x23740e28965117e 0x4441f585111036 0x2264171811f09ee 0x7744d44201873a))) (q (q (w 0xec638382079072 0x21541e48125117e 0x13dc08f82e30402 0xe7444c85111036) (w 0x8061838ae0823f 0x1a6c69f82331cdd 0xb8c47e89c506f6 0xece45688990b86)) (q (w 0xdf43fd81e71355 0x387c0eb8839014e 0x13fa1e2c5690a8a 0x183c20b832114c2) (w 0x1794737869518c6 0x96457382330bce 0x23f426c83b3077a 0x170c171811f0a22)))) (q (q (q (w 0xe7444c88ad040a 0xf1452d88388767 0x226410282e30a8a 0x25e42f28ae6878b) (w 0x170c17188e311fa 0x25e644c88ad040a 0x25e41928c590e29 0x4cc1e285710982)) (q (w 0x22b410285c305c6 0x21542a6854b1132 0x35c423543c58aa6 0x38841e288bf05fa) (w 0x8141d9855310aa 0x2264288881b115a 0x26a21d9c11f073a 0x7741e2c5530792))) (q (q (w 0x1c1c46e883910aa 0x226417185111036 0x7ba1d9c3b3073a 0x7be3fd84f10102) (w 0x22fa38ac1e70322 0xe7444c83b30e2e 0xff436f81928767 0x59c05387fb03ce)) (q (w 0x15a470f81d303ae 0x8cc71946df8a52 0x1ccc39a8185133e 0x10e468a49798b7a) (w 0x135465f835d0d12 0xff40f387fb0102 0xf1c2de86df12f2 0x20e41be89c50772))))) (q (q (q (q (w 0x23f47108133129a 0xb8c1f5881b11c6 0x131a1aec8ad1132 0x10ec24485f10e96) (w 0x1dac3cf84ff0c02 0x2a743eb87d903c6 0xb8c2de8e251352 0xf244e2837b0792)) (q (w 0x19cc279835d10aa 0xb8c08f851109b2 0x22b41d988f91132 0xd1c186435d873a) (w 0x132443e866b02ee 0x22042a28571099e 0x267c7138cea861b 0xfd43998735124a))) (q (q (w 0x22b41be889905c6 0x79c6798606868f 0x15c42de87fb0982 0xd1c1dc86df197e) (w 0x4cc186883906fa 0x152c2a988551c42 0xb8c288881b06ba 0x22b41d988f91132)) (q (w 0x396c44c430d873a 0x388c0b14347915a 0x154c42a8ddd0346 0x20e457c83470a96) (w 0x22fc1e1895106fa 0x144440d88ad061a 0x68e1ce889905c6 0xfd41fd84390e29)))) (q (q (q (w 0x1af4399875f09fe 0x22fc41c83c314b2 0x206c26c88dd038a 0xec2186c39d0a22) (w 0xa0c5c643478792 0x35466680910b1e 0x6a40ae845d08c2 0x20426a8cbf034a)) (q (w 0x20e43fd85450202 0x10e41b681dd03c6 0x1ccc27f83f507f6 0xd1c45f8a590d7a) (w 0x136418688550792 0xe74288881b1102 0x10a435a430d8c7e 0x8ac2788c8d0e12))) (q (q (w 0x244c4a7833f045e 0xfec06487330e6a 0x1fec03d81e711ca 0x23f426c896502ba) (w 0x226417183eb11c6 0x215446e88bf0786 0x20e41b883810aa6 0x10cc1118aaa868f)) (q (w 0x2ac3b983471bba 0x18fc29486811c3e 0x21540e28e210a96 0xe74288881b0aa6) (w 0x2d6464640ab86da 0xcfc304822b049a 0x244c364879f0bc2 0x19ac39987390d22)))))) (q (q (q (q (q (w 0x13240f3887d07f6 0x15c43fd84c1099e 0xe041b880ab197e 0xb8c47188fd06da) (w 0x20e42a5863f1132 0x237445f83c3038a 0x144440d855310aa 0x244c6cf40ab873a)) (q (w 0xf0c05583f50e66 0x154c42a88dd117e 0xecc47c81a3061a 0x144440d811f05c6) (w 0x1bda055c39d1132 0x117208fc6f9139e 0x47a0d1c1650556 0x267c3ed411f840a))) (q (q (w 0xa62126c6e90dd6 0xe1c2f380890e26 0x22610282e51466 0x20e4044824d0139) (w 0x5940b18ce70222 0x47c12b805b00be 0x170c17288e311fa 0xfc35a411f840a)) (q (w 0x1c2c384801b09fe 0x1b9c3b486b312ae 0x76c044811111aa 0xc9441c8b3f0e1e) (w 0x102c1b683a9166e 0x47c1dc83cd07a6 0x238c47e84d9040a 0x388442a85531132)))) (q (q (q (w 0x21843fd897b0d46 0x206c05588cf1102 0x58a01fc39d0a22 0x167422b84331146) (w 0x17d4345862b14ba 0x102c1eb83a7133a 0x2c5a044c63f0822 0x13fa08fc6250c66)) (q (w 0x1b0c3b48e33087e 0x130430187a30f32 0x1a1c2f085b30af2 0xc408f859d0b36) (w 0x235403d843302ca 0x20e41588b3f0222 0x2241b683a9166e 0xb9401f88f90c7e))) (q (q (w 0x23f426c88610ff6 0x206c44c888111c6 0x1a8c71088550aa6 0xe7428880ab119e) (w 0x62c04e81ee807f 0x23e431f8bff1072 0x8140ff82030872 0x1bac3b7832109fe)) (q (w 0x1c74391899f129e 0x494569892306da 0xfc45f82fd07a2 0x206c47188fd09b2) (w 0x388442a85531132 0x144405588cf0d46 0x72c2bb403f873a 0x1bc26a849f02c6))))) (q (q (q (q (w 0xaf447282f71336 0x313c3d8840b01f6 0x26143ab83a30662 0x233c351803f115a) (w 0x144440d88810156 0x39241fb403f873a 0x34fc1668d2a813b 0xc4055c37d1666)) (q (w 0x4341e487931072 0x5946b788cf19ce 0x2144408b7112f6 0x215208fc553115a) (w 0x17e20e5ce21074a 0x43413289db05de 0x5946b78651165a 0x47c45f81cb119e))) (q (q (w 0xfc04284f315de 0x21542c088ad1036 0x47e1ce85111c42 0x20e401881dd0155) (w 0x5946b78ce7021a 0x154c456808512f6 0x2ae3c288550792 0x5dc04a8e4108c5)) (q (w 0x6a40d28ddd005e 0x21a2017c08519c2 0x28f43c6846b09f2 0x11aa04ac7dd0fae) (w 0x13d427b85a7163a 0x15f42da80950d36 0x233c05588bf0786 0x144440d811f0d46)))) (q (q (q (w 0x2561ce88ad007e 0x1b8a055ce010ca1 0x16842438bed0cce 0x23bc23486010c0a) (w 0x843ca82cd09e2 0x1c2c0fe826d0eaa 0xc841148db90d6a 0x1e7c5138b25184e)) (q (w 0x1f6451e86c3129e 0x91426c87dd0faa 0x26208fc3c305fa 0x32fc68c85f30bea) (w 0x1a6c32f854b175e 0x3fc01c811f0d2e 0xe9442a802f19ce 0xdec1be88390a8a))) (q (q (w 0x23f4339836d06de 0xf0c2e6808511c6 0x206c01f80ab117e 0x25447c863f09e6) (w 0xbe1ce8511115a 0x2b2404d82a504d9 0x8a40888433085e 0x118c23080c70142)) (q (w 0x13540628a2708d6 0xb9c38787fb1226 0x254418f8855059a 0x214440802f16d2) (w 0x2ac45f82fd0b9a 0x206c01f809511f2 0xe7445684f30a22 0x35bc6248650805f))))))))) (q (q (q (q (q (q (q (q (w 0x233c1cb8b6302ca 0x220427980ab005e 0x144440d803f010a 0xe7404a88f90c7e) (w 0x1444544881a805f 0x8f42da88f8812b 0x16444085111036 0xe7447e803f062a)) (q (w 0x304c407402f805e 0x6341fd403f8462 0xebc5bb8bd28133 0x315a055c69f0a8a) (w 0x47e31c8c410c52 0x3b640380ed1049 0x159a0c6c4cd0ae9 0x15cc51c81cb9ce6))) (q (q (w 0x1dea0f7c54514c6 0x4c00b83a90e2e 0x39cc0f58b2f001a 0x8f62a28a6315de) (w 0x92e12581270679 0x72a11ec0df0479 0x298c0f7823d1c9e 0x1a7c27985450ae6)) (q (w 0x20a20e5cc550c72 0x20ca0f7c89d01ea 0x92a11ec8a701ea 0x3dc17e8e39106a) (w 0x8c428880f501d2 0xf44572424b8b72 0x210c4078553024a 0x7bc118824b1652)))) (q (q (q (w 0x7be11e869f18aa 0x7bc41280f51285 0x72e01786730396 0xc5418987171019) (w 0x1a7c4c4880b01be 0x3b440a85110c72 0x37c0e580ab023e 0x1a7c612802f0a22)) (q (w 0x1cd43c98b3a8157 0xea417287e7119e 0x7ac3fd8b9506da 0x15e471084d510aa) (w 0x162a076c54511f2 0x1bdc3bf892515fa 0x78c4d4411f8df2 0x287c12b803b00ca))) (q (q (w 0x8142a983c9023e 0x37740af403b85c6 0x215408fcaf900cb 0x1a8c4678b950076) (w 0x20e440d84ed01da 0x3d407880e901ee 0x226401780df115a 0x2eba01dc0ab11f2)) (q (w 0x190415681a9149e 0xbc06f83af0a8a 0x80411340ed8076 0x22fc183832d14aa) (w 0xb8c1e241cb8c82 0x215461f88cf03ba 0x20e401d88991c42 0x341a0f5c0ab01da))))) (q (q (q (q (w 0x8ac0d841ef924a 0xcfc3098303045e 0x13dc2a8854d0676 0x1cd4489877f03de) (w 0x39c1e180990e66 0x1a8c46781cb05c6 0x3b441c8dcb03d6 0xbc06f88f90076)) (q (w 0x2ac44c88e311fa 0x39e0558e208077 0xf24076c1e307e5 0xdb41d487fb119e) (w 0x15cc5ff84d50a96 0x3d441c85450af2 0xec31f802f115a 0x6c605580e710aa))) (q (q (w 0x1e4c1e482e31351 0x314446741cb8aa6 0x39c42a81b10396 0x2264440802f01be) (w 0xb6c32740e78156 0x21541e482e31ce2 0x20e440d8545023e 0x3d407880e901ee)) (q (w 0x23f401780df115a 0x226435188cf11c6 0x1a5a08fc0ab01ce 0x16f411881b182e2) (w 0x26439989bf124a 0xb8c46e88bf0786 0x71441c8899119e 0x30bc2c98c0a8133)))) (q (q (q (w 0x148c0ae846108ba 0x1fec26a8cbf0102 0x13fc1fd843903c6 0x49452c86bd0e66) (w 0x1c1c1d788bf034a 0xf242a9863f0a8a 0x154c1e4820710aa 0x144440d809910aa)) (q (w 0x1a8c46782e3023e 0x2ac44c803b01ce 0xee01780df09b2 0x2661e188b3184d) (w 0x1c2a055c9410075 0x252073c2df05ae 0xbc06f803b0156 0xee1f787c4805f))) (q (q (w 0xba04ac4c91a51 0x36d44d240ab8a1e 0x444235411f8ffe 0xc941058160838b) (w 0x267c3e041618cca 0x265a0e5c5c31c9a 0x7dc1a741eb8cd6 0x397c1fd41ef83f2)) (q (w 0x302103cdad07ee 0x7060bb81c11752 0x8f62b080a703ad 0x92e2058d610821) (w 0x20ba126c2bd0515 0xb7c6d6429986da 0x70604681c0854b 0xff2155cd7b02c1)))))) (q (q (q (q (q (w 0x1c22152c3f7054a 0x35ea156c375070e 0x81e10382a504ea 0x118a13ac2ff063d) (w 0x36c40ea42a589aa 0xb2e25a84b30596 0x92a16dcaef1929 0x5a186c3a90d46)) (q (w 0xbf4610431382f6 0xb8c17387e88663 0xd7605080c0868f 0x2faa093c1271745) (w 0x24942cf83718796 0x1ad2093c2fd024e 0xc921c0c0e501e6 0x37c1c3c25713f2))) (q (q (w 0xe760b1815f00b6 0x216a156c3810559 0x18d41a543819c6e 0x9f41f443a98c4e) (w 0xdf441443b184f2 0xe8c2c843b39162 0xfa64cc8324878b 0xfa1f7c4c90add)) (q (w 0xb3c1fd403f87a2 0x35ac123840887e7 0xfce1e383f28853 0x1ed43bf84291ccd) (w 0x1eec3cf87b3137e 0x115e11881848853 0x24f2234cb0710bd 0x349c3d644b38876)))) (q (q (q (w 0x2c00881f503ee 0x4c442144b5802a 0x486090818e89db 0x32420c7c4cb1c35) (w 0x17340df44cb862e 0x184427d85a6837f 0x13e621c85ae89ef 0x13ee231804d08b5)) (q (w 0x2962291c37d1a99 0x1a6a2bac553024a 0x399a2c5c86909ea 0x24942c5458f85be) (w 0xa54733458b937e 0x14e214ac2df06f6 0xf5c535453985ca 0x16461e383f487af))) (q (q (w 0x28b22c9c3c31111 0x1f2c61645f586fe 0x17541028bc50f06 0x1edc32645f98bb2) (w 0x3400b87708c07 0x30b446546098026 0x2ed43b846339152 0x2bfc0b180f90c9f)) (q (w 0x4ec1c5883502be 0xb8c2e788948ccb 0x2cd2335c5b3170a 0x16cc2ec86971b7a) (w 0xee42a5869a8d03 0x1a02343c3491386 0x19ac3cc89bf124a 0x18e460d897f1196))))) (q (q (q (q (w 0x1dc2335c13b0c92 0x18d41878d1315fe 0x1a0609d8649069a 0x1a2e2eb85b31661) (w 0x22a42ec8665013d 0x1a2c65d8a8b11ea 0x192434d87d5122a 0x240434083b90452)) (q (w 0x322c2d5468b8cd6 0x10e430f897f0b66 0x1a2c2a585050a0e 0x4ec32485d70bb2) (w 0x16ae34083b90452 0x1f5448a8665176d 0xd3c18388a90d0e 0x192433589010b56))) (q (q (w 0x193c0b145ab8276 0x1d72327c13b15fe 0x2f543eb86659362 0x193a335c5070a96) (w 0x4ec324866b09c2 0x19422d5c5ab11fa 0x22ec2d588950276 0x193e28a88fc8b57)) (q (w 0x2622335c515102d 0x187c33588fd0d3e 0x16ac32484430a06 0x1dc2340c8bb11da) (w 0x305c2218d57181e 0x1a942fc88ca8d17 0x14a43d7856f1152 0x257433c867706da)))) (q (q (q (w 0x16cc2e788f5112a 0x132434585c90ee2 0x355c2ec85d5182e 0x17e6480851511fa) (w 0x17e2345c61f0a05 0x23b42d588170d02 0x26fc6af45f99176 0x175433b86818f86)) (q (w 0xdfc45446b38bb2 0x2eda35ec36d0f5e 0x327446586bd0d02 0x1a0648086b30a52) (w 0x1af41e481e11459 0x1ace48085d90baa 0x21443598b451195 0x140c282861f028e))) (q (q (w 0x1dc2340c6490d02 0x1a066ab8681182e 0x1a0447a864918d5 0x23b42d588170c9e) (w 0x150430446819176 0x16ac33546b38a76 0x35d4304466b91da 0x140a304c62d09be)) (q (w 0x15bc329860908a2 0x19ac47e869f0c72 0x19242fc86810d66 0x23f22fcc8ed1176) (w 0x20d2304c5151992 0x81453c88951a6a 0x22a45ea87d10faa 0x2622335c87b168e))))))) (q (q (q (q (q (q (w 0xf242fa46818c7a 0x16cc33545f583c2 0x262432d863b11ea 0x1a0445485f51196) (w 0x182448085d90baa 0x262c2db87708beb 0x22a441a83070c7a 0x30b41b683850d7a)) (q (w 0x225439d8915105e 0x1a6c17187dd0faa 0x232c0f083c91352 0x17d42ec85d50d4a) (w 0x193c40b86091202 0x152c2af8851102e 0x22ec47685ab0bf2 0x17d60a3834c8b57))) (q (q (w 0x17e617185bd15a1 0x30b2304c22b1b25 0x5ac381464f8bc2 0x19ae659870e82d7) (w 0x1ace33082fd063e 0x1af62b08cd10ae1 0x165a36fc1dd1189 0x9442d481fd0af6)) (q (w 0x381a373c6fd0f1e 0x2c12374c3cf046a 0x189450346eb8586 0x14ec2b946f98c32) (w 0x1c1e28a88088e07 0x141a389c5151001 0x384c23547158c32 0x35a38bc8bf05fa)))) (q (q (q (w 0xb241f240d783ce 0x7a40f087e28593 0x1c0e2ac870287cb 0x2ac452474b8d46) (w 0x1da630c8d908eab 0x23c2017c02f11e1 0x315440987738a2a 0x1f0605588728f27)) (q (w 0x14ec2bc84c10c0d 0x1a8c5b8889105ca 0x1d2c43988610fea 0x171c32687bb0f3e) (w 0x21cc3518b711122 0x315447847c58e96 0x1d2e055874b0f8a 0xe8c10f83a70815))) (q (q (w 0x110c281421f97a2 0xfbe2ae83ee8f8b 0x1e4a3e8c77f179d 0x15743e247938156) (w 0x2cdc1588e3e8f8b 0x157461947db86da 0x26ec3518e1f0fcf 0x2bbc43e48358f26)) (q (w 0x1a8c3a5883507de 0x108241ac7931376 0x1f1460b8d57181e 0x157432484c90886) (w 0x228e1e9869690a3 0x2bba41ac5151069 0x362c12948b38d46 0x22cc3f38c9491df))))) (q (q (q (q (w 0x1d2c3518793106a 0x76c07a87da8f27 0x22943fa884d094a 0x2cfc09d8bf31062) (w 0x21840448b371c7a 0x2bbc0a880290e96 0x151429487930d46 0x1f6e19980ab0b56)) (q (w 0x1f6c41ac9d910e5 0x23c23edc7930156 0x2cdc59f813b0c9a 0x1e4c62a86a30112) (w 0x1b844d888350156 0x2263c980ab0fb6 0x19cc0448dbf043d 0x1bfc5cb40898d46))) (q (q (w 0x193425c87bd0346 0x132467f82e50aee 0x23c45f988a50fea 0x5c08646e19122) (w 0x4ec3f3815f15fe 0x2bbc05586e08fb7 0x15143ed8c5510c2 0x22461f874b15de)) (q (w 0x1f6c3e087930d46 0x2bbc3a58089187e 0x2262a287930d46 0x224447885c511d5) (w 0x1d2c61f87db0156 0x1e4c3518aef18aa 0x23c22e2c0890a8a 0x1b8662a88910b8e)))) (q (q (q (w 0x1b844ec821f0fb5 0x1d2c04485c50156 0x15143c986a315de 0x35bc005810c8113) (w 0x2145448b7112e2 0x1e4c35185450112 0x87e3248a408113 0x107c21080ab17e6)) (q (w 0x298c2408017001a 0x1a8c4bd8aef0112 0x2fca044c7930e96 0x157467245c58156) (w 0x1a2e30c868a8dc3 0x1d2e04282e904d1 0x4444ea83d11b3d 0x1cfa3c9c00d02c6))) (q (q (w 0x2045d687db85ca 0x28f437f879300b6 0x359c2e3864d0f7a 0x22466386eb0e96) (w 0x1f9c3818aef10fa 0x1cfa375c6a3128a 0x28f437f879300b6 0x359c2e3864d0f7a)) (q (w 0x251443e8089198e 0x120459b8411059a 0x1a8c38187e715de 0x4345bc82648e7f) (w 0x1cfc544897105de 0x10745848b370822 0x3400980170902 0x1a8c3f3870315de)))))) (q (q (q (q (q (w 0xba44ed810c84cb 0x1cfe3518a8912e2 0x1d5c1d1899d0815 0xa0c375873f044a) (w 0x3400b826504f2 0x1a8c57787e70e06 0x212c08887f0844b 0x52a132cc5d0a12)) (q (w 0x14543d446eb8abe 0x14223a5c2250e7f 0x21f432285030dd6 0x89404484770e96) (w 0x1bae35187031612 0x4a3c9c5151015 0x1c0c37587f18fce 0x1f9c24046eb8d46))) (q (q (w 0x1bac3f8842090c3 0x2bbc351870310c2 0x1c0c00b800d0d46 0xdcc64646eb8d46) (w 0x1a142c447f18706 0x1f543eb877f0f1a 0x178c2be8953151a 0x218604087ea8d0b)) (q (w 0x16b247ac3891cc5 0x50406e45ad807a 0x140a491c4e1061e 0x140a4a1c6290c6a) (w 0x29f24a6c41f0842 0x2a8c42549578a96 0x22da4b2c7a70ef6 0x143c46349798156)))) (q (q (q (w 0x1c2c3ca85f0930b 0x1e561c588d88be3 0x236a4cbc37f07e9 0xe54205499985c6) (w 0x2676067814c9337 0x16624e7c7691311 0xc7c0fe860f0c9e 0x1202327c37f064a)) (q (w 0x33243e049d58a7a 0x9ec31e83b68f83 0xede14381f503f2 0xf0c1bf8c430d2d) (w 0xedc3d387790f56 0x198433989d9006a 0x4400580150ef6 0x1cec447846893b7))) (q (q (w 0x8c4171879104b2 0x1e9c3bc83c3101e 0x26343ba89d9006a 0x1dec4ed88850c72) (w 0x1914008800b002a 0x383403f82f8911f 0x7d4008827b04d6 0xf9a17cc28103ee)) (q (w 0x191c48e81ef07f2 0x4400580150f4e 0xeda4edc2870502 0xede44788730156) (w 0x276c19985cf05f1 0x1f740d842f99102 0x16f43908a3d0f1e 0xbe43ba823104ce))))) (q (q (q (q (w 0x1eac3bd89db0786 0x540058011076e 0x1e9a17cc8051102 0x150c4ea43b78786) (w 0x198449f8696911f 0x197632e855693ab 0xbe24edc50f10e5 0x16fc6cc49f98a1e)) (q (w 0x4d42af85050872 0x16fc3d3877b12ca 0x2c00a80110032 0x36a442f496586da) (w 0x1e844b284689473 0x40400a80110016 0x79c25a496590be 0x1cec69283f7059a))) (q (q (w 0xdb41e1864d0f7a 0x1dec4b2885b08d2 0x217c08080190f4e 0x12d600580150022) (w 0x16cc2df89af10b5 0x221429a8d2292cb 0x40425a80190c82 0x2c42f89650ef6)) (q (w 0x354225ac0150022 0x221432687b3124a 0x2c00a877b12ca 0x12d451c86410022) (w 0x4400580150f4e 0x201417c885f13f2 0x27e43d0880513b2 0x12d600880150016)))) (q (q (q (w 0x289a4d7c4391b0d 0x16fc32687bd147a 0x1e9c3bd87750462 0x54008800b106a) (w 0x6062a181809473 0xbf407480f70009 0x169c25586e29483 0x1a5c34d860b0cce)) (q (w 0xdec43d886d0786 0x26fc241899306de 0x28f461387b3124a 0xbf42dd864d0f7a) (w 0x54008800b0f4e 0x1ad411b8a26949f 0x296e43d886d1af6 0x83c11b84a10679))) (q (q (w 0x21b438286f10d5e 0x19a40d644a190f6 0x8dc1478a410942 0x11ac5138d2507ee) (w 0x28e4122886d0786 0x3dc52d8a0f0e76 0xbf46138a4f01d2 0x1b0c51e87b3137e)) (q (w 0x1dec2dd864d0f7a 0x27e425a88350f4e 0x44005880505f2 0x21413641ad802a) (w 0x264c2d985bf10b6 0x7d4495815f01be 0x1e9c69282cd03ee 0xbe44fc84b5106a)))))))) (q (q (q (q (q (q (w 0x4400580150ef6 0x6740b244a1900a 0x31c06280b119ae 0xa0400884d50102) (w 0x208c0f180b18f5a 0x6ac1e0890707ee 0x1e8469282cd0942 0x27e441a87a70ef6)) (q (w 0x54008800b100a 0x44460f892a8943 0x37c2df885b19c2 0x267c4d883670c9a) (w 0x1ccc39a87371226 0x1e9c17e877b0942 0x201417c89f9106a 0x12d400a80110016))) (q (q (w 0xb3417380b08943 0x19343dd879f0f4a 0x15642b884c10b76 0x2c3bd84810a7e) (w 0x335c2a280150022 0x22141be88230a8a 0x1e840d684a106fe 0x1dec40282f913f2)) (q (w 0x12d4008800b002a 0x6b607482c68163 0x27a465f81990219 0x74c28284bb015e) (w 0x2c00a855f03ae 0x7420ccc2810022 0xa062828c390976 0x38da163c2610ef1)))) (q (q (q (w 0x16fc1c042f98b9e 0x216c08886508703 0xbf440282670676 0x12d61e882668943) (w 0x5405582250f41 0x2c440280110016 0x6641dc84a08d5f 0x13cc005892b062a)) (q (w 0x1ef451e883f100a 0xe062d983808333 0x27520ccc1990c9a 0x22140cc83d10702) (w 0x1dd20ccc9db0d5e 0x542e78c25058e 0x32e444280110016 0x220405887c10d4a))) (q (q (w 0x16e434241998332 0x1dd43bc8885058f 0x154c17c84191836 0x191c41b83f91096) (w 0x276443981f904f6 0x4400587a70162 0x276a17cc805002a 0x239440287a713b2)) (q (w 0x4400a800b05f2 0xe065b0884a85f3 0x24aa0ccc19905f1 0x1e844ec87a714be) (w 0x4400588050a1e 0x1bfc3ed42f9802a 0x1dd432687ad0f7a 0x58c328805b0102))))) (q (q (q (q (w 0x1e844ec87a712ca 0x4400a800b0a1e 0x259449f82f9100a 0x11a217cc885100a) (w 0x128642f83a30c82 0x22146128adf0ef1 0x8c431e846906da 0x32e42d980590eea)) (q (w 0x1e9c633887310f6 0xbe444086a50d02 0x2c40cc885f0942 0x66600a80110016) (w 0xbe61b6837f08d1 0x17ec0fd81f50935 0x1efc39944698b2e 0x7d413d84688937))) (q (q (w 0x2fc422041fb83f6 0x16a461185a684f7 0x1ed448a8a2488d3 0x172431d81fa8d5f) (w 0x2ac65787a083f7 0x128618a84a08f7f 0x4400580150f7d 0x7ec35085c90c72)) (q (w 0x191c4e0891c8f7f 0x97c4ff87a70efa 0x22142f188790eea 0x4400580150f82) (w 0xdb41188ade8fb7 0x18f45a383290f4e 0x1f0444287db10be 0x7e400a88790eea)))) (q (q (q (w 0x1de40fa80110016 0x1efc008800b002a 0x1efe24a857283f3 0x16d43308dd90c01) (w 0x173c13547db8bc6 0x1f6c16682e310b6 0x7dc0fa863d05f2 0x2c00a81f90ef6)) (q (w 0x2faa0fac8850022 0x247411c89250772 0xb7c02287c30c8e 0x24f404f87a70566) (w 0x19840658adf0fb6 0x16d443d886d0f12 0x7e43bd8c9b06fe 0x1eac008800b002a))) (q (q (w 0x2c00a888503ea 0x7ec43b41f58022 0x23920fac7c103ea 0x440fa81f78a2a) (w 0x560cc800b002a 0xff20fac50f11c9 0x31320fcc2e703d2 0xd4a0fdc2fd07a2)) (q (w 0xbe6324814707ba 0x140a3e0c4d514d1 0x15143e048358c8a 0x7843d6843d1096) (w 0x11dc23e81e903ca 0x26f2436c01508e2 0x151465f487b826a 0x16cc26a845a920f)))))) (q (q (q (q (q (w 0x259652c87b30c9a 0x1e9c4b28cc910f9 0x107c23e81110276 0x5420e847108ee) (w 0x24fc71249bd8a96 0x191447285bb13b3 0x241c2a589bd0a12 0x7740f1843d0f5a)) (q (w 0x21b464a887b1096 0x11c423b841f08fa 0x2752436c0150842 0x20d447289078b76) (w 0x1e5c00a8421083e 0x36143eb49bd90da 0x276e322890b11ca 0x11ac3d581011889))) (q (q (w 0x1e9c4b187dd147a 0x276c28481110276 0x78c64a843d0f5a 0x157c42581e103ba) (w 0x21b43cb89bd0a96 0x11c423b841f08fa 0xeda436c0150842 0x2f0442543b78c92)) (q (w 0x107c1e183c90f4e 0x21b41db80150842 0x26f6041845e90db 0x276e17e837f01b5) (w 0x1eaa4fcc2e31821 0x18ec31e877919fa 0x1f5448a85cf0cb2 0x19844fc87751c4a)))) (q (q (q (w 0x20d42a58cc90f2e 0x108420f884b0792 0x2f04322886d002a 0x191400a8421083e) (w 0x28e61e189a893f3 0x28e4527c54b1299 0x1914436801505c6 0x293a52dc9f90f4e)) (q (w 0x26f2527c645002a 0x28e417387ad0b9e 0x1e9c52d8775149e 0x5420f841d13f2) (w 0x358a0fbc1f710da 0x25943d649bd89aa 0x296439983fb05ce 0x21b400a841f083a))) (q (q (w 0x1eac080843c92cb 0x5943cb837f070a 0x1eb43ba807f1882 0xfdc1fd82e705c6) (w 0x11dc23e8a590e66 0x259443e801508e2 0x1424088813b0f4e 0x32544368421083e)) (q (w 0x11f423b847103ee 0x1a6a21ec54b002a 0x23942dd886d927e 0x10f62a5843d0c8a) (w 0x28f44b2cbe10675 0x330434b87bd0c1e 0x5420f85bb127e 0x191443e49f9887a))))) (q (q (q (w 0x253432487a713f2 0x11f423b8471087a 0x24ac284443d802a 0x325421e83b70792) (w 0x11dc20f847d03ee 0x13cc00a842108e2 0x24ac1e887a683ef 0x212a1dbc4f30276)) (q (w 0x19243d383d110f6 0x54210841f0a12 0x3bc35a43b7876e 0xedc39f40e381c6) (w 0x10f632288e501df 0x212a39fc74b0f2d 0x1cfa286c50d0abe 0x2494281854b12a6))) (q (q (w 0x11a239fc64d0f66 0x1e3469b494d8e8a 0x52c2da87d7139e 0x14243cb877912a6) (w 0x18e431d854b0abe 0x108420f88350d4a 0xedc1dc81f7173e 0x11f42388477087a)) (q (w 0x16ec39f414b802a 0x108420f814b11ca 0x11f423b81f7173e 0x52e21e801508e2) (w 0x38ea1dbc5bd08ad 0x10f63908a3d0f1e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,421964425521710937570674693505602948218884),(6,119860593524869),(9,119860593524871),(10,163),(11,119860593524883),(12,702641815212294172),(15,51177306242105847302383458256748167174),(20,548888),(22,75262384554053699334561942),(23,139104865665144),(26,16711983319),(29,93091826302137192954470420),(31,454893801685901334),(33,1612345847780139015),(41,67102725657544451289243783),(44,761166618121920564),(50,9150301217023262228600),(68,16980123831),(74,14765645983),(76,423374102792126511),(78,28412155116929533650141204),(79,1711436586065633340),(85,2072663),(86,7600914342913118437519),(88,12886237208),(101,562986241667555381),(102,121509860581523),(105,196823789404230),(107,36573843258872979710517265),(108,1657381842846228521),(109,19647332235249081641074710),(113,1823994134646661126),(115,1842030526073356337),(118,3468280653922062032913),(119,7932757550916841709631),(131,824244503850426503),(132,98966516727957),(135,1031423831812808851),(138,1396149973036507155),(143,76471310414191377426645016),(144,14647106643980540108804),(147,68627683091842998856785644447011741714),(148,1396151622304178217),(165,9039872950310907445311),(176,51177428023221085793878941840464576518),(180,76167972019532010070442038),(181,1032478867289171909012273487901),(184,196820836614182),(189,9224371956933029240979),(191,986375739636080784),(192,14899847325),(193,11806208975237504303121),(194,227056131227686),(197,708130115659372115451963482134),(198,1153043565163176081),(199,932341890560434312),(204,1335320),(209,8412710707491702513800),(214,1787965339506745350),(216,1720571877216731174),(221,86321931665555),(222,122059751006365),(223,1139536611954204808),(224,48060594305461619596001413),(226,1396198901975277621),(229,3984951612623907266580),(245,77380587606841232384024780),(246,9076798001592627814550),(247,135252212474006),(248,20871880766),(249,24093081694),(250,1116972980930379863),(251,968354193227153473),(252,1441187618913198097),(253,4464580470439084810262),(256,1098978926540300421),(259,14906410421716555046944),(262,10773132750418941878276),(263,10773348923201055662084),(264,6004316231099598000573751083728900),(270,99517413433477),(271,968389381894627481),(272,8707908163811694452869),(274,139102650900633),(275,1026915284316102788),(284,262460819745340580137078677510),(286,932349587141869713),(288,95668787273862),(289,100067437764742),(293,77380587606836832525320354),(294,860289795288826018),(295,16913375373),(300,454892702644117542),(302,968374535467483271),(303,486444288784637993),(304,563005482449936425),(306,421991013104072140306758738356533866192946),(307,1396149973036736553),(314,1387141674538803220),(315,307041168527758110209454997532),(317,262470492332633250670230126598),(319,1612345847780466735),(320,67103315804720627518144646),(322,1072075721353374567144484126761),(324,63475357754257671850197139),(325,102266259734690),(330,111232539143866581753675821),(332,1441255788969713689),(337,604172774658078561908974387348),(338,127556503347336),(341,67132261031769992436841700808414363654),(342,262463237855265752723526688774),(346,11437229051170506792998),(348,4611978785392207069213),(352,7674777877104563544199),(355,68726255501353),(356,1076465876877131958),(357,34730280319139297086324912641537187982),(360,7121258459652959781012),(362,1441187618040832017),(365,9445872496305608261656),(373,7674633757517367353480),(376,6383334645262242160775),(377,869296994543485073),(380,7932969247040450379935),(390,9335151500565343912093),(393,75566055071188231870718099),(397,8117414155484079988869),(403,103366241058964),(408,11437274089915827871769),(419,92368640942129),(420,104465886920854),(424,1107989974220185750),(428,130870721258093759498174490),(430,7674561686727914750087),(431,76171588000250308236583080),(435,1387141674270367764),(436,11437260579116945760281),(437,75564874335441879278280861),(440,25636069431),(448,945833947970958132324745273406),(451,257509664014224383754369138696),(455,262462633392378466706752110620),(456,1026918033095172228),(457,8449478080004202184840),(458,869298643609600157),(459,1139516819939541151),(460,851279847053607069),(461,1139514621721690274),(462,378854990576754925162692157476),(466,391848905400557599),(467,869299743725289634),(468,116011228913830),(472,105015575683230),(473,7084369465202650300469),(475,227055459819561),(477,999886538786652223),(479,3726535067105235427369),(482,77380587629368024801648808),(491,9224241334949502181530),(492,761192459732680849),(496,860288145685758111),(498,711647910324084761),(500,1607818055877165076),(503,140752254066895),(505,1441187618040913952),(508,716156463525953590),(511,4464580466589988847624),(514,1711436586065338397),(516,196820702371878),(518,307041169708493860410606764060),(521,14765654111),(522,3689691126247949647876),(523,2150158273491089234892741214019623),(524,16711983287),(525,24025825347),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(532,1697923587220742185),(534,1459221259950268420),(539,125358017388676),(542,170981038211110),(544,1468220762757849094),(549,117661570228358),(564,13209336987435743756366),(565,1396151622304178198),(566,15053020595190753755202),(568,923326993851793540),(570,1108020212937253017),(571,932334193106534532),(573,14020088513049668362285),(574,986377388634980484),(575,995408780232728640),(576,119860593524899),(585,127557107761288),(589,21542969406),(590,864790644929011776),(591,8154397711225463095432),(592,139101174407331),(598,92919404109959),(601,1612345847981989967),(602,1396146124611723295),(606,1031424932129906845),(613,13134568224770388041779),(630,6641517000300614287390),(635,1612345847579336787),(636,196825936887846),(637,127557309071495),(638,130869725246509817381969958),(642,122060220711062),(645,14430101654),(646,4990005140191114753850668542361630),(654,126035018123768025208995866),(657,11806208975238309601309),(658,1031424932129833108),(668,10920940888539705581585),(671,1139531116677685405),(675,1139536613564719249),(690,968387732626989206),(698,1860034479222349855),(703,1868003),(706,13577272068141444628517),(707,13134550210374361784388),(709,227055929843774),(710,107598382910851808959569961),(711,1657391190574112813),(712,1441187618913386543),(713,819747495520755752),(714,11208433799),(716,1062977070777794724),(719,51509734935509093791522631834990166022),(725,7181353014),(726,13208337185015905460231),(731,968374537145360519),(738,1139530566855147724),(745,115461750924706449433526366),(749,1711436585125773371),(750,10920940901734180765704),(751,93091014645392451370721300),(758,37783433336941040001228877),(760,307042076882518952194490089516),(762,9076766462650871070879),(763,69218567184781239748165789),(764,486442640523927593),(765,138554371571884),(769,25569468520),(772,2150098843603716459575852614696964),(779,11363487112521276694548),(782,124806717800596),(793,114855037223830736656498795),(807,7708078290577981584557795260669972),(808,11342651542),(810,140754200477925),(813,17181909224),(814,262472003637517751443241058334),(818,28253823017),(821,20737638462),(822,1139547607875887266),(824,4612100385331395133472),(830,1711436585126035516),(832,140754199961781),(834,563007134804721705),(835,1720493267437797526),(836,1117015316825890936),(837,134705074331846),(839,1153060608667254972),(841,1387141674538803225),(852,169881324937257),(853,1121531005711491109),(854,1769950938648330244),(855,207266331328604),(856,14020088513049064480837),(857,4611965274593325129748),(858,1823994134176776196),(859,32039855025575894636969988),(860,76171514145718916993065096),(861,15385147558008749203476),(862,990905730226970774),(863,66527433457712),(864,3514653),(865,3547445),(866,1121496369484791862),(867,1657384043480342607),(868,3481873),(869,1751958533056086060),(870,1769972931565568044),(871,9297848144166145523836),(874,3449113),(876,3514649),(877,3547417),(878,3318043),(879,4611978781543446601757),(880,140751918456977),(881,262470492037476332793191841836),(882,3547421),(883,8620628267626314873646547602841638),(884,549496335922290735),(885,1139528917050818753),(886,3547423),(888,3252517),(889,136904567087273),(890,3252519),(892,9298271529816292950212),(893,13208868674100882374694),(894,3481897),(895,3547433),(896,911161349451798596258078523420),(897,140754468692183),(898,1783483730447679532),(899,98966248038452),(900,1819512527466643500),(901,1842030525603495980),(902,14942340130748496445506),(904,1711436585125814331),(905,86871620132894),(906,1103503968926580886),(907,74960115971417532077940758),(908,115154169283443240294711316),(909,202326044966960),(911,3137847),(914,4612154440621081542687),(915,1878068121400131634),(916,1896082519909613618),(917,11437373174605322559513),(918,208915598712924),(919,13208337185018053320745),(925,3547457),(926,3187015),(928,4612176960270029594628),(930,3252551),(932,3318087),(933,76472491059851991832363129),(935,1860053722890649650),(936,14610298737421724516418),(937,1616828004045307942),(938,139102583685172),(939,139101174407344),(942,25233924137),(944,940942028867007175288410570820),(945,3449173),(946,3514709),(947,11437260579116140453913),(948,134702926586022),(949,3449175),(950,140754200477877),(951,3514711),(952,80273342496875),(953,136353803845657),(954,756685010740740136),(956,1026900988382969956),(957,864771401797632064),(959,3416421),(960,3449189),(961,3481957),(962,100616656642201),(964,197370726621249),(966,3449191),(967,3481959),(969,100065759666230),(970,563005482315620381),(971,1134987379439861884),(974,486445940937719846),(975,3481969),(976,963850593599782998),(978,202318260338736),(979,819735405523927094),(980,684627416702812184),(981,810728206269186100),(982,657604719426961424),(983,1121499673590669445),(984,1153060604975915181),(987,3121529),(988,604170053135926692917126078488),(991,140752388235469),(992,120960708763793),(994,135254360342735),(995,7084373967159050666048),(998,15790975927630359339028),(1000,1878060425221546052),(1001,4464580475937112850464),(1005,68726255222832),(1010,127548785221701),(1011,17181630671),(1015,864770297587703849),(1016,2535563672459985595237813312790574),(1017,4464580475936307413023),(1020,14094924861596077195358),(1025,68914417101837637952241694),(1031,196819359817769),(1032,1134992872366907445),(1036,76473819180408546650243222),(1040,140750440865841),(1046,118209782161544),(1047,1441187618913247257),(1050,1121518367436062918),(1051,9076667379610442629270),(1054,73753035317191154398240964),(1061,711649014467035166),(1064,1044953324942975138),(1065,1657384043480211527),(1068,1860043825406730281),(1070,307042076661112988414421516332),(1072,810732054760554512),(1073,1657381841571020845),(1074,75264044954682815027675271),(1075,76473007564201692827549720),(1076,24025800774),(1077,51177427936563469212387987541813526534),(1078,66527433572414),(1079,73752887527039391577047177),(1080,1044960471164297352),(1082,1116968032187777040),(1084,16711688361),(1085,118210788843673),(1086,1117012568181407864),(1087,9150242661430939549736),(1089,7932964725840985636894),(1095,121509860630685),(1099,11363487112520941248532),(1105,210014908571679),(1109,210013029621791),(1113,16980222145),(1114,11843372695856515293204),(1118,89464532510089730620424200),(1122,4611978781543446609949),(1126,1153027620096893087),(1130,9150409303414520447096),(1132,563005482785480745),(1133,562985691710455856),(1134,9150409318808220278904),(1135,11437373174605322559519),(1136,1724912745834758166),(1138,1116972980930379896),(1140,562997785868541983),(1143,402911936814869313761059780899844042850308),(1146,11363757328498919055401),(1147,14610384314611744227394),(1151,7261365112830133031308303528173572),(1153,7261365112830133031308303326814212),(1155,8389599294),(1156,846776247090651269),(1157,210015110283326),(1158,1720443783440949279),(1159,3984965149814424207428),(1160,1387141674270367769),(1161,3383607),(1162,3416445),(1163,4464580475936307404829),(1164,66498963570875804693971084),(1165,1396183508611162134),(1166,135252682399907),(1167,7527167902863620022422),(1168,1396149973036736534),(1169,968374535534575763),(1170,3383679),(1171,3137917),(1172,562997786539450397),(1173,689133764974657566),(1174,10330469431197724491784),(1175,3121521),(1176,4612235516962535080016),(1177,11363464594523139842073),(1178,27716730942),(1179,134702322122872),(1180,141303955292224),(1181,869299742987010207),(1182,196819561521222),(1183,25703686248),(1184,16980582569),(1185,122060220711091),(1186,140754468937943),(1187,1396146124611698710),(1188,292764215905951773),(1189,17181909161),(1190,14648327140373164638286),(1191,3416405),(1192,2398346975800010866708),(1193,25636610142),(1194,140754468937974),(1195,1004371444501381182),(1196,1108003719927292054),(1197,25636610110),(1198,209464213676073),(1199,122060220391559),(1200,1720442134173589559),(1201,1720443783441031223),(1202,93699942342885263777652786),(1203,1855518784765689888),(1204,4612077867332318527519),(1205,549474892828246048),(1206,563017030409093158),(1207,135802303979668),(1208,139101174407337),(1209,1441187618577842208),(1210,1387138925356941332),(1211,210563725328464),(1212,139102583701558),(1213,12282175623),(1214,136905640345652),(1215,136905574121655),(1216,136905573720233),(1217,140754200461527),(1218,117660630065216),(1219,9224480056518830080178),(1220,140754200461495),(1221,1098981675319402643),(1222,136905708437673),(1223,968383332164452484),(1224,114911179358224),(1225,4464580473187998277652),(1226,1107989974219931795),(1227,11806479192865823432752),(1228,562985691710455849),(1229,9445602264932655841437),(1230,7895918115861831000198),(1231,3416373),(1232,7674768869354344947848),(1233,1026904286045216792),(1234,1139511323186667668),(1235,824254950418931862),(1236,423374103261872160),(1237,30527775292244086355132436),(1238,68726255485008),(1239,1044949473028087879),(1240,3449209),(1241,4464580475937247166496),(1242,4464580475937247166512),(1243,4464580475937246937105),(1244,105563317526592),(1245,139104932782273),(1246,108864805871761),(1247,3383655),(1248,27717525629),(1249,999917327058518166),(1250,28412155116929533650272276),(1251,7010478902823754031246),(1252,17181663387),(1253,563007134804459568),(1254,454899300183744553),(1255,1153058406556688550),(1256,227056131260486),(1257,2287643992258964013076),(1258,68727597760574),(1259,968374537145335958),(1260,544992735825240095),(1261,37781330218940160975044630),(1262,3121461),(1263,257522057164172478927826354196),(1264,1391681012522254396),(1265,37783433282875301464145940),(1266,4612100385331260874784),(1267,2398346975800010735636),(1268,84122707067025),(1269,208915598639164),(1270,10268885137),(1271,208915598770236),(1272,3121463),(1273,1396151622304153638),(1274,3121473),(1275,9187509969790390550692),(1277,75566940623001156505231541),(1278,86321931550853),(1279,1603350193599062057),(1280,74357940782199410422628500),(1281,2398324455052759318560),(1282,262463237744544753136515039236),(1283,76171329691790631067287748),(1284,9298226493818341236872),(1285,210564866080828),(1286,1337628469936914480),(1287,1387141674270367780),(1288,1950094376940470304),(1289,1121496924677243028),(1290,13209264929839289655334),(1291,1396149973036736550),(1292,67102467358087024028598414),(1293,37782658497103457337729053),(1294,8191340761509711290518),(1295,10920927390936103985190),(1296,106115624304689),(1297,1139511323186667653),(1298,208915598770268),(1299,1396151622304178214),(1300,1026920778988101686),(1301,19647332235247982129446932),(1302,37783433354935644885319712),(1303,37783433354935644281241632),(1304,623995532835148849702751412388),(1305,11363433064927097757716),(1306,9445602257235269116061),(1307,98966516727829),(1309,1098981675453816996),(1310,3547447),(1311,468426042454237222),(1312,51509329287318229683933761470952808454),(1313,1720481173145518202),(1314,1720481173145075761),(1315,1387138925356941337),(1316,9003042535651304448173),(1317,25569501246),(1318,869298644079460514),(1320,1044960471768170628),(1321,4464580475937112719391),(1322,1098977826827509908),(1323,1387137825643986969),(1330,563016480854868028),(1331,4949482415780776796520441406890021),(1332,120960709165215),(1334,11437274089914821238809),(1335,4612100397425888780319),(1336,1878069772278399068),(1337,1724947384947744860),(1338,7674638263315883761806),(1339,3023169),(1340,229256563433501),(1341,7674534665130284777605),(1342,563016480854884414),(1343,999886538451083406),(1344,11437274089915827929119),(1345,1711436586065633372),(1346,1711436586065240109),(1347,113260906021007),(1348,11342651540),(1349,136905708339381),(1350,563009334029303856),(1351,117659825012788),(1353,120960709157063),(1354,15975348768584749072420),(1355,1044949475913932933),(1356,11806479192864883712025),(1357,75566940623001156840734867),(1359,1720442133703827487),(1360,9187334333253817720985),(1362,9002835366219214913669),(1363,15200680133767079567401),(1364,36573843258872979106553885),(1366,810733703222796349),(1367,1441187618913255455),(1368,108864805675144),(1370,563007134334844976),(1371,3137895),(1372,105565935476894),(1373,136905573982401),(1374,136903627645109),(1375,3121509),(1376,1607853794636169276),(1377,135254628819142),(1378,118210789040275),(1379,9150553435095270719608),(1381,118211392774279),(1382,1107994922022486151),(1383,614092010897345138692159750264),(1384,486445940937900080),(1386,7785350250207089180806),(1387,309517049565613613484863782953),(1388,68726255124518),(1389,1697908740726382630),(1391,68726255222822),(1392,1098977826827346053),(1393,1720443782971187231),(1395,59380406288420),(1396,9445602261084499361949),(1397,196820836614214),(1399,17181941965),(1401,140751918465183),(1402,140752388317341),(1403,140752186957981),(1404,10537345157),(1405,1135024764445753439),(1407,10268885125),(1408,136905708314793),(1409,1139510222534189209),(1412,8043748802220791185540),(1413,6678478046841699205160),(1414,103366240837765),(1415,124807187701924),(1416,14094969864054427680815),(1417,4612077864584009211933),(1418,140750440882237),(1419,9445840957362778030255),(1420,32946955232168386186657838),(1421,1612345845901353001),(1423,1711436586065297437),(1424,9298023808193663434908),(1425,1031423832416747653),(1426,1396163717401862163),(1427,1107986125795221654),(1429,196819561521190),(1430,963870386419851397),(1431,1026940575633997924),(1433,3210026235789811384351),(1436,14130498728526183006240),(1438,999899734335545494),(1440,864788446912512165),(1441,4612154440622759346207),(1443,136902151168181),(1444,1134986279256465449),(1445,10846928735012546469897),(1446,1026899886588960809),(1447,7674638263316420632718),(1448,85772108734599),(1449,1121500773102297223),(1451,125908511039623),(1453,1720443782971269151),(1454,9297978754048064987190),(1455,7896021713497137275014),(1458,1121499673590669476),(1459,1121500773102297238),(1461,6752319063033396625460),(1462,11400641839687277518884),(1463,1098981675319574661),(1465,1616826354777866278),(1466,14631444615),(1469,15975632526148068778020),(1470,421967748591690496340042742049644080152580),(1471,98966516703367),(1472,6641535015798703177780),(1473,1441187618913329184),(1474,202317321011248),(1475,99516071157893),(1476,968373436358566035),(1477,118209647943827),(1479,9076667379610442522774),(1480,968380035039142047),(1481,74961333785352945877303326),(1482,136354743525417),(1484,9150589481488032718968),(1485,614092616356500735821922615416),(1486,196825936887909),(1487,981897982156210240),(1488,1396183508611162150),(1490,936845490053587077),(1491,136904567070889),(1492,119860794368133),(1493,15385134050510616698930),(1496,11437260579116744433689),(1497,1603350193800781892),(1498,968374535467376775),(1500,208915598712892),(1501,27716984926),(1502,9150553421901131186296),(1503,210014908588079),(1505,981897982156111924),(1507,13909313444425517948969),(1508,9298127387684947132540),(1509,1612345847981678639),(1510,66527702065219),(1511,1603340847951945796),(1515,210013029670971),(1516,1657381842846081063),(1517,14020088513049668231213),(1518,940942028867007175288410374204),(1519,2398346975800010866710),(1521,74356870862035935812698271),(1522,118210788769887),(1523,118207567093831),(1524,118203875909655),(1525,25636094011),(1526,15385134050509878386741),(1527,4612231011163213062175),(1529,981902380337037398),(1531,118211594346631),(1532,1724914395572043808),(1533,855784545857036423),(1534,9150553435095270621214),(1536,37782953658532082238308398),(1537,122060219670551),(1538,1044928025571156005),(1539,127557107327109),(1540,1715907196182986784),(1542,1657384043479932965),(1543,127557309087877),(1544,562985691710357536),(1546,23958888510),(1547,122060220588167),(1548,2941249),(1549,139104933036225),(1550,886461786031279113793989632032),(1552,11437274089915626545177),(1553,1468220762757849127),(1554,17181909221),(1556,1612345847780614223),(1557,936845489248256133),(1558,14020088513050138124341),(1560,59152755433121046056936128967443071012),(1562,17181565087),(1563,563009334029287504),(1564,67102983763327300746215558),(1565,8080390061297998364806),(1566,53881573171255),(1568,16980582646),(1570,10268868753),(1571,122609909424262),(1573,756692158840733736),(1575,12147957893),(1576,1139516820744847508),(1577,6198858194026887266344),(1578,16980582583),(1581,118209782161556),(1582,1108003719927292057),(1583,262470492037476332793527459884),(1584,9076798001593969991833),(1585,25636331607),(1586,86321931624581),(1587,140754200223925),(1588,7785255666367503343748),(1589,16712122597),(1590,9076847541189870796937),(1591,87421443178631),(1592,87421443252359),(1593,14094753691269427855407),(1594,1049447026616762533),(1595,10268868743),(1597,73752887527039391577047172),(1598,6198813158030546354216),(1599,9187302805307445731481),(1600,6752265023136403062824),(1601,6678478045741919027240),(1602,9076653868811560534184),(1603,549498535147192400),(1604,97318054715526),(1605,24093081662),(1606,262472003526792244406432153644),(1607,1031423832416821381),(1608,195720318328868),(1609,1715907196317302832),(1611,1697887299444195350),(1612,1396151622304153622),(1613,563005483121025065),(1614,136904097628353),(1615,139104932839644),(1616,84122707067015),(1617,562985691710226461),(1618,562985691240456221),(1619,11806208971389683367967),(1620,981889732597473426),(1621,136349643374679),(1622,9445872497954875834408),(1623,1153058410180968663),(1624,562986791423369269),(1625,27716960318),(1626,25569476670),(1627,563017027993190429),(1628,16712007873),(1629,136904768790711),(1630,210563456843846),(1631,14899970193),(1632,3080313),(1633,1135043460439179456),(1634,4464580475936307404817),(1636,16980582615),(1637,1031427680908943508),(1638,1004404982089474194),(1639,544759511306613043529272934533),(1641,267426484283635801780595769380),(1643,14765711567),(1645,7932955736241568268438),(1646,1044949476048183449),(1647,968374536474140819),(1649,1031438677165801605),(1651,9150292209824074612856),(1652,1108007568822427798),(1653,1387144422915194909),(1654,819738698689454101),(1656,14020088513049064284205),(1658,1531345382561955860),(1659,999917328065290393),(1660,1121514518809403542),(1661,19647332235247982129446937),(1664,14429708423),(1665,487301963811341286000979146616945768546308),(1666,1396146124611641369),(1668,136905574121687),(1669,1135026966690889852),(1670,74357129229057803179778183),(1671,170982245933111),(1672,139104933036264),(1673,1108003719927357575),(1675,138553096544380),(1677,11806208974138932191257),(1678,27649843304),(1679,24093073512),(1680,25637412986),(1682,1441187618913443888),(1686,14429659271),(1687,1878034033519509524),(1688,139104932602039),(1689,1121493075581255816),(1691,196823789404261),(1692,936857587298803845),(1693,227055929581609),(1694,25234841721),(1695,55531645943846),(1696,1135033011521355909),(1697,16711983297),(1698,196819561111590),(1699,15238406777946870431766),(1700,74355690216367074399404166),(1701,210014908719159),(1703,15976740411656871657494),(1705,6936791010669057196179),(1706,67073900716079),(1707,122060220588179),(1708,968389931113570457),(1709,1697924136976580687),(1710,1031424932129742981),(1711,24026603621),(1714,1387190602537803812),(1715,981897982156013608),(1716,454893802491346985),(1717,1603340847750127652),(1718,1441187618107940889),(1719,10268860552),(1721,100615985504392),(1723,25636118587),(1724,117661570228375),(1726,990895282651873413),(1727,6198808639032118452264),(1728,1657381843852976176),(1729,68726255239216),(1732,562985691576197168),(1733,262463237560108839246212947972),(1734,16980582632),(1735,5756032705080064180249),(1738,1441187619047702569),(1739,208915598770267),(1741,135802303979684),(1742,1711436585126060123),(1743,1396149973036638230),(1744,1711436585125765173),(1745,2150158270771006118243477641109550),(1746,1441187619047702573),(1747,2150158270771006118245676664365100),(1748,134152566628500),(1749,1697925787183546445),(1750,1819512527936544812),(1751,1720571877216796734),(1753,1031427681043259561),(1754,6678405983748827086872),(1755,126035128804232467466305562),(1760,8191210140077483270291),(1761,99517144998041),(1762,100615985504404),(1763,824248351939559476),(1764,9150409306713055330424),(1765,1116978479696379925),(1766,633901773896608793328585293983),(1767,623991905946860888497117528197),(1768,55314223014629288371585052),(1769,9187302791561939550332),(1770,112713230516357),(1771,74357940741665912989597844),(1773,136905707921577),(1774,9150301217023463555192),(1775,1117014217448464504),(1776,1117012568382251128),(1777,2535563672460207005706293258600492),(1779,139100368904339),(1780,1612345847780401199),(1781,4612140932573126123551),(1782,941309503033819184),(1783,140754468716701),(1785,1139532215585505332),(1786,15348159491520040681513),(1787,1657384043480096815),(1788,1044952774448578694),(1789,129757741392005),(1791,1117012568382750840),(1793,1112516666678870180),(1794,135805055344773),(1796,11400479686457903456281),(1797,74356280534697629862477956),(1798,8560108998253152895110),(1799,309517049787010571166598676524),(1800,8154442778558623580184),(1802,8412539540465131749476),(1803,702645113142878232),(1804,140754200338601),(1806,9150409303414520348702),(1807,1139547059999326328),(1810,210013029670943),(1811,25636094003),(1812,7084265880767993774144),(1813,3726490030009248718868),(1814,454893802491289620),(1817,51177427936563469212387985891740778502),(1818,1044961022799421573),(1820,170980836565033),(1823,3166850113202627106908418604445470220431294481),(1825,126037158072189611890327607),(1826,1139532215585603648),(1827,1116976830026424440),(1833,62871226944396526168932488),(1834,2150098845719558045365482201071620),(1835,505137571515252641315635175556),(1836,819741997962616886),(1838,307042076661112990063823175724),(1840,71334740861516989099909265),(1842,73753035317191150639693957),(1843,202318260568112),(1846,761166617920593972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc0fb8abb173d 0x21f400a847d08e2 0x11c423b814b01de 0x2a9a077c01508fa) (w 0x1dd20a5c661126a 0x1eac3bc814b10f2 0x2af43cb854b0c76 0x107c04488351576)) (q (w 0x11dc0fb8b9f0842 0x3bc00a847108fa 0x242c17e88e08297 0x251463387970f56) (w 0x1a942a585090222 0x2e7c210841f106a 0x11c423e847703ee 0x1e9c32280ef002a))) (q (q (w 0x170453e414b8296 0x190c34587790a96 0x52c47280ef083e 0x281c5974457802a) (w 0x275439fc5b30b82 0x11dc20e842308ae 0x3bc00a847108fa 0x115e3cb814b11ca)) (q (w 0x170439f8643165d 0x7dc3a58b9e8e7f 0x54238847d08ee 0x115e22b814b11ca) (w 0x1d2e0a585bb11c9 0x1a5c2a5860f12c9 0x1ecc51e89250d36 0x19243d3864d0f7a)))) (q (q (q (w 0x23940778015083e 0x1432470c74b0296 0xcec3d481111762 0x140a132c2fd04ca) (w 0x2243cb8a7d0a96 0x108420f82650f4e 0x11f423b81f7173e 0x2384077801508e2)) (q (w 0x115c3d587bd147a 0x52c472874b0c9a 0x99602e841481df 0x102c46683b90701) (w 0x1e9c3be836d124a 0x1de413089ff11b2 0x2fcc65c86a50b92 0x11f4238847701de))) (q (q (w 0x172437c4381802a 0x1dec64d8b2f18d6 0x11dc20e847d0702 0xe06339801508e2) (w 0x11dc077850f17e5 0x105600a847d08e2 0x115e2e4863b140d 0x11f420a838110f9)) (q (w 0xe0600a847108ee 0x1e5a286c5110f51 0x3bc1c086f98b8a 0x5423e847108ee) (w 0x1abe357864c8703 0x143622f80850a19 0x1dd420a887d0b9e 0x2fcc20f841d0702))))) (q (q (q (q (w 0x11c423b847d01de 0x10742864381802a 0x173c0778bf3083e 0x54238847708fa) (w 0x2ac39f80588a1b 0x1dc4211850d11ca 0x11f40778bf3083a 0x1eac00a847108ee)) (q (w 0x34ec3e1450d8702 0x14343ba86611506 0x105443e84570ef2 0x11c423b847d0ce6) (w 0x1cfe2118015083a 0x191c183835f0c6d 0x21f422b873f0f4e 0x108420e8423082a))) (q (q (w 0x54238847708fa 0x19cc28683810f56 0xe041af87aa882b 0x1074211867308ae) (w 0x54238847d0a1a 0xb7461e838e86bf 0x2b6456f878905a6 0x1e9c2be8231101e)) (q (w 0x14343ba83810ee2 0x108c33984570ef2 0x14d40778bf309b2 0x1074238847708fa) (w 0x27ea20ac415002a 0x108c1af84150c8e 0xe043d580150842 0x11f40778bf303ea)))) (q (q (q (w 0x1be400a847108ee 0x11c423b847d01de 0x18f40fa435f802a 0x11dc0778bf306be) (w 0x1eac00a847d08e2 0x2c4437140ef8702 0x14dc2978379071a 0xd7e0f1896883eb)) (q (w 0x254a1c0c83d140d 0x24bc30244159b02 0x27a20ec5e31506 0x19845128d5b03ea) (w 0x24943da89150bc6 0x7d63dd879f0f66 0x108e07d81030f41 0x115e09681370f41))) (q (q (w 0x11de03980670f41 0x143603680790f41 0x18de2be827f1839 0x2e0a37cc06b06b9) (w 0xe140f2867d13ea 0x14bc29b86e28e7f 0x251a1bcc379071a 0xb8c4cb474b8462)) (q (w 0x20f6307809e8ee3 0x1e0c36187cb063a 0xc762f18c910f0e 0x35606780d50341) (w 0x1e1e075838b0649 0x19f2290c521030d 0x1da21c6c38d0bd6 0x79c1fe48cd8772)))))) (q (q (q (q (q (w 0x156467448e1870a 0x9bc6898e0c925f 0x118c2678a08926b 0x28aa4a3c4331bf6) (w 0x259617e81e501d6 0x20ec40880f51389 0x60e0f18182932f 0x27e658484430019)) (q (w 0x22741dc8aa11085 0x19844b0869916b6 0x1f6c58a8d8293f7 0xee452586789473) (w 0xb34208840f06da 0x104633085e31472 0x11d632284751305 0x258e5568a0b12c5))) (q (q (w 0x152c2e48685114d 0x16cc02c88870aee 0x2ac45788a90cb6 0x10724c1c475114a) (w 0x135445387eb05ca 0x221c33084c10b92 0x22a432d85b300b2 0x11d445280ab115e)) (q (w 0x25143aa441d9306 0x22ba4a2c8af08eb 0x13f43ee49838eaa 0xb8c4ad8a3f15ae) (w 0x8c445488a10b7a 0x19144528e19110e 0x262444e83c30ca6 0x172465c889f0c76)))) (q (q (q (w 0x172432986451306 0x35144f944fd8c76 0x1624c1c2310b7a 0x196432288a51152) (w 0x1e344c188870b96 0x256c3ee8a3d0fae 0x227c34f88af0786 0x28e631d84fd0d4a)) (q (w 0x154c32884ed1701 0xcdc46d84ff155a 0x16841388727059a 0x1dac3ea86610452) (w 0x1e344c18887010a 0x256c3ee8a3d0fae 0x227c34f88af0786 0x4440b143378d4a))) (q (q (w 0xa2c1588c0089db 0xb9c0be82150c0a 0x145c2938597021a 0x28245448d6f0fd6) (w 0x15b426484d51786 0x118424984c10ad6 0xc0c2d884390876 0x228442f83410c26)) (q (w 0x21427687d90f3e 0x1f5c3c68983110e 0xf0c4ad87dd147a 0x168c19b4215915e) (w 0x28e470284d9042a 0x18943138645114a 0x221c2e586590c46 0x1f5c51e878d1306))))) (q (q (q (q (w 0x18ec1e1895b0fba 0x1a7c45786a5113e 0x106444e421589fa 0x150c6674215842a) (w 0xc40b242b188e6 0xc0e03c82cd04e6 0x203a19bc0ff02b9 0x23344bf44939916)) (q (w 0x8c4171889d1396 0x227c3c48b2b0452 0x85445385b51972 0x9bc0fe8ae689db) (w 0x13b444380790606 0x16d43c48b2b0452 0x227c10a88a70bc6 0x19143aa43039972))) (q (q (w 0x22bc4be869f0ca6 0x1a7c4a243038606 0x77433844ed915e 0xf2433844fd955a) (w 0x1984539890c8b63 0x25163528410919b 0x2a0c29a8af9104d 0x221c2f1866112ba)) (q (w 0x229c27683030b9e 0x1a144434303842a 0x22a43aa8059115e 0x2b12504c5b309e6) (w 0x58c5da87ab08aa 0x13f251cc30316d6 0x28e465c889f0792 0x2274413855f1086)))) (q (q (q (w 0x2ab450589fa89fb 0x32e432c889f0c42 0x229444e86470a96 0x13f44528a0909fa) (w 0x13f610a88a70a96 0x1a9420e88cd1085 0x152c27e8963113e 0x227a27ec215114e)) (q (w 0x210c20e89610d4a 0x1f0c492854b119a 0x85445386611506 0x3e44bd87aa883b) (w 0x233644e8b6b02be 0x107618184fd083a 0x209a27ec3031199 0x107427e88cd8a6a))) (q (q (w 0x1076466841c92c7 0x854453854b058d 0x8544a288a6919b 0x1fac43089a093f7) (w 0x17fc16682e70982 0x24343ec879f0c02 0x157c2ac88431786 0x22a402c88a50aba)) (q (w 0x227c2da85e30a96 0x1074466888713f6 0x16610a88a712c6 0x13b21afc2e106bd) (w 0x10762b9805980b2 0x16cc2bb84c1186d 0x107429480590cb6 0x85445388af0bc6))))))) (q (q (q (q (q (q (w 0x4bc3d5405988ea 0x1e24434441d8272 0x1f6c27e8aac88eb 0x2144438347101e) (w 0x1a7c45787890102 0x229c02c86a5113e 0xb3469944fd842a 0xf0c1188d83110e)) (q (w 0x13f40b18b6b113a 0x16d43c48b2b0452 0x1a9444f869f115e 0x16410a88a70606) (w 0x8561e18d3e80b3 0x124a181c94d0e09 0x1e4451e82311742 0x8b458c4493901e))) (q (q (w 0x1e7c5958beb0c02 0x153c2aa89bf124a 0xfec4d487330e72 0x13f617181e10792) (w 0x16f41e18231147d 0x28f43c68a14919b 0x1cfe29a873e929b 0x1f740f083c91421)) (q (w 0x152c2af89531086 0x258e27680591012 0x14145e1844915a9 0x6f449784498a0e) (w 0x209c6b68843028e 0x1f74260873b1532 0x23344a98ab5113a 0x13b402c880910be)))) (q (q (q (w 0x221c17185bd0c8a 0x6f428b844893f7 0x17a4260865d028e 0x18043038d81113a) (w 0x1f643c6879f1306 0x22a4450885f0fae 0x16f432284f309da 0x210c4fd888705c6)) (q (w 0x14140c0891e837b 0xee41e1889d028e 0x1f7451e81bc8893 0x210c276844912b6) (w 0x197429789ea837b 0x1e7c3008d810bd2 0x2a6439a8739122a 0x22840de8827155a))) (q (q (w 0x13b402c88091152 0x221c17185bd09e6 0xf2460841bd93f6 0x6f4413c1e10893) (w 0x16440484ed05c6 0x14a42b941bd910e 0x1a144ae854b1506 0x19842de86a50bc6)) (q (w 0x1954453468589da 0x221c32286a50d0a 0x164547468590f2 0x144440446858d0a) (w 0x894383491f80b2 0x19741e68e0e9307 0x399c1478c9093f7 0x16d45e74a098bce))))) (q (q (q (q (w 0x1f3c6a787c29417 0xf2c1e7838e9423 0x1f744a687d6942b 0x51c0f6494d8d2e) (w 0x22b251cc3dd03db 0x2ce448546858d0a 0x28fe18880dc9217 0x3182527ccc51085)) (q (w 0x51c0e94a598c92 0x296e28788a483a7 0x33a250ac3c31429 0x36ba52ec645026a) (w 0x22b252fc9bf124a 0x298633984ed0a2a 0x22b23d5c13f0f55 0x298e33984ed0b76))) (q (q (w 0x13b445689830ea9 0x27a24c1c89f0ce6 0x10e42d34a6b826a 0x135c308850314e7) (w 0x184643d884289af 0x1d5428a8cc51012 0x110c33984ed115a 0x260c173875514c6)) (q (w 0x10744308ce2951f 0x110c264850b151e 0x22b43aa85151012 0x210a20ec67309da) (w 0x32fc2a5855f13b2 0x37cc4c18a630fd6 0x19cc27688ad0eaa 0x298c5348a4e90c3)))) (q (q (q (w 0x19cc27688ad0eaa 0x260c43082e71be6 0x276426086be93b3 0x298c20e886105ce) (w 0x19cc27688ad1306 0x141409d8706883b 0x19cc27688ad0eaa 0x218648d8d4a8d7f)) (q (w 0x249435f889d0786 0x1d5428281111226 0x13b44568a631a3a 0x357a35fc54b0ce6) (w 0x298c35f891b9a3e 0x13b4456841d114e 0x298c48d46bf8ce6 0x13b4456841d114e))) (q (q (w 0xf24308441d8ce6 0x19343d989250d36 0x1d5435f8a63083a 0x107633984ed115a) (w 0x107620e8a611011 0x260a308c07b18d1 0x5041a7441d883a 0x1e6a35fc649061e)) (q (w 0x5143d547558fa2 0x15642ae8bc28f57 0x2534305879c8fa3 0x24545ee479d8786) (w 0x1d5430049838efe 0x3fc15847558b6a 0x2adc43442b18012 0x1cf43ac49d99c4a)))))) (q (q (q (q (q (w 0x129c17384c70882 0x11d46438a8d008a 0x15f42da87890b52 0x1c3239ec5e30cc2) (w 0x19ec2a88dad0922 0x318c4a986970cf2 0x1c3c36189250f9e 0x4d40b147598cc2)) (q (w 0xd6c14e824c949f 0x19142708c6c849b 0x134626886f894c3 0x298e40980eb1061) (w 0x18d421c80d317c5 0x34e0a385070a0a 0x190c11184350b39 0x2a3e65588f0886b))) (q (q (w 0x2a460bb855b03a1 0x29222eec5dd1121 0x292632183a7149a 0x3ba54ec1e1103d) (w 0x204a551c0fd020a 0x2ac4484aab8156 0x1fbe17187ee9567 0x36da52dca5b1159)) (q (w 0x2382564c4db0a56 0xc2c0774ad385c2 0xc9c32182230656 0x2b964978ba895bb) (w 0xe0c1fa82930cf1 0x5d60ba81d495db 0x297222bc13b08ad 0x128433645638ac6)))) (q (q (q (w 0x19b63238b8e8943 0x292252ec64917c5 0x32c40654a4987b6 0xf1631c83c48197) (w 0x17c2186c5450619 0x4dc12e45f18baa 0x74e1ee81d284bb 0xb2a578cda91bad)) (q (w 0x1f44a342cb896e 0x7d62e081f4896f 0x29020edc1db1c7d 0x349446349478052) (w 0x390c45d4a41916e 0x22ba2ebc5d90bae 0xf5a57ec81d01e2 0x5f6337839502fa))) (q (q (w 0x15221ebc5d50c65 0x3407745d588de 0x2c160bb81730c67 0x2242583c29113dd) (w 0x9e45904b098eba 0x108410f87a6963b 0x19146ed421f883e 0x198c28c867a8843)) (q (w 0x19b6310866c8cc7 0x233a3d3c3a70695 0xad41284985930a 0x24ce1c58932856b) (w 0xcea590c4330b35 0x13421abc35706aa 0x1aa450744d18126 0x2fe46a546a9840a))))) (q (q (q (q (w 0x2bca594c1e50786 0x22e23dfc55f0f7e 0x2cc646088b108ea 0x336a59ac4cf0add) (w 0x9340ea4b378292 0x29fe53f81730342 0xbf419d8b15063d 0x2ce64be8656962b)) (q (w 0x3414479855f10ad 0x1f74712472b8e56 0x157c3958857147a 0x357c47d472b8a96) (w 0x226a59dc63b0d16 0x17242e788fb139a 0x2d163228659167f 0x11ac390878f1675))) (q (q (w 0x2d1430f85070222 0x1522395c6450e56 0x12542bb4b3b88f2 0x11442bb44958ae6) (w 0x2d1655d865b0d16 0x2d562808acd1a91 0x267c37e88ef14ad 0x1b5e0ab86d30dae)) (q (w 0x76436b805b08b9 0x15e424c85431076 0x32141d3828d099e 0x16cc44288e71202) (w 0x1e5c00d8245162e 0x2d542848ac50292 0x157c42b82450d56 0x22bc2ac855d1a16)))) (q (q (q (w 0x2c5c30f865b0d02 0xa3655d86450c42 0x24dc06f8a8915f9 0x277a36bc89b0c96) (w 0xccc17e893503fa 0x179438648ef8afa 0x1ccc3be8207179e 0x276452f85550a9e)) (q (w 0x303a103c3c90b6a 0x81c21c868b0ad6 0x50442b814b03c2 0x1cac46085b7028e) (w 0x25f431088e71202 0x21e4468863b11f6 0x2302103c5cf0cb6 0x207409d808511de))) (q (q (w 0x25f430f8619040e 0x18ec47d85cf0b6a 0xb9c3998d6c840f 0x135421c87fd14be) (w 0xf2403e846308be 0x51c0a088570296 0x207439588c10b6e 0x16d410384251512)) (q (w 0x18ec47d897d0c42 0x21e446886d70b9e 0x1444479414b9136 0x81c544881c840f) (w 0x38320a5c89b0296 0xcc0188df90276 0x33c43880570f2e 0x18ec40e85e582b2)))))))) (q (q (q (q (q (q (q (w 0x1b5e0a5889b0b9e 0x215c5958c191ad9 0x24e40a38229059a 0x196c706826f04e6) (w 0x9401882070b6a 0x1b5c0a8810b000e 0x192c49b814b019e 0x226c2e7863b11f6)) (q (w 0x196c4ec89388063 0x33e421c854b10ae 0x187c30c85090a0e 0x226c2e7863b11f6) (w 0x194440e414b8062 0xc436bc89b0a22 0x2072018c14b11e6 0x1f64430414b8a22))) (q (q (w 0xf0c3c8878f147a 0x7f4166826a8e1b 0x23be58c8c310c02 0x226a36bc6d711e5) (w 0x12b43cb49019296 0x22bc1d288571ade 0x2142e78ba7096e 0xe942f28a88874b)) (q (w 0x25fc460814b0b9e 0x1b5c48089390b9e 0xe96018889b11e6 0x2632256ca5f0e65) (w 0xc444d83a50c8a 0x7a41738972874b 0x2bcc2588d0a8bcb 0x12c643d85630f7e)))) (q (q (q (w 0x19b6099866d1311 0x4c42768c4f0f2d 0x23ec6b781631ad2 0x196c6128b4908b2) (w 0x2ba36bc3a509aa 0x7445bf80bb8176 0x1a046e28d73167a 0x272436b88c10266)) (q (w 0x345c23c855b15ea 0x2344408839c8daf 0x19b459c86ab1692 0xe9432381331312) (w 0x156c2b08d0b0a86 0x16cc36b85790aee 0x38b447d439d8cb6 0x22bc07a83a5184a))) (q (q (w 0x158468585431076 0x1b5c2bc85770ab6 0x21ba1cec39d1182 0x24dc3cb8c2501f6) (w 0xe94122806f0c96 0x192c49b862915c2 0x19b61ce83151672 0x35bc0b181310f2d)) (q (w 0x2ce43148ae10cda 0x192c1ce8315126e 0x19b662381a2873b 0xe746388c250102) (w 0x12c436b85770af2 0x140425c8d78873b 0x15dc2bc81630346 0x68e61284d50102))))) (q (q (q (q (w 0x30942bb866d0af1 0x2bec4e783b91bda 0x230412c813b0452 0x444627803f115e) (w 0x215c6b781630f2e 0x23ec32d85b3073a 0xe940d18b49184a 0x44401f81688963)) (q (w 0x12c4007800702c6 0x309447d839d10ae 0x298447944b1874a 0xfe01f8111024a) (w 0x15e428f85d50acd 0x2b140dd84b98aee 0x1e5c01f88c11ba6 0x1ec22c845500de))) (q (q (w 0xe9461288fb0962 0xfe32d839d10ae 0xc6c39981830ff9 0x1e5c489836d1022) (w 0x4e4097846b17be 0x24bc68b431b8222 0x19142b682e30636 0xe761d2803f1272)) (q (w 0x58a22ac5631a2d 0x355c09d8a590c22 0x115442b839d1182 0xe7601f856b110a) (w 0xc4c22acaff0f2d 0x2a7c460865f12f6 0x60c39989250aea 0xe9426784d50ffa)))) (q (q (q (w 0xfc2b5856d1272 0x154c4cb84c911e6 0x24e4171839d11e6 0x374a189c3a5007e) (w 0x1ccc2ba88c115f2 0xc4c26a87fd0306 0x24e41718553132e 0xfc1ce88f3074a)) (q (w 0x3fc58281a48627 0xdb440884c9099e 0x4ac460879717be 0xb8c08881330262) (w 0xfc2b683a51272 0x11564bd8454873b 0x7440d380a91cad 0x25440bb8a1d06da))) (q (q (w 0x1e5c65080df16fe 0x2bfc460817f062a 0x133c26a817f08aa 0x24e417186a51a2e) (w 0xfc2b5856d074a 0x2a61898857073a 0x75c35e85950175 0x4cc6b98b3d0692)) (q (w 0xf0c1e488c110ae 0x15ac2b689390772 0x3ec36740bb807e 0x13b40b1815f15fe) (w 0xe7657d88cc8627 0x1c098813902d2 0xfc49c83a5001e 0x4ac097839c82d3)))))) (q (q (q (q (q (w 0x24e41d28c4f0f2e 0x374a0b4c169007e 0x5a446082018402 0x2a4276897d0626) (w 0x25f410040a98176 0x5a446040bb89da 0x265a05dc4ed0176 0x215c57d83c915f2)) (q (w 0xb8c099813b1ba6 0x2ec1d2803f1272 0x13fc4d787fc82d3 0x23cc42b8afb0306) (w 0x170c58c858c8403 0x15342a888fb077e 0x118c27f84250866 0x1e5c607807b0872))) (q (q (w 0x2cfc10081310256 0x2a447388f309b2 0xb8c5ef836f0786 0x1dbc38e877f074a) (w 0x11ac48987330e46 0x44405d81691182 0x61a100c03f1272 0x23472981a104fa)) (q (w 0x3fc3fe853d00e6 0x215c3cb81830636 0x80409a8139025e 0x244c1b688110e66) (w 0x23041e1846b17be 0x91408880bb02d2 0xfc49c82e30d4a 0x1b9a054c0a9074a)))) (q (q (q (w 0x8c4171879d0bc2 0x1ec19b40bb8b7a 0x23ec31d80ba82d3 0x2cfc13389cd0e42) (w 0xfc49c83a50786 0xc6e18784548403 0x115219bc647069e 0xb8c1fa88110376)) (q (w 0x8a450f86fd0e72 0x106447d83a5066e 0xd3201fc03f1272 0x191c01f83b90636) (w 0xc4c05482011182 0x2ec390403f8152 0x23ec30785c913e6 0x8c42de8493129a))) (q (q (w 0x23ca054c3a50786 0x1aac3958a471c12 0xfc40e83a512fa 0x8c44a640a98152) (w 0xbf471c833c8177 0x2af432a88af11f6 0x2a449c88d10c8a 0x207410383a50462)) (q (w 0x345c5794201807e 0x23cc42b8645125e 0x804088811b022e 0x2a449c803f103a) (w 0x46e49c89888153 0x2bf2100c48d0be1 0x81e32380df1402 0x52e479803f0295))))) (q (q (q (q (w 0x33e2189c5bd0c01 0x13f442b814715aa 0xd42d988fb10ca 0x239c49b86590236) (w 0xe94122864b110a 0x2304323803f103a 0x9e45aa431b8152 0x17e213cc509106e)) (q (w 0x166421c857b0bc2 0x342c217845b0b36 0xcde2e483a51a2e 0xe761e484ad1ad9) (w 0xcdc3cb842f152d 0x24bc6ab8d171a16 0xe7442b81470abe 0xfc40e8439088e))) (q (q (w 0xe942de82e30c8e 0x22142e488510c76 0x116a19bc0a91182 0x2b0c68b8d0b085e) (w 0x22142e48851066e 0xcde05488c10c8e 0x8a40a3855f1385 0x23ec27e825910ae)) (q (w 0x207447385bd066e 0x22bc05488c1007e 0x52c1d282e30636 0x9e4088828c84b3) (w 0x46c5a2861f0c42 0x91412c88d11272 0x2304323803f103a 0x9660a583a50152)))) (q (q (q (w 0x11740138a1315f9 0x81a13cc0df0862 0x2f24284861f1576 0x230412c8647007e) (w 0x13f442b42078152 0x142c34581470236 0x172468588fb0aba 0x345c1038c0f04f2)) (q (w 0xfc40e88e71586 0x96405488c10c8e 0x2bf2103c3a50b7a 0x52a13cc259007e) (w 0x31ac63d414b840e 0x191c3258937060e 0x1e445bd834a840f 0x23ec0a6893d07c2))) (q (q (w 0x7f400482e30636 0x46c5008c6b159a 0xc1c5098a55040e 0x10e413c8937168e) (w 0x96406f85bd0296 0xfc05488c10c8e 0x221432583a5048a 0x2a60c089f8807f)) (q (w 0x46e0bb853d0a4d 0x24120a5c30f1541 0x1e5a0a6c03f0a1e 0x1b3a103c10301f6) (w 0xab44ba425980f6 0xc1c4eb4279941e 0x53469688f2851b 0x5945c58258855b))))))) (q (q (q (q (q (q (w 0xab4103814d11e6 0x96601f8904840f 0xc0a156c44508c1 0xaf417b431b9aee) (w 0x1a8c3ab840b0f62 0x275219bc9710746 0x16cc19b88f307a2 0x24ac02b88b708c2)) (q (w 0x231c260816312f6 0x3ec08187a100de 0xe7617388e0866f 0xdcc1de8c930bb5) (w 0xefe20e88ae874b 0x2be46b7805701dd 0x365c371405782c6 0x8b42d44445890a))) (q (q (w 0x22944b181bc88ab 0x227c44382e3123e 0x1c220dec64b0d0a 0x120c39e40e381c6) (w 0x2b0c41a8bc30a96 0x187c45384750872 0x217c428898118d6 0x19143258685113e)) (q (w 0x22940de85cf09da 0x3342b84459923e 0x1eac4218d1b155a 0x7dc3e884e10a0e) (w 0x110c4538433085e 0x11842318d5f088e 0x17943f584d50106 0x1f743eb873b0f1a)))) (q (q (q (w 0x173c22c889d1a96 0x22943228661037a 0x13b402c8809123e 0x1663258685113e) (w 0x6f6219807d08c5 0x11ea22cc43908e9 0xb661c182d91812 0x11ee02c87071159)) (q (w 0x1a6c21c854b19ed 0x34741e4892514be 0x22b42dd8a5b08f6 0x3304456448580b2) (w 0xee4069448d80b2 0x157c43d843914be 0x192402c88ad0b76 0x296c24687b3137e))) (q (q (w 0x1c1c242884300b2 0x2962242c059115a 0x2c1c300448d9ab2 0xf341e98c010dc6) (w 0x34c421854f0aaa 0x19844ad8dab0772 0x22445788a11152 0x22b42dd8485113e)) (q (w 0x1ed448a864900b2 0x1e7c3d98925137e 0x193452d854b0f76 0x254c02c88ad0b76) (w 0x22bc32687b3124a 0x16ec242889f0112 0xcfa242c059115a 0x8c42df8bc71806))))) (q (q (q (q (w 0x12b63de8a3d0786 0x210c52d887b08f5 0x22742dd89d507a2 0xefc02c88ad090a) (w 0x2c6c3288886877f 0x202442189bf026a 0x14541e887b314b6 0x107445789d50c9a)) (q (w 0xefc21c8485113a 0x16602c88ad0b76 0xefe25d848113f1 0x58c65f804f093d) (w 0x152c260833708ee 0x1e841f586950c0e 0xb3433080fb0206 0x1eec3cf87b3124a))) (q (q (w 0xdb452143378c9a 0x14d43da89150cf6 0x20c419b864d0cc2 0xcde2dd893f0202) (w 0x133405184770181 0xaf45f9809b05ee 0x102c3d885410a76 0x1a8c3ab824b12e2)) (q (w 0xcdc10386410746 0x40c3d0810110e6 0x1bfc15a40a381f6 0xd9a125c22b147a) (w 0x16215ac0f50716 0x12ac2d342f7949a 0x14ec2a08bf2866f 0xe8e1d18058883b)))) (q (q (q (w 0x207223bc48b0d61 0x4c4401447b8a2a 0x158459741318356 0x2f425f44818ab6) (w 0x133416080c4817b 0x2f602680bc8583 0x12402a82cb0189 0x24c24042cb8ef2)) (q (w 0xbcc1658b2e890b 0x5d40eb817702e6 0x1214046809303aa 0xb2e43b80911276) (w 0x1de4337831106d5 0x284597828b072a 0x24ec16580a7014a 0x234049809110ee))) (q (q (w 0xc440cf836a8597 0xa2c3bc866f02f6 0x29c05280a1165e 0x234049809110ee) (w 0x124160417b890a 0x5cc1458b2f0ef2 0x7540ba81d702ee 0x24c048887702f6)) (q (w 0x3120bac485011a 0xb2415e80bd099a 0x2f643b83e10516 0x5ee40a851111d5) (w 0x28640cfc131028a 0x21dc1f080bd0506 0x5dc0cf81d0817b 0x23404980bd165e)))))) (q (q (q (q (q (w 0x2440ba82cb090a 0x4c409f817a817b 0x2f43bc817303a2 0x149a05ec485011a) (w 0xd941b080dd033a 0x2cbc145877909c6 0x29c05280a1038e 0x12140ba80bd0392)) (q (w 0x21dc0488093011a 0x3761ef8394817b 0x29fc06080770ef1 0x29c05e84cd0186) (w 0x150c240853d165e 0x2f426686f910ee 0x2f629e8543165e 0x35a2098caeb0d29))) (q (q (w 0x31ba0bac6a91042 0x4ac077419d80de 0x23ca0e3c19d033f 0x1c6433b42c1829a) (w 0x23d44ee8cf08593 0xc460ef81568597 0x22421b0c54b0d39 0x340407743658a22)) (q (w 0x46e2ad811a86d7 0xe56682871f1219 0xad41c5853513c1 0x3ba240c66107bf) (w 0x313c5c584859a5a 0x2bfc66f80ee8963 0x12fe09d8d2d0ca2 0x138e0a4814101dd)))) (q (q (q (w 0x12da276c23b0ed1 0x180c4f745018b9a 0x15d628a87fe8acf 0x14542c6c50f1025) (w 0x15dc28f85788bab 0x15de28788308a3f 0x176e02580490691 0x1b8a301cda10dc5)) (q (w 0x2072336c3cd07a6 0x143c475466f840e 0xf601e84408d0b 0xf56366873107a9) (w 0x7e18f80e1003d 0x1c0a070c661145d 0x183c697469d8d3e 0x231a355ca2f0e6a))) (q (q (w 0x283429c46b18a22 0x134c2bc46bd85ca 0x1a3e2a2868e8d9f 0x16236bc6610591) (w 0x1f1c0dd46e79516 0x15c237ccaf90ef6 0x1c1e2af814715ca 0x20c233fcb6d0cfd)) (q (w 0x326c479471f8156 0x1304607472b918e 0x1e1c29a867e8e63 0x14840d0467f8716) (w 0x150c29e800c8a43 0x147c70885788eaf 0x1dfc48a87608a3f 0x67c0af47618bc6))))) (q (q (q (q (w 0x180e5428602833f 0x1aca06dc3c101b5 0x1044a346b38786 0x1dbe17e833b0672) (w 0x231a3bccabf0e59 0x1db402c47878156 0xa1617e82848edb 0x17123c8cb6f00b1)) (q (w 0x34009801703ee 0x4d42b2400d8a82 0x2e1c63b81f68acb 0x7de02c8b8b0202) (w 0x11c660384d108e1 0x107e3ab80cd083d 0x1d5e26784c9173d 0x226a3cbc3851651))) (q (q (w 0x1e5c463479d9afe 0x222a3cbc6611062 0xe14418479d8f3a 0xa7c04d47ab918e) (w 0x18ca04dc0c50182 0x33429e829f8026 0x5c14f40cd8a86 0xa7e2698570802f)) (q (w 0x18543068d0f0675 0x1f2c04f46338786 0x27c1bc872c8f63 0xdf44b243798cc2) (w 0x1fae1b78a2a8fa3 0x5a33fc7190cfd 0x130435e47fd899e 0x1ace1bf86b28d7b)))) (q (q (q (w 0x19841bf866b1221 0x27741b3466b8786 0x3ac1c588038cf2 0x12cc37483789013) (w 0x2c7a410c6610b6a 0x1a5441ac7d5122a 0x16441483b30cc2 0xece43c8ba70de6)) (q (w 0x22c445c83851771 0x21461c58b1e9087 0x210c3238a8b00b2 0x1f0a421c5cf0cc2) (w 0x21e4421885f9776 0x210e2a5803f0766 0x254c43bc9271771 0x191c5458aad110b))) (q (q (w 0x210c414882b1066 0x21e42e7854b0766 0x32c02c43b3807e 0x254c1c588349087) (w 0x21e402c88431056 0xde241ac03f0cc2 0x321c48a878d1852 0x178c3ea87d70dd2)) (q (w 0x23244a985b50afa 0xccc00188cb1056 0x29446bc43798cc2 0x2146278cdd0ca2) (w 0x210e2108ba70b9e 0x20543ff88211025 0x20861998003102e 0x245441085110f2d))))))))) (q (q (q (q (q (q (q (q (w 0x25843eb878d0faa 0x15ac1bc88430cc2 0x20d44a58ba70842 0xecc01f88790a96) (w 0x213c2af88ea86f3 0x1bcc01a88b68767 0x20bc5dc85110766 0x1f743ea873b122a)) (q (w 0x19842a58695007e 0xacc11c43b3807e 0x15c66e4797808a 0x221440a4821810a) (w 0x15ac410880b0de6 0x152c2e783b31296 0x202a1d9c379007e 0x370c02c48359302))) (q (q (w 0x118421c8b309087 0x2e9c03889810ad6 0xfac31e85cf1296 0x242431e898b01de) (w 0xdfc02c837906da 0x2a321d9c03f0766 0x36844348b2b0f2e 0x1642f185b5150a)) (q (w 0x2a2c46489150f1a 0x191c37987d50fae 0x232c458866112a6 0x9141d985cf10f2) (w 0x11121d9c03f0a96 0x321c5058da110a6 0xc2f188690dd2 0x1f5c3c6877f0666)))) (q (q (q (w 0x198454287d90f3e 0x11164a987d5122a 0x21402b856b08c1 0x21e42e7880d1296) (w 0x118c038844a8f2f 0x1d5c00b842f08b6 0x211c2af85610ab6 0xde446487971a0a)) (q (w 0x1f7451e85cf0766 0x152c01f887912a6 0x11162da84448f2f 0xecc01f854b0f2e) (w 0x366a3cbc8791196 0x2214648836d03fa 0x2e9c32c88c90bc6 0x1dfc3cb80590c7a))) (q (q (w 0xfc2a589530faa 0x360a3cbc8790b9e 0x178c10a8c91180a 0x254c3ea877f0786) (w 0x5ec2e7854b042b 0x1644218ba70842 0xc7c277867c82f7 0x13be4cf89151306)) (q (w 0x1c4470788531279 0x1c462da85e30cfa 0xfc3cb80cb02f5 0x5ee4a083b306f2) (w 0x18043a4828f1b59 0x1e7c234895b1922 0x1f2c61489250f02 0x1cb449887c30f92))))) (q (q (q (q (w 0x16d42f187890afa 0x1d1447b43798cc2 0x19721d9c4ab08d2 0x109448747498956) (w 0x21466e845f0982 0x153461e88ee88bf 0x8a42be821509ee 0x16d425986e91656)) (q (w 0x1e7c3ea877f0f12 0x204c3308d4b0fb2 0x1645d38421102a 0x1e5e01485cf0196) (w 0x8a43e189c10ed1 0x20541bf8adf013e 0x202c31e863b00b2 0xfc3308797106a))) (q (q (w 0x117a3cbc5cf1b1a 0x178c2da84750872 0x2be470a445f8afa 0x296447589291066) (w 0x25fc3c2861f109e 0x20d604285cf1172 0xf242a980ed0fd9 0xfe4410884509aa)) (q (w 0x2a243288d6f021a 0xd445b80850b9e 0x117c41a86f3096e 0xfc2e7831506fe) (w 0x2e9c22f883481db 0xfc2e780ed00b2 0x117c202883281db 0x210c3ea8ba7122a)))) (q (q (q (w 0x3b40658d4b00b2 0xfc33085cf02f6 0x3b62e78d8d0f2e 0x14044648d5f10e1) (w 0x26fc5448d6f021a 0x14d41c5867b0f86 0x19844a080851056 0x173c32d893910f2)) (q (w 0x16841a04405862a 0x1c9c51e879f0c0e 0x1f743ea87d9059a 0x2b8c1e8827109b2) (w 0x211c2ca88c705fa 0x3bc08880351162 0x21c426087c7038e 0x2a2457c86511ade))) (q (q (w 0x21420280571042 0x196c49c88790cc2 0x39b446344058b9e 0x2e9c210845f9192) (w 0x21e4465840500b2 0x3b643c80ed101a 0x178c48a883d09dd 0x282c3f285fe880b)) (q (w 0x1f243c084750b6a 0x1e6c33085e3013e 0x13be2e784b786fe 0xdfc27789151771) (w 0xf2424d882e89df 0x60404a80168937 0x27ac41985290236 0x16861bf891514f2)))))) (q (q (q (q (q (w 0x112c24c80bd1675 0x118c2308571028e 0x1354041834d17f6 0x7e434b87f70772) (w 0x213c2d087350faa 0x13bc06588b90936 0x186c30f86210c76 0xdfc33085cf0c32)) (q (w 0x32c45c40bd807e 0x138409f85068933 0x144445b864509df 0x6f4230805301de) (w 0x173c26a808305d6 0x7405b405390f2 0x1bc425484af041e 0x254c192866308da))) (q (q (w 0x2454364870b0e0a 0xef41e38925133e 0x1cd439c85eb0bd2 0x7e407088db0e66) (w 0x14c3f681e905ce 0x32c24d88bb108a 0xc1bf80f1048a 0x245425b401d8932)) (q (w 0x173c0bd801d013e 0x26041bf866101da 0x3b40bd803f017a 0x1f446f7871e803b) (w 0x194c32289790786 0x7431c869f1302 0x7607685cf02f6 0x18e434f8caf0f0d)))) (q (q (q (w 0x2545828c3880a7 0x27e68087c10302 0x248441588470222 0x1f5451e8a791a0a) (w 0x9c205ec95b0fba 0x7540578a87057e 0x178c46440af960a 0x4244158d411012)) (q (w 0x114c09f80ef015e 0x133c3ab8ac3125e 0xc540a88571012a 0x24ca057c7c11a02) (w 0x6f629a838b13c2 0x7c668283d103e1 0x142c107c1111241 0x2f43ee80cd147a))) (q (q (w 0xbf40de882b12b6 0x303c07740bd8cc2 0x3343e2844309c2 0x2f41dc80af0ada) (w 0x20ac32286531a02 0x211c33082fd037a 0xfc4c088b103e2 0x1ac443c85cf00a6)) (q (w 0xc5c5d540af90f2 0x10146488a0b0e5a 0x24f43c5877f122a 0x1444463868b0872) (w 0x23242be85e30b6a 0xfc33080af0c76 0x742e7887900a6 0x117a00ec0ed02f6))))) (q (q (q (q (w 0x1e241d940539196 0x15f41bc84750b6a 0x22dc47588ed042a 0xc01f80530a22) (w 0x2e9c21089811282 0x173c00e80590c7a 0x276a00ec0ed10f2 0x7946c740538786)) (q (w 0x5c5ba82ac815f 0x13541ce87e8817b 0x8563228ac282f7 0xd341a783e30481) (w 0xab66408775061e 0x359a110c2a10441 0x15e42b984cf0ab2 0xe8402c42bf8fce))) (q (q (w 0xe86288880685d7 0x25141d9cc251125 0x15cc656889b0843 0xeca229c6a5186a) (w 0x1f5429489150e5a 0x226c26789530af2 0x157c2ad8ab31ace 0x1a9461a84530a96)) (q (w 0x7ae23981ea8767 0xfbc2218cf508b9 0x77c0ab805b0992 0x1b842ae87e909ae) (w 0x197c1b08b3483bf 0x77c6b385410d1a 0x1b643ee891106da 0x28f44cf894f0f1e)))) (q (q (q (w 0x16cc38e87210e46 0x344408b836901e2 0x1a7440383d11672 0x2acc11288890c8a) (w 0x1a9444d86390112 0x10820efc3b31082 0x2eca0efc1df0d4a 0x249c39643618b6a)) (q (w 0x10ac10589de86d3 0x8d411b80e28417 0xece287889081c7 0x77c1f7c5151131) (w 0x110c2b24421900e 0x114e06988408887 0x117e0ef85bb1131 0x12de2f38c0d0b11))) (q (q (w 0x1ecc51e892510c1 0xae22b2c3c30f7a 0x19cc44588250f3a 0x179e53488408b43) (w 0x1dd2310ccc11131 0x16407d81031a5a 0x198428783df1122 0x2fba32fc1df1132)) (q (w 0x4e422f844717ca 0x3fc3ba850f1122 0x226432f882501f2 0x34b4085465f83be) (w 0x201a085c00f000e 0x42c63e86638a2a 0x143c1ef8891104a 0x222a085c3150cc2))))))) (q (q (q (q (q (q (w 0x42c44c81df0196 0x20940ee85a08217 0x198c44c45a19116 0x10da32fc1df0cbe) (w 0x118422e80930b92 0x2dd4166806b018e 0x111c10a8c11068e 0x145444c85111122)) (q (w 0x14c02c8c83020a 0x16841e8811703c2 0x162029c65f1116 0x14c40381010216) (w 0x162029c65f0b42 0x2d9c02c41018202 0xc2e18580588217 0x7560ea824d017d))) (q (q (w 0x112221bc37f13c9 0x314c1a4444783c6 0x7a0a5c1330296 0x2b7c44885eb0eb2) (w 0x8a4689837f145e 0xd2402c82fb0c6a 0xe40a18b53069a 0xee43308895111a)) (q (w 0x16200fc6471822 0x3841b680398f5e 0x31ac44985e30fb6 0x201c323801f055a) (w 0x210460883b90296 0x2efc303401f888e 0x52e1d5805881c3 0x162109c21300b1)))) (q (q (q (w 0xcb402c42ad8652 0x87610e80588653 0x162196c35100b1 0xe7c02c432b8656) (w 0xcbe197805886a3 0x162193c32700b1 0x41402c439f9212 0x43618a810c820b)) (q (w 0x16207ec0fd00b1 0x40c02c40fb81f6 0xeae31e80588207 0x162224c64100b1) (w 0x85c02c45a18c86 0xc1e1838058842f 0x162184c30900b1 0x88c02c42198432))) (q (q (w 0xed618a83b48447 0x1621d7c3af00b1 0x24dc02c43ad875a 0x19064d280588c7b) (w 0x162321ca3b00b1 0x1ae402c465f96ca 0x1a3651180588d17 0x1621ccc39900b1)) (q (w 0x2c3402c46b1968e 0x1b8652a80588d73 0x1621cdc39b00b1 0x2b3c02c46f19402) (w 0x1e5e59380588eaf 0x1623d7cae100b1 0x2c3c02c47c79646 0x187630e80588fa3))))) (q (q (q (q (w 0x1623f2cb9300b1 0x2d7c02c48099712 0x20d643780589043 0x16241ecb9100b1) (w 0x313c02c484396a6 0x2186432805890a7 0x16225ec4bd00b1 0x323c02c48659996)) (q (w 0x1496292805890df 0x162087c10f00b1 0x2e1c02c48719716 0x227618a8b7e910f) (w 0x162084c3150211 0x357402c489f9b36 0x206640c80589143 0x162452caf100b1))) (q (q (w 0xc5451b43938726 0x22a66da8058914f 0x162168c2d100b1 0x354c02c42a38546) (w 0x22be6d98058915b 0x162466cc5100b1 0x2c0c02c48e192de 0x23be4c5805891cf)) (q (w 0x16224ec49d00b1 0x219c02c44a18942 0x237646e805890cf 0x16247bcde700b1) (w 0xf1402c49019c6a 0x47e08f8058878b 0x1620dfc1bf00b1 0x2af402c46818d02)))) (q (q (q (w 0x243663d80589213 0xf5a48fca4900b1 0x10d402c43d7862a 0xc5618a85d6886b) (w 0x1622ebcaa300b1 0xa3402c492795ba 0x81e1038058851b 0x162498caa500b1)) (q (w 0x28c02c44b18962 0x19be33780588147 0x162211c42300b1 0x1bc21140599616) (w 0xffa49ac15f02c6 0x27521ffc5c705ca 0x2a2416088910b8e 0x21cc05183d1119a))) (q (q (w 0x214c22b88b71256 0x28e28a8813126a 0x15541e981db0fe9 0xcc34a895b137a) (w 0x1e1422b884d0896 0x26c45848a890ca2 0x1f244bd86e5124a 0x19ec45b87cf0f86)) (q (w 0x14d41c580f507be 0x76e33088d311da 0x25ec22b81bb0f41 0x1bc3d043df95f2) (w 0x2be40af816301f2 0x7ee2e381fa8897 0x4441ef88b70146 0x204c57c844b1256)))))) (q (q (q (q (q (w 0x2a243c2c8910a2a 0x204c57c87a101f2 0x34f413748cd8a2a 0x274c48981fd0f66) (w 0x4043c283d11242 0x31dc2ca804901be 0x112c088892b119a 0x204c57c83df116e)) (q (w 0x227463b43df8a2a 0x22440fd88b68897 0x1ec08884571256 0x7ee0b2815f1512) (w 0x1b0c47986a31629 0x264c3de838b147a 0xe5c28047858c9a 0x171c2e0889111d6))) (q (q (w 0x21cc1998b2d0f0a 0x311c2b843978222 0x11e4264854908ba 0x22416081db08de) (w 0x1e840198397116e 0x15dc07a8159019e 0x28c0fd83df0896 0x1822019c5151026)) (q (w 0x2244bc899306ea 0x1bfc53c825511e6 0x80c0ff87bd0f6a 0xffc17280c90c9a) (w 0x16c3fa87a10b8e 0x58c4f68aff1122 0x3d422580330ca2 0x204c46988ed0146)))) (q (q (q (w 0xce1ef85770a2a 0x180a051c57d08d1 0x178c6ad8d971622 0x24943da89150cc2) (w 0x5663dd879f0f66 0x76e2aa854f0cd9 0x1e7c3d989250829 0x7fc19241fb8f76)) (q (w 0x50c09e87a0872f 0xffe61288ea87bf 0x38b41ff44158822 0xc3453188791122) (w 0xc36439841511e6 0x280a20ac61902a2 0x368a237c23505ae 0x18046ce8355177e))) (q (q (w 0x1ed448a85671ab6 0x254c4ea87bb0f3e 0x19346d587b3124a 0x16543d044798cc2) (w 0x165413182408a03 0x23aa131c163069e 0x1a944c4863b0822 0x23cc01988f10c13)) (q (w 0x13d449e46518112 0x257433b466d910a 0x21e6055884c8f0b 0x1ff245ac8b51705) (w 0x109c3b047fd8992 0x24546cb8e0f0dc6 0x1aac0fc47618bc6 0x1aae1bf81e905ce))))) (q (q (q (q (w 0x183c18f89dd0e21 0x1e6c3c5831d0412 0x1c461bf85b5080a 0x1bd40ab8b4b0b59) (w 0x1a4c0b087050086 0x200c61687cf0d86 0x178c1fe82d70e22 0xc74104857d01e2)) (q (w 0x10143c586d30e6a 0xdaa021c37f0b6a 0xb1406241619012 0x15e21b5c3990576) (w 0x1f9c6ef8af71bfe 0xf24173890a8b5b 0xe24104831c8deb 0x1c462f18478863b))) (q (q (w 0x87e058821f0f51 0x233632686bb0f69 0x242e29d854113f1 0x26fc19c86130e5d) (w 0xce63de87b3147a 0xb020a6c0ab0299 0x356423d472f92b2 0x230432481470e5e)) (q (w 0x1e4a23dc2c110ae 0x5340198089044a 0x19240f6472f88f6 0x211c45887870abe) (w 0xf4c1e7847b0e5e 0x233a0f6c3b9078e 0x8c419c447b8a2a 0x1cbe2bb88388673)))) (q (q (q (w 0x6a23c3c8d502bd 0x48c19e45218a42 0x7fc45e4123845e 0x11ac1ab827683ff) (w 0xf0c39d8a3d07ee 0xd5e1e18492845f 0x23ca249c69f0e55 0xc7c1b6838b1b9a)) (q (w 0x8c419e871d133e 0x386432b88910c46 0xcf617e88730c76 0x23ac71680ed1121) (w 0x194445b86a5067a 0x3fc211883102a2 0x5940888b2d01be 0x1c463865115fe))) (q (q (w 0x195e0a880ec867b 0xdfc418868f11e5 0x2132347c36d06fa 0x31546b988f30dbe) (w 0xdf41718951116e 0x1caa36fc83101be 0x108a395c8b718aa 0x22440b280ff0dbe)) (q (w 0x1ec003833d0cae 0x178434786a8867b 0x2244249872b04be 0x54407683eb11d6) (w 0xd5c448425f91e2 0x34da249c8eb0cae 0x23cc1a785b30f12 0x115c32383070dce)))))))) (q (q (q (q (q (q (w 0x97c24988b718aa 0x97e47588f1067a 0x23ca249c87712b5 0x1a9447584a10822) (w 0x3b40ba88908caf 0x22dc35288eb0cae 0x54412f88c70ca2 0x23c46a1817591e2)) (q (w 0x183c3a9817084bf 0x1aa61e1894d0caf 0x1c844a6878f02e1 0x1cae1e18a270dbf) (w 0x1d4e11883c31299 0xdfc3d581011149 0xc3c2804793918e 0x236c1dc834d0692))) (q (q (w 0x22dc22b86470f26 0x19842de82e30ea6 0x231c612869f11e6 0x18ec19e889104be) (w 0x1a2a12fc8f102ea 0x23cc065810f0a1a 0x22dc463869f0c4a 0x1bcc65c865b0cb2)) (q (w 0x5d431d825f0b96 0x228422b417591e2 0xcf663b892684bf 0xeac0b285c91069) (w 0x14063b686290cb6 0x18a611886df04cd 0x20c40ee82e30fe5 0xc1c19581010b7e)))) (q (q (q (w 0x1a2e1b681750b42 0x1cda3b6c30b0655 0x5d41fd86658cca 0x21ce08081648f27) (w 0x7743fa88310102 0xf0445b487783c6 0x1a2e43b868b0f26 0x6fc08087ab11e5)) (q (w 0xdb4432810f0a1a 0x2244171868a837f 0x108a0dfc3eb037e 0x1a2e0df884d033a) (w 0xc2c4958ca10f41 0x1a2c193832b0446 0x6fe0df836d0b42 0x1434081892b02c5))) (q (q (w 0x325a345c1ab021e 0x16cc1ec864d0222 0x9a413987f50452 0x14340ba82cd05ce) (w 0xbec29288b7021e 0x8642d0868b0652 0xfac39d8a4087b3 0x19342d989008f27)) (q (w 0x5d449587930f7a 0x149430e81ab037e 0x58c1ec82190d16 0x20c21ecc10f0a1a) (w 0x56e0ee815b0202 0x6fc0ba85bb0fa5 0x14341ec884d02b6 0x16cc529461d821e))))) (q (q (q (q (w 0x56c30e82cd04e6 0x143410c81bf02ea 0x56e1ec884d021e 0x53e2118525029d) (w 0xb342d983c11369 0x4dc134826f116e 0x21340ad814f00aa 0x864087850d07b2)) (q (w 0x5d202ac1bf02ea 0x24ac1e08d950cca 0x214c3d0410f800e 0x15444888b7021e) (w 0x108c194830b037e 0x6fc2d088b7021e 0xfda087c0551122 0x88c49583c110ee))) (q (q (w 0x97c45b81bf021e 0x15444881750cca 0xcc0ba4055926a 0x15602a88c7021f) (w 0x17ea0a7c033118d 0xdfc45a415b892e 0x8cc1168e32837f 0x1e2c3e785af0d86)) (q (w 0xe2c33086bb0cf6 0x9246c5832084bf 0x1d643e78a848493 0x2fe21ecc6610d86) (w 0xd921fbcb5b0792 0x7e442087e90f82 0x254c3ee873b0936 0x404622834686cb)))) (q (q (q (w 0x106444480cb1b12 0x14d44128365100e 0x254c3ea891513d6 0xcf6080833c86cb) (w 0xdb41bf88e118d5 0x222c660889906ca 0x108e4a987d71362 0x1ac65f855b0179)) (q (w 0x14c3f4884108e2 0x1b9a029c85b0bca 0x14c44480bd8c8e 0x108c07e85d70b92) (w 0xcf440387dd0e76 0xd941b6879d06fe 0x222c66088990ce6 0x14e4a987d71362))) (q (q (w 0x26c402981df0c41 0x198a029c9530fae 0xd960ef8899044a 0xa5418344239122) (w 0xf0c0228a5d0472 0x210430783b90b26 0x1a6c0988229056e 0x1e7c5eb8e250d2a)) (q (w 0x1b0c4df8925030a 0x33043de87b30f76 0x8e214ac8950b76 0xdbc13a4045808a) (w 0x180414b83f48473 0x1a7c32a42b785be 0xd444c436f8c8a 0x108c445829507eb)))))) (q (q (q (q (q (w 0x14c0a6889b1122 0xd961b2889a80a7 0xa3c50744718cc2 0x125e43d8840851f) (w 0x164a286c0f10edd 0x26fc52f83b901a6 0x256c64f889a8c3b 0x164a331c799124a)) (q (w 0x198c1dc83c908a6 0x222c3228799137e 0x2f640b8445383be 0x1ecc49289bf01c2) (w 0x2402070c7bb0f3e 0x201c3ba891108a2 0x4d409f88890a06 0x46c61d81d30c46))) (q (q (w 0x29a46b38b0509be 0x15ec680888b0302 0x36042d3884105ce 0x1fa425284ab0aaa) (w 0x1296029854b197e 0x129432e88a313f5 0x11e44ad85eb0cea 0x14c428c8535104a)) (q (w 0x13cc029888d112a 0x24944df87bd0d86 0x19343dd879f0f66 0x192406944a58cc2) (w 0xf3c420888901a7 0x181a1e9c3b907a6 0x29a426086639442 0x19343dd879f1116)))) (q (q (q (w 0x164a332c8410772 0x2104332859381a6 0x19343d989bf0a96 0x155423646658772) (w 0x1c2c332868b8a9e 0x36ac4ad835507a6 0x26fc2a5888d112a 0xa5c1b687b3124a)) (q (w 0x245451286610cf6 0x155a14bc64d0f6a 0xa5a1e9c4670eee 0x187214bc053094a) (w 0x188c31685030872 0x308c0b844678d22 0x1b3434b8a5f0e8e 0x37dc2c783ed0952))) (q (q (w 0x119c2f08e670bfe 0x13cc2a588951aee 0x1e7c3d98925137e 0x119e1b6864d0f76) (w 0x1b34305874708d1 0x5c2234cbeb0d2e 0x222a159cbbf0566 0x18fc029846706ca)) (q (w 0xd9642082971136 0xf4e36683d30be1 0x20f42468693100d 0x1ef436183711112) (w 0x29a2233c7b3124a 0xf4c2ff848d8982 0x1e7c2a5888b08ce 0x11a41dc88410f76))))) (q (w 0x19343d989bf124a 0xee42c9889509e6 0x13cc2a5889508d2 0x19343d98925137e) (w 0x3d39082 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,421964425521710937570674693505602948218884),(6,1139532216391024705),(9,119860593524871),(10,163),(11,14631420108),(12,702641815212294172),(14,2039977),(15,5050773128143140787336698118012945),(20,548888),(22,75262384554053699334561942),(23,139104865665144),(24,1135044011737710632),(25,117660697174102),(26,16711983319),(28,1121499673590276148),(29,93091826302137192954470420),(30,1468220762757849097),(31,16913473660),(33,2535563674272599511861916869066777),(34,262464748901864310168371920935),(41,1031445272221958184),(42,1031441972680376372),(43,109411944308872),(44,6198822165229733314600),(50,9150301217023262228600),(68,16980123831),(74,14765645983),(76,423374102792126511),(77,62871669594184056575164548),(78,28412155116929533650141204),(79,8191345278853234008214),(81,13209336987435945082958),(84,8191336271656663662749),(85,2072663),(86,7600914342913118437519),(87,702640711069343769),(88,12886237208),(93,549496333305045033),(94,136904768413748),(101,68723839262773),(102,14832746653),(105,108207052178256423948640360),(106,846763051743076492),(107,36573843258872979710517265),(108,1657381842846228521),(109,19647258425752038678978582),(110,7121303503895436451997),(112,207264921813039),(113,262463237744594294381683613717),(115,1842030526073356337),(118,16711491608),(119,9798992004),(125,84122639949876),(126,86321663205428),(128,86321931657268),(129,84122639835188),(130,86321663090740),(131,824244503850426503),(132,85772108734517),(133,1121500773102043188),(134,702643465285042229),(135,117660697436246),(138,1396149973036507155),(141,1126020317460029597),(143,76471310283577087125323800),(144,14647106643980540108804),(145,11437229051169969790983),(147,68627683091842998856785644447011741714),(148,1396151622304178217),(152,1720571877216993350),(165,103915459944500),(166,1015895),(167,117655865049152),(172,933444572464217857953758724149),(173,138554371612844),(176,968361341596237876),(180,86321931665541),(181,1032478867289171909012273487901),(184,196820836614182),(186,117658012811350),(189,96721777064866605806452765),(190,66195809909387146512580765),(191,986375739636080784),(192,14899847325),(193,11806208975237504294929),(194,227056131227686),(197,708130115659372115451963482134),(198,1153043565163176081),(199,932341890560434312),(204,1335320),(206,10671562887),(207,716156463324643460),(209,140754199715985),(214,1787965339506745350),(216,1720571877216731174),(221,86321931665555),(222,4612235486722340921369),(223,37782326356629839856009236),(224,48060594305461619596001413),(226,1396198901975277621),(227,87421443301508),(229,3984951612623907266580),(233,8191322748762079879322),(234,4503162922312883160502189606142088),(237,32040039443471537736613919),(239,136902151045160),(245,9445872510600736375003),(246,68177841610799),(247,135252212474006),(248,562980193548099609),(249,24093081694),(250,113945870729691062910599197),(251,7932807100958975205428),(252,1441187618913198097),(253,1697925785975382064),(255,89464532510094128935411720),(256,37480722248659472879042604),(259,138548733771828),(261,31435797993665151767838725),(262,10773132750418941878276),(263,1396198901773951029),(264,6004316231099598000573751083728900),(265,95119098552372),(266,136903896260806),(267,92919806599220),(268,125905424130100),(270,95118292983860),(271,64986847011609844342243352),(272,8560320682279919001733),(273,125905155432500),(274,139102650900633),(275,1026915284316102788),(279,71946980553112359830469520481849671702),(284,1387144423317872660),(286,932349587141869713),(288,95668787273862),(289,100067437764742),(292,51177427936561353260139747865660563460),(293,130870057143776410199203876),(294,105016045478050),(295,16913375373),(300,16912449656),(302,118209782161543),(303,20771337627076633639238594410106298388),(304,563005482449936425),(305,74357534913294642917351574),(306,247610979993484076435887955972),(307,1396149973036736553),(314,1387141674538803220),(315,307041168527758110209454997532),(316,6247244621162348395399592877989894),(317,262470492332633250670230126598),(319,1612345847780466735),(320,67103315804720627518144646),(322,130868618329269356340879401),(324,63475357754257671850197139),(325,102266259734690),(326,968374536339898420),(327,11363464595622852960301),(330,7932856622959267684392),(331,567043036845639595668510933032),(332,1441255788969713689),(335,122060556312721),(337,604172774658065048909860995124),(338,127556503347336),(341,67132261031769992436841700808414363654),(342,1098981675118133300),(344,923324795566891141),(345,1720571877216624687),(346,1387177408398270493),(347,13578244847309955776557),(348,4611978785392207069213),(351,1153042465315684392),(352,16913186940),(355,68726255501353),(356,2535603290470878943056944557228052),(357,37783433282871452972195881),(360,7121226928957875716148),(362,1441187618040832017),(364,37783433323410446352719904),(365,9445872496305608261656),(373,106115556941876),(376,6383334645262242160775),(377,869296994543485073),(379,869298643609600052),(380,7932969247040450379935),(385,7261365112831313771562652989243436),(387,12282388532),(388,12550823988),(389,12013690932),(390,5192913426426762820141620176281653),(392,84625951183758698876117000),(393,202317387661353),(394,1878101107352944693),(397,63477898163842564244928349781845458988),(398,68726255165485),(403,103365100077108),(404,1098976176620339252),(405,1098981675118002228),(406,1107989974219931700),(407,9002857882567748780084),(408,11437274089915827871769),(411,1612345847780728911),(412,13909313444425316622377),(414,1031427679298199604),(419,92368640942129),(420,104465886920854),(424,106115557072948),(427,55529699729449),(428,130870721258093759498174490),(430,7674561686727914750087),(431,4612077867331848757265),(432,195721459179588),(434,4645216557839479549692694319398942),(435,1387141674270367764),(436,210564866154588),(437,515040184249637175666559483956),(439,139104932896983),(440,25636069431),(444,4612163455519401099329),(448,76171329691790631067328708),(451,257509664014224383754369138696),(454,1711436584051908637),(455,262462633392378466706752110620),(456,1026918033095172228),(457,8449478073406662443060),(458,4612109387032487518233),(459,11363464594522804396052),(460,851275997957562420),(461,1139514621251829812),(462,1441220604597608465),(463,846769649215381556),(464,92369177993256),(465,139101174472756),(466,563009331411771440),(467,869299743725289634),(468,116011228913830),(469,16712114228),(470,139100905906228),(471,139100905775156),(472,105015575683230),(473,117659019452456),(474,9298023808194401632309),(475,227055459819561),(477,999886538786652223),(479,981902929958592655),(482,9445872513347166208052),(489,164643185230635935551674605401334987743260883420512286),(490,262462633466165444101101944862),(491,14020390255875379257397),(492,765084727121329560131620798517),(495,7896030709700805820502),(496,860288145685758111),(498,711647910324084761),(500,1607818055877165076),(503,136350716461081),(505,1441187618040913952),(506,1031442523443101736),(507,4612077867333123833887),(508,716156463525953590),(511,1153058408166621270),(514,15385147564608570490933),(516,196820702371878),(518,307041169708493860410606764060),(520,140750441390181),(521,14765654111),(522,5192913427333457184816306093203481),(523,2150158273491089234892741214019623),(524,16711983287),(525,24025825347),(526,1139532216122589270),(527,8154388731515140022406),(528,106114147614760),(529,1139516819871809576),(532,1697923587220742185),(534,1459221259950268420),(538,8707894651364148551732),(539,4612100385330925314080),(542,170981038211110),(544,1468220762757849094),(545,118211392823449),(546,4612163455519535063093),(547,562985690770694161),(548,16980549684),(549,85772175728693),(553,913675012816226932395516690472),(554,1612345847780335657),(555,824242854582845526),(556,109409796399169),(559,106114147229736),(563,62644372528668725755455388232029003816),(564,7748766865703437964132135549124652),(565,1396151622304178198),(566,15053020595190753755202),(567,292764215704674336),(568,968380034032033832),(570,68726255304769),(571,1711436586065436741),(572,4612231013363042025538),(573,136352327270425),(574,986377388634980484),(575,995408780232728640),(576,68723168157725),(578,118207768838276),(582,120960708763729),(585,68726255239228),(586,17181688013),(587,7932991756790571270174),(588,8412535021469925122101),(589,562985691576000537),(590,864778549897723956),(591,8154397711225463095432),(592,139104932601908),(598,113949449821387971457638441),(600,14429659188),(601,1612345847981989967),(602,1396146124611723295),(603,13578406976898957328429),(604,9445867990507091902620),(606,1031424931592904756),(607,14429905049),(613,13134568224770388041779),(616,923325345322639495),(619,13208976764344592040019),(625,118209782145156),(630,1103486374592766121),(631,1108007568553533587),(635,1612345847579336787),(636,196825936887846),(637,127557309071495),(638,31435797849556560157859865),(640,9445854454415751282740),(642,122060220711062),(645,14430101654),(646,93694924139367856106356757),(654,126035018123768025208995866),(655,9445669827722018488344),(656,56826376422338053885018252),(657,11806208975238309601309),(658,1031424930988851252),(668,10920940888539705581585),(671,1139531116677685405),(675,1139536613564719249),(689,1121516718168203417),(690,207262304362518),(691,563016481123401788),(698,85772108505116),(699,117658214146076),(703,1868003),(706,13577272068141444628517),(707,13134550210374361784388),(709,227055929843774),(710,117657945710616),(712,1441187618913386543),(714,11208433799),(716,1062977070777794724),(719,51509734935509093791522631834990166022),(720,16443547700),(725,7181353014),(726,1153057858478383224),(728,4612100385331260686367),(731,968374537145360519),(738,1139530566855147724),(745,115461750924706449433526366),(746,14362542201),(747,86321663098932),(749,104465886683271),(750,732925186986868935812146577416),(751,93091014645392451370721300),(754,1441187618577653777),(755,8117535780712571273246),(758,37783433336941040001228877),(760,37480722248663321169739820),(762,9076766462650871070879),(763,69218567184781239748165789),(764,486442640523927593),(765,138554371571884),(769,517249969381982002508687944186045084901422),(772,9187442425142768017494),(776,950348592085876873),(779,11363487112521276694548),(784,206724830396456),(788,468408449798414377),(793,45634095079446),(795,108210667240146376195432480),(798,134698496884788),(800,1139511321575981108),(801,1098981675453677620),(807,7708078290577981584557795260669972),(808,117660697682006),(810,140754200477925),(811,553999933133742118),(813,17181909224),(814,262472003637517751443241058334),(815,1121499673590530100),(817,13577672937444534452304),(821,562985691240636441),(822,13208431763910843621436),(823,138546787024920),(824,4612100385331395133472),(830,1711436585126035516),(831,2535568626940742236126605899669524),(832,140754199961652),(834,125358687854692),(835,1720493267437797526),(836,1117015316825890936),(837,15053020597939398524959),(838,1139511321575858228),(839,77379960282356661709414453),(846,139104932815063),(852,57178967171110),(853,37782916652440197487820817),(854,1769950938648330244),(855,563016481123401820),(856,136902151168052),(857,562985691240636436),(858,1823994134176776196),(859,32039855025575894636969988),(860,103363288014900),(861,15385147558008749203476),(862,63170359039981199292571665),(863,118209782268051),(864,3514653),(865,3547445),(866,1121496369484791862),(867,1657384043480342607),(868,3481873),(869,1751958533056086060),(871,140752253984913),(874,3449113),(875,309517654655852345187541221396),(876,3514649),(877,3547417),(878,3318043),(879,1400676662878068774),(880,1098976177224319028),(881,262470492037476332793191841836),(882,3547421),(883,136905708339252),(884,549496335922290735),(885,1139528917050818753),(886,3547423),(888,74357940782199408342237236),(889,136904567087273),(890,37782400143609982380924945),(892,7084373969358208155712),(893,13208868674100882374694),(894,3481897),(895,3547433),(896,911161349451798596258078523420),(897,140754468692183),(898,1783483730447679532),(899,74357055442066662317236357),(900,1819512527466643500),(901,1842030525603495980),(902,197366699712534),(904,4612231012263396155458),(905,86871620132894),(906,1103503968926580886),(907,74960115971417532077940758),(908,115154169283443240294711316),(909,202326044966960),(911,139102583488540),(914,4612154440621081542687),(915,1878068121400131634),(916,1896082519909613618),(917,468410099065856038),(918,208915598712924),(919,136353804419100),(920,127556637466705),(925,3547457),(926,4612140933672570814529),(927,4612172442924023521305),(928,4612176960270029594628),(930,3252551),(932,262472003637517750343393886238),(933,1396146124611723286),(935,1860053722890649650),(936,14610298737421724516418),(937,549496333506371625),(938,59380406452272),(939,614092010897345122198344368180),(942,25233924137),(944,69288544843963920460318155008721141804),(945,3449173),(946,3514709),(947,11437260579116140453913),(948,134702926586022),(949,3449175),(950,1098981673104728116),(952,11806479192865823432745),(953,136353803845657),(954,756685010740740136),(956,196271214993500),(957,864771401797632064),(959,3416421),(960,3449189),(961,3481957),(962,4612235516962333753385),(963,9150409303414319120504),(964,197370726621249),(966,3449191),(967,3481959),(968,1098981675117879348),(970,563005482315620381),(971,1107986125392363572),(974,9298023796647515365416),(975,3481969),(978,202318260338736),(979,74356059173768746019111074),(980,684627416702812184),(982,657604719426961424),(983,1098976175882018868),(984,1909594969669935164),(987,3121529),(988,604170053135926692917126078488),(991,140751918440607),(992,120960708763793),(994,135254360342735),(995,1031422181135917108),(998,15790975927630359339028),(1000,124807187562548),(1005,68726255222832),(1010,74961333785319406343454750),(1011,17181630671),(1013,19647332230744382502076436),(1015,105562780344361),(1016,2535563672459985595237813312790574),(1017,4464580475936307413023),(1020,14094924861596077195358),(1022,1786065),(1025,37783433354932895636430868),(1028,968361341596360756),(1031,196819359817769),(1032,1134992872366907445),(1036,76473819180403598176731188),(1040,7896012694752540540980),(1043,562985690770694169),(1046,118209782161544),(1047,1441187618913247257),(1050,73752887513523093794529332),(1051,9076667379610442629270),(1057,1121500773101920308),(1061,711649014467035166),(1064,1711436586065240093),(1065,10268745780),(1068,1860043825406730281),(1070,307042076661112988414421516332),(1071,25569501278),(1072,75264044954682814154989620),(1073,1657381841571020845),(1075,76473007564137370592018456),(1076,24025800774),(1077,51177427936563469212387987541813526534),(1078,66527433572414),(1079,1031422181739896884),(1080,118207768846388),(1081,86321931550772),(1082,1116968032187777040),(1084,139102583504926),(1085,118210788843673),(1086,1117012568181407864),(1087,9150242661430939549736),(1089,7932964725840985636894),(1090,68726255501372),(1091,84122371399732),(1095,121509860630685),(1099,11363487112520941248532),(1102,85771907293237),(1103,135802303840308),(1104,1031424930250530868),(1106,9076897063189559279668),(1107,85772107948053),(1108,5608481308422950846488),(1109,210013029621791),(1110,6936691930377273630772),(1111,1031427681043161140),(1113,16980222145),(1114,309512817513543179895493099540),(1122,4611978781543446609949),(1126,37783396443447942229434388),(1130,9150409303414520447096),(1132,563005482785480745),(1133,562985691710455856),(1134,9150409306713189449780),(1135,11437373174605322559519),(1136,135802303709236),(1138,1116972980930379896),(1139,1139500876215558196),(1140,562997785868541983),(1143,1098981673708707892),(1146,11363757328498919055401),(1147,139098758209588),(1151,7261365112830133031308303528173572),(1153,7261365112830133031308303326814212),(1155,8389599294),(1156,136903627644980),(1157,1139532216189640866),(1158,73752887513523093794488372),(1159,3984965149814424207428),(1161,3383607),(1162,3416445),(1163,4464580475936307404829),(1164,66498963570875804693971084),(1165,109409527988325),(1166,135252682399907),(1167,8449478085502699847732),(1168,1396149973036736534),(1169,968374535534575763),(1170,3383679),(1171,1031427678694064180),(1172,562997786539450397),(1174,10330469431197724491784),(1175,135254628819094),(1176,9002835359620735737908),(1177,11363757328498918924313),(1180,141303955292224),(1181,869299742987010207),(1185,122060220711091),(1186,136902150692965),(1188,292764215905951773),(1189,17181909161),(1190,549496333305045030),(1191,3416405),(1193,25636610142),(1194,140754468937974),(1195,1004371444501381182),(1197,25636610110),(1198,209464213676073),(1199,122060220391559),(1200,1720442134173589559),(1203,1855518784765689888),(1204,4612077867332318527519),(1205,549474892828246048),(1206,563017030409093158),(1209,1441187618577842208),(1211,210563725328464),(1212,139102583701558),(1213,12282175623),(1218,136353804714048),(1219,9224480056518830080178),(1220,140754200461495),(1223,968383332164452484),(1224,114911179358224),(1225,4464580473187998277652),(1226,1107989974219931795),(1228,562985691710455849),(1229,9445602264932655841437),(1230,7895918115861831000198),(1231,3416373),(1232,7674768869354344947848),(1233,1026904286045216792),(1235,824254950418931862),(1236,423374103261872160),(1237,30527775292244086355132436),(1238,68726255485008),(1241,4464580475937247166496),(1243,4464580475937246937105),(1244,105563317526592),(1245,139104932782273),(1247,3383655),(1250,28412155116929533650272276),(1251,7010478902823754031246),(1253,563007134804459568),(1255,1153058406556688550),(1256,227056131260486),(1258,68727597760574),(1262,3121461),(1264,1391681012522254396),(1265,37783433282875301464145940),(1267,2398346975800010735636),(1268,84122707067025),(1269,208915598639164),(1270,10268885137),(1272,3121463),(1274,3121473),(1275,9187509969790390550692),(1276,981902929958592674),(1278,86321931550853),(1279,1603350193599062057),(1281,2398324455052759318560),(1282,262463237744544753136515039236),(1283,76171329691790631067287748),(1284,1657520384063086637),(1287,1387141674270367780),(1288,1715928636324102166),(1290,32038858784290777862602780),(1291,1396149973036736550),(1293,37782658497103457337729053),(1295,10920927390936103985190),(1300,1026920778988101686),(1301,19647332235247982129446932),(1302,37783433354935644885319712),(1304,623995532835148849702751412388),(1305,11363433064927097757716),(1306,9445602257235269116061),(1308,9076798001592829141151),(1310,3547447),(1311,7748474768760792842387),(1314,1720481173145075761),(1317,25569501246),(1319,118208171548808),(1321,4464580475937112719391),(1323,1387137825643986969),(1324,999917328870596761),(1326,7932955736241568268447),(1327,227056131031102),(1329,7895909108658213396501),(1330,563016480854868028),(1331,4949482415780776796520441406890021),(1332,120960709165215),(1333,968361341327933585),(1334,11437274089914821238809),(1335,4612100397425888780319),(1336,1878069772278399068),(1337,196825936887906),(1338,7674638263315883761806),(1339,3023169),(1340,229256563433501),(1341,7674534665130284777605),(1342,563016480854884414),(1344,11437274089915827929119),(1345,1711436586065633372),(1346,1711436586065240109),(1347,113260906021007),(1348,11342651540),(1350,563009334029303856),(1351,136353804386424),(1352,986375740105867406),(1353,120960709157063),(1354,15975348768584749072420),(1356,11806479192864883712025),(1357,75566940623001156840734867),(1358,5829873724570430832665),(1363,15200680133767079567401),(1364,36573843258872979106553885),(1365,139102583455768),(1367,1441187618913255455),(1368,108864805675144),(1369,139102583586856),(1370,563007134334844976),(1371,3137895),(1372,105565935476894),(1373,136905573982401),(1376,1607853794636169276),(1378,118210789040275),(1379,9150553435095270719608),(1380,1878069770399211546),(1381,118211392774279),(1384,486445940937900080),(1385,11806479192864413949969),(1386,7785350250207089180806),(1387,309517049565613613484863782953),(1388,68726255124518),(1389,1697908740726382630),(1391,68726255222822),(1393,1720443782971187231),(1395,59380406288420),(1396,9445602261084499361949),(1398,114859759342613973703311405),(1399,17181941965),(1401,140751918465183),(1403,140752186957981),(1404,10537345157),(1407,10268885125),(1408,136905708314793),(1410,7600977380114030616710),(1416,14094969864054427680815),(1417,4612077864584009211933),(1421,1612345845901353001),(1422,1135012671898640540),(1424,9003056068993060470917),(1426,1396163717401862163),(1429,196819561521190),(1433,3210026235789811384351),(1435,7932955736241568268423),(1440,864788446912512165),(1441,4612154440622759346207),(1446,1026899886588960809),(1447,7674638263316420632718),(1448,85772108734599),(1451,125908511039623),(1453,1720443782971269151),(1454,9297978754048064987190),(1465,1616826354777866278),(1470,421967748591690496340042742049644080152580),(1473,1441187618913329184),(1474,202317321011248),(1482,136354743525417),(1484,9150589481488032718968),(1485,614092616356500735821922615416),(1486,196825936887909),(1490,936845490053587077),(1498,968374535467376775),(1500,208915598712892),(1501,27716984926),(1502,9150553421901131186296),(1509,1612345847981678639),(1510,66527702065219),(1517,14020088513049668231213),(1523,118207567093831),(1524,118203875909655),(1525,25636094011),(1526,15385134050509878386741),(1531,118211594346631),(1533,855784545857036423),(1534,9150553435095270621214),(1536,37782953658532082238308398),(1537,122060219670551),(1543,127557309087877),(1544,562985691710357536),(1546,23958888510),(1547,122060220588167),(1549,139104933036225),(1552,11437274089915626545177),(1554,17181909221),(1556,1612345847780614223),(1557,936845489248256133),(1558,14020088513050138124341),(1562,17181565087),(1566,53881573171255),(1568,16980582646),(1573,756692158840733736),(1578,16980582583),(1581,118209782161556),(1582,1108003719927292057),(1583,262470492037476332793527459884),(1585,25636331607),(1586,86321931624581),(1589,16712122597),(1590,9076847541189870796937),(1593,14094753691269427855407),(1594,1049447026616762533),(1595,10268868743),(1598,6198813158030546354216),(1599,9187302805307445731481),(1602,9076653868811560534184),(1603,549498535147192400),(1604,97318054715526),(1606,262472003526792244406432153644),(1608,195720318328868),(1612,1396151622304153622),(1613,563005483121025065),(1614,136904097628353),(1616,84122707067015),(1617,562985691710226461),(1618,562985691240456221),(1619,11806208971389683367967),(1620,981889732597473426),(1621,136349643374679),(1625,27716960318),(1626,25569476670),(1627,563017027993190429),(1628,16712007873),(1629,136904768790711),(1630,210563456843846),(1631,14899970193),(1632,3080313),(1633,1135043460439179456),(1634,4464580475936307404817),(1636,16980582615),(1638,1004404982089474194),(1641,267426484283635801780595769380),(1643,14765711567),(1651,9150292209824074612856),(1653,1387144422915194909),(1654,819738698689454101),(1659,999917328065290393),(1660,1121514518809403542),(1661,19647332235247982129446937),(1664,14429708423),(1665,487301963811341286000979146616945768546308),(1666,1396146124611641369),(1668,136905574121687),(1670,74357129229057803179778183),(1672,139104933036264),(1680,25637412986),(1682,1441187618913443888),(1686,14429659271),(1688,139104932602039),(1692,936857587298803845),(1699,15238406777946870431766),(1701,210014908719159),(1706,67073900716079),(1707,122060220588179),(1711,24026603621),(1714,1387190602537803812),(1715,981897982156013608),(1716,454893802491346985),(1717,1603340847750127652),(1718,1441187618107940889),(1719,10268860552),(1721,100615985504392),(1723,25636118587),(1726,990895282651873413),(1728,1657381843852976176),(1729,68726255239216),(1732,562985691576197168),(1738,1441187619047702569),(1742,1711436585126060123),(1743,1396149973036638230),(1744,1711436585125765173),(1746,1441187619047702573),(1747,2150158270771006118245676664365100),(1749,1697925787183546445),(1750,1819512527936544812),(1760,8191210140077483270291),(1762,100615985504404),(1763,824248351939559476),(1764,9150409306713055330424),(1765,1116978479696379925),(1767,623991905946860888497117528197),(1768,55314223014629288371585052),(1770,112713230516357),(1774,9150301217023463555192),(1776,1117012568382251128),(1777,2535563672460207005706293258600492),(1780,1612345847780401199),(1781,4612140932573126123551),(1786,15348159491520040681513),(1787,1657384043480096815),(1793,1112516666678870180),(1797,74356280534697629862477956),(1799,309517049787010571166598676524),(1803,702645113142878232),(1806,9150409303414520348702),(1807,1139547059999326328),(1810,210013029670943),(1811,25636094003),(1812,7084265880767993774144),(1813,3726490030009248718868),(1814,454893802491289620),(1826,1139532215585603648),(1827,1116976830026424440),(1834,2150098845719558045365482201071620),(1836,819741997962616886),(1838,307042076661112990063823175724),(1840,71334740861516989099909265),(1842,73753035317191150639693957),(1843,202318260568112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c44583b908cd 0x1f0430585f1068e 0x12a46c085a70bfe 0x152c1e984650956) (w 0x1e7c3d98925137e 0xf4e420864d0f76 0x2104149848d0f49 0xa4e32687bb0f3e)) (q (w 0xa4c2ff84c10bcd 0xa4e32687bb0f3e 0x217428d81ed0d2d 0xacc2548e670912) (w 0x223414983d301c2 0x1e7c3d98925137e 0x16041b2864d0f76 0x37da149c29700a6))) (q (q (w 0xadc23480e11cba 0x26fc3de873b0792 0x1eec3cf87b3124a 0x1a5c1e8888881c3) (w 0x38444584710112 0x226c149854f0aaa 0x19343d98925052e 0x14c2c0888d112a)) (q (w 0x3861fa85bb09e6 0x7a400f42938766 0x222c65f87e905ce 0x40402c401f83be) (w 0x201c20c88890196 0x77c445814d0a22 0x154c42082931132 0x16602980e11122)))) (q (q (q (w 0x1f3c39d817b0ae1 0x20943ce85350cf6 0x77c445866100b2 0x2acc0a682931132) (w 0x14c2a580e11122 0x166494814c80a7 0x10650b80411241 0x3863068d2109ad)) (q (w 0x1e741bf833d0741 0x1f5448a89eb06da 0x2ac02985290d2a 0x226433081df1116) (w 0x312a0bdc14d0a1e 0x201c20c88890196 0x5ec2a988410a22 0x22640ef888b029a))) (q (q (w 0x14f46b3417b8a1e 0xfba149c0530a86 0x201c0bd8891006a 0x5ec01a8890852f) (w 0x27ac3db86208567 0x226c3ce80530a52 0x10cc69c433d8566 0x1324285812f0eea)) (q (w 0x14ec4858d6706cb 0x2d5c029885b0a82 0xe860bd8891052e 0xf4e3268a790f69) (w 0x226419e845f0962 0x5ec44888250566 0xace1d0889b052e 0x14f414989f906c9))))) (q (q (q (q (w 0xa5c5ab82b30a86 0x216c029817b1122 0x4bc57c877480a7 0x5ee6968c7d02be) (w 0x152c39e42938842 0xa5e27980531126 0xace02985b51125 0xd1c1f784530c01)) (q (w 0x1cb42988297197e 0xa4c445817b100e 0x14c44985e30566 0x254c2a5801e852f) (w 0x145444c8d4b1112 0x201c14b87c3124a 0x1984149888b02f6 0x14a41bc401f9136))) (q (q (w 0x224c44a889b003e 0xa4c44584f300a6 0x151434f82be803f 0x5ec40383ef003e) (w 0x2cc05a83fc803f 0x162c1f687b08167 0xd843aa877d0f06 0xd1a05ac6610bc6)) (q (w 0x109422e8a8d0102 0x2d4159843909ea 0x359c26485e308ea 0x222c0a680531126) (w 0x201c287889903be 0x5ee00f88910a22 0x2d44a984e906d1 0x14c44981810a96)))) (q (q (q (w 0x22640ef888b029a 0xa4e00f88910a1e 0xe0c1b98da71519 0x19b425984f5084e) (w 0x178c3c48475016a 0x224c44688950566 0x77c445814d00a6 0x7c448850f1132)) (q (w 0x7e149817b0a2e 0xb5c16f83730ec1 0x116422e40b58faa 0x201c212808109aa) (w 0xe7428883610fd2 0x1f3c3e4873b0f02 0x77c445879d0cfa 0x14d42f183b31132))) (q (q (w 0x224c27980ab029a 0x5ee00f882500a6 0x2254149c53506f1 0x7c41280531126) (w 0x77e0ef888b02f6 0x22440ef8cc91135 0x12ac18d41df82f6 0xa54504863710d2)) (q (w 0x14c44988950afa 0x1cec159817b1122 0x26fc3da877f0f7a 0x1eec3cf87b3124a) (w 0x125a14ac1df1132 0x21a414a843903ba 0x224c32687b3137e 0x224400f882500a6)))))) (q (q (q (q (q (w 0x145440382b302f6 0x3214ac1df1132 0x5ec211400d8a76 0xacc32681f51136) (w 0x225444680531126 0x77c44c82951116 0xca00fc01f104a 0x2ac0ba80538156)) (q (w 0x1f9c16d417b9556 0x1a8c0bd82250e06 0x77e28a885482f7 0x1a8c45987e70dd5) (w 0x306a029c05303eb 0x5ec35180ab082a 0xf140fa8053005e 0x1a8c029802f003a))) (q (q (w 0x15840c6405383ea 0x63660185ae82f7 0x3620fac55910f9 0x7cc434429594ee) (w 0xa5e1e78cb283e7 0xe64477879111c9 0x220419689a70c32 0xe62159cbfb060e)) (q (w 0x4141cf893109da 0xace44082b31b92 0x7c03a806911c9 0x1a616682e3017e) (w 0x84c3d488191535 0x22bc32187910afe 0x16dc40284490736 0x1d63248797060e)))) (q (q (q (w 0x20343de82e31529 0xa3411480890c9a 0x16f4224864303fa 0x26fc49281b0817f) (w 0x206c483881c857f 0xb6e04483b90832 0x56218dc9451029 0x178c32686af0a62)) (q (w 0x2a0a0acc8170052 0xb4445485351496 0x198440282130b6e 0x10a466042d1860e) (w 0x178c0ac82d1003e 0x206c28788131346 0x207416d88150636 0x20141ed83a70112))) (q (q (w 0xee448341598772 0x169c16b804485a3 0x22bc00f42d78b52 0xc6e1ad83b485b7) (w 0x1fd219ec50f116d 0xafc37b43478156 0x54e0a9870c86b7 0x1bdc0b889730bba)) (q (w 0xb8c15f87530e66 0x192c0ba88130b7a 0x22da1b2c2450786 0x22445b43699a62) (w 0x5d4186439d80a6 0x1a8431c83c50c96 0x1954475430d86d2 0x204c07889ab06d3))))) (q (q (q (q (w 0xda21d0c64b02ea 0xe8434785e10396 0xc3446382e301e2 0x7c32581751026) (w 0x1a021b4c69f0c8e 0x19521b4c3690d3e 0x5a1d0c69f0c8e 0x5ec1d081eb0d9e)) (q (w 0x1fd4418884d0a8a 0xda40f481e503c2 0x5d440986390d3e 0x5ee18688c70c96) (w 0x5ec45b823106c9 0x5ee00f830d118e 0x5ea0f5c21913ed 0x25dc34b417b803a))) (q (q (w 0x3bc09e899c861b 0x7a1b2c8430216 0x21c4077427384e6 0x7a1b4c10f10a6) (w 0x34b41b442198432 0xc2c194410f821e 0x3ec3b6430b81f6 0xda644387fa8653)) (q (w 0x23921d0c13b0f2d 0x59209cc12f0272 0x8c439243b38d72 0xf16580801e876b) (w 0xe4411383b1080d 0x3bc195812d0b42 0x5940af80271042 0xc9c08784f318ee)))) (q (q (q (w 0x31dc0cf42279512 0x3ba0cfc3b3044e 0x89e63b8165004e 0x143c42a8b13117d) (w 0xdb408784f30e5e 0x71c1d1820705d6 0xec6429819f02be 0x2a241d886a50a01)) (q (w 0xece2de83b48763 0x71a1dac50f021d 0x22843c343db90a6 0xd221f6c3b10d62) (w 0x221411485531c3a 0xe9c1f688f915be 0xd441b6810f1b8e 0x1ac40cf83a3040e))) (q (q (w 0x67e087850f0762 0x28f41c98d9f003d 0x2b8c6f587dd11f2 0x2154037812507a2) (w 0x3ec07781510332 0xbc10385350206 0x40408784f30e5e 0x6741da88bf033e)) (q (w 0x67c08180fb01de 0x40c07d80ef12f6 0x6740774199833e 0x81e0cf810301f6) (w 0x7c5a68b43109d 0x13044a581a3184a 0x25142d982070972 0x128465c803f0d4a))))))) (q (q (q (q (q (q (w 0x67c08084f30332 0x1b400f410f821e 0x666208883280db 0x25ec077812d0375) (w 0x1044362419f95f2 0xfac6128199033e 0x252c644419f8d4a 0x1b14352840f139e)) (q (w 0x13d41dc88690896 0x6241f5895312b6 0x21443e18925137e 0x67e0cf810f0cc2) (w 0x68e4ff820507d1 0x19ec56b843b1c1d 0x103c47a836d059a 0x267c48a83150816))) (q (q (w 0x18a46fa83b90796 0x1a9407685b3003e 0x13640a880291972 0x19846aa82fd0666) (w 0x2c6a0cfc19f021e 0x6ee2de8953156e 0x81e0978c6d1add 0x66218ac66110a1)) (q (w 0x81c0778af90902 0x1a9430f863b1a5a 0x19140878abb1972 0x666325819f02ea) (w 0xd425f89451171 0x192c0cf81750332 0x5d44dd803e8333 0x6660cc864b029a)))) (q (q (q (w 0x3b607688d9003d 0x190a0cfc26f003d 0x81e1b6837f0426 0x17c2137c35517d5) (w 0x8ec1cc43558912 0xe4e183891d0696 0xc1c3c88b1d1909 0x24406a85208747)) (q (w 0x1f8a06ac27d0296 0x23920a5c1e703ba 0x774400436986d2 0x2a743ff43b183ca) (w 0x77442543b18762 0xed608180fb0032 0x1f8a1f4c50f1099 0x207c42581e700e6))) (q (q (w 0x6403987e087db 0x4b41f681dd03c6 0x660af8c7702ca 0x19c323814b0e5d) (w 0x16540b1834f051a 0xc1c00c83b5020e 0x1fd428787fa8033 0x40c07d80ee80cf)) (q (w 0x6600c897b1b8a 0x41e00c81011b89 0x52e00c810102bd 0xda642a81e306d1) (w 0xc1c1d587af01dd 0xfb62878456876b 0x1cc03381e307d1 0x4b41da836907da))))) (q (q (q (q (w 0x41c0a5813b026e 0x6600c810102ca 0x19e1d586471149 0xdac15d839f05e9) (w 0x1ea403b84d5174a 0xd2c06a81410292 0x190433782d1065a 0x78c3ef80b1060e)) (q (w 0xfac28788130c92 0x1ce0f080190356 0xb441cc80bf0cdd 0x16dc1968797003e) (w 0x192403988a90292 0x78428780b11026 0x62400c83eb060e 0x1cc00c871280e7))) (q (q (w 0x2fe00c85d480e7 0x134c1ae40d58c92 0x8f40e78013032e 0x188c08d83450096) (w 0x682009c0a10c4e 0x41e04686b90382 0xf8410e8e0b0a09 0x157c40481ef065a)) (q (w 0x1cc06a80bf028e 0x13546154073860e 0x3bc06ac0a5017f 0x52e09e81430576) (w 0x1f1c04688350181 0x37246f082b3020a 0xea431186470236 0x2940a5834b0ed2)))) (q (q (q (w 0x41a052c30707c6 0x50c1cc80ef020a 0x2960528015027a 0x41e40281e1107d) (w 0x212c0a485111099 0x21541d5814b91de 0x41c1cc807303c2 0x31d455841978032)) (q (w 0x210c55c8659003a 0x23bc70588a90092 0xeac323865f0656 0x6241f581971036) (w 0x2940838399060e 0x206a0cbc01900e6 0x52a0d0c85503c2 0x6840f083ab0072))) (q (q (w 0x52e00c8073014a 0x70624981eb109d 0xaf40e08999003d 0x24320e0c3b90586) (w 0xc1c42580cf18d6 0xb1405f86470756 0x210c1a583930576 0xe641d7803f0382)) (q (w 0xc1c0f0814b06da 0x2940d08647020e 0x266205fc01900e6 0x47c195803f06da) (w 0xeac0c483071152 0x312067c01f0792 0x210c0cb84d5057a 0x33c003804f0092)))))) (q (q (q (q (q (w 0x29405f88010342 0x68400e801900e6 0x1260398019014a 0xd2c170822915b1) (w 0x24c41f08815003e 0x1ea4370803f0f8e 0x50c09e88a9023e 0xeac32381e31002)) (q (w 0xc1c058881b0fbe 0x1cc0c4801907d6 0x8a456f404f8092 0xfc1f0836d0696) (w 0x1a3410e87910fee 0x1eb400581050f8e 0x50c09e83ab0c8e 0x13c0f483e50ff6))) (q (q (w 0x2e03983070092 0x8fc43085110fe9 0x41407e84bd0f5a 0x19c0f7834f07c2) (w 0xf943fd86470216 0x2c039830703d2 0x334c2f1814c8093 0x21842be85b91026)) (q (w 0x12f40fe82e1102a 0x8fc1f0865f003e 0x22a440082290732 0x19c0f1834f0f2e) (w 0x206c3ef86470216 0xfac18380490162 0x2c03981890032 0xafc37b82508093)))) (q (q (q (w 0x7c0fe85bd05c6 0x8a41cc823f0cbe 0xd3c3cb83b91152 0x206c323810b00ce) (w 0x641f583070162 0x13e00580730312 0x8fc5a084d50189 0xfac077804b00a2)) (q (w 0xe6432f80fd020a 0x19c0f7834f0f2e 0x12400583070c8e 0x87445688e480a3) (w 0x22041f183e10732 0xa2406a88e4814b 0xacc31382411912 0x175c052832d0692))) (q (q (w 0x4c1b588e0814b 0x4e19683490bb6 0x16e44e5863d0559 0x23e4034801f0722) (w 0x12f404882f114ea 0xee41f183e10732 0x2845488de10026 0x2204052800f000e)) (q (w 0x13c0f0805110aa 0xc1c039800b0092 0x20e40f2881a8017 0x7442af85768027) (w 0x2840a1800f1952 0x227c14d8b4e8093 0x11cc04d804b069e 0x50c00383070092))))) (q (q (q (q (w 0x1e050801107c2 0x1c14e82a90185 0x79405780a109aa 0x2c1d8801107c2) (w 0x112437040078032 0x1c168866f16a2 0xec400883e1060e 0x19a003c0190016)) (q (w 0x50c003801316a2 0x1e00c800b0762 0x16340f285131061 0xcb408586490026) (w 0x2c1d88143000e 0x7942ba40078032 0x902008c0190016 0xcb4168866f00ea))) (q (q (w 0x19240a3828d0f2e 0x2c1d880110b1a 0x2052008c0070032 0x1bcc11487b915be) (w 0x33e4146803f15aa 0x2c41d581471992 0x74120404987d6 0x191c183834f0f2e)) (q (w 0x23c01281d4809f 0xa8c0e681c30392 0x2aac1d18b1d07c2 0x4f43d48791003a) (w 0x79c3ef8049009e 0xfac18380b10ffe 0x191c1d580070762 0x6400580110026)))) (q (q (q (w 0xdb41dc89988093 0xfac18387910746 0x1e5c120404f803e 0xfa028c307069e) (w 0x374432383ab009e 0x1c7c00e864700a2 0x81c56f8832803b 0xb401f86f30452)) (q (w 0x51c664828d00a2 0x1240f28823003a 0x4400983ab0c8e 0x6400583b1000e) (w 0x215c66481de800f 0xc2005c85710f2 0x51c1ef40118c72 0x76143817c8033))) (q (q (w 0x107a016c5d907ad 0xc1c3d34031911e 0x13e2de84548093 0x1272028c1e1194d) (w 0xb9c2234067821e 0x1ce07b820a80d3 0x31ca03ac1dd1551 0x1924383408f8cc2)) (q (w 0x26e0f186f48123 0x7a050c5b50145 0x84c00f40a385de 0x2be174801e814b) (w 0x7a058c5cb003d 0x173400f40bf8b9e 0x1fe03f801e818b 0x7a041c083003d)))))))) (q (q (q (q (q (q (q (w 0x1e400f4085810a 0x1c6038801e80f3 0x7a067c217003d 0x86c00f40d58476) (w 0x1f603e801e81ef 0x7a082c25b003d 0x9ac00f4107847e 0x4f6134801e823f)) (q (w 0x7a0a1c271003d 0x914120401f84da 0x5f612282f48297 0x97a0cbc2450ba1) (w 0x1ff422d41c18b7a 0x72631d8d088387 0x165c21786251735 0x2e6438a41cd8b32))) (q (q (w 0x10bc2198bbd039a 0xdfc1b341cd8b32 0x3dc2198dce839f 0x7562ae81f483a3) (w 0x37241668b3310a9 0x41c2ed8349027a 0x31c02380c283bf 0x30e2b388f2808f)) (q (w 0x35bc0b1813701dd 0x4dc2ed80ee826f 0x7be03680ee83d7 0x9740fac0f901dd) (w 0x81e09d8c5b15fe 0x152c3058a730a09 0x248443686970222 0x26fc3de8a3d07a2)))) (q (q (q (w 0x82e32687b3124a 0x58a109c37b1b49 0x2ed40fa407f80fe 0x7d609d816302be) (w 0x1a6210bc0891015 0x64c30781b5036e 0x5e451f41b5863e 0x6de05881c882f3)) (q (w 0x72603e807101dd 0xdf407a85351199 0x7e166801e8437 0x193a11dc0bf0dcd) (w 0x178c300423f922a 0x1ce43cf82e30b7a 0x9061c281e51706 0x10a122c0bf0cb1))) (q (q (w 0x12ac22040439936 0x13941b041198232 0x9462be877f0e4e 0x256c58883cd0089) (w 0x1e6c3ea85a70b52 0x94212dc6610f16 0x96c3bf84050996 0x15f42f18661063a)) (q (w 0x3843a742518b6a 0x58a12ec9bf124a 0x8a437d425f810a 0x24943fc86870a96) (w 0x2f9c52f4269937e 0x3952135c9250d36 0x152c56d426d823a 0xae2138c231095a))))) (q (q (q (q (w 0x44464c4287870a 0xa6e05f865a8513 0xc9a151c0b11975 0x259a159c103019e) (w 0x51c08582690772 0xae605e85b3000e 0x52a15dc26b0e65 0x50435f834d0586)) (q (w 0xd6c12a42bd861e 0x67a161c2e30b7a 0x1492121c2730486 0xddc13a42e98432) (w 0x6ce0d989b284eb 0xe1a177c3c712b5 0x1caa178c0610406 0x162217ac5bd0462))) (q (q (w 0x17bc56085ef0412 0x35402442098712 0x5a024c35105ee 0x1dea17bc5410a76) (w 0x215a194c2b30652 0x3ba1a2c8c1096a 0x9ca1a4c06d00f2 0x190a150c2a1054e)) (q (w 0x3ec37842a7814a 0x524146412d825a 0xeb41534351820e 0x39c23642a78892) (w 0x25e04b82ae81cf 0x29a210bc2171039 0x2be409b42af8ffa 0x7421adc085026f)))) (q (q (q (w 0x109c2c341d1818a 0x118429e80a886bb 0x5426a8083197e 0xdae33a860086d3) (w 0x9ca00fc229003d 0x21ca1c3c2cd00b6 0xf6c0b14391810a 0xd0c126813c8727)) (q (w 0xce28780328687 0xe6620780af1335 0xd221cfc7fd0af1 0x118a095c1650256) (w 0x355c0774197832e 0x52a1d1c07700d6 0x9b414242c5858a 0x2a041e0822b1242))) (q (q (w 0x8ae17e8a3d0246 0x9b64148c650fd9 0x3432123c24714ad 0x249a142c0ef131e) (w 0x1d3a1d4c2eb0bae 0x9e2182c30509ba 0x1ef436182fd0496 0x2bfc0f5424b8c9a)) (q (w 0x22c4087880a83d7 0xeb609d832c84f3 0xebe464810f1029 0x1f406280f704e5) (w 0x138c4ca80ee8763 0x17646a585aa876b 0xf5e0a388008783 0x1a6a1edc3b90cc5)))))) (q (q (q (q (q (w 0x166201dc6950076 0xbfc3f543df81ee 0xf5e09d83d687c7 0x15c206dc11701b5) (w 0x71413543e58ffa 0x1ad20e2c3c31226 0x1f741558a3d022a 0x26434d82370e1e)) (q (w 0xf0c39581c500e6 0x1ce2da857d05fa 0x15ba04cc4910819 0x3c15e41158ffa) (w 0x24bc3fe42378c8a 0x157c2b88645028e 0x133426980168557 0x1e644df80d287d3))) (q (q (w 0x362406c83b91172 0xd42de82e31332 0x157c2b884c106fe 0xf244cc43ed9936) (w 0x126c42743ef9002 0xd41bf83ef1936 0x332401f852907da 0x21ec2b180a887db)) (q (w 0xfd600a83ef8abe 0xb8c4cc8d891cb1 0x81c1fa837f07fb 0xfb6664803f07da) (w 0x18ec05880f71641 0x46c355862b1452 0x1ff43f680ef09be 0x202c6768cbf1a02)))) (q (q (q (w 0x15c432284ef0196 0x10a1fac2ab0abe 0x213c24987db07e2 0x10e1bf849b1092) (w 0x200440a83c90925 0x32c2d583c50086 0x191427983f506fe 0x34b46b780ee8087)) (q (w 0x10c1f8c08515f2 0x14a4664803f07da 0xfb6664803e8087 0x20a424d82ab103d) (w 0x14d41bf85290cd6 0x10c1f685350ffe 0xfd617a88288557 0x152c2af8e591389))) (q (q (w 0xdf44a482e3022a 0x1a7462a83f501ea 0x8dc0f541158d3e 0xfd44cc813b0772) (w 0x45401f88110a6a 0x3b441941158a52 0x332401f88110a6a 0xaac0a88115036e)) (q (w 0x14fc1f240438086 0x1c0471241158abe 0x24943cf82e30b7a 0x21546b687330e72) (w 0x206c0c488e3022a 0x10c29482e30ce6 0x21d44d087fa8557 0x26a43fe82cd05ce))))) (q (q (q (q (w 0xf962a5855903aa 0x103424384910c09 0x1ce428c85550f3e 0x1fec1738d6d1352) (w 0x23f429483e5197e 0x6841e4818911c6 0x19cc40d811510aa 0xaae15580430a52)) (q (w 0xaac1fac6a70b59 0xf7a155c3eb0086 0x188c08d43df8866 0x27a202c4df125e) (w 0x271204fc55f026a 0x21541e4854b09d6 0xb8c1558529013e 0x5f402344078086))) (q (q (w 0x3334673827d0506 0xdb40d381a901a2 0xaac04f83eb080e 0x24c2ac8de10a52) (w 0x4e403f804303aa 0x14a404f81d50562 0x26a2023c0430556 0x11c3fd81e305ce)) (q (w 0x27c42a854b0792 0x11e02185290556 0x181428c85550131 0x1ce4492879f1c4a) (w 0x78c17383fb0e66 0x1a9c3398cbf0ff6 0x238c47e83eb0792 0x15cc04f88550312)))) (q (q (q (w 0x14a402385710982 0x20e2023c0430556 0x14d448240998a6a 0x51c49782ae82fb) (w 0xdf44f388bf0c92 0x20e440d80eb0026 0x24947138cfa834f 0x6a61e4882f0e66)) (q (w 0x4c1be81a710aa 0x14a402388391036 0x4ec38b41e38086 0xdf404e427d8222) (w 0x21541e481dd0a96 0x183c659409d8abe 0xf242918a2b0e66 0x24bc1be82af10aa))) (q (q (w 0xdf44f388bf0c92 0x15c426a87fa8507 0x9f414181e70557 0x20e429480f5013a) (w 0x10e02181e3008e 0x11e4198e2d1051 0x1120f1c389072d 0x1e7c38d42839796)) (q (w 0x14c04488be8563 0xe5c04c8904872f 0x281a04cc043119e 0x186c3158bbd0866) (w 0xabc26f811b080a 0x2154203c0c50302 0x10c46783970a52 0x1664051815a881b))))))) (q (q (q (q (q (q (w 0x3bc07b84330762 0x31460b85711aae 0x14a420681f1117e 0x10c4678397120a) (w 0x200a206c81b0132 0x2ef445f8d7d06da 0xabc582840503a6 0x21546808cd70302)) (q (w 0x178c07886610a52 0x233c1cb890511f2 0x7c4128440f8086 0x23f420688f9081e) (w 0xe5c482881b0132 0x17da206c043119e 0xe9c2008403020a 0x1f443f83b50d7e))) (q (q (w 0x1ff421784fb08c6 0x7542ac85ad018a 0x21540f888bf0c92 0x233c1cb89050abe) (w 0x383a200c0150086 0xddc253878d1796 0x7cc6438a8d0fae 0x16d418e8953110a)) (q (w 0x152c20088f90bc6 0x238c47e8099081a 0xe5c48286611036 0x1b8a18ec043119e) (w 0x8b41ea84018aaa 0x78c13a895b0462 0x1bfc361892504aa 0x2ad430387a30f32)))) (q (q (q (w 0x14c4260806305ca 0x15c43fd80f10a56 0x23f429485bd197e 0x241418e881b11c6) (w 0xf5602188cf072e 0x1b8c30189dd04e9 0x198416982dd0bfa 0x178473087fa85a7)) (q (w 0x198455a8c8705ca 0x91c2d742e58b7a 0xb4c61484a70c26 0x23fa123c5bd01e2) (w 0x91c1b5831f05e2 0x1e343cf81e305ca 0x1f743eb87d90d86 0x133c21785bd0d2a))) (q (q (w 0x75424180f10a56 0x23f429483d50a96 0x198418e881b11c6 0x10c4678397120a) (w 0x1af43fd40998132 0x178c2948cbf0ae2 0x10c4678397120a 0x2eec5534247840a)) (q (w 0x23e45ca82470a96 0x241440d86610132 0xc7402188cf072e 0x91e29a881e8133) (w 0x5457480a3074d 0xa6e352829a85a7 0x2fc688431d8132 0xdae04c8645007e))))) (q (q (q (q (w 0x97432e87990d8d 0x13cc17e81f1088a 0x178c2da857d0cc2 0x141c128888287ab) (w 0x23241ea82450c3e 0x19142958531036e 0xa0a122c8c31196 0x7cc5958a8d1b42)) (q (w 0xf1446485b50bc6 0x7c448a878d150a 0x254c42387d50fae 0x1984122854b0abe) (w 0xc74465880d06d6 0x91604c86450086 0xa0e29a81f11051 0xc7604c85291939))) (q (q (w 0x18ec29a82c71065 0x157c12382831312 0x1a9470b831d0a96 0x2641228cc9007e) (w 0xa0e57b87fc848f 0x26435282470af2 0x14d441542478a52 0x114430d8658863b)) (q (w 0x5dc10a84df0a4e 0x5de32282af14d2 0x166c2f0857b15a1 0x118c21c80270b32) (w 0x27421b5c433181e 0x8542bd87990872 0x13043fe83810c0e 0x18ec2e4843306d6)))) (q (q (q (w 0x23242f181ca842b 0x355c60b80ef042a 0x5dc42381f11162 0x19cc2de8cbf0fde) (w 0x5de40683ed01e2 0x184c2bd8a670641 0x17240e184390b4e 0x10bc361878d0c76)) (q (w 0x5c3ee87d71192 0x15742ac8953058e 0xc7407881770a96 0x91c40685bd07da) (w 0x14a404c8043048a 0x57c09783488133 0x58a0b2c09902ca 0x3fc673813900da))) (q (q (w 0x24140b285351072 0x10c4678099044a 0x264112817c82cb 0xaba0bbc043119e) (w 0x27c42a417d880a 0x14a42de862907a2 0x20e410388bf02ca 0x20aa0b2c09902ee)) (q (w 0x332401f853507e2 0xf4431441778332 0x14d41f641c38b7a 0x211a0e5c1991056) (w 0x16f431483d107de 0x5dc0e582071162 0x10c04c81650332 0x37a41814043802a)))))) (q (q (q (q (q (w 0x3bc083834e8133 0x27841b34165958e 0xddc1c4870482ef 0x8142f186d68397) (w 0x142c202887c848b 0x10cc2b68462848f 0x1f42d680c5080e 0x157c0c08247177a)) (q (w 0x15f41828b7c8607 0x1f3c3e18a3d052e 0x6c18188f90e5a 0x157c0c08247177a) (w 0xe241bb88e311fa 0x20e402180f102ee 0x198440d82fd037a 0x7c442a4297920a))) (q (q (w 0x241440d82970607 0x157c51c4297872e 0xdc0b243058c92 0x21c0ab892300b6) (w 0x6540da842502ce 0x7f436184f10326 0xbec30a86c10eca 0x278c36987d50f9e)) (q (w 0xc540de81d90f9a 0x20e4084838b14f2 0x198440d80f10086 0x24bc00b40378c92) (w 0x8842fd40878a16 0x42606283b10b32 0x59647e825111f1 0x60460b81090769)))) (q (q (q (w 0x254c4ad854b0772 0xc7c30a84f1084a 0x1f540fe87cf0d86 0x1aec4f1867b0eca) (w 0x59e32486610f9a 0x3bc21980f70211 0x4260c08c171aae 0xe9c2f08105012d)) (q (w 0xed433b86bf0806 0x1f5403e891510fe 0x1a54217846309f6 0x4242a581d50ad6) (w 0x594062816706da 0xc1442a80370b5a 0x198414b88bf0c92 0x233c1cb89050086))) (q (q (w 0xde00a881b01e2 0xa2a04bc07d03a1 0x5449d4105802a 0x59600a8a348213) (w 0xbca0b3c0150735 0x5423e41d1802a 0xa2e00a881884a3 0x247a14bc01507c1)) (q (w 0x5430842f3802a 0x93600a824c863b 0x2a21c0c0151c15 0x5406e40a9802a) (w 0xe6e00a890a81bb 0xe621d3c015131d 0x541a14399802a 0x12600a80488687))))) (q (q (q (q (w 0x6f200ac0150509 0xe5c482881b0cc2 0xf412a428585fa 0x1d145228b1b0952) (w 0x1e3c3cf87dd07b6 0x28f421e81cb0dfa 0x1d2c6aa86290e42 0xdb433085bd0462)) (q (w 0x23e45ca8244807b 0x91c088803c848b 0xe5c48288fd09e6 0x19840bb81810606) (w 0x3c445f82851072 0x10c1cb89051036 0x157c1ca8854807b 0x206c45f803d0a96))) (q (q (w 0x75a01ec397120a 0x51c4af82f9058a 0x55a0bbc55f07ba 0x6540da848f04ca) (w 0x13c40bb885503b2 0x185418082030d86 0x6f44f187cf05f6 0x1b4c3ca8661062a)) (q (w 0x1d943608a790faa 0x206c078838b0f9a 0xf40218397120a 0x6042858b0482ef) (w 0x157c0e9814712be 0x153c2aa8740832b 0x2494070869509e2 0x1b4c368894f137e)))) (q (q (q (w 0x18c18841b58cc2 0x117400e83be83a7 0x744176808d0182 0x60426a8ba50746) (w 0x1b4c0da8a70803b 0x16f400e87fb03a6 0x3bc088801b0866 0x60460b8d57010e)) (q (w 0x3c412286610c92 0x10c1cb89051036 0x5dc41c819510aa 0x80c502401d807a) (w 0x74c29c82550226 0x128c04987fb00c6 0x78c33b85e10bfa 0x1bfc361891504ea))) (q (q (w 0x254c3ee87d50db6 0x15ac21785bd05ca 0x742a581d50ad2 0x1984122819510aa) (w 0xf40bb88390b5a 0x241447188fd0086 0xdc40d80f1072e 0xf0c67d401d919e)) (q (w 0x20e41be80131036 0xde45f82fd003a 0x69c0a3850b1c3d 0x4c40d81a910aa) (w 0xdc00e883906fa 0xbec32485f4806f 0x6f445f83b910aa 0x198421b86710b62))))))))) (q (q (q (q (q (q (q (q (w 0x4c01b890506fa 0x10c00e881b1072 0x35b40fe8386806f 0x1b643998a5702ae) (w 0x1c743918913133e 0x22fc17e8331022e 0xac201ec81b01e2 0x118c2cc87390982)) (q (w 0x1f421980f707f6 0x355c3fd80ef05ce 0xf41f28cbf182e 0x21541e481a1018a) (w 0x7401b8545022a 0x1cc2aa809880c7 0x16cc390878f0afa 0x13cc45f803d0662))) (q (q (w 0xdec07883c907c6 0x23f4471881b0352 0x1614278403d803a 0x267c4a7879f14ae) (w 0x183c30687350e72 0x1fec173896b07f6 0x10c2d983e5197e 0x7401b881b01e2)) (q (w 0x181c5ce873080e7 0x1ce44df879f0b6a 0x3bc17383fb0e66 0x32fc60b8d570ff6) (w 0x23e401e807307ca 0x21540d083c900c6 0xdc00e8545022a 0xdc00e83eb07ea)))) (q (q (q (w 0x8b410084f0807b 0x16f415f80e10626 0x341444b88bf0c92 0x24944cf894f0f3e) (w 0x1cd439c8913137e 0xf246b683e30e66 0x151408a88550342 0x206c07880430ce6)) (q (w 0xf400e82e3006e 0xfac1fa40638b02 0x2152039c037003a 0x23e45ca811509fa) (w 0x238c039854500c6 0xdc01e881b003a 0x1b0c15a88be803b 0x241418a87cf097e))) (q (q (w 0xde00e88cf044a 0x79c04e8e1f0555 0x9f44f389050a16 0xdf407a801d0196) (w 0x15c201ec839006e 0x1252031c09d1c3e 0x1f0c49286950a96 0x241435383150cc2)) (q (w 0xdc1f580f500c6 0x4ec04384cf0a16 0xf445f8649003a 0x3cc00240379072) (w 0x102a002c2fd01ca 0x3e41a4403d8212 0x27f2031c16302be 0x18c09781390692))))) (q (q (q (q (w 0x2bca039c01d006e 0x604123408d8d4e 0x22fa049c1350abe 0x215403982070386) (w 0x7600e80370126 0xf244f589f50ee1 0x28c01e403786fe 0x35dc022403d82ca)) (q (w 0x24e169839880e7 0x1f0a04ec2bb07f5 0x16d42be872d04ba 0x6dc46440a38cc2) (w 0x344401f82fd0146 0x30614d80bf0c8a 0x245412d888304d1 0x1cb42f182090f86))) (q (q (w 0x31ac46485b50afa 0x232c33080c11162 0x1914688803f0536 0x20c15240c1817e) (w 0xde463587f68107 0x185427884250106 0x16ac0fc80f1063e 0x1d8c3e786c30e76)) (q (w 0xfc1bf89eb0f92 0x2052070c0bf1a22 0x384072c0ed18d6 0x344401f837f0196) (w 0x191402184f30182 0x213a060c01d017e 0x2552079c2fd1c56 0x74322803f1272)))) (q (q (q (w 0x1a941418af28213 0xd402388c901e6 0x3c419981f10902 0xd440a404784c2) (w 0x74084804704c2 0x178c16440478182 0x1e1445c40f3840a 0x240a084c0351452)) (q (w 0x29e40de89e30f16 0x3341cf41138716 0x6c089883315ee 0x187c3e28bf701de) (w 0x3cc46b8abb0d4a 0x3c411b85bd0c8a 0x3c407941138cc2 0x42401a81131192))) (q (q (w 0x198427985ab0b7a 0x1de44ff40f387da 0x202c20c8217102a 0x10c02380f3101a) (w 0xfa023c0c1003a 0x34a079cc411936 0x34e4df89251a42 0x72079c0f31171)) (q (w 0xee406941099992 0x266442785bd0f86 0xdfc330803713d6 0x3cc084803f1936) (w 0xbd43228043006a 0xde023801d0182 0x178c18c83170e31 0x16d4051872d01da)))))) (q (q (q (q (q (w 0x32d2023c6451192 0x213c33089eb0792 0x11c051c37f01da 0x6640a8801118ba) (w 0x2fc32c861f036e 0x29ac42340118c8a 0x38b43f783d101be 0x3062de8d690c52)) (q (w 0x23240608c551161 0x3060cc8011006a 0xd4060804711a1 0x72023c19902a2) (w 0x191407940c1806a 0x304008804705ea 0x12fc021801d006e 0x177c3ff4011806e))) (q (q (w 0x3741cc401d914e 0x14444784037807a 0x243a021c011007b 0x7ca023c48b090e) (w 0x306330843b0aa2 0x11a021c0431035 0xbc48240478922 0xba079c01101bb)) (q (w 0x56c23141098022 0x44e1d885990442 0x10942c188f9018a 0xc8c2788ddd03fa) (w 0x1d3c3b1808504be 0x1f3c3e187c90d86 0x1984537831510aa 0xe2c02188bf05fa)))) (q (q (q (w 0x3d400888f109b2 0x233c1cb89050a6a 0x1e44fe41399072 0x4e402180631bba) (w 0xd042d284fe8273 0x1f5c51e8bed0ed6 0xf442a987dd0faa 0x241417e866115c6)) (q (w 0x215409284d9072e 0x4409c88f1117e 0x12040a64125919e 0x22fc09cc01111e2) (w 0x3fc04b41579072 0x57c06f86b2812f 0x2ac04b8ddd02b7 0x4940ab8043029a))) (q (q (w 0x25e00888f1117e 0x55e021815b117d 0x4445dc89f11931 0xbf404b88f902ae) (w 0x23c445f814d06fe 0x2d6a04bc1250022 0x215446f8a3d0fba 0x44478814d012e)) (q (w 0x217a04bc8bf024a 0x23c40a683150aa6 0x21541ad88390022 0x10c04b80851ae6) (w 0x10cc07b8112812f 0x4e441c40f7818a 0x24141cb88ce8227 0x4e601786a6824b))))) (q (q (q (q (w 0x1ff40bf8e471ae5 0x55e02181330ae2 0x241453c87d512a5 0x444788553072e) (w 0x56c02c88ce82b7 0x22fc0ab816590aa 0x20e400888f10226 0x2b44e381ea82af)) (q (w 0x2b609983dd02be 0x158426785790272 0x59402180110d12 0x23c40ab8113117e) (w 0x7aa089c8390022 0x4cc1ee8dc51b82 0x56c42a80ad0ac2 0x1f3c39d8ad3119e))) (q (q (w 0x1984240867b117e 0x14a401789050716 0x25c00888390226 0x49a089c7fb0086) (w 0x1b0c1b38a0f01d2 0x19ec3e787c3147a 0x339c03240e98cc2 0x196021819d15f2)) (q (w 0x22fc07988e910aa 0x1e1a093c01111e2 0x49c4bd8af919ce 0x702089c0430226) (w 0x13c4212845d0872 0x3d429a87cd0eca 0x424482838b09b2 0x25c47e88e31072)))) (q (q (q (w 0x20426a801111e2 0x19404bc0430226 0x23a409b88be80cb 0x25c079806510aa) (w 0x44c040801111e2 0x66446540438086 0x6644584065902e 0x66446440819016)) (q (w 0x2ac0bd4097902a 0x10c00880f3807e 0x44e0ba88128213 0x19e4093c5511801) (w 0x1f3c4a98c6306e2 0xc7c38786c3124a 0x4de33082fd1aaa 0x211c09cce2902c5))) (q (q (w 0x3b404b8a6f01ee 0x14d4288880d010a 0x4414d88c71162 0x55e1c586730086) (w 0x22dc352826107fd 0x56e0218011118e 0x56c28884810101 0x3b2040c04302ae)) (q (w 0x231c46481578a22 0x10c00882a30536 0x81433f41658716 0x16f420c88eb0bc6) (w 0x440ba8a631026 0x25a0bbc1650086 0x144463580f50346 0x204323816502ee))))))) (q (q (q (q (q (q (w 0x206084838b0086 0x5d453186b3116d 0x59604081090022 0x16442283f902c5) (w 0x32c405808501ee 0x144407684990ce6 0x4241c5804302ca 0xa4c47540ed8102)) (q (w 0x35cc05140f791da 0x14440728535010a 0x191c1c5801101ee 0x42407680430546) (w 0x79446240a38102 0x3b600881751026 0x184c18086b70b4d 0x267c48a8933005a))) (q (q (w 0x1cd42978537137e 0x2a6417888b50e66 0xfac1c580eb03ca 0xea075c5bd05c6) (w 0xe2c1ec81c109ea 0x23143cd87d5170a 0xa407a853514f2 0xb8c07685bd01d6)) (q (w 0xee05180810212 0x20c40cc85110ffd 0x20aa040c0430022 0x55c41940a38196) (w 0x28c414864718d6 0xdfc02180111062 0xec040882b0212 0x2060bd88f28077)))) (q (q (q (w 0x2132051c12b00c5 0x66440040eb83e2 0x1b0c11f40ed908e 0x3ac45b40f7885e) (w 0x231c3528093006e 0x10c00881751026 0x24e28881090076 0x38a201bc6a5006d)) (q (w 0x203403180a301fe 0x2ad201bc0ed006e 0xb341a084ff0b46 0x1f5c0a18a3d0ed6) (w 0xf4426085950fba 0x1184077855315c6 0x44402b8d6f05fa 0x18c57c80851162))) (q (q (w 0x24c406803706b6 0x2fc14d88c709b2 0x42401d80430022 0x231c304815a806f) (w 0xdc08480430022 0x1ff2075c5110127 0x188c313851f0236 0x25c0768655186a)) (q (w 0x202c11882610e4a 0x4ae2de81990d4a 0x1d2c2788de30879 0x80c5338121084a) (w 0x253c5f683210af6 0xe240e58df5133e 0x8c417e84d9026e 0x18a41e586611aaa))))) (q (q (q (q (w 0x32340dd41218b7a 0x19dc0d685e9087e 0x3a416589150396 0xf2c09084eb1bea) (w 0x17243308d550c52 0xbf413080970c76 0x194014812b1162 0x25ec37c40658b7a)) (q (w 0x31ac04b8945101a 0x24c07580650c8e 0x42401d8043006e 0x11d43a4873c806f) (w 0x38447585310a56 0x126c45b86470546 0x234c47688130196 0xdfc021801102ea))) (q (q (w 0xfe2032c109006e 0x211403180a301fe 0x264423040639016 0x2142a980570136) (w 0x2fc1bf880b00c6 0xd6c07240578196 0x14441bf80570c8e 0xdc01d804300ca)) (q (w 0xa540fc40578212 0x32fc2b887f50982 0x1f7407b87d480c7 0x152c2ad8953002e) (w 0x326c475809500c6 0xdfc24d884d0b7a 0x6411e87f480c7 0x15b40df836b03d2)))) (q (q (q (w 0x194c0318529019a 0x172432383b9109a 0x236c24d80f10c76 0x4447588b70b7a) (w 0x326c171837f0076 0xdc08480cb00ae 0x32f2021c5110086 0x323434a82030d6e)) (q (w 0x225c19286130602 0x16f433083d9063e 0xb8c46d83bd078e 0x3234564406386fe) (w 0x5bc2f4878b00c6 0x10fc36e85f90b4e 0x184c180886b1b5a 0xf242de831f112e))) (q (q (w 0xb8c46d83bd078e 0xc4a031c37f07b2 0x1e7c4a98c63024e 0x1963e187cb124a) (w 0x27ac01684eb00c5 0x236c1e383bd00ca 0xa4171837f07d6 0xdc02b80430226)) (q (w 0x42401d81890022 0xde2a58cbe8023 0x231a01dc29110c5 0x6bc1ac4043873a) (w 0xddc17f88ab079a 0x19843d989250f7a 0x169c02285a880af 0x10e02188f280c7)))))) (q (q (q (q (q (w 0x19610b80531039 0x1432049c9791181 0xf0c23589610366 0x1ecc49287bd147a) (w 0x349204bc0110c9a 0x73a04dc37b051e 0x25e1bf8661012e 0x19240a0830f106d)) (q (w 0x2fe2f886008147 0xc7a066c08911f5 0x1412070c2ff06ea 0xa5c52e40e5828e) (w 0x3ae28a801081d3 0x16fc11681ed0361 0x1a6c305833681e3 0xf0c1e08d4b08d2))) (q (q (w 0x4260a3817c81ef 0x2a2090c4d101dd 0x76c34a4127880a 0x26fc4928a850836) (w 0x1ed43d98dab122a 0x442dd89070c9a 0x604043412b8cc2 0x29a209bc1470c92)) (q (w 0x19240438541099e 0x202c53c881d028e 0x16ec32689930f6a 0x3ac3ff8011114e) (w 0x20320a1c0eb1026 0x50c1c5837d00ca 0x4aa0a1c0eb0ffe 0x3ac0a18801102e)))) (q (q (q (w 0x20342dd807482af 0x1ffc008815700ca 0x50e07581431002 0x55e0a38649010d) (w 0x4fe0b9813f0501 0xda409f83df01dd 0x17842f18815018a 0x714406806508f2)) (q (w 0x205c014864d0f66 0x55c40585bb1a02 0x204c2af81430302 0x3da09fc0eb0022) (w 0xb543ef409b8136 0xafc2a58045197e 0x35dc1098e2514be 0x203439d89250792))) (q (q (w 0x1943de87b30a8a 0x4ac105864d103a 0x4440988170b76 0x3ac09f88010286) (w 0x4fe287801081ef 0x4ac40040f781ee 0x205c33082d101a6 0x3dc2e3864d0f66)) (q (w 0x1f7a0a1c01101d6 0xf240c1869b006e 0x742a281091002 0x24943de86c30e76) (w 0x3dc2e3864d0f66 0x194406881d0022 0x17c200ec0eb0286 0xf5c24483c90426))))) (q (q (q (q (w 0x9a418980d91aee 0x2034171801d01e2 0x24943cf814300ca 0x1ecc3dd873b137e) (w 0x3dc2e3864d0f7a 0x2c6a00ec01101d6 0x26fc1db874b17d2 0x19343de87b3147a)) (q (w 0x7440585c7006f 0x1634075801101ee 0x213200ec0eb0022 0x1430b40eb80ea) (w 0x740a8802900ea 0xf0c02082fd0d86 0x4432687bd147a 0x230411288b0800b))) (q (q (w 0x3de1f8801c8083 0x4409f80cb029d 0x15c576870a8197 0xa41e48a530d16) (w 0x44330801d02a2 0x24543de873b06fe 0x7742d840578f6a 0x35cc2bb884d0a6a)) (q (w 0x441bf808506b6 0x7409f80cb116e 0x32e09f8011029e 0x1b0c4df89250135) (w 0x8d43de87b30e76 0x4fc2dd872b0c9a 0x3ac2bb409b8022 0x2141ad85bb1ae6)))) (q (q (q (w 0x4400e809b0126 0x4fc0a780cb027e 0x15c53e40938022 0xdfc33d84910792) (w 0x24540088661185a 0x7143d940578f6a 0x26e04980110c9a 0x11465f82d50fd9)) (q (w 0xafc1098d770a96 0x20a42a28e2514be 0x1ef439d80750792 0x19343d989250782) (w 0x32e008809309e6 0x1fb426082e70f49 0x157c1cd8cbf0ae2 0x1e7c065884510f6))) (q (q (w 0x24c008864d0f76 0x26e04d88c1003a 0x32e008820b0125 0x189473288691191) (w 0x24bc12884510c32 0xa041578a6901a2 0x34041cd815f197e 0x21ec21c855f026a)) (q (w 0x23440658847003a 0x1ecc4df809b1162 0x26e04980110c9a 0x14a4422809f1051) (w 0xbbc53280570436 0x1b0c00e809706fe 0x19343d989250f7a 0x25e04984f30022)))))))) (q (q (q (q (q (w 0x1ed448a802d0255 0x49a04fc0110c9a 0x21ec09a80eb8abe 0x20ac04f88470213) (w 0xb400e809714f2 0x19343da89150136 0x442dd80110126 0x293c07b881e805b)) (q (w 0x25e049801d010a 0x25c112848110ad 0x7404280cb149e 0xb400885bb0126) (w 0x26e0958844812f 0x10445d8085149e 0xb400e809307d6 0x1d4008402d812e))) (q (q (w 0xb4042882c80eb 0xf9a016c093003a 0x1afc0bc834d01aa 0x24e324830f09c2) (w 0xb441481291055 0xb41678590812f 0x544014886b013f 0x32e0168897003a)) (q (w 0x9b442282e11989 0x44016801d08d6 0x4bc09a8a3d01de 0x57c63b87bd0222) (w 0x740c480110c9a 0x4432586a681ef 0x2b1421c8130824f 0x60410f812b8a96)))) (q (q (q (w 0x544043806f02d2 0x24944df815d0666 0x4ec008864d0f66 0x1be07b8649003a) (w 0x157c008864b1985 0x3fc242801c81ef 0x1be037801d01f2 0x27c03a80571075)) (q (w 0x19343de873b1022 0x29e442b40578022 0x1ed40378057103e 0x19343d989250782) (w 0x57a02bc01109e6 0x20a411582031aca 0x740a8802900ea 0xb432687bd0d86))) (q (q (w 0x14422412f8022 0x83c4144143903e 0x50c03a83c9025e 0x24941e087bd147a) (w 0x4be008864d0f66 0x50e00e813b13d1 0x44326826b0f65 0x4bc00e83c90276)) (q (w 0x420adc4f300de 0xa7a06bc02d01ae 0x142c04382f71a42 0x50c06f86170c1e) (w 0x56c40f80d70fc6 0x15c09786490276 0x1ef43d986c3124a 0x7427980110c9a))))) (q (q (q (q (w 0x86c460405780de 0x1bc2798097000a 0x4432687bd147a 0x152435387be800b) (w 0x14324892f01ee 0x15c09a806f0c96 0x340a002c011003a 0x185c06480010c26)) (q (w 0x3bc0658239112e 0x25c02680df06fa 0xa40b1815f15fe 0x10e409a806f02a2) (w 0x1cec00e805710f6 0x26fc3de86c3147a 0x19343d989250782 0x600884f3005a))) (q (q (w 0x4d46ab831d02b9 0x25e00e855f14b2 0x75c52e84bb150d 0x3266ab82811952) (w 0xfa424f80a705ed 0x43401280c90122 0x24bc31a8097113a 0x43248d5714b2)) (q (w 0x4d443d806f000a 0x602b855f003a 0x1ef451e84b51161 0x4401680010c9a) (w 0x61c1b18352800b 0x11fc28481a50c6a 0x3c565804d0096 0x4ec0ae8649125e)))) (q (q (w 0x1be03d801c80af 0x1ff401881270af1 0x24bc0778ac50a16 0xc600e813b0c92) (w 0x5741b6805700de 0x7442380050276 0xc6c59b406f8002 0x246428482a90c6a)) (q (w 0x3c026804b00ae 0x4ec0ae8649125e 0x14a400e8847000a 0x2344330806f0cf6) (w 0x432687b5122a 0xf8022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,968379479980777525),(1,1491011),(2,7932964742886100213791),(3,100609676443681),(5,86869740339225),(6,139103053660225),(7,5111699592371382880128920969871413),(8,983093),(9,9150287705672744706081),(10,74357129229057800562425988),(11,14631420108),(12,824246153117728854),(14,1245237),(15,8560027915310200061991),(20,548888),(22,434216),(23,139104865665144),(24,623986766647009914224232136757),(25,14362878073),(26,16711983319),(27,7932644944428315090985),(28,1121499673590276148),(29,202317119332397),(30,136353804124185),(31,16913473660),(32,7932919690948250173494),(33,117656066375744),(34,262464748901864310168371920935),(35,468429893161164877),(36,9076667382909312073768),(39,196819158425641),(40,11806208971389683359769),(41,16980123703),(42,1031441972680376372),(43,35726897074884284162439841820382912576),(44,47833118138397),(49,7261365112831313645448668478013480),(50,106113073643544),(51,87421442588724),(52,68723839066129),(54,84121834545192),(55,5111699592371382880128918889144373),(56,9195020328),(57,7748142933344098220675050296901671),(58,468410098931458077),(60,84121834528808),(62,9195003944),(63,84122707042344),(64,136903559970902),(65,127556503347240),(66,10268778536),(67,135254360293526),(68,16980123831),(70,9298276024068662100127),(71,14094753692918695297071),(72,8117535766968072806533),(73,4361193489074380852818412053880872),(74,14765645983),(75,968374535870119989),(76,7261365112831313771562652989317164),(77,6715326480297992044597),(78,64985297295918530541518880),(79,1441187618913427503),(80,1612467893772664910),(81,968380035039068307),(82,95118829191208),(84,999918978473713821),(85,2072663),(86,7600927853712403275920),(87,106114751782952),(88,136904835899432),(89,11806281034482084618249),(90,63639325861878028000476975002999562289),(93,549496333305045033),(94,136904768413748),(95,7464233774709318491421324647710764),(96,68726255444047),(97,76170222387180121214337084),(98,15638241320),(100,302206967649889314748682007057509758664838),(102,1026926830194491492),(103,90718635196456),(105,124829523830946702581252200),(106,100617059360808),(107,468410098931441681),(108,1657381842846228521),(109,19647258425752038678978585),(110,136353804157048),(112,1387141124380139540),(113,262463237744594294381683613717),(114,999917328065290399),(115,262470492037476332793661702193),(116,7932924208294994952351),(117,968383331963216022),(118,1121483172929060888),(119,9798992004),(120,14094924829158537551913),(121,16711860348),(125,84122639949876),(126,86321663205428),(128,86321931657268),(129,84122639835188),(130,12483674284),(131,100616522227752),(132,118208171581593),(133,1121500773102043188),(134,702643465285042229),(135,12953264180),(137,117655797940248),(138,1139531666433499293),(140,98530959567314886861201431),(141,1126020317460029597),(143,1044931881714614312),(144,7563881228883129933956),(145,11437229051169969790983),(146,136347764326464),(148,1396151622304178217),(149,115465624646374788909129832),(150,74357940782199408543555636),(152,1720571877216993350),(155,999917327058460829),(156,7084265880766987141184),(158,792724804889280552),(159,712757),(165,95668719894569),(166,1015895),(167,117655865049152),(169,13245055009138021703689),(171,118211191693471),(172,869299743725125656),(176,968361341596237876),(179,139100905914420),(180,86321931665541),(181,1032478867289171909012273487901),(184,196820836614182),(194,227056131227686),(197,708130115659372115451963482134),(198,13208868674097794826263),(199,932341890560434312),(203,9150611995637341814825),(206,10671562887),(207,1044926384022028328),(208,9150296712871999447073),(219,136904567349288),(227,87421443301508),(228,9799016488),(230,5030621959530304079452301425893496),(237,32040039443471537736613919),(239,2765551049626074235821320283844542405263294496),(247,689131016531509288),(250,968374535735943300),(251,7932807100958975205428),(253,1697925785975382064),(255,89464532510094128935411720),(262,10773132750418941878276),(264,6004316231099598000573751083728900),(266,76171514145712866457354288),(268,125905154768936),(270,95118292983860),(273,125905155432500),(274,139102650900633),(275,90719978160274),(279,71946980553112359830469520481849671702),(283,1121514516997365801),(285,136905706864680),(286,932349587141869713),(288,4612140917726631927833),(289,8560108995502494761000),(292,51177427936561353260139747865660563460),(293,20106723629176317131498320186482860038),(294,12819341489),(295,16913375373),(300,16912449656),(302,124830667641635724461883442),(305,74357534913294642917351574),(307,1396149973036736553),(309,1860104853671182398),(311,25636085819),(312,113949191143601788024184873),(313,1044931881580167208),(315,307041168527758110209454997532),(316,819690320177823768),(317,262470492332633250670230126598),(319,1612345847780466735),(323,562985691240464413),(324,1396198901975277618),(325,9335183005420361007156),(326,968374536339898420),(331,105015642783903),(332,1441255788969713689),(333,16711688232),(336,1067480666646577192),(337,136904567087144),(339,1139511322648936488),(342,1098981675118133300),(345,846760851511083048),(347,13578244847309955776557),(348,75263565195208508578365488),(350,9076766458800164093993),(351,227056130965542),(352,16913186940),(353,292768063391318024),(355,68726255501353),(360,12818817145),(363,59485103004314121641787928000711721000),(364,37783433323410446352719904),(365,1031427681042202664),(372,1031424929914322984),(373,106115556941876),(377,1031430430359216180),(379,16980353230),(386,118210453495967),(387,12282388532),(388,12550823988),(389,1098968479300739124),(390,549498535147077694),(393,202317387661353),(403,103365100077108),(404,604172774547271972480512065576),(405,1098981675118002228),(406,1107989974219931700),(407,9002857882567748780084),(412,13909313444425316622377),(414,117659958976566),(417,57733181580107307199561768),(418,93701048998888912575701033),(419,139102583390224),(424,968374534258720808),(426,37480722248666069948809260),(427,55529699729449),(430,1603338648727339085),(431,4612077867331848757265),(432,195721459179588),(434,616558824106055749874933071924),(436,8560289167526545465384),(439,139104932896983),(440,25636069431),(444,4612163455519401099329),(448,9076694401208206639236),(454,1711436584051908637),(455,262462633392378466706752110620),(456,86321930862632),(457,87421443178548),(459,139104865493112),(461,139103053734087),(464,9076766458802043297844),(466,563009331411771440),(467,118210855846020),(468,1031430428077113396),(469,16712114228),(470,9076766462650870865972),(471,1026875694917255192),(473,562997785868443679),(477,999886538786652223),(489,563016480854548509),(491,968374535332282392),(500,14631444625),(502,16711868540),(505,1441187618040913952),(507,4612077867333123833887),(510,6715326480295240630313),(512,2150170653798176430888464083681311),(516,196820702371878),(520,140750441390181),(521,14765654111),(523,2150158273491089234892741214019623),(524,16711983287),(525,24025825347),(526,1139532216122589270),(534,1459221259950268420),(538,8707894651364148551732),(545,118211392823449),(548,16980549684),(555,824242854582845526),(564,7748766865703437964132135549124652),(567,292764215704674336),(570,68726255304769),(571,1711436586065436741),(572,4612231013363042025538),(573,136352327270425),(585,68726255239228),(600,14429659188),(603,13578406976898957328429),(607,14429905049),(631,1108007568553533587),(635,1612345847579336787),(636,196825936887846),(642,122060220711062),(645,14430101654),(654,126035018123768025208995866),(675,1139536613564719249),(690,207262304362518),(714,11208433799),(716,1062977070777794724),(719,51509734935509093791522631834990166022),(720,16443547700),(725,7181353014),(726,1153057858478383224),(728,4612100385331260686367),(738,1139530566855147724),(745,115461750924706449433526366),(747,86321663098932),(749,104465886683271),(751,93091014645392451370721300),(754,1441187618577653777),(758,37783433336941040001228877),(760,37480722248663321169739820),(762,9076766462650871070879),(793,45634095079446),(795,108210667240146376195432480),(798,134698496884788),(808,117660697682006),(811,553999933133742118),(814,262472003637517751443241058334),(815,1121499673590530100),(823,138546787024920),(834,125358687854692),(837,15053020597939398524959),(838,1139511321575858228),(852,57178967171110),(854,1769950938648330244),(856,136902151168052),(858,1823994134176776196),(865,3547445),(867,1657384043480342607),(868,3481873),(869,1751958533056086060),(874,3449113),(879,1400676662878068774),(882,3547421),(883,136905708339252),(884,549496335922290735),(886,3547423),(888,74357940782199408342237236),(895,3547433),(900,1819512527466643500),(901,1842030525603495980),(902,197366699712534),(904,4612231012263396155458),(911,139102583488540),(916,1896082519909613618),(918,208915598712924),(919,136353804419100),(925,3547457),(927,4612172442924023521305),(930,3252551),(936,14610298737421724516418),(937,549496333506371625),(938,59380406452272),(939,614092010897345122198344368180),(942,25233924137),(947,11437260579116140453913),(953,136353803845657),(959,3416421),(960,3449189),(964,197370726621249),(967,3481959),(968,1098981675117879348),(971,1107986125392363572),(975,3481969),(978,202318260338736),(988,604170053135926692917126078488),(992,120960708763793),(1000,124807187562548),(1005,68726255222832),(1010,74961333785319406343454750),(1015,105562780344361),(1016,2535563672459985595237813312790574),(1017,4464580475936307413023),(1022,1786065),(1028,968361341596360756),(1031,196819359817769),(1043,562985690770694169),(1047,1441187618913247257),(1057,1121500773101920308),(1065,10268745780),(1068,1860043825406730281),(1075,76473007564137370592018456),(1078,66527433572414),(1079,1031422181739896884),(1080,118207768846388),(1081,86321931550772),(1082,1116968032187777040),(1084,139102583504926),(1085,118210788843673),(1090,68726255501372),(1091,84122371399732),(1099,11363487112520941248532),(1102,85771907293237),(1103,135802303840308),(1104,1031424930250530868),(1106,9076897063189559279668),(1130,9150409303414520447096),(1133,562985691710455856),(1134,9150409306713189449780),(1139,1139500876215558196),(1143,1098981673708707892),(1147,139098758209588),(1155,8389599294),(1156,136903627644980),(1161,3383607),(1162,3416445),(1163,4464580475936307404829),(1164,66498963570875804693971084),(1165,109409527988325),(1169,968374535534575763),(1170,3383679),(1174,10330469431197724491784),(1175,135254628819094),(1185,122060220711091),(1190,549496333305045030),(1191,3416405),(1193,25636610142),(1195,1004371444501381182),(1197,25636610110),(1198,209464213676073),(1199,122060220391559),(1204,4612077867332318527519),(1205,549474892828246048),(1206,563017030409093158),(1209,1441187618577842208),(1212,139102583701558),(1218,136353804714048),(1219,9224480056518830080178),(1236,423374103261872160),(1238,68726255485008),(1243,4464580475937246937105),(1244,105563317526592),(1247,3383655),(1258,68727597760574),(1268,84122707067025),(1269,208915598639164),(1270,10268885137),(1281,2398324455052759318560),(1284,1657520384063086637),(1288,1715928636324102166),(1290,32038858784290777862602780),(1293,37782658497103457337729053),(1295,10920927390936103985190),(1302,37783433354935644885319712),(1304,623995532835148849702751412388),(1305,11363433064927097757716),(1310,3547447),(1321,4464580475937112719391),(1324,999917328870596761),(1327,227056131031102),(1330,563016480854868028),(1332,120960709165215),(1334,11437274089914821238809),(1340,229256563433501),(1341,7674534665130284777605),(1350,563009334029303856),(1351,136353804386424),(1353,120960709157063),(1367,1441187618913255455),(1378,118210789040275),(1379,9150553435095270719608),(1388,68726255124518),(1391,68726255222822),(1395,59380406288420),(1399,17181941965),(1407,10268885125),(1416,14094969864054427680815),(1426,1396163717401862163),(1429,196819561521190),(1451,125908511039623),(1454,9297978754048064987190),(1465,1616826354777866278),(1473,1441187618913329184),(1482,136354743525417),(1486,196825936887909),(1500,208915598712892),(1502,9150553421901131186296),(1510,66527702065219),(1517,14020088513049668231213),(1524,118203875909655),(1525,25636094011),(1534,9150553435095270621214),(1536,37782953658532082238308398),(1544,562985691710357536),(1546,23958888510),(1547,122060220588167),(1552,11437274089915626545177),(1556,1612345847780614223),(1566,53881573171255),(1568,16980582646),(1583,262470492037476332793527459884),(1595,10268868743),(1599,9187302805307445731481),(1606,262472003526792244406432153644),(1608,195720318328868),(1612,1396151622304153622),(1616,84122707067015),(1617,562985691710226461),(1618,562985691240456221),(1621,136349643374679),(1627,563017027993190429),(1628,16712007873),(1631,14899970193),(1634,4464580475936307404817),(1636,16980582615),(1653,1387144422915194909),(1659,999917328065290393),(1664,14429708423),(1699,15238406777946870431766),(1701,210014908719159),(1707,122060220588179),(1711,24026603621),(1717,1603340847750127652),(1718,1441187618107940889),(1721,100615985504392),(1723,25636118587),(1729,68726255239216),(1738,1441187619047702569),(1742,1711436585126060123),(1749,1697925787183546445),(1765,1116978479696379925),(1770,112713230516357),(1780,1612345847780401199),(1781,4612140932573126123551),(1793,1112516666678870180),(1799,309517049787010571166598676524),(1803,702645113142878232),(1810,210013029670943),(1811,25636094003),(1826,1139532215585603648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8e00480231231 0x19ec294800f0062 0x2454468866100de 0x24bc008864d0f6a) (w 0x14324813b02ba 0x3e000801d108e 0x355c21c854b0261 0x26fc02b80ef158a)) (q (w 0x4432687b3124a 0x57400785450046 0x1409d8649125e 0xc6000801d108e) (w 0x14025c13b1941 0x15e000801d108e 0x2bbc22786830945 0x2a4c0cd80170ffa))) (q (q (w 0x15c0778ac51246 0x3c2a280230062 0x4ec324892f02ba 0x740008847000a) (w 0x211c0fa8004801f 0x7400780ff0002 0x5aa002c01d0212 0x4742cf866906ea)) (q (w 0xf44091833b0496 0x740a8802905fa 0x19343de8a3d0f6a 0x72007c011005a) (w 0xf4c00840178096 0x8e00080051056 0xbdc077812b0ae1 0x26fc285807b0ffa)))) (q (q (q (w 0x4432687b3124a 0x7409d8649125e 0xc6000802311a2 0x7409d815d002e) (w 0x232c423800f1162 0x5e00080051056 0x3c4385868b0261 0x5440148dd50872)) (q (w 0x3843d98925137e 0x19343de86c31466 0x21c2418023005a 0x3c458813b0c92) (w 0x232c00880051056 0x2272025c01d0002 0x43202bc017000a 0x1924016804b057a))) (q (q (w 0x20ac423800f1162 0x37c00088cb000a 0x15c018801700ae 0x232c423800f1162) (w 0x3e00080051056 0x3bc13380d10775 0x58c0af8aff009a 0x19343de8a3d1162)) (q (w 0x21ec008802d0002 0x3c2af801d026a 0x29ec0538e44802f 0x324015809107d2) (w 0x227446880ef0c6a 0x8c6ab8a59125e 0x157c00b8649012e 0x14007887b026a))))) (q (q (q (q (w 0x442e3801d0002 0x171c0084001805a 0xdc0164005805a 0x22ec04d400f8022) (w 0x1ef451e8345001e 0x89401680110c9a 0x7200bc001003a 0xb42e38017097e)) (q (w 0x29e402040178022 0x21ec075800f1052 0x4d41f5864d0f6a 0x44000801d002e) (w 0x3c4f680ac801f 0x5c09a8443000a 0x53a000c001003a 0x1ef451e833d0252))) (q (q (w 0x4401680010c9a 0x152c7124005827e 0x33141a38545197e 0x1934007c7b3124a) (w 0xb4008814f05c6 0x5e00088f30e3e 0x178426084130ba5 0x1ecc492831301b2)) (q (w 0x4432687bb0f3e 0x8e2a2802d05c6 0x131405981ff0be1 0x8c6bb80d906da) (w 0x1bfc39d80f10626 0x1ecc49289bf0f7a 0x4432687bb0f3e 0x18fc2c0802d05c6)))) (q (q (q (w 0x2542ad85c48047 0x15140008cbf0a8e 0x5c43c8023068e 0x23cc38f8011029e) (w 0x3c38f40178002 0x44000864d05c6 0x225c124400f805a 0xa402f815d01be)) (q (w 0x95c02d86c302a2 0x1bfc50f82e3040a 0x4cc016864d0f7a 0x5c342800f10f2) (w 0x23cc4768011029e 0x5e00e80050002 0x156c07c81210b89 0x32fc4f4809502d2))) (q (q (w 0xd1c2a2801d0002 0x3c43c8133002e 0x23cc002801d0e3e 0x3e0088001029e) (w 0x2fc2ad84830b89 0x19343dd879f197e 0x107400083470022 0xd1c1dc8133047a)) (q (w 0x225c6ca809f10f2 0x1d406b82ff0bbe 0x3c67580f506fa 0x1cec361814f05c6) (w 0x74479864d0f7a 0x40028011005a 0xb8c0fd8c00801f 0x2494047895b077a)))))) (q (q (q (q (q (w 0x14ac3de87b30e76 0xdfc0618a650c9a 0x5440148651118e 0x14008802d003a) (w 0x143c00786730002 0x4401685c70022 0x1594088826a8003 0x412002c3c30f66)) (q (w 0x154409400f815e 0x1f442cb40118002 0x67c12685da802f 0x351a00ec107023e) (w 0x6442640239226 0x30441dc83c90216 0x90a00cc001000e 0x9c2015c0ef00f2))) (q (q (w 0x16f43a9402d8786 0x8c42de86568063 0xa8400b40378062 0x86413985a1053a) (w 0xc24139800f0002 0xbac1d482ad00e2 0x406282190b42 0x31dc44380ee801f)) (q (w 0x89a00bc0010202 0x10600088e70202 0xb8c018860f1405 0x1dc077404b8462) (w 0x13bc077404d80d6 0x15e000821c80ab 0xcba02fc0010655 0x4193406b8002)))) (q (q (q (w 0x1c600080fa80df 0x83203ac0010205 0x41d540778002 0x1ee000844880f3) (w 0xc1a043c0010b41 0x4111408f8002 0x256000863c8123 0x1a3204bc0010cbd)) (q (w 0x4373409b8002 0xe60008038813f 0x59a053c0010d61 0x43ab40ad8002) (w 0x2ce0008796815f 0x1f9205fc0010fa1 0x440440c38002 0x32e000832c8193))) (q (q (w 0x210a068c00104ed 0x442940d78002 0x386000879081bf 0x21c2075c00110dd) (w 0x444f40f58002 0x3e600088a081ef 0x84207dc0010515 0x445240ff8002)) (q (w 0x416000838e8207 0x19a084c00111dd 0x443340678002 0x43600088dc8217) (w 0x285208ec00111ed 0x4484411f8002 0x48e00082f28243 0x10d2093c0010de1))))) (q (q (q (q (w 0x414641298002 0x2f600080bc8257 0x12c2097c0010cdd 0x407e41318002) (w 0x4ce00081f681fb 0xbaa080c0010201 0x42eb413f8002 0x56e00081608287)) (q (w 0x43a0aec0010431 0x41b2410f8002 0x33e00080ce82c3 0x292003c001000d) (w 0x41d040a58002 0x59e000830a82cb 0xba20b4c00105b5 0x4159416b8002))) (q (q (w 0x5ce000839082df 0x4b20bac00110e5 0x4153412d8002 0x5e6000832882ef) (w 0xe4a0bdc0010475 0x415c417d8002 0x606000835082ff 0xeba024c0010091)) (q (w 0x413c41838002 0x600083ac830f 0x59c0628b570055 0x1932015c15d010e) (w 0x380a016c5bf005a 0x27c31280f71462 0x27e0ae80870162 0x71c077807102bd)))) (q (q (q (w 0xa1a038c19d01be 0xce206fc8390026 0x249434c833f17d2 0x1ef451e823102e2) (w 0x211a0c4c7b3137e 0x4520cac85700a6 0x14540c341158a8a 0x66e002864c8333)) (q (w 0x14c085819d8b76 0xdbc40d410b825e 0x42e097810b0056 0x18c421984ef0029) (w 0x165c2cc855f0c4a 0x11e41e885e11002 0x205c001808713aa 0xdb405f8596802b))) (q (q (w 0x16ec00a40bf8bc2 0xac08580c502ba 0x5401a881a802b 0x42e28a80158056) (w 0x11a4390879f0075 0x155461080db08de 0xf0c34b869b0c1e 0x67e08b870d03c2)) (q (w 0xf0c489828904d5 0x1f040c7800c8347 0x25cc43a87fb059a 0x233c08a80130bca) (w 0x13c2006c15100a6 0x34429984251b96 0xb7c073808306d2 0x1ccc2f280510ff6))))))) (q (q (q (q (q (q (w 0x11bc38e8913129e 0x152c2aa8c2101b6 0x1a5c34d860f0cce 0xf0c47e815106e2) (w 0x233c08b863303c2 0x7a041c90500a6 0x17940288a6d10ea 0x20c3ee873b147a)) (q (w 0x7e4828053119e 0x20e26184af016d 0x197404584c50171 0x1fec17381550106) (w 0x44428582f70f82 0x1a6c30786671932 0x244c49286c90d2e 0x20e400987330e72))) (q (q (w 0x7c42a8115001a 0x241402988cf0786 0x4e47e815109e6 0xfac35385ad01bd) (w 0x380a00fc67302a2 0x2ef42778505089e 0x3404121807d0392 0x254c1e8854b10aa)) (q (w 0x574062801312b6 0x42c0db80150006 0x19ec05f867680fb 0x14d403e87d5122a) (w 0x7c467800f1072 0x31408580130cc2 0x6dc0ae8003010e 0x624326400f802a)))) (q (q (q (w 0x4e00785c707a2 0x1eca00ac02d001d 0x21ec326843910b2 0x4c00a880d032a) (w 0x4bc029800f0b8e 0xdc00740158a2a 0xb466488ce805b 0xde00a812f00a6)) (q (w 0xc4161815302e1 0xf0c11885bd0096 0x1d9a01bc037001e 0x12e11883d10dbe) (w 0x25343078b7302e1 0x14c1b788ce80fb 0x5600a803704b2 0x14b426d816d0a39))) (q (q (w 0xc201bc6670a9e 0x13e443d40838cc2 0x22e08788470462 0x8c42af818d0045) (w 0x2a205bc9bf1002 0x18bc31a89430236 0x56c0a1809100d6 0x34042af8087027e)) (q (w 0x22c28a80b68153 0x1d743d989bf0026 0x4e007802d0b8e 0x22e0878035119d) (w 0x22c40d81211019 0x8c08c85ae8117 0x1412011c9bf030a 0x7342ce8bbd089a))))) (q (q (q (q (w 0x94c07f81fd0036 0x189c31280870b02 0x1ad426e84f0816f 0x17602e8061085a) (w 0x3fc05b801b00a9 0x8c37b875f00ba 0x17a43a1874d0dde 0x1c2c38486cb0bc2)) (q (w 0xc2c0838d0cee 0x25341e783cb09e6 0x157c47e86610462 0x14d40a88dcb1a02) (w 0x12c42a80a91072 0x233c007808b0b7a 0x6e0168013002a 0x1f0c50889bf0319))) (q (q (w 0x8c442a855f0036 0x4c04585bd0096 0x31a00dc00f005a 0x1fbc12784d5009a) (w 0x10cc10a8599059a 0x340427780ef0122 0x48442385c90abe 0x16f4025801b0c8a)) (q (w 0x22c00a8673001e 0x42007c02d0026 0x3c009c50f0a2a 0x2154042817c802b) (w 0x3294397401b9036 0x6c0878173119e 0x2ac0a6809f1036 0x8e00a800f0226)))) (q (q (q (w 0xb616080f3005d 0x54007803d0045 0x540168673013e 0x20c0164023801e) (w 0xbe00780150046 0x23c44c2810f1955 0x12e017800f002a 0xecc42380671371)) (q (w 0x12c2e48cb9118e 0x3c00a8023005a 0xac405400f805e 0x3c40684015801e) (w 0x245c4838d95056e 0x8e2e382e30792 0x21ec534839b0119 0x3642608023108a))) (q (q (w 0x26fc492879f1aee 0x1ef43d987bb0e76 0xd445f85c70c9a 0x202c0c383eb1176) (w 0x8a00ac00f002a 0x26fc492879f1aee 0x1ef43d987bb0e76 0x8e45d88bf0c9a)) (q (w 0x1a45ae81330fd9 0x8c66488c111b6 0x61c171880b0792 0x297c03982be8047) (w 0x145445f402b924a 0x5400781b7005f 0x14541b788be8097 0x3c1e48c111182)))))) (q (q (q (q (q (w 0x540f0804b05c6 0xdbc10a8054809b 0x340428a88bf0c8a 0xb8c02688450abe) (w 0x3c02585bd002a 0x22c4090802e8097 0x5600780150096 0x27a017c2e31ad9)) (q (w 0x5419e88bf12f2 0x42400b404b801e 0xff441487ed06da 0x61c405805906be) (w 0xcf401688b7010e 0x3c422804b002a 0x3c00a88b70a22 0x3c038880a802f))) (q (q (w 0x5445b8511002e 0x59c077400f801e 0x3c0ae808701f2 0xd342d883d6802b) (w 0xdb4047881b05a2 0x54324800702d2 0x3ba00bc00f0302 0x5ac04780eb01fa)) (q (w 0x6dc23d402d801e 0x6040248015101a 0x12e00781690c92 0x4bc1eb80b30159) (w 0xdb428a85bb14a6 0x3c324800702d2 0x2b1c0128342809b 0x2b406a80b30696)))) (q (q (q (w 0x574047804d120a 0x3c324816b02d2 0x5470b8016809b 0x5e0078181005a) (w 0xee41a683c917f9 0x1f0c492895b00ab 0x14d4324808f13d6 0x13400b85151072)) (q (w 0xdb40c0802d036e 0x4c00bc00f02d2 0x77c126813c8027 0x3e400a806d020e) (w 0x1c0b4836d02ba 0x5c00988f1001e 0x206c00b803c805b 0x3c1518013005a))) (q (q (w 0x2a3a00bc04b0027 0x4c4c28033021e 0x544dc402d802e 0x2c4024801d118e) (w 0x4c00b802d0c8e 0x4e007815d02d2 0x115c00083b90139 0x1924279800701f2)) (q (w 0x4c2de82e3001e 0xc4c01d8354802b 0x2e0c1f98d770f4a 0x1eec39d89250f3e) (w 0x1c2c087bd0f66 0x4c00785bd05c6 0x18c409483a6802f 0x141c2828d570be6))))) (q (q (q (q (w 0x3c0a3864902ae 0x5c326401d8abe 0x9ea00bc0130b8e 0x8cc18986070912) (w 0x155415f8a5f0f3e 0x26a439987390cce 0xb8c1e48d6d12d6 0x7442a402d8b7a)) (q (w 0x241400a881b005a 0x16ac003801711c6 0x4c007833309e6 0x3e41c08cf6802b) (w 0x5e0078649011e 0x409683b912ae 0x760078649010e 0x1ecc40082d101a5))) (q (q (w 0x171c3ae87f3003a 0x3c00383eb05c6 0x5428a86610026 0xce6518838803b) (w 0x409383b90202 0xfac04380f911aa 0x7400a8649000e 0xee42fa403b801e)) (q (w 0xb8c0168c1110aa 0x4c047803b1036 0x13cc2d58649000e 0x7447180150666) (w 0x4200ac035001e 0x17a00ec015029a 0xfdc397836d0202 0x1c047808700b2)))) (q (q (q (w 0x54008850f1036 0x3a00ec01d001e 0x1dca00ec01d0832 0x74288801d002a) (w 0xb8c60880f2803b 0x5400780070792 0x4200ec01d0026 0x206a00ac0150ee6)) (q (w 0x43442a40358a1e 0x74007881b0a1e 0x5428880150a1e 0x21b200ac00f0832) (w 0x16ec1dc80170a96 0x43c000812d119e 0x3c3248015010e 0x17ac0ed8184802f))) (q (q (w 0x11e43d982291b56 0x19341a589070cc2 0x206c09180650b7a 0x192400b880d1002) (w 0x23c19980110b56 0xa400a8013001e 0xd40878984802f 0x21ea00ec01509e6)) (q (w 0x203407c812d0702 0x443248017060a 0x3c0478087003a 0xf345f54011802a) (w 0x64c0dc895a802f 0x1f0c3728925030a 0x14d42de867b0f9e 0xdb46e5883903b2)))))))) (q (q (q (q (q (q (q (w 0x8a433080af01d6 0xd2c4828149158e 0x48c1cb86490196 0x145446788f110aa) (w 0x4c007808f010e 0x4e0088151002a 0x4c27985150079 0x145400840138022)) (q (w 0x233c06188f0803b 0x6ac00a800f0666 0x42009c01d0026 0x3c20c80130a22) (w 0x3bc02b8296801f 0x23c0a380c9069a 0x3ba008c1810c92 0x152009c11d0136))) (q (q (w 0x1ba00ac649011e 0x760a180ef019e 0x29406780a301dd 0x19140bd40358302) (w 0xf609d81028077 0x250c0a2814300d5 0xd5c40a404b8a0a 0x1aa2026c00f101a)) (q (w 0xb7408f40558462 0x16e411880bb15b2 0x178c4ae8bb90cc2 0xee460a8d6a80af) (w 0x10608e804080b3 0x3d40b18aff03dd 0xf5c059405d826a 0x1d42ca80ee80c3)))) (q (q (q (w 0x4ec01e812d0256 0x1c4426403d8c92 0xcc080815e80cb 0x22fc003813b002a) (w 0x50407d89868067 0x5dc07080ef09c2 0x1ec04786490302 0x3540564067801e)) (q (w 0x5dc005806701d2 0x24c077400b811e 0x1a60c08143158e 0x372039c55f026d) (w 0x43c415407589e6 0x43c46540838ffe 0x43c40d4087902e 0x17040cd408b919e))) (q (q (w 0x205440d880b011b 0x24600781731026 0x2e5402a8023116d 0x24600780910047) (w 0x20c441c808d1051 0x24600780911066 0x3c475819d11f1 0x204c088807e8127)) (q (w 0x26dc00285650fea 0x206a002c5b50c9a 0xf2400281130262 0x202a002c09303ba) (w 0x8c00288b70262 0x2112002c00f0122 0x213c4268855011a 0x1c4002c00f000a))))) (q (q (q (q (w 0x2054046881a8047 0x8e00780231026 0x202c2e0891b10f5 0x8c45c88b7117e) (w 0x11e2002c00f000a 0x1fe2f180238b82 0x18dc015408d9036 0x35cc42683c91412)) (q (w 0xccc2d58007010a 0x1dfc3de873b000a 0x1e7c3d989bf0f6a 0x23ac2e0864d0f76) (w 0x1fcc032402b801e 0x23ac2e0802b05c6 0x3c0028007097e 0xf603d803c8057))) (q (q (w 0xfac01e802b0225 0x2abc030402b800a 0x1c033836d015a 0x357c28240618c92) (w 0x157c00788151026 0xb8c3f983d71002 0x1ecc39d89bf00c2 0x206c2e0864d0f7a)) (q (w 0x1c0158813102a 0xca015c00f000a 0x192400083b9120e 0x1fc08940018666) (w 0xccc2d5802911d6 0x3c015812f000a 0x404688148067 0x16ac015812f0066)))) (q (q (q (w 0x3c01480050666 0x3c02a88b88003 0x192c0988112800b 0x1340bd402b8002) (w 0x19141f5802b1016 0xae000864b0226 0x191409d816504c5 0x124a019c0bd011e)) (q (w 0xd3c1dc81490f72 0x1e2459582290696 0x16cc01f8033102a 0xac04780bd1882) (w 0x192c03c81130c8a 0x32da000c00f0002 0x198445c88330786 0x1454000402b801e))) (q (q (w 0x15540c584f08067 0x117404c80e3084a 0x30f4376822f129e 0x18cc3ee87d5173a) (w 0x67c26a82df0e1a 0x21d40288117105e 0x179442a81a10ff6 0x23f40008151001a)) (q (w 0x8d447c857d04b2 0x3600783c300fa 0x1ccc4928e270345 0x22fc00183c3001a) (w 0xcc47c85b50066 0x2e5402a400d801e 0xcc006800f117e 0xcc00f88be801b)))))) (q (q (q (q (q (w 0x2a006c001001a 0x18a005c0670532 0x15f431b8a091aee 0x24944df87b50efe) (w 0x19343dd879f0f66 0x3bc2188196803f 0x55c68084ef099e 0xfe007855f0c92)) (q (w 0x3bc013802500d5 0x23c680803f09de 0x21541b6855f0c92 0x4005802f1706) (w 0x96404a800d000e 0x16c1a1400b8066 0x444563892d019e 0x20e406a80b30696))) (q (q (w 0x6040338013015a 0xb2009c649011e 0x238c19985ab000e 0x2c39b86d50026) (w 0x34019800104b2 0x21542af80e4804b 0x26fc47c8b9d004a 0x1b540098b950e66)) (q (w 0xcc12c800b0e6e 0x2e0078001001a 0x4403480090039 0x28b41b683851072) (w 0x1c1f58181002a 0x3c47c85e30cc2 0x1ce43cf86008013 0x20e40398855005e)))) (q (q (q (w 0x241718b950e7e 0xcc00788f90bc6 0x26000800d0016 0xb8c413400b8076) (w 0x3c01888b8801b 0xdb40fe804a8023 0x157c57388290872 0x211412084750fb6)) (q (w 0x3400885e306ae 0x198403c800b05c6 0x2e000800907da 0x235c016817f109d) (w 0x16ac01d82e3000e 0x4004800b0666 0x12ac7074001801e 0xb1c20d8379009e))) (q (q (w 0x16cc2be84750f12 0xb8c2f183a5017a 0x4330800705b2 0x2c19985ab0076) (w 0x23c2000c00907da 0x2600080810066 0xb7c1b984a70131 0x1e246c18493061a)) (q (w 0x178c2da857d08ea 0x23b447580090cc2 0x22dc00783c30002 0x1cec00f400b8002) (w 0x23c42e0864d0f7a 0x447688eb0102 0x3c00580070666 0x23b44698022801b))))) (q (q (q (q (w 0x4475800d0bc6 0xe0c16b4011801e 0xee45168d8306e6 0x1e2459582290696) (w 0x23c432385b50afa 0x3433085e30022 0xccc00088ed11d6 0x3c0058007011e)) (q (w 0x1f6c1b68038801b 0x2401988f10032 0x23ac005800d05c6 0x1002000c00f0002) (w 0x2824436801706ba 0x1ed43bf857d1bd2 0x1e7c3d98925137e 0xf442e0864d0f76))) (q (q (w 0x1044238083006e 0xa4029880d00ba 0x19343da812f010e 0x2600781830b82) (w 0x2e044803d1019 0x4bc0458009030e 0x33402988b88013 0x3600788fb1192)) (q (w 0x14540978cc90011 0x1da004c0010086 0x492008c6cb0dde 0x10c1f680010012) (w 0x203c0cc40098002 0x170c32687b3137e 0x26000800d0012 0x3612c8cc90249)))) (q (q (q (w 0x2600080430012 0x10c28a800b025d 0x10c00680090002 0x232c38840098002) (w 0x2e00785bb1192 0x2c08785151029 0x3c00080090006 0x3dc19a825c8017)) (q (w 0x11e41b681fd1176 0x15f45dc84091922 0x24544df800b0bc6 0x19343da87b30efe) (w 0xc33089070b76 0x32400e400b8012 0x14540c1400d827e 0x2322009c00f0002))) (q (q (w 0x5600788f90242 0x400bc03b119d 0x12dc1b880988033 0x21544af800c803b) (w 0x256c4a983d10a96 0x30f4082400d8242 0xd8425b8bb909ce 0x1f643bf89150f3e)) (q (w 0x14d441c800d0faa 0x16d4374857d11fa 0x360908661002a 0x1e043cf8c290039) (w 0x1f243e589bf124a 0x3439689ad0f86 0x16d42be812111fa 0x48445f8001002a))))))) (q (q (q (q (q (w 0x36004800b0032 0x1e6429b86c718bd 0x1cb45ed81050033 0x25b456c8d9d137e) (w 0x203c374895d0796 0x22c405d8231058e 0x178c00186611196 0x6200ec0150b86)) (q (w 0x36744df872d17b6 0x203c02b895d15b2 0x198405d8231058e 0x22fc00cc5c30bc6) (w 0x5400e812111fa 0x4005800d0006 0x2f3423c400b8012 0x2400985e30b82))) (q (q (w 0x3600583330b56 0x9fc21584b70021 0x32442be85b5079a 0x1e043cf895b06c2) (w 0x1f243e589bf124a 0x20e429a872d0f86 0xd4024806f0286 0x60400b81210186)) (q (w 0x178c19985ab0c92 0x3ba008c001002a 0x2ee460b836d0072 0x8dc163895d0a96) (w 0x400a85e3119e 0x9bc70740138022 0x1e643ec84b71622 0x1e2c4df878f0efe)))) (q (q (q (w 0x15f42f186610142 0x1d443a28001002a 0x15545dc872d008e 0x15f4163895d1b3a) (w 0x442e185e30b56 0xccc0618001002a 0x2c009812111c6 0x53a005c00d0012)) (q (w 0x22da006c00b0002 0x23c414d8019014e 0x23ac47688c7001a 0x4004800b11a6) (w 0x260a68001801e 0x37aa005c50f0001 0x360008a1b0322 0x1ab2002c5bd0009))) (q (q (w 0xd842c4875b0042 0x28f43bf84c7164a 0x1f743ea82e70bda 0xf0c6a58d83061a) (w 0x15f406085e30cc2 0x16d40008475087e 0x13c23b87f08023 0x1d5416387db12ba)) (q (w 0x4e45d857d0f12 0x4400781731029 0x5cc40540158012 0x2200ac003002a) (w 0xb7c02240118022 0x1f6c56f83c7077a 0x22ec5ae84750926 0x19cc00a802b0022))))) (q (q (q (q (w 0x2008c0030012 0x4600880158a22 0x198417180030025 0x14000814d0bc6) (w 0x4400283570022 0x26fc27b8728800b 0x2b7c3e187c9066a 0x465dc8493110a)) (q (w 0x4009c5110115 0x221200bc0050016 0x360008553001a 0x16d433080110001) (w 0x4e407640118afa 0x1b40ba8083001a 0x1e4406817902de 0x240c1801106da))) (q (q (w 0x3600a829b001e 0x5c0068511030d 0x3232006c0050002 0xf2c3968bdb008e) (w 0x15f4374895d15b2 0x178c11882c70176 0x40c180870b86 0x198400680050006)) (q (w 0xe00a800f0012 0x22e435284110299 0x1400188bf1162 0xe007800b0002) (w 0x1600580750001 0x1a5454680b50115 0x23f42a98511110a 0x3042f1866111c6)))) (q (q (q (w 0x23e42da80050002 0x6a006c00f0016 0x4005800d0a22 0x15342138416801b) (w 0xb1c23a8ad90eaa 0x1c16c88fd0002 0xb8c1d286610006 0x23e400285e3001a)) (q (w 0x4009800f0016 0x191c0bd40058016 0x213a005c003000a 0x52c56c881518fe) (w 0xee406b834b0452 0x14323808f1822 0x400582e312d2 0x3c00180070012))) (q (q (w 0x582003c0010a22 0xe402f880d02b2 0x2ee4076836d00e2 0x178c163895d0aa6) (w 0x23c00084f30306 0x24001800500f2 0x3600780070016 0x4600180a70009)) (q (w 0x17c0fe805902c1 0x2ee41b680970072 0x13cc006815112ba 0x1403c808f0002) (w 0x23242f1800b0006 0x3c00480070022 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h51 h56 h58 h59 h63 h64 h80 h92 h100 h106 h112 h115
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3919,(R u1 Z3 1),(R u1 Z3 1)⟩,Z896,Z1636,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u100 Z185 100),Z4012,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z3198⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R u57 Z1245 57),Z2214,Z3517⟩,⟨(R Z666 u69 69),Z1514,Z2541,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3941,(R u1 Z45 1),(R u1 Z45 1)⟩,Z928,(R u101 (R u65 Z1703 65) 101),(R u121 Z2934 121)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z3303⟩,⟨Z528,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3577⟩,⟨(R Z718 u80 80),Z1538,(R u51 Z2598 51),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z985 u115 115),(R Z1787 u36 36),(R u121 Z2979 121)⟩,⟨⟨(R Z401 u80 80),Z4063,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1159 85),Z2011,Z3337⟩,⟨Z554,(R Z1367 u59 59),(R u112 Z2369 112),Z3635⟩,⟨Z761,Z1559,(R u56 Z2658 56),Z3868⟩⟩,⟨⟨⟨Z155,Z3985,Z155,Z155⟩,Z1022,(R (R u100 Z1869 100) u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,Z1199,(R u121 Z2106 121),Z3454⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1484 85),(R u112 Z2417 112),Z3708⟩,⟨Z783,Z1591,Z2753,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R Z1654 u92 92),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z261,Z4018,Z261,Z261⟩,(R u85 Z1073 85),(R u37 Z1908 37),Z3205⟩,⟨(R Z508 u106 106),(R u121 Z1268 121),(R Z2220 u108 108),Z3524⟩,⟨Z671,Z1518,(R Z2563 u58 58),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,(R u42 Z1730 42),(R u121 Z2938 121)⟩,⟨⟨Z343,Z4044,Z343,Z343⟩,(R u85 Z1110 85),(R u37 Z1960 37),Z3317⟩,⟨Z534,(R Z1336 u92 92),Z2329,Z3591⟩,⟨(R Z723 u80 80),Z1542,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,Z992,Z1809,(R u121 Z3041 121)⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,(R u85 Z1170 85),(R u112 (R u100 Z2042 100) 112),Z3395⟩,⟨Z558,(R Z1388 u92 92),(R Z2380 u106 106),Z3645⟩,⟨Z767,(R u63 Z1563 63),(R u100 Z2687 100),Z3876⟩⟩,⟨⟨⟨Z173,Z3989,Z173,Z173⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u42 Z469 42),Z4100,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1213,(R u44 (R u42 Z2128 42) 44),Z3462⟩,⟨Z619,(R u85 Z1493 85),(R u112 Z2464 112),Z3716⟩,⟨Z794,(R Z1605 u127 127),(R u56 Z2767 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R (R Z1658 u80 80) u92 92),(R u57 Z2926 57)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z3209⟩,⟨Z512,(R u121 Z1280 121),(R u44 (R u42 Z2227 42) 44),Z3564⟩,⟨Z687,Z1525,Z2580,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u51 Z945 51),(R u100 Z1751 100),(R u121 Z2942 121)⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R u101 Z1985 101),Z3322⟩,⟨Z543,(R Z1340 u92 92),(R u42 Z2346 42),Z3608⟩,⟨Z730,Z1546,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1011 u28 28),(R u100 Z1850 100),Z3089⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,(R u100 Z2050 100),Z3432⟩,⟨Z565,(R Z1392 u92 92),(R u63 Z2399 63),Z3665⟩,⟨(R Z772 u80 80),(R u63 Z1572 63),(R (R Z2695 u115 115) u120 120),Z3880⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3997,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R Z3155 u127 127)⟩,⟨⟨(R u42 Z475 42),Z4130,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1220,(R (R u42 Z2142 42) u58 58),Z3491⟩,⟨(R Z643 u5 5),Z1503,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3735⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,Z2778,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R u37 (R u1 Z1677 1) 37),(R u121 Z2930 121)⟩,⟨⟨(R Z296 u69 69),Z4031,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1102,(R u101 Z1936 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z520,Z1294,(R u37 Z2278 37),Z3570⟩,⟨Z704,Z1532,Z2590,Z3826⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,Z957,Z1765,(R u121 Z2973 121)⟩,⟨⟨Z379,Z4057,Z379,Z379⟩,(R u21 Z1141 21),(R u101 Z1995 101),Z3328⟩,⟨Z547,(R (R Z1363 u28 28) u59 59),(R Z2353 u48 48),Z3617⟩,⟨Z740,Z1553,(R u51 Z2651 51),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1016,(R u100 Z1863 100),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R u57 (R u42 Z2067 42) 57),Z3437⟩,⟨Z593,Z1470,(R u112 Z2409 112),Z3689⟩,⟨Z778,Z1582,(R u37 (R u21 Z2720 21) 37),Z3884⟩⟩,⟨⟨⟨Z181,Z4006,Z181,Z181⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,(R Z1232 u120 120),(R u44 Z2179 44),Z3509⟩,⟨Z650,Z1510,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1630 u64 64),(R Z2802 u120 120),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,Z897,Z1641,(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R u100 Z186 100),Z4013,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1066 85),Z1905,Z3199⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,(R u57 Z1248 57),(R Z2217 u108 108),Z3519⟩,⟨(R Z668 u69 69),Z1515,Z2551,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,Z929,(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121)⟩,⟨⟨Z333,Z4037,Z333,Z333⟩,(R u85 Z1107 85),Z1957,(R u112 Z3306 112)⟩,⟨Z529,(R Z1313 u58 58),(R u101 Z2317 101),Z3578⟩,⟨(R Z719 u80 80),Z1539,(R u51 Z2604 51),Z3832⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z988 u115 115),(R u100 Z1796 100),(R u121 Z2981 121)⟩,⟨⟨(R Z403 u80 80),Z4065,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1166 85),(R u56 Z2021 56),Z3339⟩,⟨Z555,Z1384,(R u112 Z2370 112),Z3641⟩,⟨Z762,(R u63 Z1560 63),(R u56 Z2660 56),Z3873⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,Z1025,(R (R u100 Z1870 100) u108 108),(R u57 Z3111 57)⟩,⟨⟨(R u42 Z463 42),Z4097,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u56 Z1200 56),(R u121 Z2109 121),Z3456⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u85 Z1487 85),Z2421,Z3710⟩,⟨Z785,Z1596,(R u56 Z2764 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R (R Z1655 u80 80) u92 92),(R u57 Z2923 57)⟩,⟨⟨Z262,Z4019,Z262,Z262⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),Z3206⟩,⟨(R Z509 u106 106),(R u121 Z1271 121),(R Z2221 u108 108),Z3525⟩,⟨Z681,Z1519,(R Z2565 u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,Z941,(R u42 Z1732 42),(R u121 Z2939 121)⟩,⟨⟨Z344,Z4045,Z344,Z344⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z3318⟩,⟨Z539,(R Z1337 u92 92),(R u42 Z2335 42),Z3596⟩,⟨Z724,Z1543,(R (R u51 Z2617 51) u55 55),Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,(R Z1817 u115 115),Z3052⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R u100 Z2044 100),Z3401⟩,⟨Z559,(R Z1389 u92 92),Z2382,Z3649⟩,⟨Z768,(R u63 Z1566 63),Z2688,Z3877⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3990,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1037 u92 92),(R u37 Z1882 37),(R u121 Z3137 121)⟩,⟨⟨Z471,Z4125,Z471,Z471⟩,Z1214,(R u44 (R u42 Z2130 42) 44),Z3465⟩,⟨Z621,Z1496,(R u112 Z2469 112),Z3719⟩,⟨Z830,Z1606,(R u56 Z2768 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1659,(R u57 Z2927 57)⟩,⟨⟨Z288,Z4026,Z288,Z288⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z3210⟩,⟨Z513,Z1282,(R u44 Z2233 44),Z3566⟩,⟨Z694,Z1527,Z2583,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u51 Z946 51),(R u100 Z1754 100),(R u121 Z2943 121)⟩,⟨⟨Z371,Z4051,Z371,Z371⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z3323⟩,⟨Z544,Z1341,(R u42 Z2347 42),Z3614⟩,⟨Z731,Z1547,Z2647,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1013 u28 28),(R u100 Z1851 100),(R Z3099 u108 108)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1189 56),(R u112 Z2052 112),Z3433⟩,⟨Z570,Z1393,(R u63 Z2401 63),Z3666⟩,⟨(R Z773 u80 80),(R u63 Z1573 63),Z2700,Z3881⟩⟩,⟨⟨⟨Z178,Z3998,Z178,Z178⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z3158⟩,⟨⟨Z476,Z4131,Z476,Z476⟩,Z1222,Z2170,Z3495⟩,⟨Z645,Z1504,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1627 u28 28),Z2796,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,Z925,(R u37 (R u1 Z1678 1) 37),(R u121 Z2931 121)⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z522,Z1305,(R u37 Z2290 37),Z3572⟩,⟨Z705,Z1533,Z2591,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u51 Z1782 51),(R u121 Z2974 121)⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,(R u85 Z1156 85),(R u101 Z1997 101),Z3331⟩,⟨Z548,(R (R Z1364 u28 28) u59 59),(R u112 Z2358 112),Z3619⟩,⟨Z746,Z1556,(R u56 (R u51 Z2652 51) 56),Z3862⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,Z1018,(R (R u100 Z1865 100) u108 108),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1194,(R u57 (R u42 Z2070 42) 57),Z3439⟩,⟨(R (R Z612 u80 80) u92 92),(R u85 Z1475 85),(R u112 Z2412 112),Z3690⟩,⟨Z779,Z1584,(R u101 (R u85 Z2736 85) 101),Z3885⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4007,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1061 85),(R u101 Z1896 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,Z1235,Z2181,Z3510⟩,⟨Z651,Z1511,Z2488,Z3763⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1631 u28 28) u64 64),(R Z2803 u120 120),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,Z1647,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u100 Z187 100),Z4014,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1068 85),(R u37 Z1906 37),Z3203⟩,⟨⟨Z502,Z4165,Z502,Z502⟩,(R u57 Z1251 57),(R Z2218 u108 108),Z3521⟩,⟨(R Z669 u69 69),Z1516,Z2560,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,Z1712,(R u121 Z2936 121)⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R u85 Z1108 85),Z1958,(R u112 Z3309 112)⟩,⟨Z531,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3579⟩,⟨(R Z720 u80 80),Z1540,(R u51 Z2610 51),Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3965,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u100 Z1798 100),(R u121 Z3028 121)⟩,⟨⟨(R Z404 u80 80),Z4066,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1167 85),(R u56 Z2027 56),Z3341⟩,⟨Z556,Z1385,(R u112 Z2371 112),Z3642⟩,⟨Z763,Z1561,Z2662,Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3987,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1028,(R u37 Z1873 37),(R u57 Z3112 57)⟩,⟨⟨Z465,Z4098,Z465,Z465⟩,(R u56 Z1201 56),(R u44 (R u42 Z2119 42) 44),Z3458⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u85 Z1488 85),Z2426,Z3713⟩,⟨Z789,(R Z1601 u127 127),(R u56 Z2765 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R Z1656 u80 80),(R u57 Z2924 57)⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,Z1076,(R u37 Z1911 37),Z3207⟩,⟨(R Z510 u106 106),(R u121 Z1274 121),Z2222,Z3530⟩,⟨Z683,Z1520,(R Z2567 u58 58),Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 Z943 51),(R Z1735 u36 36),(R u121 Z2940 121)⟩,⟨⟨(R Z348 u69 69),Z4047,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z3319⟩,⟨Z541,(R Z1338 u92 92),(R u42 Z2336 42),Z3598⟩,⟨Z725,Z1544,(R (R u51 Z2618 51) u59 59),Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,Z999,(R u100 Z1847 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z429,Z4074,Z429,Z429⟩,Z1182,(R u112 Z2046 112),Z3408⟩,⟨Z560,(R Z1390 u92 92),(R u63 Z2394 63),Z3651⟩,⟨Z769,(R u63 Z1569 63),(R u100 Z2689 100),Z3878⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z472 42),Z4127,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1216,(R u44 (R u42 Z2132 42) 44),Z3467⟩,⟨Z622,Z1500,(R u112 Z2475 112),Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),Z1608,Z2770,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57)⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨Z515,Z1288,(R u44 (R u42 Z2239 42) 44),Z3568⟩,⟨Z697,Z1529,Z2588,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z954 51),Z1757,(R u121 Z2944 121)⟩,⟨⟨Z372,Z4052,Z372,Z372⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z3325⟩,⟨Z545,Z1352,(R u42 Z2348 42),Z3615⟩,⟨Z736,Z1548,(R u56 (R u51 Z2648 51) 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1014 u28 28),(R u100 Z1854 100),(R Z3100 u92 92)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u112 (R u100 Z2055 100) 112),Z3434⟩,⟨(R u44 Z574 44),(R u21 Z1449 21),(R u63 Z2402 63),Z3668⟩,⟨(R Z774 u80 80),Z1574,(R u37 (R u21 Z2710 21) 37),Z3882⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z3178⟩,⟨⟨(R u42 Z478 42),Z4142,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1230 u120 120),(R u44 Z2175 44),Z3501⟩,⟨Z647,Z1506,(R u112 (R Z2485 u80 80) 112),Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1628 u28 28) u64 64),Z2797,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u101 (R u65 Z1692 65) 101),(R u121 Z2932 121)⟩,⟨⟨Z305,Z4034,Z305,Z305⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨Z524,(R (R Z1310 u28 28) u58 58),Z2299,Z3574⟩,⟨Z715,Z1536,Z2592,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1783,(R u121 Z2976 121)⟩,⟨⟨Z392,Z4060,Z392,Z392⟩,(R u85 Z1157 85),(R u101 Z1999 101),Z3333⟩,⟨Z550,(R (R Z1365 u28 28) u59 59),(R u112 Z2359 112),Z3620⟩,⟨Z747,(R u63 Z1557 63),(R u56 (R u51 Z2654 51) 56),Z3864⟩⟩,⟨⟨⟨Z149,Z3983,Z149,Z149⟩,Z1019,(R (R u100 Z1866 100) u108 108),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R u56 Z1195 56),(R u57 (R u42 Z2074 42) 57),Z3447⟩,⟨(R (R Z613 u80 80) u108 108),(R u85 Z1481 85),(R u112 Z2413 112),Z3694⟩,⟨Z780,Z1585,(R u101 (R u85 Z2745 85) 101),Z3886⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4008,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R Z3182 u64 64)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R u57 Z1239 57),Z2188,Z3512⟩,⟨Z654,Z1512,(R u57 (R u51 Z2490 51) 57),Z3775⟩,⟨Z883,(R (R Z1632 u28 28) u64 64),(R u56 Z2875 56),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R (R Z1653 u80 80) u92 92),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z247,Z4017,Z247,Z247⟩,(R u85 Z1069 85),(R u37 Z1907 37),Z3204⟩,⟨(R Z507 u106 106),(R u121 Z1265 121),(R Z2219 u108 108),Z3522⟩,⟨(R Z670 u69 69),Z1517,(R Z2562 u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u42 Z1729 42),(R u121 Z2937 121)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R (R Z3312 u120 120) u127 127)⟩,⟨Z532,(R Z1335 u92 92),Z2325,Z3589⟩,⟨(R Z721 u80 80),Z1541,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,Z990,(R u100 Z1800 100),(R u121 Z3029 121)⟩,⟨⟨(R Z405 u80 80),Z4069,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1169 85),(R (R Z2033 u36 36) u48 48),Z3351⟩,⟨Z557,Z1386,Z2375,Z3644⟩,⟨Z764,(R u63 Z1562 63),(R u56 Z2665 56),Z3875⟩⟩,⟨⟨⟨Z172,Z3988,Z172,Z172⟩,Z1034,(R u37 Z1875 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u42 Z466 42),Z4099,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u56 Z1202 56),(R u42 Z2122 42),Z3460⟩,⟨Z618,(R u85 Z1490 85),(R Z2434 u127 127),Z3715⟩,⟨Z791,(R Z1603 u127 127),(R u56 Z2766 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R (R Z1657 u80 80) u92 92),(R u57 Z2925 57)⟩,⟨⟨Z285,Z4021,Z285,Z285⟩,(R u21 Z1077 21),(R u37 Z1912 37),Z3208⟩,⟨(R Z511 u106 106),(R u121 Z1277 121),(R u44 (R u42 Z2226 42) 44),Z3563⟩,⟨Z684,Z1521,Z2579,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u100 Z1750 100),(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u37 Z1973 37),Z3321⟩,⟨Z542,Z1339,Z2339,Z3602⟩,⟨Z728,Z1545,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1010 u28 28),(R u100 Z1848 100),Z3083⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u112 (R u100 Z2048 100) 112),Z3427⟩,⟨Z564,(R Z1391 u92 92),(R u63 Z2398 63),Z3663⟩,⟨(R Z771 u80 80),(R u63 Z1571 63),(R u100 Z2693 100),Z3879⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3992,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1039 u92 92),(R u101 Z1889 101),(R u121 Z3150 121)⟩,⟨⟨(R u42 Z474 42),Z4128,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1219,(R u42 Z2135 42),Z3488⟩,⟨(R Z639 u5 5),Z1501,(R u112 (R Z2482 u108 108) 112),Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),Z1609,Z2771,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R u37 (R u1 Z1672 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨Z518,Z1293,Z2276,Z3569⟩,⟨Z702,Z1530,Z2589,Z3823⟩⟩,⟨⟨⟨Z87,Z3956,Z87,Z87⟩,(R u51 Z956 51),(R Z1763 u106 106),(R u121 Z2945 121)⟩,⟨⟨Z378,Z4055,Z378,Z378⟩,(R u21 Z1140 21),(R u101 Z1988 101),Z3327⟩,⟨Z546,Z1355,Z2349,Z3616⟩,⟨Z737,Z1550,(R u51 Z2649 51),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1015 u28 28),(R u100 Z1860 100),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 Z1191 56),Z2064,Z3436⟩,⟨(R Z586 u28 28),(R u21 Z1452 21),(R Z2404 u48 48),Z3670⟩,⟨(R Z775 u80 80),Z1580,(R u37 (R u21 Z2719 21) 37),Z3883⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4002,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u42 Z479 42),Z4143,(R u42 Z479 42),(R u42 Z479 42)⟩,(R Z1231 u120 120),(R u44 Z2177 44),Z3508⟩,⟨Z648,Z1507,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1629 u28 28) u64 64),Z2798,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,(R u101 (R u65 Z1698 65) 101),(R u121 Z2933 121)⟩,⟨⟨Z308,Z4035,Z308,Z308⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R u112 Z3302 112)⟩,⟨Z525,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3575⟩,⟨Z717,Z1537,Z2593,Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3962,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u51 Z1785 51),(R u121 Z2977 121)⟩,⟨⟨(R Z400 u80 80),Z4062,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1158 85),Z2009,Z3335⟩,⟨Z551,(R (R Z1366 u28 28) u59 59),Z2365,Z3632⟩,⟨Z749,Z1558,(R u51 Z2656 51),Z3866⟩⟩,⟨⟨⟨Z153,Z3984,Z153,Z153⟩,Z1021,(R (R u100 Z1868 100) u108 108),Z3105⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R u56 Z1197 56),(R u121 Z2102 121),Z3452⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u85 Z1482 85),(R u112 Z2415 112),Z3707⟩,⟨Z782,Z1587,(R u101 (R u85 Z2746 85) 101),Z3895⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R Z3183 u58 58)⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,(R u57 Z1242 57),(R Z2196 u59 59),Z3515⟩,⟨Z657,Z1513,(R Z2537 u115 115),Z3776⟩,⟨Z894,Z1634,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
