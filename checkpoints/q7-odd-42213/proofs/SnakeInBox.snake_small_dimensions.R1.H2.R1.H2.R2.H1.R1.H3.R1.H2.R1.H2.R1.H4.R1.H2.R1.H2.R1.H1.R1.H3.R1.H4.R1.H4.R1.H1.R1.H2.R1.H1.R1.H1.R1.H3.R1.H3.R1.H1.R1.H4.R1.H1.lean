import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2599970 : Store4 := (node (node (node (node (node (lf 57349) (lf 522450545680990244) (lf 69825498701915) (lf 57349)) (node (lf 46732801122323) (lf 35738356244535) (lf 1007733) (lf 46732801122323)) (node (lf 12684894363) (lf 14631420108) (lf 69827176415294) (lf 12684894363)) (node (lf 96768164659336) (lf 8117540287063797563540) (lf 3309923) (lf 96768164659336))) (node (node (lf 13221798021) (lf 101717107957927) (lf 140202699612375) (lf 13221798021)) (node (lf 117110136316053) (lf 140200686117039) (lf 1126035163149123762) (lf 117110136316053)) (node (lf 999903581619536014) (lf 7449747535) (lf 141304291885248) (lf 999903581619536014)) (node (lf 11879686309) (lf 9076798002144061571270) (lf 1179664) (lf 11879686309))) (node (node (lf 13745036271623) (lf 12819341499) (lf 9445746397716005191888) (lf 13745036271623)) (node (lf 118207768879251) (lf 141300197744817) (lf 2023639) (lf 118207768879251)) (node (lf 12953329809) (lf 53331750412305) (lf 3277079) (lf 12953329809)) (node (lf 7449600047) (lf 4501428942933745877018) (lf 123157516910646) (lf 7449600047))) (node (node (lf 9731956871) (lf 12953559227) (lf 15973531814) (lf 9731956871)) (node (lf 13745371906056) (lf 14295801989) (lf 563017031416119356) (lf 13745371906056)) (node (lf 1351813) (lf 14430150867) (lf 3326251) (lf 1351813)) (node (lf 12953460909) (lf 15101305051) (lf 139652339056726) (lf 12953460909)))) (node (node (node (lf 1204359) (lf 6936804533563976614036) (lf 69825364451415) (lf 1204359)) (node (lf 46732801122309) (lf 69823350956079) (lf 679987) (lf 46732801122309)) (node (lf 990895282853200012) (lf 7315497029) (lf 140204578824383) (lf 990895282853200012)) (node (lf 483373) (lf 9003002018649834291348) (lf 3211631) (lf 483373))) (node (node (lf 4764803079) (lf 9076626847213796245654) (lf 14967038159) (lf 4764803079)) (node (lf 117110136283269) (lf 17114325179) (lf 8389566549) (lf 117110136283269)) (node (lf 53328528744465) (lf 14027448519) (lf 3187075) (lf 53328528744465)) (node (lf 11611185293) (lf 9076798002144061472918) (lf 123155503644696) (lf 11611185293))) (node (node (lf 1677860873) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 1677860873)) (node (lf 100615582834823) (lf 7121298999747529801888) (lf 8523849851) (lf 100615582834823)) (node (lf 12953329817) (lf 6510223377) (lf 3195173) (lf 12953329817)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 116561118134336) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 16980091067) (lf 200118431744044) (lf 927837190414786694)) (node (lf 119307817394313) (lf 14430101703) (lf 141304224768237) (lf 119307817394313)) (node (lf 161631296610310) (lf 14430134419) (lf 3178813) (lf 161631296610310)) (node (lf 3691421747) (lf 123709890928845) (lf 2080894) (lf 3691421747)))) (node (node (node (lf 2483101701) (lf 9002857884217955877012) (lf 140202833862875) (lf 2483101701)) (node (lf 117108257235091) (lf 11732696719070832541742) (lf 2007251) (lf 117108257235091)) (node (lf 12819112087) (lf 14832738501) (lf 9445881521099197104318) (lf 12819112087)) (node (lf 12483674284) (lf 51682885648454) (lf 3187075) (lf 12483674284))) (node (node (lf 10134560903) (lf 12953526455) (lf 1843297) (lf 10134560903)) (node (lf 47830433718279) (lf 17114325167) (lf 16980549845) (lf 47830433718279)) (node (lf 1297089473536073744) (lf 14966972615) (lf 3260675) (lf 1297089473536073744)) (node (lf 15906218125) (lf 123709622509721) (lf 105565196386356) (lf 15906218125))) (node (node (lf 9731907717) (lf 68723570860085) (lf 16376496324) (lf 9731907717)) (node (lf 14429642899) (lf 9445602264933327044768) (lf 17114833147) (lf 14429642899)) (node (lf 15101075617) (lf 123159329734800) (lf 3211559) (lf 15101075617)) (node (lf 16040452239) (lf 68725718605909) (lf 138551351017536) (lf 16040452239))) (node (node (lf 7674638256168252833928) (lf 139101174472877) (lf 139104127393965) (lf 7674638256168252833928)) (node (lf 7969822186296669536392) (lf 117661570228358) (lf 9445872513900345131196) (lf 7969822186296669536392)) (node (lf 12282290311) (lf 51132995510293) (lf 3244363) (lf 12282290311)) (node (lf 12282405043) (lf 15101305037) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 4630814725) (lf 34088551858214) (lf 15101321431) (lf 4630814725)) (node (lf 10268876933) (lf 106115691372719) (lf 2023603) (lf 10268876933)) (node (lf 855771900466610318) (lf 15906480269) (lf 141304359002305) (lf 855771900466610318)) (node (lf 7315267629) (lf 122610110881991) (lf 105562780467216) (lf 7315267629))) (node (node (lf 11208351879) (lf 12416622745) (lf 53332622835744) (lf 11208351879)) (node (lf 10256632912558071889926) (lf 35738289143840) (lf 16443416757) (lf 10256632912558071889926)) (node (lf 1843361) (lf 14966972559) (lf 3178773) (lf 1843361)) (node (lf 4228259887) (lf 123159866687640) (lf 139650057355316) (lf 4228259887))) (node (node (lf 95117487743109) (lf 68723570810925) (lf 134156257886372) (lf 95117487743109)) (node (lf 14429905047) (lf 5704818693) (lf 17114816699) (lf 14429905047)) (node (lf 12148121765) (lf 5704933395) (lf 3195179) (lf 12148121765)) (node (lf 1369121227842879504) (lf 68725718556749) (lf 139652204838996) (lf 1369121227842879504))) (node (node (lf 7748434236364146507923) (lf 16980091061) (lf 17114718415) (lf 7748434236364146507923)) (node (lf 1269907) (lf 43985163288584) (lf 9445872510601273245884) (lf 1269907)) (node (lf 12282290311) (lf 522468140014665748) (lf 3293533) (lf 12282290311)) (node (lf 12282388627) (lf 16980353237) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 155655) (lf 522450545680990228) (lf 53332690001999) (lf 155655)) (node (lf 29138736029701) (lf 69823350956091) (lf 958515) (lf 29138736029701)) (node (lf 846764701211852940) (lf 5436448837) (lf 69826371108926) (lf 846764701211852940)) (node (lf 101166211170440) (lf 9003002018649834406036) (lf 3342691) (lf 101166211170440))) (node (node (lf 1105927) (lf 7010591510958326464662) (lf 14967070935) (lf 1105927)) (node (lf 12147925125) (lf 17114341567) (lf 1024117) (lf 12147925125)) (node (lf 999903581216882830) (lf 6375989319) (lf 141304291655872) (lf 999903581216882830)) (node (lf 12685025453) (lf 8191327264458147414166) (lf 98966247473176) (lf 12685025453))) (node (node (lf 1677795335) (lf 12685107355) (lf 8302034753247350751392) (lf 1677795335)) (node (lf 10268893319) (lf 141300197744801) (lf 2023607) (lf 10268893319)) (node (lf 15100813457) (lf 6510223437) (lf 3293467) (lf 15100813457)) (node (lf 11879702695) (lf 14967087323) (lf 1490998) (lf 11879702695))) (node (node (lf 11745239183) (lf 139101174472891) (lf 16510402726) (lf 11745239183)) (node (lf 17593863946248) (lf 116561924366468) (lf 563017031415988284) (lf 17593863946248)) (node (lf 12148121765) (lf 14698586323) (lf 3178801) (lf 12148121765)) (node (lf 11879686289) (lf 139103053766869) (lf 1835104) (lf 11879686289)))) (node (node (node (lf 9798992004) (lf 9002857885867424759972) (lf 69825364418639) (lf 9798992004)) (node (lf 10182981044251920580612) (lf 69823216705591) (lf 549502932790951986) (lf 10182981044251920580612)) (node (lf 990895282450497676) (lf 7315628109) (lf 9445881521099734106334) (lf 990895282450497676)) (node (lf 163831125229612) (lf 1761367) (lf 3285391) (lf 163831125229612))) (node (node (lf 2617434119) (lf 9076653869361651826838) (lf 17114587351) (lf 2617434119)) (node (lf 1237015) (lf 12819292335) (lf 8389566517) (lf 1237015)) (node (lf 53330676293657) (lf 14966989007) (lf 3195139) (lf 53330676293657)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 1245208) (lf 15906218149))) (node (node (lf 9731907719) (lf 1548349) (lf 9445746396616225063072) (lf 9731907719)) (node (lf 118207768879239) (lf 9445602264933595545776) (lf 8389615675) (lf 118207768879239)) (node (lf 15100813465) (lf 123709085573265) (lf 3227941) (lf 15100813465)) (node (lf 11745419407) (lf 1810525) (lf 117660629778496) (lf 11745419407))) (node (node (lf 44533509398537) (lf 12953559221) (lf 16980484301) (lf 44533509398537)) (node (lf 6789122479188201341064) (lf 118211393151111) (lf 139105067180221) (lf 6789122479188201341064)) (node (lf 12282355879) (lf 14698569875) (lf 3244351) (lf 12282355879)) (node (lf 3959857203) (lf 139103322218709) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 4630585349) (lf 9002857885867424645268) (lf 15101321435) (lf 4630585349)) (node (lf 12147925139) (lf 106115691405495) (lf 2007219) (lf 12147925139)) (node (lf 10403111055) (lf 15906480325) (lf 9445881518900173848766) (lf 10403111055)) (node (lf 1417261) (lf 51682885648406) (lf 3219847) (lf 1417261))) (node (node (lf 11208302727) (lf 106115288719513) (lf 53332690051105) (lf 11208302727)) (node (lf 47832447000599) (lf 1581121) (lf 16980549813) (lf 47832447000599)) (node (lf 1319065) (lf 16040714439) (lf 3293443) (lf 1319065)) (node (lf 8707709976289488437388) (lf 123709622493337) (lf 116560312827956) (lf 8707709976289488437388))) (node (node (lf 10268778629) (lf 35738221977645) (lf 16376496292) (lf 10268778629)) (node (lf 118209782145171) (lf 9445602263833815416992) (lf 16980599003) (lf 118209782145171)) (node (lf 123708011454617) (lf 1728595) (lf 3227943) (lf 123708011454617)) (node (lf 8781505959783715618958) (lf 53332555767885) (lf 139650862661696) (lf 8781505959783715618958))) (node (node (lf 1543675923) (lf 16980123837) (lf 138554371571884) (lf 1543675923)) (node (lf 7969822190145161576584) (lf 581701) (lf 9445872513900345000124) (lf 7969822190145161576584)) (node (lf 1499303) (lf 522468140014780484) (lf 3293515) (lf 1499303)) (node (lf 12550840499) (lf 16980386013) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13221601413) (lf 34088551858198) (lf 140202833862863) (lf 13221601413)) (node (lf 12147957909) (lf 12953575607) (lf 2056403) (lf 12147957909)) (node (lf 999887088542466190) (lf 8707854109071898083468) (lf 141304358772929) (lf 999887088542466190)) (node (lf 4094009381) (lf 135804250415303) (lf 116557896908816) (lf 4094009381))) (node (node (lf 13355835527) (lf 12953526425) (lf 53332488618016) (lf 13355835527)) (node (lf 10256777027746147745798) (lf 35738289045536) (lf 2089207) (lf 10256777027746147745798)) (node (lf 10805780625) (lf 8781650092566125265038) (lf 3227925) (lf 10805780625)) (node (lf 7449485359) (lf 123159866671256) (lf 105565330604086) (lf 7449485359))) (node (node (lf 11611021453) (lf 11658900736126696767532) (lf 16040648871) (lf 11611021453)) (node (lf 118209782145159) (lf 14295867589) (lf 1144052860663316666) (lf 118209782145159)) (node (lf 11611185285) (lf 6107619411) (lf 3244331) (lf 11611185285)) (node (lf 12953460911) (lf 12839366271999406669900) (lf 123159664394326) (lf 12953460911))) (node (node (lf 1220629) (lf 16980091053) (lf 17114718383) (lf 1220629)) (node (lf 1532059) (lf 181425459019852) (lf 2089087) (lf 1532059)) (node (lf 11879637129) (lf 117112149942421) (lf 3211615) (lf 11879637129)) (node (lf 837769598330101906) (lf 16980353229) (lf 837769598330101906) (lf 837769598330101906))))) (node (node (node (node (lf 141838207991812) (lf 522446697188851732) (lf 69825498701911) (lf 141838207991812)) (node (lf 46730922074117) (lf 35738356211759) (lf 1007699) (lf 46730922074117)) (node (lf 990879889287708812) (lf 6241787981) (lf 141304358887647) (lf 990879889287708812)) (node (lf 101166882275464) (lf 9002984002601856041108) (lf 3178861) (lf 101166882275464))) (node (node (lf 1543577607) (lf 9076653869361651925158) (lf 17114587355) (lf 1543577607)) (node (lf 14295408773) (lf 12819325111) (lf 958549) (lf 14295408773)) (node (lf 1318945) (lf 7449731143) (lf 141304157438144) (lf 1318945)) (node (lf 15906250925) (lf 9076798002144061571222) (lf 100065759117336) (lf 15906250925))) (node (node (lf 1140924421) (lf 12550824091) (lf 9445746397716005191840) (lf 1140924421)) (node (lf 12282175639) (lf 141300197728433) (lf 16577650871) (lf 12282175639)) (node (lf 15101075617) (lf 5436448785) (lf 3293473) (lf 15101075617)) (node (lf 12819243183) (lf 14967070875) (lf 138550679928886) (lf 12819243183))) (node (node (lf 11745222791) (lf 12685107381) (lf 135255903748262) (lf 11745222791)) (node (lf 17593863929864) (lf 1630279) (lf 563017030879117372) (lf 17593863929864)) (node (lf 12148056197) (lf 14295916691) (lf 3211569) (lf 12148056197)) (node (lf 12953460881) (lf 14832853205) (lf 139653010145376) (lf 12953460881)))) (node (node (node (lf 1089541) (lf 9002857885867424759956) (lf 12913153249393756520526) (lf 1089541)) (node (lf 10268876947) (lf 69823216672815) (lf 2023669) (lf 10268876947)) (node (lf 990895282853150860) (lf 14027432133) (lf 9445881521099734106302) (lf 990895282853150860)) (node (lf 1433773) (lf 52232641470487) (lf 3342703) (lf 1433773))) (node (node (lf 4765048839) (lf 9076653868811560468630) (lf 17114587343) (lf 4765048839)) (node (lf 30238247673875) (lf 140200551833775) (lf 7852433461) (lf 30238247673875)) (node (lf 53330676293649) (lf 16040730831) (lf 3227907) (lf 53330676293649)) (node (lf 12684992653) (lf 123709622509781) (lf 138548666662936) (lf 12684992653))) (node (node (lf 10268778631) (lf 35738222026805) (lf 2900067) (lf 10268778631)) (node (lf 118209782161559) (lf 9445602264933595545760) (lf 8523833435) (lf 118209782161559)) (node (lf 12953329809) (lf 114912791199888) (lf 3309861) (lf 12953329809)) (node (lf 12819226767) (lf 53332555817045) (lf 123158187999296) (lf 12819226767))) (node (node (lf 6493974569610265067656) (lf 139101174472885) (lf 16980484269) (lf 6493974569610265067656)) (node (lf 7969714099905612644488) (lf 13893165191) (lf 141304224653533) (lf 7969714099905612644488)) (node (lf 11745419399) (lf 981902380739747986) (lf 3277119) (lf 11745419399)) (node (lf 3959873587) (lf 15101305045) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 2483200005) (lf 1499191) (lf 123710025162959) (lf 2483200005)) (node (lf 14295408787) (lf 12953575611) (lf 2056439) (lf 14295408787)) (node (lf 12819062935) (lf 13758931085) (lf 9408965512754617893054) (lf 12819062935)) (node (lf 3288703013) (lf 47834259308566) (lf 98965710602256) (lf 3288703013))) (node (node (lf 13355786375) (lf 12416639129) (lf 53332622934096) (lf 13355786375)) (node (lf 47832446984211) (lf 35738356260897) (lf 2007253) (lf 47832446984211)) (node (lf 1319057) (lf 13893165199) (lf 3326211) (lf 1319057)) (node (lf 1433647) (lf 123159866687700) (lf 123157382692916) (lf 1433647))) (node (node (lf 10268844169) (lf 68723839311925) (lf 15839297700) (lf 10268844169)) (node (lf 12282159239) (lf 1613893) (lf 16980598971) (lf 12282159239)) (node (lf 1351717) (lf 5839167571) (lf 3309863) (lf 1351717)) (node (lf 1450033) (lf 68725987057749) (lf 123159530176596) (lf 1450033))) (node (node (lf 12013756563) (lf 12685058221) (lf 1957999) (lf 12013756563)) (node (lf 7969822190145161560200) (lf 4765294601) (lf 9445872513899808129212) (lf 7969822190145161560200)) (node (lf 1368199) (lf 522468140014780436) (lf 3342667) (lf 1368199)) (node (lf 12148170899) (lf 139103053717709) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 11074183301) (lf 30239925518358) (lf 15101321423) (lf 11074183301)) (node (lf 14295441557) (lf 140200686117047) (lf 2056371) (lf 14295441557)) (node (lf 999903581619568790) (lf 1695823) (lf 141304224555201) (lf 999903581619568790)) (node (lf 7315234853) (lf 118211661586583) (lf 117657408552976) (lf 7315234853))) (node (node (lf 13355901063) (lf 4228358203) (lf 141302345441489) (lf 13355901063)) (node (lf 10256777044238822162438) (lf 35738154827808) (lf 17114783959) (lf 10256777044238822162438)) (node (lf 12953329817) (lf 1712209) (lf 3293461) (lf 12953329817)) (node (lf 4228243495) (lf 6376104027) (lf 116560447045686) (lf 4228243495))) (node (node (lf 13758505101) (lf 11658900734477227950124) (lf 16510730438) (lf 13758505101)) (node (lf 1253401) (lf 117111747289221) (lf 2072701) (lf 1253401)) (node (lf 1417381) (lf 5839151123) (lf 3260715) (lf 1417381)) (node (lf 11879702673) (lf 123709890978005) (lf 1753174) (lf 11879702673))) (node (node (lf 29138736029715) (lf 9298023808194401697964) (lf 16040714415) (lf 29138736029715)) (node (lf 1794203) (lf 1695949) (lf 69827176546398) (lf 1794203)) (node (lf 828759099600830600) (lf 121510599237829) (lf 3318163) (lf 828759099600830600)) (node (lf 1482805) (lf 1826911) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 522450545680875540) (lf 69825498701903) (lf 1106053)) (node (lf 46732801155093) (lf 69823350956087) (lf 1007667) (lf 46732801155093)) (node (lf 990895282853200020) (lf 6241755205) (lf 141304358887615) (lf 990895282853200020)) (node (lf 101166882259080) (lf 9003002017000365523092) (lf 3244397) (lf 101166882259080))) (node (node (lf 2617319431) (lf 9076653869361651925142) (lf 140202699579599) (lf 2617319431)) (node (lf 14295670933) (lf 140200551866551) (lf 958517) (lf 14295670933)) (node (lf 35736342700049) (lf 7449862223) (lf 3162371) (lf 35736342700049)) (node (lf 12684992677) (lf 9076770979996205891734) (lf 105563317338136) (lf 12684992677))) (node (node (lf 1677795333) (lf 16845856923) (lf 9445746397716005126304) (lf 1677795333)) (node (lf 14429659287) (lf 141300197695665) (lf 2056315) (lf 14429659287)) (node (lf 10805780625) (lf 53331750395921) (lf 3178789) (lf 10805780625)) (node (lf 16040468655) (lf 14698569883) (lf 139650191573046) (lf 16040468655))) (node (node (lf 13892968591) (lf 139100906021045) (lf 1941613) (lf 13892968591)) (node (lf 119307280507017) (lf 5839052807) (lf 563013732344234044) (lf 119307280507017)) (node (lf 1368103) (lf 14698602707) (lf 3309873) (lf 1368103)) (node (lf 1466419) (lf 16980353243) (lf 2064508) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 9002839869819446395028) (lf 123710025195735) (lf 1409359877)) (node (lf 99516071190675) (lf 11732696719620923932718) (lf 2056437) (lf 99516071190675)) (node (lf 10805797015) (lf 14832771277) (lf 9445881521099733975230) (lf 10805797015)) (node (lf 1532079) (lf 47834326425623) (lf 3252619) (lf 1532079))) (node (node (lf 9597689991) (lf 12416639157) (lf 9371954918371161194702) (lf 9597689991)) (node (lf 30238247673863) (lf 17114325175) (lf 2072821) (lf 30238247673863)) (node (lf 1297071879269580816) (lf 14027448463) (lf 3252619) (lf 1297071879269580816)) (node (lf 15906349229) (lf 119311441764505) (lf 100067638165556) (lf 15906349229))) (node (node (lf 84122371432581) (lf 68723839311931) (lf 15906414757) (lf 84122371432581)) (node (lf 12282159251) (lf 9445602264933595480224) (lf 8523833403) (lf 12282159251)) (node (lf 15100813457) (lf 123159329751184) (lf 3162407) (lf 15100813457)) (node (lf 16040583343) (lf 68725987057755) (lf 1572928) (lf 16040583343))) (node (node (lf 7674566190327676371080) (lf 12953559213) (lf 15906480301) (lf 7674566190327676371080)) (node (lf 7969822190145161576596) (lf 14430036103) (lf 9445872513900345131228) (lf 7969822190145161576596)) (node (lf 1433767) (lf 1744981) (lf 3195211) (lf 1433767)) (node (lf 3691405331) (lf 139103322218701) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 4630683653) (lf 34638307680279) (lf 140202833862871) (lf 4630683653)) (node (lf 117110136283283) (lf 140200686117051) (lf 2023635) (lf 117110136283283)) (node (lf 12819030159) (lf 15906611405) (lf 141304359002337) (lf 12819030159)) (node (lf 4094042157) (lf 51682885550102) (lf 100065222246416) (lf 4094042157))) (node (node (lf 10134610055) (lf 12953526453) (lf 53332622934048) (lf 10134610055)) (node (lf 47832446984199) (lf 35738289143856) (lf 2007221) (lf 47832446984199)) (node (lf 1581217) (lf 16040845519) (lf 3350935) (lf 1581217)) (node (lf 3288719399) (lf 119311374647448) (lf 1474612) (lf 3288719399))) (node (node (lf 9731940485) (lf 68723839311917) (lf 16376168612) (lf 9731940485)) (node (lf 14429642887) (lf 5704884293) (lf 17114816731) (lf 14429642887)) (node (lf 160531650748420) (lf 6107603027) (lf 3162411) (lf 160531650748420)) (node (lf 35737416605713) (lf 68725987057741) (lf 1736788) (lf 35737416605713))) (node (node (lf 14161240211) (lf 139100905971885) (lf 201218077605934) (lf 14161240211)) (node (lf 155035032051730) (lf 565257) (lf 9335178535360133824700) (lf 155035032051730)) (node (lf 12282355879) (lf 522464291522641940) (lf 3277139) (lf 12282355879)) (node (lf 12550856883) (lf 14832804045) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 13221666949) (lf 34088551759894) (lf 17114603743) (lf 13221666949)) (node (lf 117108257235077) (lf 12953575599) (lf 1728691) (lf 117108257235077)) (node (lf 999903581619568782) (lf 6376005711) (lf 141304291885280) (lf 999903581619568782)) (node (lf 7315365933) (lf 122609976533143) (lf 123154966773776) (lf 7315365933))) (node (node (lf 1122313) (lf 4094124083) (lf 141302345441441) (lf 1122313)) (node (lf 10268893331) (lf 106115691323553) (lf 17114783927) (lf 10268893331)) (node (lf 15100813465) (lf 6510223439) (lf 3211543) (lf 15100813465)) (node (lf 7449468967) (lf 6376087635) (lf 117659958689846) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 106115557187765) (lf 16510730406) (lf 918828891648401540)) (node (lf 17593863946260) (lf 13758931077) (lf 563017031416119388) (lf 17593863946260)) (node (lf 1482917) (lf 12470404365078758055954) (lf 3309867) (lf 1482917)) (node (lf 106114751783057) (lf 139103322218715) (lf 138552827412566) (lf 106114751783057))) (node (node (lf 46730922074131) (lf 1564735) (lf 139654017433774) (lf 46730922074131)) (node (lf 14698111123) (lf 1794253) (lf 69827176546366) (lf 14698111123)) (node (lf 101166882275492) (lf 9003002018649834406084) (lf 3228003) (lf 101166882275492)) (node (lf 270245118056103956) (lf 53332690034775) (lf 270245118056103956) (lf 270245118056103956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88e11184990455 0x82610484930425 0xe4a109c4c90a01 0x6a4081422b86aa) (w 0xa840c841a9834e 0x12142804297852e 0x13e424784f48bd7 0x12b4043820289eb)) (q (w 0x109c1d044f983d2 0x126422f45ed897a 0xdec0af82108bdf 0x126c285437b893e) (w 0x121c10d45f1892e 0x107420983008be7 0x17de24483928beb 0xe061c484910701))) (q (q (w 0xdd21c4c1e90435 0x12f41d245f986aa 0x17f626484e28bf7 0x2fc2ffc0c30015) (w 0xe8c24b83a88c03 0xa5414f81908747 0x8ec09e80f2852b 0x134428c84f28753)) (q (w 0x15be2c9856e8c07 0x1112302c4d109e5 0x4fc07646078a36 0x4fc1d485cc8c13) (w 0xabc11143a981e6 0x12fc15782268c17 0x8ec11a85ba8c1b 0x169411885a68c1f)))) (q (q (q (w 0x132427e460f8c1e 0x184e0f482048c23 0xe4430ac48509f9 0xde625283788c2f) (w 0x140230cc4d109e1 0x145c302461b850e 0x2e629f80b88c0b 0x3aa30ec1330231)) (q (w 0x7840c8461f8266 0x188e25386128c43 0x7fa312c1330235 0x16ca0ffc2070906) (w 0x15ca103c4b30962 0x62c17d855f0afa 0x25c0fa820c8907 0xf2c12584f28c4f))) (q (q (w 0x62c29b85608c53 0x18ae1b083828ac3 0x88a316c4bf044d 0xd541bb462f82e2) (w 0x9e425984f28c63 0x18d626a81908c67 0x18de1fc84b10705 0x13ca0d0c1a10321)) (q (w 0xa1c15d46398922 0x18f607c80788c77 0x88a31fc09503f2 0xa9c0c8464182d6) (w 0x190e2528630854f 0x191624b849f0451 0xdda323c4d30791 0x157c0c546498912))))) (q (q (q (q (w 0x192e07e811a8abf 0x3fe1b580ff0791 0x3d21b5c2870431 0xf14217464d8132) (w 0xf1609081190662 0x11dc17d856f0b11 0x142e268850a8c9f 0x11ca328c58f0a59)) (q (w 0x194e22884570356 0x9de13382770321 0xbec00286510ae1 0x19560f482008ca3) (w 0xf2232bc4050721 0x114a32cc0fd07ce 0x7a410c465b88d6 0x9a413d81908cbb))) (q (q (w 0x14d629b85348cbf 0x114229bc1f70941 0x642330c37305aa 0x132426f466383ee) (w 0x199e143865c8ccb 0x642334c4d30941 0x2cc1cb466b89b2 0x19be13782948cdb)) (q (w 0x19c609b82d305a2 0x14b6297852d0009 0xb3a297c4a909c5 0x4720e4c1c90386) (w 0x954297467381f6 0x19d605580de8a5f 0x89a184c30909bd 0x82a113c1770cc6)))) (q (q (q (w 0x5bc0c8467783e2 0x184e04386128cf3 0x95433dc4870405 0x62a297c4a90a5e) (w 0x15c417d455b8ab6 0x9d413281908ae3 0xdcc24284e284cb 0x109407e83c88cfb)) (q (w 0x21c102467f89ae 0x1d40fd4681895a 0x7ee236845280eb 0x12341c4870a01) (w 0xe5a293c5290a4e 0x2bc07145298156 0x5060a082c88d0b 0x1432343c0fd0601))) (q (q (w 0x4dc0e4468989a2 0x7a410e41c984e6 0x1ec1e583828d17 0x1a3e17084568d1b) (w 0x392080c1010245 0x3e408341238106 0x18f604a863c8d23 0x1ba31fc3650c7d)) (q (w 0x1ec077404f809e 0x1a4e1b083a480df 0x91e12382450941 0x15be17d856f0af5) (w 0x9f2027c057009d 0x72c034427d8486 0x1a5605583948af7 0x48408e83350d0d)))))) (q (q (q (q (q (w 0x11ec0c846978bea 0x105620a83a08d33 0x131414e84170a1d 0x98413781908d37) (w 0x1a7620f850e84c3 0x119234fc33308fd 0x8a2350c47505ca 0x26c10446a38156)) (q (w 0x1a9625185fc8137 0x922353c47509f9 0xa7411246a981f6 0xeb434946ab897e) (w 0x1a6e28d869a8d27 0x682356c0fb020d 0xd423141a1838a 0x14d629a80048d5f))) (q (q (w 0x1ac6125827f0599 0xa9a359c0630241 0x59410742a7855a 0xe4235bc4b70d6b) (w 0x105c2fd46b985ca 0x1aee1f583828bf7 0x1af613882630321 0x144628884950a25)) (q (w 0x1d201cc0390af5 0x12b43094075848a 0x144e257865a848b 0x13a0fdc4af03f5) (w 0x12d4347404f828e 0x89e2618226828f 0x122bdc1390d2d 0x14ac00245338a66)))) (q (q (q (w 0x1629880048a57 0x62a298c5570315 0x15740c545578ab2 0x15662b982fa8317) (w 0xd7a17dc57505f5 0x15fc226435f8aee 0x15ce2c1844c8abb 0x153a226c5810899)) (q (w 0x1644298454f8b22 0x15262c985488a63 0x155a295c5930a55 0x163c29d45578b26) (w 0x152e2c7854a8a77 0x15722a9c58f0aa5 0x162c002455d8b1e 0x62e2c5818a800b))) (q (q (w 0x150a29ec57d0a79 0x15f42a245438afa 0x15d62be85788a8b 0x1562299c57d0a65) (w 0x89c11145598afa 0xdee248837a844f 0xf2c273846708b1 0x118a2bbc4b50702)) (q (w 0x15f60b985798986 0x18b22bfc1e90405 0x5cc22f4581854e 0x162e14c82d08b07) (w 0xd5e1ac83570ca1 0x18d22c7c6490405 0x164627a84f3034a 0x9722c9c4d10a1d))))) (q (q (q (q (w 0x14b212ec5310ad2 0x13341e04613815a 0x142a080bc8783 0x13360f986a8817b) (w 0x134c21183670cb1 0xda406880788c5b 0x1e604980f903ea 0x2b431ac1ef0435)) (q (w 0x194609286748c93 0xf361e68401086d 0xde232cc4bd0b25 0xa8c2e3465b8032) (w 0x122410d46758536 0x10ac15186588d1f 0x4d42cc46598a32 0x1a5e1fc84f68b33))) (q (q (w 0x1662354c4870431 0x2bc3094599826e 0x1afe14d82d08c27 0x1b06147818b0ad9) (w 0x132c27146c3847a 0x6e40dd84fe8d8b 0x6e40db86a90d8f 0x1b2615785928d53)) (q (w 0x1b2e0dc81b7043d 0x1b3626280d90459 0x1b3e108849d09e5 0xa0c267c4cf0a01) (w 0x17a428c85ce8da3 0x1b3a36ac5e70da7 0xd841c346cf8966 0x10e419084fc8daf)))) (q (q (q (w 0xa0c15c46d9880e 0x86010800a8db7 0x143a36ec1770459 0xcfc21c46df8a4a) (w 0xd8405383868dc3 0x1b9613f85008dc7 0x1b6a373c4070a01 0xa2415d46db849e)) (q (w 0xa462b682908dd3 0x15c22b6c4d509ed 0x1832375c4070802 0xccc28a460d81b2) (w 0x1bbe1a3843a8ddb 0x2a378c3490871 0xda400546f3812e 0x186030806c86d3))) (q (q (w 0x602365c6cb0575 0x75c15e46f5807e 0x1bde12a84e083af 0xf4198839f05e1) (w 0x1bee1b684a08df3 0xe0237ec3fd0721 0xcc35746ff87d6 0x1c0628c86888d5f)) (q (w 0x13da381c0ab0455 0xfe4301470588da 0xeb4315470784e6 0x1ade05186b68c57) (w 0x1932384c0b30729 0x7d4010470b80a6 0x37a010c209041a 0x841c3470d8256))))))) (q (q (q (q (q (q (w 0x122a010c0a704d6 0x744090470f83d2 0x1c4e13984f28e23 0xe9a38ac15f0411) (w 0x9cc27a43a78982 0x123624686028e2f 0x1c660af82370411 0x13c234bc4b10d2d)) (q (w 0x11b425784d104e2 0x1c7625886ba8e37 0xe161c183110709 0xe9230dc4c90c35) (w 0xeaa38fc3a1007a 0x4e4222472181ae 0x1c9602480e28e47 0x80a30dc4050c35))) (q (q (w 0x87a393c1e90956 0xbac1d5472982ce 0x1cae14a82c885d7 0x11ca31cc49b0c71) (w 0x103c323472d8362 0x1cbe14382b68c8f 0x86a383c4b10e0d 0x1cce0f48731850e)) (q (w 0x80239ac1af08e5 0x55422a473784aa 0x1cee1b383a48e73 0x8b239ec14b01dd) (w 0xa74111473f855e 0xfac258837e8e83 0x1d0e0b9822886ff 0x1d160f884b7041d)))) (q (q (q (w 0x12dc0af808f041d 0x83e25f873e811f 0x1cfe117815f0e89 0x13323a3c5f70439) (w 0xbbc1b444cd8552 0xda626083a3074a 0x82a1d1c1c708fd 0x18823a4c15f03e6)) (q (w 0x130c112474b83b6 0x1d3e1aa83948e9b 0x14da3a8c4bb08b9 0x197c2b645378986) (w 0x22429a456d8322 0xf5433e47538102 0xf7c1b386468cfb 0x2cc2fb821a8c8f))) (q (q (w 0x1d5612081908bef 0x1d5e27984ef035e 0x1d6604383f90bad 0x3ba3adc0c50445) (w 0x78c0c0475d876a 0x55a3afc05102b6 0x139a3b0c55b0a96 0x1d8e12c8201033a)) (q (w 0x2dc10e802d0729 0x12e405486b48ecb 0x1d9e0bb845e8d6b 0xe4a3b4c4a50bf1) (w 0x58c0fd46158c2a 0x1db609e82cc8ed7 0x17e23b7c31305c5 0x12ec287477187aa))))) (q (q (q (q (w 0x1cae09e872a8ee7 0x8dc25b825f0e91 0x117c19982f084bf 0x7dc11247758afa) (w 0x1de61fc84f28eef 0x1de23b6c23b0ed9 0xcac225477989a2 0x1d9e26187668897)) (q (w 0x1dee1cb86a10c29 0x101426182230156 0x1dfe09582bc8efb 0xd8425883ad0d75) (w 0x3f426d84a08d77 0x1e0603d862289b7 0x1c6a18cc3190e59 0x12e4371471b8a32))) (q (q (w 0x1cb625b87488dc7 0x163a047c239011d 0x12e4010458f895a 0x1b7e25d86de8043) (w 0xd3e1a882fd069d 0x15fa047c1f5011d 0xc540844351894e 0x129c101457f8622)) (q (w 0x14d42b9848a8e93 0x84c17380b5042e 0x12a416c83910726 0xd54254837306aa) (w 0x1e0e28b850a842f 0x1b223c2c3b70889 0x8fc10c46c9897e 0x2cc070423f847a)))) (q (q (q (w 0x134428c87728f0f 0x1340b881828ee7 0x2a605486f28f13 0x7be05a81ef0439) (w 0x1bce1ec830906e5 0x1e2e1d9815301e9 0x16823c6c47b08c1 0x1e3e1e5843b0692)) (q (w 0x11923c8c47b0a29 0x111234cc4bb0d32 0x8c4111444b8896 0xa8c34e47938536) (w 0xd7e1df835e8f2b 0x1d520ebc12703ad 0x41408381cd035a 0x2ea0d6c11d0c4a))) (q (q (w 0x2ee10d82190056 0x120a0e6c5f309fd 0x1b221dfc4090816 0xc1421b45f38a2e) (w 0xcfc24143058872 0x14cc2aa81688c4b 0x1d56299855e8aab 0x15323cbc5ef0451)) (q (w 0x4323ccc1570a66 0x1e623cdc1b1035e 0x1e661008203002a 0x1e760d781a5059d) (w 0xa4205cc52b0171 0x8bc33b42918316 0x1e7e17784628cef 0x1e8620183ff0ae1)))))) (q (q (q (q (q (w 0x88c2c0816b0cc5 0x1606153851482d7 0x1ad2331c4c30e85 0x2cc10d46b5845e) (w 0x130c2c1474383d2 0x1e9601a82f08f47 0x15c23d3c2e508c1 0xbbc39047a98aba)) (q (w 0x1eae17884648e43 0x85e2648405042d 0x1e2a3d6c08701c1 0xb94294478b813e) (w 0x130c2328529845a 0x87424487088f5f 0x1ece04c80ea8f63 0x1c023dac0b50725))) (q (q (w 0x32417847018976 0x1a0e34182188f6f 0x1a3e059868f0e11 0x1ee62a8819b0aad) (w 0x88a3adc2350eb5 0x4ac15d47bb81b2 0x1efe06682228f7b 0x7fa3e0c4c909c1)) (q (w 0xa6c3dd47c382aa 0x1f1e20284348f8b 0x19b23e4c0870b1d 0xd5c1ba466d880a) (w 0x80216bc2d705b2 0xeb422142d983d6 0x16123e5c3ed0832 0x33c31e45858a62)))) (q (q (q (w 0x8aa31ec36503f2 0xa8c28a47cd8166 0xb5432147cf897a 0xa401387b08fa3) (w 0xee431b40298166 0x1f4e2ab85508f63 0x5a2349c0d90d25 0x79c3a447d38fa6)) (q (w 0x131434947498496 0xa24141855e8d27 0x128c1aa86f28507 0x14741f987168de7) (w 0x14c42b4825a8e2f 0x15a616a863084b7 0x1892318c0530f65 0xd0c21d4625879e))) (q (q (w 0xf5c377434387ae 0x1ece140855a8ddf 0x1605d80050a81 0x18422a0c41f0be5) (w 0x102c1c88325864a 0x14741f987848817 0xa8c3b945f382a2 0xe5417a80e08ee7)) (q (w 0x1a2217ac35506ee 0x1a2625d847b0562 0xb4a3a0c2330e81 0x118a3c2c26d0a3a) (w 0xa2c26747d582f2 0x11662368458899f 0x15c23ebc4bf0459 0xb623ecc3d907a2))))) (q (q (q (q (w 0x1cc05c42d984a2 0x12ec23d87828173 0x2d605a86348f07 0x18d62d887730b71) (w 0x1dce05b82e70729 0x88a3b4c3d50ed1 0xa142af47db81aa 0x1f7e09b85ce8fbb)) (q (w 0x1d923f0c51b0bc5 0x1d4e3a9876583d2 0x115a34ac2e50d29 0x5aa3f1c15f096e) (w 0x1d2c16447e5855e 0xb423f4c2950fcf 0x5740c342d18e96 0x1d2a3f5c23b0e56))) (q (q (w 0x1d2a3c2c78504be 0x1fb616982cd0526 0x98c35e874b0b15 0xac40c8458b8fda) (w 0x7dc08782488fdb 0x1d4a087c16b0322 0x954273416b86aa 0x1fbe24382008ea7)) (q (w 0x1fc62d480870b69 0x16da3f9c7ef09c5 0x1e423fac5ab010e 0x120a3c8c4bb0562) (w 0x2ac3a747f784a6 0x197c0ee806c8ff3 0x15c082810d0226 0x10602080e28227)))) (q (q (q (w 0xbd2317c0c90c5d 0x64217ac4a50166 0x41c02d87fb81f6 0x55a3fec65f021a) (w 0x2043cc47ff8a8e 0x12dc0af86769003 0xaac15281909007 0x8c40a8858a854b)) (q (w 0x1f9e07d87e6900b 0xb2c0ed81e1021d 0x69c27a410f853a 0xb2e07c81ac834f) (w 0x197a403c5170bcd 0x12bc302846302de 0x642404c4bb07e6 0x7c433142938526))) (q (q (w 0x197c35681909017 0x20360de81688d5b 0x41a407c1ef016a 0xdc08e47e78fce) (w 0x3ec3f44037823e 0x1fa414a80368fd3 0x1f6e0b887da806f 0xb2a402c51d1009)) (q (w 0x78414a42cb817e 0xb4e3b682d31023 0x1d72149c2990525 0x35400542998e06) (w 0x21429a4703819e 0x994108453580fe 0x19dc0ac82a48ebb 0x1a7c2c1467784ee)))))))) (q (q (q (q (q (q (q (w 0x8023b6c4c30afa 0x19cc0c84813833a 0x1b1c15b4815854a 0x1a7c1558710902f) (w 0x55a388c57d08be 0x2ac10748198336 0x1cf6062873c9037 0x61240ec69f08bd)) (q (w 0x5740fd481f8f4a 0x64433584cc9043 0x26e13c809a899b 0x642411c46d0321) (w 0x70c13b872d03f6 0x85a0e1c183030e 0x134005421787aa 0x11ca412c0530e5b))) (q (q (w 0x114a413c4530626 0x57c0e148298ede 0x114c00f876e8387 0xfc4180401f88ae) (w 0x12a41b9476f87c2 0x20ae13985b086e7 0x1c8a392c1270e49 0x7c38c482d87e6)) (q (w 0x205e14488168e33 0x1182417c04301c1 0x11e4178483188ea 0x163e00c858e9067) (w 0x4563f38115020d 0xde0f082c5006d 0x78416287e90211 0x8740de86c2858b)))) (q (q (q (w 0x16162c284688fcf 0x1dde3a582c10eed 0x8b2339c2a90ce5 0x20de3b688358556) (w 0x12b42fc483982e6 0xb9437e45f9810e 0x20ee20f87228dfb 0xb12418c2e51061)) (q (w 0x10bc17f83e700be 0xdc3f4861d0672 0x1fac0f081e50582 0xde0a4863104e6) (w 0x20e2160c1dd0321 0xa043ee42c58986 0x98c14a82d0885f 0x98e09e82d304e2))) (q (q (w 0x8c42c584d1021d 0xb463148202821f 0xb4e03a80f90df5 0x4dc33888110599) (w 0x18c63dc81688c53 0x164a37dc71b052d 0x1436268850d066e 0x1c3a1e1c3c30601)) (q (w 0x7441e2470f895a 0x98e11d82628e37 0x117a380c47b0e01 0x19e40bf47b988f6) (w 0x97c0af88210e96 0x98e13185aa84bf 0xa6201bc0c3006d 0x30e1c5836f011a))))) (q (q (q (q (w 0x30c005804d006d 0x14641c581490e16 0x1b5428e85e3080a 0xed42d5823b09ba) (w 0xe2c1b782630a3a 0x30e0e38766806f 0x1c02131c81d08c5 0xa6635e8271052e)) (q (w 0x17bc0c8871b08c5 0x1902110c1f70442 0x16ba328c58b0ca2 0x206427c45af85ea) (w 0xc5c1e14701848a 0x180c30c850f0a1a 0x134425d84af0df6 0x21c17a43178b8e))) (q (q (w 0x5542b484568787 0x12942dc8245095e 0xf2c246850e848b 0x13443a185f904fe) (w 0xdc1fe82450b6e 0x8c41498650848b 0x1f3420287f0891b 0x123217ac0dd05ea)) (q (w 0x13ec2e1876d1042 0xdc2db80870786 0x30c23e881e8787 0x8c43b687a302e6) (w 0xbd42e180c38afa 0xdc1c583c30a3a 0x57c38c42f589f6 0x9b4259836f0787)))) (q (q (q (w 0x9143e642f585ea 0xbd436a85b7010e 0x17a2122c03709ba 0x1b541228317021e) (w 0x170a122c4dd05ea 0x9c435e84f9091a 0x16dc04382450496 0x137417a86d5006e)) (q (w 0x12cc13683c2806f 0x1ee201bc36f006e 0x91625d81910cf2 0x1e5a01bc0370b9d) (w 0xf9c27b42f58986 0x59c418431789a6 0x123615487ec8787 0x1b72081c1b10205))) (q (q (w 0xa9411341b1854a 0x15a415282208ad3 0x15a606280f28443 0x13ba2fcc4d51045) (w 0x13d2277c46b07f6 0x17e632f84f30bf2 0x7ea301c1771069 0x17e20d3c46d034e)) (q (w 0x11ec3b341fb87e6 0x17602e831a8c33 0x69c2fc82210361 0x180a0d8c4c3095e) (w 0xf1c1b642218986 0x7dc29b824900ee 0x1940e887aa80ef 0x7c435a406580ce)))))) (q (q (q (q (q (w 0x92611a862e80cf 0x1e2218dc22f1015 0x146c3ca43c7846a 0x18be25186648c07) (w 0x13ba328c1390f95 0x12fc2c044ef895e 0x199626084628b03 0x1e12132c2650999)) (q (w 0x12ac37b44cd846e 0x1b5625587528d6b 0x17e22c5c2310b15 0x12bc0fd45f9895e) (w 0x19f6254867c83f7 0x1dda36ec4ab0ec5 0x72c03242c7858e 0x6b609981ac80cb))) (q (q (w 0x43a001c003101d 0x4dc08a410f8a32 0x72e04682ca822b 0x44a12fc23704bd) (w 0x1e0c3ab4113826a 0xca422e42cb8b26 0x49c02480e48b27 0xb4e07e82d28def)) (q (w 0x1bee0b984c30e21 0x1c2e24a849d0459 0x12bc235857f08a1 0xa9435988148e23) (w 0x119437c85808d67 0x6440bb847b045a 0x1de15384bf00ee 0x1c521a5c34b088d)))) (q (q (q (w 0x7dc03b427784ee 0x16062aa866680ef 0x19ea18bc3170601 0xf0c281467b856a) (w 0x1a0e20286570d06 0xc5a03bc0770321 0x12bc32f807708da 0x198203bc61909a2)) (q (w 0xc5e25783cb09da 0x89a276c2870d05 0x118c0e782e50ff2 0x198626181770ece) (w 0x118a37cc2350fc9 0x195e261865705ca 0x9120d6c07b0359 0x5cc153874d03ee))) (q (q (w 0x1c660e7876c8e2b 0x5cc261822d00ee 0x1de2be87a30666 0x7dc10282450b71) (w 0x554235807703ce 0x2ac32b845708a2 0xe2c321874f05aa 0x12bc252835506de)) (q (w 0x15f4172882102e6 0x1db203bc7f50bc6 0x8d441086610e2a 0x170a03bc0770cc3) (w 0x16bc2d147158c46 0xb5422b81550e2a 0x1dc25787f50c86 0x115c0aa87148b47))))) (q (q (q (q (w 0x12bc2d7c64305aa 0xc0238ac0770b6e 0x1c4418b83e70a1a 0xb4c1548269020e) (w 0x17a425d82450266 0x9a641084af06de 0x6260c4824d0f31 0x15cc38784c704d1)) (q (w 0xe2c2e184ed02d6 0x129401b807706aa 0x178c38a807b0b46 0x1c6411640778b6e) (w 0x81412581e70c0a 0xf2c22b815503fe 0xd54321837505aa 0x5cc26187a3095e))) (q (q (w 0x15f4172874f0156 0x198403b87f5094a 0x12bc2d7816b8b6e 0x9142c085e884d3) (w 0x52c356818f036a 0x170c3fa876507e6 0x5ac410807706aa 0x224040807b006e)) (q (w 0xc0203bc5b704d2 0x1f443f1416b8822 0x63c132426980ee 0x170c27685e9048a) (w 0x1cfc41083550bc6 0x9a401b807700f6 0x1ec39f85c28553 0x17a40f3873085a7)))) (q (q (q (w 0xb9413c88090422 0xd542d580b30e12 0x1ec01b815f095e 0x9a4154807705a6) (w 0x8e441281c2806f 0xde03b8037011e 0xae203bc0b10725 0xd9431b42698506)) (q (w 0x101431a42a9812a 0x77c2c842d387fa 0x8b20efc273059e 0x80c149817703ce) (w 0x130c12582710d7a 0xf8c1fa830084e3 0x15c052810c862f 0x6021f1c63f0016))) (q (q (w 0x7140c843f58746 0x13cc24e8836838b 0x1dd2286c1730986 0x5fa2c0c1730986) (w 0xafc14984f10356 0x8c43318223093a 0x1fda0d5c58b02e6 0x17ac10186d90512)) (q (w 0xc14244848506b6 0x129c20286570da2 0x79c16884368513 0x1344364820f07fa) (w 0x37c05582890bb2 0x17542e484a70256 0x1bd215fc0370b66 0x75615e80e503aa))))))) (q (q (q (q (q (q (w 0x4ac15a84ff0bc9 0x73c38580ab01be 0x117c2be84750d3e 0x130c1fc84f3098e) (w 0x5cc15f877902e6 0x15f434a850c856b 0x12241fc84f309a2 0x5cc15f82b50406)) (q (w 0x14438142b5894e 0x197c0ee82210302 0x75409581270b3e 0x80c0ff81e702aa) (w 0x5cc25382b50496 0x752110c5cf0b6e 0x69434b41d58f86 0x81412281550302))) (q (q (w 0x13440b981e703ee 0x75215ac173041e 0xfc2eb82b50496 0x4ac06f80e50156) (w 0xad20eac173094e 0x37c07280ab007e 0xad435783e2857f 0x44a15ac3f90986)) (q (w 0xad438180a500a2 0xafc09281270b3e 0x122437e42b587f2 0x197c10187910f1a) (w 0x7542ea82b50496 0x13440b98037094e 0xad60b0814683ab 0x88429181d50b6d)))) (q (q (q (w 0x11842f7852883ab 0x17ac27e827f08ea 0x130c2028657090a 0x17340b986d3057f) (w 0x17620eac22103aa 0x4ac14480df1036 0x12c410385d50b92 0x5cc01b81d50926)) (q (w 0x55419983f483ab 0x79c2f782050afa 0xfc162822182e6 0x37c07280ab094e) (w 0x88435785808513 0x129c16282218986 0x3ec16042d18716 0x15c00e81090302))) (q (q (w 0x166c005875f0226 0x42615a800a803b 0x5cc00e80cf01aa 0x7606780d507e6) (w 0xb9423081c70cbd 0x12240aa83950302 0x74125820303fe 0xb4405580e1007e)) (q (w 0x762538173006e 0x72067c7190f45 0x15041448125024e 0x760ea85cf0b6e) (w 0x756204835b0781 0x198c13884930355 0x8c425380df0156 0x3820d5c58b024a))))) (q (q (q (q (w 0x61401f82210d46 0x129c0d58519058e 0x6ae11881730986 0x16e2087c299021d) (w 0xe2c0d585b5057e 0x74087880502e6 0x145c20f82ca803b 0x170a087c4d10976)) (q (w 0x8b200ec5ab003a 0xafa0d5c2a703ee 0x7ac101422182e6 0xa26261877a84e3) (w 0xa3414580290c61 0x86c10e878706a2 0xa605981e90c46 0x73423a87a70d1d))) (q (q (w 0x73605987290166 0xb062d88299850e 0x10c31840298052 0x1e1c1a8823d037a) (w 0x7a4311821b043a 0xfcc087423d8166 0x81c059870d0b6a 0x8f42d885b9006e)) (q (w 0x77a014c01d0052 0x15520efc3eb0a3a 0x1d1c1c982c786ba 0xa340ef85b505a6) (w 0x4942ca81cd04fe 0x37c02180470092 0xa415980b30f0e 0x7411e82070b66)))) (q (q (q (w 0x1c1c2dc41cd806e 0xdc11e85b3039a 0x185200ec029003a 0xa633687470786) (w 0xb1a0e6c0950d21 0x17dc3a38393051a 0x2cc01441df8166 0x1fec08f4029880a)) (q (w 0x47e196832b03a6 0xa1c20285eb09d9 0x7600e85aa840f 0xb1e20285eb0d05) (w 0x874165c02d072d 0xf437d42d1816e 0x170c169c57d0b02 0xccc180432b89f6))) (q (q (w 0x19e416d846308be 0x126c26a84d3070e 0xcaa1e0c4b1092a 0xff41c5832b8272) (w 0x143408081b08787 0x1db4067870303a2 0x17041fc82b50f46 0x13ec1c583fd0786)) (q (w 0x1a9c3d740cf8962 0x131c372849d098e 0xb9423a86168203 0x17d20d8c57d0f46) (w 0x69c19583c109de 0xe2c00e807b07d6 0x69c0d885c0834f 0xb6c18040cf819e)))))) (q (q (q (q (q (w 0x7461db882c834f 0x404195c4ef0601 0x7441fe841d0826 0x16f42ea81730716) (w 0x170a067c037019e 0xb4a067c0cf0442 0xff409c84fb0716 0x13ec29185c30362)) (q (w 0x4543c941b1819e 0x9cc1fc81730462 0x1ec01b85d50b82 0x6c4067851d003a) (w 0xa4c161879a822b 0x8c4080877d0d2e 0xfe4139840502e6 0x4542eb85c300f6))) (q (q (w 0x6c4067801d006e 0x2cc39985ce819f 0xbe2080c0cf0582 0x17cc258838705aa) (w 0x14741f98447067a 0x4543d885d4822b 0x19b41cb812507fa 0x9c016835301c6)) (q (w 0xdc1c585550eca 0xa340f480b3043a 0x1f4041807b0e86 0x33e00e80cf0202) (w 0x2cc3a382cb03bd 0x33e06785b68203 0x155208ac6890bf1 0x1dcc3a1821d050a)))) (q (q (q (w 0x1d6408785e28363 0x7406784b10bd2 0x145c1f9883a821f 0x43c2ec85d5076e) (w 0x43e06780370716 0x17a207fc0ff0601 0x44c2d040cf819e 0x38c005803f0092)) (q (w 0x5cc10780ab01aa 0x1c1c1fc85cf0256 0xee431b849f0552 0x33c03d84310716) (w 0x6c201fc01d021e 0x173c2e180b303d2 0x18dc1a9807d0106 0xe2c03d84310772))) (q (q (w 0x18c15881d28227 0x6c623d816f03ba 0x44a0e8c1350ffa 0x740878707007e) (w 0x16dc01b85d7019e 0xd6c1c9401d8b56 0x149c29c808a807f 0x43e1ae87b4819f)) (q (w 0xe4a089c1350ff9 0x2e606780b906ba 0xe420e8c3f903a1 0x27400e41dd8d42) (w 0x17ac0ee850283bf 0xecc029860883bb 0x2c02686088583 0xecc38e83650582))))) (q (q (q (q (w 0x11720efc1df003a 0x110c1868301065a 0xe4c1ca83fd05ca 0x1bfc05583eb027e) (w 0x1c741b18353092e 0x77c00e83b3013a 0x5cc3ad41df8bc6 0xa4e14982268583)) (q (w 0x170a161c0370bad 0x8861108207840e 0xb2e25883f90e25 0x69c1bf849b0655) (w 0xc36145855e85a7 0x33a195c2791055 0x70423b410f821e 0x12142f5835d89fa))) (q (q (w 0x13c2ff812086cb 0x168408982b100c6 0x4cc0e5833d0692 0xc04235805c809f) (w 0x13c2168425034e 0x13e04e83f9067a 0x1fac0c2816f0d79 0x168202ec05503ca)) (q (w 0x1682027c349009e 0x10e411d834900ba 0x10142f4405d803a 0x1762e7870700ba) (w 0x1ab2027c04f0871 0x1e4404e813307f2 0x13c1fe882109a2 0x81c2f4404f803a)))) (q (q (q (w 0x173a027c04f00ba 0x1cb40e1405d84be 0x16ac031c239011e 0x7cc1bd84a08387) (w 0x134425d824504ce 0xa425885e90397 0x1f8c15a876b0386 0x1faa014c04f0b86)) (q (w 0x11ac02f805503ca 0x9cc1e0810d0d2e 0x20842e783f9013a 0x49402e82b5003a) (w 0x7442d0404f8052 0x17411085e880bb 0xa4027812d013a 0xa4027812b0b56))) (q (q (w 0x7415282488053 0x2084178803d0636 0xa43d1857d0666 0xd8c33f40298716) (w 0x17606a822c809f 0x2c320809704ed 0x8bc03387db0e06 0x19c155867680cf)) (q (w 0x5aa033c5c10962 0x7ac0c4416b8836 0x1760bc805c8313 0x842039c073019d) (w 0x77a067c4f7089e 0x70e01485cd04be 0x72a0e8c02903bd 0xa6403341cb8962))))))))) (q (q (q (q (q (q (q (q (w 0x18c2d481cb0bca 0x20840e181d10fc6 0x602014c029056a 0x64435785ef038e) (w 0x9e406740638cf2 0x7cc031800a80cf 0x19a031c49903ea 0xa425883eb0782)) (q (w 0x7440af87e300c6 0x74405382b51042 0x76429885628053 0x19e09686f080c7) (w 0x126c385845b0755 0x33e25f850f0a22 0x1a20e1c4670d69 0x47430e8339005e))) (q (q (w 0xf7c391402f81ce 0x71e235871681cf 0x139a073c40f01cd 0x13a0e5c4e50902) (w 0xba43a8404f87ca 0x20c41c841d188f2 0x3c06f41df8c22 0x1344291400f81c6)) (q (w 0x2e2103c4f509ee 0xf3c17d40b9821e 0x940098356821f 0x37c072837906ea) (w 0x12e4053862a8443 0x7b401387548493 0x86c10f800f01c6 0x16f20f6c6490d96)))) (q (q (q (w 0xbd210fc5bf006e 0x6340bb8227039e 0x121c0e1845482ef 0x9540ff820302aa) (w 0x89e25187368387 0x103212fc3b10891 0x22400242678ade 0xdd2002c1e90102)) (q (w 0x105c12f427786b2 0xf74222425f8a36 0x9261f682488533 0x14cc1ad840900ed) (w 0x20c043807d07b6 0x36435940778aea 0x1fc0428532854b 0xaae0a9860680ff))) (q (q (w 0x89a17ac4850729 0xcdc1d0431b83d2 0x38a19ec4c108ba 0x10521abc0430056) (w 0xaf21adc4c105d2 0x1a120cfc19f0332 0x1040ec43758086 0x155c29985650162)) (q (w 0xaf415c81b90abe 0x41413e810c8083 0x9f63f3821a8163 0xe0a1bdc423034d) (w 0x9b439a437f87ca 0xe5604c80ec8727 0xda406b80d10015 0x91e12384da8743))))) (q (q (q (q (w 0xf0606c84c50755 0xcb419485f10bd9 0xd761ae85008653 0x10d209ac1350549) (w 0xe9a152c407067e 0x34c114433f85de 0xe921d3c4c503f2 0x128c3e043c38982)) (q (w 0x12d417086d687b7 0x7b60cb81ec87c7 0x143c3ab81cf0a15 0x35c17543eb89a2) (w 0xe641cd851481af 0xe660e7847e85d7 0x6e00d831505c5 0x68e12081a30389))) (q (q (w 0x48c04180110c45 0xbc419886ec8247 0x5940a3800a838b 0xbbc3ea41478016) (w 0xd9c33441658986 0x176261805c8483 0xc5604980a30015 0x58e25b816308b1)) (q (w 0x8b625085090459 0x642198c1a708a1 0x115c30c815d0356 0x5741e341ab8986) (w 0x12d4198439b8df2 0x12d40d381aa8663 0x114c0ae8244878f 0x6ac116831303ee)))) (q (q (q (w 0x83a0d5c7a30986 0xf1c1b681ab0926 0xc040bc82ef007a 0x193a0d5c00b02f3) (w 0x13fc0dd8327077a 0x1ad418582b70a02 0x128c12a85fd0992 0x6860fb81a08377)) (q (w 0x1282107c4d90489 0x189421c422d896a 0x872182c305086e 0xfaa1b6c21b101a) (w 0xef61f984af0a2e 0x95c15b819909c1 0x84c0e08610856f 0xfae25c8626878f))) (q (q (w 0x97a1fac4190d25 0x109c194425f82a6 0xcf6174833c8653 0x1172206c4ab0fe5) (w 0xcbc08f440f8986 0x12943e881c2823f 0x10342338738865f 0x95416a83710daa)) (q (w 0xc643cd80b086e3 0x75e12b81d6881b 0x111c220813f076d 0x16040048178882b) (w 0x5e617f82fd0afa 0xa5e3f082970a1d 0x57424782270b9e 0x89e22a845102aa)))))) (q (q (q (q (q (w 0x1ec3fa814b0819 0x83c14b85cf065e 0x12ec218822708de 0x170c0f483f10bce) (w 0xdc3f185b702f2 0x1d94400420f8716 0x64c13a85b703d2 0x4341258243048a)) (q (w 0x190c03d8139020a 0xc442e18355094a 0xdbc10782d50036 0x5e620f838b02f2) (w 0x190a107c6b90af9 0xbcc07e83e1035a 0x107c0bc85ab0602 0x2ac172875108f2))) (q (q (w 0x170c3e683910456 0xd320d6c355041e 0x141c2228415029e 0xf8432984930fae) (w 0xe6c18082e3076e 0x160401e8333000e 0x53e2be81730f46 0xbc4180803b0c95)) (q (w 0x28c25b875c8077 0x86400585b703ce 0x46c0b380f90cba 0x11e419a82ed08be) (w 0x1234158815d0076 0x2ac09c857b04fe 0x170c25d82e50e9e 0x5e40d683fd029e)))) (q (q (q (w 0xee1c5836f006e 0x12dc08dc3150eb9 0x197410c85b703ce 0x574343811d04fe) (w 0x46a107c673048a 0x7a42db84b702be 0x2ac107411b83ce 0x11e408d821d0272)) (q (w 0x1d440b3817502de 0x53c2e1803b08c6 0x12ec0bc81ad07fa 0xee01b836f0716) (w 0x15643ec80f703a9 0xa2c226855d0a86 0x7bc08d82190916 0xd54252816702de))) (q (q (w 0xe2c2c085c30992 0x122a07bc0370bce 0x57c413414f8f52 0x16dc0c684b70fc6) (w 0x10240a781e90236 0x16042e180f703be 0x132437984a50716 0xd5401b85e70816)) (q (w 0x1f8c0af882881ef 0x354162411b896e 0x53c0f381e90b86 0x77c204811b0b6e) (w 0x102c07b800702ea 0x179c2f484c90de6 0xd54252803706de 0x67432a40078076))))) (q (q (q (q (w 0xee251825907b6 0x39407180af0a69 0xfcc13c810c81ef 0x12f420b871e8237) (w 0x5e61918324829f 0x676190831f0c21 0xa620d6c65f0d2d 0xf841e441d58826)) (q (w 0x71434c40fd81fa 0xf41e241c5893a 0xccc03281cf05e2 0xb5c1bc41df8d3e) (w 0x83e20283c683df 0xf6a113c2dd0701 0x12d4229422b833e 0x91625787048487))) (q (q (w 0x9d60c8866b0a6d 0x1452067c0d9019d 0x149214bc3ab08b6 0xa14298429989a2) (w 0xb5e057882e858b 0x31c1d080530729 0x9b613685b685cb 0x143a176c3070611)) (q (w 0x3b2179c4bb09ae 0xa143d9405580aa 0x152c29e808b016a 0x2d600a81570a9a) (w 0x89a05cc2d10171 0x32c19f40ed87d2 0x29404a800a844f 0x12b40438770812b)))) (q (q (q (w 0xbf60aa8780850b 0xb0a07ec41301f9 0x108439d42c38052 0xce408c42ff897a) (w 0x34c0054119823a 0xc411140d381b6 0x12d436b40318066 0xc1e16d847281b7)) (q (w 0x6a422981af0205 0x6a616f83008207 0xbca0d7c4870d69 0x95c2b042df8822) (w 0x6be0d7820284af 0xbce01b87690bcd 0x25e0fa80970421 0xe5a01fc3ff007d))) (q (q (w 0x22a108c0b705ce 0xac002408b8006 0x1ccc3338205000b 0xb9e25681e9050e) (w 0x7a410d80050431 0xda4065800a800b 0x86c06083688437 0xc261b1837e8437)) (q (w 0x1a1c08280570699 0x172401b85ca80af 0x118c0ef845e820b 0xf9c1fd830083bf) (w 0x1f4c0da82628623 0x1242cc416782ce 0x126159812501ca 0x1382092c2550e4d))))))) (q (q (q (q (q (q (w 0xc7e25582591026 0xb120e1c2d50385 0x9ac2db42c58502 0x11c04180e084d7) (w 0x3861158282808f 0x16da115c2490b6d 0x100c37040a7814e 0x7d60fa85b68493)) (q (w 0x1fba190c3cf086d 0x67c15e86b5032a 0xca20cfc253094e 0x16da191c25f0a36) (w 0x82c2db415982b2 0x83610685b68417 0x16da050c0a10b6d 0x28c2db42098412))) (q (q (w 0x24e04985b68147 0x16da192c4b30b6d 0x12dc2db43298972 0x8de11b85b6865f) (w 0x16da11cc2390b6d 0x7c42db422f845e 0x7ce0f985b683e3 0x16da0afc15f0b6d)) (q (w 0x18cc2db427984f2 0x1d60fe8074866b 0x16da03cc0790b6d 0x1b3c2db43398dc6) (w 0xd5635b85b6867f 0x16da010c0210b6d 0x23c2db43698e8a 0x2a605485b6811f)))) (q (q (q (w 0x16da1bfc1fd0fe1 0x9942db43818fc6 0xe460fe87f484cb 0x16da1cac8030b6d) (w 0x26c2db439b899a 0x760fe801c8137 0x16da058c1fd0161 0xfac2db43938726)) (q (w 0x51e0a385b6876f 0x16da18ac3150b6d 0x7f4206416382c6 0x46e08d85b683fb) (w 0x1a0204bc0970b6d 0x4c00883770912 0x84c19382668027 0x7fa109c4c909fe))) (q (q (w 0xc02044c0890b1e 0x1442133c3e507ee 0xa6625d85150532 0xc9e26c81f30941) (w 0x6ba127c24f04ad 0xdc2f341af8956 0x3f61b380fc84af 0xb961d8841905c9)) (q (w 0x105c12f830f0555 0x1ad4185846884bf 0xaae12a84ab09c6 0x1ffa187c6d90905) (w 0xdc433e42c5858a 0xdc61ea852f04aa 0x7060df81c10cb9 0xe021e2c1f30d31))))) (q (q (q (q (w 0x180430f42e185c2 0x284047882505c2 0x20c2028100811f 0x40625184de8143) (w 0xc3a070c0e10571 0xf5c1e781990db6 0x1ad40958817057a 0x128c26482550bfa)) (q (w 0xb8620083208333 0x1f220e0c1c109fd 0x95425480870386 0x3f626b80fc8387) (w 0x12187c1950ca9 0xac1c44005810e 0xc0c110402b8cba 0xc74180422186f2))) (q (q (w 0xf2c1f783df03de 0xde01b85dc83df 0x1772181c41d0695 0xdc2eb431d8052) (w 0x7243a5811e806f 0x111c236818f053e 0x10741f9871703f6 0x90208fc51d028a)) (q (w 0xc020e4c64700ea 0x12bc26081c9038e 0xde01b811f042a 0xc741d680e705a5) (w 0xde08f851d006e 0xe6a073c32d0b25 0x18da01bc037028a 0xac3e9411f8936)))) (q (q (q (w 0x70614681c0838f 0x138a0e4c21704ad 0xb142d341fb8d1a 0x92c13780890caa) (w 0xa1c0dd40898326 0x9061ce87d6842f 0x9be05680af0a4d 0x1a2c3d6802706d9)) (q (w 0x1c042a3854f04de 0xa3401d830c804f 0x117c419846284df 0xa7e16185dc851b) (w 0x4061b984850201 0x9a162c1c30bad 0xe430e402783d2 0x1ba201cc1330232))) (q (q (w 0xbec070824f0d8e 0x4b437782e10ab2 0x9ac10440e18992 0x123c24e820c8233) (w 0x12ac0fd8726849f 0x8ce11987be83f7 0x1ca169c3b10645 0xf641094073802a)) (q (w 0xa410f421387a2 0xca404b421f8b7e 0xb861428256812f 0x97a16cc4ab05b1) (w 0x50c181425f8762 0x6be12a81ae8607 0xba146c4bb0519 0x12ec14b402f81d2)))))) (q (q (q (q (q (w 0x4e042801281d3 0x21615d81ed0571 0x9a20f6c2fd08ad 0x18a134c12703ae) (w 0x129413b40638d8e 0xb4023855484ef 0x6060ae8180852f 0x8d402983a70015)) (q (w 0x78c028807085fb 0x8c4305407180b2 0x1c4034430d82e6 0x10f4177800b0242) (w 0xe941e0843f0666 0x1b7c34e851504ea 0x124c24f81f90f22 0xabc26187d70e16))) (q (q (w 0x11ec14c406982e6 0x8c435540718562 0x29c08c412182e6 0xac6029878a8233) (w 0x2ac111827f03b9 0x77626181730512 0xb64101801502ad 0x15242ab825103d6)) (q (w 0xa260b0817e83d7 0xc02190c15b02f9 0x5742b6432387ba 0xcb6257846b0a26) (w 0x32606481710e81 0x136026823b0751 0x61217ec17305f9 0x61611182290342)))) (q (q (q (w 0xc820d0c15f06d1 0x9d400581e100a6 0x5cc249849f03f2 0x14e11d81210192) (w 0x5e00c80170c45 0x71200cc25104e1 0x3240b9818d031e 0xa7425d80530242)) (q (w 0x12e02580608193 0x61a030c1850305 0x5b4019819102b2 0x136423d86208067) (w 0x5b62878511059e 0x97c18082a305bd 0xe14191418585a6 0x180a054c0a90706))) (q (q (w 0x63625d8121093a 0x6ca019c03302fd 0x16e0ae805b03c6 0x33e21582af019d) (w 0x55e0ab854b0b0d 0x145c1de84ef02d5 0x55c155415d89a2 0x7840ed826482af)) (q (w 0x9ac15181370592 0xa8c0b6418f846e 0x13e4043824b0092 0x6ce0a4864c8093) (w 0x6ba067c525019d 0xb620e2c0190b0a 0x20c14884cb02ae 0x15940ec86ef038a))))) (q (q (q (q (w 0x1dfc15c81b903d6 0x954095819f094e 0x17741b8825682af 0x11b402d41c58bc6) (w 0x67c21986dc80b7 0x540f480b50172 0x114a05ac1250636 0x5020cfc467065e)) (q (w 0x1c2ee414183ca 0x18b419683008453 0x173c1b885e70622 0x178c0e8842b00e2) (w 0x1820e2c5cf038a 0x5cc066823505fa 0x127c120425f82ca 0x12bc41082a704ea))) (q (q (w 0x9060b985790c32 0x115a12bc2570bb9 0x17ec17f84910352 0xec410d8161018e) (w 0x224015879882c3 0x6c058810d0326 0x2040aa81fd08aa 0x49418d825500f6)) (q (w 0x5743b785ad0272 0x129425d85a503d2 0x71420b8161038a 0x7bc08a408983a2) (w 0x70c00088070bce 0x21c25285c3004e 0x17742e781c50112 0x1a2044c1c5000e)))) (q (q (q (w 0x105c044824101b2 0x71400385dd038a 0x8c40b987ba80d3 0x22603485c3053a) (w 0x1454175839f01e5 0xb240f0817b0cd6 0x11740b782610476 0x2c60a484bb08be)) (q (w 0x43603486590bcd 0x14140c880c70ce5 0x98416482cd03c2 0x52411d80b108f6) (w 0x196c01340b18546 0x2c42d583910d02 0xf5404481e900d2 0x95c044c5e3021a))) (q (q (w 0x15f401e828c8163 0x8c40b9829d0446 0x43604480690b86 0x3bc07a80bf1049) (w 0xbcc09e807b017f 0x178c11d83b50bba 0x177414285aa81eb 0xdfc11e85da822b)) (q (w 0x43407a81150b52 0x22603480890162 0x1a6a058c51b0309 0x8a42e18121093a) (w 0x16aa07ac0690112 0x105c07a80490162 0x22411484bb0a36 0x1cd4104404980d2)))))))) (q (q (q (q (q (q (q (w 0x114c22b801f0626 0x402034c15f065e 0x114c22b846705aa 0x642044c15f065e) (w 0x10841b3832700e2 0x20840e885130602 0x12419284bb02be 0x1ac15d40718bce)) (q (w 0xbec2ac80f7085e 0x1ae1a3812b0682 0x1c41ea80490111 0x222038c2570bc6) (w 0x178c024807107aa 0x822038c049031e 0x115c00f83130726 0x8dc0af832f08a6))) (q (q (w 0xb8c07e81a88113 0x114c22b81d10626 0x124038815f065e 0x175c03880070bba) (w 0x5cc11980c88093 0xc2964071853a 0xf403040038aa6 0x12ec2bc828d006a)) (q (w 0xc4c39a403582e6 0x1860408276807b 0x1274305849f01d1 0x1c7a040c60d01b2) (w 0x1b12058c00b0776 0x2b438640c984a2 0x36a056c53300fe 0x8b206cc1a703da)))) (q (q (q (w 0x36426b83c900ea 0x12425a8361097a 0x1240e885c304ce 0xbbc0fc800a81b3) (w 0x12f406983ab0fae 0x13c18040e982e6 0x29605286d705ba 0x6b4005847101fd)) (q (w 0xeac15682a705de 0xd8425e80d301d2 0xc5c052831709a2 0x33c02480d90962) (w 0xba41e040a581b2 0x3640248361014a 0xa741188080814b 0x3641fa80d9014a))) (q (q (w 0xb7418040818092 0x13c13383390016 0xd8425e872100f2 0x1b2027c0490102) (w 0xd3c028805903c6 0x1234068833b0016 0x11e406b8111022e 0xa6425e82e90756)) (q (w 0x1241b0804f08f2 0x5d417783c4809f 0x99c0108159041a 0xd8408c826b014e) (w 0x1f3a010c2370652 0x29c010824f08f2 0x20411b804904d6 0xd6c0544021809e))))) (q (q (q (q (w 0xca41b083ad029e 0x1460ba879e809f 0x124040804f0041 0x13e309868a8043) (w 0x2a010c42b0041 0xcdc2324059813e 0x3340b986450756 0x1b617484c1046a)) (q (w 0x18e36d80e100c5 0x14fc1bc80170a55 0x7a401580bb000a 0x19ec281406180c2) (w 0x130412f408189fa 0xdda04fc5ab0b86 0x4c05e835905ee 0x4ac06f80e5004a))) (q (q (w 0x27c043838b094e 0x8c40b987c48027 0x4c012c5c30b9e 0x27e01085e88027) (w 0x6fc15d84330101 0x66c12687d30d52 0x18400282e706a2 0x27c14386670056)) (q (w 0x1600984a70716 0x2bc056854d0e01 0x21c095870d0246 0x173c002c013000a) (w 0x64407d80388103 0xa540f281db04c6 0x8ec13988210e56 0x1a9435880608073)))) (q (q (q (w 0xe42f3851f07aa 0x52411d84c1018e 0x10c4010838b0b56 0x52411d82c88073) (w 0x27c01c808080c3 0x70412d40398026 0x10cc1ea8485099e 0x5c091837906ee)) (q (w 0x1a040cd8087094e 0x17a401384f903d2 0x4c01080050072 0x10a41bd40058bae) (w 0x9e13d805a8027 0xe604a83e30015 0x3e40e6866f0239 0xe60b2803880b7))) (q (q (w 0x16e09b80d100b5 0xd8426087210211 0x29626087208103 0xba400583a30511) (w 0x15f40b283a708be 0x156a054c4c502e6 0x4d2056c25104b2 0x24441240bb8832)) (q (w 0x3bc0468824817b 0x324360408d81e6 0x34603a8246819f 0x5b4288847b04c1) (w 0x34e25d851b02a2 0x8c40d882610281 0x119c12140d7853a 0x18a40ed826081b3)))))) (q (q (q (q (q (w 0x209407540df8ce2 0x11ac236805e81c3 0x166048805880bf 0x314099863d01c1) (w 0x44a048c09d046a 0x16407740c587f2 0x2f42b4404d809a 0xecc11a813f0e7a)) (q (w 0x114c0f0847281cb 0x4cc05f40e9830e 0x176417085e4817f 0x3de04e80be81eb) (w 0xc04174816f0cc9 0xb6c1fc85f90c5a 0x12d41b083f9070e 0x4dc081830681f7))) (q (q (w 0x1304068845708a6 0x85425a80fb0ba2 0x80c1dc807b06c2 0x129c32a815503d2) (w 0x179c1b0863681f7 0x47c16540fd80f6 0x3f403d85cb0bbe 0x129c0f4820301f6)) (q (w 0x41c0a6805e81f7 0x13a425080750216 0xfe41f184c108a6 0x148c03d821504e6) (w 0x17e1b0851f0962 0x1d600981cd0101 0x5540f4805f0405 0x77a02fc4a70caa)))) (q (q (q (w 0x2c24b813702ea 0xee415a82a90c6e 0x1ec291851f00be 0x17e25381e90406) (w 0xb6c18c87350215 0x34422b845306fa 0x85425a83610982 0x80c03d865502aa)) (q (w 0xee426e84a703d2 0x36606c83da81fb 0x69c2ee83610679 0x1ec25a85770612) (w 0x55407e81e90406 0x17c07d84a70caa 0xd4c0fd85e680bf 0x1554016876505ea))) (q (q (w 0x1d0c1dc821d037a 0x17c1c5801d0166 0x1f432a8015096a 0x16ac25381e90406) (w 0xe841be805a805b 0xad422b80130102 0x8140aa85dd0b9e 0x4e25a81e9094e)) (q (w 0x1d6406d87df00e9 0x92c009807b0bba 0x8f202dc5e70027 0x9fc3ce405f8142) (w 0x115c32e857f08e6 0xd8426080d108a6 0x17742e787df0fa6 0x129c16b820502aa))))) (q (q (q (q (w 0x17c25a81e9042a 0x1d626481c10076 0xf2c1af82a506c9 0x15742c681070916) (w 0x15841b084c101a2 0x17743ef855b0316 0x70403a807b00fa 0xec26482510a3e)) (q (w 0x17a402f805b0026 0x7a410a84a7096a 0x4e2f1824b06de 0x13e2ad87d3009d) (w 0x4e01680130b55 0xb6002805f0bb9 0x1401680f50bc1 0x4e2d585e30026))) (q (q (w 0x6e41408375009d 0xaf432a82b9032a 0x71a016c123094e 0xa1c333863b0d52) (w 0x94c12685e90256 0x16ac2f1812b005a 0x147c06f40138026 0x30c11880a8805b)) (q (w 0x4c2e185cf00b7 0x140fc803880bf 0x179c2ee86cd0622 0x98c15f81cf0666) (w 0x5cc2c1857d0332 0x4c02f85c30986 0x4e2d585e30bd2 0x124c24f80950705)))) (q (q (q (w 0xe6186812101aa 0x10cc095831f019d 0xa5c108835705ea 0x20c03e81bd0aaa) (w 0x8f40598743043a 0xe202fc4a703d2 0x173a01cc0d70f1e 0x12427d803902ae)) (q (w 0x179c00980210772 0x35c2d040398b86 0xe409581290b9e 0x742f3805f0b86) (w 0x4c01084fb0bba 0x15a009c5ab0bc6 0x7dc3a5401d81da 0x8c414d82250592))) (q (q (w 0x9d40f181808073 0x1e9400481ab06c6 0x15f4146861908f2 0x12ec25a82b50b06) (w 0x20142e1400982e6 0x9340b34037806e 0xdac1a882d704a6 0x2ec2e1405783d2)) (q (w 0x175a013c02700ae 0x15e03d80870d76 0x15c37b80270b41 0x4c2f380370b9e) (w 0x9e01085e90982 0xd4c07c80a50015 0x2ac245827f023a 0x3402385730cba))))))) (q (q (q (q (q (q (w 0x13c2b087d30832 0x17a40f482d70382 0x92006c4a70042 0x6400640258566) (w 0x9401d81510992 0x3601085e9094e 0x19441ad801d0741 0x175c1d6836107da)) (q (w 0x1064006807b010e 0xfd4162400d82a2 0x342e782170b86 0x842f48013004e) (w 0xe43a4874c801b 0x8c40b981450536 0x7611e85c30986 0xbb4098834505f1))) (q (q (w 0x9bc14583bf0a8a 0xff418f80d30bd2 0xe5c17a804306ae 0x9fc0de82970aaa) (w 0x7a405987430d16 0x129c16185e70862 0x7403e80830566 0x170c0c6805a803b)) (q (w 0x554121401d803a 0x175c0d781ff08ce 0x9616185e704aa 0x55409c81fd0485) (w 0xfb416185e70636 0x173c012807b0bae 0x342ee8007003a 0x17417840278026)))) (q (q (q (w 0x16840f383030afa 0x1dc1418269063e 0xf6c290827f0616 0x13ec26481bb0d4a) (w 0xb0c2f382550862 0x1c2eb85cf07da 0x62402040378bba 0x1684011812703ae)) (q (w 0x9542538009051a 0x5cc2ee82c30bce 0x9c2e180370bd2 0x173c012808300fa) (w 0x4c00385d7003a 0x262d5800d0bba 0x362df80210b8d 0x862009c19d06b9))) (q (q (w 0x172a00ec6c30fa6 0x1712011c5d30042 0xc3c3974025843e 0xbe2013c253094e) (w 0xdb41c7838d0026 0x400b80110916 0x642ad87610aba 0x15442c481e90c46)) (q (w 0x13240e084a703d6 0xa1c0e386668003 0x4e04f85dc8023 0x36200cc3d7021d) (w 0x129c12a820102aa 0x52c172403783d2 0xe62ee85e30012 0x32c41281b30015))))) (q (q (q (q (w 0x10611d808d0182 0x5f4177815b0015 0xe6441281e1081e 0x1b411983a70526) (w 0x8ec0108173019a 0x9fc16040218012 0x2410b81bb0b7e 0x11f43db8176808f)) (q (w 0x5cc3d1857d04c6 0xd2027c2350986 0x1040044035846a 0x15e07280088083) (w 0x54c15886010099 0x183c1d980570b76 0x1362f1800901ba 0x4fc0ea844b0661))) (q (q (w 0x1a941ed83cb08ce 0xecc1c5802504aa 0x13ec01485210012 0xdc2f340258566) (w 0xa41c5804f004a 0x13ec00480390bc6 0x4300806e804b 0x179c0a9823b0076)) (q (w 0x2401c85e30b9e 0x178c1d98025009a 0x2415a80390052 0x9601a804e8003) (w 0x2401c838b0b86 0x154073834c806b 0x4fc30083cb0886 0xb6c03d81cb02d6)))) (q (q (q (w 0x90c22b812508ce 0x12ec12a831b02aa 0x12d401485e90bce 0xd400483b3056a) (w 0x600080390bc6 0x2407780bd01e5 0xde09f8008806b 0x173c11d86010069)) (q (w 0xad41d98001006e 0x1c2eb80090bc6 0x16fa000c0390bc6 0x3c2003c0090122) (w 0xd611a80cd05fa 0x19c2cb813b00a9 0xd406383a507fa 0xebc1b0822700b2))) (q (q (w 0x400480070982 0x170c0128008800f 0x1e003838b004b 0x179c00480dd0169) (w 0xa4000800706de 0x1cc10140358026 0x2406e84a70402 0x167404e80c4806f)) (q (w 0xd841e140398012 0xe42ef404d875e 0x140c09683fd009a 0x6d40db81bf0576) (w 0xac01b824d0022 0xe24055802706d6 0x7a41b780010012 0x6ec01a8007050e)))))) (q (q (q (q (q (w 0xb1c0038035050e 0x1c0008035050e 0x461d78040800f 0x8c00481490bba) (w 0xa42f34027800e 0x154c045402b804e 0x2dc01b40358a76 0x37405c403783d2)) (q (w 0x80c10080150012 0x32201cc4a703d2 0xe43d0828f07ae 0xdc1c4868b037a) (w 0x80c00a80350ad6 0x2406e84a70402 0x173a00ac00103d2 0x3e40174035800e))) (q (q (w 0x740a08825036a 0x2dc15180f701d6 0x92c0f4827d0156 0x2404e85e90476) (w 0x94412c8009027a 0xdbc0038027002a 0x170a00ac0350056 0xb340ed851f00a6)) (q (w 0x4218867500c2 0x5430780090292 0xa400480dd000e 0x12ec032401d806a) (w 0x76c0b782a103a6 0x1afa013c38b08f6 0x76c01385c70a3e 0x10c40a4801d04c2)))) (q (q (q (w 0x1c00a860f0002 0xd4014800901ba 0x1c401085e0803b 0x5400e800d0046) (w 0x62006c0070012 0x1143e382f902f2 0x374182812f0692 0x157c2a285610012)) (q (w 0x1014267803b041e 0xe40568003002e 0xa41b785d1041e 0x420281e905a2) (w 0x13ec218802c802b 0xa4000823b002f 0x1c00680150012 0x10140ee85ba802b))) (q (q (w 0x543078001001a 0x6600480dd000e 0x40068029002d 0x37400380150c1e) (w 0x37a003c0190012 0x10c428f80090476 0x137400684fb0002 0x3e4070400d806a)) (q (w 0xad408380090c02 0x1c2ef83f904e6 0x52404e823b001a 0x52400880350012) (w 0x1722003c0350012 0x174a006c61b0392 0x12400685d906e2 0x178402385ca801b))))) (q (q (q (q (w 0x1c0008049001a 0x3414f85e6801b 0x360008007000a 0x23405f80990c01) (w 0x24006823b027a 0x1c0008431076a 0x940038001000a 0x60008007000a)) (q (w 0x2a002c2370231 0x1cd407483b70d5e 0x90c15a83810626 0x8dc0af832f0982) (w 0x13ac11640078002 0x2600081f5012e 0x90c0048051028d 0x41b0815f0982))) (q (q (w 0xc742f340098bce 0xf422b40098012 0x2426e832f0486 0x23a006c00102be) (w 0x462d580010472 0x173a00ac0050b95 0x18c3de4007800e 0xa1c09582b70dce)) (q (w 0x1c00bc4c90946 0x1e2f1800909ba 0x1c2ed80170029 0x4008800902be) (w 0x8dc06f40078026 0x160008004802b 0x3c02180030ae1 0x4ac1a1824901c6)))) (q (q (q (w 0x242e780b3007e 0x44003815f000a 0x2a001c5e30002 0x8ac2ee40078096) (w 0x1a007c0010006 0xc642398097034a 0xad400683810626 0x1c942d081430486)) (q (w 0x24059815f09ba 0x142e740078002 0x57c008800f000e 0xe2e180010006) (w 0x5fc0c181a30061 0x160008171045e 0x411780a70341 0x67c31740038006))) (q (q (w 0x411c85aa800f 0x57c04d85e68013 0x1a006c0010012 0x137403440078002) (w 0x2400680010006 0x10a405840098b56 0x125423580a30602 0xcd41038639067e)) (q (w 0xcbc03c862d04f2 0x175a006c0010006 0x154c0b4400f8006 0x974267823f0dd6) (w 0x40cb83d507a6 0x1fc2b381d88023 0x10ec203822100d6 0x65c0578011086e)))))))))) (w 0xf3404282b90d52 0x129409582870c76 0xc00780490bd2 0x8c0090b86))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,213),(2,103916131090567),(3,90168477327452),(4,24),(6,633901772937337581193938632856),(7,84),(8,12214607937),(9,1032278),(10,17181450292),(13,14228693133),(15,134154647011477),(25,6863017554519419576372),(36,2089172),(68,14228660276),(73,10000425012),(130,1139528367697559616),(141,9335065899184054960180),(175,1351732),(177,139101375668276),(208,101167351889972),(248,12282388532),(249,12550823988),(260,846777896022474804),(261,9002857885867223318580),(265,38388006891179600975142974),(276,15101247573),(279,12416639028),(283,12953526324),(290,1139548159443697837),(310,139101174472756),(394,10000318516),(405,139100905013300),(407,2007092),(426,101167016222772),(444,50583239688212),(448,1605684),(458,12617965620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599970,get4 s2599970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x10c428f80010029 0xc02480110b9e 0x414291800c802b 0x57c019400d8006) (w 0x6440ed83150002 0x12740f98245002f 0x3411b82090416 0x10c419783cb0656)) (q (w 0x57c001804901ba 0x58c00b400d8002 0x1ec0f9837905aa 0x9b411b82090416) (w 0x57c197800d0b9e 0x2400780150002 0x419740098022 0x3e00081f0801b))) (q (q (w 0x46a008c00106a9 0x404940158002 0x660008380802f 0x8ba00ec00102bd) (w 0x41ca40218002 0x9600081a08047 0x178a000c0010111 0x84c00340278012)) (q (w 0xa1c00480030bae 0x5400d8018800f 0x1c2f3801f0006 0x4e400e838b001a) (w 0x2003c0270006 0x4c00385cf0006 0x9c2eb82290716 0x2a000c5c30006)))) (q (w 0x940078011002e 0x8c00280010042 0x1003a 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h59 h60 h64 h78 h79 h81 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u114 := (R (R (R Z4144 u50 50) u56 56) u120 120)
  have u115 := (R (R (R Z4150 u51 51) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2599970 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1310 u28 28) u154 154),Z2385,(R u1 Z3 1)⟩,⟨Z469,Z1554,(R u57 Z2915 57),Z469⟩,⟨(R u78 Z700 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z700 78)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2165,Z3773,(R (R u84 Z1038 84) u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1369,Z2420,(R u65 Z71 65)⟩,⟨Z501,Z1588,(R u121 (R Z2945 u113 113) 121),Z501⟩,⟨(R u79 Z775 79),(R u37 Z1961 37),(R (R Z3312 u120 120) u124 124),(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2217,(R (R Z3914 u56 56) u120 120),(R u85 Z1103 85)⟩⟩,⟨⟨Z146,(R u85 Z1475 85),Z2482,Z146⟩,⟨Z542,Z1641,(R u121 (R u115 Z3039 115) 121),Z542⟩,⟨(R u79 Z811 79),Z2020,Z3427,(R u79 Z811 79)⟩,⟨(R u21 Z1144 21),(R Z2299 u173 173),Z4056,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1529 78),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R u79 Z331 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u114 Z1758 114),(R (R Z3180 u64 64) u190 190),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u114 (R u84 Z925 84) 114),(R u121 Z2093 121),Z3525,(R u114 (R u84 Z925 84) 114)⟩,⟨(R u84 Z1219 84),(R u78 Z2359 78),Z4132,(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1335,Z2394,(R u65 Z25 65)⟩,⟨Z479,Z1562,(R u57 Z2928 57),Z479⟩,⟨(R u78 Z721 78),(R u37 Z1911 37),Z3252,(R u78 Z721 78)⟩,⟨(R u21 Z1046 21),Z2169,Z3820,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1391,(R u79 Z2426 79),(R u1 Z92 1)⟩,⟨Z505,(R u79 Z1595 79),(R u57 Z2952 57),Z505⟩,⟨Z795,(R u101 Z1985 101),Z3318,Z795⟩,⟨(R u85 Z1108 85),Z2221,Z3931,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1496,Z2486,(R u36 Z159 36)⟩,⟨Z546,Z1653,(R u57 Z3106 57),Z546⟩,⟨(R u78 Z815 78),(R u36 Z2029 36),Z3489,(R u78 Z815 78)⟩,⟨(R u85 Z1166 85),Z2325,Z4068,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1536 78),(R (R (R Z2776 u50 50) u53 53) u56 56),(R Z349 u69 69)⟩,⟨Z609,(R u115 Z1808 115),Z3186,Z609⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R u121 Z2106 121),Z3598,(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨(R u57 Z1239 57),Z2366,(R (R Z4164 u56 56) u120 120),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1339,Z2411,(R u1 Z38 1)⟩,⟨Z489,(R Z1579 u15 15),(R u121 Z2933 121),Z489⟩,⟨(R u79 Z756 79),(R u101 Z1936 101),Z3261,(R u79 Z756 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3866,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1425 84),Z2435,(R u65 Z116 65)⟩,⟨Z521,(R u79 Z1599 79),(R u121 Z2978 121),Z521⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1995 101),Z3323,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1112 85),Z2256,Z4035,(R u85 Z1112 85)⟩⟩,⟨⟨(R u84 Z179 84),Z1507,(R (R u114 (R Z2588 u113 113) 114) u116 116),(R u84 Z179 84)⟩,⟨(R u79 Z551 79),Z1657,(R u121 Z3132 121),(R u79 Z551 79)⟩,⟨(R u78 Z819 78),(R (R Z2063 u100 100) u120 120),Z3500,(R u78 Z819 78)⟩,⟨(R u85 Z1171 85),Z2335,Z4077,(R u85 Z1171 85)⟩⟩,⟨⟨Z405,Z1541,Z2799,Z405⟩,⟨Z615,(R (R Z1813 u97 97) u100 100),Z3206,Z615⟩,⟨(R u84 Z970 84),Z2135,Z3665,(R u84 Z970 84)⟩,⟨(R u121 Z1265 121),(R u78 Z2370 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2415 79),(R u1 Z45 1)⟩,⟨(R u78 Z496 78),Z1584,(R u121 Z2938 121),(R u78 Z496 78)⟩,⟨(R u79 Z771 79),(R u101 Z1941 101),Z3294,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),Z2201,Z3903,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1434 84),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z126 65)⟩,⟨(R Z533 u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2982 121),(R Z533 u15 15)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1999 101),Z3412,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1131 21),(R (R Z2274 u100 100) u124 124),Z4049,(R u21 Z1131 21)⟩⟩,⟨⟨Z285,Z1518,(R u114 (R Z2592 u113 113) 114),Z285⟩,⟨(R u79 Z557 79),(R u36 Z1727 36),(R u121 Z3144 121),(R u79 Z557 79)⟩,⟨(R u84 Z920 84),(R u57 Z2074 57),Z3519,(R u84 Z920 84)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2346,Z4123,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z455,(R u78 Z1545 78),(R u115 Z2849 115),Z455⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3210,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u115 Z982 115),(R (R Z2143 u44 44) u170 170),Z3747,(R u115 Z982 115)⟩,⟨(R u121 Z1277 121),(R u78 Z2374 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1311 u28 28) u154 154),Z2387,(R u1 Z9 1)⟩,⟨Z473,Z1557,(R u57 Z2918 57),Z473⟩,⟨(R u78 Z718 78),(R u37 Z1906 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z718 78)⟩,⟨(R (R u84 Z1039 84) u116 116),Z2166,Z3774,(R (R u84 Z1039 84) u116 116)⟩⟩,⟨⟨Z88,Z1388,(R u79 Z2421 79),Z88⟩,⟨(R u78 Z502 78),(R u79 Z1589 79),(R u60 (R u57 Z2947 57) 60),(R u78 Z502 78)⟩,⟨(R u79 Z776 79),(R u37 Z1969 37),(R (R Z3315 u120 120) u124 124),(R u79 Z776 79)⟩,⟨(R u85 Z1104 85),Z2218,Z3923,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1481 85),Z2483,(R u36 Z150 36)⟩,⟨(R u79 Z543 79),Z1642,(R u121 (R u115 Z3040 115) 121),(R u79 Z543 79)⟩,⟨(R u79 Z812 79),(R u36 Z2022 36),Z3447,(R u79 Z812 79)⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),(R (R Z4061 u56 56) u120 120),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1530,(R (R u115 (R Z2644 u113 113) 115) u116 116),(R u79 Z334 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1760 u97 97) u100 100),(R (R Z3181 u64 64) u190 190),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u114 Z927 114),(R u121 Z2096 121),Z3545,(R u114 Z927 114)⟩,⟨(R u84 Z1220 84),Z2361,(R (R Z4137 u56 56) u120 120),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1336,Z2399,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z481 u14 14),Z1566,(R (R (R u57 Z2929 57) u59 59) u185 185),(R Z481 u14 14)⟩,⟨(R u78 Z722 78),(R u37 Z1913 37),Z3258,(R u78 Z722 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3823,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z102 1),Z1392,(R u79 Z2427 79),(R u1 Z102 1)⟩,⟨Z512,(R u79 Z1596 79),(R u57 Z2953 57),Z512⟩,⟨Z796,(R u101 Z1986 101),Z3319,Z796⟩,⟨(R u85 Z1109 85),Z2222,(R (R Z3936 u56 56) u120 120),(R u85 Z1109 85)⟩⟩,⟨⟨(R u84 Z173 84),Z1500,Z2487,(R u84 Z173 84)⟩,⟨Z547,Z1654,(R u57 Z3112 57),Z547⟩,⟨(R u78 Z816 78),Z2046,Z3491,(R u78 Z816 78)⟩,⟨(R u85 Z1167 85),Z2329,Z4069,(R u85 Z1167 85)⟩⟩,⟨⟨Z372,(R u78 Z1538 78),(R u114 Z2796 114),Z372⟩,⟨Z612,Z1809,Z3193,Z612⟩,⟨(R u84 Z967 84),(R u121 Z2109 121),Z3609,(R u84 Z967 84)⟩,⟨(R u57 Z1242 57),Z2367,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1340,(R u79 Z2412 79),(R u1 Z39 1)⟩,⟨(R u78 Z491 78),Z1580,(R u121 Z2934 121),(R u78 Z491 78)⟩,⟨(R u79 Z761 79),(R u101 Z1937 101),Z3262,(R u79 Z761 79)⟩,⟨Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3868,Z1076⟩⟩,⟨⟨(R u65 Z117 65),Z1426,Z2439,(R u65 Z117 65)⟩,⟨Z522,Z1606,(R u121 Z2979 121),Z522⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1996 101),Z3325,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1128,Z2262,Z4039,Z1128⟩⟩,⟨⟨(R u84 Z181 84),Z1511,(R (R u114 (R Z2589 u113 113) 114) u116 116),(R u84 Z181 84)⟩,⟨Z554,Z1658,(R u121 Z3137 121),Z554⟩,⟨Z822,Z2064,Z3501,Z822⟩,⟨Z1180,Z2340,Z4078,Z1180⟩⟩,⟨⟨(R u1 Z408 1),(R u78 Z1542 78),(R (R Z2803 u117 117) u120 120),(R u1 Z408 1)⟩,⟨Z616,(R u52 (R u36 Z1821 36) 52),Z3207,Z616⟩,⟨(R u115 (R u84 Z971 84) 115),(R (R Z2138 u44 44) u170 170),Z3668,(R u115 (R u84 Z971 84) 115)⟩,⟨(R u121 Z1268 121),(R u78 Z2371 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2416,(R u65 Z68 65)⟩,⟨(R u78 Z497 78),(R u79 Z1585 79),(R u121 Z2940 121),(R u78 Z497 78)⟩,⟨(R u79 Z772 79),Z1957,Z3300,(R u79 Z772 79)⟩,⟨(R u21 Z1081 21),Z2204,Z3907,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1437 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z127 65)⟩,⟨(R Z534 u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u115 Z3036 115) 121),(R Z534 u15 15)⟩,⟨(R u79 Z808 79),Z2009,Z3415,(R u79 Z808 79)⟩,⟨(R u21 Z1133 21),(R (R Z2275 u100 100) u124 124),Z4050,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1524 u14 14),(R u115 Z2639 115),(R u78 Z287 78)⟩,⟨Z558,(R u114 Z1755 114),(R Z3155 u117 117),Z558⟩,⟨(R u84 Z921 84),(R u57 Z2076 57),Z3521,(R u84 Z921 84)⟩,⟨(R u84 Z1213 84),(R Z2351 u14 14),Z4124,(R u84 Z1213 84)⟩⟩,⟨⟨Z459,(R u78 Z1546 78),(R u115 Z2850 115),Z459⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3211,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u84 Z1021 84),Z2152,Z3752,(R u84 Z1021 84)⟩,⟨(R Z1282 u81 81),(R u78 Z2375 78),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1312 u28 28) u154 154),Z2388,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z474,Z1558,(R u57 Z2924 57),Z474⟩,⟨(R u78 Z719 78),(R u37 Z1907 37),Z3245,(R u78 Z719 78)⟩,⟨(R (R u84 Z1040 84) u116 116),Z2167,Z3810,(R (R u84 Z1040 84) u116 116)⟩⟩,⟨⟨(R u1 Z90 1),Z1389,(R u79 Z2424 79),(R u1 Z90 1)⟩,⟨(R u78 Z503 78),(R u79 Z1591 79),(R u60 (R u57 Z2949 57) 60),(R u78 Z503 78)⟩,⟨Z777,(R u37 Z1970 37),(R (R Z3316 u120 120) u124 124),Z777⟩,⟨(R u85 Z1106 85),Z2219,Z3924,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1490 85),Z2484,(R u36 Z154 36)⟩,⟨(R u79 Z544 79),Z1647,(R u121 Z3041 121),(R u79 Z544 79)⟩,⟨(R u79 Z813 79),(R u36 Z2024 36),Z3473,(R u79 Z813 79)⟩,⟨(R u85 Z1157 85),(R u101 Z2317 101),Z4063,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1532 78),(R u115 (R Z2646 u113 113) 115),(R u79 Z343 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1765,(R (R Z3182 u64 64) u190 190),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u114 Z929 114),(R u121 Z2100 121),Z3546,(R u114 Z929 114)⟩,⟨(R u84 Z1225 84),(R u78 Z2362 78),Z4140,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨Z35,Z1337,(R Z2404 u15 15),Z35⟩,⟨(R u78 Z486 78),Z1571,(R u121 Z2930 121),(R u78 Z486 78)⟩,⟨(R u78 Z723 78),(R u101 Z1932 101),Z3259,(R u78 Z723 78)⟩,⟨(R u85 Z1060 85),Z2183,Z3825,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1393,(R u79 Z2428 79),(R u1 Z104 1)⟩,⟨Z515,Z1597,(R u57 Z2956 57),Z515⟩,⟨Z797,(R u101 Z1987 101),Z3321,Z797⟩,⟨(R u85 Z1110 85),Z2250,Z3938,(R u85 Z1110 85)⟩⟩,⟨⟨(R u84 Z175 84),Z1501,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u84 Z175 84)⟩,⟨Z548,Z1655,(R u57 Z3117 57),Z548⟩,⟨(R u78 Z817 78),(R (R Z2060 u100 100) u120 120),Z3495,(R u78 Z817 78)⟩,⟨(R u85 Z1169 85),Z2330,Z4070,(R u85 Z1169 85)⟩⟩,⟨⟨Z400,Z1539,(R u114 Z2797 114),Z400⟩,⟨Z613,(R u115 Z1810 115),Z3198,Z613⟩,⟨(R u84 Z968 84),(R Z2112 u97 97),Z3610,(R u84 Z968 84)⟩,⟨(R u57 Z1248 57),(R u78 Z2368 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1341,Z2413,(R u1 Z43 1)⟩,⟨(R u78 Z492 78),(R u79 Z1582 79),(R u121 Z2935 121),(R u78 Z492 78)⟩,⟨(R u79 Z762 79),(R u101 Z1938 101),Z3263,(R u79 Z762 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3901,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z1428 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z118 65)⟩,⟨Z528,Z1609,(R u121 (R u114 Z2980 114) 121),Z528⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1997 101),Z3327,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1129,(R (R Z2270 u100 100) u124 124),Z4041,Z1129⟩⟩,⟨⟨(R u84 Z184 84),Z1513,(R (R u114 (R Z2590 u113 113) 114) u116 116),(R u84 Z184 84)⟩,⟨(R u79 Z555 79),Z1712,(R u121 Z3138 121),(R u79 Z555 79)⟩,⟨Z883,(R u57 Z2067 57),Z3505,Z883⟩,⟨Z1182,Z2341,Z4115,Z1182⟩⟩,⟨⟨(R u65 Z449 65),(R u78 Z1543 78),Z2806,(R u65 Z449 65)⟩,⟨Z617,(R u36 Z1822 36),Z3208,Z617⟩,⟨(R u115 (R u84 Z972 84) 115),(R (R Z2140 u44 44) u170 170),Z3670,(R u115 (R u84 Z972 84) 115)⟩,⟨(R u121 Z1271 121),Z2372,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2417 79),(R u65 Z69 65)⟩,⟨(R u78 Z498 78),Z1586,(R u121 Z2941 121),(R u78 Z498 78)⟩,⟨(R u79 Z773 79),Z1958,Z3306,(R u79 Z773 79)⟩,⟨(R u21 Z1083 21),Z2211,Z3908,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2478,(R u65 Z129 65)⟩,⟨(R Z538 u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3037 121),(R Z538 u15 15)⟩,⟨(R u79 Z809 79),Z2011,Z3418,(R u79 Z809 79)⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z4054,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1525 u14 14),(R (R u115 (R Z2641 u113 113) 115) u116 116),(R u78 Z288 78)⟩,⟨Z565,Z1756,Z3158,Z565⟩,⟨(R u114 (R u84 Z922 84) 114),(R u57 Z2080 57),Z3522,(R u114 (R u84 Z922 84) 114)⟩,⟨(R u84 Z1214 84),Z2356,(R (R Z4129 u56 56) u120 120),(R u84 Z1214 84)⟩⟩,⟨⟨Z462,Z1548,(R u115 Z2851 115),Z462⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1889 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u84 Z1036 84),Z2154,Z3756,(R u84 Z1036 84)⟩,⟨Z1288,Z2382,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u154 154),Z2390,(R u65 Z19 65)⟩,⟨Z475,Z1560,(R u57 Z2925 57),Z475⟩,⟨(R u78 Z720 78),(R u37 Z1910 37),Z3246,(R u78 Z720 78)⟩,⟨(R (R u84 Z1041 84) u116 116),Z2168,Z3813,(R (R u84 Z1041 84) u116 116)⟩⟩,⟨⟨(R u1 Z91 1),Z1390,Z2425,(R u1 Z91 1)⟩,⟨(R u78 Z504 78),Z1592,(R u60 (R u57 Z2950 57) 60),(R u78 Z504 78)⟩,⟨Z794,(R u37 Z1972 37),Z3317,Z794⟩,⟨(R u85 Z1107 85),Z2220,Z3925,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1493 85),Z2485,(R u36 Z156 36)⟩,⟨(R u79 Z545 79),Z1650,Z3105,(R u79 Z545 79)⟩,⟨(R u78 Z814 78),Z2026,Z3488,(R u78 Z814 78)⟩,⟨(R u85 Z1159 85),(R u101 Z2320 101),Z4064,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1533,Z2753,(R u79 Z346 79)⟩,⟨Z600,(R u36 Z1774 36),(R (R Z3184 u64 64) u190 190),Z600⟩,⟨Z936,(R u121 Z2102 121),Z3550,Z936⟩,⟨Z1235,(R u78 Z2365 78),(R (R Z4163 u56 56) u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1338,Z2409,(R u1 Z37 1)⟩,⟨Z488,(R Z1577 u15 15),(R u121 Z2931 121),Z488⟩,⟨(R u79 Z751 79),(R u101 Z1933 101),Z3260,(R u79 Z751 79)⟩,⟨(R u85 Z1066 85),Z2185,Z3854,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u84 Z1422 84),Z2429,(R u65 Z115 65)⟩,⟨Z520,(R u79 Z1598 79),(R u121 (R u114 Z2977 114) 121),Z520⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1988 101),Z3322,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1111 85),Z2253,Z4034,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,Z1504,(R u114 Z2586 114),Z178⟩,⟨(R u79 Z550 79),Z1656,(R u57 Z3118 57),(R u79 Z550 79)⟩,⟨(R u78 Z818 78),(R (R Z2062 u100 100) u120 120),Z3498,(R u78 Z818 78)⟩,⟨(R u85 Z1170 85),Z2332,(R (R Z4075 u56 56) u120 120),(R u85 Z1170 85)⟩⟩,⟨⟨Z401,(R u78 Z1540 78),(R u114 Z2798 114),Z401⟩,⟨Z614,(R u115 Z1811 115),Z3205,Z614⟩,⟨(R u115 (R u84 Z969 84) 115),Z2117,Z3663,(R u115 (R u84 Z969 84) 115)⟩,⟨(R u57 Z1251 57),Z2369,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1353,Z2414,(R u1 Z44 1)⟩,⟨Z495,Z1583,(R u121 Z2937 121),Z495⟩,⟨(R u79 Z767 79),(R u101 Z1939 101),Z3293,(R u79 Z767 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3902,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1431 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z125 65)⟩,⟨Z532,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 (R u114 Z2981 114) 121),Z532⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1998 101),Z3328,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1130 21),(R (R Z2273 u100 100) u124 124),(R (R Z4046 u56 56) u120 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1515,(R (R u114 (R Z2591 u113 113) 114) u116 116),(R u78 Z284 78)⟩,⟨(R u79 Z556 79),(R u36 Z1723 36),(R u121 Z3143 121),(R u79 Z556 79)⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),(R u57 Z2070 57),Z3517,(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨Z1196,Z2343,(R (R Z4120 u56 56) u120 120),Z1196⟩⟩,⟨⟨(R u65 Z450 65),Z1544,(R (R (R Z2829 u51 51) u53 53) u56 56),(R u65 Z450 65)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u52 (R u36 Z1834 36) 52),Z3209,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u115 Z980 115),(R (R Z2141 u44 44) u170 170),Z3703,(R u115 Z980 115)⟩,⟨(R u121 Z1274 121),(R u78 Z2373 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2418 79),(R u65 Z70 65)⟩,⟨Z500,(R u79 Z1587 79),(R u121 Z2944 121),Z500⟩,⟨(R u79 Z774 79),(R u37 Z1960 37),(R (R Z3311 u120 120) u124 124),(R u79 Z774 79)⟩,⟨(R u21 Z1085 21),Z2214,Z3909,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),Z2480,Z141⟩,⟨(R u79 Z539 79),Z1640,(R u121 Z3038 121),(R u79 Z539 79)⟩,⟨(R u79 Z810 79),(R u36 Z2016 36),Z3424,(R u79 Z810 79)⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z4055,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1527,(R (R u115 (R Z2642 u113 113) 115) u116 116),(R Z296 u69 69)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u114 Z1757 114),(R (R Z3179 u64 64) u190 190),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u114 (R u84 Z924 84) 114),(R Z2086 u33 33),Z3524,(R u114 (R u84 Z924 84) 114)⟩,⟨Z1216,Z2358,Z4131,Z1216⟩⟩,⟨⟨Z463,Z1553,(R (R Z2856 u117 117) u120 120),Z463⟩,⟨(R u78 Z651 78),(R u101 Z1891 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z651 78)⟩,⟨(R (R u84 Z1037 84) u116 116),Z2164,Z3769,(R (R u84 Z1037 84) u116 116)⟩,⟨(R (R Z1309 u28 28) u154 154),Z2383,(R (R Z1309 u28 28) u154 154),(R (R Z1309 u28 28) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
